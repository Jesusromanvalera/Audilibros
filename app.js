/* Audiolibros · Creado por Jesús Román */
/* Audiolibros · utilidades: bytes, ZIP (lectura y escritura), inflate, WAV, ID3 */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const U = AB.util = {};

const enc = new TextEncoder();
U.utf8 = s => enc.encode(String(s));
U.decode = function (u8, label) {
  try { return new TextDecoder(label || 'utf-8').decode(u8); }
  catch (e) { return new TextDecoder('utf-8').decode(u8); }
};
U.concat = function (arrs) {
  let n = 0; arrs.forEach(a => { n += a.length; });
  const o = new Uint8Array(n); let p = 0;
  arrs.forEach(a => { o.set(a, p); p += a.length; });
  return o;
};
U.esc = s => String(s == null ? '' : s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
U.sleep = ms => new Promise(r => setTimeout(r, ms));
U.tick = () => new Promise(r => setTimeout(r, 0));
U.uid = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
U.clamp = (x, a, b) => Math.min(b, Math.max(a, x));

U.fmtDur = function (sec) {
  sec = Math.max(0, Math.round(sec));
  const h = Math.floor(sec / 3600), m = Math.floor((sec % 3600) / 60), s = sec % 60;
  if (h) return h + ' h ' + String(m).padStart(2, '0') + ' min';
  if (m) return m + ' min' + (m < 10 && s >= 30 ? ' ' + s + ' s' : '');
  return s + ' s';
};
U.fmtClock = function (sec) {
  sec = Math.max(0, Math.round(sec));
  const h = Math.floor(sec / 3600), m = Math.floor((sec % 3600) / 60), s = sec % 60;
  return (h ? h + ':' + String(m).padStart(2, '0') : m) + ':' + String(s).padStart(2, '0');
};
U.fmtBytes = function (n) {
  if (n < 1024) return n + ' B';
  if (n < 1048576) return (n / 1024).toFixed(0) + ' kB';
  if (n < 1073741824) return (n / 1048576).toFixed(n < 10485760 ? 1 : 0).replace('.', ',') + ' MB';
  return (n / 1073741824).toFixed(2).replace('.', ',') + ' GB';
};
U.safeName = function (s) {
  return String(s || 'audiolibro').normalize('NFC').replace(/[\\/:*?"<>|\u0000-\u001f]+/g, ' ').replace(/\s+/g, ' ').trim().replace(/^\.+/, '').slice(0, 80) || 'audiolibro';
};

/* ---- CRC32 ---- */
let CRC_T = null;
U.crc32 = function (u8, crc) {
  if (!CRC_T) { CRC_T = new Uint32Array(256); for (let n = 0; n < 256; n++) { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xEDB88320 ^ (c >>> 1) : c >>> 1; CRC_T[n] = c >>> 0; } }
  let c = (crc == null ? 0 : crc) ^ 0xFFFFFFFF;
  for (let i = 0; i < u8.length; i++) c = CRC_T[(c ^ u8[i]) & 255] ^ (c >>> 8);
  return (c ^ 0xFFFFFFFF) >>> 0;
};
/* CRC de un Blob grande sin cargarlo entero (por trozos de 4 MB) */
U.crc32Blob = async function (blob) {
  let crc = 0;
  for (let off = 0; off < blob.size; off += 4194304) {
    const buf = new Uint8Array(await blob.slice(off, Math.min(blob.size, off + 4194304)).arrayBuffer());
    crc = U.crc32(buf, crc);
  }
  return crc;
};

/* ---- inflate (deflate crudo) en JS puro: respaldo para Safari antiguo ---- */
const LBASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEXT = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DBASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DEXT = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CLORD = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function huff(lengths, n) {
  const count = new Uint16Array(16), symbol = new Uint16Array(n), offs = new Uint16Array(16);
  for (let i = 0; i < n; i++) count[lengths[i]]++;
  count[0] = 0;
  for (let l = 1; l < 15; l++) offs[l + 1] = offs[l] + count[l];
  for (let s = 0; s < n; s++) if (lengths[s]) symbol[offs[lengths[s]]++] = s;
  return { count, symbol };
}
let FIX_L = null, FIX_D = null;
U.inflateRaw = function (src, sizeHint) {
  let pos = 0, bitbuf = 0, bitcnt = 0, op = 0;
  let out = new Uint8Array(Math.max(sizeHint || 0, src.length * 3, 1024));
  const bits = n => {
    while (bitcnt < n) { if (pos >= src.length) throw new Error('Datos comprimidos truncados'); bitbuf |= src[pos++] << bitcnt; bitcnt += 8; }
    const v = bitbuf & ((1 << n) - 1); bitbuf >>>= n; bitcnt -= n; return v;
  };
  const dec = h => {
    let code = 0, first = 0, index = 0;
    for (let len = 1; len <= 15; len++) {
      code |= bits(1);
      const c = h.count[len];
      if (code - c < first) return h.symbol[index + (code - first)];
      index += c; first += c; first <<= 1; code <<= 1;
    }
    throw new Error('Código de compresión inválido');
  };
  const room = n => { if (op + n > out.length) { const o2 = new Uint8Array(Math.max(out.length * 2, op + n)); o2.set(out.subarray(0, op)); out = o2; } };
  let last = 0;
  while (!last) {
    last = bits(1);
    const type = bits(2);
    if (type === 0) {
      bitbuf = 0; bitcnt = 0;
      if (pos + 4 > src.length) throw new Error('Datos comprimidos truncados');
      const len = src[pos] | (src[pos + 1] << 8); pos += 4;
      if (pos + len > src.length) throw new Error('Datos comprimidos truncados');
      room(len); out.set(src.subarray(pos, pos + len), op); op += len; pos += len;
    } else if (type === 1 || type === 2) {
      let L, D;
      if (type === 1) {
        if (!FIX_L) {
          const l = new Uint8Array(288); let i = 0;
          for (; i < 144; i++) l[i] = 8; for (; i < 256; i++) l[i] = 9; for (; i < 280; i++) l[i] = 7; for (; i < 288; i++) l[i] = 8;
          FIX_L = huff(l, 288); FIX_D = huff(new Uint8Array(30).fill(5), 30);
        }
        L = FIX_L; D = FIX_D;
      } else {
        const nlen = bits(5) + 257, ndist = bits(5) + 1, ncode = bits(4) + 4;
        const lens = new Uint8Array(320);
        for (let i = 0; i < ncode; i++) lens[CLORD[i]] = bits(3);
        const ch = huff(lens.subarray(0, 19), 19);
        const ll = new Uint8Array(320); let idx = 0;
        while (idx < nlen + ndist) {
          const sym = dec(ch);
          if (sym < 16) ll[idx++] = sym;
          else {
            let rep = 0, v = 0;
            if (sym === 16) { if (!idx) throw new Error('Compresión inválida'); v = ll[idx - 1]; rep = 3 + bits(2); }
            else if (sym === 17) rep = 3 + bits(3); else rep = 11 + bits(7);
            if (idx + rep > nlen + ndist) throw new Error('Compresión inválida');
            while (rep--) ll[idx++] = v;
          }
        }
        L = huff(ll.subarray(0, nlen), nlen); D = huff(ll.subarray(nlen, nlen + ndist), ndist);
      }
      for (;;) {
        const sym = dec(L);
        if (sym < 256) { room(1); out[op++] = sym; }
        else if (sym === 256) break;
        else {
          const s = sym - 257; if (s >= 29) throw new Error('Compresión inválida');
          const len = LBASE[s] + bits(LEXT[s]);
          const ds = dec(D); if (ds >= 30) throw new Error('Compresión inválida');
          const dist = DBASE[ds] + bits(DEXT[ds]);
          if (dist > op) throw new Error('Compresión inválida');
          room(len);
          for (let i = 0; i < len; i++) { out[op] = out[op - dist]; op++; }
        }
      }
    } else throw new Error('Bloque comprimido inválido');
  }
  return out.slice(0, op);
};
U.inflate = async function (u8, sizeHint) {
  if (typeof DecompressionStream === 'function') {
    try {
      const ds = new DecompressionStream('deflate-raw');
      const w = ds.writable.getWriter();
      w.write(u8).catch(() => {}); w.close().catch(() => {});
      return new Uint8Array(await new Response(ds.readable).arrayBuffer());
    } catch (e) { /* se usa el respaldo */ }
  }
  return U.inflateRaw(u8, sizeHint);
};

/* ---- ZIP: lectura ---- */
U.readZip = function (u8) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  let e = -1;
  for (let i = u8.length - 22; i >= Math.max(0, u8.length - 22 - 65535); i--) if (dv.getUint32(i, true) === 0x06054b50) { e = i; break; }
  if (e < 0) throw new Error('El archivo no es un EPUB/ZIP válido.');
  const total = dv.getUint16(e + 10, true), cdOff = dv.getUint32(e + 16, true);
  if (cdOff === 0xFFFFFFFF || total === 0xFFFF) throw new Error('ZIP64 no soportado.');
  const entries = new Map();
  let p = cdOff;
  for (let i = 0; i < total; i++) {
    if (p + 46 > u8.length || dv.getUint32(p, true) !== 0x02014b50) throw new Error('Directorio ZIP dañado.');
    const flags = dv.getUint16(p + 8, true), method = dv.getUint16(p + 10, true), csize = dv.getUint32(p + 20, true), usize = dv.getUint32(p + 24, true);
    const nl = dv.getUint16(p + 28, true), xl = dv.getUint16(p + 30, true), cl = dv.getUint16(p + 32, true), off = dv.getUint32(p + 42, true);
    const nb = u8.subarray(p + 46, p + 46 + nl);
    const name = U.decode(nb, flags & 0x800 ? 'utf-8' : 'utf-8');
    entries.set(name, { name, method, csize, usize, off, flags });
    p += 46 + nl + xl + cl;
  }
  return {
    names: Array.from(entries.keys()),
    has: n => entries.has(n),
    entry: n => entries.get(n),
    async get(n) {
      const en = entries.get(n); if (!en) throw new Error('Falta «' + n + '» en el archivo.');
      if (dv.getUint32(en.off, true) !== 0x04034b50) throw new Error('Entrada ZIP dañada: ' + n);
      const ds = en.off + 30 + dv.getUint16(en.off + 26, true) + dv.getUint16(en.off + 28, true);
      const raw = u8.subarray(ds, ds + en.csize);
      if (en.method === 0) return raw.slice();
      if (en.method === 8) return U.inflate(raw, en.usize);
      throw new Error('Compresión ZIP no soportada (' + en.method + ').');
    }
  };
};

/* ---- ZIP: escritura (sin compresión: el MP3 ya está comprimido) ---- */
U.zipBlob = function (files) {
  const parts = [], central = []; let off = 0;
  const d = new Date(), dt = ((d.getHours() << 11) | (d.getMinutes() << 5) | (d.getSeconds() >> 1)) & 0xFFFF;
  const dd = (((Math.max(1980, d.getFullYear()) - 1980) << 9) | ((d.getMonth() + 1) << 5) | d.getDate()) & 0xFFFF;
  files.forEach(f => {
    const nb = U.utf8(f.name), size = f.size != null ? f.size : f.data.length;
    if (size >= 0xFFFFFFFF || off >= 0xFFFFFFFF) throw new Error('El ZIP supera los 4 GB: descarga los capítulos por separado.');
    const crc = f.crc != null ? f.crc : U.crc32(f.data);
    const lh = new DataView(new ArrayBuffer(30 + nb.length));
    lh.setUint32(0, 0x04034b50, true); lh.setUint16(4, 20, true); lh.setUint16(6, 0x0800, true); lh.setUint16(8, 0, true);
    lh.setUint16(10, dt, true); lh.setUint16(12, dd, true); lh.setUint32(14, crc, true); lh.setUint32(18, size, true); lh.setUint32(22, size, true);
    lh.setUint16(26, nb.length, true); lh.setUint16(28, 0, true);
    new Uint8Array(lh.buffer).set(nb, 30);
    const ch = new DataView(new ArrayBuffer(46 + nb.length));
    ch.setUint32(0, 0x02014b50, true); ch.setUint16(4, 20, true); ch.setUint16(6, 20, true); ch.setUint16(8, 0x0800, true); ch.setUint16(10, 0, true);
    ch.setUint16(12, dt, true); ch.setUint16(14, dd, true); ch.setUint32(16, crc, true); ch.setUint32(20, size, true); ch.setUint32(24, size, true);
    ch.setUint16(28, nb.length, true); ch.setUint32(42, off, true);
    new Uint8Array(ch.buffer).set(nb, 46);
    parts.push(new Uint8Array(lh.buffer), f.data); central.push(new Uint8Array(ch.buffer));
    off += lh.byteLength + size;
  });
  let cdSize = 0; central.forEach(c => { cdSize += c.length; });
  const eo = new DataView(new ArrayBuffer(22));
  eo.setUint32(0, 0x06054b50, true); eo.setUint16(8, files.length, true); eo.setUint16(10, files.length, true); eo.setUint32(12, cdSize, true); eo.setUint32(16, off, true);
  if (files.length > 65534) throw new Error('Demasiados archivos para un ZIP.');
  return new Blob(parts.concat(central, [new Uint8Array(eo.buffer)]), { type: 'application/zip' });
};

/* ---- audio: PCM, remuestreo y WAV ---- */
U.floatToInt16 = function (f) {
  const o = new Int16Array(f.length);
  for (let i = 0; i < f.length; i++) { let v = f[i]; if (v > 1) v = 1; else if (v < -1) v = -1; o[i] = v < 0 ? v * 32768 : v * 32767; }
  return o;
};
U.resample = function (f, from, to) {
  if (from === to) return f;
  const n = Math.max(1, Math.round(f.length * to / from)), o = new Float32Array(n), r = from / to;
  for (let i = 0; i < n; i++) { const x = i * r, i0 = Math.floor(x), i1 = Math.min(f.length - 1, i0 + 1), t = x - i0; o[i] = f[Math.min(i0, f.length - 1)] * (1 - t) + f[i1] * t; }
  return o;
};
U.wavBytes = function (i16, rate) {
  const n = i16.length * 2, b = new DataView(new ArrayBuffer(44 + n));
  const w = (o, s) => { for (let i = 0; i < s.length; i++) b.setUint8(o + i, s.charCodeAt(i)); };
  w(0, 'RIFF'); b.setUint32(4, 36 + n, true); w(8, 'WAVE'); w(12, 'fmt '); b.setUint32(16, 16, true); b.setUint16(20, 1, true); b.setUint16(22, 1, true);
  b.setUint32(24, rate, true); b.setUint32(28, rate * 2, true); b.setUint16(32, 2, true); b.setUint16(34, 16, true); w(36, 'data'); b.setUint32(40, n, true);
  new Int16Array(b.buffer, 44, i16.length).set(i16);
  return new Uint8Array(b.buffer);
};

/* ---- ID3v2.3 (título, artista, álbum, pista, género, portada) ---- */
U.id3 = function (t) {
  const frames = [];
  const isL1 = s => /^[\u0000-\u00ff]*$/.test(s);
  const text = (id, s) => {
    s = String(s == null ? '' : s); if (!s) return;
    let body;
    if (isL1(s)) { const b = new Uint8Array(s.length + 1); b[0] = 0; for (let i = 0; i < s.length; i++) b[i + 1] = s.charCodeAt(i); body = b; }
    else { const b = new Uint8Array(3 + s.length * 2); b[0] = 1; b[1] = 0xFF; b[2] = 0xFE; for (let i = 0; i < s.length; i++) { b[3 + i * 2] = s.charCodeAt(i) & 255; b[4 + i * 2] = s.charCodeAt(i) >> 8; } body = b; }
    frames.push([id, body]);
  };
  text('TIT2', t.title); text('TPE1', t.artist); text('TPE2', t.artist); text('TALB', t.album);
  if (t.track) text('TRCK', t.total ? t.track + '/' + t.total : String(t.track));
  text('TCON', t.genre || 'Audiobook'); text('TYER', t.year); text('TLAN', t.lang);
  if (t.comment) {
    // codificación 0 (Latin-1): se reduce a ASCII/Latin-1 aproximado
    const s = String(t.comment).replace(/[^\u0020-\u00ff]/g, '?'); const b2 = new Uint8Array(5 + s.length);
    b2[0] = 0; b2.set([0x65, 0x6E, 0x67], 1); b2[4] = 0; for (let i = 0; i < s.length; i++) b2[5 + i] = s.charCodeAt(i);
    frames.push(['COMM', b2]);
  }
  if (t.cover && t.cover.bytes && t.cover.bytes.length) {
    const mime = U.utf8(t.cover.mime || 'image/jpeg');
    const b = new Uint8Array(1 + mime.length + 1 + 1 + 1 + t.cover.bytes.length);
    b[0] = 0; b.set(mime, 1); b[1 + mime.length] = 0; b[2 + mime.length] = 3; b[3 + mime.length] = 0; b.set(t.cover.bytes, 4 + mime.length);
    frames.push(['APIC', b]);
  }
  let size = 0; frames.forEach(f => { size += 10 + f[1].length; });
  const out = new Uint8Array(10 + size);
  out.set([0x49, 0x44, 0x33, 3, 0, 0], 0);
  out[6] = (size >> 21) & 0x7F; out[7] = (size >> 14) & 0x7F; out[8] = (size >> 7) & 0x7F; out[9] = size & 0x7F;
  let p = 10;
  frames.forEach(f => {
    for (let i = 0; i < 4; i++) out[p + i] = f[0].charCodeAt(i);
    const n = f[1].length; out[p + 4] = (n >>> 24) & 255; out[p + 5] = (n >>> 16) & 255; out[p + 6] = (n >>> 8) & 255; out[p + 7] = n & 255;
    out.set(f[1], p + 10); p += 10 + n;
  });
  return out;
};
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · texto: limpieza para voz, frases, trozos, capítulos largos, idioma */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const T = AB.text = {};

T.CPS = 15; // caracteres hablados por segundo a velocidad 1 (aprox. 150-160 palabras/min)
T.estimateSeconds = (chars, speed) => chars / (T.CPS * (speed || 1));

/* ---- números romanos ---- */
const ROM = { I: 1, V: 5, X: 10, L: 50, C: 100, D: 500, M: 1000 };
T.romanToInt = function (s) {
  s = String(s).toUpperCase();
  if (!/^[IVXLCDM]+$/.test(s)) return null;
  let t = 0;
  for (let i = 0; i < s.length; i++) { const v = ROM[s[i]], n = ROM[s[i + 1]] || 0; t += v < n ? -v : v; }
  // validar: reconstruir
  const back = T.intToRoman(t);
  return back === s ? t : null;
};
T.intToRoman = function (n) {
  const m = [[1000, 'M'], [900, 'CM'], [500, 'D'], [400, 'CD'], [100, 'C'], [90, 'XC'], [50, 'L'], [40, 'XL'], [10, 'X'], [9, 'IX'], [5, 'V'], [4, 'IV'], [1, 'I']];
  let r = ''; m.forEach(p => { while (n >= p[0]) { r += p[1]; n -= p[0]; } }); return r;
};
const ORD_M = ['', 'primero', 'segundo', 'tercero', 'cuarto', 'quinto', 'sexto', 'séptimo', 'octavo', 'noveno', 'décimo', 'undécimo', 'duodécimo', 'decimotercero', 'decimocuarto', 'decimoquinto', 'decimosexto', 'decimoséptimo', 'decimoctavo', 'decimonoveno', 'vigésimo'];
const ORD_F = ORD_M.map(s => s.replace(/o$/, 'a'));

/* ---- idioma ---- */
T.detectLang = function (text) {
  const s = ' ' + String(text || '').slice(0, 20000).toLowerCase().replace(/[^a-záéíóúüñàèìòùç]+/g, ' ') + ' ';
  const cnt = (list) => list.reduce((n, w) => n + (s.split(' ' + w + ' ').length - 1), 0);
  const es = cnt(['de', 'la', 'que', 'el', 'en', 'y', 'los', 'se', 'del', 'las', 'por', 'un', 'para', 'con', 'una', 'su', 'al', 'lo', 'como', 'más', 'pero', 'sus', 'le', 'ya', 'o', 'este', 'sí', 'porque', 'esta', 'entre', 'cuando', 'muy', 'sin', 'sobre', 'también', 'me', 'hasta', 'hay', 'donde']);
  const en = cnt(['the', 'of', 'and', 'to', 'in', 'that', 'is', 'was', 'he', 'for', 'it', 'with', 'as', 'his', 'on', 'be', 'at', 'by', 'had', 'not', 'are', 'but', 'from', 'or', 'have', 'an', 'they', 'which', 'you', 'were', 'her', 'she', 'there', 'their', 'what', 'we', 'can', 'if', 'would', 'who']);
  if (es + en < 8) return null;
  return es >= en ? 'es' : 'en';
};
T.langOf = function (code) {
  const c = String(code || '').toLowerCase();
  if (/^(es|spa|esp)/.test(c)) return 'es';
  if (/^(en|eng)/.test(c)) return 'en';
  return null;
};

/* ---- títulos y portadas ---- */
T.cleanTitle = function (t) {
  t = String(t || '').replace(/\s+/g, ' ').replace(/^[#\s]+/, '').trim().replace(/[.\s]+$/, '');
  const letters = t.replace(/[^A-Za-zÁÉÍÓÚÜÑáéíóúüñ]/g, '');
  if (letters.length >= 4 && letters === letters.toUpperCase()) {
    t = t.toLowerCase().replace(/(^|[\s(¿¡"«:–—-])([a-záéíóúüñ])/g, (m, a, b) => a + b.toUpperCase());
    for (let k = 0; k < 2; k++) t = t.replace(/(\S)(\s)(De|Del|La|El|Los|Las|Y|En|A|Un|Una|Con|Por|Para|Al|O|The|Of|And|In|To)(?=\s)/g, (m, x, sp, w) => /[.:¿¡]/.test(x) ? m : x + sp + w.toLowerCase());
  }
  return t.length > 120 ? t.slice(0, 117).trim() + '…' : t;
};
const FRONT = /^(portada|cubierta|cover|title page|portadilla|cr[eé]ditos|copyright|derechos|aviso legal|legal notice|[ií]ndice|tabla de contenidos?|contenidos?|contents|table of contents|dedicatoria|dedication|agradecimientos|acknowledg|sobre el autor|acerca del autor|about the author|about the publisher|colof[oó]n|nota (del|de la) editor|bibliograf|notas|notes|also by|del mismo autor|otros libros|rese[ñn]as|biograf|cr[eé]ditos|licencia|license)/i;
T.isFrontMatter = t => /^\s*(t[ií]tulo|title|portadilla|half title)\s*$/i.test(String(t || '')) || FRONT.test(String(t || '').normalize('NFC').replace(/^[\s\d.\-–—·:]+/, '').trim());

/* ---- limpieza para la voz ---- */
const ES_ABBR = [
  [/\bSr\./g, 'señor'], [/\bSra\./g, 'señora'], [/\bSrta\./g, 'señorita'], [/\bSres\./g, 'señores'], [/\bSras\./g, 'señoras'],
  [/\bDra\./g, 'doctora'], [/\bDr\./g, 'doctor'], [/\bProfa\./g, 'profesora'], [/\bProf\./g, 'profesor'], [/\bUds\./g, 'ustedes'], [/\bUd\./g, 'usted'], [/\bVd\./g, 'usted'], [/\bVds\./g, 'ustedes'],
  [/\bLic\./g, 'licenciado'], [/\bIng\./g, 'ingeniero'], [/\bDña\./g, 'doña'], [/\bSta\./g, 'santa'], [/\bSto\./g, 'santo'], [/\bExcmo\./g, 'excelentísimo'], [/\bIlmo\./g, 'ilustrísimo'], [/\bCía\./g, 'compañía'],
  [/\betc\./gi, 'etcétera'], [/\bp\.\s?ej\./gi, 'por ejemplo'], [/\bpágs\./gi, 'páginas'], [/\bpág\./gi, 'página'], [/\bpp\./g, 'páginas'], [/\bcaps\./gi, 'capítulos'], [/\bcap\./gi, 'capítulo'],
  [/\barts\./gi, 'artículos'], [/\bart\./gi, 'artículo'], [/\bvols\./gi, 'volúmenes'], [/\bvol\./gi, 'volumen'], [/\baprox\./gi, 'aproximadamente'], [/\btel\./gi, 'teléfono'], [/\bavda\./gi, 'avenida'],
  [/\bmáx\./gi, 'máximo'], [/\bmín\./gi, 'mínimo'], [/\bfig\./gi, 'figura'], [/\bej\./gi, 'ejemplo'], [/\bn\.?[º°o]\s?(?=\d)/gi, 'número '], [/\bnúms?\./gi, 'número'],
  [/\bEE\.\s?UU\./g, 'Estados Unidos'], [/\ba\.\s?C\./g, 'antes de Cristo'], [/\bd\.\s?C\./g, 'después de Cristo'], [/\bS\.\s?A\./g, 'sociedad anónima'], [/\bS\.\s?L\./g, 'sociedad limitada']
];
const EN_ABBR = [
  [/\bMr\./g, 'Mister'], [/\bMrs\./g, 'Missus'], [/\bMs\./g, 'Miss'], [/\bDr\./g, 'Doctor'], [/\bProf\./g, 'Professor'], [/\bJr\./g, 'Junior'], [/\bvs\./gi, 'versus'], [/\betc\./gi, 'et cetera'],
  [/\be\.g\./gi, 'for example'], [/\bi\.e\./gi, 'that is'], [/\bNo\.\s?(?=\d)/g, 'number '], [/\bapprox\./gi, 'approximately'], [/\bSt\.\s(?=[A-Z])/g, 'Saint ']
];
const ROMAN_CTX = /(^|[^\p{L}])(cap[ií]tulo|cap\.|libro|tomo|parte|volumen|acto|escena|canto|siglo|fase|art[ií]culo|tema|lecci[oó]n|anexo|ap[eé]ndice|secci[oó]n|chapter|book|part|volume|act|scene|section|appendix)\s+([IVXLCDM]{1,8})(?![\p{L}\p{N}])/giu;
const ROMAN_LINE = /^\s*([IVXLCDM]{1,8})\s*[.:)]?\s*$/;
const ROMAN_NAME = /([A-ZÁÉÍÓÚÑ][a-záéíóúñ]{2,})\s+(XVIII|XVII|XVI|XV|XIV|XIII|XII|XI|IX|VIII|VII|VI|IV|III|II|XX|X|V)(?![\p{L}\p{N}.])/gu;

T.normalizeForSpeech = function (s, lang) {
  lang = lang === 'en' ? 'en' : 'es';
  s = String(s || '').normalize('NFC')
    .replace(/[\u00a0\u2000-\u200a\u202f\u205f\u3000\t]/g, ' ').replace(/[\u00ad\u200b-\u200d\u2060\ufeff]/g, '')
    .replace(/[\u2018\u2019\u02bc]/g, "'").replace(/[\u201c\u201d\u00ab\u00bb\u201e\u2039\u203a"]/g, '')
    .replace(/https?:\/\/\S+|www\.\S+|\b[\w.+-]+@[\w-]+(?:\.[\w-]+)+\b/gi, ' ')
    .replace(/\[\s*\d{1,3}(?:\s*[,-–]\s*\d{1,3})*\s*\]/g, '')
    .replace(/[*_#~^|\\]+/g, ' ').replace(/[•·●▪■□◦►]/g, ' ');
  // símbolos
  const unit = lang === 'es' ? { pct: ' por ciento', eur: ' euros', usd: ' dólares', gbp: ' libras', deg: ' grados', amp: ' y ', plus: ' más ', times: ' por ', div: ' entre ', eq: ' igual a ' }
    : { pct: ' percent', eur: ' euros', usd: ' dollars', gbp: ' pounds', deg: ' degrees', amp: ' and ', plus: ' plus ', times: ' times ', div: ' divided by ', eq: ' equals ' };
  s = s.replace(/(\d)\s*%/g, '$1' + unit.pct).replace(/%/g, unit.pct)
    .replace(/(\d(?:[.,]\d+)?)\s*€/g, '$1' + unit.eur).replace(/€\s*(\d[\d.,]*)/g, '$1' + unit.eur)
    .replace(/(\d(?:[.,]\d+)?)\s*\$/g, '$1' + unit.usd).replace(/\$\s*(\d[\d.,]*)/g, '$1' + unit.usd)
    .replace(/£\s*(\d[\d.,]*)/g, '$1' + unit.gbp)
    .replace(/(\d)\s*[º°]\s*C\b/g, '$1' + unit.deg + (lang === 'es' ? ' centígrados' : ' Celsius')).replace(/(\d)\s*°/g, '$1' + unit.deg)
    .replace(/\s&\s/g, unit.amp).replace(/(\d)\s*\+\s*(\d)/g, '$1' + unit.plus + '$2').replace(/(\d)\s*[×x]\s*(\d)/g, '$1' + unit.times + '$2')
    .replace(/(\d)\s*÷\s*(\d)/g, '$1' + unit.div + '$2').replace(/(\d)\s*=\s*(\d)/g, '$1' + unit.eq + '$2');
  // abreviaturas
  (lang === 'es' ? ES_ABBR : EN_ABBR).forEach(r => { s = s.replace(r[0], r[1]); });
  if (lang === 'es') {
    s = s.replace(/\bD\.\s+(?=[A-ZÁÉÍÓÚÑ])/g, 'don ');
    // ordinales 1.º 2.ª 3.er
    s = s.replace(/(\d{1,2})\s*\.?\s*(º|ª|\.?er\b|\.?o\b(?=\s|$))/g, (m, n, suf) => {
      n = parseInt(n, 10); const fem = suf === 'ª';
      if (n >= 1 && n <= 20) { if (/er/.test(suf)) return n === 1 ? 'primer' : n === 3 ? 'tercer' : String(n); return (fem ? ORD_F : ORD_M)[n]; }
      return String(n);
    });
    s = s.replace(/(\d)(?:\s*\.\s*)?(?:º|ª)/g, '$1');
    // miles: 1.234.567 -> 1234567 (también con espacio)
    for (let i = 0; i < 3; i++) s = s.replace(/(^|[^\d.,])(\d{1,3})((?:[. ]\d{3})+)(?![\d]|[.,]\d)/g, (m, a, b, c) => a + b + c.replace(/[. ]/g, ''));
  } else {
    for (let i = 0; i < 3; i++) s = s.replace(/(^|[^\d.,])(\d{1,3})((?:,\d{3})+)(?!\d)/g, (m, a, b, c) => a + b + c.replace(/,/g, ''));
  }
  // romanos con contexto (capítulo IV, siglo XIX) y nombres propios (Felipe II)
  s = s.replace(ROMAN_CTX, (m, pre, w, r) => { const n = T.romanToInt(r); return n ? pre + w + ' ' + n : m; });
  if (lang === 'es') s = s.replace(ROMAN_NAME, (m, name, r) => { const n = T.romanToInt(r); return n && n <= 20 ? name + ' ' + ORD_M[n] : m; });
  // guiones de diálogo y rangos
  s = s.replace(/(\d)\s*[–—-]\s*(\d)/g, '$1' + (lang === 'es' ? ' a ' : ' to ') + '$2');
  s = s.replace(/^\s*[—–-]+\s*/, '').replace(/([.!?…])\s*[—–]+\s*/g, '$1 ').replace(/\s*[—–]+\s*/g, ', ').replace(/,\s*,/g, ',').replace(/,\s*([.!?;:…])/g, '$1').replace(/([¿¡])\s*,\s*/g, '$1');
  s = s.replace(/\.{4,}/g, '...').replace(/…/g, '...').replace(/([!?]){2,}/g, '$1').replace(/([,;:])\1+/g, '$1');
  // MAYÚSCULAS SOSTENIDAS -> minúsculas con inicial
  const letters = s.replace(/[^A-Za-zÁÉÍÓÚÜÑáéíóúüñ]/g, '');
  if (letters.length >= 8 && letters === letters.toUpperCase()) { s = s.toLowerCase(); s = s.replace(/(^|[.!?]\s+)([a-záéíóúüñ])/g, (m, a, b) => a + b.toUpperCase()); }
  return s.replace(/\s+/g, ' ').replace(/\s+([,.;:!?])/g, '$1').trim();
};

/* ---- frases ---- */
const ABBR_KEEP = /(?:^|[\s(])[A-ZÁÉÍÓÚÑ]\.$/; // inicial suelta: "J."
T.splitSentences = function (p) {
  const out = []; let start = 0;
  const re = /([.!?]+|\.{3})(["'»”)\]]*)(\s+)(?=[A-ZÁÉÍÓÚÑÜ¿¡"«“(\d—-]|[a-z]{0})/g;
  let m;
  while ((m = re.exec(p))) {
    const end = m.index + m[1].length + m[2].length;
    const head = p.slice(start, end);
    if (m[1] === '.' && ABBR_KEEP.test(head)) continue;
    out.push(head.trim()); start = m.index + m[0].length;
  }
  const rest = p.slice(start).trim(); if (rest) out.push(rest);
  return out.filter(Boolean);
};
function splitLongSentence(s, max) {
  if (s.length <= max) return [s];
  const out = []; let cur = s;
  while (cur.length > max) {
    let cut = -1;
    const win = cur.slice(0, max + 1);
    for (const re of [/[;:]\s/g, /,\s/g, /\s(?:y|e|o|u|pero|aunque|porque|que|and|but|or|because)\s/g, /\s/g]) {
      let m, last = -1; re.lastIndex = 0;
      while ((m = re.exec(win))) if (m.index > max * 0.35) last = m.index + (/^\s/.test(m[0]) ? 0 : m[0].length - (m[0].endsWith(' ') ? 1 : 0));
      if (last > 0) { cut = last; break; }
    }
    if (cut <= 0) cut = max;
    out.push(cur.slice(0, cut).trim()); cur = cur.slice(cut).trim();
  }
  if (cur) out.push(cur);
  return out.filter(Boolean);
}

/* Convierte el texto de un capítulo (párrafos separados por línea en blanco; los títulos empiezan por "# ")
   en una lista de trozos [{t, p, r}] con la pausa (segundos) que sigue a cada uno y la voz (r: 'n' narrador, 'd' diálogo).
   o.pron = diccionario compilado (T.pronCompile); o.dlg = separar narrador y diálogos. */
T.chunkChapter = function (text, o) {
  o = o || {}; const lang = o.lang === 'en' ? 'en' : 'es', MAX = o.max || 240, MERGE = o.merge || 150;
  const chunks = [], PR = o.pron && o.pron.apply ? o.pron.apply : (x => x);
  const pausa = { frase: 0.3, parrafo: 0.65, titulo: 0.95, dlg: 0.45, cambio: 0.18 };
  const paras = String(text || '').split(/\n{2,}/).map(x => x.trim()).filter(Boolean);
  const hy = !!o.dlg && lang !== 'en' && paras.filter(p => /^-\s?[¿¡A-Za-zÁÉÍÓÚÑáéíóúñ"«]/.test(p)).length >= 3;
  if (o.title) {
    const norm = x => String(x).toLowerCase().replace(/[^a-z0-9áéíóúüñ]+/g, '');
    const h0 = paras.length && /^#\s/.test(paras[0]) ? norm(paras[0].replace(/^#\s+/, '')) : '';
    const tn = norm(o.title);
    if (!(h0 && (h0 === tn || h0.indexOf(tn) >= 0 || tn.indexOf(h0) >= 0)) && o.announce !== false) {
      const t = T.normalizeForSpeech(PR(o.title), lang); if (t) chunks.push({ t: /[.!?:]$/.test(t) ? t : t + '.', p: pausa.titulo, r: 'n' });
    }
  }
  /* trocea un texto ya limpio en trozos de la voz «role»; el último lleva la pausa «last» */
  const addText = (t, role, last) => {
    const sents = [], start = chunks.length;
    T.splitSentences(t).forEach(s => splitLongSentence(s, MAX).forEach(x => { if (/[\p{L}\p{N}]/u.test(x)) sents.push(x); }));
    let cur = '';
    const flush = pp => { if (cur) { chunks.push({ t: cur, p: pp, r: role }); cur = ''; } };
    sents.forEach((s, i) => {
      if (cur && (cur.length + 1 + s.length) > MERGE) flush(pausa.frase);
      cur = cur ? cur + ' ' + s : s;
      if (cur.length >= MERGE * 0.8) flush(i === sents.length - 1 ? last : pausa.frase);
    });
    if (cur) flush(last);
    if (chunks.length > start) chunks[chunks.length - 1].p = last;
  };
  paras.forEach(par => {
    const head = /^#\s/.test(par), raw = PR(par.replace(/^#\s+/, ''));
    if (head) { const t = T.normalizeForSpeech(raw, lang); if (t && /[\p{L}\p{N}]/u.test(t)) chunks.push({ t: /[.!?:]$/.test(t) ? t : t + '.', p: pausa.titulo, r: 'n' }); return; }
    const segs = o.dlg ? T.splitDialogue(raw, lang, { hy }) : null;
    if (segs) {
      const n0 = chunks.length;
      segs.forEach((sg, k) => { const t = T.normalizeForSpeech(sg.t, lang); if (t && /[\p{L}\p{N}]/u.test(t)) addText(t, sg.r, pausa.cambio); });
      if (chunks.length > n0) chunks[chunks.length - 1].p = segs[segs.length - 1].r === 'd' ? pausa.dlg : pausa.parrafo;
      return;
    }
    const t = T.normalizeForSpeech(raw, lang); if (!t || !/[\p{L}\p{N}]/u.test(t)) return;
    addText(t, 'n', pausa.parrafo);
  });
  return chunks;
};


/* ---- diccionario de pronunciación (siglas y nombres propios) ---- */
const LET_ES = { a: 'a', b: 'be', c: 'ce', d: 'de', e: 'e', f: 'efe', g: 'ge', h: 'hache', i: 'i', j: 'jota', k: 'ka', l: 'ele', m: 'eme', n: 'ene', 'ñ': 'eñe', o: 'o', p: 'pe', q: 'cu', r: 'erre', s: 'ese', t: 'te', u: 'u', v: 'uve', w: 'uve doble', x: 'equis', y: 'i griega', z: 'zeta' };
const LET_EN = { a: 'ay', b: 'bee', c: 'see', d: 'dee', e: 'ee', f: 'eff', g: 'jee', h: 'aitch', i: 'eye', j: 'jay', k: 'kay', l: 'ell', m: 'em', n: 'en', o: 'oh', p: 'pee', q: 'cue', r: 'are', s: 'ess', t: 'tee', u: 'you', v: 'vee', w: 'double you', x: 'ex', y: 'why', z: 'zee' };
const DIACR = new RegExp('[' + String.fromCharCode(0x300) + '-' + String.fromCharCode(0x36f) + ']', 'g');
/* «BBVA» → «be be uve a» */
T.spellLetters = function (w, lang) {
  const map = lang === 'en' ? LET_EN : LET_ES, out = [];
  String(w).toLowerCase().split('').forEach(c => { const b = c === 'ñ' ? c : c.normalize('NFD').replace(DIACR, ''); if (map[b]) out.push(map[b]); });
  return out.join(' ');
};
/* diccionario básico: siglas frecuentes cuya lectura automática suele fallar */
T.PRON_BUILTIN = {
  es: [['ONU', 'onu'], ['OTAN', 'otan'], ['UE', 'u e'], ['FMI', 'efe eme i'], ['PIB', 'pib'], ['IVA', 'iva'], ['IRPF', 'i erre pe efe'], ['DNI', 'de ene i'], ['NIE', 'ene i e'], ['BCE', 'be ce e'], ['PP', 'pe pe'], ['PSOE', 'pesoé'], ['RAE', 'erre a e'], ['UNESCO', 'unesco'], ['UNICEF', 'unicef'], ['NASA', 'nasa'], ['CIA', 'cía'], ['FBI', 'efe be i'], ['ONG', 'o ene ge'], ['OVNI', 'ovni'], ['TV', 'te uve'], ['PDF', 'pe de efe'], ['USB', 'u ese be'], ['ADN', 'a de ene'], ['ARN', 'a erre ene'], ['VIH', 'uve i hache'], ['SIDA', 'sida'], ['UCI', 'uci'], ['AVE', 'ave'], ['RENFE', 'renfe'], ['BBVA', 'be be uve a'], ['IBM', 'i be eme'], ['GPS', 'ge pe ese'], ['URL', 'u erre ele'], ['ISBN', 'i ese be ene'], ['UNED', 'uned'], ['INE', 'i ene e'], ['CNMV', 'ce ene eme uve'], ['BOE', 'boe'], ['OMS', 'o eme ese'], ['FIFA', 'fifa'], ['UEFA', 'uefa'], ['PYME', 'pime'], ['SMS', 'ese eme ese'], ['DJ', 'di yei'], ['Wi-Fi', 'guifi'], ['WiFi', 'guifi'], ['e-mail', 'imeil'], ['email', 'imeil']],
  en: [['FBI', 'F B I'], ['CIA', 'C I A'], ['NASA', 'nasa'], ['UK', 'U K'], ['USA', 'U S A'], ['TV', 'T V'], ['DNA', 'D N A'], ['PDF', 'P D F'], ['NATO', 'nato'], ['AI', 'A I'], ['CEO', 'C E O'], ['HIV', 'H I V'], ['GPS', 'G P S'], ['USB', 'U S B'], ['URL', 'U R L'], ['IBM', 'I B M'], ['BBC', 'B B C'], ['ISBN', 'I S B N'], ['OK', 'okay']]
};
const escRe = s => String(s).replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
/* Compila una lista de entradas {from, to, cs} (la primera que coincide manda). Devuelve {apply(texto), n} o null si no hay entradas */
T.pronCompile = function (entries) {
  const exact = new Map(), ci = new Map(), terms = [];
  (entries || []).forEach(e => {
    if (!e || e.from == null || e.to == null) return; const f = String(e.from).trim(); if (!f) return; const to = String(e.to).trim();
    if (e.cs === false) { if (!ci.has(f.toLowerCase())) { ci.set(f.toLowerCase(), to); terms.push(f); } } else if (!exact.has(f)) { exact.set(f, to); terms.push(f); }
  });
  if (!terms.length) return null;
  const uniq = Array.from(new Set(terms)).sort((a, b) => b.length - a.length);
  const re = new RegExp('(^|[^\\p{L}\\p{N}_])(' + uniq.map(escRe).join('|') + ')(s?)(?![\\p{L}\\p{N}_])', 'giu');
  return {
    n: uniq.length,
    apply: function (s) {
      return String(s).replace(re, (m, pre, term, suf) => {
        let to = exact.get(term); if (to == null) to = ci.get(term.toLowerCase());
        if (to == null || (suf === 'S' && exact.has(term))) return m; // «ONUS» en mayúsculas no es plural de «ONU»
        return pre + to + suf;
      });
    }
  };
};
/* Entradas efectivas de un libro: propias del libro > globales > diccionario básico */
T.pronEntries = function (own, glob, builtin, lang) {
  const out = []; (own || []).forEach(e => out.push(e)); (glob || []).forEach(e => out.push(e));
  if (builtin !== false) ((T.PRON_BUILTIN[lang === 'en' ? 'en' : 'es']) || []).forEach(p => out.push({ from: p[0], to: p[1], cs: true }));
  return out;
};
/* Busca siglas y nombres propios que conviene revisar. paras: textos; known: {minúscula: true} de términos ya definidos */
T.pronCandidates = function (texts, lang, known) {
  known = known || {}; const acr = {}, nm = {}, low = {};
  const AC = /(^|[^\p{L}\p{N}_])([A-ZÁÉÍÓÚÑ]{2,8})(?![\p{L}\p{N}_])/gu, WORD = /\p{L}+/gu, SENT = /[.!?…:¿¡—–«“"(\-\n]/;
  texts.forEach(tx => String(tx).split(/\n{2,}/).forEach(p => {
    p = p.trim(); if (!p || /^#\s/.test(p)) return;
    const letters = p.replace(/[^A-Za-zÁÉÍÓÚÜÑáéíóúüñ]/g, ''); if (letters.length >= 6 && letters === letters.toUpperCase()) return;
    let m; AC.lastIndex = 0;
    while ((m = AC.exec(p))) { const t = m[2]; if (!known[t.toLowerCase()] && T.romanToInt(t) == null) acr[t] = (acr[t] || 0) + 1; }
    WORD.lastIndex = 0;
    while ((m = WORD.exec(p))) {
      const w = m[0];
      if (w === w.toLowerCase()) { low[w] = 1; continue; }
      if (w.length < 3 || w === w.toUpperCase() || !/^[A-ZÁÉÍÓÚÑ]/.test(w)) continue;
      let k = m.index - 1; while (k >= 0 && p[k] === ' ') k--;
      if (k < 0 || SENT.test(p[k])) continue;
      nm[w] = (nm[w] || 0) + 1;
    }
  }));
  const FOREIGN = /(k|w|th|sh|ph|ck|gh|ee|oo|ou|ow|ew|ae|tz|zh|ione$|eau|ieu|oux|ault|[bcdfghjklmnpqrstvwxz]{3,})/i, ODD_END = /[bcfghkmpqtvwy]$/i;
  const acrL = Object.keys(acr).filter(t => acr[t] >= 2).sort((a, b) => acr[b] - acr[a]).slice(0, 25).map(t => ({ t, n: acr[t], guess: T.spellLetters(t, lang) }));
  const nmL = Object.keys(nm).filter(t => !low[t.toLowerCase()] && !known[t.toLowerCase()]).map(t => ({ t, n: nm[t], foreign: FOREIGN.test(t) || ODD_END.test(t) })).filter(x => lang === 'es' ? (x.foreign && x.n >= 2) : x.n >= 4) // en español solo los de aspecto extranjero (los nombres españoles ya se leen bien)
    .sort((a, b) => (b.foreign - a.foreign) || (b.n - a.n)).slice(0, 25);
  return { acr: acrL, names: nmL };
};

/* ---- diálogo y narración ---- */
/* Divide un párrafo en trozos {r:'n'|'d', t}: 'd' = habla de un personaje (raya —, comillas «», “” o ""), 'n' = narrador. Devuelve null si no hay diálogo. */
T.splitDialogue = function (par, lang, opt) {
  opt = opt || {}; par = String(par || ''); const segs = [];
  const push = (r, t) => { t = t.replace(/\s+/g, ' ').trim(); if (t) segs.push({ r, t }); };
  const isL = ch => !!ch && /[\p{L}\p{N}]/u.test(ch);
  const finish = () => {
    const m = []; segs.forEach(s => { if (m.length && m[m.length - 1].r === s.r) m[m.length - 1].t += ' ' + s.t; else m.push({ r: s.r, t: s.t }); });
    m.forEach((s, i) => { if (!/[.!?…,;:]["»”)]*$/.test(s.t)) s.t += i < m.length - 1 ? ',' : '.'; });
    return m.some(s => s.r === 'd') ? m : null;
  };
  if (lang !== 'en' && (opt.hy ? /^\s*[—–―-]/ : /^\s*[—–―]/).test(par)) {
    const s = par.replace(/^\s*[—–―-]\s*/, ''); let role = 'd', cur = '', first = true;
    const flush = () => { let t = cur; if (role === 'd' && !first) t = t.replace(/^\s*[.,;:]+\s*/, ''); push(role, t); first = false; cur = ''; };
    for (let i = 0; i < s.length; i++) {
      const c = s[i]; let tog = false;
      if (c === '—' || c === '―') tog = true; else if (c === '–' || (c === '-' && opt.hy)) tog = !(isL(s[i - 1]) && isL(s[i + 1]));
      if (tog) { flush(); role = role === 'd' ? 'n' : 'd'; } else cur += c;
    }
    flush(); return finish();
  }
  const nStraight = (par.match(/"/g) || []).length, OPEN = { '«': '»', '“': '”', '"': '"' };
  const isSpeech = t => { if (t.length < 12) return false; const w = t.split(/\s+/); if (w.length < 4 && !/[.!?…,]$/.test(t)) return false; return !w.filter(x => x.length > 3).every(x => /^[A-ZÁÉÍÓÚÑ]/.test(x)) || /[.!?…,]$/.test(t); };
  let i = 0, cur = '', found = false;
  while (i < par.length) {
    const c = par[i], close = OPEN[c];
    if (close && !(c === '"' && nStraight % 2)) {
      let j = -1;
      if (c === '«') { let dep = 1; for (let k = i + 1; k < par.length; k++) { if (par[k] === '«') dep++; else if (par[k] === '»' && --dep === 0) { j = k; break; } } } else j = par.indexOf(close, i + 1);
      if (j > i) { const inner = par.slice(i + 1, j).trim(); if (isSpeech(inner)) { push('n', cur); cur = ''; push('d', inner); found = true; i = j + 1; continue; } }
    }
    cur += c; i++;
  }
  if (!found) return null; push('n', cur); return finish();
};
/* Cuánto del texto es diálogo: {share, lines, dChars, total} */
T.dialogueStats = function (texts, lang) {
  let d = 0, tot = 0, lines = 0; const all = [];
  texts.forEach(tx => String(tx).split(/\n{2,}/).forEach(p => { p = p.trim(); if (p && !/^#\s/.test(p)) all.push(p); }));
  const hy = lang !== 'en' && all.filter(p => /^-\s?[¿¡A-Za-zÁÉÍÓÚÑáéíóúñ"«]/.test(p)).length >= 3;
  all.forEach(p => { tot += p.length; const s = T.splitDialogue(p, lang, { hy }); if (s) s.forEach(x => { if (x.r === 'd') { d += x.t.length; lines++; } }); });
  return { dChars: d, total: tot, lines, share: tot ? d / tot : 0 };
};

/* Parte un texto largo en trozos de tamaño parecido cortando entre párrafos */
T.splitLongText = function (text, maxChars) {
  const paras = String(text).split(/\n{2,}/);
  const total = paras.reduce((n, p) => n + p.length + 2, 0);
  if (total <= maxChars) return [String(text)];
  const n = Math.ceil(total / maxChars), target = total / n;
  const parts = []; let cur = [], len = 0;
  paras.forEach((p, i) => {
    cur.push(p); len += p.length + 2;
    if (len >= target && parts.length < n - 1 && i < paras.length - 1) { parts.push(cur.join('\n\n')); cur = []; len = 0; }
  });
  if (cur.length) parts.push(cur.join('\n\n'));
  return parts;
};
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · HTML a texto y lector de EPUB (EPUB 2 y 3) */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const U = AB.util, T = AB.text;
const H = AB.html = {};

/* ---- HTML -> texto con párrafos y marcas de posición ---- */
const BLOCK = new Set('address article aside blockquote body dd details div dl dt fieldset figcaption figure footer form header hr li main nav ol p pre section table tr ul caption center'.split(' '));
const SKIP = new Set('script style head title svg math img audio video object canvas noscript rt rp template iframe select button'.split(' '));
const SKIP_TYPES = /\b(footnotes?|endnotes?|rearnotes?|noteref|pagebreak|page-list|landmarks|toc|doc-pagebreak|doc-footnote|doc-endnote|doc-noteref|doc-toc|doc-pagelist)\b/i;
H.toText = function (node) {
  const out = []; let total = 0, cur = '', firstHeading = '';
  const anchors = {};
  const flush = () => {
    const t = cur.replace(/\s+/g, ' ').trim(); cur = '';
    if (t) { out.push(t); total += t.length + 2; }
  };
  const mark = id => { if (id && !(id in anchors)) anchors[id] = total; };
  const walk = el => {
    if (el.nodeType === 3) { cur += el.nodeValue; return; }
    if (el.nodeType !== 1) return;
    const tag = (el.localName || el.nodeName).toLowerCase();
    if (SKIP.has(tag)) return;
    if (el.hasAttribute && (el.hasAttribute('hidden') || /display\s*:\s*none/i.test(el.getAttribute('style') || ''))) return;
    const et = (el.getAttribute && (el.getAttribute('epub:type') || el.getAttribute('role') || '')) || '';
    if (et && SKIP_TYPES.test(et)) return;
    if (tag === 'sup' && /^\s*[\[(]?\s*(?:\d{1,3}|[*†‡]+)\s*[\])]?\s*$/.test(el.textContent || '')) return;
    const id = el.getAttribute && (el.getAttribute('id') || el.getAttribute('name'));
    const isBlock = BLOCK.has(tag), isHead = /^h[1-6]$/.test(tag);
    if (isBlock || isHead) flush();
    if (id) mark(id);
    if (isHead) {
      const sub = []; // texto del encabezado
      const save = cur; cur = '';
      for (let c = el.firstChild; c; c = c.nextSibling) walk(c);
      const t = cur.replace(/\s+/g, ' ').trim(); cur = save;
      if (t) { if (!firstHeading) firstHeading = t; out.push('# ' + t); total += t.length + 4; }
      return;
    }
    if (tag === 'br') { cur += ' '; return; }
    if (tag === 'td' || tag === 'th') { for (let c = el.firstChild; c; c = c.nextSibling) walk(c); cur += ' '; return; }
    for (let c = el.firstChild; c; c = c.nextSibling) walk(c);
    if (isBlock) flush();
  };
  walk(node);
  flush();
  return { text: out.join('\n\n'), anchors, firstHeading };
};
H.parse = function (str, type) {
  const p = new DOMParser();
  let d = p.parseFromString(str, type || 'text/html');
  if ((type || '').indexOf('xml') >= 0 && d.getElementsByTagName('parsererror').length) d = p.parseFromString(str, 'text/html');
  return d;
};

/* ---- EPUB ---- */
const E = AB.epub = {};
const lname = el => (el.localName || el.nodeName || '').toLowerCase().replace(/^.*:/, '');
const dirOf = p => p.indexOf('/') >= 0 ? p.slice(0, p.lastIndexOf('/') + 1) : '';
function dec(s) { try { return decodeURIComponent(s); } catch (e) { return s; } }
function joinPath(base, href) {
  href = dec(String(href || '').split('#')[0]);
  if (!href) return '';
  const parts = (href.startsWith('/') ? href.slice(1) : base + href).split('/'), out = [];
  parts.forEach(s => { if (s === '..') out.pop(); else if (s !== '.' && s !== '') out.push(s); });
  return out.join('/');
}
const frag = href => { const i = String(href || '').indexOf('#'); return i >= 0 ? dec(String(href).slice(i + 1)) : ''; };
const byName = (doc, name) => { name = name.toLowerCase(); return Array.from(doc.getElementsByTagName('*')).filter(e => lname(e) === name); };
const txt = el => (el ? (el.textContent || '').replace(/\s+/g, ' ').trim() : '');

E.read = async function (u8, hooks) {
  hooks = hooks || {};
  const zip = U.readZip(u8);
  const warnings = [];
  let opfPath = '';
  if (zip.has('META-INF/container.xml')) {
    const c = H.parse(U.decode(await zip.get('META-INF/container.xml')), 'application/xml');
    const rf = byName(c, 'rootfile')[0]; if (rf) opfPath = rf.getAttribute('full-path') || '';
  }
  if (!opfPath || !zip.has(opfPath)) opfPath = zip.names.find(n => /\.opf$/i.test(n)) || '';
  if (!opfPath) throw new Error('No encuentro el contenido del EPUB (falta el archivo .opf).');
  const base = dirOf(opfPath);
  const opf = H.parse(U.decode(await zip.get(opfPath)), 'application/xml');
  const meta = { title: '', author: '', lang: '' };
  const md = byName(opf, 'metadata')[0] || opf;
  const mt = byName(md, 'title')[0]; meta.title = txt(mt);
  meta.author = byName(md, 'creator').slice(0, 2).map(txt).filter(Boolean).join(', ');
  meta.lang = txt(byName(md, 'language')[0]);
  const manifest = {}, mItems = [];
  byName(opf, 'item').forEach(it => {
    const o = { id: it.getAttribute('id'), href: it.getAttribute('href') || '', type: it.getAttribute('media-type') || '', props: it.getAttribute('properties') || '' };
    o.path = joinPath(base, o.href); manifest[o.id] = o; mItems.push(o);
  });
  const spineEl = byName(opf, 'spine')[0];
  const spine = spineEl ? byName(spineEl, 'itemref').map(r => manifest[r.getAttribute('idref')]).filter(Boolean) : [];
  const isDoc = it => /x?html/i.test(it.type) || /\.(x?html?)$/i.test(it.path);
  const docs = spine.filter(isDoc).filter(it => zip.has(it.path));
  if (!docs.length) throw new Error('El EPUB no contiene capítulos legibles.');
  // ---- texto de todo el libro, con posiciones de cada archivo y de cada ancla
  let all = ''; const fileStart = {}, anchorPos = {}, fileFirstHead = {};
  for (let i = 0; i < docs.length; i++) {
    const it = docs[i];
    let s; try { s = U.decode(await zip.get(it.path)); } catch (e) { warnings.push('No se pudo leer ' + it.path); continue; }
    const doc = H.parse(s, 'application/xhtml+xml');
    const r = H.toText(doc.body || doc.documentElement);
    const start = all.length + (all ? 2 : 0);
    fileStart[it.path] = start; fileFirstHead[it.path] = r.firstHeading;
    Object.keys(r.anchors).forEach(id => { anchorPos[it.path + '#' + id] = start + r.anchors[id]; });
    if (r.text) all += (all ? '\n\n' : '') + r.text;
    if (i % 6 === 5) { if (hooks.progress) hooks.progress(i + 1, docs.length); await U.tick(); }
  }
  if (all.replace(/\s/g, '').length < 200) throw new Error('El EPUB casi no tiene texto (¿son imágenes o está protegido?).');
  // ---- índice (nav EPUB3 o ncx EPUB2)
  const entries = [];
  const navItem = mItems.find(it => /\bnav\b/.test(it.props) && zip.has(it.path));
  if (navItem) {
    try {
      const nd = H.parse(U.decode(await zip.get(navItem.path)), 'application/xhtml+xml');
      const navs = byName(nd, 'nav');
      const nav = navs.find(n => /toc/i.test(n.getAttribute('epub:type') || n.getAttribute('type') || '')) || navs[0];
      const nb = dirOf(navItem.path);
      const walkOl = (ol, depth) => {
        Array.from(ol.children).forEach(li => {
          if (lname(li) !== 'li') return;
          const a = Array.from(li.children).find(c => lname(c) === 'a' || lname(c) === 'span');
          if (a && lname(a) === 'a' && a.getAttribute('href')) entries.push({ title: txt(a), path: joinPath(nb, a.getAttribute('href')), frag: frag(a.getAttribute('href')), depth });
          else if (a) entries.push({ title: txt(a), path: '', frag: '', depth });
          const sub = Array.from(li.children).find(c => lname(c) === 'ol'); if (sub) walkOl(sub, depth + 1);
        });
      };
      if (nav) { const ol = byName(nav, 'ol')[0]; if (ol) walkOl(ol, 0); }
    } catch (e) { warnings.push('El índice (nav) no se pudo leer.'); }
  }
  if (entries.filter(e => e.path).length < 2) {
    entries.length = 0;
    const ncxId = spineEl && spineEl.getAttribute('toc');
    const ncxItem = (ncxId && manifest[ncxId]) || mItems.find(it => /ncx/i.test(it.type));
    if (ncxItem && zip.has(ncxItem.path)) {
      try {
        const nd = H.parse(U.decode(await zip.get(ncxItem.path)), 'application/xml'); const nb = dirOf(ncxItem.path);
        const walkNp = (el, depth) => {
          Array.from(el.children).forEach(np => {
            if (lname(np) !== 'navpoint') return;
            const lab = txt(byName(np, 'text')[0]); const ct = Array.from(np.children).find(c => lname(c) === 'content');
            const src = ct && ct.getAttribute('src');
            if (src) entries.push({ title: lab, path: joinPath(nb, src), frag: frag(src), depth });
            walkNp(np, depth + 1);
          });
        };
        const nm = byName(nd, 'navmap')[0]; if (nm) walkNp(nm, 0);
      } catch (e) { warnings.push('El índice (ncx) no se pudo leer.'); }
    }
  }
  // ---- capítulos
  let chapters = [];
  const pos = en => {
    if (!en.path || !(en.path in fileStart)) return -1;
    if (en.frag && (en.path + '#' + en.frag) in anchorPos) return anchorPos[en.path + '#' + en.frag];
    return fileStart[en.path];
  };
  const marks = entries.map(en => ({ title: T.cleanTitle(en.title), off: pos(en), depth: en.depth })).filter(m => m.off >= 0 && m.title);
  // varias entradas en la misma posición: nos quedamos con la última (la más específica)
  const uniq = [];
  marks.sort((a, b) => a.off - b.off).forEach(m => { if (uniq.length && uniq[uniq.length - 1].off === m.off) uniq[uniq.length - 1] = m; else uniq.push(m); });
  if (uniq.length >= 2) {
    const pre = all.slice(0, uniq[0].off).trim();
    if (pre.length > 80) chapters.push({ title: 'Inicio', text: pre, front: true });
    uniq.forEach((m, i) => { chapters.push({ title: m.title, text: all.slice(m.off, i + 1 < uniq.length ? uniq[i + 1].off : all.length).trim() }); });
  } else {
    // sin índice utilizable: un capítulo por archivo con texto suficiente
    docs.forEach((it, i) => {
      const a = fileStart[it.path]; if (a == null) return;
      let b = all.length; for (let j = i + 1; j < docs.length; j++) if (fileStart[docs[j].path] != null) { b = fileStart[docs[j].path]; break; }
      const t = all.slice(a, b).trim(); if (!t) return;
      chapters.push({ title: fileFirstHead[it.path] ? T.cleanTitle(fileFirstHead[it.path]) : '', text: t, small: t.length < 1200 });
    });
    const merged = [];
    chapters.forEach(c => { if (c.small && merged.length) merged[merged.length - 1].text += '\n\n' + c.text; else merged.push(c); });
    let n = 0; chapters = merged.map(c => { n++; return { title: c.title || 'Sección ' + n, text: c.text }; });
    if (chapters.length === 1 && !entries.length) warnings.push('El EPUB no tiene índice: se ha tratado como un solo capítulo.');
  }
  chapters = tidyChapters(chapters);
  // ---- portada
  let cover = null;
  try {
    let ci = null;
    const mc = byName(opf, 'meta').find(m => m.getAttribute('name') === 'cover');
    if (mc) ci = manifest[mc.getAttribute('content')];
    if (!ci) ci = mItems.find(it => /cover-image/.test(it.props));
    if (!ci) ci = mItems.find(it => /^image\//.test(it.type) && /cover/i.test(it.id + ' ' + it.href));
    if (ci && zip.has(ci.path) && /^image\//.test(ci.type || 'image/')) cover = { bytes: await zip.get(ci.path), mime: ci.type || 'image/jpeg' };
  } catch (e) { /* sin portada */ }
  return { format: 'EPUB', meta, cover, chapters, warnings };
};

/* Une capítulos casi vacíos (separadores de parte) con el siguiente y marca preliminares */
function tidyChapters(list) {
  const res = [];
  for (let i = 0; i < list.length; i++) {
    const c = list[i];
    const body = c.text.replace(/^#\s.*$/gm, '').replace(/\s+/g, ' ').trim();
    if (body.length < 60 && i + 1 < list.length && !c.front) { // solo título: se antepone al siguiente
      const next = list[i + 1]; next.text = (c.text.indexOf('# ') === 0 ? c.text : '# ' + c.title) + '\n\n' + next.text; continue;
    }
    if (c.text.replace(/\s/g, '').length < 15) continue;
    res.push(c);
  }
  res.forEach(c => { c.front = !!c.front || T.isFrontMatter(c.title); });
  return res;
}
H.tidyChapters = tidyChapters;
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · lector de MOBI / AZW / AZW3 sin DRM (PalmDOC) y texto plano */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const U = AB.util, T = AB.text, H = AB.html;
const M = AB.mobi = {};

const u16 = (d, o) => (d[o] << 8) | d[o + 1];
const u32 = (d, o) => ((d[o] << 24) | (d[o + 1] << 16) | (d[o + 2] << 8) | d[o + 3]) >>> 0;

/* LZ77 de PalmDOC */
M.palmDecompress = function (d) {
  const out = []; let i = 0; const n = d.length;
  while (i < n) {
    const c = d[i++];
    if (c === 0 || (c >= 9 && c <= 0x7F)) out.push(c);
    else if (c <= 8) { for (let k = 0; k < c && i < n; k++) out.push(d[i++]); }
    else if (c >= 0xC0) { out.push(0x20, c ^ 0x80); }
    else {
      if (i >= n) break;
      const m = ((c << 8) | d[i++]) & 0x3FFF, len = (m & 7) + 3, dist = m >> 3;
      if (dist === 0 || dist > out.length) continue;
      for (let k = 0; k < len; k++) out.push(out[out.length - dist]);
    }
  }
  return Uint8Array.from(out);
};
/* tamaño de las "entradas finales" que Kindle añade a cada registro de texto */
function trailingSize(rec, flags) {
  const entry = (psize) => {
    let bitpos = 0, result = 0;
    for (;;) {
      const v = rec[psize - 1]; result |= (v & 0x7F) << bitpos; bitpos += 7; psize -= 1;
      if ((v & 0x80) !== 0 || bitpos >= 28 || psize === 0) return result;
    }
  };
  let num = 0, f = flags >> 1;
  while (f) { if (f & 1) num += entry(rec.length - num); f >>= 1; }
  if (flags & 1) num += (rec[rec.length - num - 1] & 3) + 1;
  return num;
}
function binStr(u8) { let s = ''; for (let i = 0; i < u8.length; i += 32768) s += String.fromCharCode.apply(null, u8.subarray(i, i + 32768)); return s; }
function imgMime(b) {
  if (b[0] === 0xFF && b[1] === 0xD8) return 'image/jpeg';
  if (b[0] === 0x89 && b[1] === 0x50) return 'image/png';
  if (b[0] === 0x47 && b[1] === 0x49) return 'image/gif';
  return null;
}
const stripTags = s => s.replace(/<[^>]*>/g, ' ').replace(/&nbsp;/g, ' ').replace(/&amp;/g, '&').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/&#(\d+);/g, (m, n) => String.fromCharCode(+n)).replace(/\s+/g, ' ').trim();

M.read = async function (u8, hooks) {
  hooks = hooks || {};
  if (u8.length < 80) throw new Error('El archivo es demasiado pequeño para ser un libro MOBI.');
  const type = U.decode(u8.subarray(60, 64), 'latin1'), creator = U.decode(u8.subarray(64, 68), 'latin1');
  if (!((type === 'BOOK' && creator === 'MOBI') || (type === 'TEXt' && creator === 'REAd')))
    throw new Error('No parece un archivo MOBI/AZW válido.');
  const nrec = u16(u8, 76), offs = [];
  for (let i = 0; i < nrec; i++) offs.push(u32(u8, 78 + i * 8));
  const rec = i => u8.subarray(offs[i], i + 1 < nrec ? offs[i + 1] : u8.length);
  const r0 = rec(0);
  const compression = u16(r0, 0), textLen = u32(r0, 4), nText = u16(r0, 8), encryption = u16(r0, 12);
  if (encryption !== 0) throw new Error('Este libro tiene protección DRM y no se puede convertir. Usa una copia sin DRM.');
  if (compression === 17480) throw new Error('Este MOBI usa una compresión antigua (HUFF/CDIC) que no soporto. Conviértelo a EPUB con Calibre y vuelve a cargarlo.');
  if (compression !== 1 && compression !== 2) throw new Error('Compresión MOBI desconocida (' + compression + ').');
  const meta = { title: '', author: '', lang: '' };
  let encoding = 1252, extraFlags = 0, firstImage = 0xFFFFFFFF, version = 0, coverIdx = -1;
  const warnings = [];
  const hasMobi = U.decode(r0.subarray(16, 20), 'latin1') === 'MOBI';
  meta.title = U.decode(u8.subarray(0, 32), 'latin1').replace(/\0.*$/, '').replace(/_/g, ' ').trim();
  if (hasMobi) {
    const hl = u32(r0, 20); encoding = u32(r0, 28); version = u32(r0, 36);
    const fno = u32(r0, 84), fnl = u32(r0, 88);
    if (fnl && fno + fnl <= r0.length) meta.title = U.decode(r0.subarray(fno, fno + fnl), encoding === 65001 ? 'utf-8' : 'windows-1252').trim() || meta.title;
    if (hl >= 0xE4) extraFlags = u16(r0, 0xF2);
    firstImage = u32(r0, 108);
    const exthFlags = u32(r0, 128);
    if (exthFlags & 0x40) {
      const eo = 16 + hl;
      if (U.decode(r0.subarray(eo, eo + 4), 'latin1') === 'EXTH') {
        const cnt = u32(r0, eo + 8); let p = eo + 12;
        const eDec = b => U.decode(b, encoding === 65001 ? 'utf-8' : 'windows-1252').trim();
        for (let i = 0; i < cnt && p + 8 <= r0.length; i++) {
          const t = u32(r0, p), l = u32(r0, p + 4); if (l < 8) break;
          const data = r0.subarray(p + 8, p + l);
          if (t === 100 && !meta.author) meta.author = eDec(data);
          else if (t === 100) meta.author += ', ' + eDec(data);
          else if (t === 503) meta.title = eDec(data) || meta.title;
          else if (t === 524) meta.lang = eDec(data);
          else if (t === 201 && data.length >= 4) coverIdx = u32(data, 0);
          p += l;
        }
      }
    }
    if (version >= 8 && !meta.lang) { /* KF8 */ }
    if (version >= 8) warnings.push('Formato AZW3/KF8: la lectura de capítulos puede ser aproximada.');
  }
  // ---- texto
  const chunks = []; let total = 0;
  for (let i = 1; i <= nText && i < nrec; i++) {
    let r = rec(i);
    if (extraFlags) { const cut = trailingSize(r, extraFlags); if (cut > 0 && cut < r.length) r = r.subarray(0, r.length - cut); }
    const d = compression === 2 ? M.palmDecompress(r) : r;
    chunks.push(d); total += d.length;
    if (i % 200 === 0) { if (hooks.progress) hooks.progress(i, nText); await U.tick(); }
  }
  const text = U.concat(chunks);
  if (total < 200) throw new Error('El libro casi no tiene texto.');
  const bin = binStr(text);
  const encLabel = encoding === 65001 ? 'utf-8' : 'windows-1252';
  const isHtml = /<(html|body|p|div|h1|h2|br)[\s>/]/i.test(bin.slice(0, 20000));
  let cover = null;
  try {
    if (coverIdx >= 0 && firstImage !== 0xFFFFFFFF) {
      const ri = firstImage + coverIdx;
      if (ri < nrec) { const b = rec(ri); const mm = imgMime(b); if (mm) cover = { bytes: b.slice(), mime: mm }; }
    }
  } catch (e) { /* sin portada */ }
  const toText = (a, b) => {
    const s = U.decode(text.subarray(a, b), encLabel);
    if (!isHtml) return s.replace(/\r\n?/g, '\n').split(/\n{2,}|\n(?=\s{2,})/).map(x => x.replace(/\s+/g, ' ').trim()).filter(Boolean).join('\n\n');
    const doc = H.parse(s, 'text/html');
    return H.toText(doc.body || doc.documentElement);
  };
  const toPlain = (a, b) => { const r = toText(a, b); return typeof r === 'string' ? r : r.text; };
  // ---- capítulos
  let marks = []; // {off, title}
  if (isHtml) {
    const links = []; const re = /<a\s[^>]*?filepos\s*=\s*["']?0*(\d+)["']?[^>]*>([\s\S]*?)<\/a>/gi; let m;
    const decBin = x => U.decode(Uint8Array.from(x, c => c.charCodeAt(0) & 255), encLabel);
    while ((m = re.exec(bin))) links.push({ pos: parseInt(m[1], 10), at: m.index, end: m.index + m[0].length, title: decBin(stripTags(m[2])) });
    // el índice es el grupo de enlaces consecutivos más numeroso
    let best = [], cur = [];
    links.forEach(l => {
      if (cur.length && l.at - cur[cur.length - 1].end > 500) { if (cur.length > best.length) best = cur; cur = []; }
      cur.push(l);
    });
    if (cur.length > best.length) best = cur;
    const good = best.filter(l => l.title && l.title.length < 120 && l.pos > 0 && l.pos < text.length);
    if (good.length >= 2) {
      const seen = new Set();
      good.forEach(l => { if (!seen.has(l.pos)) { seen.add(l.pos); marks.push({ off: l.pos, title: l.title }); } });
      marks.sort((a, b) => a.off - b.off);
    }
    if (marks.length < 2) {
      marks = []; // por saltos de página
      const pb = /<mbp:pagebreak\s*\/?>/gi; const cuts = [0]; let pm;
      while ((pm = pb.exec(bin))) cuts.push(pm.index + pm[0].length);
      if (cuts.length >= 3) cuts.forEach((c, i) => marks.push({ off: c, title: '' }));
    }
    if (marks.length < 2) { // por encabezados h1/h2
      marks = []; const hr = /<h[12][\s>]/gi; let hm;
      while ((hm = hr.exec(bin))) marks.push({ off: hm.index, title: '' });
    }
  }
  let chapters = [];
  if (marks.length >= 2) {
    const first = marks[0].off;
    if (first > 0) {
      let pre = toPlain(0, first); const tocT = new Set(marks.map(x => T.cleanTitle(x.title).toLowerCase()));
      pre = pre.split(/\n{2,}/).filter(l => { const k = T.cleanTitle(l.replace(/^#\s+/, '')).toLowerCase(); return !tocT.has(k) && !/^(índice|indice|contenido|contenidos|tabla de contenidos?|contents|table of contents)$/i.test(k); }).join('\n\n');
      if (pre.replace(/\s/g, '').length > 80) chapters.push({ title: 'Inicio', text: pre, front: true });
    }
    marks.forEach((mk, i) => {
      const end = i + 1 < marks.length ? marks[i + 1].off : text.length;
      const t = toPlain(mk.off, end);
      if (t) chapters.push({ title: mk.title ? T.cleanTitle(mk.title) : '', text: t, auto: !mk.title });
    });
    // títulos que faltan: primer encabezado o primera línea corta del capítulo
    let n = 0;
    chapters.forEach(c => {
      if (c.front) return; n++;
      if (!c.title) { const mm = /^#\s+(.+)$/m.exec(c.text); c.title = mm ? T.cleanTitle(mm[1]) : 'Capítulo ' + n; }
    });
    if (chapters.some(c => c.auto)) { // regiones sin título (saltos de página): fusiona las muy cortas
      const merged = [];
      chapters.forEach(c => { if (c.auto && c.text.length < 1500 && merged.length) merged[merged.length - 1].text += '\n\n' + c.text; else merged.push(c); });
      chapters = merged;
    }
  } else {
    const all = toPlain(0, text.length);
    const paras = all.split(/\n{2,}/);
    const chap = []; let cur = [], idx = 0;
    const CH = /^#?\s*(cap[ií]tulo|chapter|parte|part|libro|book|pr[oó]logo|ep[ií]logo)\b/i;
    paras.forEach(p => { if (CH.test(p) && p.length < 90 && cur.length) { chap.push(cur); cur = []; } cur.push(p); });
    if (cur.length) chap.push(cur);
    if (chap.length >= 2) chap.forEach(c => { idx++; chapters.push({ title: T.cleanTitle(c[0].replace(/^#\s+/, '')).slice(0, 80) || 'Capítulo ' + idx, text: c.join('\n\n') }); });
    else { const parts = T.splitLongText(all, 45000); parts.forEach((t, i) => chapters.push({ title: parts.length > 1 ? 'Parte ' + (i + 1) : (meta.title || 'Libro'), text: t })); }
    if (chapters.length === 1) warnings.push('No he encontrado capítulos en este libro: se trata como un solo bloque.');
  }
  chapters = H.tidyChapters(chapters);
  return { format: type === 'TEXt' ? 'PalmDOC' : (version >= 8 ? 'AZW3' : 'MOBI'), meta, cover, chapters, warnings };
};

/* ---- texto plano ---- */
AB.txt = {
  read(u8) {
    let s = U.decode(u8, 'utf-8'); if (s.indexOf('\ufffd') >= 0 && s.indexOf('\ufffd') < s.length / 4) s = U.decode(u8, 'windows-1252');
    const paras = s.replace(/\r\n?/g, '\n').split(/\n\s*\n/).map(x => x.replace(/\s*\n\s*/g, ' ').trim()).filter(Boolean);
    const CH = /^(cap[ií]tulo|chapter|parte|part|libro|book|pr[oó]logo|ep[ií]logo)\b/i; const chap = []; let cur = [];
    paras.forEach(p => { if (CH.test(p) && p.length < 90 && cur.length) { chap.push(cur); cur = []; } cur.push(p); });
    if (cur.length) chap.push(cur);
    let chapters;
    if (chap.length >= 2) chapters = chap.map((c, i) => ({ title: T.cleanTitle(c[0]).slice(0, 80) || 'Capítulo ' + (i + 1), text: c.join('\n\n') }));
    else { const all = paras.join('\n\n'); const parts = T.splitLongText(all, 45000); chapters = parts.map((t, i) => ({ title: parts.length > 1 ? 'Parte ' + (i + 1) : 'Texto', text: t })); }
    return { format: 'TXT', meta: { title: '', author: '', lang: '' }, cover: null, chapters: H.tidyChapters(chapters), warnings: [] };
  }
};
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · lector de PDF con texto (pdf.js): líneas, párrafos, cabeceras/pies, capítulos */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const U = AB.util, T = AB.text, H = AB.html;
const P = AB.pdf = {};

const PAGENUM = /^\s*(?:[-–—]\s*)?(?:p[aá]g(?:ina)?\.?\s*)?(\d{1,4}|[ivxlcdm]{1,7})(?:\s*(?:\/|de|of)\s*\d{1,4})?\s*(?:[-–—])?\s*$/i;
const CHAP = /^\s*(cap[ií]tulo|chapter|parte|part|libro|book|pr[oó]logo|ep[ií]logo|prefacio|introducci[oó]n|preface|prologue|epilogue|introduction)\b/i;
const median = a => { if (!a.length) return 0; const s = a.slice().sort((x, y) => x - y); return s[s.length >> 1]; };
const norm = s => String(s).toLowerCase().replace(/[^a-z0-9áéíóúüñ]+/g, '');

/* Convierte un PDF (Uint8Array) en capítulos. lib = módulo pdf.js ya cargado. */
P.read = async function (u8, hooks) {
  hooks = hooks || {}; const lib = hooks.lib;
  if (!lib) throw new Error('Falta el lector de PDF (pdf.js).');
  let pdf;
  try { pdf = await lib.getDocument({ data: u8.slice(), isEvalSupported: false, useSystemFonts: false, verbosity: 0 }).promise; }
  catch (e) {
    if (e && e.ocr) throw e;   // errores del reconocimiento (OCR): se muestran tal cual
    if (e && e.name === 'PasswordException') throw new Error('El PDF está protegido con contraseña.');
    throw new Error('No se pudo abrir el PDF: ' + (e && e.message ? e.message : e));
  }
  const n = pdf.numPages; const warnings = [];
  // ---- 1) extraer líneas de cada página
  const pages = []; let totalChars = 0;
  for (let i = 1; i <= n; i++) {
    const page = await pdf.getPage(i);
    const view = page.view, Ht = view[3] - view[1];
    const tc = await page.getTextContent();
    const lines = []; let cur = null;
    const push = () => { if (cur && cur.text.trim()) lines.push(cur); cur = null; };
    tc.items.forEach(it => {
      if (typeof it.str !== 'string') return;
      const tr = it.transform || [1, 0, 0, 1, 0, 0];
      const x = tr[4] - view[0], y = tr[5] - view[1], h = Math.hypot(tr[2], tr[3]) || it.height || 10;
      if (cur && Math.abs(y - cur.y) <= Math.max(2, cur.h * 0.45)) {
        const gap = x - cur.xEnd;
        if (it.str && cur.text && !/\s$/.test(cur.text) && !/^\s/.test(it.str) && gap > cur.h * 0.16) cur.text += ' ';
        cur.text += it.str; cur.xEnd = Math.max(cur.xEnd, x + (it.width || 0)); cur.h = Math.max(cur.h, h); cur.chars += it.str.length;
      } else {
        push(); cur = { y, x, xEnd: x + (it.width || 0), h, text: it.str, chars: it.str.length };
      }
      if (it.hasEOL) push();
    });
    push();
    lines.forEach(l => { l.text = l.text.replace(/\s+/g, ' ').trim(); l.page = i - 1; l.Ht = Ht; totalChars += l.text.length; });
    pages.push(lines.filter(l => l.text));
    page.cleanup();
    if (i % 8 === 0) { if (hooks.progress) hooks.progress(i, n); await U.tick(); }
  }
  if (totalChars < Math.max(60, n * 25)) { const se = new Error('SCANNED'); se.pages = n; throw se; }
  if (pdf.garbledRatio && pdf.garbledRatio() > 0.2) throw new Error('GARBLED');
  // ---- 2) cabeceras, pies y números de página repetidos
  const key = t => t.toLowerCase().replace(/\d+/g, '#').replace(/\s+/g, ' ').trim();
  const zone = l => (l.y > l.Ht * 0.9 ? 'top' : l.y < l.Ht * 0.1 ? 'bot' : '');
  const counts = {};
  pages.forEach(ls => { const seen = new Set(); ls.forEach(l => { if (zone(l)) { const k = zone(l) + '|' + key(l.text); if (!seen.has(k)) { seen.add(k); counts[k] = (counts[k] || 0) + 1; } } }); });
  const minRep = Math.max(3, Math.round(n * 0.25));
  let removed = 0;
  pages.forEach((ls, pi) => { pages[pi] = ls.filter(l => {
    const z = zone(l); if (!z) return true;
    if (PAGENUM.test(l.text) && l.text.length < 14) { removed++; return false; }
    if (counts[z + '|' + key(l.text)] >= minRep && l.text.length < 120) { removed++; return false; }
    return true;
  }); });
  // ---- 3) tamaño de letra del cuerpo, márgenes y anchura de línea
  const sizeW = {}; let lineW = [], lefts = [];
  pages.forEach(ls => ls.forEach(l => { const k = Math.round(l.h * 2) / 2; sizeW[k] = (sizeW[k] || 0) + l.text.length; lineW.push(l.xEnd - l.x); lefts.push(l.x); }));
  const body = +Object.keys(sizeW).sort((a, b) => sizeW[b] - sizeW[a])[0] || 11;
  lineW.sort((a, b) => a - b); const maxW = lineW[Math.floor(lineW.length * 0.92)] || 300, left = median(lefts);
  const gaps = []; pages.forEach(ls => { for (let i = 1; i < ls.length; i++) { const g = ls[i - 1].y - ls[i].y; if (g > 0 && g < body * 3) gaps.push(g); } });
  const lh = median(gaps) || body * 1.3;
  // ---- 4) párrafos (continuando entre páginas) y encabezados
  const paras = []; const pageStart = [];
  let buf = '', prev = null;
  const flush = () => { if (buf.trim()) paras.push(buf.trim()); buf = ''; };
  pages.forEach((ls, pi) => {
    pageStart.push(paras.length + (buf ? 1 : 0));
    prev = prev ? Object.assign({}, prev, { newPage: true }) : null;
    let headBuf = null;
    ls.forEach(l => {
      const isHead = l.h >= body * 1.22 && l.text.length <= 110 && !PAGENUM.test(l.text);
      const isChapLine = CHAP.test(l.text) && l.text.length <= 70 && (l.h >= body * 1.05 || l.text === l.text.toUpperCase() || ls.indexOf(l) < 3);
      if (isHead || isChapLine) {
        if (!headBuf) { flush(); headBuf = []; }
        headBuf.push(l.text); prev = l; return;
      }
      if (headBuf) { paras.push('# ' + joinHead(headBuf)); headBuf = null; }
      const endsSentence = prev && /[.!?:»”")\]…]$/.test(prev.text);
      const prevShort = prev && (prev.xEnd - prev.x) < maxW * 0.72;
      const gapBig = prev && !prev.newPage && (prev.y - l.y) > lh * 1.55;
      const indent = (l.x - left) > body * 1.1 && endsSentence;
      if (!buf) buf = l.text;
      else if (gapBig || indent || (endsSentence && prevShort)) { flush(); buf = l.text; }
      else if (/[A-Za-zÁÉÍÓÚÜÑáéíóúüñ]-$/.test(buf) && /^[a-záéíóúüñ]/.test(l.text)) buf = buf.slice(0, -1) + l.text;
      else buf += ' ' + l.text;
      prev = l;
    });
    if (headBuf) { paras.push('# ' + joinHead(headBuf)); headBuf = null; }
  });
  flush();
  function joinHead(parts) { return parts.reduce((a, b) => a ? (/[\d.]$|\b[IVXLC]+$/.test(a) && !/[.:]$/.test(a) ? a + '. ' + b : a + ' ' + b) : b, ''); }
  pageStart.push(paras.length);
  // ---- 5) capítulos: índice del PDF > títulos "Capítulo N" > trozos por tamaño
  let marks = []; // {idx: índice de párrafo, title}
  try {
    const ol = await pdf.getOutline();
    if (ol && ol.length) {
      let items = ol; if (items.length === 1 && items[0].items && items[0].items.length >= 2) items = items[0].items;
      for (const it of items.slice(0, 400)) {
        let dest = it.dest; if (typeof dest === 'string') dest = await pdf.getDestination(dest);
        if (!Array.isArray(dest) || !dest[0]) continue;
        let pi; try { pi = typeof dest[0] === 'object' ? await pdf.getPageIndex(dest[0]) : dest[0]; } catch (e) { continue; }
        if (!(pi >= 0 && pi < n)) continue;
        // dentro de la página, busca el encabezado que coincide con el título
        const tn = norm(it.title || ''); let idx = pageStart[pi];
        if (tn) for (let k = pageStart[pi]; k < Math.min(paras.length, pageStart[Math.min(n, pi + 2)] + 0); k++) { const pn = norm(paras[k].replace(/^#\s+/, '')); if (pn && pn.length <= tn.length + 25 && (pn.indexOf(tn) >= 0 || tn.indexOf(pn) >= 0) && pn.length >= Math.min(tn.length, 4)) { idx = k; break; } }
        marks.push({ idx, title: T.cleanTitle(it.title || '') });
      }
      marks = marks.filter(m => m.title);
    }
  } catch (e) { warnings.push('No se pudo leer el índice del PDF.'); marks = []; }
  let source = 'índice del PDF';
  if (marks.length < 2) {
    marks = []; source = 'títulos del texto';
    paras.forEach((p, i) => { if (/^#\s/.test(p) && CHAP.test(p.replace(/^#\s+/, ''))) marks.push({ idx: i, title: T.cleanTitle(p.replace(/^#\s+/, '')) }); });
    if (marks.length < 2) { // línea de capítulo sin encabezado destacado
      marks = []; paras.forEach((p, i) => { const t = p.replace(/^#\s+/, ''); if (CHAP.test(t) && t.length <= 60 && !/[a-záéíóú]{3,}\s+[a-záéíóú]{3,}\s+[a-záéíóú]{3,}/.test(t)) marks.push({ idx: i, title: T.cleanTitle(t) }); });
    }
  }
  let chapters = [];
  marks.sort((a, b) => a.idx - b.idx);
  const uniq = []; marks.forEach(m => { if (uniq.length && uniq[uniq.length - 1].idx === m.idx) uniq[uniq.length - 1] = m; else uniq.push(m); });
  if (uniq.length >= 2) {
    if (uniq[0].idx > 0) { const t = paras.slice(0, uniq[0].idx).join('\n\n'); if (t.replace(/\s/g, '').length > 120) chapters.push({ title: 'Inicio', text: t, front: true }); }
    uniq.forEach((m, i) => { const end = i + 1 < uniq.length ? uniq[i + 1].idx : paras.length; const body = paras.slice(m.idx, end); if (body.length && !/^#\s/.test(body[0])) body.unshift('# ' + m.title); chapters.push({ title: m.title, text: body.join('\n\n') }); });
  } else {
    source = 'por tamaño';
    const all = paras.join('\n\n'); const parts = T.splitLongText(all, 45000);
    parts.forEach((t, i) => chapters.push({ title: parts.length > 1 ? 'Parte ' + (i + 1) : 'Texto completo', text: t }));
    warnings.push('El PDF no tiene índice ni títulos de capítulo reconocibles: lo he dividido en partes de unos 45 minutos. Puedes renombrarlas o cambiar la selección.');
  }
  chapters = H.tidyChapters(chapters);
  let meta = { title: '', author: '', lang: '' };
  try { const md = await pdf.getMetadata(); const inf = md && md.info || {}; meta.title = String(inf.Title || '').trim(); meta.author = String(inf.Author || '').trim(); meta.lang = String(inf.Language || '').trim(); } catch (e) { /* sin metadatos */ }
  let cover = null;
  try { cover = await P.firstPageCover(pdf); } catch (e) { /* sin portada */ }
  try { pdf.destroy(); } catch (e) { /* nada */ }
  return { format: 'PDF', meta, cover, chapters, warnings, info: { pages: n, source, removedLines: removed, bodySize: body } };
};

/* PDF mínimo (una página, 2 líneas de texto) para la prueba del lector en Ajustes */
P.sample = function () {
  const text = 'BT /F1 14 Tf 40 760 Td (Capitulo 1) Tj ET BT /F1 11 Tf 40 730 Td (Esta es una prueba del lector de PDF de Audiolibros.) Tj 0 -16 Td (Si lees esto, el PDF funciona.) Tj ET';
  const objs = ['<< /Type /Catalog /Pages 2 0 R >>', '<< /Type /Pages /Kids [3 0 R] /Count 1 >>', '<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Contents 4 0 R /Resources << /Font << /F1 5 0 R >> >> >>', '<< /Length ' + text.length + ' >>\nstream\n' + text + '\nendstream', '<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>'];
  let out = '%PDF-1.4\n'; const off = [];
  objs.forEach((o, i) => { off.push(out.length); out += (i + 1) + ' 0 obj\n' + o + '\nendobj\n'; });
  const x = out.length; out += 'xref\n0 ' + (objs.length + 1) + '\n0000000000 65535 f \n' + off.map(o => String(o).padStart(10, '0') + ' 00000 n \n').join('') + 'trailer\n<< /Size ' + (objs.length + 1) + ' /Root 1 0 R >>\nstartxref\n' + x + '\n%%EOF\n';
  return U.utf8(out);
};

/* miniatura de la primera página como portada (JPEG) */
P.firstPageCover = async function (pdf) {
  if (typeof document === 'undefined') return null;
  const page = await pdf.getPage(1); const vp0 = page.getViewport({ scale: 1 }); const sc = 600 / Math.max(vp0.width, vp0.height);
  const vp = page.getViewport({ scale: sc }); const cv = document.createElement('canvas'); cv.width = Math.round(vp.width); cv.height = Math.round(vp.height);
  await page.render({ canvasContext: cv.getContext('2d'), viewport: vp }).promise;
  const blob = await new Promise(r => cv.toBlob(r, 'image/jpeg', 0.82)); if (!blob) return null;
  return { bytes: new Uint8Array(await blob.arrayBuffer()), mime: 'image/jpeg', auto: true };
};
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · lector de PDF propio y ligero (respaldo cuando pdf.js no se puede cargar). Solo extrae texto: ES2017, sin dependencias. */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const U = AB.util;
const M = AB.pdfmini = {};
const BAD = String.fromCharCode(0xfffd);

/* ---------------- objetos PDF ---------------- */
class Name { constructor(n) { this.n = n; } }
class Str { constructor(s) { this.s = s; } }
class Ref { constructor(n, g) { this.ref = n; this.gen = g; } }
class Stream { constructor(dict, a, b) { this.dict = dict; this.a = a; this.b = b; } }
const isWS = c => c === 32 || c === 10 || c === 13 || c === 9 || c === 12 || c === 0;
const isDelim = c => c === 40 || c === 41 || c === 60 || c === 62 || c === 91 || c === 93 || c === 123 || c === 125 || c === 47 || c === 37;
const hexv = c => (c >= 48 && c <= 57) ? c - 48 : (c >= 65 && c <= 70) ? c - 55 : (c >= 97 && c <= 102) ? c - 87 : -1;

class Lex {
  constructor(s, p, e) { this.s = s; this.p = p || 0; this.e = e == null ? s.length : e; }
  skip() {
    const s = this.s;
    for (;;) {
      if (this.p >= this.e) return;
      const c = s.charCodeAt(this.p);
      if (isWS(c)) this.p++;
      else if (c === 37) { while (this.p < this.e) { const d = s.charCodeAt(this.p); if (d === 10 || d === 13) break; this.p++; } }
      else return;
    }
  }
  next() {
    this.skip(); if (this.p >= this.e) return null;
    const s = this.s, c = s.charCodeAt(this.p);
    if (c === 47) {
      let q = ++this.p, out = '';
      while (q < this.e) { const d = s.charCodeAt(q); if (isWS(d) || isDelim(d)) break; if (d === 35 && hexv(s.charCodeAt(q + 1)) >= 0 && hexv(s.charCodeAt(q + 2)) >= 0) { out += String.fromCharCode(hexv(s.charCodeAt(q + 1)) * 16 + hexv(s.charCodeAt(q + 2))); q += 3; } else { out += s[q]; q++; } }
      this.p = q; return { t: 'name', v: out };
    }
    if (c === 40) {
      let depth = 1, q = this.p + 1, out = '';
      while (q < this.e && depth > 0) {
        const d = s.charCodeAt(q);
        if (d === 92) {
          const n = s.charCodeAt(q + 1); q += 2;
          if (n === 110) out += '\n'; else if (n === 114) out += '\r'; else if (n === 116) out += '\t'; else if (n === 98) out += '\b'; else if (n === 102) out += '\f';
          else if (n >= 48 && n <= 55) { let v = n - 48, k = 0; while (k < 2) { const m = s.charCodeAt(q); if (m >= 48 && m <= 55) { v = v * 8 + m - 48; q++; k++; } else break; } out += String.fromCharCode(v & 255); }
          else if (n === 13) { if (s.charCodeAt(q) === 10) q++; } else if (n === 10) { /* continuación de línea */ } else out += String.fromCharCode(n);
        } else if (d === 40) { depth++; out += '('; q++; } else if (d === 41) { depth--; if (depth > 0) out += ')'; q++; } else { out += s[q]; q++; }
      }
      this.p = q; return { t: 'str', v: out };
    }
    if (c === 60) {
      if (s.charCodeAt(this.p + 1) === 60) { this.p += 2; return { t: 'op', v: '<<' }; }
      let q = this.p + 1, out = '', hi = -1;
      while (q < this.e) { const d = s.charCodeAt(q++); if (d === 62) break; const v = hexv(d); if (v < 0) continue; if (hi < 0) hi = v; else { out += String.fromCharCode(hi * 16 + v); hi = -1; } }
      if (hi >= 0) out += String.fromCharCode(hi * 16);
      this.p = q; return { t: 'str', v: out };
    }
    if (c === 62) { if (s.charCodeAt(this.p + 1) === 62) { this.p += 2; return { t: 'op', v: '>>' }; } this.p++; return { t: 'op', v: '>' }; }
    if (c === 91 || c === 93 || c === 123 || c === 125 || c === 41) { this.p++; return { t: 'op', v: s[this.p - 1] }; }
    let q = this.p; while (q < this.e) { const d = s.charCodeAt(q); if (isWS(d) || isDelim(d)) break; q++; }
    const w = s.slice(this.p, q); this.p = q;
    if (/^[+-]?(\d+\.?\d*|\.\d+)$/.test(w)) return { t: 'num', v: parseFloat(w) };
    return { t: 'op', v: w };
  }
}
function build(lx, t, refs) {
  if (t.t === 'num') {
    if (refs && t.v >= 0 && Math.floor(t.v) === t.v) {
      const save = lx.p, t2 = lx.next();
      if (t2 && t2.t === 'num' && Math.floor(t2.v) === t2.v) { const t3 = lx.next(); if (t3 && t3.t === 'op' && t3.v === 'R') return new Ref(t.v, t2.v); }
      lx.p = save;
    }
    return t.v;
  }
  if (t.t === 'str') return new Str(t.v);
  if (t.t === 'name') return new Name(t.v);
  const v = t.v;
  if (v === '[') { const a = []; for (;;) { const x = lx.next(); if (!x || (x.t === 'op' && x.v === ']')) break; a.push(build(lx, x, refs)); } return a; }
  if (v === '<<') {
    const d = Object.create(null);
    for (;;) { const k = lx.next(); if (!k || (k.t === 'op' && k.v === '>>')) break; if (k.t !== 'name') continue; const x = lx.next(); if (!x) break; if (x.t === 'op' && x.v === '>>') break; d[k.v] = build(lx, x, refs); }
    return d;
  }
  if (v === 'true') return true; if (v === 'false') return false; if (v === 'null') return null;
  return { kw: v };
}
const readObj = (lx, refs) => { const t = lx.next(); return t ? build(lx, t, refs) : undefined; };
const nm = x => x instanceof Name ? x.n : null;

/* ---------------- filtros ---------------- */
function latin1(u8) { let s = ''; for (let i = 0; i < u8.length; i += 16384) s += String.fromCharCode.apply(null, u8.subarray(i, Math.min(u8.length, i + 16384))); return s; }
function bytesOf(s) { const o = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) o[i] = s.charCodeAt(i) & 255; return o; }
async function flate(u8) {
  let p = 2; if (u8.length > 1 && (u8[1] & 32)) p = 6;
  try { return await U.inflate(u8.subarray(p), u8.length * 4); }
  catch (e) { try { return U.inflateRaw(u8.subarray(p), u8.length * 4); } catch (e2) { throw new Error('flujo comprimido dañado'); } }
}
function predictor(data, parms, doc) {
  const pr = doc.num(parms && parms.Predictor) || 1; if (pr < 10) return data;
  const cols = doc.num(parms.Columns) || 1, colors = doc.num(parms.Colors) || 1, bpc = doc.num(parms.BitsPerComponent) || 8;
  const bpp = Math.max(1, Math.ceil(colors * bpc / 8)), rb = Math.ceil(cols * colors * bpc / 8), rows = Math.floor(data.length / (rb + 1));
  const out = new Uint8Array(rows * rb); let prev = new Uint8Array(rb);
  for (let r = 0; r < rows; r++) {
    const f = data[r * (rb + 1)], src = data.subarray(r * (rb + 1) + 1, (r + 1) * (rb + 1)), cur = out.subarray(r * rb, (r + 1) * rb);
    for (let i = 0; i < rb; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0, b = prev[i], c = i >= bpp ? prev[i - bpp] : 0; let v = src[i];
      if (f === 1) v += a; else if (f === 2) v += b; else if (f === 3) v += (a + b) >> 1;
      else if (f === 4) { const p = a + b - c, pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c); v += (pa <= pb && pa <= pc) ? a : (pb <= pc ? b : c); }
      cur[i] = v & 255;
    }
    prev = cur;
  }
  return out;
}
function a85(s) {
  const out = []; let g = [], i = 0; s = s.replace(/\s+/g, ''); if (s.slice(0, 2) === '<~') i = 2;
  for (; i < s.length; i++) {
    const c = s[i]; if (c === '~') break;
    if (c === 'z' && !g.length) { out.push(0, 0, 0, 0); continue; }
    g.push(s.charCodeAt(i) - 33);
    if (g.length === 5) { let v = 0; g.forEach(x => { v = v * 85 + x; }); out.push((v >>> 24) & 255, (v >>> 16) & 255, (v >>> 8) & 255, v & 255); g = []; }
  }
  if (g.length > 1) { const n = g.length; while (g.length < 5) g.push(84); let v = 0; g.forEach(x => { v = v * 85 + x; }); const b = [(v >>> 24) & 255, (v >>> 16) & 255, (v >>> 8) & 255, v & 255]; for (let k = 0; k < n - 1; k++) out.push(b[k]); }
  return Uint8Array.from(out);
}
function lzw(u8, early) {
  const out = []; let table = [], bits = 9, buf = 0, nb = 0, prev = null;
  const reset = () => { table = []; for (let i = 0; i < 256; i++) table[i] = [i]; table[256] = null; table[257] = null; bits = 9; };
  reset();
  for (let i = 0; i < u8.length; i++) {
    buf = (buf << 8) | u8[i]; nb += 8;
    while (nb >= bits) {
      const code = (buf >> (nb - bits)) & ((1 << bits) - 1); nb -= bits; buf &= (1 << nb) - 1;
      if (code === 256) { reset(); prev = null; continue; } if (code === 257) return Uint8Array.from(out);
      let entry; if (code < table.length && table[code]) entry = table[code]; else if (prev) entry = prev.concat([prev[0]]); else continue;
      for (let k = 0; k < entry.length; k++) out.push(entry[k]);
      if (prev) table.push(prev.concat([entry[0]]));
      prev = entry; const n = table.length + (early ? 1 : 0); bits = n >= 2048 ? 12 : n >= 1024 ? 11 : n >= 512 ? 10 : 9;
    }
  }
  return Uint8Array.from(out);
}

/* ---------------- codificaciones ---------------- */
const CP1252 = { 128: 8364, 130: 8218, 131: 402, 132: 8222, 133: 8230, 134: 8224, 135: 8225, 136: 710, 137: 8240, 138: 352, 139: 8249, 140: 338, 142: 381, 145: 8216, 146: 8217, 147: 8220, 148: 8221, 149: 8226, 150: 8211, 151: 8212, 152: 732, 153: 8482, 154: 353, 155: 8250, 156: 339, 158: 382, 159: 376 };
const MACROMAN_HI = 'ÄÅÇÉÑÖÜáàâäãåçéèêëíìîïñóòôöõúùûü†°¢£§•¶ß®©™´¨≠ÆØ∞±≤≥¥µ∂∑∏π∫ªºΩæø¿¡¬√ƒ≈∆«»…\u00a0ÀÃÕŒœ–—“”‘’÷◊ÿŸ⁄€‹›ﬁﬂ‡·‚„‰ÂÊÁËÈÍÎÏÌÓÔ\uf8ffÒÚÛÙıˆ˜¯˘˙˚¸˝˛ˇ';
function baseTable(kind) {
  const t = new Array(256);
  for (let i = 32; i < 127; i++) t[i] = String.fromCharCode(i);
  if (kind === 'MacRomanEncoding') { for (let i = 128; i < 256; i++) t[i] = MACROMAN_HI[i - 128]; }
  else { for (let i = 128; i < 256; i++) t[i] = String.fromCharCode(CP1252[i] || i); t[127] = '\u2022'; }
  return t;
}
const GLYPHS = { space: ' ', exclam: '!', quotedbl: '"', numbersign: '#', dollar: '$', percent: '%', ampersand: '&', quotesingle: "'", parenleft: '(', parenright: ')', asterisk: '*', plus: '+', comma: ',', hyphen: '-', minus: '-', period: '.', slash: '/', colon: ':', semicolon: ';', less: '<', equal: '=', greater: '>', question: '?', at: '@', bracketleft: '[', backslash: '\\', bracketright: ']', asciicircum: '^', underscore: '_', grave: '`', braceleft: '{', bar: '|', braceright: '}', asciitilde: '~', zero: '0', one: '1', two: '2', three: '3', four: '4', five: '5', six: '6', seven: '7', eight: '8', nine: '9',
  endash: '\u2013', emdash: '\u2014', bullet: '\u2022', ellipsis: '\u2026', quoteleft: '\u2018', quoteright: '\u2019', quotedblleft: '\u201c', quotedblright: '\u201d', quotesinglbase: '\u201a', quotedblbase: '\u201e', guillemotleft: '\u00ab', guillemotright: '\u00bb', guilsinglleft: '\u2039', guilsinglright: '\u203a', questiondown: '\u00bf', exclamdown: '\u00a1', germandbls: '\u00df', ae: '\u00e6', AE: '\u00c6', oe: '\u0153', OE: '\u0152', oslash: '\u00f8', Oslash: '\u00d8', fi: '\ufb01', fl: '\ufb02', ff: '\ufb00', ffi: '\ufb03', ffl: '\ufb04', Euro: '\u20ac', degree: '\u00b0', section: '\u00a7', copyright: '\u00a9', registered: '\u00ae', trademark: '\u2122', periodcentered: '\u00b7', ordfeminine: '\u00aa', ordmasculine: '\u00ba', dotlessi: '\u0131', nbspace: ' ', nonbreakingspace: ' ', sfthyphen: '', hyphenminus: '-', multiply: '\u00d7', divide: '\u00f7', plusminus: '\u00b1', paragraph: '\u00b6', cent: '\u00a2', sterling: '\u00a3', yen: '\u00a5', currency: '\u00a4', brokenbar: '\u00a6', onehalf: '\u00bd', onequarter: '\u00bc', threequarters: '\u00be', fraction: '\u2044' };
const ACC = { acute: 0x301, grave: 0x300, circumflex: 0x302, dieresis: 0x308, tilde: 0x303, cedilla: 0x327, ring: 0x30a, caron: 0x30c, macron: 0x304, breve: 0x306 };
function glyphToUni(g) {
  if (!g) return null;
  if (Object.prototype.hasOwnProperty.call(GLYPHS, g)) return GLYPHS[g];
  if (g.length === 1) return g;
  let m = /^uni([0-9A-Fa-f]{4})/.exec(g); if (m) return String.fromCharCode(parseInt(m[1], 16));
  m = /^u([0-9A-Fa-f]{4,6})$/.exec(g); if (m) return String.fromCodePoint(parseInt(m[1], 16));
  m = /^([A-Za-z])(acute|grave|circumflex|dieresis|tilde|cedilla|ring|caron|macron|breve)$/.exec(g); if (m) return (m[1] + String.fromCharCode(ACC[m[2]])).normalize('NFC');
  m = /^([A-Za-z]+)\.(?:alt|sc|swash|sups|sinf|\w+)$/.exec(g); if (m) return glyphToUni(m[1]);
  return null;
}

/* ToUnicode / CMap */
function hexUni(h) { h = h.replace(/\s+/g, ''); let o = ''; for (let i = 0; i + 3 < h.length + 1; i += 4) { const part = h.substr(i, 4); if (part.length === 2) o += String.fromCharCode(parseInt(part, 16)); else if (part.length === 4) o += String.fromCharCode(parseInt(part, 16)); } return o; }
function parseCMap(text) {
  const map = new Map(); let byteLen = 0;
  const cs = /begincodespacerange([\s\S]*?)endcodespacerange/.exec(text);
  if (cs) { const m = /<([0-9A-Fa-f\s]+)>/.exec(cs[1]); if (m) byteLen = m[1].replace(/\s+/g, '').length / 2; }
  const reChar = /beginbfchar([\s\S]*?)endbfchar/g; let b;
  while ((b = reChar.exec(text))) { const re = /<([0-9A-Fa-f\s]*)>\s*<([0-9A-Fa-f\s]*)>/g; let m; while ((m = re.exec(b[1]))) map.set(parseInt(m[1].replace(/\s+/g, ''), 16), hexUni(m[2])); }
  const reRange = /beginbfrange([\s\S]*?)endbfrange/g;
  while ((b = reRange.exec(text))) {
    const re = /<([0-9A-Fa-f\s]*)>\s*<([0-9A-Fa-f\s]*)>\s*(\[[^\]]*\]|<[0-9A-Fa-f\s]*>)/g; let m;
    while ((m = re.exec(b[1]))) {
      const lo = parseInt(m[1].replace(/\s+/g, ''), 16), hi = parseInt(m[2].replace(/\s+/g, ''), 16); if (!(hi >= lo) || hi - lo > 65535) continue;
      if (m[3][0] === '[') { const items = m[3].match(/<[0-9A-Fa-f\s]*>/g) || []; for (let c = lo; c <= hi && c - lo < items.length; c++) map.set(c, hexUni(items[c - lo].slice(1, -1))); }
      else { const d = hexUni(m[3].slice(1, -1)); if (!d) continue; const last = d.charCodeAt(d.length - 1), head = d.slice(0, -1); for (let c = lo; c <= hi; c++) map.set(c, head + String.fromCharCode(last + (c - lo))); }
    }
  }
  return { map, byteLen };
}

/* anchuras aproximadas (Helvetica) para tipos estándar sin /Widths */
const HW = { 32: 278, 33: 278, 34: 355, 35: 556, 36: 556, 37: 889, 38: 667, 39: 222, 40: 333, 41: 333, 42: 389, 43: 584, 44: 278, 45: 333, 46: 278, 47: 278, 58: 278, 59: 278, 60: 584, 61: 584, 62: 584, 63: 556, 64: 1015, 91: 278, 92: 278, 93: 278, 94: 469, 95: 556, 96: 333, 123: 334, 124: 260, 125: 334, 126: 584 };
'ABCDEFGHIJKLMNOPQRSTUVWXYZ'.split('').forEach((c, i) => { HW[65 + i] = [667, 667, 722, 722, 667, 611, 778, 722, 278, 500, 667, 556, 833, 722, 778, 667, 778, 722, 667, 611, 722, 667, 944, 667, 667, 611][i]; });
'abcdefghijklmnopqrstuvwxyz'.split('').forEach((c, i) => { HW[97 + i] = [556, 556, 500, 556, 556, 278, 556, 556, 222, 222, 500, 222, 833, 556, 556, 556, 556, 333, 500, 278, 556, 500, 722, 500, 500, 500][i]; });
for (let i = 48; i < 58; i++) HW[i] = 556;
function estWidth(ch, courier, serif) {
  if (courier) return 600;
  let c = ch.charCodeAt(0); if (c > 127) { const b = ch.normalize('NFD').charCodeAt(0); c = b < 128 ? b : 0; }
  const w = HW[c] || 556; return serif ? w * 0.92 : w;
}

/* ---------------- documento ---------------- */
class Doc {
  constructor(u8) { this.u8 = u8; this.s = latin1(u8); this.objs = new Map(); this.vals = new Map(); this.fontCache = new Map(); this.stats = { chars: 0, bad: 0 }; this.trailerRoot = null; }
  num(x) { x = this.res(x); return typeof x === 'number' ? x : 0; }
  res(x) { let g = 0; while (x instanceof Ref && g++ < 32) x = this.get(x.ref); return x; }
  get(n) {
    if (this.vals.has(n)) return this.vals.get(n);
    const e = this.objs.get(n); if (!e || e.off == null) return null;
    const lx = new Lex(this.s, e.off); let v = readObj(lx, true); if (v === undefined) v = null;
    if (v && typeof v === 'object' && !Array.isArray(v) && !(v instanceof Name) && !(v instanceof Str) && !(v instanceof Ref) && !v.kw) {
      const save = lx.p, t = lx.next();
      if (t && t.t === 'op' && t.v === 'stream') {
        let a = lx.p; if (this.s.charCodeAt(a) === 13) a++; if (this.s.charCodeAt(a) === 10) a++;
        let b = -1; const len = this.num(v.Length);
        if (len > 0 && a + len <= this.s.length && /^\s*endstream/.test(this.s.substr(a + len, 16))) b = a + len;
        if (b < 0) { b = this.s.indexOf('endstream', a); if (b < 0) b = this.s.length; else { if (this.s.charCodeAt(b - 1) === 10) b--; if (this.s.charCodeAt(b - 1) === 13) b--; } }
        v = new Stream(v, a, b);
      } else lx.p = save;
    }
    this.vals.set(n, v); return v;
  }
  async init() {
    const s = this.s, re = /(\d{1,10})[ \t\r\n]+(\d{1,5})[ \t\r\n]+obj\b/g; let m; const stms = [];
    while ((m = re.exec(s))) {
      const num = +m[1], start = m.index + m[0].length; this.objs.set(num, { off: start }); this.vals.delete(num);
      const iEnd = s.indexOf('endobj', start), iStm = s.indexOf('stream', start);
      if (iStm >= 0 && (iEnd < 0 || iStm < iEnd) && s.slice(Math.max(start, iStm - 6), iStm).indexOf('>>') >= 0) {
        const head = s.slice(start, iStm); if (/\/ObjStm\b/.test(head)) stms.push(num);
        const ie = s.indexOf('endstream', iStm); re.lastIndex = ie >= 0 ? ie + 9 : s.length;
      } else if (iEnd > 0) re.lastIndex = iEnd + 6;
    }
    if (!this.objs.size) throw new Error('el archivo no tiene estructura PDF reconocible');
    if (/\/Encrypt\s*(\d+\s+\d+\s+R|<<)/.test(s)) { const e = new Error('PasswordException'); e.name = 'PasswordException'; throw e; }
    for (const n of stms) {
      try {
        const st = this.get(n), data = latin1(await this.decode(st)), N = this.num(st.dict.N), first = this.num(st.dict.First);
        const hd = new Lex(data, 0, first), pairs = [];
        for (let i = 0; i < N; i++) { const a = hd.next(), b = hd.next(); if (!a || !b) break; pairs.push([a.v, b.v]); }
        pairs.forEach(p => { if (!this.objs.has(p[0]) || this.objs.get(p[0]).stm != null) { const v = readObj(new Lex(data, first + p[1]), true); this.vals.set(p[0], v === undefined ? null : v); this.objs.set(p[0], { stm: n }); } });
      } catch (e) { /* se ignora el flujo de objetos dañado */ }
    }
    let root = null; const rr = /\/Root\s+(\d+)\s+\d+\s+R/g; while ((m = rr.exec(s))) root = +m[1];
    let cat = root != null ? this.res(new Ref(root, 0)) : null;
    if (!cat || !cat.Pages) { cat = null; for (const [n] of this.objs) { const o = this.get(n); if (o && !(o instanceof Stream) && typeof o === 'object' && o.Type instanceof Name && o.Type.n === 'Catalog') { cat = o; } } }
    if (!cat) throw new Error('no encuentro el catálogo del PDF');
    this.catalog = cat; this.collectPages();
    if (!this.pages.length) throw new Error('el PDF no tiene páginas legibles');
    try { const info = this.res(this.findInfo()); this.info = info && typeof info === 'object' ? info : {}; } catch (e) { this.info = {}; }
  }
  findInfo() { const m = /\/Info\s+(\d+)\s+(\d+)\s+R/g; let r, last = null; while ((r = m.exec(this.s))) last = new Ref(+r[1], +r[2]); return last; }
  collectPages() {
    const out = [], seen = new Set(), self = this;
    function walk(node, inh, depth) {
      node = self.res(node); if (!node || typeof node !== 'object' || depth > 40 || seen.has(node)) return; seen.add(node);
      const own = Object.assign({}, inh); ['Resources', 'MediaBox', 'Rotate'].forEach(k => { if (node[k] !== undefined) own[k] = node[k]; });
      const kids = self.res(node.Kids), type = nm(node.Type);
      if (Array.isArray(kids) && type !== 'Page') kids.forEach(k => walk(k, own, depth + 1));
      else out.push({ dict: node, inh: own, ref: null });
    }
    walk(this.catalog.Pages, {}, 0);
    if (!out.length) { for (const [n] of this.objs) { const o = this.get(n); if (o && !(o instanceof Stream) && typeof o === 'object' && o.Type instanceof Name && o.Type.n === 'Page') out.push({ dict: o, inh: { Resources: o.Resources, MediaBox: o.MediaBox }, ref: null }); } }
    this.pages = out;
    const byDict = new Map(); out.forEach((p, i) => byDict.set(p.dict, i)); this.pageIndexOf = ref => { const o = this.res(ref); return byDict.has(o) ? byDict.get(o) : -1; };
  }
  async decode(st) {
    let data = this.u8.subarray(st.a, st.b);
    let f = this.res(st.dict.Filter), parms = this.res(st.dict.DecodeParms || st.dict.DP);
    if (f == null) return data;
    const fl = Array.isArray(f) ? f.map(x => this.res(x)) : [f], pl = Array.isArray(parms) ? parms.map(x => this.res(x)) : [parms];
    for (let i = 0; i < fl.length; i++) {
      const n = nm(fl[i]), p = pl[i] && typeof pl[i] === 'object' ? pl[i] : null;
      if (n === 'FlateDecode' || n === 'Fl') { data = await flate(data); if (p) data = predictor(data, p, this); }
      else if (n === 'ASCIIHexDecode' || n === 'AHx') { const h = latin1(data).replace(/[^0-9A-Fa-f]/g, ''); const o = new Uint8Array(Math.ceil(h.length / 2)); for (let k = 0; k < o.length; k++) o[k] = parseInt((h.substr(k * 2, 2) + '0').slice(0, 2), 16); data = o; }
      else if (n === 'ASCII85Decode' || n === 'A85') data = a85(latin1(data));
      else if (n === 'LZWDecode' || n === 'LZW') { data = lzw(data, !(p && this.num(p.EarlyChange) === 0)); if (p) data = predictor(data, p, this); }
      else if (n === 'RunLengthDecode' || n === 'RL') { const o = []; for (let k = 0; k < data.length;) { const l = data[k++]; if (l === 128) break; if (l < 128) { for (let j = 0; j <= l && k < data.length; j++) o.push(data[k++]); } else { const c = data[k++]; for (let j = 0; j < 257 - l; j++) o.push(c); } } data = Uint8Array.from(o); }
      else throw new Error('filtro no admitido: ' + n);
    }
    return data;
  }
  async contentOf(page) {
    let c = this.res(page.dict.Contents); if (!c) return '';
    const list = Array.isArray(c) ? c.map(x => this.res(x)) : [c], parts = [];
    for (const st of list) if (st instanceof Stream) { try { parts.push(latin1(await this.decode(st))); } catch (e) { /* trozo ilegible */ } }
    return parts.join('\n');
  }
  /* ----- fuentes ----- */
  async font(fd) {
    const key = fd; if (this.fontCache.has(key)) return this.fontCache.get(key);
    const f = { composite: false, map: null, enc: null, byteLen: 1, widths: null, first: 0, dw: 1000, w: null, missing: 0, courier: false, serif: false };
    this.fontCache.set(key, f);
    try {
      const sub = nm(fd.Subtype), base = String(nm(fd.BaseFont) || '');
      f.courier = /courier|mono/i.test(base); f.serif = /times|serif|roman|georgia|garamond|palatino|minion|cambria/i.test(base) && !/sans/i.test(base);
      f.composite = sub === 'Type0';
      const tu = this.res(fd.ToUnicode);
      if (tu instanceof Stream) { try { const cm = parseCMap(latin1(await this.decode(tu))); if (cm.map.size) { f.map = cm.map; if (cm.byteLen) f.byteLen = cm.byteLen; } } catch (e) { /* sin ToUnicode */ } }
      if (f.composite) {
        if (!f.map || !f.byteLen || f.byteLen < 1) f.byteLen = 2; if (f.byteLen > 2) f.byteLen = 2;
        const enc = this.res(fd.Encoding); if (nm(enc) && /Identity/.test(nm(enc))) f.byteLen = 2;
        const df = this.res((this.res(fd.DescendantFonts) || [])[0]);
        if (df) { f.dw = this.num(df.DW) || 1000; const w = this.res(df.W); if (Array.isArray(w)) { f.w = new Map(); for (let i = 0; i < w.length;) { const a = this.num(w[i]), b = this.res(w[i + 1]); if (Array.isArray(b)) { b.forEach((x, k) => f.w.set(a + k, this.num(x))); i += 2; } else { const c = this.num(w[i + 2]); for (let k = a; k <= this.num(b) && k - a < 70000; k++) f.w.set(k, c); i += 3; } } } }
      } else {
        const encv = this.res(fd.Encoding); let kind = 'WinAnsiEncoding', diffs = null;
        if (nm(encv)) kind = nm(encv); else if (encv && typeof encv === 'object') { if (nm(encv.BaseEncoding)) kind = nm(encv.BaseEncoding); const d = this.res(encv.Differences); if (Array.isArray(d)) diffs = d; }
        f.enc = baseTable(kind);
        if (diffs) { let code = 0; diffs.forEach(x => { x = this.res(x); if (typeof x === 'number') code = x; else if (x instanceof Name) { const u = glyphToUni(x.n); if (u != null && code < 256) f.enc[code] = u; code++; } }); }
        const w = this.res(fd.Widths); if (Array.isArray(w)) { f.first = this.num(fd.FirstChar); f.widths = w.map(x => this.num(x)); }
        const fdsc = this.res(fd.FontDescriptor); if (fdsc) f.missing = this.num(fdsc.MissingWidth);
      }
    } catch (e) { /* fuente rara: se usan valores por defecto */ }
    return f;
  }
  async pageText(i) {
    const page = this.pages[i], res = this.res(page.inh.Resources) || {}, content = await this.contentOf(page), items = [];
    await run(this, content, res, [1, 0, 0, 1, 0, 0], items, 0);
    return items;
  }
  view(i) { const mb = this.res(this.pages[i].inh.MediaBox); const a = Array.isArray(mb) ? mb.map(x => this.num(x)) : [0, 0, 612, 792]; return a.length === 4 && a[2] !== a[0] ? [Math.min(a[0], a[2]), Math.min(a[1], a[3]), Math.max(a[0], a[2]), Math.max(a[1], a[3])] : [0, 0, 612, 792]; }
}

const mul = (a, b) => [a[0] * b[0] + a[1] * b[2], a[0] * b[1] + a[1] * b[3], a[2] * b[0] + a[3] * b[2], a[2] * b[1] + a[3] * b[3], a[4] * b[0] + a[5] * b[2] + b[4], a[4] * b[1] + a[5] * b[3] + b[5]];
const num0 = x => typeof x === 'number' ? x : 0;
const STRUCT = { '[': 1, ']': 1, '<<': 1, '>>': 1, '{': 1, '}': 1, 'true': 1, 'false': 1, 'null': 1, ')': 1, '>': 1 };

async function run(doc, content, res, ctm0, items, depth) {
  const fonts = doc.res(res.Font) || {}, xobj = doc.res(res.XObject) || {};
  const st0 = { ctm: ctm0, font: null, fs: 0, tc: 0, tw: 0, tz: 1, tl: 0, rise: 0 };
  let st = Object.assign({}, st0); const stack = []; let tm = [1, 0, 0, 1, 0, 0], tlm = [1, 0, 0, 1, 0, 0];
  const lx = new Lex(content), args = []; let ops = 0;
  const td = (tx, ty) => { tlm = mul([1, 0, 0, 1, tx, ty], tlm); tm = tlm.slice(); };
  async function show(parts) {
    const f = st.font; if (!f) return;
    let str = '', adv = 0; const fs = st.fs, tz = st.tz;
    const trm = mul(mul([fs * tz, 0, 0, fs, 0, st.rise], tm), st.ctm);
    for (const p of parts) {
      if (typeof p === 'number') { const d = -p / 1000 * fs * tz; adv += d; if (p < -170 && str && str[str.length - 1] !== ' ') str += ' '; continue; }
      const s = p.s, bl = f.composite ? f.byteLen : 1;
      for (let k = 0; k + bl <= s.length; k += bl) {
        let code = s.charCodeAt(k); if (bl === 2) code = (code << 8) | s.charCodeAt(k + 1); else if (bl === 3) code = (code << 16) | (s.charCodeAt(k + 1) << 8) | s.charCodeAt(k + 2);
        let ch = f.map && f.map.has(code) ? f.map.get(code) : null;
        if (ch == null && !f.composite && f.enc) ch = f.enc[code];
        if (ch == null) { ch = (f.composite || f.map) ? BAD : (code >= 32 && code < 127 ? String.fromCharCode(code) : BAD); }
        if (ch === BAD) doc.stats.bad++;
        doc.stats.chars++;
        let w;
        if (f.composite) w = f.w && f.w.has(code) ? f.w.get(code) : f.dw;
        else if (f.widths && code >= f.first && code - f.first < f.widths.length && f.widths[code - f.first] > 0) w = f.widths[code - f.first];
        else w = f.widths && f.missing ? f.missing : estWidth(ch === BAD ? 'x' : ch, f.courier, f.serif);
        str += ch; adv += (w / 1000 * fs + st.tc + ((bl === 1 && code === 32) ? st.tw : 0)) * tz;
      }
    }
    const m2 = mul(tm, st.ctm), sx = Math.hypot(m2[0], m2[1]) || 1;
    if (str) items.push({ str, transform: trm, width: Math.abs(adv) * sx, height: Math.hypot(trm[2], trm[3]) });
    tm = mul([1, 0, 0, 1, adv, 0], tm);
  }
  for (;;) {
    const t = lx.next(); if (!t) break;
    if (t.t === 'op' && !STRUCT[t.v]) {
      const o = t.v, a = args.slice(); args.length = 0;
      if (++ops % 4000 === 0) await U.tick();
      switch (o) {
        case 'q': stack.push(Object.assign({}, st)); break;
        case 'Q': if (stack.length) st = stack.pop(); break;
        case 'cm': if (a.length >= 6) st.ctm = mul(a.slice(0, 6).map(num0), st.ctm); break;
        case 'BT': tm = [1, 0, 0, 1, 0, 0]; tlm = tm.slice(); break;
        case 'Tf': { const fd = fonts[a[0] && a[0].n]; st.fs = num0(a[1]); const r = doc.res(fd); st.font = r && typeof r === 'object' ? await doc.font(r) : null; break; }
        case 'Tc': st.tc = num0(a[0]); break; case 'Tw': st.tw = num0(a[0]); break; case 'Tz': st.tz = num0(a[0]) / 100 || 1; break; case 'TL': st.tl = num0(a[0]); break; case 'Ts': st.rise = num0(a[0]); break;
        case 'Td': td(num0(a[0]), num0(a[1])); break;
        case 'TD': st.tl = -num0(a[1]); td(num0(a[0]), num0(a[1])); break;
        case 'Tm': if (a.length >= 6) { tm = a.slice(0, 6).map(num0); tlm = tm.slice(); } break;
        case 'T*': td(0, -st.tl); break;
        case 'Tj': if (a[0] instanceof Str) await show([a[0]]); break;
        case 'TJ': if (Array.isArray(a[0])) await show(a[0].filter(x => x instanceof Str || typeof x === 'number')); break;
        case "'": td(0, -st.tl); if (a[0] instanceof Str) await show([a[0]]); break;
        case '"': st.tw = num0(a[0]); st.tc = num0(a[1]); td(0, -st.tl); if (a[2] instanceof Str) await show([a[2]]); break;
        case 'Do': {
          if (depth >= 3) break;
          const x = doc.res(xobj[a[0] && a[0].n]);
          if (x instanceof Stream && nm(x.dict.Subtype) === 'Form') {
            let mx = doc.res(x.dict.Matrix); mx = Array.isArray(mx) && mx.length === 6 ? mx.map(v => doc.num(v)) : [1, 0, 0, 1, 0, 0];
            try { await run(doc, latin1(await doc.decode(x)), doc.res(x.dict.Resources) || res, mul(mx, st.ctm), items, depth + 1); } catch (e) { /* formulario ilegible */ }
          }
          break;
        }
        case 'BI': { const m = /[\s]EI[\s]/g; m.lastIndex = lx.p; const r = m.exec(content); lx.p = r ? r.index + 4 : content.length; break; }
        default: break;
      }
    } else args.push(build(lx, t, false));
    if (args.length > 64) args.shift();
  }
}

/* ---------------- interfaz compatible con pdf.js (solo lo que usa AB.pdf) ---------------- */
function pdfDoc(doc) {
  const pdf = {
    numPages: doc.pages.length,
    async getPage(n) {
      const i = n - 1;
      return { view: doc.view(i), async getTextContent() { return { items: await doc.pageText(i), styles: {} }; }, cleanup() {} };
    },
    async getMetadata() {
      const g = k => { const v = doc.res(doc.info[k]); return v instanceof Str ? decodeText(v.s) : ''; };
      return { info: { Title: g('Title'), Author: g('Author'), Language: '' } };
    },
    async getOutline() { return outline(doc); },
    async getDestination() { return null; },
    async getPageIndex(ref) { return ref && ref.mini != null ? ref.mini : doc.pageIndexOf(ref); },
    garbledRatio() { return doc.stats.chars > 200 ? doc.stats.bad / doc.stats.chars : 0; },
    destroy() {}
  };
  return pdf;
}
function decodeText(s) {
  if (s.charCodeAt(0) === 254 && s.charCodeAt(1) === 255) { let o = ''; for (let i = 2; i + 1 < s.length; i += 2) o += String.fromCharCode((s.charCodeAt(i) << 8) | s.charCodeAt(i + 1)); return o; }
  if (s.charCodeAt(0) === 239 && s.charCodeAt(1) === 187 && s.charCodeAt(2) === 191) { try { return U.decode(bytesOf(s.slice(3)), 'utf-8'); } catch (e) { return s.slice(3); } }
  return s.split('').map(c => { const k = c.charCodeAt(0); return CP1252[k] ? String.fromCharCode(CP1252[k]) : c; }).join('');
}
function namedDest(doc, name) {
  const cat = doc.catalog; let d = doc.res(cat.Dests);
  if (d && !Array.isArray(d) && d[name] !== undefined) return doc.res(d[name]);
  const names = doc.res(cat.Names), tree = names && doc.res(names.Dests);
  const find = (node, depth) => {
    node = doc.res(node); if (!node || depth > 12) return null;
    const arr = doc.res(node.Names); if (Array.isArray(arr)) for (let i = 0; i + 1 < arr.length; i += 2) { const k = doc.res(arr[i]); if (k instanceof Str && k.s === name) return doc.res(arr[i + 1]); }
    const kids = doc.res(node.Kids); if (Array.isArray(kids)) for (const k of kids) { const r = find(k, depth + 1); if (r) return r; }
    return null;
  };
  const r = tree ? find(tree, 0) : null; return r && !Array.isArray(r) && r.D ? doc.res(r.D) : r;
}
function outline(doc) {
  const root = doc.res(doc.catalog.Outlines); if (!root || !root.First) return null;
  const seen = new Set();
  const level = (first, depth) => {
    const out = []; let node = doc.res(first), guard = 0;
    while (node && typeof node === 'object' && !seen.has(node) && guard++ < 2000) {
      seen.add(node);
      const title = doc.res(node.Title); let dest = doc.res(node.Dest); const act = doc.res(node.A);
      if (!dest && act && typeof act === 'object') dest = doc.res(act.D);
      if (dest instanceof Str) dest = namedDest(doc, dest.s); else if (dest instanceof Name) dest = namedDest(doc, dest.n);
      if (dest && !Array.isArray(dest) && typeof dest === 'object' && dest.D) dest = doc.res(dest.D);
      let pi = -1; if (Array.isArray(dest) && dest.length) { const p = dest[0]; pi = typeof p === 'number' ? p : doc.pageIndexOf(p); }
      out.push({ title: title instanceof Str ? decodeText(title.s) : '', dest: pi >= 0 ? [{ mini: pi }] : null, items: depth < 6 && node.First ? level(node.First, depth + 1) : [] });
      node = doc.res(node.Next);
    }
    return out;
  };
  const r = level(root.First, 0); return r.length ? r : null;
}

M.getDocument = function (opts) {
  const u8 = opts.data instanceof Uint8Array ? opts.data : new Uint8Array(opts.data);
  return { promise: (async () => { const d = new Doc(u8); await d.init(); return pdfDoc(d); })() };
};
M.name = 'lector propio';
M.GlobalWorkerOptions = {};
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · OCR para PDF escaneados (Tesseract.js, en el propio dispositivo)
   Idea: se pinta cada página con pdf.js, se limpia (fondo uniforme), se reconoce con Tesseract y las líneas reconocidas se
   devuelven con la misma forma que usa el lector de PDF («items» de texto con posición y tamaño). Así el resto del lector
   (cabeceras, números de página, párrafos, capítulos, portada) funciona igual que con un PDF normal. */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const U = AB.util;
const O = AB.ocr = {};

O.CFG = {
  version: '6.0.1',
  scripts: ['https://cdn.jsdelivr.net/npm/tesseract.js@6.0.1/dist/tesseract.min.js', 'https://unpkg.com/tesseract.js@6.0.1/dist/tesseract.min.js'],
  local: 'libs/tesseract/',          // copia propia opcional: tesseract.min.js, worker.min.js, core/ y lang/ (ver LEEME)
  maxPx: 2200,                       // lado largo de la imagen que se reconoce (≈ 260 ppp en un folio)
  recycle: 40,                       // se reinicia el motor cada N páginas (libera memoria en móviles)
  algo: 3,                           // versión del tratamiento de imagen/texto: invalida la caché si cambia
  secPerPage: [4, 14]                // estimación orientativa por página (móvil moderno … móvil modesto)
};
O.LANGS = [
  { key: 'spa', label: 'Español', langs: ['spa'], mb: 15 },
  { key: 'eng', label: 'Inglés', langs: ['eng'], mb: 15 },
  { key: 'spa+eng', label: 'Español e inglés', langs: ['spa', 'eng'], mb: 30 }
];
O.langByKey = k => O.LANGS.find(l => l.key === k) || O.LANGS[0];
O.estimate = function (pages, langKey) {
  const s = O.CFG.secPerPage, l = O.langByKey(langKey);
  return { minSec: Math.round(pages * s[0]), maxSec: Math.round(pages * s[1]), downloadMB: 10 + l.mb };
};
const fail = m => { const e = new Error(m); e.ocr = true; return e; };

/* ---------- 1) imagen: fondo uniforme (quita sombras del lomo, degradados y bordes) ---------- */
/* px: RGBA (Uint8ClampedArray). Se queda en escala de grises con el papel llevado a blanco. Devuelve la fracción de «tinta». */
O.normalize = function (px, w, h) {
  const n = w * h, g = new Uint8Array(n);
  for (let i = 0, j = 0; i < n; i++, j += 4) g[i] = (px[j] * 77 + px[j + 1] * 151 + px[j + 2] * 28) >> 8;
  const bs = Math.max(16, Math.round(Math.min(w, h) / 40)), gw = Math.ceil(w / bs), gh = Math.ceil(h / bs);
  let bg = new Float32Array(gw * gh); const hist = new Uint32Array(256);
  for (let by = 0; by < gh; by++) for (let bx = 0; bx < gw; bx++) {
    hist.fill(0); const x0 = bx * bs, y0 = by * bs, x1 = Math.min(w, x0 + bs), y1 = Math.min(h, y0 + bs); let cnt = 0;
    for (let y = y0; y < y1; y++) { const r = y * w; for (let x = x0; x < x1; x++) hist[g[r + x]]++; cnt += x1 - x0; }
    const target = cnt * 0.9; let acc = 0, v = 255; for (let k = 0; k < 256; k++) { acc += hist[k]; if (acc >= target) { v = k; break; } }
    bg[by * gw + bx] = v;
  }
  // un bloque con mucha tinta (un titular) no debe oscurecer el «papel»: máximo 3×3
  const bm = new Float32Array(bg.length);
  for (let by = 0; by < gh; by++) for (let bx = 0; bx < gw; bx++) {
    let m = 0; for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) { const yy = by + dy, xx = bx + dx; if (yy >= 0 && yy < gh && xx >= 0 && xx < gw) { const v = bg[yy * gw + xx]; if (v > m) m = v; } }
    bm[by * gw + bx] = m;
  }
  bg = bm; let ink = 0;
  for (let y = 0; y < h; y++) {
    const fy = Math.max(0, Math.min(gh - 1, (y + 0.5) / bs - 0.5)), y0 = Math.floor(fy), y1 = Math.min(gh - 1, y0 + 1), ty = fy - y0;
    for (let x = 0; x < w; x++) {
      const fx = Math.max(0, Math.min(gw - 1, (x + 0.5) / bs - 0.5)), x0 = Math.floor(fx), x1 = Math.min(gw - 1, x0 + 1), tx = fx - x0;
      const a = bg[y0 * gw + x0] * (1 - tx) + bg[y0 * gw + x1] * tx, b = bg[y1 * gw + x0] * (1 - tx) + bg[y1 * gw + x1] * tx;
      const paper = Math.max(40, a * (1 - ty) + b * ty); let v = (g[y * w + x] * 255) / paper; if (v > 255) v = 255;
      if (v < 128) ink++; const i = (y * w + x) * 4; px[i] = px[i + 1] = px[i + 2] = v; px[i + 3] = 255;
    }
  }
  return ink / n;
};

/* ---------- 2) texto reconocido → líneas en puntos PDF ---------- */
const alnum = s => (s.match(/[0-9A-Za-zÁÉÍÓÚÜÑáéíóúüñÀÈÌÒÙàèìòùÇçÂÊÎÔÛâêîôûÄËÏÖäëïö]/g) || []).length;
O.cleanLine = function (t) {
  return String(t || '').replace(/\ufb01/g, 'fi').replace(/\ufb02/g, 'fl').replace(/\ufb00/g, 'ff').replace(/[\u0000-\u0008\u000b-\u001f\u007f]/g, ' ').replace(/\s+/g, ' ').trim();
};
/* Tesseract.js ≥5 devuelve data.blocks → paragraphs → lines; las versiones antiguas, data.lines. Devuelve [{t,x0,y0,x1,y1,by,c}] en píxeles. */
O.linesOf = function (data) {
  const out = [];
  const add = l => {
    if (!l || !l.bbox) return; const t = O.cleanLine(l.text); if (!t) return;
    const bl = l.baseline && l.baseline.has_baseline !== false && typeof l.baseline.y1 === 'number' ? l.baseline : null;
    out.push({ t, x0: l.bbox.x0, y0: l.bbox.y0, x1: l.bbox.x1, y1: l.bbox.y1, by: bl ? Math.max(bl.y0, bl.y1) : null, c: typeof l.confidence === 'number' ? l.confidence : 90 });
  };
  if (data && Array.isArray(data.blocks)) data.blocks.forEach(b => (b.paragraphs || []).forEach(p => (p.lines || []).forEach(add)));
  else if (data && Array.isArray(data.lines)) data.lines.forEach(add);
  return out;
};
/* píxeles → puntos (origen arriba a la izquierda) y filtrado de basura (bordes del escáner, manchas) */
O.toRecords = function (lines, scale) {
  const out = [];
  lines.forEach(l => {
    const n = alnum(l.t); if (!n) return;
    if (n / l.t.length < 0.4 && n < 6) return;
    if (l.c < 35 && n < 4) return;
    const y0 = l.y0 / scale, y1 = l.y1 / scale; if (!(y1 > y0) || !(l.x1 > l.x0)) return;
    out.push({ t: l.t, x0: l.x0 / scale, y0, x1: l.x1 / scale, y1, by: l.by == null ? null : l.by / scale, c: l.c });
  });
  return out;
};
/* Altura de letra «normal» del libro (mediana ponderada por caracteres) */
O.bodyHeight = function (pages) {
  const a = []; pages.forEach(p => (p || []).forEach(r => { if (r.t.length >= 20) a.push([r.y1 - r.y0, r.t.length]); }));
  if (!a.length) return 0; a.sort((x, y) => x[0] - y[0]); const tot = a.reduce((s, x) => s + x[1], 0); let acc = 0;
  for (const x of a) { acc += x[1]; if (acc >= tot / 2) return x[0]; } return a[a.length - 1][0];
};
/* Convierte las líneas de una página en «items» de pdf.js (una línea = un item con fin de línea). */
O.toItems = function (recs, pageH, body) {
  const items = [];
  (recs || []).forEach(r => {
    let h = r.y1 - r.y0; if (body && h / body >= 0.8 && h / body <= 1.18) h = body;     // quita el ruido de ascendentes/descendentes
    const base = r.by != null ? r.by : r.y1 - (r.y1 - r.y0) * 0.2;
    items.push({ str: r.t, transform: [h, 0, 0, h, r.x0, pageH - base], width: r.x1 - r.x0, height: h, hasEOL: true });
  });
  return items;
};

/* ---------- 3) caché de páginas ya reconocidas (para reanudar si se interrumpe) ---------- */
const DB = 'ab-ocr';
function idb() { return new Promise((res, rej) => { try { const r = indexedDB.open(DB, 1); r.onupgradeneeded = () => r.result.createObjectStore('p'); r.onsuccess = () => res(r.result); r.onerror = () => rej(r.error); r.onblocked = () => rej(fail('bloqueado')); } catch (e) { rej(e); } }); }
const req = r => new Promise((res, rej) => { r.onsuccess = () => res(r.result); r.onerror = () => rej(r.error); });
O.cache = {
  async get(key) { try { const db = await idb(); try { return await req(db.transaction('p').objectStore('p').get(key)); } finally { db.close(); } } catch (e) { return undefined; } },
  async put(key, val) { try { const db = await idb(); try { const t = db.transaction('p', 'readwrite'); t.objectStore('p').put(val, key); await new Promise((res, rej) => { t.oncomplete = res; t.onerror = () => rej(t.error); t.onabort = () => rej(t.error); }); } finally { db.close(); } } catch (e) { /* sin caché */ } },
  async clear(prefix) { try { const db = await idb(); try { const t = db.transaction('p', 'readwrite'); t.objectStore('p').delete(IDBKeyRange.bound(prefix, prefix + String.fromCharCode(0xffff))); await new Promise(res => { t.oncomplete = res; t.onerror = res; t.onabort = res; }); } finally { db.close(); } } catch (e) { /* nada */ } },
  async count(prefix) { try { const db = await idb(); try { return await req(db.transaction('p').objectStore('p').count(IDBKeyRange.bound(prefix, prefix + String.fromCharCode(0xffff)))); } finally { db.close(); } } catch (e) { return 0; } }
};
O.signature = function (u8) {
  let h = 2166136261 >>> 0; const n = u8.length, S = 32768;
  const mix = (a, b) => { for (let i = a; i < b; i++) { h ^= u8[i]; h = Math.imul(h, 16777619) >>> 0; } };
  mix(0, Math.min(n, S)); if (n > 3 * S) { const m = (n >> 1) - (S >> 1); mix(m, m + S); } if (n > S) mix(Math.max(S, n - S), n);
  return n.toString(36) + '-' + h.toString(36);
};

/* ---------- 4) motor ---------- */
O.local = async function () {
  try { const base = new URL(O.CFG.local, root.location.href).href; const r = await fetch(base + 'tesseract.min.js', { method: 'HEAD', cache: 'no-store' }); return r.ok ? base : null; } catch (e) { return null; }
};
O.loadLib = async function () {
  if (root.Tesseract && root.Tesseract.createWorker) return { T: root.Tesseract, paths: O._paths || {} };
  if (!O._lib) O._lib = (async () => {
    const base = await O.local(); const L = AB.libs; const urls = base ? [base + 'tesseract.min.js'] : O.CFG.scripts;
    O._paths = base ? { workerPath: base + 'worker.min.js', corePath: base + 'core', langPath: base + 'lang' } : {};
    await L.firstOf(urls, () => root.Tesseract && root.Tesseract.createWorker);
    return { T: root.Tesseract, paths: O._paths };
  })().catch(e => { O._lib = null; throw fail('No he podido descargar el motor de reconocimiento (OCR). Comprueba la conexión a Internet e inténtalo de nuevo.'); });
  return O._lib;
};
O.makeWorker = async function (langs, status) {
  const lib = await O.loadLib();
  const logger = m => { if (!status || !m) return; const p = typeof m.progress === 'number' ? ' ' + Math.round(m.progress * 100) + ' %' : ''; if (/core/i.test(m.status)) status('Descargando el motor de OCR…' + p); else if (/language|traineddata/i.test(m.status)) status('Descargando el idioma…' + p); else if (/initializ/i.test(m.status)) status('Preparando el reconocimiento…'); };
  try { return await lib.T.createWorker(langs, 1, Object.assign({ logger }, lib.paths)); }
  catch (e) { throw fail('No he podido iniciar el OCR: ' + (e && e.message ? e.message : e) + '. Comprueba la conexión (la primera vez descarga el motor y el idioma).'); }
};

/* ---------- 5) documento completo ---------- */
/* doc: documento de pdf.js. opts: {langs, sig, progress(done,total,{text,fromCache}), status(text), cancel:{aborted}} → {pages:[{w,h,recs}], body} */
O.recognizeDoc = async function (doc, opts) {
  opts = opts || {}; const langs = opts.langs || ['spa'], n = doc.numPages, cancel = opts.cancel || { aborted: false };
  const status = opts.status || (() => {}), prog = opts.progress || (() => {});
  const keyBase = 'a' + O.CFG.algo + '|' + (opts.sig || 'x') + '|' + langs.join('+') + '|' + O.CFG.maxPx + '|';
  const pages = new Array(n); let worker = null, since = 0, done = 0, t0 = Date.now(), fresh = 0;
  const check = () => { if (cancel.aborted) throw fail('CANCELADO'); };
  const kill = async () => { if (worker) { const w = worker; worker = null; try { await w.terminate(); } catch (e) { /* nada */ } } };
  try {
    for (let i = 1; i <= n; i++) {
      check();
      const hit = await O.cache.get(keyBase + i);
      if (hit && hit.recs) { pages[i - 1] = hit; done++; prog(done, n, { fromCache: true, page: i }); if (i % 10 === 0) await U.tick(); continue; }
      if (!worker) { status('Preparando el reconocimiento…'); worker = await O.makeWorker(langs, status); since = 0; check(); }
      const page = await doc.getPage(i);
      const vp1 = page.getViewport({ scale: 1 }), s = Math.max(1, Math.min(4, O.CFG.maxPx / Math.max(vp1.width, vp1.height)));
      const vp = page.getViewport({ scale: s }), cv = document.createElement('canvas'); cv.width = Math.round(vp.width); cv.height = Math.round(vp.height);
      const ctx = cv.getContext('2d', { willReadFrequently: true }); ctx.fillStyle = '#fff'; ctx.fillRect(0, 0, cv.width, cv.height);
      await page.render({ canvasContext: ctx, viewport: vp }).promise; check();
      const img = ctx.getImageData(0, 0, cv.width, cv.height); const ink = O.normalize(img.data, cv.width, cv.height); ctx.putImageData(img, 0, 0);
      let recs = [];
      if (ink > 0.0004) {                                                  // las páginas en blanco no se reconocen
        let data = await O.recognizeCancelable(worker, cv, cancel, () => { worker = null; });
        let lines = O.linesOf(data);
        if (lines.reduce((a, l) => a + l.t.length, 0) < 12 && ink > 0.002) {   // casi sin texto: prueba como texto disperso
          try { await worker.setParameters({ tessedit_pageseg_mode: '11' }); data = await O.recognizeCancelable(worker, cv, cancel, () => { worker = null; }); const l2 = O.linesOf(data); if (l2.length) lines = l2; } finally { if (worker) { try { await worker.setParameters({ tessedit_pageseg_mode: '3' }); } catch (e) { /* nada */ } } }
        }
        if (!lines.length && data && typeof data.text === 'string' && data.text.trim()) {  // sin geometría: se reparte el texto en líneas
          const ts = data.text.split(/\n/).map(x => x.trim()).filter(Boolean); const hh = 14 * s;
          lines = ts.map((t, k) => ({ t: O.cleanLine(t), x0: 40 * s, x1: 40 * s + Math.max(20, t.length * 6) * s, y0: 60 * s + k * hh * 1.4, y1: 60 * s + k * hh * 1.4 + hh, by: null, c: 80 }));
        }
        recs = O.toRecords(lines, s);
      }
      cv.width = cv.height = 0; try { page.cleanup(); } catch (e) { /* nada */ }
      const entry = { w: vp1.width, h: vp1.height, recs };
      pages[i - 1] = entry; await O.cache.put(keyBase + i, entry); done++; fresh++; since++;
      const per = (Date.now() - t0) / fresh, left = Math.round(per * (n - done) / 1000);
      prog(done, n, { page: i, etaSec: left, chars: recs.reduce((a, r) => a + r.t.length, 0) });
      if (since >= O.CFG.recycle && i < n) await kill();
    }
  } finally { await kill(); }
  return { pages, body: O.bodyHeight(pages.map(p => p.recs)) };
};
/* recognize() con cancelación inmediata: si se cancela se destruye el motor para que no siga trabajando */
O.recognizeCancelable = function (worker, cv, cancel, onKilled) {
  return new Promise((res, rej) => {
    let end = false; const tm = setInterval(() => { if (cancel.aborted && !end) { end = true; clearInterval(tm); onKilled && onKilled(); try { worker.terminate(); } catch (e) { /* nada */ } rej(fail('CANCELADO')); } }, 200);
    Promise.resolve().then(() => worker.recognize(cv, {}, { blocks: true, text: true })).then(r => { if (!end) { end = true; clearInterval(tm); res(r && r.data ? r.data : {}); } }, e => { if (!end) { end = true; clearInterval(tm); rej(fail('El OCR ha fallado en una página: ' + (e && e.message ? e.message : e))); } });
  });
};

/* ---------- 6) adaptador con la forma de pdf.js (lo usa AB.pdf.read tal cual) ---------- */
O.wrap = function (lib, opts) {
  return {
    getDocument(args) {
      return { promise: (async () => {
        const doc = await lib.getDocument(args).promise;
        const o = Object.assign({}, opts); if (!o.sig && args && args.data) o.sig = O.signature(args.data);
        const res = await O.recognizeDoc(doc, o);
        return O.proxyDoc(doc, res);
      })() };
    }
  };
};
O.proxyDoc = function (doc, res) {
  return {
    numPages: doc.numPages,
    async getPage(i) {
      const rp = await doc.getPage(i), p = res.pages[i - 1] || { w: 595, h: 842, recs: [] };
      return {
        view: [0, 0, p.w, p.h],
        getViewport: (...a) => rp.getViewport(...a), render: (...a) => rp.render(...a), cleanup: () => { try { rp.cleanup(); } catch (e) { /* nada */ } },
        getTextContent: async () => ({ items: O.toItems(p.recs, p.h, res.body) })
      };
    },
    getOutline: () => doc.getOutline(), getDestination: d => doc.getDestination(d), getPageIndex: r => doc.getPageIndex(r), getMetadata: () => doc.getMetadata(),
    destroy: () => doc.destroy()
  };
};
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · configuración, carga de librerías, catálogo de voces, motores de voz y codificador MP3 */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const U = AB.util;

/* ================= configuración (todas las direcciones externas están aquí) ================= */
const CDN_ORT = ['https://cdnjs.cloudflare.com/ajax/libs/onnxruntime-web/1.18.0/', 'https://cdnjs.cloudflare.com/ajax/libs/onnxruntime-web/1.17.3/', 'https://cdn.jsdelivr.net/npm/onnxruntime-web@1.18.0/dist/', 'https://cdn.jsdelivr.net/npm/onnxruntime-web@1.22.0/dist/'];   // la 1.22 es el último recurso (p. ej. si la 1.18 no puede abrir el modelo de Kokoro)
AB.CFG = {
  version: '3.2.3',
  // ONNX Runtime Web: primero una copia local (carpeta libs/ort/), luego CDN
  ort: ['./libs/ort/'].concat(CDN_ORT),
  // fonemizador de Piper (espeak-ng en WebAssembly): se indican las rutas SIN extensión
  phon: ['./libs/piper/piper_phonemize', 'https://cdn.jsdelivr.net/npm/@diffusionstudio/piper-wasm@1.0.0/build/piper_phonemize', 'https://unpkg.com/@diffusionstudio/piper-wasm@1.0.0/build/piper_phonemize', 'https://cdn.jsdelivr.net/npm/piper-wasm@0.1.4/build/piper_phonemize'],
  lame: ['./libs/lame.min.js', 'https://cdnjs.cloudflare.com/ajax/libs/lamejs/1.2.1/lame.min.js', 'https://cdn.jsdelivr.net/npm/lamejs@1.2.1/lame.min.js', 'https://unpkg.com/lamejs@1.2.1/lame.min.js'],
  pdf: './libs/pdf.min.mjs', pdfWorker: './libs/pdf.worker.min.mjs',
  piperAlt: 'https://cdn.jsdelivr.net/npm/@mintplex-labs/piper-tts-web/+esm',
  models: 'https://huggingface.co/rhasspy/piper-voices/resolve/main/',
  cacheLibs: 'libs-v1', cacheVoices: 'voices-v1', cacheParts: 'parts-v1',
  /* Kokoro-82M v1.0 (Apache-2.0, hexgrad) exportado a ONNX por onnx-community; versión q8 de 92 MB. El mapa de Piper (un .json pequeño) solo sirve para invertir los números de fonema de espeak-ng */
  kokoro: { base: 'https://huggingface.co/onnx-community/Kokoro-82M-v1.0-ONNX/resolve/main/', model: 'onnx/model_quantized.onnx', modelSize: 92.4e6, piperMap: 'https://huggingface.co/rhasspy/piper-voices/resolve/main/en/en_US/amy/medium/en_US-amy-medium.onnx.json' },
  kokoroMode: 'es'   // 'es': conserva r y j del español · 'en': las convierte como en inglés (r→ɹ, j→k); se compara de oído en Ajustes
};

/* ================= catálogo de voces (Piper, gratuitas y de código abierto) ================= */
AB.VOICES = [
  { key: 'es-F1', lang: 'es', gender: 'F', model: 'es_ES-sharvard-medium', speaker: 'F', speakerId: 1, label: 'Femenina · España', note: 'Voz de estudio, clara y pausada', size: 77e6 },
  { key: 'es-M1', lang: 'es', gender: 'M', model: 'es_ES-davefx-medium', label: 'Masculina · España', note: 'Voz grave y natural', size: 63e6 },
  { key: 'es-M2', lang: 'es', gender: 'M', model: 'es_ES-sharvard-medium', speaker: 'M', speakerId: 0, label: 'Masculina 2 · España', note: 'Comparte descarga con la femenina', size: 77e6, more: true },
  { key: 'es-F4', lang: 'es', gender: 'F', model: 'es_ES-mls_9972-low', label: 'Femenina 2 · España', note: 'Calidad baja (16 kHz): más sencilla y algo metálica', size: 63e6, more: true, low: true },
  { key: 'es-F5', lang: 'es', gender: 'F', model: 'es_ES-mls_10246-low', label: 'Femenina 3 · España', note: 'Calidad baja (16 kHz): más sencilla y algo metálica', size: 63e6, more: true, low: true },
  { key: 'es-M4', lang: 'es', gender: 'M', model: 'es_ES-carlfm-x_low', label: 'Masculina 3 · España', note: 'Calidad muy baja (x_low): ligera, de las más robóticas', size: 29e6, more: true, low: true },
  /* voces de la comunidad (Hugging Face, no oficiales de Piper): todas «es_ES», una sola voz por modelo */
  { key: 'es-F6', lang: 'es', gender: 'F', model: 'es_ES-angelina-e1199-medium', src: { repo: 'Dancenteno/piper-es-angelina', file: 'es_ES-angelina-e1199-medium' }, community: true, label: 'Angelina · Femenina', note: 'Grabaciones reales de una lectora (LibriVox)', size: 63.5e6, more: true },
  { key: 'es-F7', lang: 'es', gender: 'F', model: 'es_ES-alba-mejor_mos-medium', src: { repo: 'Dancenteno/voz-alba-piper', file: 'es_ES-alba-mejor_mos-medium' }, community: true, label: 'Alba · Femenina', note: 'Cálida e íntima (voz sintética)', size: 63.5e6, more: true },
  { key: 'es-F8', lang: 'es', gender: 'F', model: 'es_ES-sabina-mejor_mos-medium', src: { repo: 'Dancenteno/voz-sabina-piper', file: 'es_ES-sabina-mejor_mos-medium' }, community: true, label: 'Sabina · Femenina', note: 'Madura, grave y pausada (voz sintética)', size: 63.5e6, more: true },
  { key: 'es-M5', lang: 'es', gender: 'M', model: 'es_ES-mateo-mejor_mos-medium', src: { repo: 'Dancenteno/voz-mateo-piper', file: 'es_ES-mateo-mejor_mos-medium' }, community: true, label: 'Mateo · Masculina', note: 'Suave y cercana, de cuentacuentos (voz sintética)', size: 63.5e6, more: true },
  { key: 'es-M6', lang: 'es', gender: 'M', model: 'es_ES-homero-mejor_mos-medium', src: { repo: 'Dancenteno/voz-homero-piper', file: 'es_ES-homero-mejor_mos-medium' }, community: true, label: 'Homero · Masculina', note: 'Grave y solemne, tono épico (voz sintética)', size: 63.5e6, more: true },
  { key: 'es-M7', lang: 'es', gender: 'M', model: 'es_ES-atlas-mejor_mos-medium', src: { repo: 'Dancenteno/voz-atlas-piper', file: 'es_ES-atlas-mejor_mos-medium' }, community: true, label: 'Atlas · Masculina', note: 'Grave, estilo documental (voz sintética)', size: 63.5e6, more: true },
  { key: 'es-M8', lang: 'es', gender: 'M', model: 'es_ES-carlfm-high', src: { repo: 'friyin/vits-piper-es_ES-carlfm-high', file: 'es_ES-carlfm-high' }, community: true, heavy: true, label: 'Carlos · Masculina', note: 'Más calidad que la x_low, pero muy pesada: puede fallar en iPhone con poca memoria', size: 114e6, more: true },
  /* Kokoro (experimental): un único modelo compartido de 92 MB + una voz de 0,5 MB cada una */
  { key: 'es-K1', lang: 'es', gender: 'F', engine: 'kokoro', kvoice: 'ef_dora', model: 'kokoro-82m-v1.0-q8', experimental: true, label: 'Dora · Femenina (Kokoro)', note: 'Experimental · más natural, más lenta · acento sin verificar', size: 93e6, more: true },
  { key: 'es-K2', lang: 'es', gender: 'M', engine: 'kokoro', kvoice: 'em_alex', model: 'kokoro-82m-v1.0-q8', experimental: true, label: 'Alex · Masculina (Kokoro)', note: 'Experimental · más natural, más lenta · acento sin verificar', size: 93e6, more: true },
  { key: 'es-K3', lang: 'es', gender: 'M', engine: 'kokoro', kvoice: 'em_santa', model: 'kokoro-82m-v1.0-q8', experimental: true, label: 'Santa · Masculina (Kokoro)', note: 'Experimental · voz grave de Papá Noel, tono muy marcado', size: 93e6, more: true },
  { key: 'en-F1', lang: 'en', gender: 'F', model: 'en_US-amy-medium', label: 'Female · English (US)', note: 'Clear and warm', size: 63e6 },
  { key: 'en-M1', lang: 'en', gender: 'M', model: 'en_US-ryan-medium', label: 'Male · English (US)', note: 'Steady narrator voice', size: 63e6 },
  { key: 'en-F2', lang: 'en', gender: 'F', model: 'en_GB-alba-medium', label: 'Female 2 · English (UK)', note: 'British accent', size: 63e6, more: true },
  { key: 'en-M2', lang: 'en', gender: 'M', model: 'en_GB-alan-medium', label: 'Male 2 · English (UK)', note: 'British accent', size: 63e6, more: true },
  { key: 'en-K1', lang: 'en', gender: 'F', engine: 'kokoro', kvoice: 'af_heart', model: 'kokoro-82m-v1.0-q8', experimental: true, label: 'Heart · Female (Kokoro, US)', note: 'Experimental · the most natural Kokoro voice', size: 93e6, more: true },
  { key: 'en-K2', lang: 'en', gender: 'F', engine: 'kokoro', kvoice: 'af_bella', model: 'kokoro-82m-v1.0-q8', experimental: true, label: 'Bella · Female (Kokoro, US)', note: 'Experimental · warm and expressive', size: 93e6, more: true },
  { key: 'en-K3', lang: 'en', gender: 'M', engine: 'kokoro', kvoice: 'am_michael', model: 'kokoro-82m-v1.0-q8', experimental: true, label: 'Michael · Male (Kokoro, US)', note: 'Experimental · steady narrator', size: 93e6, more: true },
  { key: 'en-K4', lang: 'en', gender: 'F', engine: 'kokoro', kvoice: 'bf_emma', espeak: 'en-gb', model: 'kokoro-82m-v1.0-q8', experimental: true, label: 'Emma · Female (Kokoro, UK)', note: 'Experimental · British accent', size: 93e6, more: true },
  { key: 'en-K5', lang: 'en', gender: 'M', engine: 'kokoro', kvoice: 'bm_george', espeak: 'en-gb', model: 'kokoro-82m-v1.0-q8', experimental: true, label: 'George · Male (Kokoro, UK)', note: 'Experimental · British accent', size: 93e6, more: true }
];
AB.voiceFor = (lang, gender) => AB.VOICES.find(v => v.lang === lang && v.gender === gender && !v.more) || AB.VOICES.find(v => v.lang === lang && v.gender === gender) || AB.VOICES[0];
/* claves de la v2 (voces de México, ya retiradas): se redirigen a la voz de España del mismo género */
AB.VOICE_ALIAS = { 'es-F2': 'es-F1', 'es-M3': 'es-M1' };
AB.voiceByKey = k => { k = AB.VOICE_ALIAS[k] || k; return AB.VOICES.find(v => v.key === k) || AB.VOICES[0]; };
AB.voiceUrls = function (v) {
  if (v.engine === 'kokoro') { const k = AB.CFG.kokoro; return { onnx: k.base + k.model, json: k.base + 'tokenizer.json', bin: k.base + 'voices/' + v.kvoice + '.bin', map: k.piperMap }; }
  if (v.src) { const u = 'https://huggingface.co/' + v.src.repo + '/resolve/main/' + v.src.file; return { onnx: u + '.onnx', json: u + '.onnx.json' }; }
  const p = v.model.split('-'), loc = p[0], name = p.slice(1, -1).join('-'), q = p[p.length - 1], fam = loc.split('_')[0];
  const base = AB.CFG.models + fam + '/' + loc + '/' + name + '/' + q + '/' + v.model;
  return { onnx: base + '.onnx', json: base + '.onnx.json' };
};

/* todos los archivos que ocupa una voz (para borrarla); en Kokoro el modelo se comparte, así que se borran el modelo, el vocabulario y todas sus voces */
AB.voiceFiles = function (v) {
  const u = AB.voiceUrls(v);
  if (v.engine !== 'kokoro') return [u.onnx, u.json];
  const out = [u.onnx, u.json, u.map]; AB.VOICES.filter(x => x.engine === 'kokoro').forEach(x => out.push(AB.voiceUrls(x).bin)); return out;
};

/* ================= carga de scripts y descargas con caché ================= */
const L = AB.libs = {};
L.script = function (url) {
  return new Promise((res, rej) => {
    const s = document.createElement('script'); s.src = url; s.async = true; if (/^https?:/i.test(url)) s.crossOrigin = 'anonymous';
    s.onload = () => res(url); s.onerror = () => { s.remove(); rej(new Error('No se pudo cargar ' + url)); };
    document.head.appendChild(s);
  });
};
L.firstOf = async function (urls, check) {
  let last = null;
  for (const u of urls) { try { await L.script(u); if (!check || check()) return u; } catch (e) { last = e; } }
  throw last || new Error('No se pudo cargar ninguna copia de la librería.');
};
L.lame = async function () {
  if (root.lamejs && root.lamejs.Mp3Encoder) return root.lamejs;
  if (!L._lame) L._lame = L.firstOf(AB.CFG.lame, () => root.lamejs && root.lamejs.Mp3Encoder).then(() => root.lamejs).catch(e => { L._lame = null; throw e; });
  return L._lame;
};
/* pdf.js: se descarga como texto y se importa desde un «blob:» (así no depende de que el servidor sirva .mjs con el tipo MIME correcto,
   cosa que Safari exige y muchos alojamientos sencillos no cumplen). Si falla, se prueba la importación directa. */
L.pdfInfo = { mode: '', errors: [] };
L.pdf = function () {
  if (L._pdf) return L._pdf;
  const msg = e => String(e && e.message || e).slice(0, 160);
  const fetchText = async url => { const r = await fetch(url, { cache: 'force-cache' }); if (!r.ok) throw new Error('HTTP ' + r.status + ' en ' + url); return r.text(); };
  const mk = t => URL.createObjectURL(new Blob([t], { type: 'text/javascript' }));
  L._pdf = (async () => {
    const errs = L.pdfInfo.errors = [];
    try {
      const both = await Promise.all([fetchText(AB.CFG.pdf), fetchText(AB.CFG.pdfWorker)]);
      const m = await import(/* @vite-ignore */ mk(both[0])); m.GlobalWorkerOptions.workerSrc = mk(both[1]); L.pdfInfo.mode = 'bloque'; return m;
    } catch (e) { errs.push('bloque: ' + msg(e)); }
    try { const m = await import(/* @vite-ignore */ AB.CFG.pdf); m.GlobalWorkerOptions.workerSrc = AB.CFG.pdfWorker; L.pdfInfo.mode = 'directo'; return m; } catch (e) { errs.push('directo: ' + msg(e)); }
    const err = new Error(errs.join(' · ')); err.detail = errs; throw err;
  })().catch(e => { L._pdf = null; throw e; });
  return L._pdf;
};
/* ---- cancelación ---- */
const abortErr = () => { const e = new Error('Cancelado'); e.name = 'AbortError'; return e; };
AB.abortError = abortErr;
AB.isAbort = (e, sig) => !!((e && e.name === 'AbortError') || (sig && sig.aborted));
/* Espera una promesa, pero se libera al instante si se cancela; si el resultado llega tarde, onLate lo recoge (p. ej. para liberarlo) */
AB.abortable = function (p, sig, onLate) {
  if (!sig) return p;
  return new Promise((res, rej) => {
    let gone = false; const onAbort = () => { gone = true; rej(abortErr()); };
    if (sig.aborted) onAbort(); else sig.addEventListener('abort', onAbort, { once: true });
    p.then(v => { sig.removeEventListener('abort', onAbort); if (gone) { if (onLate) { try { onLate(v); } catch (e) { /* nada */ } } } else res(v); }, e => { sig.removeEventListener('abort', onAbort); if (!gone) rej(e); });
  });
};
/* controlador que se cancela solo cuando se cancela el padre (y que también se puede cancelar por su cuenta) */
AB.linkedAbort = function (parent) { const c = new AbortController(); if (parent) { if (parent.aborted) c.abort(); else parent.addEventListener('abort', () => c.abort(), { once: true }); } return c; };
const sleepAb = (ms, sig) => new Promise((res, rej) => { if (sig && sig.aborted) return rej(abortErr()); const t = setTimeout(res, ms); if (sig) sig.addEventListener('abort', () => { clearTimeout(t); rej(abortErr()); }, { once: true }); });

/* ================= descargas con caché =================
   Los archivos pequeños se bajan de una vez. Los grandes (voces de 60–110 MB y el modelo de Kokoro, 92 MB) se bajan por TROZOS con peticiones Range,
   varios a la vez y guardando cada trozo según llega: si se corta la conexión, se pausa o se cierra la app, la siguiente vez SOLO se bajan los
   trozos que faltan. Si el servidor no admite Range, se baja en una sola conexión como antes. */
const A = AB.assets = {};
A.has = async function (url, cache) { try { return !!(await (await caches.open(cache || AB.CFG.cacheLibs)).match(url)); } catch (e) { return false; } };
A.PART = { size: 6 * 1048576, par: 4, tries: 4, stall: 25000, min: 8e6 };   // tamaño del trozo, conexiones a la vez, intentos por trozo, ms sin datos = atasco, tamaño mínimo para usar trozos
A.last = null;                                                           // diagnóstico de la última descarga grande (modo, trozos, reintentos…)
const fallbackErr = m => { const e = new Error(m); e.fallback = true; return e; };
const partPre = url => url + (url.indexOf('?') >= 0 ? '&' : '?') + '__abpart=';
const partKey = (url, i, total, ps) => partPre(url) + i + '&t=' + total + '&ps=' + ps;
const partInfo = u => { const m = /__abpart=(\d+)&t=(\d+)&ps=(\d+)/.exec(u); return m ? { i: +m[1], t: +m[2], ps: +m[3] } : null; };
const openParts = async () => { try { return await caches.open(AB.CFG.cacheParts); } catch (e) { return null; } };
const partList = async (pc, url) => { const pre = partPre(url), out = []; try { for (const rq of await pc.keys()) { if (rq.url.indexOf(pre) !== 0) continue; const m = partInfo(rq.url); if (m) out.push({ rq, i: m.i, t: m.t, ps: m.ps }); } } catch (e) { /* nada */ } return out; };
/* trozos guardados de una descarga a medias: { n, bytes, total } */
A.partial = async function (url) {
  const pc = await openParts(); if (!pc) return { n: 0, bytes: 0, total: 0 };
  let n = 0, bytes = 0, total = 0;
  for (const x of await partList(pc, url)) { try { const r = await pc.match(x.rq); bytes += r ? +r.headers.get('content-length') || 0 : 0; n++; total = x.t; } catch (e) { /* nada */ } }
  return { n, bytes, total };
};
A.dropParts = async function (url) { const pc = await openParts(); if (!pc) return 0; let k = 0; for (const x of await partList(pc, url)) { try { await pc.delete(x.rq); k++; } catch (e) { /* nada */ } } return k; };
A.remove = async function (url, cache) { await A.dropParts(url); try { return await (await caches.open(cache || AB.CFG.cacheLibs)).delete(url); } catch (e) { return false; } };

/* lee un cuerpo de respuesta con progreso (y velocidad / tiempo restante) */
A.drain = async function (rsp, o) {
  o = o || {}; const total = +rsp.headers.get('content-length') || o.size || 0, chunks = []; let got = 0; const samples = [];
  const rep = () => { if (!o.progress) return; const now = performance.now(); samples.push([now, got]); while (samples.length > 2 && now - samples[0][0] > 5000) samples.shift(); const a = samples[0], speed = samples.length > 1 && now > a[0] ? (got - a[1]) / ((now - a[0]) / 1000) : 0; o.progress(got, total, { speed, eta: speed > 1 && total > got ? (total - got) / speed : 0, mode: 'stream' }); };
  if (rsp.body && rsp.body.getReader) {
    const rd = rsp.body.getReader(); let last = 0;
    for (;;) { const r = await rd.read(); if (r.done) break; chunks.push(r.value); got += r.value.length; const now = performance.now(); if (now - last > 120) { last = now; rep(); } }
    rep();
  } else { const b = new Uint8Array(await rsp.arrayBuffer()); chunks.push(b); got = b.length; if (o.progress) o.progress(got, got, { speed: 0, eta: 0, mode: 'stream' }); }
  if (got < 16) throw new Error('Descarga vacía');
  return new Blob(chunks, { type: rsp.headers.get('content-type') || 'application/octet-stream' });
};
A.open = async function (url, sig) {
  const rsp = await fetch(url, { mode: 'cors', signal: sig });
  if (!rsp.ok) throw new Error('Error ' + rsp.status + ' al descargar ' + url);
  return rsp;
};

/* descarga por trozos. Devuelve { blob } o, si el servidor ignora Range y responde con el archivo entero, { whole: Response } */
A.ranged = async function (url, o) {
  const P = A.PART, sig = o.signal, pc = await openParts(); if (!pc) throw fallbackErr('sin caché para los trozos');
  const ck = () => { if (sig && sig.aborted) throw abortErr(); };
  const diag = A.last = { url, mode: 'trozos', total: 0, trozos: 0, reutilizados: 0, reintentos: 0, estimado: false, inicio: Date.now() };
  let total = 0, ps = P.size; const stored = {};
  for (const x of await partList(pc, url)) {                       // ¿hay una descarga a medias? se continúa con su mismo plan
    if (!total) { total = x.t; ps = x.ps; }
    if (x.t === total && x.ps === ps) { try { const r = await pc.match(x.rq); stored[x.i] = r ? +r.headers.get('content-length') || 0 : 0; } catch (e) { stored[x.i] = 0; } } else { try { await pc.delete(x.rq); } catch (e) { /* nada */ } }
  }
  const all = AB.linkedAbort(sig);                                   // si un trozo falla del todo (o se cancela), se cancelan los demás
  const fetchRange = (a, b, s) => fetch(url, { mode: 'cors', headers: { Range: 'bytes=' + a + '-' + (b == null ? '' : b) }, signal: s });
  let probe = null, probeCtl = null;
  if (!total) {                                                      // primera vez: la petición del trozo 0 sirve de sonda
    ck(); let r; probeCtl = AB.linkedAbort(all.signal);
    try { r = await fetchRange(0, ps - 1, probeCtl.signal); } catch (e) { if (sig && sig.aborted) throw abortErr(); throw fallbackErr('no se permite Range (' + String(e && e.message || e).slice(0, 80) + ')'); }
    if (r.status === 200) { diag.mode = 'una conexión (el servidor ignora Range)'; return { whole: r }; }
    if (r.status !== 206) throw fallbackErr('HTTP ' + r.status + ' ante Range');
    const cr = /\/(\d+)\s*$/.exec(r.headers.get('content-range') || ''); total = cr ? +cr[1] : 0;
    if (!total) { const pk = await A.peek(url); total = pk.size || 0; }
    if (!total) { total = Math.max(o.size || 0, ps); diag.estimado = true; }
    probe = r;
  }
  diag.total = total; diag.trozoMB = +(ps / 1048576).toFixed(1);
  const n = Math.max(1, Math.ceil(total / ps)), est = diag.estimado, want = i => i < n - 1 ? ps : total - i * ps;
  const live = {}, mem = {}; let doneBytes = 0; const todo = [];
  for (let i = 0; i < n; i++) {
    if (stored[i] != null && (est ? stored[i] > 0 || i === n - 1 : stored[i] === want(i))) { doneBytes += stored[i]; diag.reutilizados++; }
    else { if (stored[i] != null) { try { await pc.delete(partKey(url, i, total, ps)); } catch (e) { /* nada */ } } todo.push(i); }
  }
  const samples = []; let lastEmit = 0;
  const emit = force => {
    if (!o.progress) return; const now = performance.now(); if (!force && now - lastEmit < 120) return; lastEmit = now;
    let got = doneBytes; for (const k in live) got += live[k]; got = Math.min(got, total);
    samples.push([now, got]); while (samples.length > 2 && now - samples[0][0] > 5000) samples.shift();
    const a = samples[0], speed = samples.length > 1 && now > a[0] ? (got - a[1]) / ((now - a[0]) / 1000) : 0;
    o.progress(got, total, { speed, eta: speed > 1 ? (total - got) / speed : 0, mode: 'trozos', reanudada: diag.reutilizados * ps });
  };
  const store = async (i, blob) => { try { await pc.put(partKey(url, i, total, ps), new Response(blob, { headers: { 'content-length': String(blob.size) } })); } catch (e) { mem[i] = blob; } };
  const download = async i => {
    const a = i * ps, b = est && i === n - 1 ? null : Math.min(total, a + ps) - 1;
    for (let t = 1; ; t++) {
      ck(); const lc = i === 0 && probe ? probeCtl : AB.linkedAbort(all.signal); let timer = 0; const kick = () => { clearTimeout(timer); timer = setTimeout(() => lc.abort(), P.stall); };
      try {
        kick(); const rsp = i === 0 && probe ? probe : await fetchRange(a, b, lc.signal); if (i === 0) probe = null;
        if (rsp.status === 416 && est) { await store(i, new Blob([])); clearTimeout(timer); return; }
        if (rsp.status === 200) throw fallbackErr('el servidor respondió 200 a una petición Range');
        if (rsp.status !== 206) { const er = new Error('Error ' + rsp.status + ' al descargar ' + url); er.fatal = rsp.status >= 400 && rsp.status < 500 && rsp.status !== 408 && rsp.status !== 429; throw er; }
        const chunks = []; let got = 0; live[i] = 0;
        if (rsp.body && rsp.body.getReader) { const rd = rsp.body.getReader(); for (;;) { const x = await rd.read(); if (x.done) break; chunks.push(x.value); got += x.value.length; live[i] = got; kick(); emit(); } }
        else { const u8 = new Uint8Array(await rsp.arrayBuffer()); chunks.push(u8); got = u8.length; live[i] = got; }
        const exp = b == null ? 0 : b - a + 1; if (exp && got !== exp) throw new Error('trozo ' + (i + 1) + ' incompleto (' + got + ' de ' + exp + ' bytes)');
        await store(i, new Blob(chunks)); doneBytes += got; delete live[i]; diag.trozos++; clearTimeout(timer); emit(true); return;
      } catch (e) {
        clearTimeout(timer); delete live[i];
        if (sig && sig.aborted) throw abortErr(); if (all.signal.aborted) throw abortErr();
        if (e.fallback || e.fatal || t >= P.tries) throw e;
        diag.reintentos++; await sleepAb(500 * t, all.signal);
      }
    }
  };
  const queue = todo.slice(); let failure = null;
  const worker = async () => { while (queue.length && !failure) { const i = queue.shift(); try { await download(i); } catch (e) { if (!failure) failure = e; all.abort(); return; } } };
  emit(true);
  await Promise.all(Array.from({ length: Math.max(1, Math.min(P.par, todo.length || 1)) }, worker));
  if (sig && sig.aborted) throw abortErr();
  if (failure) { if (failure.fallback) throw failure; const st = await A.partial(url); const er = new Error('La descarga se interrumpió (' + String(failure.message || failure).slice(0, 120) + '). Se guardaron ' + (st.bytes / 1e6).toFixed(0) + ' MB de ' + (total / 1e6).toFixed(0) + ' MB: al volver a intentarlo continúa donde se quedó.'); er.partial = st; throw er; }
  const blobs = [];
  for (let i = 0; i < n; i++) { let bl = mem[i]; if (!bl) { const r = await pc.match(partKey(url, i, total, ps)); if (!r) { await A.dropParts(url); throw new Error('Falta un trozo de la descarga; vuelve a intentarlo.'); } bl = await r.blob(); } blobs.push(bl); }
  const blob = new Blob(blobs, { type: 'application/octet-stream' });
  if (!est && blob.size !== total) { await A.dropParts(url); throw new Error('La descarga llegó incompleta (' + blob.size + ' de ' + total + ' bytes); vuelve a intentarlo.'); }
  diag.fin = Date.now(); return { blob };
};
A.cached = async function (url, o) {
  o = o || {}; const sig = o.signal; let c = null;
  try { c = await caches.open(o.cache || AB.CFG.cacheLibs); } catch (e) { c = null; }
  if (c) { const hit = await c.match(url); if (hit) return o.blob ? hit.blob() : hit.arrayBuffer(); }
  if (sig && sig.aborted) throw abortErr();
  let blob = null, whole = null;
  if (c && (o.size || 0) >= A.PART.min && o.ranged !== false && typeof AbortController !== 'undefined') {
    try { const r = await A.ranged(url, o); if (r.whole) whole = r.whole; else blob = r.blob; }
    catch (e) { if (!e || !e.fallback || (sig && sig.aborted)) throw e; (A.last || (A.last = {})).fallback = String(e.message || e).slice(0, 120); }
  }
  if (!blob) { const big = (o.size || 0) >= A.PART.min; if (big && !whole) A.last = { url, mode: 'una conexión', inicio: Date.now(), fallback: A.last && A.last.url === url ? A.last.fallback : '' }; blob = await A.drain(whole || await A.open(url, sig), o).catch(e => { if (e && e.message === 'Descarga vacía') e.message += ' de ' + url; throw e; }); if (big && A.last && A.last.url === url) A.last.fin = Date.now(); }
  if (c) { const put = () => c.put(url, new Response(blob, { headers: { 'content-type': blob.type, 'content-length': String(blob.size) } })); try { await put(); } catch (e) { /* sin espacio de caché: se usa igualmente */ } }
  A.dropParts(url).catch(() => {});
  return o.blob ? blob : blob.arrayBuffer();
};
A.peek = async function (url) { // tamaño del recurso sin descargarlo
  try { const r = await fetch(url, { method: 'HEAD', mode: 'cors' }); return { ok: r.ok, status: r.status, size: +r.headers.get('content-length') || 0 }; }
  catch (e) { return { ok: false, status: 0, error: e.message }; }
};

/* estilo de la voz: multiplicadores de noise_scale (variación) y noise_w (ritmo) → 0 estable · 1 natural · 2 expresiva */
const EXPR = [{ n: 0.7, w: 0.8 }, { n: 1, w: 1 }, { n: 1.2, w: 1.18 }];

/* progreso monótono (varias descargas a la vez no hacen retroceder la barra) y datos de velocidad / tiempo restante */
const mkProgress = progress => { let hi = 0; return p => { if (!progress) return; if (p && p.frac != null) { hi = Math.max(hi, p.frac); p = Object.assign({}, p, { frac: hi }); } progress(p); }; };
const dlInfo = (stage, g, t, i) => ({ stage, frac: 0.1 + 0.7 * (t ? g / t : 0.5), got: g, total: t, speed: i ? i.speed : 0, eta: i ? i.eta : 0, mode: i ? i.mode : '', resumed: i && i.reanudada ? i.reanudada : 0 });

/* ================= motor Piper (ONNX Runtime Web + espeak-ng WASM), en el propio dispositivo ================= */
class PiperEngine {
  constructor() { this.id = 'piper'; this.ready = false; this.rate = 22050; }
  async load(voice, progress, o) {
    o = o || {}; const sig = o.signal, ck = () => { if (sig && sig.aborted) throw abortErr(); }, P = mkProgress(progress);
    this.voice = voice; const urls = AB.voiceUrls(voice);
    P({ stage: 'Cargando el motor de voz…', frac: 0.02 });
    const lc = AB.linkedAbort(sig); let cfgBuf, modelBuf;
    try {   // fonemizador, configuración y modelo se bajan a la vez
      [, cfgBuf, modelBuf] = await Promise.all([
        this._phon(P, lc.signal),
        A.cached(urls.json, { cache: AB.CFG.cacheVoices, signal: lc.signal }),
        A.cached(urls.onnx, { cache: AB.CFG.cacheVoices, size: voice.size, signal: lc.signal, progress: (g, t, i) => P(dlInfo('Descargando la voz…', g, t, i)) })]);
    } catch (e) { lc.abort(); throw e; }
    ck(); this.cfg = JSON.parse(U.decode(new Uint8Array(cfgBuf)));
    this.rate = (this.cfg.audio && this.cfg.audio.sample_rate) || 22050;
    P({ stage: 'Preparando la voz…', frac: 0.85 });
    this.session = await this._session(modelBuf, sig); ck();
    this.sid = this._pickSpeaker(voice);
    this.espeak = (this.cfg.espeak && this.cfg.espeak.voice) || (voice.lang === 'es' ? 'es' : 'en-us');
    this.inf = this.cfg.inference || { noise_scale: 0.667, length_scale: 1, noise_w: 0.8 };
    P({ stage: 'Probando la voz…', frac: 0.95 });
    const t0 = performance.now(); const test = await this.synth('Hola.', { speed: 1 });
    if (!test || !test.length) throw new Error('La voz no produjo audio.');
    this.warm = performance.now() - t0; this.ready = true; P({ stage: 'Lista', frac: 1 });
  }
  /* Elige el hablante en modelos multivoz: por nombre (F/M, female/male…) y, si no, por el número indicado en el catálogo */
  _pickSpeaker(voice) {
    const map = this.cfg.speaker_id_map || {}, names = Object.keys(map), needs = (this.session.inputNames || []).indexOf('sid') >= 0 || (this.cfg.num_speakers || 1) > 1;
    if (!needs) return null;
    if (voice.speaker) {
      const want = voice.speaker === 'F' ? ['f', 'female', 'femenina', 'mujer', 'woman'] : ['m', 'male', 'masculino', 'hombre', 'man'];
      const hit = names.find(n => want.indexOf(String(n).toLowerCase()) >= 0); if (hit != null) return map[hit];
    }
    return voice.speakerId != null ? voice.speakerId : 0;
  }
  /* ONNX Runtime: prueba cada copia (local, cdnjs, jsDelivr) y, si falla el hilo aparte, trabaja en el principal */
  async _session(buf, sig) {
    const errs = [], ck = () => { if (sig && sig.aborted) throw abortErr(); };
    for (const base of AB.CFG.ort) {
      ck();
      try {
        if (!root.ort || L.ortBase !== base) { root.ort = undefined; await L.script(base + 'ort.min.js'); if (!root.ort) throw new Error('ort.min.js no definió ort'); }
        L.ortBase = base; this.ortBase = base; const env = root.ort.env; env.wasm.wasmPaths = base; env.wasm.numThreads = 1; env.logLevel = 'error';
        for (const proxy of (L.ortProxy != null ? [L.ortProxy] : [true, false])) {
          try { env.wasm.proxy = proxy; const mk = root.ort.InferenceSession.create(new Uint8Array(buf), { executionProviders: ['wasm'], graphOptimizationLevel: 'all' }); const ses = await Promise.race([AB.abortable(mk, sig, x => { try { x.release(); } catch (e2) { /* nada */ } }), new Promise((_, rej) => setTimeout(() => rej(new Error('tiempo agotado')), proxy ? 90000 : 180000))]); this.proxy = proxy; L.ortProxy = proxy; return ses; }
          catch (e) { if (AB.isAbort(e, sig)) throw e; errs.push(base + (proxy ? ' (hilo aparte)' : '') + ': ' + (e && e.message || e)); }
        }
      } catch (e) { if (AB.isAbort(e, sig)) throw e; errs.push(base + ': ' + (e && e.message || e)); this.ortBase = null; L.ortBase = null; L.ortProxy = null; }
    }
    throw new Error('No se pudo iniciar ONNX Runtime. ' + errs.slice(-3).join(' · '));
  }
  async _phon(P, sig) {
    if (this.phon) return;
    let lastErr = null;
    for (const base of AB.CFG.phon) {
      if (sig && sig.aborted) throw abortErr();
      try {
        P({ stage: 'Cargando el fonemizador…', frac: 0.05 });
        const [wasm, data] = await Promise.all([A.cached(base + '.wasm', { signal: sig }), A.cached(base + '.data', { signal: sig })]);
        if (typeof root.createPiperPhonemize !== 'function') {
          try { await L.script(base + '.js'); } catch (e) { /* puede ser módulo ES */ }
          if (typeof root.createPiperPhonemize !== 'function') { const m = await import(/* @vite-ignore */ new URL(base + '.js', root.location.href).href); root.createPiperPhonemize = m.default || m.createPiperPhonemize; }
        }
        if (typeof root.createPiperPhonemize !== 'function') throw new Error('El fonemizador no se inicializó.');
        this.phon = { base, wasm, data }; return;
      } catch (e) { if (AB.isAbort(e, sig)) throw e; lastErr = e; }
    }
    throw new Error('No se pudo cargar el fonemizador (espeak-ng). ' + (lastErr && lastErr.message || ''));
  }
  async phonemize(text) {
    const run = async useHook => {
      const lines = []; let err = '';
      const opts = { print: s => { lines.push(s); }, printErr: s => { err += s + '\n'; }, noInitialRun: true, wasmBinary: this.phon.wasm, locateFile: f => f.endsWith('.wasm') ? this.phon.base + '.wasm' : f.endsWith('.data') ? this.phon.base + '.data' : f };
      if (useHook) opts.getPreloadedPackage = () => this.phon.data;
      const mod = await root.createPiperPhonemize(opts);
      mod.callMain(['-l', this.espeak, '--input', JSON.stringify([{ text }]), '--espeak_data', '/espeak-ng-data']);
      const out = [];
      lines.forEach(s => { try { const j = JSON.parse(s); if (j && j.phoneme_ids && j.phoneme_ids.length) out.push(j.phoneme_ids); } catch (e) { /* línea que no es JSON */ } });
      if (!out.length) throw new Error('El fonemizador no devolvió sonidos para «' + text.slice(0, 40) + '». ' + err.slice(0, 160));
      return out;
    };
    try { return await run(!this.noHook); }
    catch (e) { if (this.noHook) throw e; this.noHook = true; return run(false); }
  }
  /* número de hablante de otra voz del MISMO modelo (modelos multivoz como sharvard: F y M comparten descarga) */
  sidFor(voice) { return this._pickSpeaker(voice); }
  async _infer(ids, speed, expr, sid) {
    const ex = EXPR[expr == null ? 1 : expr] || EXPR[1];
    const n = ids.length, T = root.ort.Tensor;
    const feeds = {
      input: new T('int64', BigInt64Array.from(ids, v => BigInt(v)), [1, n]),
      input_lengths: new T('int64', BigInt64Array.from([BigInt(n)]), [1]),
      scales: new T('float32', Float32Array.from([this.inf.noise_scale * ex.n, this.inf.length_scale / (speed || 1), this.inf.noise_w * ex.w]), [3])
    };
    const sd = sid != null ? sid : this.sid;
    if (sd != null) feeds.sid = new T('int64', BigInt64Array.from([BigInt(sd)]), [1]);
    const res = await this.session.run(feeds);
    const out = res.output || res[Object.keys(res)[0]];
    return out.data;
  }
  async synth(text, o) {
    o = o || {}; const sents = await this.phonemize(text), parts = []; let total = 0;
    const gap = new Float32Array(Math.round(this.rate * 0.24));
    for (let i = 0; i < sents.length; i++) { const pcm = await this._infer(sents[i], o.speed, o.expr, o.sid); parts.push(pcm); total += pcm.length; if (i + 1 < sents.length) { parts.push(gap); total += gap.length; } }
    const out = new Float32Array(total); let p = 0; parts.forEach(a => { out.set(a, p); p += a.length; });
    return out;
  }
  dispose() { try { this.session && this.session.release && this.session.release(); } catch (e) { /* nada */ } this.session = null; this.ready = false; }
}

/* ================= motor Kokoro (EXPERIMENTAL): Kokoro-82M v1.0 ONNX cuantizado (q8), 24 kHz, voces es/en =================
   Mismo espeak-ng que Piper para los fonemas: el fonemizador devuelve números de fonema de Piper; se invierten con el mapa estándar de Piper
   (un .json pequeño) para recuperar los símbolos IPA, se ajustan como hace misaki (africadas y diptongos) y se convierten con el vocabulario
   oficial de Kokoro (tokenizer.json). Entradas del modelo: input_ids (int64 [1,n+2], con 0 delante y detrás), style (float32 [1,256]: fila n del
   archivo de la voz, que tiene 510 filas) y speed (float32 [1]). Salida: waveform. */
const KOKORO_MAXPH = 300;
class KokoroEngine extends PiperEngine {
  constructor() { super(); this.id = 'kokoro'; this.rate = 24000; this.styles = {}; this.last = null; }
  async load(voice, progress, o) {
    o = o || {}; const sig = o.signal, ck = () => { if (sig && sig.aborted) throw abortErr(); }, P = mkProgress(progress), K = AB.CFG.kokoro;
    this.voice = voice; this.lang = voice.lang; this.espeak = voice.espeak || (voice.lang === 'es' ? 'es' : 'en-us'); const u = AB.voiceUrls(voice);
    P({ stage: 'Descargando Kokoro…', frac: 0.02 });
    const lc = AB.linkedAbort(sig), C = { cache: AB.CFG.cacheVoices, signal: lc.signal }; let tokBuf, mapBuf, modelBuf;
    try {   // fonemizador, vocabulario, mapa, voz y modelo (92 MB, por trozos) se bajan a la vez
      [, tokBuf, mapBuf, , modelBuf] = await Promise.all([
        this._phon(P, lc.signal), A.cached(u.json, C), A.cached(u.map, C), this.ensureVoice(voice, lc.signal),
        A.cached(u.onnx, Object.assign({ size: K.modelSize, progress: (g, t, i) => P(dlInfo('Descargando Kokoro…', g, t, i)) }, C))]);
    } catch (e) { lc.abort(); throw e; }
    ck(); const tok = JSON.parse(U.decode(new Uint8Array(tokBuf))), vocab = (tok.model && tok.model.vocab) || tok.vocab;
    if (!vocab || vocab[' '] == null || Object.keys(vocab).length < 50) throw new Error('El vocabulario de Kokoro no es válido (tokenizer.json).');
    this.vocab = vocab;
    const pm = JSON.parse(U.decode(new Uint8Array(mapBuf))).phoneme_id_map; if (!pm) throw new Error('No se pudo leer el mapa de fonemas de Piper.');
    this.inv = {}; this.skip = {}; Object.keys(pm).forEach(k => { [].concat(pm[k]).forEach(i => { this.inv[i] = k; if (k === '_' || k === '^' || k === '$') this.skip[i] = 1; }); });
    P({ stage: 'Preparando Kokoro…', frac: 0.85 });
    this.session = await this._session(modelBuf, sig); this.inNames = this.session.inputNames || []; ck();
    P({ stage: 'Probando la voz…', frac: 0.95 });
    const t0 = performance.now(); const test = await this.synth(voice.lang === 'es' ? 'Hola.' : 'Hello.', { speed: 1 });
    if (!test || !test.length) throw new Error('Kokoro no produjo audio.');
    let pk = 0; for (let i = 0; i < test.length; i += 5) { const a = Math.abs(test[i]); if (a !== a) throw new Error('Kokoro devolvió audio inválido (NaN).'); if (a > pk) pk = a; }
    if (pk < 0.003) throw new Error('Kokoro devolvió silencio: el modelo o el fonemizador no son compatibles con este dispositivo.');
    this.warm = performance.now() - t0; this.ready = true; P({ stage: 'Lista', frac: 1 });
  }
  async ensureVoice(v, sig) {
    const k = v.kvoice; if (this.styles[k]) return;
    const buf = await A.cached(AB.voiceUrls(v).bin, { cache: AB.CFG.cacheVoices, signal: sig }), f = new Float32Array(buf);
    if (f.length < 512 || f.length % 256) throw new Error('El archivo de la voz «' + k + '» no es válido (' + buf.byteLength + ' bytes).');
    this.styles[k] = f;
  }
  sidFor(v) { return v.kvoice; }
  _meta(key) { return AB.VOICES.find(v => v.engine === 'kokoro' && v.kvoice === key) || this.voice; }
  _toPh(ids) { let s = ''; for (let i = 0; i < ids.length; i++) { if (this.skip[ids[i]]) continue; const c = this.inv[ids[i]]; if (c != null) s += c; } return s; }
  /* ajustes de fonemas hacia el alfabeto de Kokoro (misaki): africadas y, en inglés, diptongos; el modo «inglés» (r→ɹ, j→k) es opcional para español */
  _post(ph) {
    ph = ph.replace(/ʲ/g, 'j').replace(/ɬ/g, 'l').replace(/tʃ/g, 'ʧ').replace(/dʒ/g, 'ʤ');
    if (this.lang === 'en') {
      ph = ph.replace(/aɪ/g, 'I').replace(/aʊ/g, 'W').replace(/eɪ/g, 'A').replace(/oʊ/g, 'O').replace(/əʊ/g, 'Q').replace(/ɔɪ/g, 'Y').replace(/ɚ/g, 'əɹ').replace(/ɐ/g, 'ə').replace(/r/g, 'ɹ').replace(/x/g, 'k');
      ph = ph.replace(/ z(?=[;:,.!?¡¿—…"«»“” ]|$)/g, 'z'); if (this.espeak === 'en-us') ph = ph.replace(/(nˈaɪn)ti(?!ː)/g, '$1di').replace(/(nˈIn)ti(?!ː)/g, '$1di');
    } else if (AB.CFG.kokoroMode === 'en') ph = ph.replace(/r/g, 'ɹ').replace(/x/g, 'k');
    return ph;
  }
  _chunks(ph) {
    const out = []; let s = ph.trim();
    while (s.length > KOKORO_MAXPH) { let cut = Math.max(s.lastIndexOf(',', KOKORO_MAXPH), s.lastIndexOf(';', KOKORO_MAXPH), s.lastIndexOf(':', KOKORO_MAXPH)); if (cut < 100) cut = s.lastIndexOf(' ', KOKORO_MAXPH); if (cut < 100) cut = KOKORO_MAXPH; out.push(s.slice(0, cut + 1).trim()); s = s.slice(cut + 1).trim(); }
    if (s) out.push(s); return out;
  }
  _tokens(ph, info) { const t = []; for (const c of Array.from(ph)) { const id = this.vocab[c]; if (id == null) { if (info) info.dropped[c] = (info.dropped[c] || 0) + 1; } else t.push(id); } return t; }
  async _inferK(tokens, speed, style) {
    const T = root.ort.Tensor, n = Math.min(tokens.length, 509), ids = new BigInt64Array(n + 2); for (let i = 0; i < n; i++) ids[i + 1] = BigInt(tokens[i]);
    let off = n * 256; if (off + 256 > style.length) off = style.length - 256;
    const name = this.inNames.indexOf('input_ids') >= 0 ? 'input_ids' : this.inNames.indexOf('tokens') >= 0 ? 'tokens' : (this.inNames[0] || 'input_ids');
    const mk = sp => { const f = {}; f[name] = new T('int64', ids, [1, n + 2]); f.style = new T('float32', style.slice(off, off + 256), [1, 256]); f.speed = sp; return f; };
    let res; const spd = speed || 1;
    try { res = await this.session.run(mk(new T('float32', Float32Array.of(spd), [1]))); }
    catch (e) { if (!/speed|int32|type/i.test(String(e && e.message || e))) throw e; res = await this.session.run(mk(new T('int32', Int32Array.of(Math.max(1, Math.round(spd))), [1]))); }
    const out = res.waveform || res[Object.keys(res)[0]]; return out.data;
  }
  async synth(text, o) {
    o = o || {}; const key = o.sid || this.voice.kvoice, style = this.styles[key]; if (!style) throw new Error('La voz de Kokoro «' + key + '» no está preparada.');
    const vm = this._meta(key); this.lang = vm.lang; this.espeak = vm.espeak || (vm.lang === 'es' ? 'es' : 'en-us');   // cada voz con su idioma (el modelo se comparte)
    const sents = await this.phonemize(text), parts = []; let total = 0; const info = { ph: [], dropped: {}, chunks: 0 };
    const gapS = new Float32Array(Math.round(this.rate * 0.24)), gapC = new Float32Array(Math.round(this.rate * 0.1));
    for (let i = 0; i < sents.length; i++) {
      const chunks = this._chunks(this._post(this._toPh(sents[i])));
      for (let k = 0; k < chunks.length; k++) {
        const tk = this._tokens(chunks[k], info); info.ph.push(chunks[k]); if (!tk.length) continue;
        const pcm = await this._inferK(tk, o.speed, style); parts.push(pcm); total += pcm.length; info.chunks++;
        if (k + 1 < chunks.length) { parts.push(gapC); total += gapC.length; }
      }
      if (i + 1 < sents.length) { parts.push(gapS); total += gapS.length; }
    }
    this.last = info; const out = new Float32Array(total); let p = 0; parts.forEach(a => { out.set(a, p); p += a.length; });
    return out;
  }
}

/* ================= motor alternativo: librería @mintplex-labs/piper-tts-web (solo voces de un hablante) ================= */
class AltEngine {
  constructor() { this.id = 'alt'; this.ready = false; this.rate = 22050; }
  async load(voice, progress) {
    if (voice.speaker || voice.src) throw new Error('El motor alternativo no admite esta voz.');
    const P = p => { if (progress) progress(p); };
    P({ stage: 'Cargando motor alternativo…', frac: 0.05 });
    this.lib = await import(/* @vite-ignore */ AB.CFG.piperAlt);
    this.voiceId = voice.model;
    await this.lib.download(this.voiceId, p => { if (p && p.total) P({ stage: 'Descargando la voz…', frac: 0.1 + 0.8 * (p.loaded / p.total) }); });
    const t = await this.synth('Hola.', { speed: 1 }); if (!t.length) throw new Error('La voz no produjo audio.');
    this.ready = true;
  }
  async synth(text) {
    const wav = await this.lib.predict({ text, voiceId: this.voiceId });
    const Ctx = root.OfflineAudioContext || root.webkitOfflineAudioContext;
    const ab = await new Ctx(1, 1, 22050).decodeAudioData(await wav.arrayBuffer());
    this.rate = ab.sampleRate; return ab.getChannelData(0).slice();
  }
  dispose() { this.ready = false; }
}

/* ================= motor de demostración (sin voz real: solo para probar todo el proceso) ================= */
class DemoEngine {
  constructor() { this.id = 'demo'; this.ready = false; this.rate = 22050; }
  async load(voice, progress) { this.f0 = voice && voice.gender === 'F' ? 210 : 120; if (progress) progress({ stage: 'Modo demostración', frac: 1 }); this.ready = true; }
  async synth(text, o) {
    if (root.__abSynthLog) root.__abSynthLog.push({ text: String(text), f0: this.f0 });
    const speed = (o && o.speed) || 1, r = this.rate, words = String(text).split(/\s+/).filter(Boolean);
    const parts = []; let total = 0; let ph = 0, seed = 1;
    words.forEach((w, wi) => {
      const dur = Math.max(0.12, w.length / 15 / speed), n = Math.round(dur * r), a = new Float32Array(n);
      const f0 = this.f0 * (1 + 0.12 * Math.sin(wi * 0.9));
      for (let i = 0; i < n; i++) {
        const t = i / n, env = Math.sin(Math.PI * t) * 0.5 + 0.1; ph += 2 * Math.PI * f0 / r;
        seed = (seed * 16807) % 2147483647; const noise = (seed / 2147483647 - 0.5) * 0.15;
        a[i] = (Math.sin(ph) * 0.5 + Math.sin(2 * ph) * 0.25 + Math.sin(3 * ph) * 0.12 + noise) * env * 0.5;
      }
      parts.push(a, new Float32Array(Math.round(0.03 * r))); total += n + Math.round(0.03 * r);
    });
    const out = new Float32Array(total); let p = 0; parts.forEach(x => { out.set(x, p); p += x.length; });
    if (root.location && /[?&]slow=1/.test(root.location.search)) await U.sleep(140); else await U.tick();
    return out;
  }
  dispose() { this.ready = false; }
}
AB.engines = { PiperEngine, KokoroEngine, AltEngine, DemoEngine };

/* Crea y carga el motor adecuado: Piper propio; si falla, la librería alternativa */
AB.loadEngine = async function (voice, progress, opts) {
  opts = opts || {}; const sig = opts.signal, ab = e => AB.isAbort(e, sig);
  if (opts.demo) { const d = new DemoEngine(); await d.load(voice, progress); return d; }
  if (sig && sig.aborted) throw abortErr();
  if (voice.engine === 'kokoro') {
    const e = new KokoroEngine();
    try { await e.load(voice, progress, opts); return e; }
    catch (ek) { try { e.dispose(); } catch (x) { /* nada */ } if (ab(ek)) throw abortErr(); if (ek && ek.partial) throw ek; const er = new Error('No se pudo iniciar Kokoro (experimental): ' + String(ek && ek.message || ek).slice(0, 260) + ' Elige una voz de Piper: son las que funcionan seguro.'); er.detail = [String(ek && ek.message || ek)]; throw er; }
  }
  const errs = [];
  try { const e = new PiperEngine(); await e.load(voice, progress, opts); return e; } catch (e1) { if (ab(e1)) throw abortErr(); if (e1 && e1.partial) throw e1; errs.push('Motor principal: ' + (e1 && e1.message || e1)); }
  try { const e = new AltEngine(); await AB.abortable(e.load(voice, progress), sig); return e; } catch (e2) { if (ab(e2)) throw abortErr(); errs.push('Motor alternativo: ' + (e2 && e2.message || e2)); }
  const err = new Error((voice.community ? 'No se pudo iniciar esta voz de la comunidad (' + voice.label.split('·')[0].trim() + '): puede haberse movido o no ser compatible. Prueba otra voz. ' : 'No se pudo iniciar la voz. ') + errs.join(' · ')); err.detail = errs; throw err;
};

/* ================= codificador MP3 (lamejs) con respaldo a WAV ================= */
const M = AB.mp3 = {};
const MP3_RATES = [16000, 22050, 24000, 32000, 44100, 48000];
M.pickRate = r => MP3_RATES.indexOf(r) >= 0 ? r : (r < 20000 ? 16000 : 22050);
class Mp3Enc {
  constructor(lame, rate, kbps) { this.rate = rate; this.enc = new lame.Mp3Encoder(1, rate, kbps); this.ext = 'mp3'; this.mime = 'audio/mpeg'; }
  push(i16) {
    const out = []; const B = 1152 * 16;
    for (let i = 0; i < i16.length; i += B) { const b = this.enc.encodeBuffer(i16.subarray(i, Math.min(i16.length, i + B))); if (b && b.length) out.push(new Uint8Array(b.buffer.slice(b.byteOffset, b.byteOffset + b.length))); }
    return out;
  }
  flush() { const b = this.enc.flush(); return b && b.length ? [new Uint8Array(b.buffer.slice(b.byteOffset, b.byteOffset + b.length))] : []; }
}
class WavEnc {
  constructor(rate) { this.rate = rate; this.ext = 'wav'; this.mime = 'audio/wav'; }
  push(i16) { return [new Uint8Array(i16.buffer.slice(i16.byteOffset, i16.byteOffset + i16.byteLength))]; }
  flush() { return []; }
}
M.createEncoder = async function (rate, kbps, forceWav) {
  if (!forceWav) { try { const lame = await L.lame(); return new Mp3Enc(lame, rate, kbps); } catch (e) { M.lameError = e.message; } }
  return new WavEnc(rate);
};
/* pico absoluto (y limpieza de NaN) */
M.peak = function (f) { let p = 0; for (let i = 0; i < f.length; i++) { const v = f[i]; if (v - v !== 0) { f[i] = 0; continue; } const a = v < 0 ? -v : v; if (a > p) p = a; } return p; };
/* Acondiciona un trozo de voz: volumen uniforme (RMS de las zonas con voz ≈ -17 dBFS), sin saturar, y 3 ms de fundido en los extremos */
M.TARGET_RMS = 0.14;
M.condition = function (f, rate) {
  const n = f.length; if (!n) return f;
  const peak = M.peak(f); if (peak < 1e-5) return f;
  const th = peak * 0.05; let ss = 0, cnt = 0;
  for (let i = 0; i < n; i++) { const a = f[i]; if (a > th || a < -th) { ss += a * a; cnt++; } }
  const rms = cnt ? Math.sqrt(ss / cnt) : peak;
  let g = M.TARGET_RMS / rms; g = Math.min(g, 0.95 / peak, 8); g = Math.max(g, 0.05);
  const fade = Math.min(Math.floor(n / 2), Math.round((rate || 22050) * 0.003));
  for (let i = 0; i < n; i++) { let v = f[i] * g; if (i < fade) v *= i / fade; else if (i >= n - fade) v *= (n - 1 - i) / fade; f[i] = v; }
  return f;
};
/* une las partes y antepone la etiqueta ID3 (MP3) o la cabecera WAV */
/* ¿lo que hay en el Blob es de verdad audio? (cabecera WAV, o tramas MP3 tras la etiqueta ID3) */
M.looksLikeAudio = async function (blob) {
  if (!blob || blob.size < 64) return false;
  const head = new Uint8Array(await blob.slice(0, 12).arrayBuffer());
  if (head[0] === 0x52 && head[1] === 0x49 && head[2] === 0x46 && head[3] === 0x46) return head[8] === 0x57 && head[9] === 0x41 && head[10] === 0x56 && head[11] === 0x45;
  let off = 0; if (head[0] === 0x49 && head[1] === 0x44 && head[2] === 0x33) off = 10 + (((head[6] & 127) << 21) | ((head[7] & 127) << 14) | ((head[8] & 127) << 7) | (head[9] & 127));
  return AB.m4b.mp3Frames(new Uint8Array(await blob.slice(off, off + 16384).arrayBuffer())).frames.length >= 2;
};
M.assemble = function (ext, parts, tags, rate) {
  if (ext === 'wav') {
    let n = 0; parts.forEach(p => { n += p.size != null ? p.size : p.length; });
    const h = U.wavBytes(new Int16Array(0), rate || 22050), dv = new DataView(h.buffer, h.byteOffset, h.byteLength);
    dv.setUint32(4, 36 + n, true); dv.setUint32(40, n, true);
    return new Blob([h].concat(parts), { type: 'audio/wav' });
  }
  return new Blob([U.id3(tags)].concat(parts), { type: 'audio/mpeg' });
};
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · abrir un libro: detecta el formato, lo lee y lo deja listo para la pantalla de revisión */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const U = AB.util, T = AB.text;
const B = AB.book = {};
B.MAX_BYTES = 120 * 1024 * 1024;

B.sniff = function (u8, name) {
  const n = String(name || '').toLowerCase();
  const head = String.fromCharCode.apply(null, Array.from(u8.subarray(0, 8)));
  if (u8.length > 4 && head.slice(0, 5) === '%PDF-') return 'pdf';
  if (u8.length > 12) { const h = String.fromCharCode.apply(null, Array.from(u8.subarray(0, Math.min(u8.length, 1100)))); if (h.indexOf('%PDF-') >= 0) return 'pdf'; }
  if (u8.length > 4 && u8[0] === 0x50 && u8[1] === 0x4b) return 'epub';
  if (u8.length > 68) { const t = String.fromCharCode.apply(null, Array.from(u8.subarray(60, 68))); if (t === 'BOOKMOBI' || t === 'TEXtREAd') return 'mobi'; }
  if (/\.(pdf)$/.test(n)) return 'pdf';
  if (/\.(epub)$/.test(n)) return 'epub';
  if (/\.(mobi|azw|azw3|prc)$/.test(n)) return 'mobi';
  if (/\.(txt|text)$/.test(n)) return 'txt';
  // texto plano sin extensión fiable: pocos bytes de control
  let bad = 0; const m = Math.min(u8.length, 4000); for (let i = 0; i < m; i++) { const c = u8[i]; if (c < 9 || (c > 13 && c < 32)) bad++; }
  return m && bad / m < 0.01 ? 'txt' : null;
};

B.friendly = function (e) {
  const m = String(e && e.message || e);
  if (m === 'GARBLED') return 'No consigo leer bien las letras de este PDF (usa una codificación que mi lector básico no entiende y el lector principal no se pudo cargar). Prueba con la versión EPUB del libro o vuelve a exportar el PDF.';
  if (m === 'SCANNED') return 'Este PDF son imágenes escaneadas, sin texto seleccionable. Puedes reconocer el texto con OCR (tarda unos minutos), o usar una versión con texto (por ejemplo EPUB).';
  if (m === 'CANCELADO') return 'Lectura cancelada.';
  return m;
};

const baseName = n => String(n || '').replace(/^.*[\\/]/, '').replace(/\.[A-Za-z0-9]{2,5}$/, '').replace(/[_]+/g, ' ').replace(/\s+/g, ' ').trim();

/* Abre un File/Blob o {name, bytes}. Devuelve el modelo de libro. */
B.open = async function (file, hooks) {
  hooks = hooks || {};
  const name = file.name || 'libro';
  if (file.size > B.MAX_BYTES) throw new Error('El archivo es demasiado grande (' + U.fmtBytes(file.size) + '). El máximo es ' + U.fmtBytes(B.MAX_BYTES) + '.');
  const u8 = file.bytes instanceof Uint8Array ? file.bytes : new Uint8Array(await file.arrayBuffer());
  if (!u8.length) throw new Error('El archivo está vacío.');
  const kind = B.sniff(u8, name);
  if (!kind) throw new Error('No reconozco este formato. Admito PDF, EPUB, MOBI/AZW3 y TXT.');
  let r;
  try {
    if (kind === 'epub') r = await AB.epub.read(u8, hooks);
    else if (kind === 'mobi') r = await AB.mobi.read(u8, hooks);
    else if (kind === 'txt') r = AB.txt.read(u8, hooks);
    else r = await B.readPdf(u8, hooks);
  } catch (e) { const err = new Error(B.friendly(e)); err.code = e && e.message === 'SCANNED' ? 'SCANNED' : (e && e.message === 'CANCELADO' ? 'CANCELADO' : 'READ'); if (e && e.pages) err.pages = e.pages; throw err; }
  return B.finish(r, name, u8.length);
};

/* PDF: primero pdf.js; si no se puede cargar o falla, el lector propio (solo texto) */
B.readPdf = async function (u8, hooks) {
  const notes = [], fatal = m => m === 'SCANNED' || m === 'GARBLED' || /contraseña/.test(m);
  let lib = hooks.lib || null;
  if (!lib) { try { lib = await AB.libs.pdf(); } catch (e) { notes.push('lector principal: ' + (e && e.message || e)); } }
  if (hooks.ocr) {   // PDF escaneado: se reconoce el texto de cada página (necesita el lector principal para pintarlas)
    if (!lib) throw new Error('El OCR necesita el lector principal de PDF y no se ha podido cargar. Comprueba la conexión e inténtalo de nuevo.');
    try { return await AB.pdf.read(u8, Object.assign({}, hooks, { lib: AB.ocr.wrap(lib, hooks.ocr) })); }
    catch (e) { if (e && e.message === 'SCANNED') throw new Error('Tras el OCR casi no hay texto reconocible. Puede que las páginas estén muy borrosas, torcidas o sean solo imágenes.'); throw e; }
  }
  if (lib) {
    try { return await AB.pdf.read(u8, Object.assign({}, hooks, { lib })); }
    catch (e) { const m = String(e && e.message || e); if (fatal(m)) throw e; notes.push('lector principal: ' + m); }
  }
  try {
    const r = await AB.pdf.read(u8, Object.assign({}, hooks, { lib: AB.pdfmini }));
    r.warnings = (r.warnings || []).concat(['Este PDF se ha leído con el lector básico (el principal no estaba disponible en este dispositivo). Revisa los capítulos y el texto antes de crear el audiolibro.']);
    B.lastPdfNotes = notes; return r;
  } catch (e2) {
    const m2 = String(e2 && e2.message || e2); if (fatal(m2) && !notes.length) throw e2;
    if (m2 === 'SCANNED') throw e2;
    notes.push('lector básico: ' + m2); throw new Error('No he podido leer este PDF. ' + notes.join(' · '));
  }
};

/* Normaliza el resultado de un lector */
B.finish = function (r, name, size) {
  const warnings = (r.warnings || []).slice();
  let chapters = (r.chapters || []).map(c => ({ title: T.cleanTitle(c.title), text: String(c.text || '').trim(), front: !!c.front })).filter(c => c.text.replace(/\s/g, '').length > 0);
  if (!chapters.length) throw new Error('No he encontrado texto que leer en este archivo.');
  chapters.forEach((c, i) => { if (!c.title) c.title = 'Capítulo ' + (i + 1); if (!c.front && T.isFrontMatter(c.title)) c.front = true; c.chars = c.text.length; });
  if (chapters.every(c => c.front)) chapters.forEach(c => { c.front = false; });
  const sample = chapters.filter(c => !c.front).slice(0, 6).map(c => c.text.slice(0, 4000)).join('\n');
  const meta = Object.assign({ title: '', author: '', lang: '' }, r.meta || {});
  let lang = T.langOf(meta.lang), langSure = !!lang;
  if (!lang) { lang = T.detectLang(sample); langSure = !!lang; }
  if (!lang) lang = 'es';
  chapters.forEach((c, i) => { c.id = 'c' + (i + 1); });
  const title = (meta.title || '').trim() || baseName(name) || 'Libro';
  if (chapters.filter(c => !c.front).length > 300) warnings.push('El libro tiene muchísimos capítulos (' + chapters.length + '). Revisa la lista: quizá conviene dejar solo los importantes.');
  return {
    id: U.uid(), name: name, size: size || 0, format: r.format || '', cover: r.cover || null, warnings,
    meta: { title: title, author: (meta.author || '').trim(), lang: lang, langSure: langSure }, chapters
  };
};

/* Parte los capítulos que superen maxChars en varias partes (entre párrafos). Conserva los demás. */
B.splitLong = function (chapters, maxChars) {
  const out = [];
  chapters.forEach(c => {
    if (!maxChars || c.text.length <= maxChars * 1.15) { out.push(Object.assign({}, c)); return; }
    const parts = T.splitLongText(c.text, maxChars);
    if (parts.length < 2) { out.push(Object.assign({}, c)); return; }
    parts.forEach((p, i) => out.push(Object.assign({}, c, { id: c.id + '.' + (i + 1), title: c.title + ' (parte ' + (i + 1) + ' de ' + parts.length + ')', text: p, chars: p.length, part: i + 1, parts: parts.length })));
  });
  return out;
};

/* Plan de trabajo: capítulos elegidos, con número de pista y duración estimada */
B.plan = function (book, sel, o) {
  o = o || {};
  let list = book.chapters.filter(c => sel[c.id] !== false && (sel[c.id] === true || !c.front));
  if (o.splitMax) list = B.splitLong(list, o.splitMax);
  return list.map((c, i) => ({ n: i + 1, id: c.id, title: c.title, text: c.text, chars: c.chars, secs: Math.round(T.estimateSeconds(c.chars, o.speed || 1)) }));
};

/* nombre de archivo de un capítulo: «03 - Título.mp3» */
B.fileName = function (n, total, title, ext) {
  const w = String(total).length < 2 ? 2 : String(total).length;
  return String(n).padStart(w, '0') + ' - ' + U.safeName(title).slice(0, 70).trim() + '.' + (ext || 'mp3');
};
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · almacenamiento local (IndexedDB): libros, textos, audio y trozos intermedios */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const S = AB.store = {};
const DB_NAME = 'audiolibros', DB_VER = 1, STORES = ['books', 'texts', 'audio', 'parts', 'meta'];
let dbp = null;

S.open = function () {
  if (dbp) return dbp;
  dbp = new Promise((res, rej) => {
    if (!root.indexedDB) return rej(new Error('Este navegador no permite guardar datos (IndexedDB no disponible).'));
    const rq = root.indexedDB.open(DB_NAME, DB_VER);
    rq.onupgradeneeded = () => { const db = rq.result; STORES.forEach(n => { if (!db.objectStoreNames.contains(n)) db.createObjectStore(n); }); };
    rq.onsuccess = () => { const db = rq.result; db.onversionchange = () => { db.close(); dbp = null; }; res(db); };
    rq.onerror = () => rej(rq.error || new Error('No se pudo abrir la base de datos.'));
    rq.onblocked = () => rej(new Error('La base de datos está bloqueada por otra pestaña.'));
  }).catch(e => { dbp = null; throw e; });
  return dbp;
};
const tx = (db, store, mode) => db.transaction(store, mode).objectStore(store);
const req = r => new Promise((res, rej) => { r.onsuccess = () => res(r.result); r.onerror = () => rej(r.error); });
const done = t => new Promise((res, rej) => { t.oncomplete = () => res(); t.onerror = () => rej(t.error); t.onabort = () => rej(t.error || new Error('Transacción cancelada')); });

/* El audio y los trozos se guardan SIEMPRE como bytes (ArrayBuffer), nunca como «archivo» (Blob): Safari en iPhone/iPad puede perder
   el fichero que hay detrás de un Blob guardado en IndexedDB (la ficha sigue ahí, pero ya no se puede leer, reproducir ni descargar).
   Al leer se devuelve un Blob nuevo, en memoria. */
S.LOST_MSG = 'El audio guardado de este capítulo está dañado: el dispositivo ya no puede leerlo. Hay que volver a generarlo.';
const lostError = cause => { const e = new Error(S.LOST_MSG); e.lost = true; if (cause) e.cause = (cause.name || 'Error') + ': ' + (cause.message || cause); return e; };
const isBlob = v => typeof root.Blob === 'function' && v instanceof root.Blob;
const bytesOf = async blob => { const ab = await blob.arrayBuffer(); if (ab.byteLength !== blob.size) throw new Error('lectura incompleta (' + ab.byteLength + ' de ' + blob.size + ' bytes)'); return ab; };
const packBin = async b => ({ ab: await bytesOf(b), type: b.type || 'audio/mpeg' });
const BROKEN = /^(NotFoundError|NotReadableError|DataError)$/;   // errores propios de un fichero perdido (los demás pueden ser pasajeros)

S.put = async (store, key, val) => { const db = await S.open(); const t = db.transaction(store, 'readwrite'); t.objectStore(store).put(val, key); return done(t); };
S.get = async (store, key) => { const db = await S.open(); return req(tx(db, store, 'readonly').get(key)); };
S.del = async (store, key) => { const db = await S.open(); const t = db.transaction(store, 'readwrite'); t.objectStore(store).delete(key); return done(t); };
S.range = async (store, prefix, keysOnly) => {
  const db = await S.open(), r = root.IDBKeyRange.bound(prefix, prefix + '\uffff'), os = tx(db, store, 'readonly');
  if (keysOnly) return req(os.getAllKeys(r));
  const keys = await req(os.getAllKeys(r)), vals = await req(tx(db, store, 'readonly').getAll(r));
  return keys.map((k, i) => [k, vals[i]]);
};
S.delRange = async (store, prefix) => { const db = await S.open(); const t = db.transaction(store, 'readwrite'); t.objectStore(store).delete(root.IDBKeyRange.bound(prefix, prefix + '\uffff')); return done(t); };

/* ---- libros ---- */
S.saveBook = async rec => { rec.updatedAt = Date.now(); await S.put('books', rec.id, rec); return rec; };
S.getBook = id => S.get('books', id);
/* modifica un libro dentro de una sola transacción (no pisa cambios que se guarden a la vez); fn devuelve true si hay que guardar */
S.updateBook = async (id, fn) => { const db = await S.open(), t = db.transaction('books', 'readwrite'), os = t.objectStore('books'), r = os.get(id); let out = null; r.onsuccess = () => { out = r.result || null; if (out && fn(out)) os.put(out, id); }; await done(t); return out; };
S.listBooks = async () => { const db = await S.open(); const all = await req(tx(db, 'books', 'readonly').getAll()); return all.sort((a, b) => (b.updatedAt || 0) - (a.updatedAt || 0)); };
const K = (id, n) => id + ':' + String(n).padStart(4, '0');
/* cambia un registro antiguo (Blob) por sus bytes, solo si sigue siendo el mismo (puede haberse borrado o regenerado entretanto) */
const replaceOld = async (store, key, size, rec) => {
  const db = await S.open(), t = db.transaction(store, 'readwrite'), os = t.objectStore(store), r = os.get(key);
  r.onsuccess = () => { if (isBlob(r.result) && r.result.size === size) os.put(rec, key); };
  return done(t);
};
const loadBin = async (store, key) => {
  let v;
  try { v = await S.get(store, key); } catch (e) { if (e && BROKEN.test(e.name)) throw lostError(e); throw e; }
  if (v === undefined || v === null) return null;
  if (isBlob(v)) {   // guardado por una versión anterior: se lee y se convierte; si ya no se puede leer, está perdido
    let ab; try { ab = await bytesOf(v); } catch (e) { throw lostError(e); }
    const type = v.type || 'audio/mpeg';
    try { await replaceOld(store, key, v.size, { ab, type, mig: 1 }); } catch (e) { /* sin sitio: se usa la copia en memoria y se reintentará */ }
    return new Blob([ab], { type });
  }
  if (!v.ab || typeof v.ab.byteLength !== 'number') throw lostError();
  return new Blob([v.ab], { type: v.type || 'audio/mpeg' });
};
S.putText = (id, n, text) => S.put('texts', K(id, n), text);
S.getText = (id, n) => S.get('texts', K(id, n));
S.putAudio = async (id, n, blob) => S.put('audio', K(id, n), await packBin(blob));
S.getAudio = (id, n) => loadBin('audio', K(id, n));
/* datos para el informe de fallos: cómo está guardado el audio de un capítulo (no modifica nada) */
S.audioInfo = async (id, n) => {
  const v = await S.get('audio', K(id, n));
  if (v === undefined || v === null) return { fmt: 'no hay registro', size: 0, type: '', head: '' };
  const old = isBlob(v), ab = old ? await bytesOf(v) : v.ab, u = new Uint8Array(ab.slice(0, 12));
  return { fmt: old ? 'archivo (formato antiguo)' : v.mig ? 'bytes (convertido del formato antiguo)' : 'bytes', size: ab.byteLength, type: v.type || '', head: Array.from(u, x => x.toString(16).padStart(2, '0')).join(' ') };
};
S.delAudio = (id, n) => S.del('audio', K(id, n));
S.delText = (id, n) => S.del('texts', K(id, n));
S.putPart = async (id, n, k, blob) => S.put('parts', K(id, n) + ':' + String(k).padStart(5, '0'), await packBin(blob));
S.getParts = async (id, n) => { const out = []; for (const k of await S.range('parts', K(id, n) + ':', true)) out.push(await loadBin('parts', k)); return out; };
S.delParts = (id, n) => S.delRange('parts', K(id, n) + ':');
S.deleteBook = async id => { await S.del('books', id); for (const st of ['texts', 'audio', 'parts']) await S.delRange(st, id + ':'); };
S.wipe = async () => { const db = await S.open(); for (const st of STORES) { const t = db.transaction(st, 'readwrite'); t.objectStore(st).clear(); await done(t); } };
S.setting = async (k, def) => { try { const v = await S.get('meta', 's:' + k); return v === undefined ? def : v; } catch (e) { return def; } };
S.setSetting = (k, v) => S.put('meta', 's:' + k, v);

S.usage = async function () {
  try { if (root.navigator.storage && root.navigator.storage.estimate) { const e = await root.navigator.storage.estimate(); return { used: e.usage || 0, quota: e.quota || 0 }; } } catch (e) { /* sin estimación */ }
  return { used: 0, quota: 0 };
};
S.persist = async function () { try { return root.navigator.storage && root.navigator.storage.persist ? await root.navigator.storage.persist() : false; } catch (e) { return false; } };
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · cola de generación: capítulo a capítulo, con puntos de control (se puede pausar y reanudar, incluso tras cerrar la app) */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const U = AB.util, T = AB.text, S = AB.store, M = AB.mp3;
const Q = AB.queue = {};
const CHECK_SECS = 75;          // cada ~75 s de audio se guarda un punto de control
const DEFAULT_CPS = 10;         // caracteres de texto por segundo de reloj (estimación inicial prudente)
const DEFAULT_CPS_KOKORO = 3;   // Kokoro es bastante más lento que Piper; la estimación se corrige sola tras el primer capítulo
const ISO3 = { es: 'spa', en: 'eng' };
const STOP = { stop: true };     // señal interna: «pausa pedida» (se usa para soltar la espera de un fragmento en curso)

Q.newBook = function (book, plan, o) {
  const now = Date.now();
  return {
    id: book.id, title: o.title || book.meta.title, author: o.author != null ? o.author : book.meta.author, lang: o.lang || book.meta.lang, format: book.format,
    createdAt: now, updatedAt: now, cover: book.cover ? { bytes: book.cover.bytes, mime: book.cover.mime } : null,
    voice: o.voice, speed: o.speed || 1, kbps: o.kbps || 64, announce: o.announce !== false, expr: o.expr != null ? o.expr : 1, wav: !!o.wav, status: 'idle', error: '',
    pron: Array.isArray(o.pron) ? o.pron : [], dlg: o.dlg && o.dlg.on ? { on: true, voice: o.dlg.voice } : null,
    chapters: plan.map((c, i) => ({ n: i + 1, title: o.titles && o.titles[c.id] ? o.titles[c.id] : c.title, chars: c.chars, secs: c.secs, status: 'pending', ck: null, bytes: 0, dur: 0, crc: 0, ext: '', skipped: 0, error: '' }))
  };
};
/* número que se muestra de un capítulo: su posición actual en el libro (los números internos «n» no cambian aunque se quiten capítulos) */
Q.pos = (book, ch) => book.chapters.findIndex(c => c.n === ch.n) + 1;
Q.totals = function (b) {
  const t = { chars: 0, done: 0, chapters: b.chapters.length, ready: 0, dur: 0, bytes: 0, errors: 0 };
  b.chapters.forEach(c => { t.chars += c.chars; if (c.status === 'done') { t.done += c.chars; t.ready++; t.dur += c.dur; t.bytes += c.bytes; } if (c.status === 'error') t.errors++; });
  return t;
};
/* estimación del tiempo de generación (reloj) */
Q.estimateWall = async function (chars, engineId) { const id = engineId || 'piper', cps = await S.setting('cps_' + id, id === 'kokoro' ? DEFAULT_CPS_KOKORO : DEFAULT_CPS); return chars / Math.max(1, cps); };

class Runner {
  constructor(o) { o = o || {}; this.demo = !!o.demo; this.on = o.on || function () {}; this.running = false; this.stop = false; this.engine = null; this.engineKey = ''; this.bookId = null; this.runId = 0; this.gen = 0; this.ctl = null; this._wake = null; this.abandoned = []; }
  emit(type, d) { try { this.on(Object.assign({ type }, d || {})); } catch (e) { /* el oyente no debe romper la cola */ } }
  /* Pausa INMEDIATA: se suelta la espera del fragmento en curso (que se rehace al reanudar), se cancela una descarga de voz y se guarda el punto de control */
  pause() { this.stop = true; if (this._wake) this._wake(); if (this.ctl) { try { this.ctl.abort(); } catch (e) { /* nada */ } } }
  /* los fragmentos abandonados siguen calculándose un momento en el motor: antes de volver a usarlo se espera a que terminen (nunca dos a la vez) */
  /* espera el fragmento o la pausa, lo que llegue antes. «p» nunca se rechaza (ver fill) */
  raceStop(p) { return new Promise(res => { if (this.stop) return res(STOP); this._wake = () => res(STOP); p.then(v => { this._wake = null; res(v); }); }); }
  async drain() { const d = this.abandoned; if (d && d.length) { this.abandoned = []; await Promise.race([Promise.all(d), U.sleep(60000)]); } }
  /* Carga la voz del narrador y, si el libro lo pide, la de los diálogos (mismo modelo con otro hablante, o un segundo motor) */
  async ensureEngine(book) {
    const key = book.voice + (this.demo ? ':demo' : ''), dk = book.dlg && book.dlg.on ? book.dlg.voice : '';
    if (this.engine && this.engineKey === key && this.engine.ready && this.dlgKey === dk) return this.engine;
    this.disposeEngines();
    const voice = AB.voiceByKey(book.voice);
    const sig = this.ctl ? this.ctl.signal : undefined;
    this.engine = await AB.loadEngine(voice, p => this.emit('engine', p), { demo: this.demo, signal: sig });
    this.engineKey = key; this.dlgKey = dk; this.dlg = null;
    if (dk) {
      const dv = AB.voiceByKey(dk);
      try {
        if (!this.demo && (this.engine.id === 'piper' || this.engine.id === 'kokoro') && dv.model === voice.model && this.engine.sidFor) { if (this.engine.ensureVoice) await this.engine.ensureVoice(dv, sig); this.dlg = { engine: this.engine, sid: this.engine.sidFor(dv), same: true }; }
        else this.dlg = { engine: await AB.loadEngine(dv, p => this.emit('engine', Object.assign({}, p, { stage: 'Voz de los diálogos: ' + (p.stage || '') })), { demo: this.demo, signal: sig }), sid: null };
      } catch (e) { if (AB.isAbort(e, sig)) { this.dlgKey = null; throw e; } this.dlg = null; this.emit('warn', { message: 'No se pudo cargar la voz de los diálogos; se leerá todo con la del narrador. ' + ((e && e.message) || '').slice(0, 140) }); }
    }
    return this.engine;
  }
  disposeEngines() { [this.dlg && !this.dlg.same ? this.dlg.engine : null, this.engine].forEach(e => { try { e && e.dispose && e.dispose(); } catch (x) { /* nada */ } }); this.engine = null; this.dlg = null; }
  async reloadEngine(book) { this.disposeEngines(); return this.ensureEngine(book); }
  pronFor(book) { if (!this._pr || this._pr.id !== book.id) this._pr = { id: book.id, c: T.pronCompile(book.pron) }; return this._pr.c; }

  async run(bookId) {
    if (this.running) return false;
    const my = ++this.runId; this.running = true; this.stop = false; this.bookId = bookId;
    this.ctl = typeof AbortController !== 'undefined' ? new AbortController() : null; this._wake = null;
    let book = null;
    try {
      book = await S.getBook(bookId); if (!book) throw new Error('No encuentro el libro en la biblioteca.');
      book.status = 'running'; book.error = ''; await S.saveBook(book); this.emit('state', { book });
      await this.drain();
      if (!this.stop) await this.ensureEngine(book);
      this.t0 = performance.now(); this.charsDone = 0; this.cps = 0;
      for (const ch of book.chapters) {
        if (this.stop) break;
        if (ch.status === 'done') continue;
        await this.chapter(book, ch);
        if (this.stop) break;
      }
      const left = book.chapters.filter(c => c.status !== 'done').length;
      book.status = left === 0 ? 'done' : (this.stop ? 'paused' : 'error');
      if (left && !this.stop) book.error = book.error || 'Algunos capítulos no se pudieron generar.';
      await S.saveBook(book); this.emit('state', { book });
      if (book.status === 'done') this.emit('done', { book });
      return true;
    } catch (e) {
      if (this.stop && AB.isAbort(e)) {   // pausa durante la descarga o la preparación de la voz: no es un error
        if (book) { book.status = 'paused'; book.error = ''; try { await S.saveBook(book); } catch (e2) { /* nada */ } this.emit('state', { book }); }
        return true;
      }
      if (book) { book.status = 'error'; book.error = (e && e.message) || String(e); try { await S.saveBook(book); } catch (e2) { /* nada */ } this.emit('state', { book }); }
      this.emit('error', { message: (e && e.message) || String(e), detail: e && e.detail });
      return false;
    } finally { if (this.runId === my) { this.running = false; this.stop = false; this.ctl = null; } }
  }

  /* Sintetiza un trozo con la voz del narrador (role 'n') o de los diálogos ('d'). Devuelve {pcm, rate} o null */
  async synthSafe(book, text, st, role) {
    const gen = this.gen, gone = () => this.gen !== gen;   // si se pausó y este fragmento quedó abandonado, no toca el motor (ni lo recarga)
    const speed = book.speed || 1, pick = () => role === 'd' && this.dlg ? this.dlg : { engine: this.engine, sid: undefined };
    const one = async t => { const e = pick(); const pcm = await e.engine.synth(t, { speed, expr: book.expr, sid: e.sid }); return { pcm, rate: e.engine.rate }; };
    for (let attempt = 0; attempt < 2; attempt++) {
      try { const r = await one(text); if (r.pcm && r.pcm.length && M.peak(r.pcm) > 1e-4) { st.fails = 0; return r; } throw new Error('audio vacío o en silencio'); }
      catch (e) { st.lastErr = e; if (gone()) throw e; if (attempt === 0) { try { await this.reloadEngine(book); } catch (e2) { throw e2; } } }
    }
    // último recurso: frase a frase, omitiendo las que fallen
    const sents = T.splitSentences(text), outs = []; let total = 0, rate = 0;
    if (sents.length > 1) {
      for (const s of sents) { if (gone()) throw new Error('abandonado'); try { const r = await one(s); if (r.pcm && r.pcm.length && M.peak(r.pcm) > 1e-4) { outs.push(r.pcm); total += r.pcm.length; rate = r.rate; } } catch (e) { st.skipped++; } }
      if (outs.length) { const all = new Float32Array(total); let o = 0; outs.forEach(p => { all.set(p, o); o += p.length; }); st.fails = 0; return { pcm: all, rate }; }
    }
    st.fails++; st.skipped++;
    if (st.fails >= 6) throw new Error('La voz dejó de responder (varios fragmentos seguidos fallaron' + (st.lastErr ? ': ' + st.lastErr.message : '') + '). Cierra otras pestañas o apps y pulsa «Reanudar».');
    return null;
  }

  async chapter(book, ch) {
    const text = await S.getText(book.id, ch.n);
    if (!text) { ch.status = 'error'; ch.error = 'Falta el texto del capítulo.'; await S.saveBook(book); this.emit('chapter', { book, ch }); return; }
    const chunks = T.chunkChapter(text, { lang: book.lang, title: ch.title, announce: book.announce, pron: this.pronFor(book), dlg: !!(book.dlg && book.dlg.on) });
    const totalChars = chunks.reduce((n, c) => n + c.t.length, 0) || 1;
    const rate = M.pickRate(this.engine.rate), kbps = book.kbps || 64, speed = book.speed || 1;
    let enc = await M.createEncoder(rate, kbps, book.wav || this.forceWav);
    let ck = ch.ck;
    if (ck && (ch.ext && ch.ext !== enc.ext || ck.rate !== rate || ck.n !== chunks.length)) { await S.delParts(book.id, ch.n); ck = null; }
    if (ck && ck.parts) {   // al reanudar: los trozos ya guardados tienen que estar enteros y poder leerse; si no, se empieza el capítulo de nuevo
      let ok = false; try { const ps = await S.getParts(book.id, ch.n); ok = ps.length >= ck.parts && ps.slice(0, ck.parts).reduce((n, p) => n + p.size, 0) === ck.bytes; } catch (e) { if (!e.lost) throw e; }
      if (!ok) ck = null;
    }
    if (!ck) { await S.delParts(book.id, ch.n); ck = { chunk: 0, parts: 0, secs: 0, bytes: 0, rate: rate, n: chunks.length, skipped: 0 }; }
    ch.ck = ck; ch.ext = enc.ext; ch.status = 'working'; ch.error = ''; this.emit('chapter', { book, ch });
    let pieces = [], pieceBytes = 0, pendSecs = 0, charsIn = 0;
    for (let k = 0; k < ck.chunk; k++) charsIn += chunks[k].t.length;
    const st = { fails: 0, skipped: ck.skipped || 0, lastErr: null };
    const addPieces = arr => arr.forEach(a => { pieces.push(a); pieceBytes += a.length; });
    const checkpoint = async next => {
      addPieces(enc.flush());
      if (pieceBytes) { await S.putPart(book.id, ch.n, ck.parts++, new Blob(pieces, { type: enc.mime })); ck.bytes += pieceBytes; }
      ck.chunk = next; ck.secs += pendSecs; ck.skipped = st.skipped; pieces = []; pieceBytes = 0; pendSecs = 0;
      await S.saveBook(book);
      if (next < chunks.length) enc = await M.createEncoder(rate, kbps, enc.ext === 'wav');
    };
    /* Segmentación en dos tiempos: mientras el hilo principal acondiciona y codifica a MP3 el trozo i, el motor (en su hilo aparte)
       ya calcula el trozo i+1. Solo hay UNA síntesis en curso a la vez (slots = 1), así que no cambia la memoria ni el orden. */
    const slots = Math.max(1, Math.min(3, (this.engine && this.engine.slots) || 1)), ahead = AB.CFG.pipeline !== false, pend = new Map(); let nextL = ck.chunk;
    const fill = () => { while (pend.size < slots && nextL < chunks.length) { const j = nextL++; pend.set(j, this.synthSafe(book, chunks[j].t, st, chunks[j].r).then(r => ({ r }), e => ({ e }))); } };
    const settle = async () => { const ps = [...pend.values()]; pend.clear(); await Promise.all(ps); };
    const abandon = () => { const ps = [...pend.values()]; pend.clear(); if (ps.length) { this.gen++; this.abandoned = this.abandoned.concat(ps); } };   // pausa: no se espera a lo que está calculando el motor
    try {
    for (let i = ck.chunk; i < chunks.length; i++) {
      if (this.stop) { abandon(); await checkpoint(i); return; }
      const c = chunks[i], t0 = performance.now();
      fill(); const got = await this.raceStop(pend.get(i));
      if (got === STOP) { abandon(); await checkpoint(i); return; }
      pend.delete(i); if (ahead) fill(); if (got.e) throw got.e;
      const sr = got.r; let pcm = sr && sr.pcm;
      if (pcm) {
        M.condition(pcm, sr.rate);
        if (sr.rate !== rate) pcm = U.resample(pcm, sr.rate, rate);
        const i16 = U.floatToInt16(pcm); addPieces(enc.push(i16)); pendSecs += i16.length / rate;
      }
      const sil = new Int16Array(Math.round(c.p * rate)); addPieces(enc.push(sil)); pendSecs += sil.length / rate;
      charsIn += c.t.length;
      const dt = (performance.now() - t0) / 1000; if (pcm && dt > 0) { const inst = c.t.length / dt; this.cps = this.cps ? this.cps * 0.9 + inst * 0.1 : inst; }
      this.emit('progress', { book, ch, frac: charsIn / totalChars, cps: this.cps, chunk: i + 1, chunks: chunks.length, audioSecs: ck.secs + pendSecs, partial: this.partialChars(book, ch, charsIn / totalChars) });
      if (pendSecs >= CHECK_SECS && i + 1 < chunks.length) await checkpoint(i + 1);
      else await U.tick();
    }
    } finally { await settle(); }
    await checkpoint(chunks.length);
    if (ck.secs < 0.5) { await S.delParts(book.id, ch.n); ch.status = 'error'; ch.ck = null; ch.error = 'No se pudo generar audio de este capítulo.'; await S.saveBook(book); this.emit('chapter', { book, ch }); return; }
    const parts = (await S.getParts(book.id, ch.n)).slice(0, ck.parts);
    const tags = { title: ch.title, artist: book.author, album: book.title, track: Q.pos(book, ch) || ch.n, total: book.chapters.length, genre: 'Audiobook', lang: ISO3[book.lang] || '', comment: 'Creado con Audiolibros', cover: book.cover && book.cover.bytes ? { bytes: new Uint8Array(book.cover.bytes), mime: book.cover.mime } : null };
    const blob = M.assemble(enc.ext, parts, tags, rate);
    ch.crc = await U.crc32Blob(blob); ch.bytes = blob.size; ch.dur = ck.secs; ch.skipped = st.skipped;
    try { await S.putAudio(book.id, ch.n, blob); await Q.verifyStored(book.id, ch.n, blob.size, ch.crc); }
    catch (e) {   // no se da por hecho un capítulo que no se puede volver a leer; los trozos se conservan para reintentarlo
      try { await S.delAudio(book.id, ch.n); } catch (e2) { /* nada */ }
      const msg = 'No se pudo guardar bien el audio de «' + ch.title + '» (comprueba que queda espacio libre y pulsa «Reanudar»). ' + String((e && e.message) || e).slice(0, 140);
      ch.status = 'error'; ch.error = 'No se pudo guardar bien el audio.'; await S.saveBook(book); this.emit('chapter', { book, ch }); throw new Error(msg);
    }
    await S.delParts(book.id, ch.n);
    ch.status = 'done'; ch.ck = null; ch.lost = false; ch.v = AB.CFG.version; await S.saveBook(book);
    if (this.cps > 1 && !this.demo) { try { const prev = await S.setting('cps_' + this.engine.id, 0); await S.setSetting('cps_' + this.engine.id, prev ? prev * 0.5 + this.cps * 0.5 : this.cps); } catch (e) { /* nada */ } }
    this.emit('chapter', { book, ch });
  }
  partialChars(book, ch, frac) { let done = 0; book.chapters.forEach(c => { if (c.status === 'done') done += c.chars; }); return done + ch.chars * frac; }
}
Q.Runner = Runner;

/* ---- audio guardado: comprobación y capítulos dañados ---- */
/* lee de la base de datos lo que se acaba de guardar y comprueba que es idéntico y que es audio */
Q.verifyStored = async function (id, n, size, crc) {
  const back = await S.getAudio(id, n);
  if (!back) throw new Error('No se ha guardado.');
  if (back.size !== size) throw new Error('Tamaño distinto al releer (' + back.size + ' de ' + size + ' bytes).');
  if (await U.crc32Blob(back) !== crc) throw new Error('El contenido cambia al releer.');
  if (!(await M.looksLikeAudio(back))) throw new Error('El archivo generado no parece audio.');
};
/* devuelve el audio de un capítulo terminado; si no está, no se puede leer o no es audio, lanza un error con .lost */
Q.readChapter = async function (book, ch) {
  const blob = await S.getAudio(book.id, ch.n);
  if (!blob && ch.status !== 'done') throw new Error('El capítulo todavía no está generado.');
  if (!blob || (ch.bytes && blob.size !== ch.bytes) || !(await M.looksLikeAudio(blob))) { const e = new Error(S.LOST_MSG); e.lost = true; e.cause = blob ? 'tamaño o contenido incorrecto (' + blob.size + ' bytes)' : 'no hay audio guardado'; throw e; }
  return blob;
};
Q.markLost = (id, ns) => S.updateBook(id, b => { let changed = false; b.chapters.forEach(c => { if (ns.indexOf(c.n) >= 0 && c.status === 'done' && !c.lost) { c.lost = true; changed = true; } }); return changed; });
/* repasa todos los capítulos terminados (convierte de paso los guardados en el formato antiguo); devuelve {idLibro: [capítulos dañados]} */
Q.checkStored = async function () {
  const bad = {};
  for (const b of await S.listBooks()) {
    for (const c of b.chapters) {
      if (c.status !== 'done' || c.lost) continue;
      try { await Q.readChapter(b, c); } catch (e) { if (e.lost) (bad[b.id] = bad[b.id] || []).push(c.n); else throw e; }
      await U.tick();
    }
  }
  return bad;
};

/* ---- salidas: un capítulo o todo el libro en ZIP ---- */
Q.chapterFile = async function (book, ch) {
  const blob = await Q.readChapter(book, ch);
  return { blob, name: AB.book.fileName(Q.pos(book, ch) || ch.n, book.chapters.length, ch.title, ch.ext || 'mp3') };
};
Q.zipBook = async function (book, progress) {
  const files = [], bad = []; let i = 0; const list = book.chapters.filter(c => c.status === 'done' && !c.lost);
  if (!list.length) throw new Error('No hay capítulos terminados (o su audio está dañado).');
  for (const ch of list) {
    let b; try { b = await Q.readChapter(book, ch); } catch (e) { if (!e.lost) throw e; bad.push(ch.n); continue; }
    files.push({ name: U.safeName(book.title) + '/' + AB.book.fileName(Q.pos(book, ch) || ch.n, book.chapters.length, ch.title, ch.ext || 'mp3'), data: b, size: b.size, crc: ch.crc });
    if (progress) progress(++i / list.length);
  }
  if (bad.length) { const e = new Error(bad.length + ' capítulo(s) tienen el audio dañado: ábrelos en el libro y regéneralos.'); e.lost = true; e.chapters = bad; throw e; }
  return U.zipBlob(files);
};
Q.coverOf = book => book.cover && book.cover.bytes ? new Blob([book.cover.bytes], { type: book.cover.mime || 'image/jpeg' }) : null;
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · cola de libros: varios libros uno tras otro, con orden persistente (se conserva al cerrar la app) */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const S = AB.store;
const J = AB.jobs = { ids: [], paused: true, driving: false, current: null, stats: null, getRunner: null, onChange: null, onIdle: null };

const save = () => S.setSetting('jobs', { ids: J.ids, paused: !!J.paused }).catch(() => {});
const emit = () => { try { if (J.onChange) J.onChange(J.state()); } catch (e) { /* el oyente no debe romper la cola */ } };
J.state = () => ({ ids: J.ids.slice(), paused: J.paused, driving: J.driving, current: J.current, pausing: J.pausing() });
/* «Pausando…»: se pidió la pausa pero el generador todavía no se ha detenido (guarda el punto de control o cancela una descarga) */
J.pausing = () => { const r = J.getRunner && J.getRunner(); return !!(J.paused && (J.driving || (r && r.running))); };
J.has = id => J.ids.indexOf(id) >= 0;
J.pos = id => J.ids.indexOf(id) + 1;                       // 1 = el primero; 0 = no está en la cola
J.waiting = () => J.ids.filter(id => id !== J.current).length;

/* Recupera el orden guardado (no arranca nada: la interfaz decide si reanuda) */
J.load = async function () { const v = await S.setting('jobs', null); J.ids = v && Array.isArray(v.ids) ? v.ids.filter(x => typeof x === 'string') : []; J.paused = true; return { ids: J.ids, paused: !!(v && v.paused) }; };
/* Limpia ids de libros que ya no existen o ya están terminados */
J.prune = async function () {
  const keep = []; for (const id of J.ids) { const b = await S.getBook(id); if (b && b.status !== 'done') keep.push(id); }
  if (keep.length !== J.ids.length) { J.ids = keep; await save(); } emit(); return J.ids;
};

/* Añade un libro al final (o al principio) de la cola. resume=false → no despierta una cola en pausa */
J.add = function (id, o) {
  o = o || {}; if (J.current === id) return { pos: 1, behind: false };
  const i = J.ids.indexOf(id); if (i >= 0) J.ids.splice(i, 1);
  if (o.front) J.ids.splice(J.driving && J.current ? 1 : 0, 0, id); else J.ids.push(id);
  if (o.resume !== false) J.paused = false;
  save(); emit(); const pos = J.ids.indexOf(id) + 1; J.kick();
  return { pos, behind: pos > 1 || (J.driving && J.current && J.current !== id) };
};
/* «Empezar / Reanudar» este libro: pasa al frente (detrás del que se esté generando) y la cola continúa */
J.start = function (id) { return J.add(id, { front: true }); };
J.remove = function (id) {
  if (J.current === id) return false;
  const i = J.ids.indexOf(id); if (i < 0) return false; J.ids.splice(i, 1); save(); emit(); return true;
};
J.move = function (id, dir) {
  const i = J.ids.indexOf(id); if (i < 0) return false;
  const lo = J.driving && J.current ? 1 : 0, j = i + (dir < 0 ? -1 : 1);
  if (i < lo || j < lo || j >= J.ids.length) return false;
  const t = J.ids[i]; J.ids[i] = J.ids[j]; J.ids[j] = t; save(); emit(); return true;
};
J.clear = function () { J.ids = J.current ? [J.current] : []; save(); emit(); };
J.pause = function () { J.paused = true; save(); const r = J.getRunner && J.getRunner(); if (r && r.running) r.pause(); emit(); };
J.resume = function () { J.paused = false; save(); emit(); J.kick(); };

J.kick = function () {
  if (J.driving) { if (!J.paused && J.ids.length) J._again = true; return; }   // «Reanudar» pulsado mientras aún se estaba pausando: se arranca de nuevo en cuanto se detenga
  if (J.paused || !J.ids.length) return; J.drive();
};
J.drive = async function () {
  if (J.driving) return; J.driving = true; J._again = false; J.stats = J.stats || { done: 0, failed: 0, titles: [], errors: [] }; emit();
  try {
    while (J.ids.length && !J.paused) {
      const id = J.ids[0], book = await S.getBook(id);
      if (J.paused) break;                                 // la pausa llegó mientras se leía el libro: no se arranca
      if (!book || book.status === 'done') { J.ids.shift(); save(); emit(); continue; }
      J.current = id; emit();
      const runner = J.getRunner(); let ok = false;
      try { ok = await runner.run(id); } catch (e) { ok = false; }
      J.current = null;
      const b2 = await S.getBook(id);
      if (!b2) { J.ids = J.ids.filter(x => x !== id); }
      else if (b2.status === 'done') { J.ids = J.ids.filter(x => x !== id); J.stats.done++; J.stats.titles.push(b2.title); }
      else if (J.paused || b2.status === 'paused' || b2.status === 'idle' || (!ok && b2.status !== 'error')) { save(); break; }   // pausa: se queda en cabeza, sin perder el orden
      else { J.ids = J.ids.filter(x => x !== id); J.stats.failed++; J.stats.errors.push(b2.title + ': ' + (b2.error || 'error')); }   // un libro con error no bloquea a los demás
      save(); emit();
    }
  } finally { J.driving = false; J.current = null; save(); emit(); }
  if (J._again && !J.paused && J.ids.length) { J._again = false; J.kick(); return; }
  if (!J.ids.length && J.stats) { const s = J.stats; J.stats = null; try { if (J.onIdle) J.onIdle(s); } catch (e) { /* nada */ } }
};
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · exportar a M4B (audiolibro de Apple Books): MP4 con audio AAC-LC y capítulos.
   Todo en el propio dispositivo: decodifica los MP3 guardados, los codifica a AAC con WebCodecs (AudioEncoder) y empaqueta el MP4 con un muxer propio. */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const U = AB.util;
const M4 = AB.m4b = {};

/* ================= cajas MP4 ================= */
const be32 = n => new Uint8Array([(n >>> 24) & 255, (n >>> 16) & 255, (n >>> 8) & 255, n & 255]);
const be16 = n => new Uint8Array([(n >>> 8) & 255, n & 255]);
const u8 = (...a) => new Uint8Array(a);
const zeros = n => new Uint8Array(n);
const fcc = s => new Uint8Array([s.charCodeAt(0), s.charCodeAt(1), s.charCodeAt(2), s.charCodeAt(3)]);
const flat = parts => { const o = []; (function w(a) { a.forEach(x => { if (Array.isArray(x)) w(x); else if (x != null) o.push(x); }); })(parts); return o; };
const cat = (...parts) => U.concat(flat(parts));
const box = (t, ...parts) => { const body = cat(parts); return cat(be32(body.length + 8), fcc(t), body); };
const full = (t, ver, flags, ...parts) => box(t, u8(ver, (flags >>> 16) & 255, (flags >>> 8) & 255, flags & 255), parts);
const MATRIX = cat(be32(0x10000), be32(0), be32(0), be32(0), be32(0x10000), be32(0), be32(0), be32(0), be32(0x40000000));
const SFI = [96000, 88200, 64000, 48000, 44100, 32000, 24000, 22050, 16000, 12000, 11025, 8000, 7350];

/* AudioSpecificConfig de AAC-LC (la construimos nosotros: WebKit 26.0 devolvía la «description» del codificador mal formada) */
M4.makeAsc = function (sampleRate, channels) {
  const sfi = SFI.indexOf(sampleRate); if (sfi < 0) throw new Error('Frecuencia de muestreo no admitida en AAC: ' + sampleRate);
  const ch = channels || 1;
  return u8((2 << 3) | (sfi >> 1), ((sfi & 1) << 7) | (ch << 3));
};
/* Si el codificador entrega ADTS (cabecera 0xFFF…), devuelve los fotogramas crudos */
M4.splitAdts = function (b) {
  const out = []; let p = 0;
  while (p + 7 <= b.length && b[p] === 0xFF && (b[p + 1] & 0xF0) === 0xF0) {
    const hdr = (b[p + 1] & 1) ? 7 : 9, len = ((b[p + 3] & 3) << 11) | (b[p + 4] << 3) | (b[p + 5] >> 5);
    if (len < hdr || p + len > b.length) break; out.push(b.subarray(p + hdr, p + len)); p += len;
  }
  return out;
};
M4.stripAdts = b => { const f = M4.splitAdts(b); return f.length ? f[0] : b; };

const desc = (tag, body) => { const len = body.length; return cat(u8(tag), len < 128 ? u8(len) : u8(0x80 | (len >> 7), len & 127), body); };
const esds = (asc, bitrate) => full('esds', 0, 0, desc(0x03, cat(be16(0), u8(0), desc(0x04, cat(u8(0x40, 0x15), u8(0, 6, 0), be32(bitrate), be32(bitrate), desc(0x05, asc))), desc(0x06, u8(2)))));
const mac = s => new Uint8Array([...U.utf8(s)]);
const ilstItem = (type, flags, payload) => box(type, full('data', 0, flags, be32(0), payload));
const clipUtf8 = (s, max) => { let b = U.utf8(s); if (b.length <= max) return b; let n = max; while (n > 0 && (b[n] & 0xC0) === 0x80) n--; return b.subarray(0, n); };

/* Muxer. Dos formas de entrada:
   a) {sampleRate, chapters:[{title, frames:Uint8Array[]}]}   (cómodo para pruebas)
   b) {sampleRate, sizes:Uint32Array, data:(Blob|Uint8Array)[], chapters:[{title, start (segundos)}], duration?}
   + {asc?, bitrate?, meta:{title,author,album,year,genre,comment}, cover:{bytes,mime}, priming?, _only:'chpl'|'qt'} → Blob .m4b */
M4.mux = function (spec) {
  const sr = spec.sampleRate, chn = spec.channels || 1, asc = spec.asc || M4.makeAsc(sr, chn), bitrate = spec.bitrate || 64000;
  let sizes, data, chapters;
  if (spec.sizes) { sizes = spec.sizes; data = spec.data; chapters = spec.chapters || []; }
  else {
    const all = [], parts = []; chapters = [];
    (spec.chapters || []).forEach(c => { chapters.push({ title: c.title, start: all.length * 1024 / sr }); c.frames.forEach(f => { all.push(f.length); parts.push(f); }); });
    sizes = Uint32Array.from(all); data = [U.concat(parts)];
  }
  const nF = sizes.length; if (!nF) throw new Error('No hay audio que empaquetar.');
  let audioBytes = 0; for (let i = 0; i < nF; i++) audioBytes += sizes[i];
  const PRIME = spec.priming == null ? 1024 : spec.priming, MV = 1000, mediaDur = nF * 1024;
  const playSec = Math.max(0.001, spec.duration != null ? Math.min(spec.duration, mediaDur / sr) : (mediaDur - PRIME) / sr), durMv = Math.round(playSec * MV);
  const now = Math.floor(Date.now() / 1000) + 2082844800, meta = spec.meta || {};
  // capítulos: tiempos en segundos, el primero a 0 y crecientes
  const chs = chapters.map((c, i) => ({ title: String(c.title || 'Capítulo ' + (i + 1)), start: Math.min(playSec, Math.max(0, +c.start || 0)) }));
  if (chs.length) chs[0].start = 0; for (let i = 1; i < chs.length; i++) if (chs[i].start < chs[i - 1].start) chs[i].start = chs[i - 1].start;
  chs.forEach((c, i) => { c.end = i + 1 < chs.length ? chs[i + 1].start : playSec; });
  // muestras de la pista de texto QuickTime de capítulos: u16 longitud + UTF-8 + átomo «encd» (UTF-8)
  const qtSamples = chs.map(c => { const t = clipUtf8(c.title, 1000); return cat(be16(t.length), t, be32(12), fcc('encd'), be32(0x100)); });
  const qtMs = chs.map(c => Math.max(1, Math.round(c.end * MV) - Math.round(c.start * MV)));
  const qtBytes = qtSamples.reduce((n, s) => n + s.length, 0);
  const useQt = chs.length > 0 && spec._only !== 'chpl', useChpl = chs.length > 0 && spec._only !== 'qt';
  const CHUNK = 256, nChunks = Math.ceil(nF / CHUNK), lastN = nF - (nChunks - 1) * CHUNK;

  const tkhd = (id, flags, dur, vol) => full('tkhd', 0, flags, be32(now), be32(now), be32(id), be32(0), be32(dur), zeros(8), be16(0), be16(0), be16(vol), be16(0), MATRIX, be32(0), be32(0));
  const hdlr = (type, name) => full('hdlr', 0, 0, be32(0), fcc(type), zeros(12), U.utf8(name + '\0'));
  const mdhd = (ts, dur) => full('mdhd', 0, 0, be32(now), be32(now), be32(ts), be32(dur), be16(0x55C4), be16(0));
  const dinf = () => box('dinf', full('dref', 0, 0, be32(1), full('url ', 0, 1)));
  const stszBox = list => { const b = new Uint8Array(12 + 4 * list.length), dv = new DataView(b.buffer); dv.setUint32(4, 0); dv.setUint32(8, list.length); for (let i = 0; i < list.length; i++) dv.setUint32(12 + 4 * i, list[i]); b[0] = 0; return box('stsz', b); };
  const stcoBox = offs => { const b = new Uint8Array(8 + 4 * offs.length), dv = new DataView(b.buffer); dv.setUint32(4, offs.length); for (let i = 0; i < offs.length; i++) dv.setUint32(8 + 4 * i, offs[i]); return box('stco', b); };

  const moov = base => {
    const offs = []; let off = base, k = 0;
    for (let c = 0; c < nChunks; c++) { offs.push(off); const n = c === nChunks - 1 ? lastN : CHUNK; for (let j = 0; j < n; j++) off += sizes[k++]; }
    const stscA = nChunks === 1 || lastN === CHUNK ? full('stsc', 0, 0, be32(1), be32(1), be32(Math.min(CHUNK, nF)), be32(1)) : full('stsc', 0, 0, be32(2), be32(1), be32(CHUNK), be32(1), be32(nChunks), be32(lastN), be32(1));
    const mp4a = box('mp4a', zeros(6), be16(1), zeros(8), be16(chn), be16(16), be16(0), be16(0), be32((sr * 65536) >>> 0), esds(asc, bitrate));
    const audio = box('trak', tkhd(1, 7, durMv, 0x100), useQt ? box('tref', box('chap', be32(2))) : null,
      box('edts', full('elst', 0, 0, be32(1), be32(durMv), be32(PRIME), be32(0x10000))),
      box('mdia', mdhd(sr, mediaDur), hdlr('soun', 'SoundHandler'),
        box('minf', full('smhd', 0, 0, be16(0), be16(0)), dinf(),
          box('stbl', full('stsd', 0, 0, be32(1), mp4a), full('stts', 0, 0, be32(1), be32(nF), be32(1024)), stscA, stszBox(sizes), stcoBox(offs)))));
    let chap = null;
    if (useQt) {
      const tsd = box('text', zeros(6), be16(1), be32(0), be32(1), zeros(6), zeros(8), zeros(8), be16(0), be16(0), u8(0), be16(0), zeros(6), u8(0));
      const sttsQt = new Uint8Array(8 + 8 * chs.length), dv = new DataView(sttsQt.buffer); dv.setUint32(4, chs.length); chs.forEach((c, i) => { dv.setUint32(8 + 8 * i, 1); dv.setUint32(12 + 8 * i, qtMs[i]); });
      chap = box('trak', tkhd(2, 0, durMv, 0), box('mdia', mdhd(MV, durMv), hdlr('text', 'SubtitleHandler'),
        box('minf', box('gmhd', box('gmin', zeros(4), be16(0x40), be16(0x8000), be16(0x8000), be16(0x8000), be16(0), be16(0)), box('text', MATRIX)), dinf(),
          box('stbl', full('stsd', 0, 0, be32(1), tsd), box('stts', sttsQt), full('stsc', 0, 0, be32(1), be32(1), be32(chs.length), be32(1)), stszBox(qtSamples.map(s => s.length)), stcoBox([base + audioBytes])))));
    }
    // metadatos estilo iTunes
    const it = [];
    if (meta.title) { it.push(ilstItem('\xa9nam', 1, U.utf8(meta.title))); }
    if (meta.author) { it.push(ilstItem('\xa9ART', 1, U.utf8(meta.author)), ilstItem('aART', 1, U.utf8(meta.author))); }
    it.push(ilstItem('\xa9alb', 1, U.utf8(meta.album || meta.title || '')));
    if (meta.year) it.push(ilstItem('\xa9day', 1, U.utf8(String(meta.year))));
    it.push(ilstItem('\xa9gen', 1, U.utf8(meta.genre || 'Audiobook')));
    if (meta.comment) it.push(ilstItem('\xa9cmt', 1, U.utf8(meta.comment)));
    if (spec.cover && spec.cover.bytes) it.push(ilstItem('covr', /png/i.test(spec.cover.mime || '') ? 14 : 13, spec.cover.bytes));
    it.push(ilstItem('stik', 21, u8(2)));
    const metaBox = full('meta', 0, 0, full('hdlr', 0, 0, be32(0), fcc('mdir'), fcc('appl'), zeros(8), u8(0)), box('ilst', it));
    let chpl = null;
    if (useChpl) {
      const list = chs.slice(0, 255), rows = list.map(c => { const t = clipUtf8(c.title, 255), st = Math.round(c.start * 1e7), hi = Math.floor(st / 4294967296), lo = st >>> 0; return cat(be32(hi), be32(lo), u8(t.length), t); });
      chpl = full('chpl', 1, 0, be32(0), u8(list.length), rows);
    }
    return box('moov', full('mvhd', 0, 0, be32(now), be32(now), be32(MV), be32(durMv), be32(0x10000), be16(0x100), be16(0), zeros(8), MATRIX, zeros(24), be32(useQt ? 3 : 2)), audio, chap, box('udta', chpl, metaBox));
  };
  const ftyp = box('ftyp', fcc('M4B '), be32(0), fcc('M4B '), fcc('mp42'), fcc('isom'));
  const payload = audioBytes + (useQt ? qtBytes : 0);
  if (payload + 8 > 4294967295 - 8e6) throw new Error('El audiolibro supera los 4 GB que admite un único M4B. Descarga el ZIP de MP3 en su lugar.');
  const size0 = moov(0).length, base = ftyp.length + size0 + 8, mv = moov(base);
  if (mv.length !== size0) throw new Error('Error interno al calcular el M4B.');
  const parts = [ftyp, mv, cat(be32(payload + 8), fcc('mdat'))].concat(data);
  if (useQt) parts.push(cat(qtSamples));
  return new Blob(parts, { type: 'audio/mp4' });
};

/* ================= decodificación de los MP3 guardados ================= */
const BR1 = [0, 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320], BR2 = [0, 8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144, 160];
const SR = { 3: [44100, 48000, 32000], 2: [22050, 24000, 16000], 0: [11025, 12000, 8000] };
/* Recorre las cabeceras MPEG capa III: {frames:[{off,len}], rate, spf, ch} */
M4.mp3Frames = function (b) {
  let p = 0; if (b.length > 10 && b[0] === 0x49 && b[1] === 0x44 && b[2] === 0x33) p = 10 + (((b[6] & 127) << 21) | ((b[7] & 127) << 14) | ((b[8] & 127) << 7) | (b[9] & 127)) + ((b[5] & 16) ? 10 : 0);
  const frames = []; let rate = 0, spf = 0, ch = 1;
  const hdr = q => {
    if (q + 4 > b.length || b[q] !== 0xFF || (b[q + 1] & 0xE0) !== 0xE0) return null;
    const ver = (b[q + 1] >> 3) & 3, layer = (b[q + 1] >> 1) & 3, bi = b[q + 2] >> 4, si = (b[q + 2] >> 2) & 3, pad = (b[q + 2] >> 1) & 1;
    if (ver === 1 || layer !== 1 || bi === 0 || bi === 15 || si === 3) return null;
    const br = (ver === 3 ? BR1 : BR2)[bi], r = SR[ver][si], len = Math.floor((ver === 3 ? 144000 : 72000) * br / r) + pad;
    return { len, rate: r, spf: ver === 3 ? 1152 : 576, ch: (b[q + 3] >> 6) === 3 ? 1 : 2, ver };
  };
  while (p + 4 <= b.length) {
    const h = hdr(p);
    if (!h || (p + h.len < b.length && !hdr(p + h.len) && p + h.len + 4 <= b.length)) { p++; continue; }
    if (!rate) { rate = h.rate; spf = h.spf; ch = h.ch; }
    const side = h.ver === 3 ? (h.ch === 1 ? 17 : 32) : (h.ch === 1 ? 9 : 17), tag = U.decode(b.subarray(p + 4 + side, p + 8 + side), 'latin1');
    if (!(frames.length === 0 && (tag === 'Xing' || tag === 'Info'))) frames.push({ off: p, len: Math.min(h.len, b.length - p) });
    p += h.len;
  }
  return { frames, rate, spf, ch };
};
const readWav = async (blob, o) => {
  const head = new Uint8Array(await blob.slice(0, 512).arrayBuffer()), dv = new DataView(head.buffer); let p = 12, rate = dv.getUint32(24, true), dataOff = 44, dataLen = blob.size - 44;
  while (p + 8 <= head.length) { const id = String.fromCharCode(head[p], head[p + 1], head[p + 2], head[p + 3]), n = dv.getUint32(p + 4, true); if (id === 'data') { dataOff = p + 8; dataLen = Math.min(n, blob.size - dataOff); break; } p += 8 + n + (n & 1); }
  const step = rate * 2 * 2; // 2 s
  for (let off = 0; off < dataLen; off += step) {
    if (o.cancel && o.cancel.aborted) throw new Error('CANCELADO');
    const buf = await blob.slice(dataOff + off, dataOff + Math.min(dataLen, off + step)).arrayBuffer(), i16 = new Int16Array(buf, 0, buf.byteLength >> 1), f = new Float32Array(i16.length);
    for (let i = 0; i < i16.length; i++) f[i] = i16[i] / 32768; await o.onPcm(f, rate);
  }
};
const decodeWebCodecs = async (info, bytes, o) => {
  const out = []; let err = null;
  const dec = new root.AudioDecoder({ output: ad => { try { const n = ad.numberOfFrames, f = new Float32Array(n); ad.copyTo(f, { planeIndex: 0, format: 'f32-planar' }); out.push(f); } catch (e) { err = e; } ad.close(); }, error: e => { err = e; } });
  dec.configure({ codec: 'mp3', sampleRate: info.rate, numberOfChannels: info.ch });
  let pend = [], pendN = 0; const drain = async force => { if (pendN >= info.rate || (force && pendN)) { const f = new Float32Array(pendN); let q = 0; pend.forEach(a => { f.set(a, q); q += a.length; }); pend = []; pendN = 0; await o.onPcm(f, info.rate); } };
  const take = async () => { while (out.length) { const a = out.shift(); pend.push(a); pendN += a.length; await drain(false); } };
  for (let i = 0; i < info.frames.length; i++) {
    if (o.cancel && o.cancel.aborted) { try { dec.close(); } catch (e) { /* nada */ } throw new Error('CANCELADO'); }
    if (err) throw err; const fr = info.frames[i];
    dec.decode(new root.EncodedAudioChunk({ type: 'key', timestamp: Math.round(i * info.spf * 1e6 / info.rate), data: bytes.subarray(fr.off, fr.off + fr.len) }));
    while (dec.decodeQueueSize > 24) { await new Promise(r => { const t = setTimeout(r, 20); dec.addEventListener('dequeue', () => { clearTimeout(t); r(); }, { once: true }); }); await take(); }
    if (i % 64 === 0) await take();
  }
  await dec.flush(); await take(); dec.close(); if (err) throw err; await drain(true);
};
const decodeSegments = async (info, bytes, o) => {
  const Ctx = root.OfflineAudioContext || root.webkitOfflineAudioContext; if (!Ctx) throw new Error('Este navegador no puede decodificar MP3 para convertirlo.');
  const segF = Math.max(8, Math.round((o.segSec || 60) * info.rate / info.spf)), PRE = 10, n = info.frames.length;
  for (let a = 0; a < n; a += segF) {
    if (o.cancel && o.cancel.aborted) throw new Error('CANCELADO');
    const b = Math.min(n, a + segF), a0 = Math.max(0, a - PRE), pre = a - a0, first = info.frames[a0], last = info.frames[b - 1];
    const slice = bytes.slice(first.off, last.off + last.len), ab = await new Ctx(1, 1, info.rate).decodeAudioData(slice.buffer);
    const d = ab.getChannelData(0), expected = (b - a0) * info.spf, deficit = expected - d.length;
    // un decodificador que recorta el «priming» al empezar desplaza el inicio: se compensa; solo se asume para pequeñas diferencias
    let drop = pre * info.spf; if (a0 === 0) drop = 0; else if (deficit > 0 && deficit <= 3 * info.spf) drop = Math.max(0, drop - deficit);
    const f = d.slice(Math.min(drop, d.length), Math.min(d.length, drop + (b - a) * info.spf)); await o.onPcm(f, ab.sampleRate);
  }
};
/* (Solape de 10 fotogramas: con 3 no bastaba, la reserva de bits encadena fotogramas y las uniones fallaban; medido con Chromium.) */
/* Entrega el PCM mono de un capítulo (MP3 o WAV) por trozos de ~1–2 s: o.onPcm(Float32Array, rate) */
M4.decodeChapter = async function (blob, ext, o) {
  o = o || {}; if (ext === 'wav') return readWav(blob, o);
  const bytes = new Uint8Array(await blob.arrayBuffer()), info = M4.mp3Frames(bytes); if (!info.frames.length) throw new Error('No he podido leer el MP3 de este capítulo.');
  let useWc = false;
  try { useWc = typeof root.AudioDecoder === 'function' && typeof root.EncodedAudioChunk === 'function' && !o.noWebCodecs && (await root.AudioDecoder.isConfigSupported({ codec: 'mp3', sampleRate: info.rate, numberOfChannels: info.ch })).supported; } catch (e) { useWc = false; }
  let delivered = 0; const wrap = Object.assign({}, o, { onPcm: async (f, r) => { delivered++; await o.onPcm(f, r); } });
  if (useWc) { try { return await decodeWebCodecs(info, bytes, wrap); } catch (e) { if (delivered || (e && e.message === 'CANCELADO')) throw e; } }
  return decodeSegments(info, bytes, wrap);
};

/* ================= codificación AAC (WebCodecs) ================= */
M4.supported = async function (o) {
  o = o || {}; const rate = o.rate || 22050, kbps = o.kbps || 64;
  if (typeof root.AudioEncoder !== 'function' || typeof root.AudioData !== 'function') return { ok: false, reason: 'Este navegador no puede codificar AAC (hace falta Safari/iOS 26 o posterior, o un Chrome con AAC). Alternativa: descarga el ZIP de MP3 e impórtalo en Apple Books.' };
  const tried = []; for (const r of [rate, 44100, 48000]) {
    if (tried.indexOf(r) >= 0 || SFI.indexOf(r) < 0) continue; tried.push(r);
    try { const s = await root.AudioEncoder.isConfigSupported({ codec: 'mp4a.40.2', sampleRate: r, numberOfChannels: 1, bitrate: kbps * 1000, aac: { format: 'aac' } }); if (s && s.supported) return { ok: true, encoderRate: r, aac: true }; } catch (e) { /* siguiente */ }
    try { const s = await root.AudioEncoder.isConfigSupported({ codec: 'mp4a.40.2', sampleRate: r, numberOfChannels: 1, bitrate: kbps * 1000 }); if (s && s.supported) return { ok: true, encoderRate: r, aac: false }; } catch (e) { /* siguiente */ }
  }
  return { ok: false, reason: 'Este navegador tiene el codificador de audio, pero no admite AAC-LC. Alternativa: descarga el ZIP de MP3 e impórtalo en Apple Books.' };
};
class Sink {
  constructor() { this.sz = []; this.parts = []; this.cur = new Uint8Array(1 << 21); this.pos = 0; }
  push(f) { if (this.pos + f.length > this.cur.length) this.spill(); if (f.length > this.cur.length) { this.parts.push(new Blob([f.slice()])); } else { this.cur.set(f, this.pos); this.pos += f.length; } this.sz.push(f.length); }
  spill() { if (this.pos) { this.parts.push(new Blob([this.cur.slice(0, this.pos)])); this.pos = 0; } }
  done() { this.spill(); return { sizes: Uint32Array.from(this.sz), data: this.parts }; }
}
class Resampler { // remuestreo lineal continuo entre trozos (sin saltos en las uniones)
  constructor(from, to) { this.r = from / to; this.pos = 0; this.last = 0; }
  push(f) {
    const r = this.r, n = f.length; if (!n) return new Float32Array(0);
    const cnt = n - 1 >= this.pos ? Math.floor((n - 1 - this.pos) / r) + 1 : 0, o = new Float32Array(cnt);
    for (let k = 0; k < cnt; k++) { const x = this.pos + k * r, i0 = Math.floor(x), t = x - i0, a = i0 < 0 ? this.last : f[i0], b = f[i0 + 1 < n ? i0 + 1 : n - 1]; o[k] = a * (1 - t) + b * t; }
    this.pos = this.pos + cnt * r - n; this.last = f[n - 1]; return o;
  }
}
M4.Resampler = Resampler;
class Enc {
  constructor(rate, kbps, sup, sink) {
    this.rate = rate; this.sink = sink; this.err = null; this.lastOut = Date.now(); this.t = 0; this.adts = null; this.frames = 0;
    this.e = new root.AudioEncoder({ output: c => this.out(c), error: e => { this.err = e; } });
    const cfg = { codec: 'mp4a.40.2', sampleRate: rate, numberOfChannels: 1, bitrate: kbps * 1000 }; if (sup.aac) cfg.aac = { format: 'aac' };
    this.e.configure(cfg);
  }
  out(c) {
    this.lastOut = Date.now(); const b = new Uint8Array(c.byteLength); c.copyTo(b);
    if (this.adts == null) this.adts = b.length > 6 && b[0] === 0xFF && (b[1] & 0xF6) === 0xF0;
    if (this.adts) M4.splitAdts(b).forEach(f => { this.sink.push(f); this.frames++; }); else { this.sink.push(b); this.frames++; }
  }
  check() {
    if (this.err) throw new Error('El navegador no pudo codificar el audio a AAC: ' + (this.err.message || this.err));
    if (this.e.encodeQueueSize > 0 && Date.now() - this.lastOut > 30000) throw new Error('El codificador AAC del navegador no responde. Cierra otras pestañas e inténtalo de nuevo, o descarga el ZIP de MP3.');
  }
  async feed(f) {
    for (let o = 0; o < f.length; o += this.rate) {
      this.check(); const n = Math.min(this.rate, f.length - o);
      const ad = new root.AudioData({ format: 'f32-planar', sampleRate: this.rate, numberOfFrames: n, numberOfChannels: 1, timestamp: Math.round(this.t * 1e6 / this.rate), data: f.subarray(o, o + n) });
      this.e.encode(ad); ad.close(); this.t += n;
      while (this.e.encodeQueueSize > 6) { await new Promise(r => { const t = setTimeout(r, 100); this.e.addEventListener('dequeue', () => { clearTimeout(t); r(); }, { once: true }); }); this.check(); }
    }
  }
  async finish() {
    const fl = this.e.flush(); let t = null;
    const to = new Promise((_, rej) => { const tick = () => { if (this.err) rej(new Error('El navegador no pudo codificar el audio a AAC: ' + (this.err.message || this.err))); else if (Date.now() - this.lastOut > 30000) rej(new Error('El codificador AAC del navegador no responde al terminar.')); else t = setTimeout(tick, 500); }; tick(); });
    try { await Promise.race([fl, to]); } finally { clearTimeout(t); }
    this.check(); try { this.e.close(); } catch (e) { /* nada */ }
  }
}
/* Construye el M4B completo.
   spec = {title, author, album, year, genre, comment, cover:{bytes,mime}, kbps, rate, chapters:[{title, blob, ext}], progress(frac, texto), cancel:{aborted}} */
M4.build = async function (spec) {
  const prog = spec.progress || function () {}, cancel = spec.cancel || {}, chs = spec.chapters || [];
  if (!chs.length) throw new Error('No hay capítulos terminados que exportar.');
  const sup = await M4.supported({ rate: spec.rate, kbps: spec.kbps }); if (!sup.ok) throw new Error(sup.reason);
  const rate = sup.encoderRate, kbps = spec.kbps || 64, sink = new Sink(), enc = new Enc(rate, kbps, sup, sink), starts = []; let pos = 0;
  try {
    for (let i = 0; i < chs.length; i++) {
      if (cancel.aborted) throw new Error('CANCELADO');
      starts.push(pos / rate); prog(i / chs.length, 'Capítulo ' + (i + 1) + ' de ' + chs.length); let rs = null, got = 0; const est = chs[i].dur ? chs[i].dur * rate : 0;
      const cb = typeof chs[i].blob === 'function' ? await chs[i].blob() : chs[i].blob; if (!cb) throw new Error('Falta el audio del capítulo ' + (i + 1) + '.');
      await M4.decodeChapter(cb, chs[i].ext || 'mp3', { cancel, onPcm: async (f, r) => {
        if (cancel.aborted) throw new Error('CANCELADO');
        let x = f; if (r !== rate) { rs = rs && rs.from === r ? rs : Object.assign(new Resampler(r, rate), { from: r }); x = rs.push(f); }
        pos += x.length; got += x.length; await enc.feed(x); prog((i + (est ? Math.min(0.98, got / est) : 0.5)) / chs.length, 'Capítulo ' + (i + 1) + ' de ' + chs.length);
      } });
    }
    prog(0.99, 'Terminando…'); await enc.finish();
  } catch (e) { try { enc.e.close(); } catch (x) { /* nada */ } throw e; }
  const s = sink.done(); prog(0.995, 'Empaquetando…');
  const blob = M4.mux({ sampleRate: rate, sizes: s.sizes, data: s.data, chapters: chs.map((c, i) => ({ title: c.title, start: starts[i] })), duration: pos / rate, bitrate: kbps * 1000,
    meta: { title: spec.title, author: spec.author, album: spec.album || spec.title, year: spec.year, genre: spec.genre, comment: spec.comment }, cover: spec.cover || null });
  prog(1, 'Listo');
  return { blob, name: U.safeName(spec.title || 'audiolibro') + '.m4b', duration: pos / rate, bytes: blob.size, chapters: chs.map((c, i) => ({ title: c.title, start: starts[i], end: i + 1 < chs.length ? starts[i + 1] : pos / rate })) };
};
M4.estimateBytes = (secs, kbps) => Math.round(secs * kbps * 1000 / 8 * 1.01);
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · interfaz */
(function (root) {
'use strict';
const AB = root.AB, U = AB.util, T = AB.text, S = AB.store, Q = AB.queue, J = AB.jobs, B = AB.book, doc = root.document;
const DEMO = /[?&]demo=1/.test(root.location.search);
const $ = (s, r) => (r || doc).querySelector(s);
const A = AB.app = { draft: null, runner: null, live: null, engineProg: null, ui: {}, prefs: { gender: 'F', speed: 1, kbps: 64, announce: true, split: true, keepAwake: true, expr: 1, playSpeed: 1, dlg: false, autoResume: true }, pron: { global: [], builtin: true }, installEvt: null, sample: null };

/* ---------- utilidades de interfaz ---------- */
function h(tag, attrs) {
  const el = doc.createElement(tag);
  if (attrs) Object.keys(attrs).forEach(k => {
    const v = attrs[k]; if (typeof v === 'boolean' && k.slice(0, 5) === 'aria-') { el.setAttribute(k, String(v)); return; }
    if (v == null || v === false) return;
    if (k === 'class') el.className = v; else if (k === 'text') el.textContent = v; else if (k === 'html') el.innerHTML = v;
    else if (k.slice(0, 2) === 'on') el.addEventListener(k.slice(2), v); else if (k === 'value') el.value = v; else if (k === 'checked') el.checked = !!v; else if (k === 'disabled') el.disabled = !!v;
    else el.setAttribute(k, v === true ? '' : v);
  });
  for (let i = 2; i < arguments.length; i++) { const c = arguments[i]; if (c == null || c === false) continue; if (Array.isArray(c)) c.forEach(x => x && el.appendChild(typeof x === 'string' ? doc.createTextNode(x) : x)); else el.appendChild(typeof c === 'string' ? doc.createTextNode(c) : c); }
  return el;
}
const P = {
  upload: '<path d="M14 3H7a2 2 0 0 0-2 2v14a2 2 0 0 0 2 2h10a2 2 0 0 0 2-2V8z"/><path d="M14 3v5h5M12 18v-6M9.5 14.5L12 12l2.5 2.5"/>',
  nuevo: '<path d="M4 19.5A2.5 2.5 0 0 1 6.5 17H20"/><path d="M6.5 2H20v20H6.5A2.5 2.5 0 0 1 4 19.5v-15A2.5 2.5 0 0 1 6.5 2z"/><path d="M12 7v6M9 10h6"/>',
  lib: '<path d="M2 3h6a4 4 0 0 1 4 4v14a3 3 0 0 0-3-3H2z"/><path d="M22 3h-6a4 4 0 0 0-4 4v14a3 3 0 0 1 3-3h7z"/>',
  set: '<path d="M4 21v-7M4 10V3M12 21v-9M12 8V3M20 21v-5M20 12V3M1 14h6M9 8h6M17 16h6"/>',
  play: '<path d="M7 4.5l13 7.5-13 7.5z" style="fill:currentColor;stroke:none"/>', pause: '<path d="M7 4h4v16H7zM13 4h4v16h-4z" style="fill:currentColor;stroke:none"/>',
  dl: '<path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4M7 10l5 5 5-5M12 15V3"/>', share: '<path d="M12 15V3M8 7l4-4 4 4M5 12v7a2 2 0 0 0 2 2h10a2 2 0 0 0 2-2v-7"/>',
  prev: '<path d="M6 5v14"/><path d="M19 5.5L9 12l10 6.5z" style="fill:currentColor"/>', next: '<path d="M18 5v14"/><path d="M5 5.5L15 12 5 18.5z" style="fill:currentColor"/>',
  back15: '<path d="M3 12a9 9 0 1 0 3-6.7L3 8M3 3v5h5"/><text x="12" y="15.6" text-anchor="middle" font-size="7.6" font-weight="700" fill="currentColor" stroke="none">15</text>', fwd30: '<path d="M21 12a9 9 0 1 1-3-6.7L21 8M21 3v5h-5"/><text x="12" y="15.6" text-anchor="middle" font-size="7.6" font-weight="700" fill="currentColor" stroke="none">30</text>',
  moon: '<path d="M20 14.5A8.5 8.5 0 1 1 9.5 4a7 7 0 0 0 10.5 10.5z"/>', list: '<path d="M8 6h13M8 12h13M8 18h13M3 6h.01M3 12h.01M3 18h.01"/>', down: '<path d="M6 9l6 6 6-6"/>',
  check: '<path d="M5 12.5l5 5 9-10"/>', trash: '<path d="M3 6h18M8 6V4h8v2M6 6l1 14h10l1-14M10 11v6M14 11v6"/>', retry: '<path d="M3 12a9 9 0 1 0 3-6.7L3 8M3 3v5h5"/>', close: '<path d="M6 6l12 12M18 6L6 18"/>', back: '<path d="M15 5l-7 7 7 7"/>'
};
const ic = n => h('span', { html: '<svg viewBox="0 0 24 24" aria-hidden="true">' + P[n] + '</svg>', style: 'display:inline-flex' });
const num = (x, d) => x.toFixed(d == null ? 1 : d).replace('.', ',');
const view = () => $('#view');
function mount(...nodes) { const v = view(); v.replaceChildren(...nodes.flat().filter(Boolean)); root.scrollTo(0, 0); }
function toast(msg, ms) { const old = $('.toast'); old && old.remove(); const t = h('div', { class: 'toast', role: 'status', text: msg }); doc.body.appendChild(t); setTimeout(() => t.remove(), ms || 3200); }
function sheet(title, msg, buttons) {
  { const old = $('.toast'); old && old.remove(); }
  return new Promise(res => {
    const close = v => { bg.remove(); res(v); };
    const bg = h('div', { class: 'sheet-bg', onclick: e => { if (e.target === bg) close(null); } }, h('div', { class: 'sheet', role: 'dialog', 'aria-modal': 'true' }, h('h3', { text: title }), h('p', { text: msg }), h('div', { class: 'btns' }, buttons.map(b => h('button', { class: 'btn ' + (b.cls || ''), text: b.label, onclick: () => close(b.value) })))));
    doc.body.appendChild(bg); const f = bg.querySelector('button'); f && f.focus();
  });
}
const confirmSheet = async (title, msg, okLabel, danger) => (await sheet(title, msg, [{ label: okLabel || 'Aceptar', value: true, cls: danger ? 'danger' : '' }, { label: 'Cancelar', value: false, cls: 'sec' }])) === true;
const isIOS = () => /iPad|iPhone|iPod/.test(root.navigator.userAgent) || (root.navigator.platform === 'MacIntel' && root.navigator.maxTouchPoints > 1);
const isStandalone = () => (root.matchMedia && root.matchMedia('(display-mode: standalone)').matches) || root.navigator.standalone === true;
const download = (blob, name) => { const a = h('a', { href: URL.createObjectURL(blob), download: name }); doc.body.appendChild(a); a.click(); setTimeout(() => { URL.revokeObjectURL(a.href); a.remove(); }, 60000); };
const canShareFile = (blob, name) => { try { return !!(root.navigator.canShare && root.navigator.share && root.navigator.canShare({ files: [new File([blob], name, { type: blob.type })] })); } catch (e) { return false; } };
/* Guardar un archivo. En iPhone/iPad hace falta un toque «fresco» (con el archivo ya leído) para abrir «Compartir → Guardar en Archivos»:
   por eso se muestra una hoja con el archivo listo. En el resto de dispositivos se descarga directamente. */
function saveFile(blob, name, title) {
  if (!isIOS()) { download(blob, name); toast('Descargando «' + name + '»…'); return Promise.resolve('download'); }
  return new Promise(res => {
    let file = null; try { file = new File([blob], name, { type: blob.type }); } catch (e) { file = null; }
    let canS = false; try { canS = !!(file && root.navigator.canShare && root.navigator.share && root.navigator.canShare({ files: [file] })); } catch (e) { canS = false; }
    const url = URL.createObjectURL(blob); { const old = $('.toast'); old && old.remove(); }
    const close = r => { bg.remove(); setTimeout(() => URL.revokeObjectURL(url), 180000); res(r || 'closed'); };
    const btns = [];
    if (canS) btns.push(h('button', { class: 'btn', id: 'save-share', onclick: async () => { try { await root.navigator.share({ files: [file], title: title || name }); close('shared'); } catch (e) { if (e && e.name !== 'AbortError') toast('No se pudo abrir «Compartir»: ' + ((e && e.message) || e), 6000); } } }, ic('share'), 'Guardar en Archivos / Compartir'));
    btns.push(h('button', { class: 'btn' + (canS ? ' sec' : ''), id: 'save-dl', onclick: () => { const a = h('a', { href: url, download: name }); doc.body.appendChild(a); a.click(); a.remove(); } }, ic('dl'), 'Descargar'));
    btns.push(h('a', { class: 'btn sec', id: 'save-open', href: url, target: '_blank', rel: 'noopener' }, 'Abrir en el navegador'));
    btns.push(h('button', { class: 'btn sec', id: 'save-close', onclick: () => close('closed') }, 'Cerrar'));
    const bg = h('div', { class: 'sheet-bg', id: 'savesheet', onclick: e => { if (e.target === bg) close('closed'); } }, h('div', { class: 'sheet', role: 'dialog', 'aria-modal': 'true' }, h('h3', { text: 'Archivo listo' }), h('p', { text: name + ' · ' + U.fmtBytes(blob.size) + (canS ? '. Pulsa el primer botón y elige «Guardar en Archivos».' : '.') }), h('div', { class: 'btns' }, btns)));
    doc.body.appendChild(bg);
  });
}
const share = async (blob, name, title) => { try { await root.navigator.share({ files: [new File([blob], name, { type: blob.type })], title: title || name }); } catch (e) { if (e && e.name !== 'AbortError') toast('No se pudo compartir: ' + e.message); } };

/* ---------- portadas ---------- */
function loadImg(blob) { return new Promise((res, rej) => { const u = URL.createObjectURL(blob), im = new Image(); im.onload = () => { URL.revokeObjectURL(u); res(im); }; im.onerror = () => { URL.revokeObjectURL(u); rej(new Error('imagen')); }; im.src = u; }); }
const toJpeg = (cv, q) => new Promise(res => cv.toBlob(async b => res(b ? { bytes: new Uint8Array(await b.arrayBuffer()), mime: 'image/jpeg' } : null), 'image/jpeg', q || 0.86));
async function normalizeCover(c) {
  try {
    const im = await loadImg(new Blob([c.bytes], { type: c.mime || 'image/jpeg' })); const k = Math.min(1, 640 / Math.max(im.naturalWidth, im.naturalHeight));
    if (k === 1 && c.bytes.length < 250000 && /jpe?g/.test(c.mime || '')) return c;
    const cv = doc.createElement('canvas'); cv.width = Math.max(1, Math.round(im.naturalWidth * k)); cv.height = Math.max(1, Math.round(im.naturalHeight * k));
    const g = cv.getContext('2d'); g.fillStyle = '#fff'; g.fillRect(0, 0, cv.width, cv.height); g.drawImage(im, 0, 0, cv.width, cv.height); return (await toJpeg(cv)) || c;
  } catch (e) { return null; }   // ilegible para el navegador → se genera una portada propia (con el icono de la app)
}
/* El icono de la app va INCRUSTADO (el mismo PNG del acceso directo del iPhone): no depende de ninguna carpeta ni archivo suelto, así que nunca puede salir como imagen rota («?») */
const ICON_SRC = 'data:image/png;base64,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';
let ICON_IMG = null;
function appIconImg() { if (ICON_IMG !== null) return Promise.resolve(ICON_IMG); return new Promise(res => { const im = new Image(); im.onload = () => { ICON_IMG = im; res(im); }; im.onerror = () => { ICON_IMG = false; res(false); }; im.src = ICON_SRC; }); }
const iconBytes = () => { const b = root.atob(ICON_SRC.split(',')[1]), u = new Uint8Array(b.length); for (let i = 0; i < b.length; i++) u[i] = b.charCodeAt(i); return u; };
async function appIconCover() { try { const r = await fetch('icons/icon-512.png'); if (r.ok) return { bytes: new Uint8Array(await r.arrayBuffer()), mime: 'image/png' }; } catch (e) { /* sin carpeta icons: se usa el incrustado */ } return { bytes: iconBytes(), mime: 'image/png' }; }
const appIcons = () => [{ src: ICON_SRC, sizes: '180x180', type: 'image/png' }];
const _cd = {};
function coverDataUrl(b) {   // iOS no siempre admite blob: en la pantalla de bloqueo; un data: sí
  const c = b && b.cover; if (!c || !c.bytes) return Promise.resolve(null); if (_cd[b.id]) return _cd[b.id];
  return (_cd[b.id] = new Promise(res => { try { const fr = new FileReader(); fr.onload = () => res(String(fr.result)); fr.onerror = () => res(null); fr.readAsDataURL(new Blob([c.bytes], { type: c.mime || 'image/jpeg' })); } catch (e) { res(null); } }));
}
async function makeCover(title, author) {
  try {
    const W = 600, Hh = 800, cv = doc.createElement('canvas'); cv.width = W; cv.height = Hh; const g = cv.getContext('2d');
    const gr = g.createLinearGradient(0, 0, W, Hh); gr.addColorStop(0, '#5f86bf'); gr.addColorStop(1, '#2f4f7c'); g.fillStyle = gr; g.fillRect(0, 0, W, Hh);
    g.fillStyle = 'rgba(255,255,255,.12)'; g.fillRect(0, 0, 36, Hh);
    { const ic = await appIconImg(); if (ic) { g.save(); g.beginPath(); const x = 70, y = 56, z = 76, r = 18; g.moveTo(x + r, y); g.arcTo(x + z, y, x + z, y + z, r); g.arcTo(x + z, y + z, x, y + z, r); g.arcTo(x, y + z, x, y, r); g.arcTo(x, y, x + z, y, r); g.closePath(); g.clip(); g.drawImage(ic, x, y, z, z); g.restore(); } }
    g.fillStyle = '#fff'; g.textAlign = 'left'; g.textBaseline = 'alphabetic'; const font = '-apple-system,"Segoe UI",Roboto,Arial,sans-serif';
    const wrap = (txt, size, maxW, maxL) => { g.font = '700 ' + size + 'px ' + font; const words = String(txt).split(/\s+/), lines = []; let cur = ''; words.forEach(w => { const t = cur ? cur + ' ' + w : w; if (g.measureText(t).width > maxW && cur) { lines.push(cur); cur = w; } else cur = t; }); if (cur) lines.push(cur); if (lines.length > maxL) { lines.length = maxL; lines[maxL - 1] = lines[maxL - 1].replace(/\s*\S*$/, '') + '…'; } return lines; };
    let size = 64, lines = wrap(title, size, 480, 6); while (lines.length > 4 && size > 40) { size -= 6; lines = wrap(title, size, 480, 6); }
    g.font = '700 ' + size + 'px ' + font; let y = 190; lines.forEach(l => { g.fillText(l, 70, y); y += size * 1.2; });
    g.fillStyle = 'rgba(255,255,255,.55)'; g.fillRect(70, y + 10, 90, 5);
    if (author) { g.fillStyle = 'rgba(255,255,255,.92)'; const al = wrap(author, 34, 480, 2); g.font = '500 34px ' + font; al.forEach((l, i) => g.fillText(l, 70, Hh - 150 + i * 42)); }
    return await toJpeg(cv, 0.9);
  } catch (e) { return null; }
}
const coverUrl = (b, map) => { const c = b && b.cover; if (!c || !c.bytes) return null; const k = b.id; map = map || (A._cu || (A._cu = {})); if (!map[k]) map[k] = URL.createObjectURL(new Blob([c.bytes], { type: c.mime || 'image/jpeg' })); return map[k]; };
const coverImg = (b, cls) => {
  const u = coverUrl(b), im = h('img', { class: 'cover ' + (cls || '') + (u ? '' : ' ico'), src: u || ICON_SRC, alt: '' });
  if (u) im.onerror = () => { im.onerror = null; im.src = ICON_SRC; im.classList.add('ico'); };   // portada ilegible → icono de la app (nunca la imagen rota «?»)
  return im;
};

/* ---------- preferencias ---------- */
async function loadPrefs() { try { const p = await S.setting('prefs', null); if (p) Object.assign(A.prefs, p); } catch (e) { /* valores por defecto */ } }
const savePrefs = () => S.setSetting('prefs', A.prefs).catch(() => {});

/* ---------- mantener despierto ---------- */
const KA = A.keep = {
  lock: null, audio: null, on: false,
  async start() {
    KA.on = true; if (!A.prefs.keepAwake) return;
    try { if (root.navigator.wakeLock && !KA.lock) { KA.lock = await root.navigator.wakeLock.request('screen'); KA.lock.addEventListener('release', () => { KA.lock = null; }); } } catch (e) { KA.lock = null; }
    try {
      if (!KA.audio) { const url = URL.createObjectURL(new Blob([U.wavBytes(new Int16Array(16000), 8000)], { type: 'audio/wav' })); KA.audio = new Audio(url); KA.audio.loop = true; KA.audio.volume = 0.01; KA.audio.setAttribute('playsinline', ''); }
      await KA.audio.play();
      if ('mediaSession' in root.navigator) { root.navigator.mediaSession.metadata = new root.MediaMetadata({ title: 'Generando audiolibro…', artist: 'Audiolibros', artwork: appIcons() }); }
    } catch (e) { /* sin permiso de audio: no pasa nada */ }
  },
  stop() { KA.on = false; try { KA.lock && KA.lock.release(); } catch (e) { /* nada */ } KA.lock = null; try { KA.audio && KA.audio.pause(); } catch (e) { /* nada */ } }
};
doc.addEventListener('visibilitychange', () => { if (!doc.hidden && KA.on && !KA.lock) KA.start(); });

/* ---------- reproductor ---------- */
const SPEEDS = [0.75, 1, 1.25, 1.5, 1.75, 2];
const SLEEPS = [[0, 'Desactivado'], [15, '15 minutos'], [30, '30 minutos'], [45, '45 minutos'], [60, '1 hora'], ['end', 'Al terminar el capítulo']];
const PL = A.player = { audio: null, url: null, blob: null, fname: '', book: null, ch: null, speed: 1, err: '', loading: false, fail: false, report: '', lastErr: '', triedData: false, open: false, list: false, sleep: null, sleepT: 0, tok: 0, armed: false, saveT: 0, pos: null };
const silentUrl = () => PL._sil || (PL._sil = URL.createObjectURL(new Blob([U.wavBytes(new Int16Array(400), 8000)], { type: 'audio/wav' })));
const finite = x => typeof x === 'number' && isFinite(x) && x > 0;
function ensureAudio() {
  if (PL.audio) return PL.audio;
  const a = PL.audio = new Audio(); a.preload = 'auto'; a.setAttribute('playsinline', '');
  a.addEventListener('timeupdate', playerTick); a.addEventListener('loadedmetadata', playerTick); a.addEventListener('durationchange', playerTick);
  a.addEventListener('play', playerState); a.addEventListener('playing', () => { PL.err = ''; PL.loading = false; if (PL.fail) { PL.fail = false; renderPlayer(); } else playerState(); });
  a.addEventListener('pause', () => { playerState(); savePos(true); });
  a.addEventListener('waiting', () => { if (PL.armed) { PL.loading = true; playerState(); } }); a.addEventListener('canplay', () => { PL.loading = false; playerState(); });
  a.addEventListener('ended', onEnded);
  a.addEventListener('error', onAudioError);
  return a;
}
function onAudioError() {
  const a = PL.audio; if (!PL.armed || !PL.ch) return; const e = a.error, blob = PL.blob;
  PL.lastErr = e ? 'código ' + e.code + (e.message ? ': ' + e.message : '') : 'desconocido';
  /* segundo intento sin dirección «blob:», por si el fallo fuera de Safari con ese tipo de dirección */
  if (e && e.code === 4 && !PL.triedData && blob && blob.size < 40e6 && root.FileReader) {
    PL.triedData = true; const tok = PL.tok, fr = new root.FileReader();
    fr.onload = () => { if (tok !== PL.tok) return; a.src = fr.result; a.defaultPlaybackRate = PL.speed; a.playbackRate = PL.speed; const p = a.play(); if (p && p.catch) p.catch(() => {}); };
    fr.onerror = () => { if (tok === PL.tok) playFailed('No se puede reproducir este archivo (' + PL.lastErr + ').'); };
    fr.readAsDataURL(blob); return;
  }
  playFailed('No se puede reproducir este archivo (' + PL.lastErr + ').');
}
/* fallo al reproducir: se explica, se ofrece regenerar y se prepara el informe (hay que tenerlo listo antes del toque en «Copiar») */
function playFailed(msg, lost) {
  const book = PL.book, ch = PL.ch; if (!book || !ch) return;
  PL.loading = false; PL.fail = true; PL.open = true; PL.report = '';
  PL.err = msg + ' Pulsa «Regenerar este capítulo». Si vuelve a pasar, pulsa «Copiar informe» y pégalo en el chat.';
  audioReport(book, ch).then(t => { if (PL.ch === ch) PL.report = t; }).catch(() => {});
  if (lost) Q.markLost(book.id, [ch.n]).then(refreshBook).catch(() => {});
  renderPlayer();
}
function refreshBook(b) { const u = A.ui; if (b && u && u.book && u.id === b.id) { u.book = b; renderRows(); renderBookHead(); } }
async function audioReport(book, ch) {
  const L = ['Informe de Audiolibros ' + AB.CFG.version, root.navigator.userAgent || '', 'Instalada como app: ' + (isStandalone() ? 'sí' : 'no'),
    'Voz: ' + book.voice + (book.dlg && book.dlg.on ? ' · diálogos: ' + book.dlg.voice : '') + (book.wav ? ' · WAV' : ' · ' + (book.kbps || 64) + ' kbps'),
    'Capítulo ' + (Q.pos(book, ch) || ch.n) + ': ' + (ch.ext || 'mp3') + ' · ' + (ch.bytes || 0) + ' bytes · ' + Math.round(ch.dur || 0) + ' s · generado con ' + (ch.v || 'una versión anterior')];
  try { const i = await S.audioInfo(book.id, ch.n); L.push('Guardado como: ' + i.fmt + ' · ' + i.size + ' bytes · ' + (i.type || 'sin tipo') + ' · empieza por ' + (i.head || '—')); }
  catch (e) { L.push('Lectura del archivo: FALLA (' + (e.name || 'Error') + ': ' + e.message + ')'); }
  try { const b = await S.getAudio(book.id, ch.n); L.push('Contenido: ' + (!b ? 'vacío' : (await AB.mp3.looksLikeAudio(b)) ? 'audio correcto' : 'no parece audio')); }
  catch (e) { L.push('Contenido: no se puede leer' + (e.cause ? ' (' + e.cause + ')' : '')); }
  const t = ch.ext === 'wav' ? 'audio/wav' : 'audio/mpeg';
  L.push('Error del reproductor: ' + (PL.lastErr || 'ninguno') + ' · segundo intento: ' + (PL.triedData ? 'sí' : 'no') + ' · admite ' + t + ': ' + (new root.Audio().canPlayType(t) || 'no'));
  try { const u = await S.usage(); L.push('Espacio usado: ' + U.fmtBytes(u.used) + ' de ' + U.fmtBytes(u.quota)); } catch (e) { /* sin estimación */ }
  return L.join('\n');
}
function copyReport(text) {
  if (!text) { toast('Preparando el informe… pulsa otra vez.'); return; }
  const show = () => {
    const area = h('textarea', { id: 'reptext', readonly: true, rows: 10, style: 'width:100%;font-size:12px', 'aria-label': 'Informe' }); area.value = text;
    const bg = h('div', { class: 'sheet-bg', id: 'repsheet' }, h('div', { class: 'sheet', role: 'dialog', 'aria-modal': 'true' }, h('h3', { text: 'Informe' }), h('p', { class: 'small', text: 'Mantén pulsado el texto, elige «Seleccionar todo» y «Copiar».' }), area, h('div', { class: 'btns' }, h('button', { class: 'btn sec', onclick: () => bg.remove() }, 'Cerrar'))));
    doc.body.appendChild(bg);
  };
  try { const p = root.navigator.clipboard && root.navigator.clipboard.writeText(text); if (p) p.then(() => toast('Informe copiado. Pégalo en el chat.', 4500), show); else show(); } catch (e) { show(); }
}
/* borra el audio dañado y vuelve a generarlo */
async function regenerate(bookId, ns) {
  if (!(await editChapters(bookId, ns, 'audio', { confirmed: true, quiet: true }))) return;
  toast(ns.length === 1 ? 'Volviendo a generar el capítulo…' : 'Volviendo a generar ' + ns.length + ' capítulos…', 4000);
  const r = parseRoute(); if (r.name !== 'libro' || r.id !== bookId) root.location.hash = '#/libro/' + bookId;
  runBook(bookId);
}
/* iOS: el primer play() de un elemento de audio tiene que ocurrir dentro del toque del usuario; luego ya se puede cambiar el archivo y reproducir */
function unlockAudio(a) { if (a._unl) return; a._unl = true; try { a.src = silentUrl(); const p = a.play(); if (p && p.catch) p.catch(() => {}); } catch (e) { /* nada */ } }
const posKey = b => 'pos:' + b.id;
async function loadPos(book) { if (PL.pos && PL.pos.id === book.id) return PL.pos.v; let v = null; try { v = await S.setting(posKey(book), null); } catch (e) { v = null; } v = v && typeof v === 'object' ? v : { last: 0, t: {} }; v.t = v.t || {}; PL.pos = { id: book.id, v }; return v; }
function savePos(force) {
  const a = PL.audio; if (!a || !PL.book || !PL.ch || !PL.armed || !PL.pos || PL.pos.id !== PL.book.id) return;
  const now = Date.now(); if (!force && now - PL.saveT < 4000) return; PL.saveT = now;
  const v = PL.pos.v, d = a.duration, t = a.currentTime; v.last = PL.ch.n; v.t[PL.ch.n] = (finite(d) && t > d - 4) ? 0 : Math.floor(t || 0);
  S.setSetting(posKey(PL.book), v).catch(() => {});
}
async function playChapter(book, ch, o) {
  o = o || {}; const a = ensureAudio(); unlockAudio(a); if (!PL.ch) PL.speed = A.prefs.playSpeed || 1;
  const tok = ++PL.tok; PL.book = book; PL.ch = ch; PL.err = ''; PL.fail = false; PL.report = ''; PL.lastErr = ''; PL.triedData = false; PL.blob = null; PL.loading = true; PL.armed = false; renderPlayer();
  let f, pos;
  try { const fresh = await S.getBook(book.id); if (fresh) { book = fresh; PL.book = fresh; ch = fresh.chapters.find(c => c.n === ch.n) || ch; PL.ch = ch; } f = await Q.chapterFile(book, ch); const pv = await loadPos(book); pos = o.t != null ? o.t : (pv.t[ch.n] || 0); }
  catch (e) { if (tok !== PL.tok) return; try { a.pause(); } catch (x) { /* que no siga sonando el capítulo anterior */ } if (e && e.lost) playFailed(e.message, true); else { PL.err = (e && e.message) || 'No se pudo leer el audio.'; PL.loading = false; renderPlayer(); } return; }
  if (tok !== PL.tok) return;
  if (PL.url) URL.revokeObjectURL(PL.url);
  PL.url = URL.createObjectURL(f.blob); PL.blob = f.blob; PL.fname = f.name; PL.armed = true;
  a.src = PL.url; a.defaultPlaybackRate = PL.speed; a.playbackRate = PL.speed;
  if (PL.seekFn) a.removeEventListener('loadedmetadata', PL.seekFn);   // el de una carga anterior que falló
  const seek = PL.seekFn = () => { a.removeEventListener('loadedmetadata', seek); if (pos > 1 && finite(a.duration) && pos < a.duration - 4) { try { a.currentTime = pos; } catch (e) { /* nada */ } } };
  a.addEventListener('loadedmetadata', seek);
  PL.book.lastPlayed = ch.n;
  try { await a.play(); } catch (e) { if (tok === PL.tok && !PL.err && !(e && e.name === 'NotSupportedError')) PL.err = 'Pulsa ▶ para reproducir.'; PL.loading = false; }
  a.playbackRate = PL.speed;
  if (tok === PL.tok) { setMedia(book, ch); renderPlayer(); markPlaying(); }
}
function setMedia(book, ch) {
  const ms = root.navigator.mediaSession; if (!ms) return;
  try {
    const mk = art => { ms.metadata = new root.MediaMetadata({ title: ch.title, artist: book.author || 'Audiolibros', album: book.title, artwork: art }); };
    mk(appIcons());   // al instante el icono de la app; en cuanto la portada está lista, se sustituye
    coverDataUrl(book).then(u => { if (u && ms.metadata && ms.metadata.title === ch.title) { try { mk([{ src: u, sizes: '600x800', type: (book.cover && book.cover.mime) || 'image/jpeg' }].concat(appIcons())); } catch (e) { /* nada */ } } });
    const set = (n, fn) => { try { ms.setActionHandler(n, fn); } catch (e) { /* acción no admitida */ } };
    set('play', () => PL.audio.play()); set('pause', () => PL.audio.pause());
    set('seekbackward', () => seekBy(-15)); set('seekforward', () => seekBy(30));
    set('previoustrack', () => step(-1)); set('nexttrack', () => step(1));
    set('seekto', d => { if (d && d.seekTime != null) PL.audio.currentTime = d.seekTime; });
  } catch (e) { /* sin MediaSession */ }
}
function seekBy(d) { const a = PL.audio; if (!a || !PL.ch) return; const dur = finite(a.duration) ? a.duration : 1e9; a.currentTime = Math.max(0, Math.min(dur - 0.2, a.currentTime + d)); playerTick(); }
/* el capítulo anterior o siguiente que se puede escuchar (terminado y sin daños) */
async function neighbour(dir) {
  const b = await S.getBook(PL.book.id); if (b) PL.book = b; const all = PL.book.chapters;
  for (let i = all.findIndex(c => c.n === PL.ch.n) + dir; i >= 0 && i < all.length; i += dir) if (all[i].status === 'done' && !all[i].lost) return all[i];
  return null;
}
async function step(dir) {
  if (!PL.book || !PL.ch) return; const a = PL.audio;
  if (dir < 0 && a.currentTime > 5) { a.currentTime = 0; playerTick(); return; }
  const nx = await neighbour(dir);
  if (!nx) { if (dir > 0) { toast('Es el último capítulo.'); } else { a.currentTime = 0; } return; }
  PL.pos && PL.pos.v && (PL.pos.v.t[nx.n] = 0);
  playChapter(PL.book, nx, { t: 0 });
}
function onEnded() {
  if (!PL.armed || !PL.ch) return;
  if (PL.pos && PL.pos.v) PL.pos.v.t[PL.ch.n] = 0; savePos(true);
  if (PL.sleep && PL.sleep.kind === 'end') { clearSleep(); renderPlayer(); return; }
  neighbour(1).then(nx => { if (nx) playChapter(PL.book, nx, { t: 0 }); else { PL.err = 'Has llegado al final del audiolibro.'; renderPlayer(); } });
}
function clearSleep() { if (PL.sleepT) clearInterval(PL.sleepT); PL.sleepT = 0; PL.sleep = null; }
function setSleep(k) {
  clearSleep(); if (!k) { toast('Temporizador desactivado.'); renderPlayer(); return; }
  if (k === 'end') PL.sleep = { kind: 'end' }; else { PL.sleep = { kind: 'min', until: Date.now() + k * 60000 }; PL.sleepT = setInterval(() => { if (!PL.sleep || PL.sleep.kind !== 'min') return; if (Date.now() >= PL.sleep.until) { try { PL.audio.pause(); } catch (e) { /* nada */ } clearSleep(); toast('Temporizador: reproducción pausada.'); renderPlayer(); } else sleepLabel(); }, 1000); }
  toast(k === 'end' ? 'Se pausará al terminar este capítulo.' : 'Se pausará en ' + k + ' minutos.'); renderPlayer();
}
const sleepText = () => !PL.sleep ? 'Dormir' : PL.sleep.kind === 'end' ? 'Fin cap.' : U.fmtClock(Math.max(0, (PL.sleep.until - Date.now()) / 1000));
function sleepLabel() { const b = $('#pl-sleep span.lbl'); if (b) b.textContent = sleepText(); }
const speedText = s => String(s).replace('.', ',') + '×';
function setSpeed(s) { PL.speed = s; A.prefs.playSpeed = s; savePrefs(); if (PL.audio) { PL.audio.defaultPlaybackRate = s; PL.audio.playbackRate = s; } const b = $('#pl-speed'); if (b) b.textContent = speedText(s); }
function closePlayer() { const a = PL.audio; if (a) { savePos(true); try { a.pause(); } catch (e) { /* nada */ } } PL.armed = false; PL.tok++; PL.ch = null; PL.book = null; PL.open = false; PL.list = false; PL.blob = null; PL.err = ''; clearSleep(); if (PL.url) { URL.revokeObjectURL(PL.url); PL.url = null; } renderPlayer(); markPlaying(); }
function togglePlay() { const a = PL.audio; if (!a || !PL.ch) return; if (PL.fail) { playChapter(PL.book, PL.ch); return; } if (a.paused) { const p = a.play(); if (p && p.catch) p.catch(() => { PL.err = 'No se pudo reproducir. Pulsa de nuevo.'; renderPlayer(); }); } else a.pause(); }
function markPlaying() { doc.querySelectorAll('.crow[data-n]').forEach(r => r.classList.toggle('playing', !!(PL.ch && A.ui && A.ui.book && PL.book && PL.book.id === A.ui.book.id && +r.dataset.n === PL.ch.n))); }
function playerState() {
  const a = PL.audio; if (!a) return; const paused = a.paused;
  doc.querySelectorAll('[data-pl=toggle]').forEach(b => { b.replaceChildren(PL.loading && !paused ? h('span', { class: 'spin', style: 'width:20px;height:20px;border-width:3px' }) : ic(paused ? 'play' : 'pause')); b.setAttribute('aria-label', paused ? 'Reproducir' : 'Pausar'); });
}
function playerTick() {
  const a = PL.audio; if (!a || !PL.ch) return; const d = a.duration, t = a.currentTime || 0;
  const s = $('#pl-seek'); if (s && finite(d) && doc.activeElement !== s && !PL.drag) s.value = Math.round(1000 * t / d);
  const c = $('#pl-cur'), e = $('#pl-dur'), m = $('#pl-mini-prog'); if (c) c.textContent = U.fmtClock(t); if (e && finite(d)) e.textContent = '-' + U.fmtClock(Math.max(0, d - t));
  if (m && finite(d)) m.style.width = Math.min(100, 100 * t / d) + '%';
  savePos(false);
  const ms = root.navigator.mediaSession; if (ms && ms.setPositionState && finite(d)) { try { ms.setPositionState({ duration: d, playbackRate: a.playbackRate || 1, position: Math.min(t, d) }); } catch (x) { /* nada */ } }
}
/* las portadas del reproductor se reutilizan entre redibujados (evita el parpadeo gris al cambiar de capítulo) */
function plCover(book, size) { PL.cov = PL.cov || {}; const k = size; if (!PL.cov[k] || PL.cov[k].id !== book.id) PL.cov[k] = { id: book.id, el: coverImg(book, size) }; return PL.cov[k].el; }
const chip = (id, label, cls, on) => h('button', { class: 'pbtn ' + (cls || ''), id, onclick: on }, label);
function renderPlayer() {
  const body = doc.body; let mini = $('#player'), full = $('#fullplayer');
  if (!PL.ch) { mini && mini.remove(); full && full.remove(); body.classList.remove('has-player', 'fp-open'); return; }
  const a = PL.audio, book = PL.book, ch = PL.ch;
  body.classList.add('has-player'); body.classList.toggle('fp-open', !!PL.open);
  if (!mini) { mini = h('div', { class: 'player', id: 'player', role: 'region', 'aria-label': 'Reproductor' }); body.appendChild(mini); }
  mini.replaceChildren(
    h('div', { class: 'prog' }, h('i', { id: 'pl-mini-prog' })),
    h('div', { class: 'row', onclick: () => { PL.open = true; renderPlayer(); } },
      plCover(book, 'xs'),
      h('div', { class: 'grow', role: 'button', tabindex: 0, 'aria-label': 'Abrir el reproductor', onkeydown: e => { if (e.key === 'Enter') { PL.open = true; renderPlayer(); } } }, h('div', { class: 'ttl', text: ch.title }), h('div', { class: 'tiny muted', text: PL.err ? PL.err : (PL.loading ? 'Cargando…' : book.title) })),
      h('button', { class: 'ibtn', id: 'pl-toggle', 'data-pl': 'toggle', 'aria-label': 'Reproducir', onclick: e => { e.stopPropagation(); togglePlay(); } }, ic('play')),
      h('button', { class: 'ibtn plain', 'aria-label': 'Cerrar reproductor', onclick: e => { e.stopPropagation(); closePlayer(); } }, ic('close'))));
  if (!PL.open) { full && full.remove(); playerState(); playerTick(); return; }
  /* pantalla completa */
  const chapters = (book.chapters || []);
  const seek = h('input', { type: 'range', id: 'pl-seek', min: 0, max: 1000, value: 0, 'aria-label': 'Posición',
    oninput: e => { PL.drag = true; const d = a.duration; if (finite(d)) { const t = d * e.target.value / 1000; const c = $('#pl-cur'); if (c) c.textContent = U.fmtClock(t); const r = $('#pl-dur'); if (r) r.textContent = '-' + U.fmtClock(d - t); } },
    onchange: e => { PL.drag = false; if (finite(a.duration)) a.currentTime = a.duration * e.target.value / 1000; } });
  const list = h('ul', { class: 'fp-list' + (PL.list ? '' : ' hidden'), id: 'pl-chlist' }, chapters.map(c => h('li', null, h('button', { class: 'fpc' + (c.n === ch.n ? ' cur' : ''), disabled: c.status !== 'done', onclick: () => { if (c.n !== ch.n) playChapter(book, c, { t: 0 }); } }, h('span', { class: 'n', text: String(c.n) }), h('span', { class: 'grow', text: c.title }), c.status === 'done' ? h('span', { class: 'tiny muted', text: U.fmtClock(c.dur) }) : h('span', { class: 'tiny muted', text: 'pendiente' })))));
  const ctl = (id, icon, label, on, cls) => h('button', { class: 'ibtn ctl ' + (cls || ''), id, 'aria-label': label, onclick: on }, ic(icon));
  const fp = h('div', { class: 'fp', id: 'fullplayer', role: 'dialog', 'aria-modal': 'true', 'aria-label': 'Reproductor' },
    h('div', { class: 'fp-in' },
      h('div', { class: 'fp-top' }, h('button', { class: 'ibtn plain', id: 'pl-min', 'aria-label': 'Minimizar el reproductor', onclick: () => { PL.open = false; renderPlayer(); } }, ic('down')), h('div', { class: 'tiny muted', text: 'Reproduciendo' }), h('button', { class: 'ibtn plain', 'aria-label': 'Cerrar reproductor', onclick: closePlayer }, ic('close'))),
      h('div', { class: 'fp-cover' }, plCover(book, 'lg')),
      h('div', { class: 'fp-title' }, h('b', { text: ch.title }), h('div', { class: 'muted small', text: book.title + (book.author ? ' · ' + book.author : '') })),
      h('div', { class: 'fp-msg' + (PL.err ? '' : ' hidden'), id: 'pl-msg', role: 'status', text: PL.err }),
      h('div', { class: 'fp-fail' + (PL.fail ? '' : ' hidden'), id: 'pl-fail' },
        h('button', { class: 'btn sm', id: 'pl-regen', onclick: () => regenerate(book.id, [ch.n]) }, ic('retry'), 'Regenerar este capítulo'),
        h('button', { class: 'btn sec sm', id: 'pl-report', onclick: () => copyReport(PL.report) }, 'Copiar informe')),
      seek, h('div', { class: 'tm' }, h('span', { id: 'pl-cur', text: '0:00' }), h('span', { id: 'pl-dur', text: '' })),
      h('div', { class: 'fp-ctl' }, ctl('pl-prev', 'prev', 'Capítulo anterior', () => step(-1)), ctl('pl-back', 'back15', 'Retroceder 15 segundos', () => seekBy(-15)),
        h('button', { class: 'ibtn big-play', id: 'pl-toggle-full', 'data-pl': 'toggle', 'aria-label': 'Reproducir', onclick: togglePlay }, ic('play')),
        ctl('pl-fwd', 'fwd30', 'Adelantar 30 segundos', () => seekBy(30)), ctl('pl-next', 'next', 'Capítulo siguiente', () => step(1))),
      h('div', { class: 'fp-opts' },
        h('button', { class: 'pbtn', id: 'pl-speed', 'aria-label': 'Velocidad de reproducción', onclick: () => { const i = SPEEDS.indexOf(PL.speed); setSpeed(SPEEDS[(i + 1) % SPEEDS.length]); } }, speedText(PL.speed)),
        h('button', { class: 'pbtn' + (PL.sleep ? ' on' : ''), id: 'pl-sleep', 'aria-label': 'Temporizador de apagado', onclick: async () => { const k = await sheet('Temporizador', 'La reproducción se pausará sola.', SLEEPS.map(s => ({ label: s[1], value: s[0] === 0 ? 'off' : s[0], cls: (PL.sleep && ((s[0] === 'end' && PL.sleep.kind === 'end') )) ? '' : 'sec' })).concat([{ label: 'Cancelar', value: null, cls: 'sec' }])); if (k === null) return; setSleep(k === 'off' ? 0 : k); } }, ic('moon'), h('span', { class: 'lbl', text: sleepText() })),
        h('button', { class: 'pbtn' + (PL.list ? ' on' : ''), id: 'pl-chbtn', 'aria-label': 'Lista de capítulos', onclick: () => { PL.list = !PL.list; const l = $('#pl-chlist'); l && l.classList.toggle('hidden', !PL.list); const b = $('#pl-chbtn'); b && b.classList.toggle('on', PL.list); if (PL.list && l) { const c = l.querySelector('.cur'); c && c.scrollIntoView({ block: 'center' }); } } }, ic('list'), h('span', { text: 'Capítulos' })),
        h('button', { class: 'pbtn', id: 'pl-save', disabled: !PL.blob, 'aria-label': 'Guardar este capítulo', onclick: () => { if (PL.blob) saveFile(PL.blob, PL.fname, ch.title); } }, ic('dl'), h('span', { text: 'Guardar' }))),
      list));
  if (full) full.replaceWith(fp); else body.appendChild(fp);
  playerState(); playerTick();
  const sp = $('#pl-speed'); if (sp) sp.textContent = speedText(PL.speed);
}
function playBook(book) {
  unlockAudio(ensureAudio());
  loadPos(book).then(v => { const done = book.chapters.filter(c => c.status === 'done' && !c.lost); const ch = done.find(c => c.n === v.last) || done[0]; if (ch) { PL.open = true; playChapter(book, ch); } else toast('El audio de este libro está dañado: pulsa «Regenerar».', 5000); });
}

/* ---------- navegación ---------- */
const TABS = [['nuevo', 'Nuevo', 'nuevo'], ['biblioteca', 'Biblioteca', 'lib'], ['ajustes', 'Ajustes', 'set']];
function parseRoute() { const m = (root.location.hash || '#/nuevo').replace(/^#\/?/, '').split('/'); return { name: m[0] || 'nuevo', id: m[1] ? decodeURIComponent(m[1]) : null }; }
function renderTabs(active) {
  const nav = $('#tabs'); const cur = { revision: 'nuevo', lote: 'nuevo', libro: 'biblioteca' }[active] || active;
  nav.replaceChildren(...TABS.map(t => h('button', { 'aria-current': t[0] === cur ? 'page' : null, onclick: () => { root.location.hash = '#/' + t[0]; } }, ic(t[2]), h('span', { text: t[1] }))));
}
async function route() {
  const r = parseRoute(); A.ui = {}; renderTabs(r.name); doc.title = 'Audiolibros';
  try {
    if (r.name === 'revision') { if (A.draft) return viewReview(); root.location.replace('#/nuevo'); return; }
    if (r.name === 'lote') return viewBatch();
    if (r.name === 'libro' && r.id) return await viewBook(r.id);
    if (r.name === 'biblioteca') return await viewLibrary();
    if (r.name === 'ajustes') return await viewSettings();
    return await viewHome();
  } catch (e) { mount(h('div', { class: 'card' }, h('div', { class: 'notice bad', text: 'Algo ha fallado: ' + (e && e.message || e) }))); }
}
root.addEventListener('hashchange', route);

/* ---------- INICIO ---------- */
async function viewHome(msg, ocr) {
  const onPick = e => { const fs = Array.from(e.target.files || []); e.target.value = ''; if (fs.length) startBatch(fs); };
  const fileInput = h('input', { type: 'file', id: 'file', class: 'sr', multiple: true, 'aria-label': 'Elegir libros', onchange: onPick });
  const folderInput = h('input', { type: 'file', id: 'folder', class: 'sr', multiple: true, webkitdirectory: '', directory: '', 'aria-label': 'Elegir una carpeta de libros', onchange: onPick });
  const drop = h('div', { class: 'drop', id: 'drop' }, h('div', { class: 'ic' }, ic('upload')), h('h3', { text: 'Elige uno o varios libros' }), h('p', { class: 'muted', style: 'margin:0', text: 'Los convertiré en audiolibros MP3, capítulo a capítulo. Con varios, se hacen uno tras otro.' }),
    h('div', { class: 'chips' }, ['PDF', 'EPUB', 'MOBI', 'AZW3', 'TXT'].map(x => h('span', { class: 'chip', text: x }))), h('button', { class: 'btn big', id: 'pick', onclick: () => fileInput.click() }, 'Elegir archivos'),
    h('button', { class: 'btn sec', id: 'pickfolder', style: 'margin-top:10px', onclick: () => folderInput.click() }, 'Elegir una carpeta'), h('div', { class: 'tiny muted', style: 'margin-top:10px', text: 'En iPhone, si el selector de carpetas no te deja entrar, usa «Elegir archivos» y marca varios a la vez.' }), fileInput, folderInput);
  ['dragenter', 'dragover'].forEach(ev => drop.addEventListener(ev, e => { e.preventDefault(); drop.classList.add('over'); }));
  drop.addEventListener('dragleave', e => { e.preventDefault(); drop.classList.remove('over'); });
  drop.addEventListener('drop', e => { e.preventDefault(); drop.classList.remove('over'); const dd = dropEntries(e.dataTransfer); collectDrop(dd).then(fs => { if (fs.length) startBatch(fs); }); });
  const books = await S.listBooks().catch(() => []); const cont = books.find(b => b.status !== 'done');
  const nodes = [h('div', { class: 'top' }, h('img', { src: ICON_SRC, alt: '' }), h('div', null, h('h1', { text: 'Audiolibros' }), h('p', { text: 'Tus libros en MP3, con voces naturales y gratuitas' })))];
  if (msg) nodes.push(h('div', { class: 'notice bad', id: 'homeerr', role: 'alert' }, h('span', { text: msg })), ocr ? h('div', { class: 'gap' }) : null, ocr ? h('button', { class: 'btn big', id: 'ocrbtn', onclick: () => startOcr(ocr.file, ocr.pages) }, 'Reconocer el texto (OCR)') : null, h('div', { class: 'gap' }));
  nodes.push(drop);
  if (A.batch && A.batch.items.length) nodes.push(h('div', { class: 'gap' }), h('button', { class: 'card lib', id: 'batchresume', onclick: () => { root.location.hash = '#/lote'; } }, h('div', { class: 'grow t' }, h('div', { class: 'tiny muted', text: 'Selección sin añadir' }), h('b', { text: A.batch.items.length + ' archivos pendientes' }), h('div', { class: 'small muted', text: 'Toca para revisarlos y añadirlos a la cola' }))));
  if (cont) nodes.push(h('div', { class: 'gap' }), h('button', { class: 'card lib', onclick: () => { root.location.hash = '#/libro/' + cont.id; } }, coverImg(cont, 'sm'), h('div', { class: 'grow t' }, h('div', { class: 'tiny muted', text: 'Continuar' }), h('b', { text: cont.title }), h('div', { class: 'small muted', text: Q.totals(cont).ready + ' de ' + cont.chapters.length + ' capítulos' }))));
  if (isIOS() && !isStandalone() && !(A.prefs.hideInstall)) nodes.push(h('div', { class: 'gap' }), h('div', { class: 'notice', id: 'iosinstall' }, h('span', { html: 'Para usarla como app: pulsa <b>Compartir</b> y luego <b>«Añadir a pantalla de inicio»</b>. Así iOS no borra tus audiolibros guardados.' }), h('button', { class: 'x', 'aria-label': 'Ocultar', onclick: () => { A.prefs.hideInstall = true; savePrefs(); route(); } }, '×')));
  else if (A.installEvt && !isStandalone()) nodes.push(h('div', { class: 'gap' }), h('div', { class: 'notice' }, h('span', { text: 'Instálala como aplicación en tu dispositivo.' }), h('button', { class: 'btn sm', style: 'margin-left:auto', onclick: installApp }, 'Instalar')));
  nodes.push(h('h2', { text: 'Cómo funciona' }), h('div', { class: 'card' }, h('ol', { class: 'steps' },
    h('li', null, h('div', null, h('b', { text: 'Elige tu libro' }), h('span', { class: 'muted small', text: 'Detecto los capítulos y limpio el texto para que suene bien.' }))),
    h('li', null, h('div', null, h('b', { text: 'Escoge la voz' }), h('span', { class: 'muted small', text: 'Femenina o masculina, con lenguaje natural. Son gratuitas y funcionan en tu dispositivo.' }))),
    h('li', null, h('div', null, h('b', { text: 'Descarga los MP3' }), h('span', { class: 'muted small', text: 'Un archivo por capítulo, con título y portada. Puedes pausar y seguir cuando quieras.' }))))),
    h('div', { class: 'gap' }), h('div', { class: 'notice' }, h('span', { html: '<b>Privado:</b> el libro no sale de tu dispositivo. La primera vez se descarga la voz (unos 65 MB).' })));
  mount(nodes);
}
function readingUI(name, ocr) {
  const bar = h('div', { class: 'bar' }, h('i')), lbl = h('div', { class: 'small muted', id: 'readlbl', text: ocr ? 'Preparando…' : 'Abriendo…' });
  const cbtn = ocr ? h('button', { class: 'btn sec', id: 'ocrcancel', onclick: () => { ocr.cancel.aborted = true; cbtn.disabled = true; lbl.textContent = 'Cancelando…'; } }, 'Cancelar') : null;
  mount(h('div', { class: 'top' }, h('img', { src: ICON_SRC, alt: '' }), h('div', null, h('h1', { text: ocr ? 'Reconociendo el texto' : 'Leyendo el libro' }), h('p', { text: name }))),
    h('div', { class: 'card' }, h('div', { class: 'row' }, h('div', { class: 'spin' }), h('div', { class: 'grow' }, h('b', { text: ocr ? 'Leyendo las páginas con OCR… no cierres la aplicación' : 'Detectando capítulos y limpiando el texto…' }), lbl)), h('div', { class: 'gap' }), bar, ocr ? h('div', { class: 'gap' }) : null, ocr ? h('div', { class: 'btns' }, cbtn) : null));
  if (ocr) {
    ocr.hooks.status = t => { lbl.textContent = t; };
    ocr.hooks.progress = (d, t, info) => { bar.firstChild.style.width = Math.round(d / t * 100) + '%'; lbl.textContent = 'Página ' + d + ' de ' + t + (info && info.fromCache ? ' · ya reconocida antes' : (info && info.etaSec != null && d < t ? ' · quedan unos ' + U.fmtDur(info.etaSec) : '')); };
  }
  return (d, t) => { if (ocr) return; const f = t ? d / t : 0; bar.firstChild.style.width = Math.round(f * 100) + '%'; lbl.textContent = Math.round(f * 100) + ' %'; };
}
/* borrador de un libro recién leído, con los ajustes por defecto (los de la última vez) */
function newDraft(book) {
  const sel = {}; book.chapters.forEach(c => { sel[c.id] = !c.front; });
  const d = { book, sel, titles: {}, o: { title: book.meta.title, author: book.meta.author, lang: book.meta.lang, gender: A.prefs.gender, voice: null, speed: A.prefs.speed, kbps: A.prefs.kbps, announce: A.prefs.announce, split: A.prefs.split, expr: A.prefs.expr == null ? 1 : A.prefs.expr, pron: [], dlg: { on: !!A.prefs.dlg, voice: null } } };
  d.o.voice = AB.voiceFor(book.meta.lang, A.prefs.gender).key; fixDlg(d.o); return d;
}
async function openFile(file, ocr) {
  const prog = readingUI(file.name, ocr); A.reading = true;
  try {
    await U.tick();
    const book = await B.open(file, { progress: prog, ocr: ocr ? ocr.hooks : null });
    if (ocr) AB.ocr.cache.clear('');
    let cover = book.cover ? await normalizeCover(book.cover) : null; if (!cover) cover = await makeCover(book.meta.title, book.meta.author); if (!cover) cover = await appIconCover(); book.cover = cover;
    A.draft = newDraft(book);
    A.reading = false; root.location.hash = '#/revision';
  } catch (e) {
    A.reading = false; A.draft = null; if (ocr) KA.stop();
    if (e && e.code === 'CANCELADO') { toast('Reconocimiento cancelado. Lo ya reconocido se conserva si lo repites.'); await viewHome(); return; }
    await viewHome((e && e.message) || 'No se pudo leer el archivo.', e && e.code === 'SCANNED' && !ocr ? { file, pages: e.pages || 0 } : null);
  }
  if (ocr) KA.stop();
}
/* PDF escaneado: explicación, idioma y arranque del OCR */
async function startOcr(file, pages) {
  const O = AB.ocr; let lang = A.prefs.ocrLang || 'spa';
  const sel = h('select', { class: 'inp', id: 'ocrlang', 'aria-label': 'Idioma del libro', onchange: e => { lang = e.target.value; upd(); } }, O.LANGS.map(l => h('option', { value: l.key, text: l.label, selected: l.key === lang })));
  const info = h('p', { class: 'small', id: 'ocrinfo' });
  const upd = () => { const e = O.estimate(pages || 0, lang); info.textContent = (pages ? pages + ' páginas: tardará entre ' + U.fmtDur(e.minSec) + ' y ' + U.fmtDur(e.maxSec) + ' según tu dispositivo. ' : '') + 'La primera vez se descargan unos ' + e.downloadMB + ' MB (motor e idioma) y se guardan para las siguientes.'; };
  upd();
  const ok = await new Promise(res => {
    const close = v => { bg.remove(); res(v); };
    const bg = h('div', { class: 'sheet-bg', id: 'ocrsheet', onclick: e => { if (e.target === bg) close(false); } }, h('div', { class: 'sheet', role: 'dialog', 'aria-modal': 'true' },
      h('h3', { text: 'Reconocer el texto (OCR)' }),
      h('p', { text: 'Este PDF son fotos de las páginas. Puedo leerlas con reconocimiento de texto (OCR) en tu propio dispositivo: el libro no sale de él.' }), h('label', { class: 'field' }, h('span', { text: 'Idioma del libro' }), sel), info,
      h('p', { class: 'small muted', text: 'Mantén la aplicación abierta y la pantalla encendida mientras trabaja. Si se interrumpe, al repetirlo continúa donde se quedó. El OCR puede equivocarse con páginas borrosas o torcidas: revisa los capítulos antes de crear el audiolibro.' }),
      h('div', { class: 'btns' }, h('button', { class: 'btn', id: 'ocrgo', onclick: () => close(true) }, 'Reconocer texto'), h('button', { class: 'btn sec', onclick: () => close(false) }, 'Cancelar'))));
    doc.body.appendChild(bg);
  });
  if (!ok) return;
  A.prefs.ocrLang = lang; savePrefs();
  const cancel = { aborted: false }, hooks = { langs: O.langByKey(lang).langs, cancel };
  KA.start(); await openFile(file, { hooks, cancel });
}

/* ---------- REVISIÓN ---------- */
function makePlan(d) {
  d = d || A.draft; const chapters = d.book.chapters.map(c => Object.assign({}, c, { title: (d.titles[c.id] || c.title).trim() || c.title }));
  return B.plan({ chapters }, d.sel, { splitMax: d.o.split ? 45 * 60 * T.CPS : 0, speed: d.o.speed });
}
const voiceDownloaded = async v => {
  if (DEMO) return true;
  const u = AB.voiceUrls(v), C = AB.CFG.cacheVoices;
  if (v.engine === 'kokoro') { A.kokoroHave = (await AB.assets.has(u.onnx, C)) && (await AB.assets.has(u.json, C)) && (await AB.assets.has(u.map, C)); return A.kokoroHave && (await AB.assets.has(u.bin, C)); }
  return AB.assets.has(u.onnx, C);
};
/* Kokoro comparte un único modelo de 93 MB: si ya está en el dispositivo, cada voz extra solo pesa ~0,5 MB */
const refreshKokoro = async () => { const v = AB.VOICES.find(x => x.engine === 'kokoro'); if (v && !DEMO) await voiceDownloaded(v); };
const sizeOf = v => v.engine === 'kokoro' && A.kokoroHave ? 0.6e6 : v.size;
const VGROUP_TXT = { community: 'Voces de la comunidad · no oficiales, el sonido no está verificado', kokoro: 'Kokoro · EXPERIMENTAL · suena más natural pero es más lento. Descarga única de 93 MB. No se ha podido comprobar el acento ni la velocidad en un iPhone: pruébalo antes con «Probar voz» o en Ajustes.' };
const vgrp = v => v.engine === 'kokoro' ? 'kokoro' : v.community ? 'community' : '';
const vhead = (v, prev) => { const g = vgrp(v); return g && (!prev || vgrp(prev) !== g) ? h('div', { class: 'small muted vgroup', 'data-g': g, style: 'margin:12px 0 2px;font-weight:600', text: VGROUP_TXT[g] }) : null; };
async function viewReview() {
  const d = A.draft; if (!d) return; const book = d.book, o = d.o;
  const sumEl = h('div', { class: 'sum', id: 'sum' }), createBtn = h('button', { class: 'btn big', id: 'create', onclick: startBook }, J.driving && J.current ? 'Añadir a la cola' : 'Crear audiolibro');
  const updateSummary = async () => {
    const plan = makePlan(), secs = plan.reduce((n, c) => n + c.secs, 0), chars = plan.reduce((n, c) => n + c.chars, 0);
    createBtn.disabled = !plan.length; A.refreshExtras && A.refreshExtras();
    if (!plan.length) { sumEl.textContent = 'Selecciona al menos un capítulo'; return; }
    const wall = await Q.estimateWall(chars, AB.voiceByKey(o.voice).engine || 'piper');
    sumEl.textContent = plan.length + (plan.length === 1 ? ' capítulo · ' : ' capítulos · ') + U.fmtDur(secs) + ' de audio · generación ≈ ' + U.fmtDur(wall);
  };
  /* libro */
  const titleI = h('input', { class: 'inp', id: 'title', value: o.title, 'aria-label': 'Título', oninput: e => { o.title = e.target.value; } });
  const authI = h('input', { class: 'inp', id: 'author', value: o.author, placeholder: 'Autor (opcional)', 'aria-label': 'Autor', oninput: e => { o.author = e.target.value; } });
  const langSeg = h('div', { class: 'seg', role: 'group', 'aria-label': 'Idioma del libro' }, [['es', 'Español'], ['en', 'English']].map(l => h('button', { 'data-lang': l[0], 'aria-pressed': o.lang === l[0], onclick: () => { o.lang = l[0]; o.voice = AB.voiceFor(o.lang, o.gender).key; o.dlg.voice = null; renderVoices(); [...langSeg.children].forEach(b => b.setAttribute('aria-pressed', b.dataset.lang === o.lang)); updateSummary(); } }, l[1])));
  const bookCard = h('div', { class: 'card' }, h('div', { class: 'bookhead' }, coverImg({ id: book.id, cover: book.cover }, ''), h('div', { class: 'grow' }, h('label', { class: 'field' }, h('span', { text: 'Título' }), titleI), h('label', { class: 'field' }, h('span', { text: 'Autor' }), authI))),
    h('div', { class: 'small muted', style: 'margin:6px 0 10px', text: book.format + ' · ' + U.fmtBytes(book.size) + (book.meta.langSure ? '' : ' · idioma sin confirmar') }), langSeg);
  /* voces */
  const voicesBox = h('div'), moreBox = h('div', { class: 'more' });
  const renderVoices = async () => {
    await refreshKokoro();
    const lang = o.lang, F = AB.voiceFor(lang, 'F'), M = AB.voiceFor(lang, 'M'), items = [['F', F], ['M', M]];
    const cards = []; for (const it of items) {
      const v = it[1], sel = o.voice === v.key, dl = await voiceDownloaded(v);
      cards.push(h('div', { class: 'voice', role: 'radio', 'aria-checked': sel, tabindex: 0, 'data-g': it[0], 'data-key': v.key, onclick: () => pickVoice(v, it[0]), onkeydown: e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); pickVoice(v, it[0]); } } },
        h('span', { class: 'tag' + (dl ? '' : ' dl'), text: dl ? 'Descargada' : U.fmtBytes(sizeOf(v)) }), h('div', { class: 'av', text: it[0] === 'F' ? '♀' : '♂', style: 'font-size:24px;font-weight:700' }), h('b', { text: it[0] === 'F' ? 'Voz femenina' : 'Voz masculina' }), h('div', { class: 'nt', text: v.note + ' · ' + v.label.split('·')[1].trim() }),
        h('button', { class: 'play', 'aria-label': 'Escuchar muestra de ' + v.label, onclick: e => { e.stopPropagation(); playSample(v, e.currentTarget); } }, h('span', { html: '<svg viewBox="0 0 24 24"><path d="M7 4.5l13 7.5-13 7.5z"/></svg>' }), 'Probar voz')));
    }
    voicesBox.replaceChildren(h('div', { class: 'voices', role: 'radiogroup', 'aria-label': 'Voz' }, cards));
    const others = AB.VOICES.filter(v => v.lang === lang && v.key !== F.key && v.key !== M.key);
    moreBox.replaceChildren(...(others.length ? [h('button', { class: 'btn sec sm', id: 'morev', 'aria-expanded': !!d.more, onclick: () => { d.more = !d.more; renderVoices(); } }, d.more ? 'Menos voces' : 'Más voces (' + others.length + ')')].concat(d.more ? others.reduce((acc, v, i) => { { const gh = vhead(v, others[i - 1]); if (gh) acc.push(gh); } acc.push(h('button', { class: 'vrow', role: 'radio', 'aria-checked': o.voice === v.key, 'data-key': v.key, onclick: () => pickVoice(v, v.gender) }, h('span', { class: 'dot' }), h('span', { class: 'grow' }, h('b', { text: v.label }), h('div', { class: 'small muted', text: v.note + ' · ' + U.fmtBytes(sizeOf(v)) })), h('span', { class: 'play', style: 'color:var(--accent);font-weight:600;font-size:13px', onclick: e => { e.stopPropagation(); playSample(v, e.currentTarget); }, text: '▶ Muestra' }))); return acc; }, []) : []) : []));
  };
  A.refreshVoices = renderVoices;
  const pickVoice = (v, g) => { o.voice = v.key; o.gender = g; A.prefs.gender = g; savePrefs(); renderVoices(); A.refreshExtras && A.refreshExtras(); };
  /* audio */
  const speedLbl = h('span', { id: 'speedlbl', text: num(o.speed, 2) + '×' });
  const speed = h('input', { type: 'range', id: 'speed', min: 0.8, max: 1.25, step: 0.05, value: o.speed, 'aria-label': 'Velocidad de lectura', oninput: e => { o.speed = +e.target.value; speedLbl.textContent = num(o.speed, 2) + '×'; A.prefs.speed = o.speed; updateSummary(); }, onchange: savePrefs });
  const Q3 = [[48, 'Compacta', '≈ 22 MB/h'], [64, 'Estándar', '≈ 29 MB/h'], [96, 'Alta', '≈ 43 MB/h']];
  const qSeg = h('div', { class: 'seg', role: 'group', 'aria-label': 'Calidad del MP3' }, Q3.map(q => h('button', { 'data-k': q[0], 'aria-pressed': o.kbps === q[0], onclick: () => { o.kbps = q[0]; A.prefs.kbps = q[0]; savePrefs(); [...qSeg.children].forEach(b => b.setAttribute('aria-pressed', +b.dataset.k === o.kbps)); qNote.textContent = Q3.find(x => x[0] === o.kbps)[2] + ' · ' + o.kbps + ' kbps, mono'; } }, q[1])));
  const qNote = h('div', { class: 'tiny muted', style: 'margin-top:6px', text: Q3.find(x => x[0] === o.kbps)[2] + ' · ' + o.kbps + ' kbps, mono' });
  const EXPR_T = [['Estable', 'Más uniforme y pausada'], ['Natural', 'Equilibrio recomendado'], ['Expresiva', 'Más entonación y variación']];
  const exNote = h('div', { class: 'tiny muted', style: 'margin-top:6px', id: 'exnote', text: EXPR_T[o.expr][1] + ' · se nota al escuchar la muestra de la voz' });
  const exSeg = h('div', { class: 'seg', role: 'group', 'aria-label': 'Estilo de la voz', id: 'exseg' }, EXPR_T.map((x, i) => h('button', { 'data-k': i, 'aria-pressed': o.expr === i, onclick: () => { o.expr = i; A.prefs.expr = i; savePrefs(); [...exSeg.children].forEach(b => b.setAttribute('aria-pressed', +b.dataset.k === o.expr)); exNote.textContent = EXPR_T[i][1] + ' · se nota al escuchar la muestra de la voz'; } }, x[0])));
  const sw = (id, label, sub, key) => h('label', { class: 'switch' }, h('div', { class: 'grow' }, h('div', { text: label }), h('div', { class: 'tiny muted', text: sub })), h('input', { type: 'checkbox', id: id, checked: o[key], onchange: e => { o[key] = e.target.checked; A.prefs[key] = o[key]; savePrefs(); updateSummary(); } }));
  const audioCard = h('div', { class: 'card' }, h('div', { class: 'sliderhead' }, h('span', { text: 'Velocidad de lectura' }), speedLbl), speed, h('div', { class: 'gap' }), h('div', { class: 'small', style: 'font-weight:600;margin-bottom:6px', text: 'Estilo de la voz' }), exSeg, exNote, h('div', { class: 'gap' }), h('div', { class: 'small', style: 'font-weight:600;margin-bottom:6px', text: 'Calidad del MP3' }), qSeg, qNote, h('div', { class: 'gap' }),
    sw('announce', 'Decir el título de cada capítulo', 'Al empezar cada archivo, la voz lee su título.', 'announce'), sw('split', 'Dividir capítulos muy largos', 'Los de más de 45 min se parten en varios archivos.', 'split'));
  /* capítulos */
  const list = h('ul', { class: 'chlist', id: 'chlist' });
  const renderList = () => {
    list.replaceChildren(...book.chapters.map((c, i) => { const on = d.sel[c.id]; return h('li', { class: 'ch' + (on ? '' : ' off'), 'data-id': c.id },
      h('input', { type: 'checkbox', checked: on, 'aria-label': 'Incluir ' + c.title, onchange: e => { d.sel[c.id] = e.target.checked; renderList(); updateSummary(); } }),
      h('div', { class: 't' }, h('input', { value: d.titles[c.id] != null ? d.titles[c.id] : c.title, 'aria-label': 'Título del capítulo ' + (i + 1), onchange: e => { d.titles[c.id] = e.target.value; updateSummary(); } }), h('div', { class: 'm' }, '≈ ' + U.fmtDur(T.estimateSeconds(c.chars, o.speed)) + ' · ' + Math.max(1, Math.round(c.chars / 1000)) + ' mil caract.', c.front ? h('span', { class: 'badge', text: 'preliminar' }) : null))); }));
  };
  const setAll = v => { book.chapters.forEach(c => { d.sel[c.id] = v; }); renderList(); updateSummary(); };
  const warn = (book.warnings || []).map(w => h('div', { class: 'notice warn', text: w }));
  const ex = buildExtras(d, o, updateSummary);
  mount(h('a', { class: 'back', href: '#/nuevo', 'aria-label': 'Cambiar de libro' }, ic('back'), 'Cambiar libro'), warn, bookCard,
    h('h2', { text: 'Voz' }), voicesBox, moreBox, h('div', { class: 'notice', style: 'margin-top:10px' }, h('span', { text: 'Voces gratuitas de código abierto. Se descargan una vez y funcionan sin conexión.' })),
    h('h2', { text: 'Narrador y personajes' }), ex.dlgCard, h('h2', { text: 'Pronunciación' }), ex.pronCard,
    h('h2', { text: 'Audio' }), audioCard,
    h('h2', { text: 'Capítulos (' + book.chapters.length + ')' }), h('div', { class: 'row', style: 'margin:0 4px 8px' }, h('button', { class: 'btn sec sm', id: 'selall', onclick: () => setAll(true) }, 'Todos'), h('button', { class: 'btn sec sm', id: 'selnone', onclick: () => setAll(false) }, 'Ninguno'), h('span', { class: 'tiny muted grow', text: 'Toca un título para cambiarle el nombre.' })),
    h('div', { class: 'card', style: 'padding:6px 12px' }, list), h('div', { class: 'pad-sticky' }),
    h('div', { class: 'sticky' }, h('div', { class: 'in' }, sumEl, createBtn)));
  renderList(); renderVoices(); updateSummary();
}

/* ---------- diálogos y pronunciación ---------- */
const DLG_SAMPLE = {
  es: [['n', 'Luis miró por la ventana y preguntó:'], ['d', '¿Has visto a Marta? Salió temprano.'], ['n', 'Ana tardó en responder, y dijo con calma:'], ['d', 'No, hoy no la he visto.']],
  en: [['n', 'Luis looked out of the window and asked:'], ['d', 'Have you seen Marta? She left early.'], ['n', 'Ana took a while to answer, and said calmly:'], ['d', 'No, I have not seen her today.']]
};
/* voz de los personajes por defecto: otro hablante del mismo modelo (sin descarga extra) o, si no, la del otro género */
function defaultDlgVoice(nv) {
  const vs = AB.VOICES.filter(v => v.lang === nv.lang && v.key !== nv.key);
  return vs.find(v => v.model === nv.model && v.gender !== nv.gender) || vs.find(v => v.model === nv.model) || vs.find(v => v.gender !== nv.gender && !v.more) || vs.find(v => v.gender !== nv.gender) || vs[0] || nv;
}
function fixDlg(o) {
  const nv = AB.voiceByKey(o.voice), cur = o.dlg.voice ? AB.voiceByKey(o.dlg.voice) : null;
  if (!cur || cur.lang !== nv.lang || cur.key === nv.key || o.dlg.voice !== cur.key || !o.dlg.manual) o.dlg.voice = defaultDlgVoice(nv).key; /* mientras no la elijas tú, sigue al narrador */
}
function panel(title, content, onclose) {
  const close = () => { bg.remove(); if (onclose) onclose(); };
  const bg = h('div', { class: 'sheet-bg', onclick: e => { if (e.target === bg) close(); } }, h('div', { class: 'sheet tall', role: 'dialog', 'aria-modal': 'true', 'aria-label': title },
    h('div', { class: 'row', style: 'justify-content:space-between;margin-bottom:10px' }, h('h3', { text: title, style: 'margin:0' }), h('button', { class: 'ibtn', id: 'panelclose', 'aria-label': 'Cerrar', onclick: close }, ic('close'))), content));
  { const old = $('.toast'); old && old.remove(); } doc.body.appendChild(bg); return close;
}
const savePron = () => { S.setSetting('pron', A.pron.global).catch(() => {}); S.setSetting('pronBuiltin', A.pron.builtin).catch(() => {}); };
async function loadPron() { try { A.pron.global = await S.setting('pron', []); A.pron.builtin = await S.setting('pronBuiltin', true); } catch (e) { /* por defecto */ } if (!Array.isArray(A.pron.global)) A.pron.global = []; A.pron.builtin = A.pron.builtin !== false; }
const pronRow = (e, onDel) => h('div', { class: 'prow' }, h('span', { class: 'grow' }, h('b', { text: e.from }), ' → ', e.to, e.cs === false ? h('span', { class: 'tiny muted', text: ' (sin distinguir mayúsculas)' }) : null), h('button', { class: 'ibtn', 'aria-label': 'Quitar ' + e.from, 'data-act': 'delpron', onclick: onDel }, ic('trash')));

function buildExtras(d, o, updateSummary) {
  const stat = h('div', { class: 'small muted', id: 'dlgstat', style: 'margin-top:6px' }), vbox = h('div', { id: 'dlgvoices' });
  let cache = null;
  const selChapters = () => d.book.chapters.filter(c => d.sel[c.id]);
  const stats = () => { const ch = selChapters(), sig = o.lang + '|' + ch.map(c => c.id).join(','); if (!cache || cache.sig !== sig) cache = { sig, v: T.dialogueStats(ch.map(c => c.text || ''), o.lang) }; return cache.v; };
  const sw = h('input', { type: 'checkbox', id: 'dlgon', checked: o.dlg.on, onchange: e => { o.dlg.on = e.target.checked; A.prefs.dlg = o.dlg.on; savePrefs(); renderDlg(); } });
  const renderDlg = async () => {
    fixDlg(o); const st = stats(), nv = AB.voiceByKey(o.voice);
    stat.textContent = st.lines ? 'Detectados ' + st.lines + ' diálogos (≈ ' + Math.round(st.share * 100) + ' % del texto), con raya (—) o comillas.' : 'No se han detectado diálogos (raya — o comillas) en los capítulos elegidos.';
    if (!o.dlg.on) { vbox.replaceChildren(); return; }
    await refreshKokoro();
    const rows = [];
    const dvs = AB.VOICES.filter(x => x.lang === o.lang && x.key !== nv.key);
    for (let i = 0; i < dvs.length; i++) {
      const v = dvs[i], dl = await voiceDownloaded(v), shared = v.model === nv.model;
      { const gh = vhead(v, dvs[i - 1]); if (gh) rows.push(gh); }
      rows.push(h('button', { class: 'vrow', role: 'radio', 'aria-checked': o.dlg.voice === v.key, 'data-key': v.key, onclick: () => { o.dlg.voice = v.key; o.dlg.manual = true; renderDlg(); } }, h('span', { class: 'dot' }), h('span', { class: 'grow' }, h('b', { text: v.label }), h('div', { class: 'small muted', text: shared ? 'Misma descarga que el narrador' : (dl ? 'Descargada' : U.fmtBytes(sizeOf(v)) + ' · se descarga una vez') }))));
    }
    vbox.replaceChildren(h('div', { class: 'small', style: 'font-weight:600;margin:12px 0 2px', text: 'Voz de los personajes' }), ...rows, h('button', { class: 'btn sec sm', id: 'dlgsample', style: 'margin-top:10px', onclick: e => playDlgSample(o, e.currentTarget) }, 'Escuchar narrador y personaje'));
  };
  const pronNote = h('div', { class: 'small muted', id: 'pronnote' });
  const renderPron = () => { const own = o.pron.length, g = A.pron.global.length; pronNote.textContent = (own + g ? own + ' de este libro · ' + g + ' globales' : 'Sin entradas propias') + (A.pron.builtin ? ' · diccionario básico de siglas activo' : ''); };
  const dlgCard = h('div', { class: 'card', id: 'dlgcard' }, h('label', { class: 'switch' }, h('div', { class: 'grow' }, h('div', { text: 'Voz distinta para los diálogos' }), h('div', { class: 'tiny muted', text: 'El narrador y los personajes suenan con voces diferentes.' })), sw), stat, vbox);
  const pronCard = h('div', { class: 'card', id: 'proncard' }, h('div', { class: 'small', style: 'font-weight:600;margin-bottom:2px', text: 'Pronunciación de siglas y nombres' }), pronNote, h('button', { class: 'btn sec sm', id: 'pronbtn', style: 'margin-top:10px', onclick: () => pronPanel(d, o, renderPron) }, 'Revisar siglas y nombres'));
  A.refreshExtras = () => { renderDlg(); renderPron(); };
  A.refreshExtras();
  return { dlgCard, pronCard };
}

/* panel de pronunciación del libro */
function pronPanel(d, o, onchange) {
  const lang = o.lang, texts = d.book.chapters.filter(c => d.sel[c.id]).map(c => c.text || '');
  const known = () => { const k = {}; T.pronEntries(o.pron, A.pron.global, A.pron.builtin, lang).forEach(e => { k[String(e.from).toLowerCase()] = 1; }); return k; };
  const cands = T.pronCandidates(texts, lang, known());
  const fw = h('input', { class: 'inp', id: 'pw', placeholder: 'Palabra o sigla (p. ej. Hermione, BBVA)', 'aria-label': 'Palabra o sigla', autocapitalize: 'off', autocomplete: 'off' });
  const ft = h('input', { class: 'inp', id: 'pt', placeholder: 'Cómo suena (p. ej. Hermaioni, be be uve a)', 'aria-label': 'Cómo se pronuncia', autocapitalize: 'off', autocomplete: 'off' });
  const fg = h('input', { type: 'checkbox', id: 'pglob' }), fc = h('input', { type: 'checkbox', id: 'pcs', checked: true });
  const sug = h('div', { id: 'pronsug' }), mine = h('div', { id: 'pronmine' });
  const speak = (txt, btn) => { txt = String(txt || '').trim(); if (!txt) { toast('Escribe cómo debe sonar.'); return; } playSample(AB.voiceByKey(o.voice), btn, T.normalizeForSpeech(txt, lang)); };
  const add = (from, to, glob, cs) => {
    from = String(from || '').trim(); to = String(to || '').trim(); if (!from || !to) { toast('Escribe la palabra y cómo se pronuncia.'); return false; }
    const list = glob ? A.pron.global : o.pron; const i = list.findIndex(e => e.from === from); const e = { from, to, cs: cs !== false }; if (i >= 0) list[i] = e; else list.push(e);
    if (glob) savePron(); render(); onchange && onchange(); return true;
  };
  const del = (list, e, glob) => { const i = list.indexOf(e); if (i >= 0) list.splice(i, 1); if (glob) savePron(); render(); onchange && onchange(); };
  const playBtn = (get) => h('button', { class: 'btn sec sm', 'aria-label': 'Escuchar', onclick: e => speak(get(), e.currentTarget) }, h('span', { html: '<svg viewBox="0 0 24 24" style="width:18px;height:18px"><path d="M7 4.5l13 7.5-13 7.5z" fill="currentColor" stroke="none"/></svg>' }));
  const render = () => {
    const k = known(), srows = [];
    const mk = (item, guess, tag) => { const inp = h('input', { class: 'inp', value: guess || '', placeholder: 'cómo suena', 'aria-label': 'Pronunciación de ' + item.t, autocapitalize: 'off' });
      return h('div', { class: 'sugrow', 'data-term': item.t }, h('div', { class: 'small' }, h('b', { text: item.t }), h('span', { class: 'muted', text: ' · ' + item.n + (item.n === 1 ? ' vez' : ' veces') + (tag ? ' · ' + tag : '') })), h('div', { class: 'row', style: 'margin-top:6px;gap:6px' }, h('div', { class: 'grow' }, inp), playBtn(() => inp.value), h('button', { class: 'btn sm', 'data-act': 'addsug', onclick: () => add(item.t, inp.value, false, true) }, 'Añadir'))); };
    cands.acr.filter(x => !k[x.t.toLowerCase()]).forEach(x => srows.push(mk(x, x.guess, 'sigla')));
    cands.names.filter(x => !k[x.t.toLowerCase()]).forEach(x => srows.push(mk(x, '', x.foreign ? 'nombre de aspecto extranjero' : 'nombre propio')));
    sug.replaceChildren(srows.length ? h('div', null, h('div', { class: 'small', style: 'font-weight:600;margin:14px 0 2px', text: 'Sugerencias de este libro' }), h('div', { class: 'tiny muted', text: 'Las siglas traen la lectura letra a letra como punto de partida: bórrala si se pronuncia como una palabra (NASA → nasa).' }), srows) : h('div', { class: 'tiny muted', style: 'margin-top:12px', text: 'No hay más siglas ni nombres extranjeros frecuentes que revisar.' }));
    mine.replaceChildren(
      o.pron.length ? h('div', null, h('div', { class: 'small', style: 'font-weight:600;margin:14px 0 2px', text: 'De este libro' }), o.pron.map(e => pronRow(e, () => del(o.pron, e, false)))) : null,
      A.pron.global.length ? h('div', null, h('div', { class: 'small', style: 'font-weight:600;margin:14px 0 2px', text: 'Para todos los libros' }), A.pron.global.map(e => pronRow(e, () => del(A.pron.global, e, true)))) : null);
  };
  const body = h('div', null, h('p', { class: 'small muted', style: 'margin:0 0 10px', text: 'Escribe la palabra tal como aparece en el libro y cómo quieres que suene, con letras españolas: «Hermione» → «Hermaioni». Pulsa ▶ para comprobarlo con la voz elegida.' }),
    h('label', { class: 'field' }, h('span', { text: 'Palabra o sigla' }), fw), h('label', { class: 'field' }, h('span', { text: 'Se pronuncia como' }), ft),
    h('label', { class: 'switch' }, h('div', { class: 'grow tiny', text: 'Distinguir mayúsculas y minúsculas' }), fc), h('label', { class: 'switch' }, h('div', { class: 'grow tiny', text: 'Guardar para todos mis libros' }), fg),
    h('div', { class: 'row', style: 'gap:8px;margin-top:6px' }, playBtn(() => ft.value), h('button', { class: 'btn grow', id: 'padd', onclick: () => { if (add(fw.value, ft.value, fg.checked, fc.checked)) { fw.value = ''; ft.value = ''; } } }, 'Añadir al diccionario')),
    sug, mine, h('div', { class: 'gap' }), h('button', { class: 'btn sec', id: 'pdone', onclick: () => close() }, 'Hecho'));
  render(); const close = panel('Pronunciación', body, onchange);
}

async function playDlgSample(o, btn) {
  if (A.runner && A.runner.running) { toast('Pausa la generación para escuchar muestras.'); return; }
  if (btn.dataset.busy) return;
  const nv = AB.voiceByKey(o.voice), dv = AB.voiceByKey(o.dlg.voice), miss = [];
  for (const v of (nv.model === dv.model ? [nv] : [nv, dv])) if (!(await voiceDownloaded(v))) miss.push(v);
  if (miss.length && !(await confirmSheet('Descargar voces', 'Hay que descargar ' + miss.map(v => '«' + v.label + '» (' + U.fmtBytes(sizeOf(v)) + ')').join(' y ') + ' una sola vez. Conviene usar Wi‑Fi.', 'Descargar y escuchar'))) return;
  btn.dataset.busy = '1'; const old = btn.innerHTML; btn.innerHTML = '<span class="spin" style="width:16px;height:16px;border-width:2px"></span> Preparando…';
  try {
    const segs = DLG_SAMPLE[o.lang] || DLG_SAMPLE.es, speed = A.draft ? A.draft.o.speed : 1, expr = A.draft ? A.draft.o.expr : 1, res = new Array(segs.length);
    const e1 = await sampleEngine(nv), r1 = e1.rate, same = nv.model === dv.model && !!e1.sidFor, sidD = same ? e1.sidFor(dv) : undefined;
    if (same && e1.ensureVoice) await e1.ensureVoice(dv);
    const one = async (eng, t, sid) => { const pcm = await eng.synth(t, { speed, expr, sid }); AB.mp3.condition(pcm, eng.rate); return eng.rate === r1 ? pcm : U.resample(pcm, eng.rate, r1); };
    for (let i = 0; i < segs.length; i++) if (segs[i][0] === 'n' || same) res[i] = await one(e1, segs[i][1], segs[i][0] === 'd' ? sidD : undefined);
    if (!same) { const e2 = await sampleEngine(dv); for (let i = 0; i < segs.length; i++) if (segs[i][0] === 'd') res[i] = await one(e2, segs[i][1]); }
    const gap = new Float32Array(Math.round(r1 * 0.22)); const parts = []; res.forEach(p => { parts.push(p, gap); });
    let n = 0; parts.forEach(p => { n += p.length; }); const all = new Float32Array(n); let q = 0; parts.forEach(p => { all.set(p, q); q += p.length; });
    const a = new Audio(URL.createObjectURL(new Blob([U.wavBytes(U.floatToInt16(all), r1)], { type: 'audio/wav' }))); await a.play().catch(() => toast('Pulsa de nuevo para oír la muestra.'));
  } catch (e) { toast('No se pudo preparar la muestra: ' + ((e && e.message) || e).slice(0, 220), 7000); }
  finally { btn.innerHTML = old; delete btn.dataset.busy; }
}

/* Ajustes: diccionario global */
function pronSettingsCard() {
  const fw = h('input', { class: 'inp', id: 'gpw', placeholder: 'Palabra o sigla', 'aria-label': 'Palabra o sigla' }), ft = h('input', { class: 'inp', id: 'gpt', placeholder: 'Cómo suena', 'aria-label': 'Cómo se pronuncia' });
  const n = ((T.PRON_BUILTIN.es || []).length);
  return h('div', { class: 'card', id: 'gpron' },
    h('p', { class: 'small muted', style: 'margin:0 0 8px', text: 'Estas entradas se aplican a todos los libros nuevos. En cada libro también puedes añadir las suyas desde la pantalla de revisión.' }),
    h('label', { class: 'switch' }, h('div', { class: 'grow' }, h('div', { text: 'Diccionario básico de siglas' }), h('div', { class: 'tiny muted', text: n + ' siglas frecuentes en español (ONU, PIB, DNI, BBVA…) y algunas en inglés.' })), h('input', { type: 'checkbox', id: 'pronbuiltin', checked: A.pron.builtin, onchange: e => { A.pron.builtin = e.target.checked; savePron(); } })),
    h('div', { class: 'gap' }), h('div', { class: 'row', style: 'gap:8px' }, h('div', { class: 'grow' }, fw), h('div', { class: 'grow' }, ft)),
    h('button', { class: 'btn sec sm', id: 'gpadd', style: 'margin-top:8px', onclick: () => { const f = fw.value.trim(), t = ft.value.trim(); if (!f || !t) { toast('Escribe la palabra y cómo se pronuncia.'); return; } const i = A.pron.global.findIndex(e => e.from === f); const e = { from: f, to: t, cs: true }; if (i >= 0) A.pron.global[i] = e; else A.pron.global.push(e); savePron(); viewSettings(); } }, 'Añadir'),
    A.pron.global.length ? h('div', { style: 'margin-top:8px' }, A.pron.global.map(e => pronRow(e, () => { A.pron.global.splice(A.pron.global.indexOf(e), 1); savePron(); viewSettings(); }))) : h('div', { class: 'tiny muted', style: 'margin-top:8px', text: 'Sin entradas propias.' }));
}

/* muestras de voz */
const SAMPLE = { es: 'Hola, soy tu narrador. Así sonará tu libro: con calma, con claridad y a un ritmo natural.', en: 'Hello, I am your narrator. This is how your book will sound: calm, clear and natural.' };
async function sampleEngine(v, onp) {
  if (A.sample && A.sample.key === v.key && A.sample.engine.ready) return A.sample.engine;
  disposeSample(); const engine = await AB.loadEngine(v, onp, { demo: DEMO }); A.sample = { key: v.key, engine }; return engine;
}
function disposeSample() { if (A.sample) { try { A.sample.engine.dispose(); } catch (e) { /* nada */ } A.sample = null; } }
async function playSample(v, btn, text) {
  if (A.runner && A.runner.running) { toast('Pausa la generación para escuchar muestras.'); return; }
  if (btn.dataset.busy) return;
  if (!(await voiceDownloaded(v))) { const ok = await confirmSheet('Descargar la voz', 'Para escuchar la muestra hay que descargar la voz una vez (' + U.fmtBytes(sizeOf(v)) + '). Se guarda en tu dispositivo y no se vuelve a descargar. Conviene usar Wi‑Fi.', 'Descargar y escuchar'); if (!ok) return; }
  btn.dataset.busy = '1'; const old = btn.innerHTML; btn.innerHTML = '<span class="spin" style="width:16px;height:16px;border-width:2px"></span> Preparando…';
  try {
    const eng = await sampleEngine(v, p => { btn.lastChild.textContent = ' ' + (p.got && p.total ? Math.round(100 * p.got / p.total) + ' %' : Math.round(p.frac * 100) + ' %'); });
    const pcm = await eng.synth(text || SAMPLE[v.lang] || SAMPLE.es, { speed: A.draft ? A.draft.o.speed : 1, expr: A.draft ? A.draft.o.expr : 1 }); AB.mp3.condition(pcm, eng.rate);
    const blob = new Blob([U.wavBytes(U.floatToInt16(pcm), eng.rate)], { type: 'audio/wav' }); const a = new Audio(URL.createObjectURL(blob)); await a.play().catch(() => toast('Pulsa de nuevo para oír la muestra.'));
  } catch (e) { toast('No se pudo preparar la voz: ' + ((e && e.message) || e).slice(0, 220), 7000); }
  finally { btn.innerHTML = old; delete btn.dataset.busy; if (A.refreshVoices && parseRoute().name === 'revision') A.refreshVoices(); }
}

/* ---------- crear el audiolibro ---------- */
/* crea el libro en la biblioteca (registro + textos) a partir de un borrador; no lo pone en marcha */
async function commitDraft(d) {
  const plan = makePlan(d); if (!plan.length) return null; fixDlg(d.o);
  const useDlg = !!d.o.dlg.on && T.dialogueStats(plan.map(c => c.text || ''), d.o.lang).lines > 0;
  const book = d.book; book.id = U.uid();
  const rec = Q.newBook(book, plan, { title: String(d.o.title || '').trim() || book.meta.title, author: String(d.o.author || '').trim(), lang: d.o.lang, voice: d.o.voice, speed: d.o.speed, kbps: d.o.kbps, announce: d.o.announce, expr: d.o.expr, pron: T.pronEntries(d.o.pron, A.pron.global, A.pron.builtin, d.o.lang), dlg: useDlg ? { on: true, voice: d.o.dlg.voice } : null });
  rec.cover = book.cover;
  for (const c of plan) await S.putText(rec.id, c.n, c.text);
  await S.saveBook(rec); return rec;
}
async function startBook() {
  const d = A.draft; if (!d) return; const plan = makePlan(); if (!plan.length) { toast('Selecciona al menos un capítulo.'); return; }
  const v = AB.voiceByKey(d.o.voice); fixDlg(d.o);
  const useDlg = !!d.o.dlg.on && T.dialogueStats(plan.map(c => c.text || ''), d.o.lang).lines > 0, dv = useDlg ? AB.voiceByKey(d.o.dlg.voice) : null;
  await refreshKokoro(); const need = []; if (!(await voiceDownloaded(v))) need.push(v); if (dv && dv.model !== v.model && !(await voiceDownloaded(dv))) need.push(dv);
  const heavy = [v, dv].filter(x => x && x.heavy).map(x => '«' + x.label + '»'), heavyMsg = heavy.length ? ' ' + heavy.join(' y ') + ' es una voz muy pesada: si el iPhone se queda sin memoria o la app se cierra, elige otra voz.' : '';
  const expMsg = [v, dv].some(x => x && x.experimental) ? ' Kokoro es experimental: suena más natural pero va más lento que Piper y no se ha podido comprobar en un iPhone. Si falla, elige una voz de Piper.' : '';
  if (need.length) { const ok = await confirmSheet('Se descargará' + (need.length > 1 ? 'n las voces' : ' la voz'), need.map(x => '«' + x.label + '» (' + U.fmtBytes(sizeOf(x)) + ')').join(' y ') + ' se descarga' + (need.length > 1 ? 'n' : '') + ' una sola vez. Conviene usar Wi‑Fi y mantener la aplicación abierta.' + heavyMsg + expMsg, 'Continuar'); if (!ok) return; }
  else if (heavy.length) { const ok = await confirmSheet('Voz pesada', heavyMsg.trim(), 'Continuar'); if (!ok) return; }
  const btn = $('#create'); if (btn) { btn.disabled = true; btn.textContent = 'Preparando…'; }
  disposeSample();
  const rec = await commitDraft(d); S.persist();
  A.draft = null; const busy = J.driving && !!J.current;
  if (busy) { J.add(rec.id); root.location.hash = '#/biblioteca'; toast('Añadido a la cola: n.º ' + J.pos(rec.id) + '. Se generará cuando terminen los anteriores.', 5000); }
  else { root.location.hash = '#/libro/' + rec.id; setTimeout(() => runBook(rec.id), 50); }
}
function getRunner() { return A.runner || (A.runner = new Q.Runner({ demo: DEMO, on: onRunner })); }
J.getRunner = getRunner;
J.onChange = st => {
  if (st.driving && !KA.on) KA.start(); else if (!st.driving && KA.on && !A.exporting) KA.stop();
  const r = parseRoute().name;
  if (r === 'biblioteca') viewLibrary(); else if (r === 'libro' && A.ui && A.ui.book) { S.getBook(A.ui.id).then(b => { if (b && A.ui.book) { A.ui.book = b; renderBookHead(); } }); }
};
J.onIdle = s => {
  if (!s) return; const n = s.done + s.failed;
  if (n > 1 || s.failed) { toast(s.failed ? 'Cola terminada: ' + s.done + ' libro(s) listos y ' + s.failed + ' con error.' : 'Cola terminada: ' + s.done + ' libros listos.', 6000); notifyEnd({ queue: true, done: s.done, failed: s.failed }, !s.failed, s.errors.join(' · ')); }
};
function runBook(id) {
  if (!J.driving) { A.live = null; A.engineProg = null; } const r = J.start(id);
  if (r && r.behind) toast('Añadido a la cola (n.º ' + r.pos + '): ya hay un libro generándose.', 4500);
}
function pauseBook() { J.pause(); renderBookHead(); }   // la pausa es inmediata; mientras se detiene, el botón muestra «Pausando…» (el estado se deduce de J, no de un texto puesto a mano)

/* ---------- LIBRO (generación y descargas) ---------- */
function statusOf(b) {
  if (b.status === 'done') return 'done'; if (b.status === 'error') return 'error';
  const live = A.runner && A.runner.running && A.runner.bookId === b.id;
  if (b.status === 'running') return live ? 'run' : 'paused';
  if (b.status === 'idle' && !live && J.has(b.id)) return 'queued';
  return b.status === 'idle' ? (live ? 'run' : 'idle') : 'paused';
}
const pill = b => { const s = statusOf(b); return h('span', { class: 'pill ' + ({ run: 'run', done: 'ok', error: 'bad', paused: 'warn', idle: '', queued: '' }[s]), text: s === 'queued' ? 'En cola · n.º ' + J.pos(b.id) : { run: J.pausing() ? 'Pausando…' : 'Generando', done: 'Terminado', error: 'Error', paused: J.has(b.id) && J.paused ? 'En pausa (cola)' : 'En pausa', idle: 'Pendiente' }[s] }); };
const isRunning = id => !!(A.runner && A.runner.running && A.runner.bookId === id);
const fmtSpeed = v => num(v / 1e6, v >= 1e7 ? 0 : 1) + ' MB/s';
/* texto de una descarga: «Descargando Kokoro… 31 MB de 92 MB · 2,3 MB/s · faltan ~27 s» */
function dlText(ep) {
  let t = ep.stage || ''; if (ep.got) t += ' ' + U.fmtBytes(ep.got) + ' de ' + U.fmtBytes(ep.total || 0);
  if (ep.speed > 2e4) t += ' · ' + fmtSpeed(ep.speed); if (ep.eta > 2) t += ' · faltan unos ' + U.fmtDur(ep.eta);
  return t;
}
/* reconstruye un contenedor SOLO si cambia su «firma»: si se reconstruyera a cada avance, un toque (en iPhone el toque se pierde si el botón se sustituye entre que se apoya y se suelta el dedo) no llegaría nunca al botón */
const setIf = (el, key, build) => { if (el._k === key) return; el._k = key; el.replaceChildren(...build().filter(Boolean)); };
async function viewBook(id) {
  const book = await S.getBook(id); if (!book) { root.location.replace('#/biblioteca'); return; }
  A.ui = { id, book, rows: {}, selMode: false, sel: {} }; const u = A.ui;
  u.title = h('h1', { text: book.title, style: 'font-size:21px;margin:0' });
  u.spin = h('div', { class: 'spin hidden' }); u.stat = h('div', { class: 'stat', id: 'stat' }); u.sub = h('div', { class: 'tiny muted' });
  u.head = h('div', { class: 'status' }, u.spin, h('div', { class: 'grow' }, u.stat, u.sub));
  u.bar = h('div', { class: 'bar', role: 'progressbar', 'aria-valuemin': 0, 'aria-valuemax': 100 }, h('i')); u.eta = h('div', { class: 'small muted', style: 'margin-top:8px' }); u.engine = h('div', { class: 'hidden', style: 'margin-top:12px' }); u.actions = h('div', { class: 'row', style: 'margin-top:14px;flex-wrap:wrap' }); u.err = h('div'); u.keep = h('div');
  u.engT = h('div', { class: 'small' }); u.engBar = h('i'); u.engNote = h('div', { class: 'tiny muted', style: 'margin-top:4px' }); u.engine.append(u.engT, h('div', { class: 'bar', style: 'margin-top:6px' }, u.engBar), u.engNote);
  u.lost = h('div');
  const top = h('div', { class: 'card' }, h('div', { class: 'bookhead' }, coverImg(book, 'md'), h('div', { class: 'grow' }, u.title, h('div', { class: 'small muted', text: (book.author ? book.author + ' · ' : '') + AB.voiceByKey(book.voice).label + (book.dlg && book.dlg.on ? ' + ' + AB.voiceByKey(book.dlg.voice).label + ' (diálogos)' : '') }), u.pillBox = h('div', { style: 'margin-top:6px' }, pill(book)))),
    h('div', { class: 'gap' }), u.head, u.bar, u.eta, u.engine, u.err, u.lost, u.actions, u.keep);
  u.list = h('div', { class: 'card', style: 'padding:6px 12px' });
  u.selBtn = h('button', { class: 'btn sec sm', id: 'selbtn', onclick: toggleSel }, 'Seleccionar'); u.selbar = h('div', { class: 'card hidden', id: 'selbar', style: 'margin-bottom:10px' });
  mount(h('a', { class: 'back', href: '#/biblioteca' }, ic('back'), 'Biblioteca'), top, h('div', { class: 'row', style: 'align-items:center;justify-content:space-between;margin-top:18px' }, h('h2', { text: 'Capítulos', style: 'margin:0' }), u.selBtn), h('div', { class: 'gap' }), u.selbar, u.list, h('div', { class: 'gap' }),
    h('button', { class: 'btn danger sm', id: 'delbook', onclick: () => deleteBook(A.ui.book) }, ic('trash'), 'Eliminar este libro entero'));
  renderBookHead(); renderRows();
}
function liveFraction(b) { const t = Q.totals(b); let part = t.done; if (A.live && A.live.bookId === b.id) part = Math.max(t.done, A.live.partial); return t.chars ? Math.min(1, part / t.chars) : 0; }
function renderBookHead() {
  const u = A.ui; if (!u.book || !u.stat) return; const b = u.book, s = statusOf(b), t = Q.totals(b), frac = liveFraction(b), pausing = s === 'run' && J.pausing();
  const cur = b.chapters.find(c => c.status === 'working') || b.chapters.find(c => c.status !== 'done');
  const curPos = cur ? Q.pos(b, cur) : b.chapters.length;
  u.pillBox && u.pillBox.replaceChildren(pill(b)); u.bar.firstChild.style.width = Math.round(frac * 100) + '%'; u.bar.classList.toggle('ok', s === 'done'); u.bar.setAttribute('aria-valuenow', Math.round(frac * 100));
  const ep = A.engineProg, engineBusy = s === 'run' && ep && ep.frac < 1 && !(A.live && A.live.bookId === b.id);
  let st = '';
  if (s === 'done') st = '¡Listo! ' + t.ready + ' capítulos · ' + U.fmtDur(t.dur) + ' · ' + U.fmtBytes(t.bytes);
  else if (pausing) st = engineBusy ? 'Pausando… cancelando la descarga (lo ya descargado se conserva)' : 'Pausando… guardando el punto de control';
  else if (s === 'run') st = engineBusy ? 'Preparando la voz…' : 'Generando el capítulo ' + curPos + ' de ' + b.chapters.length;
  else if (s === 'error') st = 'Se ha detenido';
  else if (s === 'queued') st = 'En la cola · n.º ' + J.pos(b.id) + ' de ' + J.ids.length + (J.paused ? ' (cola en pausa)' : '');
  else if (s === 'paused') st = 'En pausa' + (t.ready ? ' · ' + t.ready + ' de ' + b.chapters.length + ' capítulos' : '');
  else st = 'Listo para empezar';
  u.spin.classList.toggle('hidden', s !== 'run'); u.stat.textContent = st; u.sub.textContent = Math.round(frac * 100) + ' % · ' + t.ready + ' de ' + b.chapters.length + ' capítulos listos';
  let eta = ''; if (s === 'run' && !pausing && frac < 0.995 && A.live && A.live.cps > 0 && A.live.bookId === b.id && A.live.n >= 3) eta = 'Quedan unos ' + U.fmtDur((t.chars - A.live.partial) / A.live.cps) + ' (estimación)'; u.eta.textContent = eta; u.eta.classList.toggle('hidden', !eta);
  if (engineBusy) { u.engine.classList.remove('hidden'); u.engT.textContent = dlText(ep); u.engBar.style.width = Math.round(ep.frac * 100) + '%'; u.engNote.textContent = ep.mode === 'trozos' ? 'Descarga por trozos: si la pausas o se corta, continúa donde se quedó.' + (ep.resumed ? ' Se aprovechan ' + U.fmtBytes(ep.resumed) + ' ya descargados.' : '') : ''; } else u.engine.classList.add('hidden');
  const errTxt = s === 'error' || (b.error && s !== 'done' && s !== 'run') ? (b.error || 'Error desconocido.') : '';
  setIf(u.err, errTxt, () => errTxt ? [h('div', { class: 'notice bad', role: 'alert', style: 'margin-top:12px' }, h('div', null, h('div', { text: errTxt }), h('a', { href: '#/ajustes', class: 'small', text: 'Abrir diagnóstico en Ajustes' })))] : []);
  const lost = b.chapters.filter(c => c.status === 'done' && c.lost).map(c => c.n);
  setIf(u.lost, lost.join(',') + '|' + (s === 'run'), () => lost.length ? [h('div', { class: 'notice bad', id: 'lostnote', role: 'alert', style: 'margin-top:12px' }, h('div', null,
    h('div', { text: lost.length === 1 ? 'El audio de 1 capítulo está dañado: no se puede escuchar ni descargar.' : 'El audio de ' + lost.length + ' capítulos está dañado: no se puede escuchar ni descargar.' }),
    h('button', { class: 'btn sm', id: 'regenall', style: 'margin-top:8px', disabled: s === 'run', onclick: () => regenerate(b.id, lost) }, ic('retry'), lost.length === 1 ? 'Regenerar' : 'Regenerar los ' + lost.length)))] : []);
  const label = s === 'paused' || t.ready || b.chapters.some(c => c.ck) ? 'Reanudar' : 'Empezar', bk = () => A.ui.book || b;
  setIf(u.actions, [b.id, s, pausing, t.ready > 0, s === 'run' ? '' : label, s === 'queued' && J.driving && J.current ? 1 : 0, canPickDir() ? 1 : 0].join('|'), () => {
    const acts = [];
    if (s === 'run') acts.push(h('button', { class: 'btn', id: 'mainact', disabled: pausing, onclick: pauseBook }, ic('pause'), pausing ? 'Pausando…' : 'Pausar'));
    else if (s === 'queued') { acts.push(h('button', { class: 'btn', id: 'mainact', onclick: () => runBook(b.id) }, ic('play'), J.driving && J.current ? 'Pasar al siguiente' : 'Empezar ahora')); acts.push(h('button', { class: 'btn sec', id: 'unqueue', onclick: () => { J.remove(b.id); toast('Quitado de la cola.'); } }, 'Quitar de la cola')); }
    else if (s !== 'done') acts.push(h('button', { class: 'btn', id: 'mainact', onclick: () => runBook(b.id) }, ic('play'), label));
    if (t.ready) { acts.push(h('button', { class: 'btn' + (s === 'done' ? '' : ' sec'), id: 'listenbtn', onclick: () => playBook(bk()) }, ic('play'), 'Escuchar')); acts.push(h('button', { class: 'btn sec', id: 'zipbtn', onclick: () => downloadZip(bk()) }, ic('dl'), 'Descargar todo (.zip)')); acts.push(h('button', { class: 'btn sec', id: 'm4bbtn', onclick: () => exportM4b(bk()) }, ic('dl'), 'Exportar a M4B (Apple Books)')); acts.push(h('button', { class: 'btn sec', id: 'sharebtn', onclick: () => shareChapters(bk()) }, ic('share'), canPickDir() ? 'Guardar o compartir capítulos…' : 'Compartir capítulos (Archivos / iCloud)…')); }
    return acts;
  });
  setIf(u.keep, [s, pausing, J.has(b.id), J.ids.length, J.pos(b.id), J.paused].join('|'), () => {
    const qn = s !== 'done' && J.has(b.id) && J.ids.length > 1 ? [h('div', { class: 'notice', id: 'qnote', style: 'margin-top:12px' }, h('span', { text: s === 'run' ? 'Después seguirán ' + (J.ids.length - 1) + ' libro(s) de la cola.' : 'En la cola: n.º ' + J.pos(b.id) + ' de ' + J.ids.length + '. Se generará cuando terminen los anteriores.' }))] : [];
    return [...qn, ...(s === 'run' && !pausing ? [h('div', { class: 'notice', style: 'margin-top:12px' }, h('span', { html: 'Puedes bloquear el móvil: sigo trabajando' + (A.prefs.keepAwake ? ' (evito que se apague la pantalla)' : '') + '. <b>Pero no cierres la aplicación</b>: una web no puede trabajar cerrada. Si se interrumpe, al abrirla' + (A.prefs.autoResume ? ' continúa sola' : ' pulsa <b>Reanudar</b> y sigue') + ' desde donde se quedó.' }))] : [])];
  });
}
function rowFor(b, c) {
  const u = A.ui, live = c.status === 'working' && isRunning(b.id), s = c.status === 'working' && !live ? 'pending' : c.status, cls = 'crow ' + s + (c.lost && s === 'done' ? ' lost' : ''), acts = h('div', { class: 'acts' }), meta = h('div', { class: 'm' }), pos = Q.pos(b, c) || c.n, sel = !!u.selMode;
  if (s === 'done' && c.lost) { meta.textContent = 'Audio dañado · hay que volver a generarlo';
    if (!sel) acts.append(h('button', { class: 'ibtn', 'aria-label': 'Regenerar el capítulo ' + pos + ': ' + c.title, 'data-act': 'regen', onclick: () => regenerate(b.id, [c.n]) }, ic('retry')));
  } else if (s === 'done') { meta.textContent = U.fmtClock(c.dur) + ' · ' + U.fmtBytes(c.bytes) + (c.skipped ? ' · ' + c.skipped + ' fragmento(s) omitido(s)' : '');
    if (!sel) acts.append(h('button', { class: 'ibtn', 'aria-label': 'Reproducir ' + c.title, 'data-act': 'play', onclick: () => playChapter(b, c) }, ic('play')),
      h('button', { class: 'ibtn', 'aria-label': 'Descargar ' + c.title, 'data-act': 'dl', onclick: async () => { try { const f = await Q.chapterFile(b, c); await saveFile(f.blob, f.name, c.title); } catch (e) { if (e && e.lost) Q.markLost(b.id, [c.n]).then(refreshBook); toast('No se pudo preparar el archivo: ' + ((e && e.message) || e), 6000); } } }, ic('dl')));
  } else if (s === 'working') { meta.textContent = c.ck && c.ck.chunk ? 'En curso…' : 'Preparando…'; }   // solo si se está generando ahora mismo
  else if (s === 'error') { meta.textContent = c.error || 'Error'; if (!sel) acts.append(h('button', { class: 'ibtn', 'aria-label': 'Reintentar', onclick: () => runBook(b.id) }, ic('retry'))); }
  else meta.textContent = c.ck && c.ck.chunk ? 'A medias · se continúa donde se quedó' : '≈ ' + U.fmtDur(c.secs) + ' · pendiente';
  if (!sel && !live) acts.append(h('button', { class: 'ibtn', 'aria-label': 'Borrar el capítulo ' + pos + ': ' + c.title, 'data-act': 'chdel', onclick: () => chapterMenu(b.id, c.n) }, ic('trash')));
  const bar = h('div', { class: 'bar' + (s === 'working' ? '' : ' hidden') }, h('i'));
  const numEl = sel && !live ? h('div', { class: 'n' }, h('input', { type: 'checkbox', 'data-sel': c.n, checked: !!u.sel[c.n], 'aria-label': 'Marcar el capítulo ' + pos + ': ' + c.title, onchange: e => { u.sel[c.n] = e.target.checked; renderSelBar(); } })) : h('div', { class: 'n' }, s === 'done' ? ic('check') : String(pos));
  const el = h('div', { class: cls + (PL.ch && PL.book && PL.book.id === b.id && PL.ch.n === c.n ? ' playing' : ''), 'data-n': c.n }, numEl, h('div', { class: 't' }, h('b', { text: c.title }), meta, bar), acts);
  u.rows[c.n] = { el, bar, meta }; return el;
}
function renderRows() { const u = A.ui; if (!u.book) return; u.rows = {}; u.list.replaceChildren(...u.book.chapters.map(c => rowFor(u.book, c))); }

/* ---------- borrar capítulos sueltos ---------- */
function toggleSel() { const u = A.ui; if (!u || !u.book) return; u.selMode = !u.selMode; u.sel = {}; renderRows(); renderSelBar(); }
function renderSelBar() {
  const u = A.ui; if (!u || !u.selbar) return; u.selBtn.textContent = u.selMode ? 'Hecho' : 'Seleccionar'; u.selbar.classList.toggle('hidden', !u.selMode); if (!u.selMode) { u.selbar._k = null; return; }
  const b = u.book, ns = b.chapters.filter(c => u.sel[c.n]).map(c => c.n), withAudio = b.chapters.filter(c => u.sel[c.n] && (c.status === 'done' || c.ck)).length;
  const setAll = v => { b.chapters.forEach(c => { if (!(c.status === 'working' && isRunning(b.id))) u.sel[c.n] = v; }); renderRows(); renderSelBar(); };
  u.selbar.replaceChildren(h('div', { class: 'small', id: 'selcount', text: ns.length ? ns.length + (ns.length === 1 ? ' capítulo marcado' : ' capítulos marcados') : 'Marca los capítulos que quieras borrar.' }),
    h('div', { class: 'row', style: 'gap:8px;flex-wrap:wrap;margin-top:8px' },
      h('button', { class: 'btn sec sm', id: 'sel-all', onclick: () => setAll(true) }, 'Todos'), h('button', { class: 'btn sec sm', id: 'sel-none', onclick: () => setAll(false) }, 'Ninguno'),
      h('button', { class: 'btn sm', id: 'sel-audio', disabled: !withAudio, onclick: () => editChapters(b.id, ns, 'audio') }, ic('trash'), 'Borrar audio'),
      h('button', { class: 'btn danger sm', id: 'sel-remove', disabled: !ns.length, onclick: () => editChapters(b.id, ns, 'remove') }, 'Quitar del libro')),
    h('div', { class: 'tiny muted', style: 'margin-top:8px', text: '«Borrar audio» libera el espacio y deja el capítulo pendiente (se puede volver a generar). «Quitar del libro» lo elimina del todo, con su texto.' }));
}
async function chapterMenu(bookId, n) {
  if (isRunning(bookId)) { toast(J.pausing() ? 'Espera un momento: se está pausando.' : 'Pausa la generación antes de borrar capítulos.'); return; }
  const book = await S.getBook(bookId), c = book && book.chapters.find(x => x.n === n); if (!c) return; const pos = Q.pos(book, c), btns = [];
  const hasAudio = c.status === 'done' || !!c.ck;
  if (hasAudio) btns.push({ label: 'Borrar solo el audio', value: 'audio' });
  btns.push({ label: 'Quitar el capítulo del libro', value: 'remove', cls: 'danger' }, { label: 'Cancelar', value: null, cls: 'sec' });
  const msg = (c.status === 'done' ? U.fmtClock(c.dur) + ' · ' + U.fmtBytes(c.bytes) + '. ' : '') + (hasAudio ? '«Borrar solo el audio» libera el espacio y deja el capítulo pendiente: podrás volver a generarlo. ' : '') + '«Quitar el capítulo» lo elimina del libro, con su texto' + (hasAudio ? ' y su audio' : '') + '. El resto del libro no se toca.';
  const v = await sheet('Capítulo ' + pos + ': ' + c.title, msg, btns); if (v) await editChapters(bookId, [n], v, { confirmed: true });
}
/* mode 'audio': borra el audio (el capítulo vuelve a «pendiente») · mode 'remove': quita el capítulo del libro (texto y audio) */
async function editChapters(bookId, ns, mode, o) {
  o = o || {};
  if (isRunning(bookId)) { toast(J.pausing() ? 'Espera un momento: se está pausando.' : 'Pausa la generación antes de borrar capítulos.'); return false; }
  const book = await S.getBook(bookId); if (!book) return false;
  const sel = book.chapters.filter(c => ns.indexOf(c.n) >= 0); if (!sel.length) return false;
  if (mode === 'remove' && sel.length >= book.chapters.length) { return deleteBook(book); }   // se quitan todos: es borrar el libro
  const withAudio = sel.filter(c => c.status === 'done' || c.ck);
  if (mode === 'audio' && !withAudio.length) { toast('Esos capítulos todavía no tienen audio.'); return false; }
  const freed = sel.reduce((n, c) => n + (c.bytes || 0), 0), k = mode === 'audio' ? withAudio.length : sel.length, pl = k === 1 ? 'capítulo' : 'capítulos';
  if (!o.confirmed) {
    const msg = mode === 'audio' ? 'Se borra el audio de ' + k + ' ' + pl + (freed ? ' (' + U.fmtBytes(freed) + ')' : '') + '. Los textos se conservan: podrás volver a generarlos con «Reanudar».' : 'Se quitan ' + k + ' ' + pl + ' del libro, con su texto y su audio' + (freed ? ' (' + U.fmtBytes(freed) + ')' : '') + '. No se puede deshacer. Los demás capítulos no se tocan.';
    if (!(await confirmSheet(mode === 'audio' ? '¿Borrar el audio?' : '¿Quitar ' + (k === 1 ? 'el capítulo' : 'los capítulos') + '?', msg, mode === 'audio' ? 'Borrar audio' : 'Quitar del libro', true))) return false;
  }
  if (isRunning(bookId)) { toast('Pausa la generación antes de borrar capítulos.'); return false; }
  const target = mode === 'audio' ? withAudio : sel, ids = target.map(c => c.n);
  if (PL.book && PL.book.id === book.id && PL.ch && ids.indexOf(PL.ch.n) >= 0) closePlayer();
  for (const c of target) { await S.delAudio(book.id, c.n); await S.delParts(book.id, c.n); if (mode === 'remove') await S.delText(book.id, c.n); }
  if (mode === 'remove') book.chapters = book.chapters.filter(c => ids.indexOf(c.n) < 0);
  else target.forEach(c => { c.status = 'pending'; c.lost = false; c.ck = null; c.bytes = 0; c.dur = 0; c.crc = 0; c.skipped = 0; c.ext = ''; c.error = ''; });
  if (!book.chapters.some(c => c.status !== 'done')) book.status = 'done';
  else if (book.status === 'done' || (book.status === 'error' && !book.chapters.some(c => c.status === 'error'))) { book.status = 'idle'; book.error = ''; }
  await S.saveBook(book); if (book.status === 'done') J.remove(book.id);
  try { const pv = await loadPos(book); ids.forEach(n => { delete pv.t[n]; }); if (ids.indexOf(pv.last) >= 0) pv.last = 0; await S.setSetting(posKey(book), pv); } catch (e) { /* sin posición guardada */ }
  const u = A.ui; if (u && u.id === book.id) { u.book = book; u.sel = {}; u.selMode = false; renderRows(); renderSelBar(); renderBookHead(); }
  if (!o.quiet) toast(mode === 'audio' ? 'Audio borrado: ' + k + ' ' + pl + ' vuelven a «pendiente».' : (k === 1 ? 'Capítulo quitado del libro.' : k + ' capítulos quitados del libro.'), 4500);
  return true;
}
async function downloadZip(b) {
  const btn = $('#zipbtn'); const t = Q.totals(b);
  if (t.bytes > 300e6 && !(await confirmSheet('Archivo muy grande', 'El ZIP ocupará unos ' + U.fmtBytes(t.bytes) + '. En algunos móviles puede fallar por falta de memoria; si ocurre, descarga los capítulos uno a uno. ¿Continuar?', 'Continuar'))) return;
  if (btn) { btn.disabled = true; btn.lastChild.textContent = 'Preparando… 0 %'; }
  try { const z = await Q.zipBook(b, f => { if (btn) btn.lastChild.textContent = 'Preparando… ' + Math.round(f * 100) + ' %'; }); const name = U.safeName(b.title) + '.zip'; await saveFile(z, name, b.title); }
  catch (e) { if (e.lost && e.chapters) await Q.markLost(b.id, e.chapters).then(refreshBook); toast('No se pudo crear el ZIP: ' + e.message, 7000); }
  finally { renderBookHead(); }
}
/* ---------- guardar o compartir varios archivos: Archivos / iCloud Drive (hoja de compartir) o una carpeta ---------- */
const canPickDir = () => typeof root.showDirectoryPicker === 'function';
const SHARE_MAX_FILES = 10, SHARE_MAX_BYTES = 120e6;
function groupFiles(files) { const groups = []; let cur = [], bytes = 0; for (const f of files) { if (cur.length && (cur.length >= SHARE_MAX_FILES || bytes + f.blob.size > SHARE_MAX_BYTES)) { groups.push(cur); cur = []; bytes = 0; } cur.push(f); bytes += f.blob.size; } if (cur.length) groups.push(cur); return groups; }
const getSaveDir = async () => { try { return (await S.get('meta', 'dir:save')) || null; } catch (e) { return null; } };
const setSaveDir = async hd => { try { if (hd) await S.put('meta', 'dir:save', hd); else await S.del('meta', 'dir:save'); } catch (e) { /* no se pudo recordar la carpeta */ } };
async function dirPerm(hd, ask) { try { if (!hd) return false; const o = { mode: 'readwrite' }; if (hd.queryPermission && (await hd.queryPermission(o)) === 'granted') return true; if (ask && hd.requestPermission) return (await hd.requestPermission(o)) === 'granted'; } catch (e) { /* sin permiso */ } return false; }
async function writeToDir(dir, sub, files, progress) {
  const d = sub ? await dir.getDirectoryHandle(U.safeName(sub), { create: true }) : dir; let i = 0;
  for (const f of files) { const fh = await d.getFileHandle(f.name, { create: true }); const w = await fh.createWritable(); try { await w.write(f.blob); } finally { await w.close(); } if (progress) progress(++i / files.length); }
  return d.name || sub || '';
}
async function bookFiles(b, only) { const out = []; for (const c of b.chapters) { if (c.status !== 'done' || c.lost || (only && only.indexOf(c.n) < 0)) continue; const f = await Q.chapterFile(b, c); out.push({ name: f.name, blob: f.blob, n: c.n, title: c.title }); } return out; }
/* guardado automático al terminar un libro (solo navegadores con carpetas: Chrome/Edge/Android; no existe en iPhone) */
async function autoSaveBook(b) {
  if (!A.prefs.autoDir || !canPickDir()) return;
  const dir = await getSaveDir(); if (!dir) return;
  if (!(await dirPerm(dir, false))) { toast('«' + b.title + '» está listo. Para guardarlo en tu carpeta hay que dar permiso: abre el libro y pulsa «Guardar o compartir».', 8000); return; }
  try { const files = await bookFiles(b); const n = await writeToDir(dir, b.title, files); toast('Guardados ' + files.length + ' capítulos en «' + dir.name + '/' + n + '».', 7000); } catch (e) { toast('No se pudo guardar en la carpeta: ' + String((e && e.message) || e).slice(0, 140), 7000); }
}
async function shareChapters(b) {
  const done = b.chapters.filter(c => c.status === 'done' && !c.lost); if (!done.length) { toast('Todavía no hay capítulos terminados (o su audio está dañado).'); return; }
  const sel = {}; done.forEach(c => { sel[c.n] = true; }); { const old = $('.toast'); old && old.remove(); }
  const list = h('ul', { class: 'chlist smlist' }), out = h('div', { id: 'sm-out', style: 'margin-top:10px' }), stat = h('div', { class: 'small muted', id: 'sm-stat', style: 'margin:8px 0' });
  const chosen = () => done.filter(c => sel[c.n]); let prepared = null, busy = false;
  const upd = () => { const ch = chosen(); stat.textContent = ch.length + ' de ' + done.length + ' capítulos · ' + U.fmtBytes(ch.reduce((n, c) => n + (c.bytes || 0), 0)); if (!busy) { prepared = null; out.replaceChildren(...actions()); } };
  const renderList = () => list.replaceChildren(...done.map(c => h('li', { class: 'ch' }, h('input', { type: 'checkbox', checked: sel[c.n], 'aria-label': 'Incluir ' + c.title, onchange: e => { sel[c.n] = e.target.checked; upd(); } }), h('div', { class: 't' }, h('b', { text: c.title, style: 'font-size:15px' }), h('div', { class: 'm', text: U.fmtClock(c.dur) + ' · ' + U.fmtBytes(c.bytes) })))));
  const close = () => bg.remove();
  const progress = h('div', { class: 'bar hidden', style: 'margin:8px 0' }, h('i'));
  const setP = (f, t) => { progress.classList.remove('hidden'); progress.firstChild.style.width = Math.round(Math.max(0, Math.min(1, f)) * 100) + '%'; if (t) stat.textContent = t; };
  const prepare = async () => {   // lee los archivos de la base de datos: así el toque siguiente sí puede abrir «Compartir» en iOS
    busy = true; const ch = chosen(); const files = []; let i = 0;
    try { for (const c of ch) { const f = await Q.chapterFile(b, c); files.push({ name: f.name, blob: f.blob }); setP(++i / ch.length, 'Preparando ' + i + ' de ' + ch.length + '…'); await U.tick(); } }
    catch (e) { busy = false; if (e && e.lost) { const c = ch[files.length]; if (c) Q.markLost(b.id, [c.n]).then(refreshBook); } toast('No se pudo preparar: ' + ((e && e.message) || e), 6000); progress.classList.add('hidden'); upd(); return; }
    busy = false; progress.classList.add('hidden'); prepared = groupFiles(files); upd2();
  };
  const upd2 = () => { const ch = chosen(); stat.textContent = ch.length + ' capítulos listos · ' + U.fmtBytes(prepared.reduce((n, g) => n + g.reduce((m, f) => m + f.blob.size, 0), 0)); out.replaceChildren(...prepared.map((g, i) => shareBtn(g, i)), h('div', { class: 'tiny muted', style: 'margin-top:8px', text: isIOS() ? 'Se abrirá la hoja de compartir de iOS: elige «Guardar en Archivos» y después iCloud Drive o «En mi iPhone».' : 'Se abrirá la hoja de compartir del sistema.' })); };
  const shareBtn = (g, i) => {
    const mk = x => new File([x.blob], x.name, { type: x.blob.type || 'audio/mpeg' }), files = g.map(mk); let can = false; try { can = !!(root.navigator.canShare && root.navigator.share && root.navigator.canShare({ files })); } catch (e) { can = false; }
    const label = (prepared.length > 1 ? 'Parte ' + (i + 1) + ' de ' + prepared.length + ' · ' : '') + g.length + (g.length === 1 ? ' archivo' : ' archivos') + ' · ' + U.fmtBytes(g.reduce((n, f) => n + f.blob.size, 0));
    if (!can) return h('button', { class: 'btn sec', 'data-act': 'dlgroup', style: 'margin-top:8px', onclick: async e => { for (const x of g) { download(x.blob, x.name); await U.sleep(350); } e.currentTarget.textContent = '✓ Descargados · ' + label; } }, 'Descargar · ' + label);
    return h('button', { class: 'btn', 'data-act': 'sharegroup', id: 'sm-share-' + i, style: 'margin-top:8px', onclick: async e => { const el = e.currentTarget; try { await root.navigator.share({ files, title: b.title }); el.textContent = '✓ Compartido · ' + label; el.classList.add('sec'); } catch (x) { if (x && x.name !== 'AbortError') toast('No se pudo abrir «Compartir»: ' + ((x && x.message) || x), 6000); } } }, ic('share'), 'Compartir · ' + label);
  };
  const toFolder = async () => {
    let dir = null; try { dir = await root.showDirectoryPicker({ mode: 'readwrite', id: 'audiolibros' }); } catch (e) { if (e && e.name !== 'AbortError') toast('No se pudo abrir la carpeta: ' + ((e && e.message) || e), 6000); return; }
    await setSaveDir(dir); busy = true;
    try { const ch = chosen(); const files = []; let i = 0; for (const c of ch) { const f = await Q.chapterFile(b, c); files.push({ name: f.name, blob: f.blob }); } const n = await writeToDir(dir, b.title, files, f => setP(f, 'Guardando… ' + Math.round(f * 100) + ' %')); busy = false; toast('Guardados ' + files.length + ' capítulos en «' + dir.name + '/' + n + '».', 7000); close(); }
    catch (e) { busy = false; toast('No se pudo guardar: ' + String((e && e.message) || e).slice(0, 160), 7000); progress.classList.add('hidden'); upd(); }
  };
  const actions = () => {
    const a = [h('button', { class: 'btn', id: 'sm-prepare', disabled: !chosen().length, onclick: prepare }, ic('share'), canPickDir() ? 'Preparar para compartir (Archivos / iCloud)' : 'Preparar para compartir')];
    if (canPickDir()) a.push(h('button', { class: 'btn sec', id: 'sm-folder', style: 'margin-top:8px', disabled: !chosen().length, onclick: toFolder }, ic('dl'), 'Guardar en una carpeta…'));
    return a;
  };
  const allBtn = h('button', { class: 'btn sec sm', id: 'sm-all', onclick: () => { done.forEach(c => { sel[c.n] = true; }); renderList(); upd(); } }, 'Todos'), noneBtn = h('button', { class: 'btn sec sm', id: 'sm-none', onclick: () => { done.forEach(c => { sel[c.n] = false; }); renderList(); upd(); } }, 'Ninguno');
  const bg = h('div', { class: 'sheet-bg', id: 'sharesheet', onclick: e => { if (e.target === bg && !busy) close(); } }, h('div', { class: 'sheet tall', role: 'dialog', 'aria-modal': 'true', 'aria-label': 'Guardar o compartir capítulos' }, h('h3', { text: 'Guardar o compartir capítulos' }),
    h('p', { class: 'small', style: 'margin:0 0 8px', text: 'Elige qué capítulos quieres llevarte. Los archivos se envían a la app Archivos (iCloud Drive) o a otra app mediante la hoja de compartir del sistema.' }),
    h('div', { class: 'row', style: 'gap:8px' }, allBtn, noneBtn), h('div', { style: 'max-height:34vh;overflow:auto;margin-top:6px;border-top:1px solid var(--line)' }, list), stat, progress, out, h('div', { class: 'gap' }), h('button', { class: 'btn sec', id: 'sm-close', onclick: () => { if (!busy) close(); } }, 'Cerrar')));
  renderList(); upd(); doc.body.appendChild(bg);
}
/* ---------- exportar a M4B (un archivo con capítulos, para Apple Books) ---------- */
async function exportM4b(b) {
  const list = b.chapters.filter(c => c.status === 'done' && !c.lost); const t = Q.totals(b);
  if (!list.length) { toast('Todavía no hay capítulos terminados.'); return; }
  const kbps = b.wav ? 96 : (b.kbps || 64), rate = 22050;
  const sup = await AB.m4b.supported({ rate, kbps });
  if (!sup.ok) {
    const r = await sheet('Exportar a M4B', sup.reason, [{ label: 'Descargar ZIP de MP3', value: 'zip' }, { label: 'Cerrar', value: null, cls: 'sec' }]);
    if (r === 'zip') downloadZip(b); return;
  }
  const missing = b.chapters.length - list.length;
  const est = U.fmtBytes(AB.m4b.estimateBytes(t.dur, kbps));
  const msg = 'Se crea un único archivo «' + U.safeName(b.title) + '.m4b» con ' + list.length + ' capítulo(s) marcados (' + U.fmtDur(t.dur) + ', unos ' + est + '). Se recodifica a AAC en tu dispositivo: puede tardar varios minutos. Mantén esta pantalla abierta.'
    + (missing ? ' Faltan ' + missing + ' capítulo(s) por generar: el M4B solo incluirá los terminados.' : '');
  if (!(await confirmSheet('Exportar a M4B', msg, 'Crear M4B'))) return;
  const cancel = { aborted: false };
  const bar = h('div', { class: 'bar', style: 'margin:10px 0 6px' }, h('i')), txt = h('div', { class: 'small', id: 'm4bstat', text: 'Preparando…' });
  const cbtn = h('button', { class: 'btn sec', id: 'm4bcancel', onclick: () => { cancel.aborted = true; cbtn.disabled = true; txt.textContent = 'Cancelando…'; } }, 'Cancelar');
  const bg = h('div', { class: 'sheet-bg', id: 'm4bsheet' }, h('div', { class: 'sheet', role: 'dialog', 'aria-modal': 'true', 'aria-label': 'Creando M4B' }, h('h3', { text: 'Creando el M4B' }), txt, bar, h('div', { class: 'gap' }), h('div', { class: 'btns' }, cbtn)));
  { const old = $('.toast'); old && old.remove(); } doc.body.appendChild(bg);
  const btn = $('#m4bbtn'); if (btn) btn.disabled = true; A.exporting = true; KA.start();
  let res = null, err = null;
  try {
    res = await AB.m4b.build({
      title: b.title, author: b.author, album: b.title, year: String(new Date().getFullYear()), genre: 'Audiobook', comment: 'Creado con Audiolibros', kbps, rate, cancel,
      cover: b.cover && b.cover.bytes ? { bytes: b.cover.bytes, mime: b.cover.mime || 'image/jpeg' } : null,
      chapters: list.map(c => ({ title: c.title, ext: c.ext || 'mp3', dur: c.dur, blob: () => Q.readChapter(b, c) })),
      progress: (f, tx) => { bar.firstChild.style.width = Math.round(Math.max(0, Math.min(1, f)) * 100) + '%'; txt.textContent = Math.round(f * 100) + ' % · ' + tx; }
    });
  } catch (e) { err = e; }
  bg.remove(); if (btn) btn.disabled = false; A.exporting = false; if (!J.driving) KA.stop();
  if (err) { if (err.message === 'CANCELADO') toast('Exportación cancelada.'); else { const r = await sheet('No se pudo crear el M4B', err.message || String(err), [{ label: 'Descargar ZIP de MP3', value: 'zip' }, { label: 'Cerrar', value: null, cls: 'sec' }]); if (r === 'zip') downloadZip(b); } return; }
  await saveFile(res.blob, res.name, b.title);
}
async function deleteBook(b, o) {
  o = o || {};
  if (A.runner && A.runner.running && A.runner.bookId === b.id) { toast('Pausa la generación antes de eliminar el libro.'); return false; }
  const t = Q.totals(b);
  if (!(await confirmSheet('¿Eliminar «' + b.title + '»?', 'Se borran los ' + t.ready + ' capítulo(s) en MP3 de este libro guardados en el dispositivo. Los demás libros no se tocan, ni los archivos que ya hayas descargado.', 'Eliminar este libro', true))) return false;
  if (PL.book && PL.book.id === b.id) closePlayer();
  J.remove(b.id); await S.deleteBook(b.id); try { await S.del('meta', 's:pos:' + b.id); } catch (e) { /* sin posición guardada */ }
  if (A._cu && A._cu[b.id]) { try { URL.revokeObjectURL(A._cu[b.id]); } catch (e) { /* nada */ } delete A._cu[b.id]; }
  toast('Libro eliminado.'); if (!o.stay) root.location.hash = '#/biblioteca'; return true;
}

/* eventos de la cola */
let lastPaint = 0, lastEng = 0;
function onRunner(e) {
  const u = A.ui;
  if (e.type === 'engine') { A.engineProg = e; const now = performance.now(); if (e.frac < 1 && now - lastEng < 150) return; lastEng = now; if (u.book) renderBookHead(); return; }
  if (e.type === 'state') { if (u.book && u.id === e.book.id) { u.book = e.book; renderBookHead(); } if (parseRoute().name === 'biblioteca') viewLibrary(); return; }
  if (e.type === 'chapter') { if (u.book && u.id === e.book.id) { u.book = e.book; const old = u.rows[e.ch.n]; const nu = rowFor(e.book, e.ch); if (old && old.el.parentNode) old.el.replaceWith(nu); renderBookHead(); } return; }
  if (e.type === 'progress') {
    A.live = { bookId: e.book.id, partial: e.partial, cps: e.cps, n: (A.live && A.live.bookId === e.book.id ? A.live.n : 0) + 1, chapter: e.ch.n };
    const now = performance.now(); if (now - lastPaint < 250) return; lastPaint = now;
    if (u.book && u.id === e.book.id) { const r = u.rows[e.ch.n]; if (r) { r.bar.classList.remove('hidden'); r.bar.firstChild.style.width = Math.round(e.frac * 100) + '%'; r.meta.textContent = 'Generando… ' + Math.round(e.frac * 100) + ' % · ' + U.fmtClock(e.audioSecs) + ' de audio'; } u.book = e.book; renderBookHead(); }
    { const q = doc.querySelector('[data-qsub="' + e.book.id + '"]'); if (q) q.textContent = 'Generando · ' + Math.round(liveFraction(e.book) * 100) + ' %'; }
    doc.title = Math.round(liveFraction(e.book) * 100) + ' % · Audiolibros'; return;
  }
  if (e.type === 'warn') { toast(String(e.message).slice(0, 200), 7000); return; }
  if (e.type === 'done') { autoSaveBook(e.book); notifyEnd(e.book, true); toast('¡Audiolibro terminado! Ya puedes descargarlo.', 5000); doc.title = 'Audiolibros'; if (u.book && u.id === e.book.id) { u.book = e.book; renderBookHead(); } return; }
  if (e.type === 'error') { notifyEnd(e.book || { title: 'Audiolibro' }, false, e.message); toast('Se detuvo: ' + String(e.message).slice(0, 140), 7000); if (u.book) S.getBook(u.id).then(b => { if (b) { u.book = b; renderBookHead(); } }); }
}

/* ---------- LOTE: varios libros o una carpeta a la vez ---------- */
const BOOK_EXT = /\.(epub|pdf|mobi|azw3?|prc|txt)$/i;
const KBPS = [[48, 'Compacta'], [64, 'Estándar'], [96, 'Alta']];
const LANG_NAME = { es: 'Español', en: 'English' };
const relName = f => f.webkitRelativePath || f.name;
/* archivos y carpetas soltados (las entradas hay que pedirlas en el propio evento, antes de cualquier await) */
function dropEntries(dt) { const ents = []; try { Array.from(dt.items || []).forEach(it => { ents.push(it && it.webkitGetAsEntry ? it.webkitGetAsEntry() : null); }); } catch (e) { /* sin entradas */ } return { ents, files: Array.from(dt.files || []) }; }
async function collectDrop(d) {
  const out = [];
  const walk = async (entry, depth) => {
    if (!entry || depth > 8) return;
    if (entry.isFile) { await new Promise(res => entry.file(f => { try { Object.defineProperty(f, 'webkitRelativePath', { value: (entry.fullPath || f.name).replace(/^\//, '') }); } catch (e) { /* nada */ } out.push(f); res(); }, () => res())); }
    else if (entry.isDirectory) { const rd = entry.createReader(); for (;;) { const list = await new Promise(res => rd.readEntries(res, () => res([]))); if (!list.length) break; for (const e of list) await walk(e, depth + 1); } }
  };
  if (d.ents.some(Boolean)) { for (const e of d.ents) await walk(e, 0); } else out.push(...d.files);
  return out;
}
function newBatch() { return { items: [], skipped: 0, parsing: false, committing: false, lib: null, o: { gender: A.prefs.gender || 'F', voice: {}, speed: A.prefs.speed || 1, kbps: A.prefs.kbps || 64, announce: A.prefs.announce !== false, expr: A.prefs.expr == null ? 1 : A.prefs.expr, dlg: !!A.prefs.dlg } }; }
function startBatch(files) {
  files = Array.from(files || []); const pending = !!(A.batch && A.batch.items.length);
  if (files.length === 1 && !pending) { openFile(files[0]); return; }
  const okf = files.filter(f => BOOK_EXT.test(f.name) && !/^\./.test(f.name) && !/__MACOSX/.test(relName(f)));
  if (!okf.length) { viewHome('No he encontrado libros compatibles (PDF, EPUB, MOBI, AZW3 o TXT) en la selección.'); return; }
  if (okf.length === 1 && !pending) { openFile(okf[0]); return; }
  const b = A.batch || (A.batch = newBatch());
  okf.sort((x, y) => relName(x).localeCompare(relName(y), 'es', { numeric: true, sensitivity: 'base' }));
  let dup = 0; okf.forEach(f => { if (b.items.some(i => i.name === f.name && i.size === f.size)) { dup++; return; } b.items.push({ uid: U.uid(), file: f, name: f.name, size: f.size, state: 'wait', msg: '', d: null, on: true, pct: 0, chars: 0, nch: 0, dup: false }); });
  b.skipped += files.length - okf.length; b.repeated = (b.repeated || 0) + dup;
  if (parseRoute().name === 'lote') viewBatch(); else root.location.hash = '#/lote';
  batchParse();
}
async function batchParse() {
  const b = A.batch; if (!b || b.parsing) return; b.parsing = true;
  try {
    if (!b.lib) b.lib = await S.listBooks().catch(() => []);
    for (;;) {
      const it = b.items.find(i => i.state === 'wait'); if (!it) break;
      it.state = 'parsing'; it.pct = 0; paintBatchRow(it);
      try {
        const book = await B.open(it.file, { progress: (d, t) => { it.pct = t ? d / t : 0; paintBatchRow(it, true); } });
        let cover = book.cover ? await normalizeCover(book.cover) : null; if (!cover) cover = await makeCover(book.meta.title, book.meta.author); if (!cover) cover = await appIconCover(); book.cover = cover;
        it.d = newDraft(book); it.state = 'ready'; batchStats(it);
        const t0 = String(book.meta.title || '').trim().toLowerCase();
        it.dup = !!t0 && (b.lib.some(x => String(x.title || '').trim().toLowerCase() === t0) || b.items.some(x => x !== it && x.state === 'ready' && x.on && String(x.d.o.title || '').trim().toLowerCase() === t0));
        if (it.dup) it.on = false;
      } catch (e) {
        if (e && e.code === 'SCANNED') { it.state = 'ocr'; it.msg = 'PDF escaneado (solo imágenes): ábrelo solo para reconocer el texto con OCR.'; }
        else { it.state = 'bad'; it.msg = String((e && e.message) || 'No se pudo leer el archivo.').slice(0, 200); }
        it.on = false;
      }
      paintBatchRow(it); paintBatchOpts(); paintBatchSummary(); await U.tick();
    }
  } finally { b.parsing = false; paintBatchSummary(); }
}
function batchStats(it) { const d = it.d, sel = d.book.chapters.filter(c => d.sel[c.id]); it.nch = sel.length; it.chars = sel.reduce((n, c) => n + c.chars, 0); }
const batchVoiceKey = (b, lang) => b.o.voice[lang] || AB.voiceFor(lang, b.o.gender).key;
function batchApply(b, it) {
  const o = it.d.o; o.speed = b.o.speed; o.kbps = b.o.kbps; o.announce = b.o.announce; o.expr = b.o.expr; o.gender = b.o.gender;
  o.voice = batchVoiceKey(b, o.lang); o.dlg = { on: !!b.o.dlg, voice: null, manual: false }; fixDlg(o);
}
function batchRow(it) {
  const b = A.batch, d = it.d; let body, lead = [];
  const check = h('input', { type: 'checkbox', checked: it.on && it.state === 'ready', disabled: it.state !== 'ready', 'aria-label': 'Incluir ' + it.name, onchange: e => { it.on = e.target.checked; paintBatchRow(it); paintBatchSummary(); } });
  const rm = h('button', { class: 'ibtn plain', 'data-act': 'rm', 'aria-label': 'Quitar ' + it.name, onclick: () => { if (it.cu) { try { URL.revokeObjectURL(it.cu); } catch (e) { /* nada */ } } b.items = b.items.filter(x => x !== it); renderBatchList(); paintBatchOpts(); paintBatchSummary(); } }, '✕');
  if (it.state === 'wait') body = [h('b', { text: it.name }), h('div', { class: 'm', text: 'En espera…' })];
  else if (it.state === 'parsing') body = [h('b', { text: it.name }), h('div', { class: 'm', text: 'Leyendo y detectando capítulos…' }), h('div', { class: 'bar', style: 'margin-top:6px' }, h('i', { style: 'width:' + Math.round((it.pct || 0) * 100) + '%' }))];
  else if (it.state === 'ready') {
    const c = d.book.cover; if (c && c.bytes && !it.cu) it.cu = URL.createObjectURL(new Blob([c.bytes], { type: c.mime || 'image/jpeg' }));
    lead = [h('img', { class: 'cover xs' + (it.cu ? '' : ' ico'), src: it.cu || ICON_SRC, alt: '' })];
    body = [h('input', { class: 'btitle', value: d.o.title, 'aria-label': 'Título de ' + it.name, onchange: e => { d.o.title = e.target.value; } }),
      h('div', { class: 'm', text: (d.o.author ? d.o.author + ' · ' : '') + (LANG_NAME[d.o.lang] || d.o.lang) + ' · ' + it.nch + (it.nch === 1 ? ' capítulo' : ' capítulos') + ' · ≈ ' + U.fmtDur(T.estimateSeconds(it.chars, b.o.speed)) }),
      it.dup ? h('div', { class: 'm warnt', text: 'Ya hay un libro con este título: está sin marcar.' }) : null, (d.book.warnings || []).length ? h('div', { class: 'm warnt', text: d.book.warnings[0] }) : null];
  } else body = [h('b', { text: it.name }), h('div', { class: 'm badt', text: it.msg }), it.state === 'ocr' ? h('button', { class: 'btn sec sm', 'data-act': 'ocr', style: 'margin-top:6px', onclick: () => openFile(it.file) }, 'Abrir solo (OCR)') : null];
  return h('li', { class: 'ch brow ' + it.state + (it.on || it.state !== 'ready' ? '' : ' off'), 'data-uid': it.uid }, check, ...lead, h('div', { class: 't' }, ...body.filter(Boolean)), rm);
}
function renderBatchList() { const u = A.ui; if (!u.blist || parseRoute().name !== 'lote') return; u.blist.replaceChildren(...A.batch.items.map(batchRow)); }
function paintBatchRow(it, light) {
  const u = A.ui; if (!u.blist || parseRoute().name !== 'lote') return; const el = u.blist.querySelector('[data-uid="' + it.uid + '"]');
  if (light && el) { const i = el.querySelector('.bar i'); if (i) i.style.width = Math.round((it.pct || 0) * 100) + '%'; return; }
  const nu = batchRow(it); if (el) el.replaceWith(nu); else u.blist.appendChild(nu);
}
function batchTotals() {
  const b = A.batch, sel = b.items.filter(i => i.state === 'ready' && i.on);
  return { n: sel.length, ch: sel.reduce((n, i) => n + i.nch, 0), secs: sel.reduce((n, i) => n + T.estimateSeconds(i.chars, b.o.speed), 0), wait: b.items.filter(i => i.state === 'wait' || i.state === 'parsing').length, bad: b.items.filter(i => i.state === 'bad' || i.state === 'ocr').length, total: b.items.length };
}
function paintBatchSummary() {
  const u = A.ui; if (!u.bsum || parseRoute().name !== 'lote' || !A.batch) return; const t = batchTotals();
  u.bsum.textContent = t.wait ? 'Leyendo ' + (t.total - t.wait + 1 > t.total ? t.total : t.total - t.wait + 1) + ' de ' + t.total + '…' : (t.n ? t.n + (t.n === 1 ? ' libro' : ' libros') + ' · ' + t.ch + ' capítulos · ≈ ' + U.fmtDur(t.secs) + ' de audio' : 'Ningún libro marcado');
  if (u.bgo) { u.bgo.disabled = !t.n || A.batch.committing; u.bgo.textContent = t.n ? 'Añadir ' + t.n + (t.n === 1 ? ' libro' : ' libros') + ' a la cola' : 'Añadir a la cola'; }
  if (u.bhead) u.bhead.textContent = t.total + (t.total === 1 ? ' archivo' : ' archivos') + (t.bad ? ' · ' + t.bad + ' sin poder usar' : '') + ((A.batch.skipped || A.batch.repeated) ? ' · ' + ((A.batch.skipped || 0) + (A.batch.repeated || 0)) + ' omitidos (no son libros o están repetidos)' : '');
}
function paintBatchOpts() {
  const u = A.ui; if (!u.bopts || parseRoute().name !== 'lote' || !A.batch) return; const b = A.batch, o = b.o;
  const langs = ['es', 'en'].filter(l => b.items.some(i => i.state === 'ready' && i.d.o.lang === l));
  const gseg = h('div', { class: 'seg', role: 'group', 'aria-label': 'Voz', id: 'bgender' }, [['F', 'Femenina'], ['M', 'Masculina']].map(g => h('button', { 'data-g': g[0], 'aria-pressed': o.gender === g[0], onclick: () => { o.gender = g[0]; A.prefs.gender = g[0]; o.voice = {}; savePrefs(); paintBatchOpts(); } }, g[1])));
  const sel = l => {
    const cur = batchVoiceKey(b, l), s = h('select', { id: 'bvoice-' + l, 'aria-label': 'Voz para libros en ' + (LANG_NAME[l] || l), onchange: e => { o.voice[l] = e.target.value; paintBatchOpts(); } }, AB.VOICES.filter(v => v.lang === l).map(v => h('option', { value: v.key, selected: v.key === cur }, v.label + (v.community ? ' · comunidad' : '') + (v.heavy ? ' · pesada' : ''))));
    return h('div', { class: 'row', style: 'align-items:center;gap:8px;margin-top:8px' }, h('span', { class: 'small', style: 'min-width:74px', text: LANG_NAME[l] }), s, h('button', { class: 'btn sec sm', 'data-act': 'sample', 'aria-label': 'Escuchar muestra de la voz en ' + LANG_NAME[l], onclick: e => playSample(AB.voiceByKey(batchVoiceKey(b, l)), e.currentTarget) }, '▶'));
  };
  const speedLbl = h('span', { id: 'bspeedlbl', text: num(o.speed, 2) + '×' });
  const speed = h('input', { type: 'range', id: 'bspeed', min: 0.8, max: 1.25, step: 0.05, value: o.speed, 'aria-label': 'Velocidad de lectura', oninput: e => { o.speed = +e.target.value; speedLbl.textContent = num(o.speed, 2) + '×'; A.prefs.speed = o.speed; renderBatchList(); paintBatchSummary(); }, onchange: savePrefs });
  const qseg = h('div', { class: 'seg', role: 'group', 'aria-label': 'Calidad del MP3', id: 'bq' }, KBPS.map(q => h('button', { 'data-k': q[0], 'aria-pressed': o.kbps === q[0], onclick: () => { o.kbps = q[0]; A.prefs.kbps = q[0]; savePrefs(); [...qseg.children].forEach(x => x.setAttribute('aria-pressed', +x.dataset.k === o.kbps)); } }, q[1])));
  const sw = (id, label, sub, key, pref) => h('label', { class: 'switch' }, h('div', { class: 'grow' }, h('div', { text: label }), h('div', { class: 'tiny muted', text: sub })), h('input', { type: 'checkbox', id, checked: !!o[key], onchange: e => { o[key] = e.target.checked; A.prefs[pref] = o[key]; savePrefs(); } }));
  u.bopts.replaceChildren(h('div', { class: 'small', style: 'font-weight:600;margin-bottom:6px', text: 'Voz para todos' }), gseg, ...langs.map(sel), h('div', { class: 'gap' }),
    h('div', { class: 'sliderhead' }, h('span', { text: 'Velocidad de lectura' }), speedLbl), speed, h('div', { class: 'gap' }), h('div', { class: 'small', style: 'font-weight:600;margin-bottom:6px', text: 'Calidad del MP3' }), qseg, h('div', { class: 'gap' }),
    sw('bannounce', 'Decir el título de cada capítulo', 'Al empezar cada archivo, la voz lee su título.', 'announce', 'announce'), sw('bdlg', 'Voz distinta para los diálogos', 'Solo se aplica a libros con diálogos (raya — o comillas).', 'dlg', 'dlg'),
    h('div', { class: 'tiny muted', style: 'margin-top:10px', text: 'Los capítulos preliminares (portada, índice, créditos) se omiten. Para elegir capítulos, pronunciación o voces por libro, ábrelo solo.' }));
}
function viewBatch() {
  const b = A.batch; if (!b || !b.items.length) { root.location.replace('#/nuevo'); return; }
  const u = A.ui; u.blist = h('ul', { class: 'chlist', id: 'blist' }); u.bsum = h('div', { class: 'sum', id: 'bsum' }); u.bhead = h('div', { class: 'tiny muted grow', id: 'bhead' }); u.bopts = h('div', { class: 'card', id: 'bopts' });
  u.bgo = h('button', { class: 'btn big', id: 'bgo', onclick: enqueueBatch }, 'Añadir a la cola');
  const more = h('input', { type: 'file', multiple: true, class: 'sr', id: 'bmore', 'aria-label': 'Añadir más libros', onchange: e => { const f = Array.from(e.target.files || []); e.target.value = ''; if (f.length) startBatch(f); } });
  mount(h('a', { class: 'back', href: '#/nuevo', 'aria-label': 'Volver' }, ic('back'), 'Volver'), h('div', { class: 'top' }, h('div', null, h('h1', { text: 'Varios libros' }), h('p', { text: 'Se leerán y se añadirán a la cola uno tras otro.' }))),
    h('div', { class: 'row', style: 'margin:0 4px 8px;align-items:center' }, u.bhead, h('button', { class: 'btn sec sm', id: 'baddmore', onclick: () => more.click() }, 'Añadir más'), more, h('button', { class: 'btn sec sm', id: 'bclear', onclick: () => { A.batch = null; root.location.hash = '#/nuevo'; } }, 'Vaciar')),
    h('div', { class: 'card', style: 'padding:6px 12px' }, u.blist), h('h2', { text: 'Ajustes para todos' }), u.bopts, h('div', { class: 'pad-sticky' }), h('div', { class: 'sticky' }, h('div', { class: 'in' }, u.bsum, u.bgo)));
  renderBatchList(); paintBatchOpts(); paintBatchSummary();
  if (b.items.some(i => i.state === 'wait')) batchParse();
}
async function enqueueBatch() {
  const b = A.batch; if (!b || b.committing) return; if (b.parsing) { toast('Espera a que termine de leerse la selección.'); return; }
  const sel = b.items.filter(i => i.state === 'ready' && i.on); if (!sel.length) { toast('Marca al menos un libro.'); return; }
  sel.forEach(i => batchApply(b, i));
  const need = {}, heavy = {}; let anyDlg = 0;
  for (const i of sel) {
    const d = i.d, plan = makePlan(d); if (!plan.length) continue;
    const useDlg = !!d.o.dlg.on && T.dialogueStats(plan.map(c => c.text || ''), d.o.lang).lines > 0; if (useDlg) anyDlg++;
    for (const v of [AB.voiceByKey(d.o.voice)].concat(useDlg ? [AB.voiceByKey(d.o.dlg.voice)] : [])) { if (v.heavy) heavy[v.model] = v; if (!(await voiceDownloaded(v))) need[v.model] = v; }
  }
  const nv = Object.values(need), hv = Object.values(heavy), t = batchTotals();
  const msg = 'Se añaden ' + t.n + ' libro(s) (' + t.ch + ' capítulos, ≈ ' + U.fmtDur(t.secs) + ' de audio) a la cola y se generan uno tras otro.' + (nv.length ? ' Hay que descargar una sola vez: ' + nv.map(v => '«' + v.label + '» (' + U.fmtBytes(sizeOf(v)) + ')').join(', ') + '. Conviene usar Wi‑Fi.' : '') + (hv.length ? ' ' + hv.map(v => '«' + v.label + '»').join(' y ') + ' es una voz muy pesada: si el iPhone se queda sin memoria, elige otra.' : '') + ' Mantén la aplicación abierta.';
  if (!(await confirmSheet('Añadir a la cola', msg, 'Añadir'))) return;
  b.committing = true; disposeSample(); const go = A.ui.bgo; let n = 0; const made = [];
  try {
    for (const i of sel) { if (go) go.textContent = 'Preparando ' + (++n) + ' de ' + sel.length + '…'; const rec = await commitDraft(i.d); if (rec) { made.push(rec.id); i.state = 'done'; } await U.tick(); }
  } catch (e) { b.committing = false; toast('No se pudo preparar la cola: ' + ((e && e.message) || e), 7000); paintBatchSummary(); return; }
  S.persist(); made.forEach(id => J.add(id, { resume: false }));
  b.items.forEach(i => { if (i.cu) { try { URL.revokeObjectURL(i.cu); } catch (e) { /* nada */ } } }); A.batch = null; A.live = null; A.engineProg = null;
  root.location.hash = '#/biblioteca'; toast(made.length + ' libro(s) añadidos a la cola.', 5000); J.resume();
}

/* ---------- BIBLIOTECA ---------- */
function queueCard(books) {
  if (!J.ids.length) return null;
  const by = {}; books.forEach(b => { by[b.id] = b; });
  const rows = J.ids.map((id, i) => {
    const b = by[id]; if (!b) return null; const cur = J.current === id, t = Q.totals(b);
    const sub = cur ? (A.engineProg && A.engineProg.frac < 1 && !(A.live && A.live.bookId === id) ? 'Preparando la voz…' : 'Generando · ' + Math.round(liveFraction(b) * 100) + ' %') : (t.ready ? t.ready + ' de ' + b.chapters.length + ' capítulos ya listos' : b.chapters.length + ' capítulos');
    return h('div', { class: 'qrow' + (cur ? ' cur' : ''), 'data-id': id }, h('span', { class: 'qn', text: String(i + 1) }),
      h('button', { class: 'grow t qt', onclick: () => { root.location.hash = '#/libro/' + id; } }, h('b', { text: b.title }), h('div', { class: 'small muted', 'data-qsub': id, text: sub })),
      h('div', { class: 'acts' }, cur ? h('span', { class: 'pill run', text: 'Ahora' }) : [
        h('button', { class: 'ibtn', 'data-act': 'up', 'aria-label': 'Subir «' + b.title + '» en la cola', onclick: () => J.move(id, -1) }, '↑'),
        h('button', { class: 'ibtn', 'data-act': 'down', 'aria-label': 'Bajar «' + b.title + '» en la cola', onclick: () => J.move(id, 1) }, '↓'),
        h('button', { class: 'ibtn', 'data-act': 'rm', 'aria-label': 'Quitar «' + b.title + '» de la cola', onclick: () => J.remove(id) }, '✕')]));
  }).filter(Boolean);
  if (!rows.length) return null;
  const run = J.driving && J.current;
  return h('div', { class: 'card qcard', id: 'qcard' }, h('div', { class: 'row', style: 'align-items:center;margin-bottom:6px' }, h('div', { class: 'grow' }, h('b', { text: 'Cola de generación' }), h('div', { class: 'small muted', text: rows.length + (rows.length === 1 ? ' libro' : ' libros') + (J.pausing() ? ' · pausando…' : J.paused ? ' · en pausa' : run ? ' · uno tras otro, solo' : '') })),
    run ? h('button', { class: 'btn sec sm', id: 'qpause', disabled: J.pausing(), onclick: () => J.pause() }, ic('pause'), J.pausing() ? 'Pausando…' : 'Pausar') : h('button', { class: 'btn sm', id: 'qresume', onclick: () => J.resume() }, ic('play'), J.paused ? 'Reanudar cola' : 'Empezar')), rows);
}
async function viewLibrary() {
  const books = await S.listBooks();
  if (parseRoute().name !== 'biblioteca') return;
  const nodes = [h('div', { class: 'top' }, h('div', null, h('h1', { text: 'Biblioteca' }), h('p', { text: books.length ? books.length + (books.length === 1 ? ' libro' : ' libros') + ' en este dispositivo' : 'Aquí aparecerán tus audiolibros' })))];
  const qcard = queueCard(books); if (qcard) nodes.push(qcard);
  if (!books.length) nodes.push(h('div', { class: 'card empty' }, h('div', { class: 'ic' }, ic('lib')), h('b', { text: 'Todavía no hay audiolibros' }), h('p', { text: 'Convierte tu primer libro y lo tendrás aquí, listo para escuchar o descargar.' }), h('button', { class: 'btn', onclick: () => { root.location.hash = '#/nuevo'; } }, 'Elegir un libro')));
  books.forEach(b => { const t = Q.totals(b); nodes.push(h('div', { class: 'libwrap', 'data-book': b.id }, h('button', { class: 'card lib', 'data-id': b.id, style: 'display:flex', onclick: () => { root.location.hash = '#/libro/' + b.id; } }, coverImg(b, 'sm'), h('div', { class: 'grow t' }, h('b', { text: b.title }), h('div', { class: 'small muted', text: (b.author ? b.author + ' · ' : '') + t.ready + ' de ' + b.chapters.length + ' capítulos' + (t.dur ? ' · ' + U.fmtDur(t.dur) : '') }), h('div', { style: 'margin-top:6px' }, pill(b), b.status === 'running' && !(A.runner && A.runner.running) ? h('span', { class: 'tiny muted', text: '  interrumpido' }) : null))), h('button', { class: 'ibtn trashb', 'data-act': 'del', 'aria-label': 'Eliminar «' + b.title + '»', onclick: async () => { if (await deleteBook(b, { stay: true })) viewLibrary(); } }, ic('trash')))); });
  mount(nodes);
}

/* ---------- Kokoro (experimental): ajustes y prueba en el propio dispositivo ---------- */
const K_TXT = { es: 'El perro de Juan jugaba junto al río, y la lluvia llegó cerca de las cinco y cuarto. «¿Has visto mi paraguas?», preguntó Rosa con calma.', en: 'The quick brown fox jumps over the lazy dog, and then it quietly walks home through the rain. "Have you seen my umbrella?" asked Rosa.' };
function pcmStats(p) { let pk = 0, sq = 0, nan = 0; for (let i = 0; i < p.length; i++) { const a = p[i]; if (a !== a) { nan++; continue; } const m = Math.abs(a); if (m > pk) pk = m; sq += a * a; } return { n: p.length, peak: pk, rms: Math.sqrt(sq / Math.max(1, p.length - nan)), nan }; }
async function kokoroDiag(out) {
  const rep = [], status = h('div', { class: 'small muted', id: 'kstat', 'aria-live': 'polite' }), cases = h('div', { id: 'kcases' });
  out.replaceChildren(status, cases);
  const vEs = AB.voiceByKey('es-K1'), vEn = AB.voiceByKey('en-K1'), mode0 = AB.CFG.kokoroMode; let eng = null, verdict = 'ok';
  const nav = root.navigator;
  rep.push('Audiolibros ' + AB.CFG.version + ' · prueba de Kokoro · ' + new Date().toLocaleString('es-ES'));
  rep.push('Dispositivo: ' + nav.userAgent);
  rep.push('Memoria (aprox.): ' + (nav.deviceMemory ? nav.deviceMemory + ' GB' : 'sin dato') + ' · hilos: ' + (nav.hardwareConcurrency || 'sin dato'));
  try {
    const t0 = performance.now();
    eng = await AB.loadEngine(vEs, p => { status.textContent = p.got && p.total ? dlText(p) : (p.stage || '…') + ' ' + Math.round((p.frac || 0) * 100) + ' %'; }, { demo: DEMO });
    const dd = AB.assets.last; if (dd && dd.url && /model_quantized/.test(dd.url)) rep.push('Descarga del modelo: ' + dd.mode + (dd.trozos ? ' · ' + dd.trozos + ' trozos de ' + dd.trozoMB + ' MB (' + dd.reutilizados + ' reutilizados)' : '') + (dd.reintentos ? ' · ' + dd.reintentos + ' reintentos' : '') + (dd.fin && dd.inicio ? ' · ' + ((dd.fin - dd.inicio) / 1000).toFixed(1) + ' s' : '') + (dd.fallback ? ' · respaldo: ' + dd.fallback : ''));
    rep.push('Carga (descarga + ONNX + prueba): ' + ((performance.now() - t0) / 1000).toFixed(1) + ' s · prueba «Hola.»: ' + (eng.warm ? Math.round(eng.warm) + ' ms' : 'n/d') + ' · ONNX en hilo aparte: ' + (eng.proxy ? 'sí' : 'no'));
    if (eng.ensureVoice) await eng.ensureVoice(vEn);
    const plan = [['Español · conservando r y j', vEs, K_TXT.es, 'es'], ['Español · pronunciado como el inglés', vEs, K_TXT.es, 'en'], ['Inglés (Heart)', vEn, K_TXT.en, mode0]];
    for (let i = 0; i < plan.length; i++) {
      const c = plan[i]; AB.CFG.kokoroMode = c[3]; status.textContent = 'Generando: ' + c[0] + '…';
      const t1 = performance.now(), pcm = await eng.synth(c[2], { speed: 1, sid: c[1].kvoice }), dt = (performance.now() - t1) / 1000, st = pcmStats(pcm), secs = st.n / eng.rate, rtf = secs ? dt / secs : 0;
      const bad = st.nan > 0 ? 'audio con valores inválidos (NaN)' : st.peak < 0.003 ? 'silencio' : '';
      const last = eng.last || null, dropped = last ? Object.keys(last.dropped).map(k => '«' + k + '» ×' + last.dropped[k]).join(' ') : '';
      if (bad) verdict = 'bad';
      rep.push('— ' + c[0] + ': ' + secs.toFixed(1) + ' s de audio en ' + dt.toFixed(1) + ' s (factor ' + rtf.toFixed(2) + '× el tiempo real) · pico ' + st.peak.toFixed(2) + ' · nivel ' + st.rms.toFixed(3) + (bad ? ' · FALLO: ' + bad : '') + (dropped ? ' · símbolos no admitidos por Kokoro: ' + dropped : ''));
      if (last) rep.push('   fonemas: ' + last.ph.join(' | '));
      if (i < 2 && rtf) rep.push('   → un libro de 10 h de audio tardaría ≈ ' + U.fmtDur(36000 * rtf));
      const pc = pcm.slice(); if (!bad) AB.mp3.condition(pc, eng.rate);
      cases.appendChild(h('div', { class: 'kcase', style: 'margin-top:12px' }, h('div', { class: 'small', style: 'font-weight:600', text: c[0] }), h('div', { class: 'tiny muted', text: secs.toFixed(1) + ' s de audio · ' + dt.toFixed(1) + ' s de cálculo (' + rtf.toFixed(2) + '× tiempo real)' + (bad ? ' · ' + bad : '') }), bad ? null : h('audio', { controls: '', preload: 'auto', src: URL.createObjectURL(new Blob([U.wavBytes(U.floatToInt16(pc), eng.rate)], { type: 'audio/wav' })), style: 'width:100%;margin-top:4px' })));
    }
    status.textContent = verdict === 'ok' ? 'Listo. Escucha las tres muestras y compara.' : 'Kokoro no funciona bien en este dispositivo: usa las voces de Piper.';
  } catch (e) { verdict = 'bad'; rep.push('ERROR: ' + ((e && e.message) || e)); status.textContent = 'Error: ' + String((e && e.message) || e).slice(0, 300); }
  finally { AB.CFG.kokoroMode = mode0; try { eng && eng.dispose && eng.dispose(); } catch (x) { /* nada */ } }
  rep.push('Resultado: ' + (verdict === 'ok' ? 'funciona (valorar el sonido de oído)' : 'NO funciona'));
  const report = rep.join('\n');
  out.appendChild(h('details', { style: 'margin-top:12px' }, h('summary', { class: 'small', text: 'Informe técnico' }), h('pre', { id: 'kreport', class: 'tiny', style: 'white-space:pre-wrap;word-break:break-word;margin:6px 0 0', text: report })));
  out.appendChild(h('button', { class: 'btn sec sm', id: 'kcopy', style: 'margin-top:10px', onclick: async () => { try { await nav.clipboard.writeText(report); toast('Informe copiado.'); } catch (e) { toast('No se pudo copiar.'); } } }, 'Copiar informe'));
  return verdict;
}
function kokoroCard() {
  const out = h('div', { id: 'kout' });
  const mode = h('select', { id: 'kmode', class: 'inp', 'aria-label': 'Pronunciación del español en Kokoro', onchange: e => { A.prefs.kokoroMode = e.target.value; AB.CFG.kokoroMode = e.target.value; savePrefs(); toast('Guardado.'); } },
    [['es', 'Español: conservar r y j'], ['en', 'Como el inglés: r→ɹ, j→k']].map(m => h('option', { value: m[0], selected: (A.prefs.kokoroMode || 'es') === m[0] }, m[1])));
  const btn = h('button', { class: 'btn sec', id: 'kdiag', onclick: async () => {
    if (J.driving || (A.runner && A.runner.running)) { toast('Pausa la generación primero.'); return; }
    await refreshKokoro(); const vEs = AB.voiceByKey('es-K1'), vEn = AB.voiceByKey('en-K1');
    if (!(await voiceDownloaded(vEs)) && !(await confirmSheet('Descargar Kokoro', 'Se descargan ≈ ' + U.fmtBytes(sizeOf(vEs)) + ' una sola vez (modelo y voces). Conviene usar Wi‑Fi. Después se generan tres muestras de unos 10 segundos.', 'Descargar y probar'))) return;
    btn.disabled = true; disposeSample(); try { await kokoroDiag(out); } finally { btn.disabled = false; }
  } }, 'Probar Kokoro en este dispositivo');
  return h('div', { class: 'card', id: 'kcard' },
    h('p', { class: 'small muted', style: 'margin:0 0 8px', text: 'Kokoro‑82M es un motor de voz más natural que Piper (hay 3 voces en español y 5 en inglés en «Más voces»). Es EXPERIMENTAL: pesa 93 MB, va más lento y no he podido oírlo ni medirlo en un iPhone. Haz esta prueba antes de usarlo con un libro entero.' }),
    h('label', { class: 'field' }, h('span', { text: 'Pronunciación del español' }), mode),
    h('div', { class: 'tiny muted', style: 'margin:4px 0 10px', text: 'Kokoro se entrenó sobre todo con inglés. Lo recomendado es conservar la r y la j; si suenan raras en español, prueba el otro modo y compara las muestras.' }), btn, out);
}

/* ---------- AJUSTES ---------- */
async function viewSettings() {
  const use = await S.usage(), nodes = [h('div', { class: 'top' }, h('div', null, h('h1', { text: 'Ajustes' }), h('p', { text: 'Voces, almacenamiento y ayuda' })))];
  /* instalación */
  const inst = [];
  if (isStandalone()) inst.push(h('div', { class: 'notice ok', text: 'La aplicación ya está instalada.' }));
  else if (A.installEvt) inst.push(h('button', { class: 'btn', id: 'installbtn', onclick: installApp }, 'Instalar aplicación'));
  else if (isIOS()) inst.push(h('div', { class: 'notice' }, h('span', { html: 'En iPhone/iPad: abre esta página en <b>Safari</b>, pulsa <b>Compartir</b> (el cuadrado con la flecha) y elige <b>«Añadir a pantalla de inicio»</b>.' })));
  else inst.push(h('div', { class: 'notice' }, h('span', { html: 'En Android (Chrome): menú <b>⋮</b> → <b>«Instalar aplicación»</b> o «Añadir a pantalla de inicio».' })));
  nodes.push(h('h2', { text: 'Instalación' }), h('div', { class: 'card' }, inst));
  /* voces */
  const seen = {}, vrows = []; await refreshKokoro();
  for (const v of AB.VOICES) { if (seen[v.model]) continue; seen[v.model] = 1; const dl = await voiceDownloaded(v), kk = v.engine === 'kokoro', grp = AB.VOICES.filter(x => x.model === v.model);
    const pp = !dl && !DEMO ? await AB.assets.partial(AB.voiceUrls(v).onnx) : { bytes: 0 };   /* trozos de una descarga interrumpida: se reanuda sola al volver a elegir la voz */
    const part = !dl && (pp.bytes > 0 || (kk && (await Promise.all(AB.voiceFiles(v).map(u => AB.assets.has(u, AB.CFG.cacheVoices)))).some(Boolean)));   /* descarga a medias: se puede descartar igualmente */
    const ptxt = part ? ' · descarga incompleta' + (pp.bytes ? ' (' + U.fmtBytes(pp.bytes) + ' guardados; continúa al elegir la voz)' : '') : '';
    const names = kk ? 'Kokoro (experimental) · ' + grp.length + ' voces' + ptxt : grp.map(x => x.label).join(' / ') + (v.community ? ' · comunidad' : '') + ptxt, have = kk ? (A.kokoroHave || part) : (dl || part);
    vrows.push(h('div', { class: 'kv', 'data-vrow': v.model }, h('span', { text: names }), h('span', null, have && !DEMO ? h('button', { class: 'btn sec sm', 'data-model': v.model, onclick: async () => { if (await confirmSheet('¿Borrar la voz?', kk ? 'Se borran el modelo Kokoro y todas sus voces de este dispositivo (' + U.fmtBytes(v.size) + '). Podrás volver a descargarlos.' : 'Se borra de este dispositivo (' + U.fmtBytes(v.size) + '). Podrás volver a descargarla.', 'Borrar', true)) { disposeSample(); for (const url of AB.voiceFiles(v)) await AB.assets.remove(url, AB.CFG.cacheVoices); viewSettings(); } } }, !dl && part && !(kk && A.kokoroHave) ? 'Descartar descarga' : 'Borrar · ' + U.fmtBytes(sizeOf(v))) : U.fmtBytes(sizeOf(v)) + (dl ? '' : ' · sin descargar')))); }
  nodes.push(h('h2', { text: 'Voces en este dispositivo' }), h('div', { class: 'card' }, vrows));
  nodes.push(h('h2', { text: 'Kokoro (experimental)' }), kokoroCard());
  nodes.push(h('h2', { text: 'Pronunciación (todos los libros)' }), pronSettingsCard());
  /* guardar en Archivos / carpeta */
  if (canPickDir()) {
    const dir = await getSaveDir(), perm = dir ? await dirPerm(dir, false) : false;
    nodes.push(h('h2', { text: 'Guardar en una carpeta' }), h('div', { class: 'card', id: 'dircard' }, h('div', { class: 'kv' }, h('span', { text: 'Carpeta' }), h('span', { id: 'dirname', text: dir ? dir.name + (perm ? '' : ' (hay que dar permiso)') : 'sin elegir' })),
      h('div', { class: 'row', style: 'gap:8px;margin-top:10px;flex-wrap:wrap' }, h('button', { class: 'btn sec sm', id: 'dirpick', onclick: async () => { try { const hd = await root.showDirectoryPicker({ mode: 'readwrite', id: 'audiolibros' }); await setSaveDir(hd); viewSettings(); } catch (e) { if (e && e.name !== 'AbortError') toast('No se pudo abrir la carpeta: ' + ((e && e.message) || e), 6000); } } }, 'Elegir carpeta'),
        dir && !perm ? h('button', { class: 'btn sec sm', id: 'dirgrant', onclick: async () => { await dirPerm(dir, true); viewSettings(); } }, 'Dar permiso') : null, dir ? h('button', { class: 'btn sec sm', id: 'dirclear', onclick: async () => { await setSaveDir(null); A.prefs.autoDir = false; savePrefs(); viewSettings(); } }, 'Quitar') : null),
      h('div', { class: 'gap' }), h('label', { class: 'switch' }, h('div', { class: 'grow' }, h('div', { text: 'Guardar cada libro al terminar' }), h('div', { class: 'tiny muted', text: 'Al acabar un libro de la cola, sus MP3 se copian solos a la carpeta (dentro de una subcarpeta con el título).' })), h('input', { type: 'checkbox', id: 'autodir', checked: !!A.prefs.autoDir, onchange: async e => { if (e.target.checked && !dir) { e.target.checked = false; toast('Primero elige una carpeta.'); return; } A.prefs.autoDir = e.target.checked; savePrefs(); } }))));
  } else nodes.push(h('h2', { text: 'Guardar en Archivos / iCloud' }), h('div', { class: 'card', id: 'dircard' }, h('p', { class: 'small muted', style: 'margin:0', text: isIOS() ? 'En iPhone y iPad una página web no puede escribir en una carpeta por sí sola: en cada libro usa «Compartir capítulos (Archivos / iCloud)», o el ZIP / M4B, y elige «Guardar en Archivos» (iCloud Drive o En mi iPhone).' : 'Este navegador no permite elegir una carpeta de destino: usa «Compartir capítulos», el ZIP o el M4B de cada libro.' })));
  /* almacenamiento */
  const frac = use.quota ? use.used / use.quota : 0;
  nodes.push(h('h2', { text: 'Almacenamiento' }), h('div', { class: 'card' }, h('div', { class: 'kv' }, h('span', { text: 'Usado' }), h('span', { text: use.quota ? U.fmtBytes(use.used) + ' de ' + U.fmtBytes(use.quota) : 'sin datos' })), use.quota ? h('div', { class: 'bar' }, h('i', { style: 'width:' + Math.min(100, Math.max(1, Math.round(frac * 100))) + '%' })) : null,
    h('div', { class: 'gap' }), h('label', { class: 'switch' }, h('div', { class: 'grow' }, h('div', { text: 'Mantener despierto al generar' }), h('div', { class: 'tiny muted', text: 'Evita que el móvil se bloquee mientras se crea el audiolibro.' })), h('input', { type: 'checkbox', id: 'keepawake', checked: A.prefs.keepAwake, onchange: e => { A.prefs.keepAwake = e.target.checked; savePrefs(); } })),
    h('div', { class: 'gap' }), h('label', { class: 'switch' }, h('div', { class: 'grow' }, h('div', { text: 'Reanudar al abrir la aplicación' }), h('div', { class: 'tiny muted', text: 'Si se cierra a mitad de un libro, al abrirla sigue sola desde el último punto (solo si la voz ya está descargada).' })), h('input', { type: 'checkbox', id: 'autoresume', checked: A.prefs.autoResume, onchange: e => { A.prefs.autoResume = e.target.checked; savePrefs(); } })),
    h('div', { class: 'gap' }), h('label', { class: 'switch' }, h('div', { class: 'grow' }, h('div', { text: 'Avisarme al terminar' }), h('div', { class: 'tiny muted', text: 'Notificación cuando el libro está listo y la aplicación sigue abierta en segundo plano. En iPhone requiere tener la app añadida a la pantalla de inicio (iOS 16.4 o superior).' })), h('input', { type: 'checkbox', id: 'notify', checked: !!A.prefs.notify, onchange: async e => {
      const on = e.target.checked; if (!on) { A.prefs.notify = false; savePrefs(); return; }
      if (!('Notification' in root)) { e.target.checked = false; toast('Este navegador no admite notificaciones.'); return; }
      let p = root.Notification.permission; if (p === 'default') { try { p = await root.Notification.requestPermission(); } catch (x) { p = 'denied'; } }
      if (p !== 'granted') { e.target.checked = false; toast(isIOS() && !isStandalone() ? 'En iPhone, primero añade la app a la pantalla de inicio.' : 'Permiso de notificaciones denegado.', 5000); return; }
      A.prefs.notify = true; savePrefs(); } })),
    h('div', { class: 'notice', style: 'margin-top:12px', id: 'bgnote' }, h('span', { html: '<b>Segundo plano:</b> una web no puede seguir trabajando cuando se cierra (iOS la suspende). Con la pantalla bloqueada sí continúa mientras la app siga abierta; si la cierras, se reanuda sola al abrirla.' })),
    h('button', { class: 'btn danger sm', id: 'wipe', style: 'margin-top:10px', onclick: async () => { if (J.driving || (A.runner && A.runner.running)) { toast('Pausa la generación primero.'); return; } if (await confirmSheet('¿Borrar todo?', 'Se eliminan TODOS los libros y MP3 guardados en este dispositivo (para quitar solo uno, usa el icono de papelera de la Biblioteca). Las voces descargadas se conservan.', 'Borrar todo', true)) { await S.wipe(); J.ids = []; A._cu = {}; toast('Datos borrados.'); viewSettings(); } } }, ic('trash'), 'Borrar TODOS los libros y audios')));
  /* diagnóstico */
  const dl = h('ul', { class: 'diag', id: 'diaglist' }); let report = '';
  const dbtn = h('button', { class: 'btn sec', id: 'diagbtn', onclick: async () => { dbtn.disabled = true; dl.replaceChildren(); report = await runDiag(dl); dbtn.disabled = false; copyBtn.classList.remove('hidden'); } }, 'Comprobar mi dispositivo y la conexión');
  const copyBtn = h('button', { class: 'btn sec sm hidden', style: 'margin-top:10px', onclick: async () => { try { await root.navigator.clipboard.writeText(report); toast('Informe copiado.'); } catch (e) { toast('No se pudo copiar.'); } } }, 'Copiar informe');
  nodes.push(h('h2', { text: 'Diagnóstico' }), h('div', { class: 'card' }, h('p', { class: 'small muted', style: 'margin:0 0 10px', text: 'Comprueba que el navegador y las librerías de voz y MP3 se pueden cargar. Útil si la voz no arranca.' }), dbtn, dl, copyBtn));
  /* licencias */
  nodes.push(h('h2', { text: 'Información' }), h('details', { class: 'card' }, h('summary', { text: 'Licencias y créditos' }), h('p', { class: 'small muted', html: 'Voces: <b>Piper</b> (rhasspy/piper-voices en Hugging Face), motor <b>espeak-ng</b> (GPL-3.0) y <b>ONNX Runtime Web</b> (MIT), cargados desde su CDN sin modificar. Codificador MP3: <b>lamejs</b> (LGPL-3.0). Lector de PDF: <b>pdf.js</b> (Apache-2.0). Voces de la comunidad (Hugging Face, no oficiales de Piper): «Angelina» (Dancenteno/piper-es-angelina, CC0 1.0; grabaciones de Karen Savage / LibriVox), «Alba», «Sabina», «Mateo», «Homero» y «Atlas» (Dancenteno/voz-*-piper, Apache-2.0; voces sintéticas) y «Carlos» (friyin/vits-piper-es_ES-carlfm-high; sin licencia indicada en su ficha, entrenada con el conjunto de datos de dominio público de carlfm01). Voces experimentales <b>Kokoro‑82M</b> v1.0 (hexgrad, Apache‑2.0; exportación ONNX de onnx-community), descargadas de Hugging Face; los fonemas los genera espeak-ng. Cada voz tiene su propia licencia de conjunto de datos (algunas, como «en_US-ryan», solo para uso no comercial); comprueba la ficha de la voz si vas a publicar los audios.' })),
    h('div', { class: 'card', style: 'margin-top:10px' }, h('div', { class: 'kv' }, h('span', { text: 'Versión' }), h('span', { text: AB.CFG.version })), h('div', { class: 'kv' }, h('span', { text: 'Motor de voz' }), h('span', { text: DEMO ? 'demostración' : 'Piper · Kokoro (local)' })), h('div', { class: 'kv' }, h('span', { text: 'Guardado de audio' }), h('span', { text: S.binMode === 'blob' ? 'normal' : 'compatible' }))),
    h('div', { class: 'credit', id: 'credit' }, 'Creado por ', h('b', { text: 'Jesús Román' })));
  mount(nodes);
}
async function installApp() { const e = A.installEvt; if (!e) return; e.prompt(); try { await e.userChoice; } catch (x) { /* nada */ } A.installEvt = null; route(); }
root.addEventListener('beforeinstallprompt', e => { e.preventDefault(); A.installEvt = e; });
root.addEventListener('appinstalled', () => { A.installEvt = null; });

async function runDiag(ul) {
  const lines = [];
  const add = (st, name, det) => { lines.push((st === 'ok' ? '[OK] ' : st === 'no' ? '[FALLO] ' : '[AVISO] ') + name + (det ? ' — ' + det : '')); ul.appendChild(h('li', null, h('span', { class: 's ' + st, text: st === 'ok' ? '✓' : st === 'no' ? '✕' : '!' }), h('div', null, h('b', { text: name }), det ? h('div', { class: 'small muted', text: det }) : null))); };
  const nav = root.navigator;
  add('ok', 'Dispositivo', (nav.userAgent || '').slice(0, 110));
  add(root.indexedDB ? 'ok' : 'no', 'Guardado de datos (IndexedDB)');
  add(root.caches ? 'ok' : 'no', 'Caché de voces (Cache API)');
  add(root.WebAssembly ? 'ok' : 'no', 'WebAssembly');
  try { const simd = root.WebAssembly && WebAssembly.validate(new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 96, 0, 1, 123, 3, 2, 1, 0, 10, 10, 1, 8, 0, 65, 0, 253, 15, 253, 98, 11])); add(simd ? 'ok' : 'wa', 'WebAssembly SIMD', simd ? '' : 'sin SIMD la voz irá más lenta'); } catch (e) { add('wa', 'WebAssembly SIMD', 'no se pudo comprobar'); }
  { const sample = AB.pdf.sample(); let okMain = false, okMini = false;
    try { const lib = await AB.libs.pdf(); const r = await AB.pdf.read(sample, { lib }); okMain = true; add('ok', 'Lector de PDF principal (pdf.js)', 'funciona · modo «' + AB.libs.pdfInfo.mode + '» · ' + r.chapters.length + ' capítulo de prueba'); }
    catch (e) { add('wa', 'Lector de PDF principal (pdf.js)', String(e && e.message || e).slice(0, 260)); }
    try { await AB.pdf.read(sample, { lib: AB.pdfmini }); okMini = true; add('ok', 'Lector de PDF básico (de respaldo)', 'funciona'); } catch (e) { add('no', 'Lector de PDF básico (de respaldo)', String(e && e.message || e).slice(0, 200)); }
    add(okMain || okMini ? 'ok' : 'no', 'Adjuntar PDF', okMain ? 'listo' : okMini ? 'se usará el lector básico' : 'no se podrá leer ningún PDF en este dispositivo'); }
  add('wakeLock' in nav ? 'ok' : 'wa', 'Pantalla encendida (Wake Lock)', 'wakeLock' in nav ? '' : 'no disponible: mantén la pantalla encendida a mano');
  add(isStandalone() ? 'ok' : 'wa', 'Instalada como aplicación', isStandalone() ? '' : 'instálala para que el sistema no borre tus datos');
  try { const p = nav.storage && nav.storage.persisted ? await nav.storage.persisted() : false; add(p ? 'ok' : 'wa', 'Almacenamiento permanente', p ? '' : 'no concedido (el navegador podría limpiar datos si falta espacio)'); } catch (e) { /* nada */ }
  const head = async (url) => { const ctl = new AbortController(); const tm = setTimeout(() => ctl.abort(), 12000); try { const r = await fetch(url, { method: 'HEAD', mode: 'cors', signal: ctl.signal }); return r.ok ? 'ok' : 'HTTP ' + r.status; } catch (e) { return 'sin acceso'; } finally { clearTimeout(tm); } };
  const group = async (name, urls) => { const res = []; for (const u of urls) { const r = await head(u); res.push([u, r]); if (r === 'ok') break; } const good = res.find(x => x[1] === 'ok'); add(good ? 'ok' : 'no', name, good ? good[0] : res.map(x => x[0] + ' → ' + x[1]).join(' · ')); };
  await group('ONNX Runtime (motor de voz)', AB.CFG.ort.map(b => b + 'ort.min.js').filter(u => /^https?:/.test(u)));
  await group('Fonemizador espeak-ng', AB.CFG.phon.map(b => b + '.wasm').filter(u => /^https?:/.test(u)));
  await group('Codificador MP3 (lamejs)', AB.CFG.lame.filter(u => /^https?:/.test(u)));
  const v = AB.VOICES[0], vu = AB.voiceUrls(v); const r = await head(vu.json); add(r === 'ok' ? 'ok' : 'no', 'Voces (Hugging Face)', r === 'ok' ? vu.json : vu.json + ' → ' + r);
  return lines.join('\n');
}

/* ---------- segundo plano: lo que una web sí puede hacer ---------- */
/* Una página web no puede seguir trabajando cuando se cierra (iOS la suspende o la elimina). Lo que sí hace la aplicación:
   mantener la generación con la pantalla bloqueada (pantalla despierta + audio silencioso), reanudar sola al abrirla y avisar al terminar. */
async function autoResume(ids) {
  /* ids = libros que se quedaron a medias al cerrar. Ellos van primero; después sigue la cola que había guardada. */
  try {
    const books = (await Promise.all(ids.map(id => S.getBook(id)))).filter(b => b && b.status !== 'done').sort((x, y) => (y.updatedAt || 0) - (x.updatedAt || 0));
    for (const b of books.slice().reverse()) { if (!J.has(b.id)) J.ids.unshift(b.id); else { J.ids.splice(J.ids.indexOf(b.id), 1); J.ids.unshift(b.id); } }
    await J.prune(); const head = J.ids[0]; if (!head) return;
    if (!A.prefs.autoResume) return;
    const b = await S.getBook(head); if (!b) return;
    const vs = [AB.voiceByKey(b.voice)].concat(b.dlg && b.dlg.on ? [AB.voiceByKey(b.dlg.voice)] : []);
    for (const v of vs) if (!v || !(await voiceDownloaded(v))) { toast('«' + b.title + '» quedó a medias. Ábrelo para continuar (hay que descargar la voz otra vez).', 7000); return; }   // sin descargas grandes sin avisar
    if (J.driving) return;
    const r = parseRoute(); if (r.name === 'nuevo' || r.name === '' || !r.name) root.location.hash = '#/libro/' + b.id;
    toast('Continuando «' + b.title + '» donde se quedó…' + (J.ids.length > 1 ? ' Después sigue la cola (' + (J.ids.length - 1) + ').' : ''), 5000); setTimeout(() => { A.live = null; J.resume(); }, 400);
  } catch (e) { /* si algo falla, queda en pausa y se reanuda a mano */ }
}
async function notifyEnd(b, ok, msg) {
  try {
    if (!A.prefs.notify || !('Notification' in root) || root.Notification.permission !== 'granted' || !doc.hidden) return;
    const title = b.queue ? 'Cola terminada' : (ok ? 'Audiolibro terminado' : 'La generación se detuvo'), opts = { body: b.queue ? b.done + ' libro(s) listos' + (b.failed ? ' y ' + b.failed + ' con error' : '') + '.' : (ok ? 'Ya puedes escuchar o descargar «' + b.title + '».' : '«' + b.title + '»: ' + String(msg || '').slice(0, 120)), icon: 'icons/icon-192.png', tag: 'ab-end', data: { id: b.id } };
    const reg = root.navigator.serviceWorker && root.navigator.serviceWorker.getRegistration ? await root.navigator.serviceWorker.getRegistration() : null;
    if (reg && reg.showNotification) { await reg.showNotification(title, opts); return; }
    new root.Notification(title, opts);
  } catch (e) { /* sin avisos */ }
}

/* una sola vez tras actualizar: repasa el audio guardado, lo convierte al formato seguro y señala el que ya esté dañado */
async function checkStoredOnce() {
  try {
    if (await S.setting('chk323', false)) return;
    const bad = await Q.checkStored(); let n = 0;
    for (const id of Object.keys(bad)) { refreshBook(await Q.markLost(id, bad[id])); n += bad[id].length; }
    await S.setSetting('chk323', true);
    if (n) { toast((n === 1 ? '1 capítulo tiene' : n + ' capítulos tienen') + ' el audio dañado. Abre el libro y pulsa «Regenerar».', 9000); if (parseRoute().name === 'biblioteca') viewLibrary(); }
  } catch (e) { /* se reintentará la próxima vez que se abra */ }
}

/* ---------- arranque ---------- */
async function init() {
  if (DEMO) { doc.body.appendChild(h('div', { class: 'demo', text: 'Modo demostración: voz simulada (solo pruebas)' })); doc.body.style.paddingTop = '20px'; }
  if (!root.indexedDB || !root.WebAssembly) { mount(h('div', { class: 'card' }, h('div', { class: 'notice bad', text: 'Este navegador no es compatible (faltan IndexedDB o WebAssembly). Usa Safari 15 o superior, o Chrome actualizado.' }))); return; }
  await loadPrefs(); await loadPron(); AB.CFG.kokoroMode = A.prefs.kokoroMode === 'en' ? 'en' : 'es';
  const interrupted = [];
  try { await S.open(); const books = await S.listBooks(); for (const b of books) if (b.status === 'running') { b.status = 'paused'; b.interrupted = true; await S.saveBook(b); interrupted.push(b.id); } } catch (e) { /* se mostrará al abrir */ }
  if ('serviceWorker' in root.navigator && !DEMO_NOSW()) root.navigator.serviceWorker.register('sw.js').catch(() => {});
  if (!root.location.hash) root.history.replaceState(null, '', '#/nuevo');
  route();
  let jl = { ids: [], paused: true }; try { jl = await J.load(); await J.prune(); } catch (e) { /* sin cola guardada */ }
  if (interrupted.length || (J.ids.length && !jl.paused)) autoResume(interrupted); else if (J.ids.length) J.onChange(J.state());
  setTimeout(checkStoredOnce, 800);
}
function DEMO_NOSW() { return /[?&]nosw=1/.test(root.location.search); }
doc.addEventListener('DOMContentLoaded', init);
if (doc.readyState !== 'loading') init();
})(window);
