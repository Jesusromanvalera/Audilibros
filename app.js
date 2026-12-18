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
   en una lista de trozos [{t, p}] con la pausa (segundos) que sigue a cada uno. */
T.chunkChapter = function (text, o) {
  o = o || {}; const lang = o.lang === 'en' ? 'en' : 'es', MAX = o.max || 240, MERGE = o.merge || 150;
  const chunks = [];
  const pausa = { frase: 0.3, parrafo: 0.65, titulo: 0.95 };
  const paras = String(text || '').split(/\n{2,}/).map(x => x.trim()).filter(Boolean);
  let first = true;
  if (o.title) {
    const norm = x => String(x).toLowerCase().replace(/[^a-z0-9áéíóúüñ]+/g, '');
    const h0 = paras.length && /^#\s/.test(paras[0]) ? norm(paras[0].replace(/^#\s+/, '')) : '';
    const tn = norm(o.title);
    if (!(h0 && (h0 === tn || h0.indexOf(tn) >= 0 || tn.indexOf(h0) >= 0)) && o.announce !== false) {
      const t = T.normalizeForSpeech(o.title, lang); if (t) chunks.push({ t: /[.!?:]$/.test(t) ? t : t + '.', p: pausa.titulo });
    }
  }
  paras.forEach(par => {
    const head = /^#\s/.test(par);
    const t = T.normalizeForSpeech(par.replace(/^#\s+/, ''), lang);
    if (!t || !/[\p{L}\p{N}]/u.test(t)) return;
    if (head) { chunks.push({ t: /[.!?:]$/.test(t) ? t : t + '.', p: pausa.titulo }); return; }
    const sents = [];
    T.splitSentences(t).forEach(s => splitLongSentence(s, MAX).forEach(x => { if (/[\p{L}\p{N}]/u.test(x)) sents.push(x); }));
    let cur = '';
    const flush = (pp) => { if (cur) { chunks.push({ t: cur, p: pp }); cur = ''; } };
    sents.forEach((s, i) => {
      if (cur && (cur.length + 1 + s.length) > MERGE) flush(pausa.frase);
      cur = cur ? cur + ' ' + s : s;
      if (cur.length >= MERGE * 0.8) flush(i === sents.length - 1 ? pausa.parrafo : pausa.frase);
    });
    if (cur) flush(pausa.parrafo);
    if (chunks.length) chunks[chunks.length - 1].p = pausa.parrafo;
  });
  return chunks;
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
  if (totalChars < Math.max(60, n * 25)) throw new Error('SCANNED');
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

/* Audiolibros · configuración, carga de librerías, catálogo de voces, motores de voz y codificador MP3 */
(function (root) {
'use strict';
const AB = root.AB || (root.AB = {});
const U = AB.util;

/* ================= configuración (todas las direcciones externas están aquí) ================= */
const CDN_ORT = ['https://cdnjs.cloudflare.com/ajax/libs/onnxruntime-web/1.18.0/', 'https://cdnjs.cloudflare.com/ajax/libs/onnxruntime-web/1.17.3/', 'https://cdn.jsdelivr.net/npm/onnxruntime-web@1.18.0/dist/'];
AB.CFG = {
  version: '1.0.0',
  // ONNX Runtime Web: primero una copia local (carpeta libs/ort/), luego CDN
  ort: ['./libs/ort/'].concat(CDN_ORT),
  // fonemizador de Piper (espeak-ng en WebAssembly): se indican las rutas SIN extensión
  phon: ['./libs/piper/piper_phonemize', 'https://cdn.jsdelivr.net/npm/@diffusionstudio/piper-wasm@1.0.0/build/piper_phonemize', 'https://unpkg.com/@diffusionstudio/piper-wasm@1.0.0/build/piper_phonemize', 'https://cdn.jsdelivr.net/npm/piper-wasm@0.1.4/build/piper_phonemize'],
  lame: ['./libs/lame.min.js', 'https://cdnjs.cloudflare.com/ajax/libs/lamejs/1.2.1/lame.min.js', 'https://cdn.jsdelivr.net/npm/lamejs@1.2.1/lame.min.js', 'https://unpkg.com/lamejs@1.2.1/lame.min.js'],
  pdf: './libs/pdf.min.mjs', pdfWorker: './libs/pdf.worker.min.mjs',
  piperAlt: 'https://cdn.jsdelivr.net/npm/@mintplex-labs/piper-tts-web/+esm',
  models: 'https://huggingface.co/rhasspy/piper-voices/resolve/main/',
  cacheLibs: 'libs-v1', cacheVoices: 'voices-v1'
};

/* ================= catálogo de voces (Piper, gratuitas y de código abierto) ================= */
AB.VOICES = [
  { key: 'es-F1', lang: 'es', gender: 'F', model: 'es_ES-sharvard-medium', speaker: 'F', speakerId: 1, label: 'Femenina · España', note: 'Voz de estudio, clara y pausada', size: 77e6 },
  { key: 'es-M1', lang: 'es', gender: 'M', model: 'es_ES-davefx-medium', label: 'Masculina · España', note: 'Voz grave y natural', size: 63e6 },
  { key: 'es-M2', lang: 'es', gender: 'M', model: 'es_ES-sharvard-medium', speaker: 'M', speakerId: 0, label: 'Masculina 2 · España', note: 'Comparte descarga con la femenina', size: 77e6, more: true },
  { key: 'en-F1', lang: 'en', gender: 'F', model: 'en_US-amy-medium', label: 'Female · English (US)', note: 'Clear and warm', size: 63e6 },
  { key: 'en-M1', lang: 'en', gender: 'M', model: 'en_US-ryan-medium', label: 'Male · English (US)', note: 'Steady narrator voice', size: 63e6 }
];
AB.voiceFor = (lang, gender) => AB.VOICES.find(v => v.lang === lang && v.gender === gender && !v.more) || AB.VOICES.find(v => v.lang === lang && v.gender === gender) || AB.VOICES[0];
AB.voiceByKey = k => AB.VOICES.find(v => v.key === k) || AB.VOICES[0];
AB.voiceUrls = function (v) {
  const p = v.model.split('-'), loc = p[0], name = p.slice(1, -1).join('-'), q = p[p.length - 1], fam = loc.split('_')[0];
  const base = AB.CFG.models + fam + '/' + loc + '/' + name + '/' + q + '/' + v.model;
  return { onnx: base + '.onnx', json: base + '.onnx.json' };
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
L.pdf = async function () {
  if (L._pdf) return L._pdf;
  L._pdf = import(AB.CFG.pdf).then(m => { m.GlobalWorkerOptions.workerSrc = AB.CFG.pdfWorker; return m; }).catch(e => { L._pdf = null; throw new Error('No se pudo cargar el lector de PDF (' + (e && e.message || e) + ').'); });
  return L._pdf;
};
const A = AB.assets = {};
A.has = async function (url, cache) { try { return !!(await (await caches.open(cache || AB.CFG.cacheLibs)).match(url)); } catch (e) { return false; } };
A.remove = async function (url, cache) { try { return await (await caches.open(cache || AB.CFG.cacheLibs)).delete(url); } catch (e) { return false; } };
A.cached = async function (url, o) {
  o = o || {}; let c = null;
  try { c = await caches.open(o.cache || AB.CFG.cacheLibs); } catch (e) { c = null; }
  if (c) { const hit = await c.match(url); if (hit) return o.blob ? hit.blob() : hit.arrayBuffer(); }
  const rsp = await fetch(url, { mode: 'cors' });
  if (!rsp.ok) throw new Error('Error ' + rsp.status + ' al descargar ' + url);
  const total = +rsp.headers.get('content-length') || o.size || 0, chunks = []; let got = 0;
  if (rsp.body && rsp.body.getReader) {
    const rd = rsp.body.getReader();
    for (;;) { const r = await rd.read(); if (r.done) break; chunks.push(r.value); got += r.value.length; if (o.progress) o.progress(got, total); }
  } else { const b = new Uint8Array(await rsp.arrayBuffer()); chunks.push(b); got = b.length; if (o.progress) o.progress(got, got); }
  if (got < 16) throw new Error('Descarga vacía de ' + url);
  const blob = new Blob(chunks, { type: rsp.headers.get('content-type') || 'application/octet-stream' });
  if (c) { try { await c.put(url, new Response(blob, { headers: { 'content-type': blob.type, 'content-length': String(blob.size) } })); } catch (e) { /* sin espacio de caché: se usa igualmente */ } }
  return o.blob ? blob : blob.arrayBuffer();
};
A.peek = async function (url) { // tamaño del recurso sin descargarlo
  try { const r = await fetch(url, { method: 'HEAD', mode: 'cors' }); return { ok: r.ok, status: r.status, size: +r.headers.get('content-length') || 0 }; }
  catch (e) { return { ok: false, status: 0, error: e.message }; }
};

/* ================= motor Piper (ONNX Runtime Web + espeak-ng WASM), en el propio dispositivo ================= */
class PiperEngine {
  constructor() { this.id = 'piper'; this.ready = false; this.rate = 22050; }
  async load(voice, progress) {
    const P = p => { if (progress) progress(p); };
    this.voice = voice; const urls = AB.voiceUrls(voice);
    P({ stage: 'Cargando el motor de voz…', frac: 0.02 });
    await this._phon(P);
    P({ stage: 'Descargando la voz…', frac: 0.1 });
    const cfgBuf = await A.cached(urls.json, { cache: AB.CFG.cacheVoices });
    this.cfg = JSON.parse(U.decode(new Uint8Array(cfgBuf)));
    this.rate = (this.cfg.audio && this.cfg.audio.sample_rate) || 22050;
    const modelBuf = await A.cached(urls.onnx, { cache: AB.CFG.cacheVoices, size: voice.size, progress: (g, t) => P({ stage: 'Descargando la voz…', frac: 0.1 + 0.7 * (t ? g / t : 0.5), got: g, total: t }) });
    P({ stage: 'Preparando la voz…', frac: 0.85 });
    this.session = await this._session(modelBuf);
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
  async _session(buf) {
    const errs = [];
    for (const base of AB.CFG.ort) {
      try {
        if (!root.ort || this.ortBase !== base) { root.ort = undefined; await L.script(base + 'ort.min.js'); if (!root.ort) throw new Error('ort.min.js no definió ort'); }
        this.ortBase = base; const env = root.ort.env; env.wasm.wasmPaths = base; env.wasm.numThreads = 1; env.logLevel = 'error';
        for (const proxy of [true, false]) {
          try { env.wasm.proxy = proxy; const mk = root.ort.InferenceSession.create(new Uint8Array(buf), { executionProviders: ['wasm'], graphOptimizationLevel: 'all' }); const ses = await Promise.race([mk, new Promise((_, rej) => setTimeout(() => rej(new Error('tiempo agotado')), proxy ? 90000 : 180000))]); this.proxy = proxy; return ses; }
          catch (e) { errs.push(base + (proxy ? ' (hilo aparte)' : '') + ': ' + (e && e.message || e)); }
        }
      } catch (e) { errs.push(base + ': ' + (e && e.message || e)); this.ortBase = null; }
    }
    throw new Error('No se pudo iniciar ONNX Runtime. ' + errs.slice(-3).join(' · '));
  }
  async _phon(P) {
    if (this.phon) return;
    let lastErr = null;
    for (const base of AB.CFG.phon) {
      try {
        P({ stage: 'Cargando el fonemizador…', frac: 0.05 });
        const [wasm, data] = await Promise.all([A.cached(base + '.wasm'), A.cached(base + '.data')]);
        if (typeof root.createPiperPhonemize !== 'function') {
          try { await L.script(base + '.js'); } catch (e) { /* puede ser módulo ES */ }
          if (typeof root.createPiperPhonemize !== 'function') { const m = await import(/* @vite-ignore */ new URL(base + '.js', root.location.href).href); root.createPiperPhonemize = m.default || m.createPiperPhonemize; }
        }
        if (typeof root.createPiperPhonemize !== 'function') throw new Error('El fonemizador no se inicializó.');
        this.phon = { base, wasm, data }; return;
      } catch (e) { lastErr = e; }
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
  async _infer(ids, speed) {
    const n = ids.length, T = root.ort.Tensor;
    const feeds = {
      input: new T('int64', BigInt64Array.from(ids, v => BigInt(v)), [1, n]),
      input_lengths: new T('int64', BigInt64Array.from([BigInt(n)]), [1]),
      scales: new T('float32', Float32Array.from([this.inf.noise_scale, this.inf.length_scale / (speed || 1), this.inf.noise_w]), [3])
    };
    if (this.sid != null) feeds.sid = new T('int64', BigInt64Array.from([BigInt(this.sid)]), [1]);
    const res = await this.session.run(feeds);
    const out = res.output || res[Object.keys(res)[0]];
    return out.data;
  }
  async synth(text, o) {
    o = o || {}; const sents = await this.phonemize(text), parts = []; let total = 0;
    const gap = new Float32Array(Math.round(this.rate * 0.18));
    for (let i = 0; i < sents.length; i++) { const pcm = await this._infer(sents[i], o.speed); parts.push(pcm); total += pcm.length; if (i + 1 < sents.length) { parts.push(gap); total += gap.length; } }
    const out = new Float32Array(total); let p = 0; parts.forEach(a => { out.set(a, p); p += a.length; });
    return out;
  }
  dispose() { try { this.session && this.session.release && this.session.release(); } catch (e) { /* nada */ } this.session = null; this.ready = false; }
}

/* ================= motor alternativo: librería @mintplex-labs/piper-tts-web (solo voces de un hablante) ================= */
class AltEngine {
  constructor() { this.id = 'alt'; this.ready = false; this.rate = 22050; }
  async load(voice, progress) {
    if (voice.speaker) throw new Error('El motor alternativo no admite esta voz.');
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
AB.engines = { PiperEngine, AltEngine, DemoEngine };

/* Crea y carga el motor adecuado: Piper propio; si falla, la librería alternativa */
AB.loadEngine = async function (voice, progress, opts) {
  opts = opts || {};
  if (opts.demo) { const d = new DemoEngine(); await d.load(voice, progress); return d; }
  const errs = [];
  try { const e = new PiperEngine(); await e.load(voice, progress); return e; } catch (e1) { errs.push('Motor principal: ' + (e1 && e1.message || e1)); }
  try { const e = new AltEngine(); await e.load(voice, progress); return e; } catch (e2) { errs.push('Motor alternativo: ' + (e2 && e2.message || e2)); }
  const err = new Error('No se pudo iniciar la voz. ' + errs.join(' · ')); err.detail = errs; throw err;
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
/* une las partes y antepone la etiqueta ID3 (MP3) o la cabecera WAV */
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
  if (m === 'SCANNED') return 'Este PDF son imágenes escaneadas, sin texto seleccionable. La aplicación no hace OCR: necesitas una versión con texto (por ejemplo EPUB, o un PDF procesado con OCR).';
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
    else { const lib = hooks.lib || await AB.libs.pdf(); r = await AB.pdf.read(u8, Object.assign({}, hooks, { lib })); }
  } catch (e) { const err = new Error(B.friendly(e)); err.code = e && e.message === 'SCANNED' ? 'SCANNED' : 'READ'; throw err; }
  return B.finish(r, name, u8.length);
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
let dbp = null; S.binMode = 'blob';

S.open = function () {
  if (dbp) return dbp;
  dbp = new Promise((res, rej) => {
    if (!root.indexedDB) return rej(new Error('Este navegador no permite guardar datos (IndexedDB no disponible).'));
    const rq = root.indexedDB.open(DB_NAME, DB_VER);
    rq.onupgradeneeded = () => { const db = rq.result; STORES.forEach(n => { if (!db.objectStoreNames.contains(n)) db.createObjectStore(n); }); };
    rq.onsuccess = () => { const db = rq.result; db.onversionchange = () => { db.close(); dbp = null; }; res(db); };
    rq.onerror = () => rej(rq.error || new Error('No se pudo abrir la base de datos.'));
    rq.onblocked = () => rej(new Error('La base de datos está bloqueada por otra pestaña.'));
  }).then(async db => { await S._detect(db); return db; }).catch(e => { dbp = null; throw e; });
  return dbp;
};
const tx = (db, store, mode) => db.transaction(store, mode).objectStore(store);
const req = r => new Promise((res, rej) => { r.onsuccess = () => res(r.result); r.onerror = () => rej(r.error); });
const done = t => new Promise((res, rej) => { t.oncomplete = () => res(); t.onerror = () => rej(t.error); t.onabort = () => rej(t.error || new Error('Transacción cancelada')); });

/* Comprueba si el navegador guarda Blobs en IndexedDB; si no, se guardan como ArrayBuffer */
S._detect = async function (db) {
  try {
    const b = new Blob([new Uint8Array([1, 2, 3, 4])], { type: 'audio/mpeg' });
    await req(tx(db, 'meta', 'readwrite').put(b, '_probe'));
    const back = await req(tx(db, 'meta', 'readonly').get('_probe'));
    await req(tx(db, 'meta', 'readwrite').delete('_probe'));
    if (back && typeof back.size === 'number' && back.size === 4 && typeof back.arrayBuffer === 'function') { S.binMode = 'blob'; return; }
    S.binMode = 'ab';
  } catch (e) { S.binMode = 'ab'; }
};
const packBin = async b => S.binMode === 'blob' ? b : { ab: await b.arrayBuffer(), type: b.type };
const unpackBin = v => !v ? null : (v instanceof Blob ? v : new Blob([v.ab], { type: v.type || 'audio/mpeg' }));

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
S.listBooks = async () => { const db = await S.open(); const all = await req(tx(db, 'books', 'readonly').getAll()); return all.sort((a, b) => (b.updatedAt || 0) - (a.updatedAt || 0)); };
const K = (id, n) => id + ':' + String(n).padStart(4, '0');
S.putText = (id, n, text) => S.put('texts', K(id, n), text);
S.getText = (id, n) => S.get('texts', K(id, n));
S.putAudio = async (id, n, blob) => S.put('audio', K(id, n), await packBin(blob));
S.getAudio = async (id, n) => unpackBin(await S.get('audio', K(id, n)));
S.delAudio = (id, n) => S.del('audio', K(id, n));
S.putPart = async (id, n, k, blob) => S.put('parts', K(id, n) + ':' + String(k).padStart(5, '0'), await packBin(blob));
S.getParts = async (id, n) => (await S.range('parts', K(id, n) + ':')).map(e => unpackBin(e[1]));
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
const ISO3 = { es: 'spa', en: 'eng' };

Q.newBook = function (book, plan, o) {
  const now = Date.now();
  return {
    id: book.id, title: o.title || book.meta.title, author: o.author != null ? o.author : book.meta.author, lang: o.lang || book.meta.lang, format: book.format,
    createdAt: now, updatedAt: now, cover: book.cover ? { bytes: book.cover.bytes, mime: book.cover.mime } : null,
    voice: o.voice, speed: o.speed || 1, kbps: o.kbps || 64, announce: o.announce !== false, wav: !!o.wav, status: 'idle', error: '',
    chapters: plan.map((c, i) => ({ n: i + 1, title: o.titles && o.titles[c.id] ? o.titles[c.id] : c.title, chars: c.chars, secs: c.secs, status: 'pending', ck: null, bytes: 0, dur: 0, crc: 0, ext: '', skipped: 0, error: '' }))
  };
};
Q.totals = function (b) {
  const t = { chars: 0, done: 0, chapters: b.chapters.length, ready: 0, dur: 0, bytes: 0, errors: 0 };
  b.chapters.forEach(c => { t.chars += c.chars; if (c.status === 'done') { t.done += c.chars; t.ready++; t.dur += c.dur; t.bytes += c.bytes; } if (c.status === 'error') t.errors++; });
  return t;
};
/* estimación del tiempo de generación (reloj) */
Q.estimateWall = async function (chars, engineId) { const cps = await S.setting('cps_' + (engineId || 'piper'), DEFAULT_CPS); return chars / Math.max(2, cps); };

class Runner {
  constructor(o) { o = o || {}; this.demo = !!o.demo; this.on = o.on || function () {}; this.running = false; this.stop = false; this.engine = null; this.engineKey = ''; this.bookId = null; }
  emit(type, d) { try { this.on(Object.assign({ type }, d || {})); } catch (e) { /* el oyente no debe romper la cola */ } }
  pause() { this.stop = true; }
  async ensureEngine(book) {
    const key = book.voice + (this.demo ? ':demo' : '');
    if (this.engine && this.engineKey === key && this.engine.ready) return this.engine;
    if (this.engine) { try { this.engine.dispose(); } catch (e) { /* nada */ } this.engine = null; }
    const voice = AB.voiceByKey(book.voice);
    this.engine = await AB.loadEngine(voice, p => this.emit('engine', p), { demo: this.demo });
    this.engineKey = key; return this.engine;
  }
  async reloadEngine(book) { this.engine && this.engine.dispose && this.engine.dispose(); this.engine = null; return this.ensureEngine(book); }

  async run(bookId) {
    if (this.running) return false;
    this.running = true; this.stop = false; this.bookId = bookId;
    let book = null;
    try {
      book = await S.getBook(bookId); if (!book) throw new Error('No encuentro el libro en la biblioteca.');
      book.status = 'running'; book.error = ''; await S.saveBook(book); this.emit('state', { book });
      await this.ensureEngine(book);
      this.t0 = performance.now(); this.charsDone = 0; this.cps = 0;
      for (const ch of book.chapters) {
        if (ch.status === 'done') continue;
        if (this.stop) break;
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
      if (book) { book.status = 'error'; book.error = (e && e.message) || String(e); try { await S.saveBook(book); } catch (e2) { /* nada */ } this.emit('state', { book }); }
      this.emit('error', { message: (e && e.message) || String(e), detail: e && e.detail });
      return false;
    } finally { this.running = false; this.stop = false; }
  }

  async synthSafe(book, text, st) {
    const speed = book.speed || 1;
    for (let attempt = 0; attempt < 2; attempt++) {
      try { const pcm = await this.engine.synth(text, { speed }); if (pcm && pcm.length) { st.fails = 0; return pcm; } throw new Error('audio vacío'); }
      catch (e) { st.lastErr = e; if (attempt === 0) { try { await this.reloadEngine(book); } catch (e2) { throw e2; } } }
    }
    // último recurso: frase a frase, omitiendo las que fallen
    const sents = T.splitSentences(text), outs = []; let total = 0;
    if (sents.length > 1) {
      for (const s of sents) { try { const p = await this.engine.synth(s, { speed }); if (p && p.length) { outs.push(p); total += p.length; } } catch (e) { st.skipped++; } }
      if (outs.length) { const all = new Float32Array(total); let o = 0; outs.forEach(p => { all.set(p, o); o += p.length; }); st.fails = 0; return all; }
    }
    st.fails++; st.skipped++;
    if (st.fails >= 6) throw new Error('La voz dejó de responder (varios fragmentos seguidos fallaron' + (st.lastErr ? ': ' + st.lastErr.message : '') + '). Cierra otras pestañas o apps y pulsa «Reanudar».');
    return null;
  }

  async chapter(book, ch) {
    const text = await S.getText(book.id, ch.n);
    if (!text) { ch.status = 'error'; ch.error = 'Falta el texto del capítulo.'; await S.saveBook(book); this.emit('chapter', { book, ch }); return; }
    const chunks = T.chunkChapter(text, { lang: book.lang, title: ch.title, announce: book.announce });
    const totalChars = chunks.reduce((n, c) => n + c.t.length, 0) || 1;
    const rate = M.pickRate(this.engine.rate), kbps = book.kbps || 64, speed = book.speed || 1;
    let enc = await M.createEncoder(rate, kbps, book.wav || this.forceWav);
    let ck = ch.ck;
    if (ck && (ch.ext && ch.ext !== enc.ext || ck.rate !== rate || ck.n !== chunks.length)) { await S.delParts(book.id, ch.n); ck = null; }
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
    for (let i = ck.chunk; i < chunks.length; i++) {
      if (this.stop) { await checkpoint(i); return; }
      const c = chunks[i], t0 = performance.now();
      let pcm = await this.synthSafe(book, c.t, st);
      if (pcm) {
        if (this.engine.rate !== rate) pcm = U.resample(pcm, this.engine.rate, rate);
        const i16 = U.floatToInt16(pcm); addPieces(enc.push(i16)); pendSecs += i16.length / rate;
      }
      const sil = new Int16Array(Math.round(c.p * rate)); addPieces(enc.push(sil)); pendSecs += sil.length / rate;
      charsIn += c.t.length;
      const dt = (performance.now() - t0) / 1000; if (pcm && dt > 0) { const inst = c.t.length / dt; this.cps = this.cps ? this.cps * 0.9 + inst * 0.1 : inst; }
      this.emit('progress', { book, ch, frac: charsIn / totalChars, cps: this.cps, chunk: i + 1, chunks: chunks.length, audioSecs: ck.secs + pendSecs, partial: this.partialChars(book, ch, charsIn / totalChars) });
      if (pendSecs >= CHECK_SECS && i + 1 < chunks.length) await checkpoint(i + 1);
      else await U.tick();
    }
    await checkpoint(chunks.length);
    if (ck.secs < 0.5) { await S.delParts(book.id, ch.n); ch.status = 'error'; ch.ck = null; ch.error = 'No se pudo generar audio de este capítulo.'; await S.saveBook(book); this.emit('chapter', { book, ch }); return; }
    const parts = await S.getParts(book.id, ch.n);
    const tags = { title: ch.title, artist: book.author, album: book.title, track: ch.n, total: book.chapters.length, genre: 'Audiobook', lang: ISO3[book.lang] || '', comment: 'Creado con Audiolibros', cover: book.cover && book.cover.bytes ? { bytes: new Uint8Array(book.cover.bytes), mime: book.cover.mime } : null };
    const blob = M.assemble(enc.ext, parts, tags, rate);
    ch.crc = await U.crc32Blob(blob); ch.bytes = blob.size; ch.dur = ck.secs; ch.skipped = st.skipped;
    await S.putAudio(book.id, ch.n, blob); await S.delParts(book.id, ch.n);
    ch.status = 'done'; ch.ck = null; await S.saveBook(book);
    if (this.cps > 1 && !this.demo) { try { const prev = await S.setting('cps_' + this.engine.id, 0); await S.setSetting('cps_' + this.engine.id, prev ? prev * 0.5 + this.cps * 0.5 : this.cps); } catch (e) { /* nada */ } }
    this.emit('chapter', { book, ch });
  }
  partialChars(book, ch, frac) { let done = 0; book.chapters.forEach(c => { if (c.status === 'done') done += c.chars; }); return done + ch.chars * frac; }
}
Q.Runner = Runner;

/* ---- salidas: un capítulo o todo el libro en ZIP ---- */
Q.chapterFile = async function (book, ch) {
  const blob = await S.getAudio(book.id, ch.n); if (!blob) throw new Error('El capítulo todavía no está generado.');
  return { blob, name: AB.book.fileName(ch.n, book.chapters.length, ch.title, ch.ext || 'mp3') };
};
Q.zipBook = async function (book, progress) {
  const files = []; let i = 0; const list = book.chapters.filter(c => c.status === 'done');
  if (!list.length) throw new Error('No hay capítulos terminados.');
  for (const ch of list) {
    const b = await S.getAudio(book.id, ch.n); if (!b) continue;
    files.push({ name: U.safeName(book.title) + '/' + AB.book.fileName(ch.n, book.chapters.length, ch.title, ch.ext || 'mp3'), data: b, size: b.size, crc: ch.crc });
    if (progress) progress(++i / list.length);
  }
  return U.zipBlob(files);
};
Q.coverOf = book => book.cover && book.cover.bytes ? new Blob([book.cover.bytes], { type: book.cover.mime || 'image/jpeg' }) : null;
})(typeof window !== 'undefined' ? window : globalThis);

/* Audiolibros · interfaz */
(function (root) {
'use strict';
const AB = root.AB, U = AB.util, T = AB.text, S = AB.store, Q = AB.queue, B = AB.book, doc = root.document;
const DEMO = /[?&]demo=1/.test(root.location.search);
const $ = (s, r) => (r || doc).querySelector(s);
const A = AB.app = { draft: null, runner: null, live: null, engineProg: null, ui: {}, prefs: { gender: 'F', speed: 1, kbps: 64, announce: true, split: true, keepAwake: true }, installEvt: null, sample: null };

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
  check: '<path d="M5 12.5l5 5 9-10"/>', trash: '<path d="M3 6h18M8 6V4h8v2M6 6l1 14h10l1-14M10 11v6M14 11v6"/>', retry: '<path d="M3 12a9 9 0 1 0 3-6.7L3 8M3 3v5h5"/>', close: '<path d="M6 6l12 12M18 6L6 18"/>', back: '<path d="M15 5l-7 7 7 7"/>'
};
const ic = n => h('span', { html: '<svg viewBox="0 0 24 24" aria-hidden="true">' + P[n] + '</svg>', style: 'display:inline-flex' });
const num = (x, d) => x.toFixed(d == null ? 1 : d).replace('.', ',');
const view = () => $('#view');
function mount(...nodes) { const v = view(); v.replaceChildren(...nodes.flat().filter(Boolean)); root.scrollTo(0, 0); }
function toast(msg, ms) { const old = $('.toast'); old && old.remove(); const t = h('div', { class: 'toast', role: 'status', text: msg }); doc.body.appendChild(t); setTimeout(() => t.remove(), ms || 3200); }
function sheet(title, msg, buttons) {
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
  } catch (e) { return c; }
}
async function makeCover(title, author) {
  try {
    const W = 600, Hh = 800, cv = doc.createElement('canvas'); cv.width = W; cv.height = Hh; const g = cv.getContext('2d');
    const gr = g.createLinearGradient(0, 0, W, Hh); gr.addColorStop(0, '#5f86bf'); gr.addColorStop(1, '#2f4f7c'); g.fillStyle = gr; g.fillRect(0, 0, W, Hh);
    g.fillStyle = 'rgba(255,255,255,.12)'; g.fillRect(0, 0, 36, Hh);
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
const coverImg = (b, cls) => { const u = coverUrl(b); return u ? h('img', { class: 'cover ' + (cls || ''), src: u, alt: '' }) : h('div', { class: 'cover ' + (cls || '') }); };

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
      if ('mediaSession' in root.navigator) { root.navigator.mediaSession.metadata = new root.MediaMetadata({ title: 'Generando audiolibro…', artist: 'Audiolibros' }); }
    } catch (e) { /* sin permiso de audio: no pasa nada */ }
  },
  stop() { KA.on = false; try { KA.lock && KA.lock.release(); } catch (e) { /* nada */ } KA.lock = null; try { KA.audio && KA.audio.pause(); } catch (e) { /* nada */ } }
};
doc.addEventListener('visibilitychange', () => { if (!doc.hidden && KA.on && !KA.lock) KA.start(); });

/* ---------- reproductor ---------- */
const PL = A.player = { audio: null, url: null, book: null, ch: null };
function ensureAudio() { if (!PL.audio) { PL.audio = new Audio(); PL.audio.preload = 'auto'; PL.audio.addEventListener('timeupdate', playerTick); PL.audio.addEventListener('play', playerState); PL.audio.addEventListener('pause', playerState); PL.audio.addEventListener('ended', () => playNext()); } return PL.audio; }
async function playChapter(book, ch) {
  const f = await Q.chapterFile(book, ch).catch(e => { toast(e.message); return null; }); if (!f) return;
  const a = ensureAudio(); if (PL.url) URL.revokeObjectURL(PL.url); PL.url = URL.createObjectURL(f.blob); PL.book = book; PL.ch = ch; a.src = PL.url;
  try { await a.play(); } catch (e) { toast('Pulsa ▶ para reproducir.'); }
  if ('mediaSession' in root.navigator) {
    try { const art = coverUrl(book); root.navigator.mediaSession.metadata = new root.MediaMetadata({ title: ch.title, artist: book.author || 'Audiolibros', album: book.title, artwork: art ? [{ src: art, sizes: '600x800', type: book.cover.mime || 'image/jpeg' }] : [] });
      root.navigator.mediaSession.setActionHandler('play', () => a.play()); root.navigator.mediaSession.setActionHandler('pause', () => a.pause());
      root.navigator.mediaSession.setActionHandler('seekbackward', () => { a.currentTime = Math.max(0, a.currentTime - 15); }); root.navigator.mediaSession.setActionHandler('seekforward', () => { a.currentTime = Math.min(a.duration || 1e9, a.currentTime + 30); });
      root.navigator.mediaSession.setActionHandler('nexttrack', () => playNext()); } catch (e) { /* sin MediaSession */ }
  }
  renderPlayer();
}
async function playNext() { if (!PL.book) return; const b = await S.getBook(PL.book.id); const i = b.chapters.findIndex(c => c.n === PL.ch.n); const nx = b.chapters.slice(i + 1).find(c => c.status === 'done'); if (nx) playChapter(b, nx); else renderPlayer(); }
function renderPlayer() {
  let el = $('#player'); if (!PL.ch) { el && el.remove(); return; }
  if (!el) { el = h('div', { class: 'player', id: 'player', role: 'region', 'aria-label': 'Reproductor' }); doc.body.appendChild(el); }
  const a = PL.audio;
  el.replaceChildren(
    h('div', { class: 'row' }, h('button', { class: 'ibtn', id: 'pl-toggle', 'aria-label': a.paused ? 'Reproducir' : 'Pausar', onclick: () => (a.paused ? a.play() : a.pause()) }, ic(a.paused ? 'play' : 'pause')),
      h('div', { class: 'grow' }, h('div', { class: 'ttl', text: PL.ch.title }), h('div', { class: 'tiny muted', text: PL.book.title })),
      h('button', { class: 'ibtn plain', 'aria-label': 'Cerrar reproductor', onclick: () => { a.pause(); PL.ch = null; PL.book = null; renderPlayer(); } }, ic('close'))),
    h('input', { type: 'range', id: 'pl-seek', min: 0, max: 1000, value: 0, 'aria-label': 'Posición', oninput: e => { if (a.duration) a.currentTime = a.duration * e.target.value / 1000; } }),
    h('div', { class: 'tm' }, h('span', { id: 'pl-cur', text: '0:00' }), h('span', { id: 'pl-dur', text: '' })));
  playerTick();
}
function playerState() { const b = $('#pl-toggle'); if (b && PL.audio) { b.replaceChildren(ic(PL.audio.paused ? 'play' : 'pause')); b.setAttribute('aria-label', PL.audio.paused ? 'Reproducir' : 'Pausar'); } }
function playerTick() { const a = PL.audio; if (!a || !PL.ch) return; const s = $('#pl-seek'); if (s && a.duration && doc.activeElement !== s) s.value = Math.round(1000 * a.currentTime / a.duration); const c = $('#pl-cur'), d = $('#pl-dur'); if (c) c.textContent = U.fmtClock(a.currentTime); if (d && a.duration && isFinite(a.duration)) d.textContent = U.fmtClock(a.duration); }

/* ---------- navegación ---------- */
const TABS = [['nuevo', 'Nuevo', 'nuevo'], ['biblioteca', 'Biblioteca', 'lib'], ['ajustes', 'Ajustes', 'set']];
function parseRoute() { const m = (root.location.hash || '#/nuevo').replace(/^#\/?/, '').split('/'); return { name: m[0] || 'nuevo', id: m[1] ? decodeURIComponent(m[1]) : null }; }
function renderTabs(active) {
  const nav = $('#tabs'); const cur = { revision: 'nuevo', libro: 'biblioteca' }[active] || active;
  nav.replaceChildren(...TABS.map(t => h('button', { 'aria-current': t[0] === cur ? 'page' : null, onclick: () => { root.location.hash = '#/' + t[0]; } }, ic(t[2]), h('span', { text: t[1] }))));
}
async function route() {
  const r = parseRoute(); A.ui = {}; renderTabs(r.name); doc.title = 'Audiolibros';
  try {
    if (r.name === 'revision') { if (A.draft) return viewReview(); root.location.replace('#/nuevo'); return; }
    if (r.name === 'libro' && r.id) return await viewBook(r.id);
    if (r.name === 'biblioteca') return await viewLibrary();
    if (r.name === 'ajustes') return await viewSettings();
    return await viewHome();
  } catch (e) { mount(h('div', { class: 'card' }, h('div', { class: 'notice bad', text: 'Algo ha fallado: ' + (e && e.message || e) }))); }
}
root.addEventListener('hashchange', route);

/* ---------- INICIO ---------- */
async function viewHome(msg) {
  const fileInput = h('input', { type: 'file', id: 'file', class: 'sr', accept: '.pdf,.epub,.mobi,.azw,.azw3,.prc,.txt,application/pdf,application/epub+zip,text/plain', 'aria-label': 'Elegir libro', onchange: e => { const f = e.target.files && e.target.files[0]; e.target.value = ''; if (f) openFile(f); } });
  const drop = h('div', { class: 'drop', id: 'drop' }, h('div', { class: 'ic' }, ic('upload')), h('h3', { text: 'Elige un libro' }), h('p', { class: 'muted', style: 'margin:0', text: 'Lo convertiré en un audiolibro MP3, capítulo a capítulo.' }),
    h('div', { class: 'chips' }, ['PDF', 'EPUB', 'MOBI', 'AZW3', 'TXT'].map(x => h('span', { class: 'chip', text: x }))), h('button', { class: 'btn big', id: 'pick', onclick: () => fileInput.click() }, 'Elegir archivo'), fileInput);
  ['dragenter', 'dragover'].forEach(ev => drop.addEventListener(ev, e => { e.preventDefault(); drop.classList.add('over'); }));
  ['dragleave', 'drop'].forEach(ev => drop.addEventListener(ev, e => { e.preventDefault(); drop.classList.remove('over'); }));
  drop.addEventListener('drop', e => { const f = e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0]; if (f) openFile(f); });
  const books = await S.listBooks().catch(() => []); const cont = books.find(b => b.status !== 'done');
  const nodes = [h('div', { class: 'top' }, h('img', { src: 'icons/icon-180.png', alt: '' }), h('div', null, h('h1', { text: 'Audiolibros' }), h('p', { text: 'Tus libros en MP3, con voces naturales y gratuitas' })))];
  if (msg) nodes.push(h('div', { class: 'notice bad', id: 'homeerr', role: 'alert' }, h('span', { text: msg })), h('div', { class: 'gap' }));
  nodes.push(drop);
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
function readingUI(name) {
  const bar = h('div', { class: 'bar' }, h('i')), lbl = h('div', { class: 'small muted', id: 'readlbl', text: 'Abriendo…' });
  mount(h('div', { class: 'top' }, h('img', { src: 'icons/icon-180.png', alt: '' }), h('div', null, h('h1', { text: 'Leyendo el libro' }), h('p', { text: name }))), h('div', { class: 'card' }, h('div', { class: 'row' }, h('div', { class: 'spin' }), h('div', { class: 'grow' }, h('b', { text: 'Detectando capítulos y limpiando el texto…' }), lbl)), h('div', { class: 'gap' }), bar));
  return (d, t) => { const f = t ? d / t : 0; bar.firstChild.style.width = Math.round(f * 100) + '%'; lbl.textContent = Math.round(f * 100) + ' %'; };
}
async function openFile(file) {
  const prog = readingUI(file.name); A.reading = true;
  try {
    await U.tick();
    const book = await B.open(file, { progress: prog });
    let cover = book.cover ? await normalizeCover(book.cover) : null; if (!cover) cover = await makeCover(book.meta.title, book.meta.author); book.cover = cover;
    const sel = {}; book.chapters.forEach(c => { sel[c.id] = !c.front; });
    A.draft = { book, sel, titles: {}, o: { title: book.meta.title, author: book.meta.author, lang: book.meta.lang, gender: A.prefs.gender, voice: null, speed: A.prefs.speed, kbps: A.prefs.kbps, announce: A.prefs.announce, split: A.prefs.split } };
    A.draft.o.voice = AB.voiceFor(book.meta.lang, A.prefs.gender).key;
    A.reading = false; root.location.hash = '#/revision';
  } catch (e) { A.reading = false; A.draft = null; await viewHome((e && e.message) || 'No se pudo leer el archivo.'); }
}

/* ---------- REVISIÓN ---------- */
function makePlan() {
  const d = A.draft, chapters = d.book.chapters.map(c => Object.assign({}, c, { title: (d.titles[c.id] || c.title).trim() || c.title }));
  return B.plan({ chapters }, d.sel, { splitMax: d.o.split ? 45 * 60 * T.CPS : 0, speed: d.o.speed });
}
const voiceDownloaded = async v => DEMO || AB.assets.has(AB.voiceUrls(v).onnx, AB.CFG.cacheVoices);
async function viewReview() {
  const d = A.draft; if (!d) return; const book = d.book, o = d.o;
  const sumEl = h('div', { class: 'sum', id: 'sum' }), createBtn = h('button', { class: 'btn big', id: 'create', onclick: startBook }, 'Crear audiolibro');
  const updateSummary = async () => {
    const plan = makePlan(), secs = plan.reduce((n, c) => n + c.secs, 0), chars = plan.reduce((n, c) => n + c.chars, 0);
    createBtn.disabled = !plan.length;
    if (!plan.length) { sumEl.textContent = 'Selecciona al menos un capítulo'; return; }
    const wall = await Q.estimateWall(chars, 'piper');
    sumEl.textContent = plan.length + (plan.length === 1 ? ' capítulo · ' : ' capítulos · ') + U.fmtDur(secs) + ' de audio · generación ≈ ' + U.fmtDur(wall);
  };
  /* libro */
  const titleI = h('input', { class: 'inp', id: 'title', value: o.title, 'aria-label': 'Título', oninput: e => { o.title = e.target.value; } });
  const authI = h('input', { class: 'inp', id: 'author', value: o.author, placeholder: 'Autor (opcional)', 'aria-label': 'Autor', oninput: e => { o.author = e.target.value; } });
  const langSeg = h('div', { class: 'seg', role: 'group', 'aria-label': 'Idioma del libro' }, [['es', 'Español'], ['en', 'English']].map(l => h('button', { 'data-lang': l[0], 'aria-pressed': o.lang === l[0], onclick: () => { o.lang = l[0]; o.voice = AB.voiceFor(o.lang, o.gender).key; renderVoices(); [...langSeg.children].forEach(b => b.setAttribute('aria-pressed', b.dataset.lang === o.lang)); updateSummary(); } }, l[1])));
  const bookCard = h('div', { class: 'card' }, h('div', { class: 'bookhead' }, coverImg({ id: book.id, cover: book.cover }, ''), h('div', { class: 'grow' }, h('label', { class: 'field' }, h('span', { text: 'Título' }), titleI), h('label', { class: 'field' }, h('span', { text: 'Autor' }), authI))),
    h('div', { class: 'small muted', style: 'margin:6px 0 10px', text: book.format + ' · ' + U.fmtBytes(book.size) + (book.meta.langSure ? '' : ' · idioma sin confirmar') }), langSeg);
  /* voces */
  const voicesBox = h('div'), moreBox = h('div', { class: 'more' });
  const renderVoices = async () => {
    const lang = o.lang, F = AB.voiceFor(lang, 'F'), M = AB.voiceFor(lang, 'M'), items = [['F', F], ['M', M]];
    const cards = []; for (const it of items) {
      const v = it[1], sel = o.voice === v.key, dl = await voiceDownloaded(v);
      cards.push(h('div', { class: 'voice', role: 'radio', 'aria-checked': sel, tabindex: 0, 'data-g': it[0], 'data-key': v.key, onclick: () => pickVoice(v, it[0]), onkeydown: e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); pickVoice(v, it[0]); } } },
        h('span', { class: 'tag' + (dl ? '' : ' dl'), text: dl ? 'Descargada' : U.fmtBytes(v.size) }), h('div', { class: 'av', text: it[0] === 'F' ? '♀' : '♂', style: 'font-size:24px;font-weight:700' }), h('b', { text: it[0] === 'F' ? 'Voz femenina' : 'Voz masculina' }), h('div', { class: 'nt', text: v.note + ' · ' + v.label.split('·')[1].trim() }),
        h('button', { class: 'play', 'aria-label': 'Escuchar muestra de ' + v.label, onclick: e => { e.stopPropagation(); playSample(v, e.currentTarget); } }, h('span', { html: '<svg viewBox="0 0 24 24"><path d="M7 4.5l13 7.5-13 7.5z"/></svg>' }), 'Probar voz')));
    }
    voicesBox.replaceChildren(h('div', { class: 'voices', role: 'radiogroup', 'aria-label': 'Voz' }, cards));
    const others = AB.VOICES.filter(v => v.lang === lang && v.key !== F.key && v.key !== M.key);
    moreBox.replaceChildren(...(others.length ? [h('button', { class: 'btn sec sm', id: 'morev', 'aria-expanded': !!d.more, onclick: () => { d.more = !d.more; renderVoices(); } }, d.more ? 'Menos voces' : 'Más voces (' + others.length + ')')].concat(d.more ? others.map(v => h('button', { class: 'vrow', role: 'radio', 'aria-checked': o.voice === v.key, onclick: () => pickVoice(v, v.gender) }, h('span', { class: 'dot' }), h('span', { class: 'grow' }, h('b', { text: v.label }), h('div', { class: 'small muted', text: v.note + ' · ' + U.fmtBytes(v.size) })), h('span', { class: 'play', style: 'color:var(--accent);font-weight:600;font-size:13px', onclick: e => { e.stopPropagation(); playSample(v, e.currentTarget); }, text: '▶ Muestra' }))) : []) : []));
  };
  A.refreshVoices = renderVoices;
  const pickVoice = (v, g) => { o.voice = v.key; o.gender = g; A.prefs.gender = g; savePrefs(); renderVoices(); };
  /* audio */
  const speedLbl = h('span', { id: 'speedlbl', text: num(o.speed, 2) + '×' });
  const speed = h('input', { type: 'range', id: 'speed', min: 0.8, max: 1.25, step: 0.05, value: o.speed, 'aria-label': 'Velocidad de lectura', oninput: e => { o.speed = +e.target.value; speedLbl.textContent = num(o.speed, 2) + '×'; A.prefs.speed = o.speed; updateSummary(); }, onchange: savePrefs });
  const Q3 = [[48, 'Compacta', '≈ 22 MB/h'], [64, 'Estándar', '≈ 29 MB/h'], [96, 'Alta', '≈ 43 MB/h']];
  const qSeg = h('div', { class: 'seg', role: 'group', 'aria-label': 'Calidad del MP3' }, Q3.map(q => h('button', { 'data-k': q[0], 'aria-pressed': o.kbps === q[0], onclick: () => { o.kbps = q[0]; A.prefs.kbps = q[0]; savePrefs(); [...qSeg.children].forEach(b => b.setAttribute('aria-pressed', +b.dataset.k === o.kbps)); qNote.textContent = Q3.find(x => x[0] === o.kbps)[2] + ' · ' + o.kbps + ' kbps, mono'; } }, q[1])));
  const qNote = h('div', { class: 'tiny muted', style: 'margin-top:6px', text: Q3.find(x => x[0] === o.kbps)[2] + ' · ' + o.kbps + ' kbps, mono' });
  const sw = (id, label, sub, key) => h('label', { class: 'switch' }, h('div', { class: 'grow' }, h('div', { text: label }), h('div', { class: 'tiny muted', text: sub })), h('input', { type: 'checkbox', id: id, checked: o[key], onchange: e => { o[key] = e.target.checked; A.prefs[key] = o[key]; savePrefs(); updateSummary(); } }));
  const audioCard = h('div', { class: 'card' }, h('div', { class: 'sliderhead' }, h('span', { text: 'Velocidad de lectura' }), speedLbl), speed, h('div', { class: 'gap' }), h('div', { class: 'small', style: 'font-weight:600;margin-bottom:6px', text: 'Calidad del MP3' }), qSeg, qNote, h('div', { class: 'gap' }),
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
  mount(h('a', { class: 'back', href: '#/nuevo', 'aria-label': 'Cambiar de libro' }, ic('back'), 'Cambiar libro'), warn, bookCard,
    h('h2', { text: 'Voz' }), voicesBox, moreBox, h('div', { class: 'notice', style: 'margin-top:10px' }, h('span', { text: 'Voces gratuitas de código abierto. Se descargan una vez y funcionan sin conexión.' })),
    h('h2', { text: 'Audio' }), audioCard,
    h('h2', { text: 'Capítulos (' + book.chapters.length + ')' }), h('div', { class: 'row', style: 'margin:0 4px 8px' }, h('button', { class: 'btn sec sm', id: 'selall', onclick: () => setAll(true) }, 'Todos'), h('button', { class: 'btn sec sm', id: 'selnone', onclick: () => setAll(false) }, 'Ninguno'), h('span', { class: 'tiny muted grow', text: 'Toca un título para cambiarle el nombre.' })),
    h('div', { class: 'card', style: 'padding:6px 12px' }, list), h('div', { class: 'pad-sticky' }),
    h('div', { class: 'sticky' }, h('div', { class: 'in' }, sumEl, createBtn)));
  renderList(); renderVoices(); updateSummary();
}

/* muestras de voz */
const SAMPLE = { es: 'Hola, soy tu narrador. Así sonará tu libro: con calma, con claridad y a un ritmo natural.', en: 'Hello, I am your narrator. This is how your book will sound: calm, clear and natural.' };
async function sampleEngine(v, onp) {
  if (A.sample && A.sample.key === v.key && A.sample.engine.ready) return A.sample.engine;
  disposeSample(); const engine = await AB.loadEngine(v, onp, { demo: DEMO }); A.sample = { key: v.key, engine }; return engine;
}
function disposeSample() { if (A.sample) { try { A.sample.engine.dispose(); } catch (e) { /* nada */ } A.sample = null; } }
async function playSample(v, btn) {
  if (A.runner && A.runner.running) { toast('Pausa la generación para escuchar muestras.'); return; }
  if (btn.dataset.busy) return;
  if (!(await voiceDownloaded(v))) { const ok = await confirmSheet('Descargar la voz', 'Para escuchar la muestra hay que descargar la voz una vez (' + U.fmtBytes(v.size) + '). Se guarda en tu dispositivo y no se vuelve a descargar. Conviene usar Wi‑Fi.', 'Descargar y escuchar'); if (!ok) return; }
  btn.dataset.busy = '1'; const old = btn.innerHTML; btn.innerHTML = '<span class="spin" style="width:16px;height:16px;border-width:2px"></span> Preparando…';
  try {
    const eng = await sampleEngine(v, p => { btn.lastChild.textContent = ' ' + (p.got && p.total ? Math.round(100 * p.got / p.total) + ' %' : Math.round(p.frac * 100) + ' %'); });
    const pcm = await eng.synth(SAMPLE[v.lang] || SAMPLE.es, { speed: A.draft ? A.draft.o.speed : 1 });
    const blob = new Blob([U.wavBytes(U.floatToInt16(pcm), eng.rate)], { type: 'audio/wav' }); const a = new Audio(URL.createObjectURL(blob)); await a.play().catch(() => toast('Pulsa de nuevo para oír la muestra.'));
  } catch (e) { toast('No se pudo preparar la voz: ' + ((e && e.message) || e).slice(0, 220), 7000); }
  finally { btn.innerHTML = old; delete btn.dataset.busy; if (A.refreshVoices && parseRoute().name === 'revision') A.refreshVoices(); }
}

/* ---------- crear el audiolibro ---------- */
async function startBook() {
  const d = A.draft; if (!d) return; const plan = makePlan(); if (!plan.length) { toast('Selecciona al menos un capítulo.'); return; }
  if (A.runner && A.runner.running) { toast('Ya hay un libro generándose. Páusalo desde la Biblioteca.'); return; }
  const v = AB.voiceByKey(d.o.voice);
  if (!(await voiceDownloaded(v))) { const ok = await confirmSheet('Se descargará la voz', 'La voz «' + v.label + '» ocupa ' + U.fmtBytes(v.size) + ' y se descarga una sola vez. Conviene usar Wi‑Fi y mantener la aplicación abierta.', 'Continuar'); if (!ok) return; }
  const btn = $('#create'); if (btn) { btn.disabled = true; btn.textContent = 'Preparando…'; }
  disposeSample();
  const book = d.book; book.id = U.uid();
  const rec = Q.newBook(book, plan, { title: d.o.title.trim() || book.meta.title, author: d.o.author.trim(), lang: d.o.lang, voice: d.o.voice, speed: d.o.speed, kbps: d.o.kbps, announce: d.o.announce });
  rec.cover = book.cover;
  for (const c of plan) await S.putText(rec.id, c.n, c.text);
  await S.saveBook(rec); S.persist();
  A.draft = null; root.location.hash = '#/libro/' + rec.id; setTimeout(() => runBook(rec.id), 50);
}
function runBook(id) {
  if (A.runner && A.runner.running) { toast('Ya hay un libro generándose.'); return; }
  if (!A.runner) A.runner = new Q.Runner({ demo: DEMO, on: onRunner });
  A.live = null; A.engineProg = null; KA.start();
  A.runner.run(id).then(() => { KA.stop(); }).catch(() => KA.stop());
}
function pauseBook() { if (A.runner && A.runner.running) { A.runner.pause(); const b = $('#mainact'); if (b) { b.disabled = true; b.textContent = 'Pausando…'; } } }

/* ---------- LIBRO (generación y descargas) ---------- */
function statusOf(b) {
  if (b.status === 'done') return 'done'; if (b.status === 'error') return 'error';
  const live = A.runner && A.runner.running && A.runner.bookId === b.id;
  if (b.status === 'running') return live ? 'run' : 'paused';
  return b.status === 'idle' ? (live ? 'run' : 'idle') : 'paused';
}
const pill = b => { const s = statusOf(b); return h('span', { class: 'pill ' + ({ run: 'run', done: 'ok', error: 'bad', paused: 'warn', idle: '' }[s]), text: { run: 'Generando', done: 'Terminado', error: 'Error', paused: 'En pausa', idle: 'Pendiente' }[s] }); };
async function viewBook(id) {
  const book = await S.getBook(id); if (!book) { root.location.replace('#/biblioteca'); return; }
  A.ui = { id, book, rows: {} }; const u = A.ui;
  u.title = h('h1', { text: book.title, style: 'font-size:21px;margin:0' });
  u.head = h('div', { class: 'status' }); u.bar = h('div', { class: 'bar', role: 'progressbar', 'aria-valuemin': 0, 'aria-valuemax': 100 }, h('i')); u.eta = h('div', { class: 'small muted', style: 'margin-top:8px' }); u.engine = h('div', { class: 'hidden', style: 'margin-top:12px' }); u.actions = h('div', { class: 'row', style: 'margin-top:14px;flex-wrap:wrap' }); u.err = h('div'); u.keep = h('div');
  const top = h('div', { class: 'card' }, h('div', { class: 'bookhead' }, coverImg(book, 'md'), h('div', { class: 'grow' }, u.title, h('div', { class: 'small muted', text: (book.author ? book.author + ' · ' : '') + AB.voiceByKey(book.voice).label }), u.pillBox = h('div', { style: 'margin-top:6px' }, pill(book)))),
    h('div', { class: 'gap' }), u.head, u.bar, u.eta, u.engine, u.err, u.actions, u.keep);
  u.list = h('div', { class: 'card', style: 'padding:6px 12px' });
  mount(h('a', { class: 'back', href: '#/biblioteca' }, ic('back'), 'Biblioteca'), top, h('h2', { text: 'Capítulos' }), u.list, h('div', { class: 'gap' }),
    h('button', { class: 'btn danger sm', id: 'delbook', onclick: () => deleteBook(book) }, ic('trash'), 'Eliminar este libro'));
  renderBookHead(); renderRows();
}
function liveFraction(b) { const t = Q.totals(b); let part = t.done; if (A.live && A.live.bookId === b.id) part = Math.max(t.done, A.live.partial); return t.chars ? Math.min(1, part / t.chars) : 0; }
function renderBookHead() {
  const u = A.ui; if (!u.book) return; const b = u.book, s = statusOf(b), t = Q.totals(b), frac = liveFraction(b);
  const cur = b.chapters.find(c => c.status === 'working') || b.chapters.find(c => c.status !== 'done');
  u.pillBox && u.pillBox.replaceChildren(pill(b)); u.bar.firstChild.style.width = Math.round(frac * 100) + '%'; u.bar.classList.toggle('ok', s === 'done'); u.bar.setAttribute('aria-valuenow', Math.round(frac * 100));
  const ep = A.engineProg, engineBusy = s === 'run' && ep && ep.frac < 1 && !(A.live && A.live.bookId === b.id);
  let st = '';
  if (s === 'done') st = '¡Listo! ' + t.ready + ' capítulos · ' + U.fmtDur(t.dur) + ' · ' + U.fmtBytes(t.bytes);
  else if (s === 'run') st = engineBusy ? 'Preparando la voz…' : 'Generando el capítulo ' + (cur ? cur.n : b.chapters.length) + ' de ' + b.chapters.length;
  else if (s === 'error') st = 'Se ha detenido';
  else if (s === 'paused') st = 'En pausa' + (t.ready ? ' · ' + t.ready + ' de ' + b.chapters.length + ' capítulos' : '');
  else st = 'Listo para empezar';
  u.head.replaceChildren(...[s === 'run' ? h('div', { class: 'spin' }) : null, h('div', { class: 'grow' }, h('div', { class: 'stat', id: 'stat', text: st }), h('div', { class: 'tiny muted', text: Math.round(frac * 100) + ' % · ' + t.ready + ' de ' + b.chapters.length + ' capítulos listos' }))].filter(Boolean));
  let eta = ''; if (s === 'run' && frac < 0.995 && A.live && A.live.cps > 0 && A.live.bookId === b.id && A.live.n >= 3) eta = 'Quedan unos ' + U.fmtDur((t.chars - A.live.partial) / A.live.cps) + ' (estimación)'; u.eta.textContent = eta; u.eta.classList.toggle('hidden', !eta);
  if (engineBusy) { u.engine.classList.remove('hidden'); u.engine.replaceChildren(h('div', { class: 'small', text: ep.stage + (ep.got ? ' ' + U.fmtBytes(ep.got) + ' de ' + U.fmtBytes(ep.total || 0) : '') }), h('div', { class: 'bar', style: 'margin-top:6px' }, h('i', { style: 'width:' + Math.round(ep.frac * 100) + '%' }))); } else u.engine.classList.add('hidden');
  u.err.replaceChildren(...(s === 'error' || (b.error && s !== 'done' && s !== 'run') ? [h('div', { class: 'notice bad', role: 'alert', style: 'margin-top:12px' }, h('div', null, h('div', { text: b.error || 'Error desconocido.' }), h('a', { href: '#/ajustes', class: 'small', text: 'Abrir diagnóstico en Ajustes' })))] : []));
  const acts = [];
  if (s === 'run') acts.push(h('button', { class: 'btn', id: 'mainact', onclick: pauseBook }, ic('pause'), 'Pausar'));
  else if (s !== 'done') acts.push(h('button', { class: 'btn', id: 'mainact', onclick: () => runBook(b.id) }, ic('play'), s === 'paused' || t.ready || b.chapters.some(c => c.ck) ? 'Reanudar' : 'Empezar'));
  if (t.ready) { acts.push(h('button', { class: 'btn' + (s === 'done' ? '' : ' sec'), id: 'zipbtn', onclick: () => downloadZip(b) }, ic('dl'), 'Descargar todo (.zip)')); }
  u.actions.replaceChildren(...acts);
  u.keep.replaceChildren(...(s === 'run' ? [h('div', { class: 'notice', style: 'margin-top:12px' }, h('span', { html: 'Mantén esta pantalla abierta' + (A.prefs.keepAwake ? ' (evito que se apague)' : '') + '. Si se interrumpe, <b>Reanudar</b> continúa desde donde se quedó.' }))] : []));
}
function rowFor(b, c) {
  const s = c.status, cls = 'crow ' + s, acts = h('div', { class: 'acts' }), meta = h('div', { class: 'm' });
  if (s === 'done') { meta.textContent = U.fmtClock(c.dur) + ' · ' + U.fmtBytes(c.bytes) + (c.skipped ? ' · ' + c.skipped + ' fragmento(s) omitido(s)' : '');
    acts.append(h('button', { class: 'ibtn', 'aria-label': 'Reproducir ' + c.title, 'data-act': 'play', onclick: () => playChapter(b, c) }, ic('play')),
      h('button', { class: 'ibtn', 'aria-label': 'Descargar ' + c.title, 'data-act': 'dl', onclick: async () => { const f = await Q.chapterFile(b, c); download(f.blob, f.name); } }, ic('dl')));
    if (root.navigator.canShare && root.navigator.share && isIOS()) acts.append(h('button', { class: 'ibtn', 'aria-label': 'Compartir ' + c.title, 'data-act': 'share', onclick: async () => { const f = await Q.chapterFile(b, c); share(f.blob, f.name, c.title); } }, ic('share')));
  } else if (s === 'working') { meta.textContent = c.ck && c.ck.chunk ? 'En curso…' : 'Preparando…'; }
  else if (s === 'error') { meta.textContent = c.error || 'Error'; acts.append(h('button', { class: 'ibtn', 'aria-label': 'Reintentar', onclick: () => runBook(b.id) }, ic('retry'))); }
  else meta.textContent = '≈ ' + U.fmtDur(c.secs) + ' · pendiente';
  const bar = h('div', { class: 'bar' + (s === 'working' ? '' : ' hidden') }, h('i'));
  const el = h('div', { class: cls, 'data-n': c.n }, h('div', { class: 'n' }, s === 'done' ? ic('check') : String(c.n)), h('div', { class: 't' }, h('b', { text: c.title }), meta, bar), acts);
  A.ui.rows[c.n] = { el, bar, meta }; return el;
}
function renderRows() { const u = A.ui; if (!u.book) return; u.list.replaceChildren(...u.book.chapters.map(c => rowFor(u.book, c))); }
async function downloadZip(b) {
  const btn = $('#zipbtn'); const t = Q.totals(b);
  if (t.bytes > 600e6 && !(await confirmSheet('Archivo muy grande', 'El ZIP ocupará unos ' + U.fmtBytes(t.bytes) + '. En algunos móviles puede fallar por falta de memoria; si ocurre, descarga los capítulos uno a uno. ¿Continuar?', 'Continuar'))) return;
  if (btn) { btn.disabled = true; btn.lastChild.textContent = 'Preparando… 0 %'; }
  try { const z = await Q.zipBook(b, f => { if (btn) btn.lastChild.textContent = 'Preparando… ' + Math.round(f * 100) + ' %'; }); const name = U.safeName(b.title) + '.zip'; if (isIOS() && canShareFile(z, name)) await share(z, name, b.title); else download(z, name); }
  catch (e) { toast('No se pudo crear el ZIP: ' + e.message, 6000); }
  finally { renderBookHead(); }
}
async function deleteBook(b) {
  if (A.runner && A.runner.running && A.runner.bookId === b.id) { toast('Pausa la generación antes de eliminar el libro.'); return; }
  if (!(await confirmSheet('¿Eliminar «' + b.title + '»?', 'Se borran sus MP3 guardados en este dispositivo. Los archivos que ya hayas descargado no se tocan.', 'Eliminar', true))) return;
  if (PL.book && PL.book.id === b.id) { PL.audio.pause(); PL.ch = null; PL.book = null; renderPlayer(); }
  await S.deleteBook(b.id); toast('Libro eliminado.'); root.location.hash = '#/biblioteca';
}

/* eventos de la cola */
let lastPaint = 0;
function onRunner(e) {
  const u = A.ui;
  if (e.type === 'engine') { A.engineProg = e; if (u.book) renderBookHead(); return; }
  if (e.type === 'state') { if (u.book && u.id === e.book.id) { u.book = e.book; renderBookHead(); } if (parseRoute().name === 'biblioteca') viewLibrary(); return; }
  if (e.type === 'chapter') { if (u.book && u.id === e.book.id) { u.book = e.book; const old = u.rows[e.ch.n]; const nu = rowFor(e.book, e.ch); if (old && old.el.parentNode) old.el.replaceWith(nu); renderBookHead(); } return; }
  if (e.type === 'progress') {
    A.live = { bookId: e.book.id, partial: e.partial, cps: e.cps, n: (A.live && A.live.bookId === e.book.id ? A.live.n : 0) + 1, chapter: e.ch.n };
    const now = performance.now(); if (now - lastPaint < 250) return; lastPaint = now;
    if (u.book && u.id === e.book.id) { const r = u.rows[e.ch.n]; if (r) { r.bar.classList.remove('hidden'); r.bar.firstChild.style.width = Math.round(e.frac * 100) + '%'; r.meta.textContent = 'Generando… ' + Math.round(e.frac * 100) + ' % · ' + U.fmtClock(e.audioSecs) + ' de audio'; } u.book = e.book; renderBookHead(); }
    doc.title = Math.round(liveFraction(e.book) * 100) + ' % · Audiolibros'; return;
  }
  if (e.type === 'done') { toast('¡Audiolibro terminado! Ya puedes descargarlo.', 5000); doc.title = 'Audiolibros'; if (u.book && u.id === e.book.id) { u.book = e.book; renderBookHead(); } return; }
  if (e.type === 'error') { toast('Se detuvo: ' + String(e.message).slice(0, 140), 7000); if (u.book) S.getBook(u.id).then(b => { if (b) { u.book = b; renderBookHead(); } }); }
}

/* ---------- BIBLIOTECA ---------- */
async function viewLibrary() {
  const books = await S.listBooks();
  if (parseRoute().name !== 'biblioteca') return;
  const nodes = [h('div', { class: 'top' }, h('div', null, h('h1', { text: 'Biblioteca' }), h('p', { text: books.length ? books.length + (books.length === 1 ? ' libro' : ' libros') + ' en este dispositivo' : 'Aquí aparecerán tus audiolibros' })))];
  if (!books.length) nodes.push(h('div', { class: 'card empty' }, h('div', { class: 'ic' }, ic('lib')), h('b', { text: 'Todavía no hay audiolibros' }), h('p', { text: 'Convierte tu primer libro y lo tendrás aquí, listo para escuchar o descargar.' }), h('button', { class: 'btn', onclick: () => { root.location.hash = '#/nuevo'; } }, 'Elegir un libro')));
  books.forEach(b => { const t = Q.totals(b); nodes.push(h('button', { class: 'card lib', 'data-id': b.id, style: 'display:flex;margin-bottom:10px', onclick: () => { root.location.hash = '#/libro/' + b.id; } }, coverImg(b, 'sm'), h('div', { class: 'grow t' }, h('b', { text: b.title }), h('div', { class: 'small muted', text: (b.author ? b.author + ' · ' : '') + t.ready + ' de ' + b.chapters.length + ' capítulos' + (t.dur ? ' · ' + U.fmtDur(t.dur) : '') }), h('div', { style: 'margin-top:6px' }, pill(b), b.status === 'running' && !(A.runner && A.runner.running) ? h('span', { class: 'tiny muted', text: '  interrumpido' }) : null)))); });
  mount(nodes);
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
  const seen = {}, vrows = [];
  for (const v of AB.VOICES) { if (seen[v.model]) continue; seen[v.model] = 1; const dl = await voiceDownloaded(v); const names = AB.VOICES.filter(x => x.model === v.model).map(x => x.label).join(' / ');
    vrows.push(h('div', { class: 'kv' }, h('span', { text: names }), h('span', null, dl && !DEMO ? h('button', { class: 'btn sec sm', 'data-model': v.model, onclick: async () => { if (await confirmSheet('¿Borrar la voz?', 'Se borra de este dispositivo (' + U.fmtBytes(v.size) + '). Podrás volver a descargarla.', 'Borrar', true)) { const u = AB.voiceUrls(v); await AB.assets.remove(u.onnx, AB.CFG.cacheVoices); await AB.assets.remove(u.json, AB.CFG.cacheVoices); disposeSample(); viewSettings(); } } }, 'Borrar · ' + U.fmtBytes(v.size)) : U.fmtBytes(v.size) + (dl ? '' : ' · sin descargar')))); }
  nodes.push(h('h2', { text: 'Voces en este dispositivo' }), h('div', { class: 'card' }, vrows));
  /* almacenamiento */
  const frac = use.quota ? use.used / use.quota : 0;
  nodes.push(h('h2', { text: 'Almacenamiento' }), h('div', { class: 'card' }, h('div', { class: 'kv' }, h('span', { text: 'Usado' }), h('span', { text: use.quota ? U.fmtBytes(use.used) + ' de ' + U.fmtBytes(use.quota) : 'sin datos' })), use.quota ? h('div', { class: 'bar' }, h('i', { style: 'width:' + Math.min(100, Math.max(1, Math.round(frac * 100))) + '%' })) : null,
    h('div', { class: 'gap' }), h('label', { class: 'switch' }, h('div', { class: 'grow' }, h('div', { text: 'Mantener despierto al generar' }), h('div', { class: 'tiny muted', text: 'Evita que el móvil se bloquee mientras se crea el audiolibro.' })), h('input', { type: 'checkbox', id: 'keepawake', checked: A.prefs.keepAwake, onchange: e => { A.prefs.keepAwake = e.target.checked; savePrefs(); } })),
    h('button', { class: 'btn danger sm', id: 'wipe', style: 'margin-top:10px', onclick: async () => { if (A.runner && A.runner.running) { toast('Pausa la generación primero.'); return; } if (await confirmSheet('¿Borrar todo?', 'Se eliminan todos los libros y MP3 guardados en este dispositivo. Las voces descargadas se conservan.', 'Borrar todo', true)) { await S.wipe(); A._cu = {}; toast('Datos borrados.'); viewSettings(); } } }, ic('trash'), 'Borrar libros y audios')));
  /* diagnóstico */
  const dl = h('ul', { class: 'diag', id: 'diaglist' }); let report = '';
  const dbtn = h('button', { class: 'btn sec', id: 'diagbtn', onclick: async () => { dbtn.disabled = true; dl.replaceChildren(); report = await runDiag(dl); dbtn.disabled = false; copyBtn.classList.remove('hidden'); } }, 'Comprobar mi dispositivo y la conexión');
  const copyBtn = h('button', { class: 'btn sec sm hidden', style: 'margin-top:10px', onclick: async () => { try { await root.navigator.clipboard.writeText(report); toast('Informe copiado.'); } catch (e) { toast('No se pudo copiar.'); } } }, 'Copiar informe');
  nodes.push(h('h2', { text: 'Diagnóstico' }), h('div', { class: 'card' }, h('p', { class: 'small muted', style: 'margin:0 0 10px', text: 'Comprueba que el navegador y las librerías de voz y MP3 se pueden cargar. Útil si la voz no arranca.' }), dbtn, dl, copyBtn));
  /* licencias */
  nodes.push(h('h2', { text: 'Información' }), h('details', { class: 'card' }, h('summary', { text: 'Licencias y créditos' }), h('p', { class: 'small muted', html: 'Voces: <b>Piper</b> (rhasspy/piper-voices en Hugging Face), motor <b>espeak-ng</b> (GPL-3.0) y <b>ONNX Runtime Web</b> (MIT), cargados desde su CDN sin modificar. Codificador MP3: <b>lamejs</b> (LGPL-3.0). Lector de PDF: <b>pdf.js</b> (Apache-2.0). Cada voz tiene su propia licencia de conjunto de datos (algunas, como «en_US-ryan», solo para uso no comercial); comprueba la ficha de la voz si vas a publicar los audios.' })),
    h('div', { class: 'card', style: 'margin-top:10px' }, h('div', { class: 'kv' }, h('span', { text: 'Versión' }), h('span', { text: AB.CFG.version })), h('div', { class: 'kv' }, h('span', { text: 'Motor de voz' }), h('span', { text: DEMO ? 'demostración' : 'Piper (local)' })), h('div', { class: 'kv' }, h('span', { text: 'Guardado de audio' }), h('span', { text: S.binMode === 'blob' ? 'normal' : 'compatible' }))),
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
  add(root.indexedDB ? 'ok' : 'no', 'Guardado de datos (IndexedDB)', S.binMode === 'blob' ? '' : 'modo compatible');
  add(root.caches ? 'ok' : 'no', 'Caché de voces (Cache API)');
  add(root.WebAssembly ? 'ok' : 'no', 'WebAssembly');
  try { const simd = root.WebAssembly && WebAssembly.validate(new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 96, 0, 1, 123, 3, 2, 1, 0, 10, 10, 1, 8, 0, 65, 0, 253, 15, 253, 98, 11])); add(simd ? 'ok' : 'wa', 'WebAssembly SIMD', simd ? '' : 'sin SIMD la voz irá más lenta'); } catch (e) { add('wa', 'WebAssembly SIMD', 'no se pudo comprobar'); }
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

/* ---------- arranque ---------- */
async function init() {
  if (DEMO) { doc.body.appendChild(h('div', { class: 'demo', text: 'Modo demostración: voz simulada (solo pruebas)' })); doc.body.style.paddingTop = '20px'; }
  if (!root.indexedDB || !root.WebAssembly) { mount(h('div', { class: 'card' }, h('div', { class: 'notice bad', text: 'Este navegador no es compatible (faltan IndexedDB o WebAssembly). Usa Safari 15 o superior, o Chrome actualizado.' }))); return; }
  await loadPrefs();
  try { await S.open(); const books = await S.listBooks(); for (const b of books) if (b.status === 'running') { b.status = 'paused'; await S.saveBook(b); } } catch (e) { /* se mostrará al abrir */ }
  if ('serviceWorker' in root.navigator && !DEMO_NOSW()) root.navigator.serviceWorker.register('sw.js').catch(() => {});
  if (!root.location.hash) root.history.replaceState(null, '', '#/nuevo');
  route();
}
function DEMO_NOSW() { return /[?&]nosw=1/.test(root.location.search); }
doc.addEventListener('DOMContentLoaded', init);
if (doc.readyState !== 'loading') init();
})(window);
