import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const U = 0;
const F = 1;
const E = 2;
const PROBE_CAP = 70000;

function parseClue(s) {
  if (s === '0' || s === '') return [];
  return s.split(' ').map(Number);
}

function readPuzzle(text) {
  const lines = text.split('\n');
  if (lines.length > 0 && lines[lines.length - 1] === '') lines.pop();
  const wh = lines[0].split(' ');
  const w = Number(wh[0]);
  const h = Number(wh[1]);
  const rows = [];
  for (let y = 0; y < h; y++) rows.push(parseClue(lines[1 + y]));
  const cols = [];
  for (let x = 0; x < w; x++) cols.push(parseClue(lines[1 + h + x]));
  return { w, h, rows, cols };
}

function gridText(g, w, h) {
  const out = [];
  for (let y = 0; y < h; y++) {
    let s = '';
    for (let x = 0; x < w; x++) s += g[y * w + x] === F ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

function spanOf(clues) {
  if (clues.length === 0) return 0;
  let s = clues.length - 1;
  for (let i = 0; i < clues.length; i++) s += clues[i];
  return s;
}

const POOL_N = 80;
const POOL_K = 48;
const Lpool = new Uint8Array((POOL_N + 1) * (POOL_K + 1));
const Rpool = new Uint8Array((POOL_N + 1) * (POOL_K + 1));
const prefPool = new Uint16Array(POOL_N + 1);
const canFpool = new Uint8Array(POOL_N);
const canEpool = new Uint8Array(POOL_N);
const lineBuf = new Int8Array(POOL_N);

function prepEmpty(cells, n) {
  prefPool[0] = 0;
  for (let i = 0; i < n; i++) prefPool[i + 1] = prefPool[i] + (cells[i] === E ? 1 : 0);
  return prefPool;
}

function reach(cells, clues, n, pref, L, R) {
  const k = clues.length;
  const st = k + 1;
  L.fill(0);
  R.fill(0);
  L[0] = 1;
  for (let i = 0; i <= n; i++) {
    const base = i * st;
    for (let j = 0; j <= k; j++) {
      if (L[base + j] === 0) continue;
      if (i < n && cells[i] !== F) L[(i + 1) * st + j] = 1;
      if (j < k) {
        const end = i + clues[j];
        if (end <= n && pref[end] === pref[i]) {
          if (end === n) L[n * st + j + 1] = 1;
          else if (cells[end] !== F) L[(end + 1) * st + j + 1] = 1;
        }
      }
    }
  }
  R[n * st + k] = 1;
  for (let i = n; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      if (i < n && cells[i] !== F && R[(i + 1) * st + j] === 1) R[i * st + j] = 1;
      if (j < k) {
        const end = i + clues[j];
        if (end <= n && pref[end] === pref[i]) {
          if (end === n && R[n * st + j + 1] === 1) R[i * st + j] = 1;
          else if (end < n && cells[end] !== F && R[(end + 1) * st + j + 1] === 1) R[i * st + j] = 1;
        }
      }
    }
  }
  return L[n * st + k] === 1;
}

function solveLine(cells, clues, n) {
  let unk = 0;
  let filled = 0;
  let empty = 0;
  for (let i = 0; i < n; i++) {
    if (cells[i] === U) unk++;
    else if (cells[i] === F) filled++;
    else empty++;
  }
  let need = 0;
  for (let i = 0; i < clues.length; i++) need += clues[i];
  if (filled > need || filled + (n - filled - empty) < need || spanOf(clues) > n) return -1;
  if (unk === 0) {
    let bi = 0;
    let run = 0;
    for (let i = 0; i < n; i++) {
      if (cells[i] === F) run++;
      else if (run > 0) {
        if (bi >= clues.length || clues[bi] !== run) return -1;
        bi++;
        run = 0;
      }
    }
    if (run > 0) {
      if (bi >= clues.length || clues[bi] !== run) return -1;
      bi++;
    }
    return bi === clues.length ? 0 : -1;
  }
  const k = clues.length;
  const st = k + 1;
  const pref = prepEmpty(cells, n);
  const L = Lpool;
  const R = Rpool;
  if (!reach(cells, clues, n, pref, L, R)) return -1;
  const canF = canFpool;
  const canE = canEpool;
  for (let c = 0; c < n; c++) {
    canF[c] = 0;
    canE[c] = 0;
  }
  for (let i = 0; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      if (L[i * st + j] === 0) continue;
      if (i < n && cells[i] !== F && R[(i + 1) * st + j] === 1) canE[i] = 1;
      if (j < k) {
        const end = i + clues[j];
        if (end <= n && pref[end] === pref[i]) {
          let ok = 0;
          if (end === n && R[n * st + j + 1] === 1) ok = 1;
          else if (end < n && cells[end] !== F && R[(end + 1) * st + j + 1] === 1) ok = 1;
          if (ok === 1) {
            for (let c = i; c < end; c++) canF[c] = 1;
            if (end < n) canE[end] = 1;
          }
        }
      }
    }
  }
  let changed = 0;
  for (let c = 0; c < n; c++) {
    if (canF[c] === 0 && canE[c] === 0) return -1;
    if (cells[c] === U) {
      if (canF[c] === 1 && canE[c] === 0) {
        cells[c] = F;
        changed = 1;
      } else if (canE[c] === 1 && canF[c] === 0) {
        cells[c] = E;
        changed = 1;
      }
    }
  }
  return changed;
}

function propagate(g, p, seedR, seedC) {
  const w = p.w;
  const h = p.h;
  const rin = new Uint8Array(h);
  const cin = new Uint8Array(w);
  const rq = [];
  const cq = [];
  for (let i = 0; i < seedR.length; i++) {
    const y = seedR[i];
    if (rin[y] === 0) {
      rin[y] = 1;
      rq.push(y);
    }
  }
  for (let i = 0; i < seedC.length; i++) {
    const x = seedC[i];
    if (cin[x] === 0) {
      cin[x] = 1;
      cq.push(x);
    }
  }
  const buf = lineBuf;
  while (rq.length > 0 || cq.length > 0) {
    if (rq.length > 0) {
      const y = rq.pop();
      rin[y] = 0;
      for (let x = 0; x < w; x++) buf[x] = g[y * w + x];
      const st = solveLine(buf, p.rows[y], w);
      if (st < 0) return false;
      if (st > 0) {
        for (let x = 0; x < w; x++) {
          if (buf[x] !== g[y * w + x]) {
            g[y * w + x] = buf[x];
            if (cin[x] === 0) {
              cin[x] = 1;
              cq.push(x);
            }
          }
        }
      }
    } else {
      const x = cq.pop();
      cin[x] = 0;
      for (let y = 0; y < h; y++) buf[y] = g[y * w + x];
      const st = solveLine(buf, p.cols[x], h);
      if (st < 0) return false;
      if (st > 0) {
        for (let y = 0; y < h; y++) {
          if (buf[y] !== g[y * w + x]) {
            g[y * w + x] = buf[y];
            if (rin[y] === 0) {
              rin[y] = 1;
              rq.push(y);
            }
          }
        }
      }
    }
  }
  return true;
}

function unknownCount(g) {
  let u = 0;
  for (let i = 0; i < g.length; i++) if (g[i] === U) u++;
  return u;
}

function probe(g, p, budget) {
  const w = p.w;
  const h = p.h;
  while (budget.n < PROBE_CAP && unknownCount(g) > 0) {
    const unk = [];
    for (let i = 0; i < g.length; i++) if (g[i] === U) unk.push(i);
    const fi = [];
    const fv = [];
    for (let k = 0; k < unk.length; k++) {
      if (budget.n >= PROBE_CAP) break;
      budget.n++;
      const i = unk[k];
      const y = (i / w) | 0;
      const x = i - y * w;
      const a = g.slice();
      a[i] = F;
      const okF = propagate(a, p, [y], [x]);
      const b = g.slice();
      b[i] = E;
      const okE = propagate(b, p, [y], [x]);
      if (!okF && !okE) return false;
      if (okF && !okE) {
        fi.push(i);
        fv.push(F);
      } else if (!okF && okE) {
        fi.push(i);
        fv.push(E);
      }
    }
    if (fi.length === 0) return true;
    const dr = [];
    const dc = [];
    const sr = new Uint8Array(h);
    const sc = new Uint8Array(w);
    for (let k = 0; k < fi.length; k++) {
      const i = fi[k];
      g[i] = fv[k];
      const y = (i / w) | 0;
      const x = i - y * w;
      if (sr[y] === 0) {
        sr[y] = 1;
        dr.push(y);
      }
      if (sc[x] === 0) {
        sc[x] = 1;
        dc.push(x);
      }
    }
    if (!propagate(g, p, dr, dc)) return false;
    if (fi.length < 12 && unknownCount(g) > 2800) return true;
  }
  return true;
}

function cellSearch(g, p, budget) {
  if (budget.n > 200000) return false;
  budget.n++;
  let idx = -1;
  let best = 1e9;
  const w = p.w;
  const h = p.h;
  for (let y = 0; y < h; y++) {
    let u = 0;
    let first = -1;
    for (let x = 0; x < w; x++) {
      if (g[y * w + x] === U) {
        u++;
        if (first < 0) first = y * w + x;
      }
    }
    if (u > 0 && u < best) {
      best = u;
      idx = first;
    }
  }
  for (let x = 0; x < w; x++) {
    let u = 0;
    let first = -1;
    for (let y = 0; y < h; y++) {
      if (g[y * w + x] === U) {
        u++;
        if (first < 0) first = y * w + x;
      }
    }
    if (u > 0 && u < best) {
      best = u;
      idx = first;
    }
  }
  if (idx < 0) return true;
  const y = (idx / w) | 0;
  const x = idx - y * w;
  const kids = [];
  for (let t = 0; t < 2; t++) {
    const c = g.slice();
    c[idx] = t === 0 ? F : E;
    if (propagate(c, p, [y], [x])) kids.push(c);
  }
  kids.sort((a, b) => unknownCount(a) - unknownCount(b));
  for (let i = 0; i < kids.length; i++) {
    if (cellSearch(kids[i], p, budget)) {
      g.set(kids[i]);
      return true;
    }
  }
  return false;
}

function canFinish(clues, bi, run, rem) {
  const k = clues.length;
  if (run > 0) {
    if (bi >= k || run > clues[bi]) return false;
    let need = clues[bi] - run;
    for (let j = bi + 1; j < k; j++) need += 1 + clues[j];
    return need <= rem;
  }
  let need = 0;
  for (let j = bi; j < k; j++) need += clues[j];
  if (k - bi > 1) need += k - bi - 1;
  return need <= rem;
}

function stepClue(clues, bi, run, place) {
  if (place === F) {
    if (bi >= clues.length) return null;
    const nr = run + 1;
    if (nr > clues[bi]) return null;
    return [bi, nr];
  }
  if (run > 0) {
    if (run !== clues[bi]) return null;
    return [bi + 1, 0];
  }
  return [bi, 0];
}

function rowDone(clues, bi, run) {
  if (run > 0) return bi === clues.length - 1 && run === clues[bi];
  return bi === clues.length;
}

function raster(p, g) {
  const w = p.w;
  const h = p.h;
  const need = [];
  for (let x = 0; x < w; x++) {
    let s = 0;
    for (let i = 0; i < p.cols[x].length; i++) s += p.cols[x][i];
    need.push(s);
  }
  const cbi = new Int16Array(w);
  const crun = new Int16Array(w);
  let nodes = 0;
  let solved = false;
  function rec(y, x, bi, run) {
    if (solved || nodes > 5000000) return;
    nodes++;
    if (y === h) {
      solved = true;
      return;
    }
    if (x === w) {
      if (!rowDone(p.rows[y], bi, run)) return;
      rec(y + 1, 0, 0, 0);
      return;
    }
    const fixed = g[y * w + x];
    const rem = w - x - 1;
    const crem = h - y - 1;
    const legal = [];
    const places = fixed === U ? [F, E] : [fixed];
    for (let pi = 0; pi < places.length; pi++) {
      const place = places[pi];
      const rs = stepClue(p.rows[y], bi, run, place);
      if (!rs || !canFinish(p.rows[y], rs[0], rs[1], rem)) continue;
      const cs = stepClue(p.cols[x], cbi[x], crun[x], place);
      if (!cs || !canFinish(p.cols[x], cs[0], cs[1], crem)) continue;
      legal.push([place, rs, cs]);
    }
    if (legal.length === 2) {
      let filled = 0;
      for (let yy = 0; yy < y; yy++) if (g[yy * w + x] === F) filled++;
      const prefer = filled + 0.5 < need[x] * ((y + 1) / h) ? F : E;
      if (legal[0][0] !== prefer) {
        const tmp = legal[0];
        legal[0] = legal[1];
        legal[1] = tmp;
      }
    }
    for (let li = 0; li < legal.length; li++) {
      const place = legal[li][0];
      const rs = legal[li][1];
      const cs = legal[li][2];
      const prev = g[y * w + x];
      const obi = cbi[x];
      const orun = crun[x];
      g[y * w + x] = place;
      cbi[x] = cs[0];
      crun[x] = cs[1];
      rec(y, x + 1, rs[0], rs[1]);
      if (solved) return;
      g[y * w + x] = prev;
      cbi[x] = obi;
      crun[x] = orun;
    }
  }
  const saved = g.slice();
  rec(0, 0, 0, 0);
  if (!solved) g.set(saved);
  return solved;
}

function solvePuzzle(p) {
  const g = new Int8Array(p.w * p.h);
  const seedR = [];
  const seedC = [];
  for (let y = 0; y < p.h; y++) seedR.push(y);
  for (let x = 0; x < p.w; x++) seedC.push(x);
  if (!propagate(g, p, seedR, seedC)) return g;
  if (unknownCount(g) === 0) return g;
  const budget = { n: 0 };
  if (unknownCount(g) > 40) probe(g, p, budget);
  const left = unknownCount(g);
  if (left > 0 && left <= 160) cellSearch(g, p, { n: 0 });
  else if (left > 160 && left <= 900 && p.w * p.h <= 2600) raster(p, g);
  return g;
}

function runAll() {
  for (const id of readdirSync(IN_DIR).sort()) {
    const puzzle = readPuzzle(readFileSync(join(IN_DIR, id, 'puzzle.txt'), 'utf8'));
    const grid = solvePuzzle(puzzle);
    mkdirSync(join(OUT_DIR, id), { recursive: true });
    writeFileSync(join(OUT_DIR, id, 'solution.txt'), gridText(grid, puzzle.w, puzzle.h));
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) runAll();

export { propagate, readPuzzle, solveLine, solvePuzzle, unknownCount, F, E, U };
