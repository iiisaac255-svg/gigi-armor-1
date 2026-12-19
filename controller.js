// gigi-isaac Armor controller v7 (battle.training s3 + urban preview)
// v6 + draft fix from 46-set replay analysis (2026-12-18): on s3 the old
// 2xMBT+APC draft (11/12 pts, APC ~5% of damage) lost the firepower race
// vs the 3xMBT meta (public elim 4W-14L vs 3xMBT), so s3 drafts 3xMBT.
// Urban preview keeps the exact v6 draft/tactics (2xMBT+APC capture weight
// locks hills there; new tactics tested slightly worse on urban).
// assignPenalty 34->0 (concentrate instead of splitting across objectives)
// and reloadMove 3 (reverse during reload, front armor to threat) both
// validated in self-play vs the v6 controller, not just house bots.
// CFG defaults = final; __CFG override only used by local A/B harness.
const CFG = Object.assign({face:2, reloadMove:3, target2:0, claim:0, chase:1, retreat:1, retreatHp:0.3,
  apcBack:0, mbtFront:0, assignPenalty:0, centreMul:0.7, apcCentre:0, mbtFlank:0, dispSpeed:1500, disp2:0,
  haltDist:20, haltReload:10, focusBonus:100, draft:12, firePosAll:0, ammoGo:2, leadCap:0, advance:0, drone1:0, losTarget:0, closeRev:0, hold2:1, obj2:0, lead2:0}, globalThis.__CFG || {});
function applyRules(h) {
  if (!globalThis.__CFG && h && h.rules && String(h.rules.version || "").startsWith("urban")) {
    CFG.draft = 0; CFG.assignPenalty = 34; CFG.reloadMove = 0;
  }
}
const FP = 65536, FULL = 4096;
let R, M, SIDE, SPAWN, ESPAWN, FIELDS = [], OBJS = [], MEM = new Map(), BLOCKED_UNTIL = {}, TICK = 0;
let NAV = new Map(), FIREPOS = new Map(), ASTAR_USED = false;
let A_G = null, A_PARENT = null, A_STAMP = null, A_CUR = 0;
const DRAFT = ["apc", "mbt", "mbt", "scout"]; // 3+4+4+2=13? no -> overridden below if over budget
function dist(ax, ay, bx, by) { return Math.hypot(bx - ax, by - ay); }
function angTo(ax, ay, bx, by) { return Math.round(Math.atan2(by - ay, bx - ax) / (2 * Math.PI) * FULL) & (FULL - 1); }
function angDiff(a, b) { let d = (b - a) & (FULL - 1); return d > FULL / 2 ? d - FULL : d; }
function tileAt(x, y) {
  const tx = Math.floor(x / FP), ty = Math.floor(y / FP);
  if (tx < 0 || ty < 0 || tx >= M.width || ty >= M.height) return -1;
  return ty * M.width + tx;
}
function passableXY(x, y) { const i = tileAt(x, y); return i >= 0 && (R.terrainSpeed[M.terrain[i]] ?? 0) > 0; }

// Dijkstra from a tile over passable tiles; cost = 1/speed + slope + clearance penalty
let ENTER = null;
function buildEnter() {
  const W = M.width, H = M.height, N = W * H;
  ENTER = new Float32Array(N).fill(-1);
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const i = y * W + x, spRaw = R.terrainSpeed[M.terrain[i]] ?? 0;
    if (spRaw <= 0) continue;
    const sp = spRaw > 8 ? spRaw / FP : spRaw; // terrainSpeed is fixed-point in s3
    let clearance = 0;
    for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
      const ax = x + dx, ay = y + dy;
      if (ax < 0 || ay < 0 || ax >= W || ay >= H || (R.terrainSpeed[M.terrain[ay * W + ax]] ?? 0) <= 0) clearance += 0.12;
    }
    ENTER[i] = 1 / Math.min(sp, 1.6) + clearance;
  }
}
function fieldFrom(sx, sy) {
  const W = M.width, H = M.height, N = W * H;
  const d = new Float32Array(N).fill(1e9);
  const heapC = new Float32Array(N + 8), heapI = new Int32Array(N + 8);
  let hn = 0;
  const push = (c, i) => { let k = hn++; heapC[k] = c; heapI[k] = i; while (k > 0) { const par = (k - 1) >> 1; if (heapC[par] <= heapC[k]) break; const tc = heapC[par]; heapC[par] = heapC[k]; heapC[k] = tc; const ti = heapI[par]; heapI[par] = heapI[k]; heapI[k] = ti; k = par; } };
  let seeded = false;
  for (let rad = 0; rad < 8 && !seeded; rad++)
    for (let dy = -rad; dy <= rad; dy++) for (let dx = -rad; dx <= rad; dx++) {
      const x = sx + dx, y = sy + dy;
      if (x < 0 || y < 0 || x >= W || y >= H) continue;
      const i = y * W + x;
      if (ENTER[i] >= 0 && d[i] > rad) { d[i] = rad; push(rad, i); seeded = true; }
    }
  while (hn > 0) {
    const c = heapC[0], i = heapI[0];
    hn--; if (hn > 0) { heapC[0] = heapC[hn]; heapI[0] = heapI[hn]; let k = 0; for (;;) { let l = 2 * k + 1, r = l + 1, m = k; if (l < hn && heapC[l] < heapC[m]) m = l; if (r < hn && heapC[r] < heapC[m]) m = r; if (m === k) break; const tc = heapC[m]; heapC[m] = heapC[k]; heapC[k] = tc; const ti = heapI[m]; heapI[m] = heapI[k]; heapI[k] = ti; k = m; } }
    if (c > d[i] + 1e-6) continue;
    const x = i % W, y = (i / W) | 0, h0 = M.heights[i];
    for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
      if (!dx && !dy) continue;
      const nx = x + dx, ny = y + dy;
      if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
      const ni = ny * W + nx;
      if (ENTER[ni] < 0) continue;
      if (dx && dy && (ENTER[y * W + nx] < 0 || ENTER[ny * W + x] < 0)) continue;
      const step = ENTER[ni] * (dx && dy ? 1.414 : 1) + Math.abs(M.heights[ni] - h0) * 0.004;
      if (c + step < d[ni]) { d[ni] = c + step; push(d[ni], ni); }
    }
  }
  return d;
}
// waypoint: descend field gradient with lookahead
function waypoint(field, x, y, lookTiles) {
  const W = M.width;
  let cx = Math.floor(x / FP), cy = Math.floor(y / FP);
  let best = field[cy * W + cx];
  if (best >= 1e8) return null;
  let px = x, py = y, travelled = 0;
  const chain = [[cx, cy]];
  for (let s = 0; s < 40 && travelled < lookTiles; s++) {
    let bx = cx, by = cy, bv = best;
    for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
      if (!dx && !dy) continue;
      const nx = cx + dx, ny = cy + dy;
      if (nx < 0 || ny < 0 || nx >= W || ny >= M.height) continue;
      const v = field[ny * W + nx];
      if (v < bv) { bv = v; bx = nx; by = ny; }
    }
    if (bx === cx && by === cy) break;
    travelled += Math.hypot(bx - cx, by - cy);
    cx = bx; cy = by; best = bv;
    chain.push([cx, cy]);
    px = cx * FP + FP / 2; py = cy * FP + FP / 2;
  }
  for (let i = chain.length - 1; i >= 1; i--) {
    const wx = chain[i][0] * FP + FP / 2, wy = chain[i][1] * FP + FP / 2;
    if (corridorClear(x, y, wx, wy)) return [wx, wy, best];
  }
  return [px, py, best];
}

function corridorClear(ax, ay, bx, by) {
  const d = dist(ax, ay, bx, by), steps = Math.max(2, Math.ceil(d / (FP * 0.45)));
  let px = Math.floor(ax / FP), py = Math.floor(ay / FP);
  for (let s = 1; s <= steps; s++) {
    const x = ax + (bx - ax) * s / steps, y = ay + (by - ay) * s / steps;
    if (!passableXY(x, y)) return false;
    const tx = Math.floor(x / FP), ty = Math.floor(y / FP);
    if (tx !== px && ty !== py && (!passableXY(tx * FP + FP/2, py * FP + FP/2) || !passableXY(px * FP + FP/2, ty * FP + FP/2))) return false;
    px = tx; py = ty;
  }
  return true;
}
function losClear(ax, ay, bx, by, smokes, eyeH) {
  const d = dist(ax, ay, bx, by) / FP;
  const steps = Math.max(2, Math.ceil(d / 0.45));
  let forest = 0, lastTile = -1;
  const ia = tileAt(ax, ay), ib = tileAt(bx, by);
  if (ia < 0 || ib < 0) return false;
  const ha = M.heights[ia] + (eyeH ?? 5), hb = M.heights[ib] + 3;
  let px = Math.floor(ax / FP), py = Math.floor(ay / FP);
  for (let s = 1; s < steps; s++) {
    const t = s / steps, x = ax + (bx - ax) * t, y = ay + (by - ay) * t;
    const i = tileAt(x, y); if (i < 0) return false;
    if (i === ib) break;
    const tx = Math.floor(x / FP), ty = Math.floor(y / FP);
    const lineH = ha + (hb - ha) * t;
    if (tx !== px && ty !== py) {
      const c1 = py * M.width + tx, c2 = ty * M.width + px;
      if ((M.terrain[c1] === 6 || M.heights[c1] > lineH) &&
          (M.terrain[c2] === 6 || M.heights[c2] > lineH)) return false;
    }
    px = tx; py = ty;
    if (i !== lastTile) {
      lastTile = i;
      const cls = M.terrain[i];
      if (cls === 6) return false; // ruin blocks sight outright
      if (M.heights[i] > lineH) return false; // building / ridge above shell line
      if (cls === 1 && ++forest >= (R.forestStopsShellsAfter ?? 4)) return false;
    }
  }
  for (const sm of smokes || []) {
    const vx = bx - ax, vy = by - ay, wx = sm.x - ax, wy = sm.y - ay;
    const tt = Math.max(0, Math.min(1, (wx * vx + wy * vy) / (vx * vx + vy * vy || 1)));
    if (dist(ax + vx * tt, ay + vy * tt, sm.x, sm.y) < (sm.radius || 4 * FP) * 0.8) return false;
  }
  return true;
}
// --- A* to a dynamic goal tile, cached per unit, max 1 replan per tick ---
function nearestPassable(tx, ty) {
  tx = Math.max(0, Math.min(M.width - 1, tx)); ty = Math.max(0, Math.min(M.height - 1, ty));
  if (ENTER[ty * M.width + tx] >= 0) return [tx, ty];
  for (let rad = 1; rad <= 6; rad++)
    for (let dy = -rad; dy <= rad; dy++) for (let dx = -rad; dx <= rad; dx++) {
      if (Math.max(Math.abs(dx), Math.abs(dy)) !== rad) continue;
      const x = tx + dx, y = ty + dy;
      if (x < 0 || y < 0 || x >= M.width || y >= M.height) continue;
      if (ENTER[y * M.width + x] >= 0) return [x, y];
    }
  return [tx, ty];
}
function astar(sx, sy, gx, gy, maxExp) {
  const W = M.width, H = M.height;
  [sx, sy] = nearestPassable(sx, sy); [gx, gy] = nearestPassable(gx, gy);
  const start = sy * W + sx, goal = gy * W + gx;
  if (start === goal) return [goal];
  A_CUR++; const stamp = A_CUR;
  const heapC = [], heapI = [];
  const push = (c, i) => { heapC.push(c); heapI.push(i); let k = heapC.length - 1;
    while (k > 0) { const par = (k - 1) >> 1; if (heapC[par] <= heapC[k]) break;
      [heapC[par], heapC[k]] = [heapC[k], heapC[par]]; [heapI[par], heapI[k]] = [heapI[k], heapI[par]]; k = par; } };
  const pop = () => { const top = heapI[0], lc = heapC.pop(), li = heapI.pop();
    if (heapC.length) { heapC[0] = lc; heapI[0] = li; let k = 0;
      for (;;) { let l = 2*k+1, r = l+1, m = k;
        if (l < heapC.length && heapC[l] < heapC[m]) m = l;
        if (r < heapC.length && heapC[r] < heapC[m]) m = r;
        if (m === k) break;
        [heapC[m], heapC[k]] = [heapC[k], heapC[m]]; [heapI[m], heapI[k]] = [heapI[k], heapI[m]]; k = m; } }
    return top; };
  const heur = (x, y) => { const dx = Math.abs(gx - x), dy = Math.abs(gy - y);
    return (Math.max(dx, dy) + 0.414 * Math.min(dx, dy)) * 0.6; };
  A_G[start] = 0; A_PARENT[start] = start; A_STAMP[start] = stamp;
  push(heur(sx, sy), start);
  let exp = 0, best = start, bestH = heur(sx, sy);
  while (heapC.length && exp < maxExp) {
    const u = pop(); exp++;
    if (u === goal) { best = goal; break; }
    const ux = u % W, uy = (u / W) | 0, uh = heur(ux, uy);
    if (uh < bestH) { bestH = uh; best = u; }
    const ug = A_G[u], h0 = M.heights[u];
    for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
      if (!dx && !dy) continue;
      const nx = ux + dx, ny = uy + dy;
      if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
      const ni = ny * W + nx;
      if (ENTER[ni] < 0) continue;
      if (dx && dy && (ENTER[uy * W + nx] < 0 || ENTER[ny * W + ux] < 0)) continue;
      const ng = ug + ENTER[ni] * (dx && dy ? 1.414 : 1) + Math.abs(M.heights[ni] - h0) * 0.004;
      if (A_STAMP[ni] !== stamp || ng < A_G[ni]) {
        A_STAMP[ni] = stamp; A_G[ni] = ng; A_PARENT[ni] = u;
        push(ng + heur(nx, ny), ni);
      }
    }
  }
  const path = []; let cur = best, guard = 0;
  while (cur !== start && guard++ < 600) { path.push(cur); cur = A_PARENT[cur]; }
  path.reverse();
  return path;
}
function navigate(u, gx, gy) {
  if (u.kind === "drone") return [gx, gy];
  if (dist(u.x, u.y, gx, gy) < 22 * FP && corridorClear(u.x, u.y, gx, gy)) return [gx, gy];
  const gtx = Math.floor(gx / FP), gty = Math.floor(gy / FP);
  let cache = NAV.get(u.id);
  const need = !cache || TICK - cache.tick > 24 + (u.id % 7) ||
    Math.max(Math.abs(cache.gx - gtx), Math.abs(cache.gy - gty)) >= 4 ||
    (u.blocked && TICK - cache.tick > 6) || cache.idx >= cache.path.length;
  if (need && !ASTAR_USED) {
    ASTAR_USED = true;
    const path = astar(Math.floor(u.x / FP), Math.floor(u.y / FP), gtx, gty, 1000);
    cache = { gx: gtx, gy: gty, path, idx: 0, tick: TICK };
    NAV.set(u.id, cache);
  }
  if (cache && cache.idx < cache.path.length) {
    while (cache.idx < cache.path.length) {
      const t = cache.path[cache.idx];
      const wx = (t % M.width) * FP + FP / 2, wy = ((t / M.width) | 0) * FP + FP / 2;
      if (dist(u.x, u.y, wx, wy) < 1.15 * FP) cache.idx++; else break;
    }
    if (cache.idx < cache.path.length) {
      const lim = Math.min(cache.path.length - 1, cache.idx + 8);
      for (let i = lim; i >= cache.idx + 1; i--) {
        const t = cache.path[i];
        const wx = (t % M.width) * FP + FP / 2, wy = ((t / M.width) | 0) * FP + FP / 2;
        if (corridorClear(u.x, u.y, wx, wy)) return [wx, wy];
      }
      const t0 = cache.path[cache.idx];
      return [(t0 % M.width) * FP + FP / 2, ((t0 / M.width) | 0) * FP + FP / 2];
    }
  }
  return [gx, gy];
}
// --- clear-shot position: nearby tile with LOS + clear friendly lane ---
function findFirePos(u, target, units, smokes, baseObj) {
  const cached = FIREPOS.get(u.id);
  if (cached && TICK - cached.tick < 8 && cached.tid === target.id) return cached.pt;
  const spec = R.units[u.kind], gun = spec.gun || {};
  const range = gun.maxRange || 20 * FP;
  const baseAng = Math.atan2(target.py - u.y, target.px - u.x);
  let bestPt = null, bestScore = 1e9;
  for (const off of [0, 0.45, -0.45, 0.9, -0.9, 1.35, -1.35, 1.8, -1.8, 2.4, -2.4]) {
    for (const tiles of [2.5, 4, 5.5, 7.5]) {
      const a = baseAng + off;
      const px = Math.round(u.x + Math.cos(a) * tiles * FP);
      const py = Math.round(u.y + Math.sin(a) * tiles * FP);
      if (!passableXY(px, py)) continue;
      const dT = dist(px, py, target.px, target.py);
      if (dT > range * 0.97 || dT < 6 * FP) continue;
      if (!losClear(px, py, target.px, target.py, smokes, spec.eyeHeight)) continue;
      const fake = { id: u.id, x: px, y: py };
      if (friendlyInLane(fake, target.px, target.py, units)) continue;
      let score = tiles * 1.6 + Math.abs(dT / FP - range / FP * 0.78) * 0.55;
      // height advantage + adjacent cover (blocked neighbours that don't block our shot)
      const ti = tileAt(px, py);
      score -= Math.max(0, (M.heights[ti] - M.heights[tileAt(target.px, target.py)])) * 0.06;
      const tx = Math.floor(px / FP), ty = Math.floor(py / FP);
      let cover = 0;
      for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
        const nx = tx + dx, ny = ty + dy;
        if (nx < 0 || ny < 0 || nx >= M.width || ny >= M.height || ENTER[ny * M.width + nx] < 0) cover++;
      }
      score -= cover * 0.7;
      if (baseObj && dist(px, py, baseObj.x, baseObj.y) < (baseObj.radius || 4 * FP)) score -= 6;
      for (const f of units) if (f.id !== u.id && dist(px, py, f.x, f.y) < 2.2 * FP) score += 5;
      if (!corridorClear(u.x, u.y, px, py)) score += 7; // A* can still route there, just pricier
      if (score < bestScore) { bestScore = score; bestPt = [px, py]; }
    }
  }
  FIREPOS.set(u.id, { tick: TICK, tid: target.id, pt: bestPt });
  return bestPt;
}
function friendlyInLane(u, tx, ty, units) {
  for (const f of units) {
    if (!f.alive || f.id === u.id || f.kind === "drone") continue;
    const vx = tx - u.x, vy = ty - u.y, wx = f.x - u.x, wy = f.y - u.y;
    const len2 = vx * vx + vy * vy; if (!len2) continue;
    const t = (wx * vx + wy * vy) / len2;
    if (t > 0.05 && t < 0.95 && dist(u.x + vx * t, u.y + vy * t, f.x, f.y) < 1.6 * FP) return true;
  }
  return false;
}

globalThis.controller = {
  draft(h) {
    applyRules(h);
    const d = h.draft; if (!d) return undefined;
    const drafts = {0:[["mbt","mbt","apc"],["mbt","mbt","scout","scout"]],
      1:[["mbt","apc","apc","scout"]], 2:[["mbt","mbt","scout","scout"]],
      3:[["mbt","engineer","apc","scout"]], 4:[["mbt","missile","scout","scout"]],
      5:[["artillery","mbt","scout","scout"]], 6:[["mbt","apc","scout","scout"]],
      7:[["missile","apc","scout","scout"]], 8:[["mbt","mbt","engineer"]],
      9:[["apc","apc","scout","scout","scout"]], 10:[["mbt","mbt","scout","drone"]], 11:[["mbt","apc","scout","drone"]], 12:[["mbt","mbt","mbt"]], 13:[["mbt","mbt","missile"]],
      14:[["missile","missile","drone","drone"]], 15:[["mbt","missile","apc"]], 16:[["mbt","artillery","apc"]],
      17:[["mbt","mbt","drone","drone"]], 18:[["apc","apc","mbt"]], 19:[["mbt","engineer","engineer","scout"]]};
    const candidates = drafts[CFG.draft] || drafts[0];
    for (const pick of candidates) {
      const cost = pick.reduce((c, k) => c + (d.costs[k] ?? 99), 0);
      if (cost <= d.budget && pick.every(k => d.roster.includes(k))) return pick;
    }
    return undefined;
  },
  hello(h) {
    applyRules(h);
    R = h.rules; M = h.map; SIDE = h.side; MEM = new Map(); BLOCKED_UNTIL = {}; NAV = new Map(); FIREPOS = new Map();
    A_G = new Float32Array(M.width * M.height); A_PARENT = new Int32Array(M.width * M.height); A_STAMP = new Int32Array(M.width * M.height); A_CUR = 0;
    SPAWN = M.spawns[SIDE]; ESPAWN = M.spawns[1 - SIDE];
    OBJS = (h.objectives || []).map((o, i) => ({ ...o, idx: i })); buildEnter();
    FIELDS = OBJS.map(o => fieldFrom(Math.floor(o.x / FP), Math.floor(o.y / FP)));
    FIELDS.push(fieldFrom(SPAWN[0], SPAWN[1])); // last = home
  },
  tick(o) {
    TICK = o.tick; ASTAR_USED = false;
    const units = o.units.filter(u => u.alive);
    // contact memory w/ velocity
    const seenNow = new Set();
    for (const c of o.contacts) {
      seenNow.add(c.id);
      const prev = MEM.get(c.id);
      let vx = 0, vy = 0;
      if (prev && o.tick > prev.tick) { vx = (c.x - prev.x) / (o.tick - prev.tick); vy = (c.y - prev.y) / (o.tick - prev.tick); }
      MEM.set(c.id, { ...c, vx, vy, tick: o.tick });
    }
    for (const [id, m] of MEM) if (o.tick - m.tick > 120) MEM.delete(id);
    const contacts = [...MEM.values()].map(m => {
      const age = o.tick - m.tick;
      return { ...m, px: m.x + m.vx * age, py: m.y + m.vy * age, age, visible: seenNow.has(m.id) };
    });
    // objective assignment: sort by weight desc; centre/heaviest gets APC+MBT, scouts flanks
    const objsByW = [...OBJS].sort((a, b) => b.weight - a.weight);
    const liveObjs = (o.objectives && o.objectives.length ? o.objectives : OBJS);
    const role = {}; // unit id -> objective idx (into OBJS/FIELDS) or -1 home / -2 free hunt
    const mbts = units.filter(u => u.kind === "mbt");
    const apcs = units.filter(u => u.kind === "apc");
    const scouts = units.filter(u => u.kind === "scout");
    const others = units.filter(u => !["mbt", "apc", "scout"].includes(u.kind));
    const heaviest = objsByW[0];
    const flanks = objsByW.slice(1);
    // flank nearer our spawn first
    flanks.sort((a, b) => dist(SPAWN[0] * FP, SPAWN[1] * FP, a.x, a.y) - dist(SPAWN[0] * FP, SPAWN[1] * FP, b.x, b.y));
    if (heaviest) {
      const centreOpens = (R.objectives && R.objectives.centreOpensAt) || 500;
      const assigned = {};
      const ground = [...mbts, ...apcs, ...scouts, ...others.filter(u => u.kind !== "drone")];
      for (const u of ground) {
        let best = heaviest, bs = -1e9;
        for (const ob of OBJS) {
          const live = liveObjs[ob.idx] || ob;
          let val = ob.weight * (live.owner === SIDE ? 0.5 : live.owner == null ? 1 : 1.3);
          if (ob.idx === heaviest.idx) { val *= CFG.centreMul; if (o.tick < centreOpens) val *= 0.3 + 0.7 * (o.tick / centreOpens); }
          const ti = tileAt(u.x, u.y);
          const travel = ti >= 0 ? FIELDS[ob.idx][ti] : dist(u.x, u.y, ob.x, ob.y) / FP;
          let sc = val * 90 - travel * 1.1 - (assigned[ob.idx] || 0) * CFG.assignPenalty;
          if (CFG.obj2) {
            let w = ob.weight * (u.kind === "apc" ? 2 : 1);
            const live2 = liveObjs[ob.idx] || ob;
            if (live2.owner === SIDE && live2.state === "held") w *= 0.25;
            else if (live2.state === "contested") w *= 1.4;
            else if (live2.owner != null && live2.owner !== SIDE) w *= 1.5;
            const wait = ob.idx === heaviest.idx && o.tick < centreOpens ? Math.max(0, centreOpens - o.tick - travel * 6) * 0.1 : 0;
            sc = w * 42 / (8 + travel) - wait - (assigned[ob.idx] || 0) * (CFG.obj2 === 2 ? 1.5 : 0);
          }
          if (u.kind === "scout" && ob.idx !== heaviest.idx) sc += 18;
          if (u.kind === "apc" && ob.idx === heaviest.idx) sc += CFG.apcCentre;
          if (u.kind === "mbt" && ob.idx !== heaviest.idx) sc += CFG.mbtFlank;
          if (sc > bs) { bs = sc; best = ob; }
        }
        role[u.id] = best.idx; assigned[best.idx] = (assigned[best.idx] || 0) + 1;
      }
      for (const u of others) if (u.kind === "drone") role[u.id] = heaviest.idx;
    }
    // late game: if we lead big, hold; if behind and enemy holds heaviest, everyone converges
    const myScore = o.score[SIDE], enScore = o.score[1 - SIDE];
    const behind = enScore - myScore > 400;
    if (o.tick > 1400 && heaviest && flanks.length && scouts.length) {
      const hv = liveObjs[heaviest.idx];
      const nearEnemy = contacts.some(c => c.visible && dist(c.px, c.py, hv.x, hv.y) < 22 * FP);
      if (hv && hv.owner === SIDE && !nearEnemy) role[scouts[0].id] = flanks[0].idx;
    }
    let focusId = null, focusHp = 1e9;
    for (const c of contacts) if (c.visible && c.kind !== "drone" && (c.hpFrac ?? FP) < focusHp) { focusHp = c.hpFrac ?? FP; focusId = c.id; }
    const orders = [];
    const CLAIMED = {};
    units.forEach((u, ui) => {
      const spec = R.units[u.kind], gun = spec.gun || {};
      const order = { id: u.id };
      const hpFrac = u.hp / u.maxHp;
      // target selection: focus lowest hp, armed first, in/near range; drones only for AA-capable
      let target = null, tScore = -1e9, tDist = 0;
      for (const c of contacts) {
        const d = dist(u.x, u.y, c.px, c.py);
        const isDrone = c.kind === "drone";
        const aa = gun.antiAir || u.kind === "scout" || u.kind === "apc";
        if (isDrone && !aa) continue;
        if (u.kind === "drone") continue;
        const range = gun.maxRange || 14 * FP;
        if (d > range * 1.25 && c.age > 0) continue;
        let s;
        if (CFG.target2) {
          const espec = R.units[c.kind] || {};
          const rel = Math.abs(angDiff(c.heading || 0, angTo(c.px, c.py, u.x, u.y)));
          const facing = rel <= FULL / 6 ? 0 : rel >= FULL / 3 ? 2 : 1;
          const raw = (gun.damage || 0) * (isDrone ? 2 : 1);
          const eff = Math.max(1, raw - ((espec.armor || [0,0,0])[facing] || 0));
          const hpEst = (c.hpFrac ?? FP) / FP * (espec.hp || 100);
          const shots = Math.ceil(hpEst / eff);
          const eg = espec.gun || {};
          const threat = (eg.damage || 0) / Math.max(20, eg.reload || 80) * 20 +
            (espec.secondary ? espec.secondary.damage / Math.max(20, espec.secondary.reload) * 20 : 0);
          s = -shots * 22 + threat * 4 - d / FP * 1.0 + (1 - (c.hpFrac ?? FP) / FP) * 35;
          if (shots <= 1) s += 55; else if (shots === 2) s += 25;
          if (["artillery", "missile"].includes(c.kind)) s += 22;
          if (u.kind === "apc" && c.kind === "mbt") s -= 38;
          if (u.kind === "apc" && isDrone) s += 42;
          if (u.kind === "apc" && c.kind === "scout") s += 24;
          if (c.visible) s += 30;
          if (c.id === focusId) s += CFG.focusBonus;
          if (d <= range) s += 40;
          if (CFG.claim && (CLAIMED[c.id] || 0) >= hpEst) s -= 85;
          c._eff = eff;
        } else {
          s = (1 - (c.hpFrac ?? FP) / FP) * 100 - d / FP * 1.2;
          if (["artillery", "missile", "apc"].includes(c.kind)) s += 18;
          if (c.kind === "mbt") s += 10;
          if (isDrone) s -= 25;
          if (c.visible) s += 30;
          if (c.id === focusId) s += CFG.focusBonus;
          if (d <= range) s += 40;
          if (CFG.losTarget && c.visible && d <= range && gun.mode === "direct")
            s += losClear(u.x, u.y, c.px, c.py, o.smokes, spec.eyeHeight) ? CFG.losTarget : -CFG.losTarget;
          c._eff = gun.damage || 10;
          if (CFG.claim) { const hpEst2 = (c.hpFrac ?? FP) / FP * ((R.units[c.kind] || {}).hp || 100); if ((CLAIMED[c.id] || 0) >= hpEst2) s -= 85; }
        }
        if (s > tScore) { tScore = s; target = c; tDist = d; }
      }
      if (CFG.claim && target && u.reload <= 6 && target.visible && tDist <= (gun.maxRange || 0))
        CLAIMED[target.id] = (CLAIMED[target.id] || 0) + (target._eff || gun.damage || 10);
      // movement goal
      let goalField = null, goalPt = null, holdPt = null;
      let objIdx = role[u.id];
      if (behind && heaviest && u.kind !== "scout") objIdx = heaviest.idx;
      const obj = objIdx !== undefined && objIdx >= 0 ? liveObjs[objIdx] : null;
      const baseObj = objIdx !== undefined && objIdx >= 0 ? OBJS[objIdx] : null;
      // MBT resupply: low ammo, no close contact -> go home briefly
      const needAmmo = u.kind === "mbt" && u.ammo >= 0 && u.ammo <= CFG.ammoGo && (!target || tDist > 20 * FP);
      if (needAmmo) { goalField = FIELDS[FIELDS.length - 1]; goalPt = [SPAWN[0] * FP + FP / 2, SPAWN[1] * FP + FP / 2]; }
      else if (baseObj) {
        goalField = FIELDS[objIdx];
        // spread hold positions inside radius by unit index
        const ang = ui * 2.4 + SIDE;
        const rr = Math.min((baseObj.radius || 4 * FP) * 0.55, 3.2 * FP);
        holdPt = [baseObj.x + Math.cos(ang) * rr, baseObj.y + Math.sin(ang) * rr];
        if ((CFG.apcBack && u.kind === "apc") || (CFG.mbtFront && u.kind === "mbt")) {
          const tx2 = CFG.apcBack && u.kind === "apc" ? SPAWN[0] * FP : ESPAWN[0] * FP;
          const ty2 = CFG.apcBack && u.kind === "apc" ? SPAWN[1] * FP : ESPAWN[1] * FP;
          const dd = Math.max(1, dist(baseObj.x, baseObj.y, tx2, ty2));
          const off = (baseObj.radius || 4 * FP) * 0.72;
          const px = baseObj.x + (tx2 - baseObj.x) / dd * off + Math.cos(ang) * 1.2 * FP;
          const py = baseObj.y + (ty2 - baseObj.y) / dd * off + Math.sin(ang) * 1.2 * FP;
          if (passableXY(px, py)) holdPt = [px, py];
        }
        if (!passableXY(holdPt[0], holdPt[1])) {
          outer: for (let rad = 1; rad <= 5; rad++) for (let a2 = 0; a2 < 12; a2++) {
            const px = holdPt[0] + Math.cos(a2 / 12 * 6.283) * rad * FP, py = holdPt[1] + Math.sin(a2 / 12 * 6.283) * rad * FP;
            if (passableXY(px, py) && dist(px, py, baseObj.x, baseObj.y) < (baseObj.radius || 4 * FP)) { holdPt = [px, py]; break outer; }
          }
        }
        goalPt = holdPt;
      } else { goalPt = [M.width / 2 * FP, M.height / 2 * FP]; }
      const distGoal = goalPt ? dist(u.x, u.y, goalPt[0], goalPt[1]) : 0;
      const atGoal = baseObj && dist(u.x, u.y, baseObj.x, baseObj.y) < (baseObj.radius || 4 * FP) * 0.95 && !needAmmo;
      // incoming artillery dodge
      let dodge = null;
      for (const inc of o.incoming || []) if (dist(u.x, u.y, inc.x, inc.y) < 4.5 * FP) dodge = inc;
      let movePt = null, throttleScale = 1;
      const canShoot0 = target && gun.mode === "direct" && target.visible && tDist <= (gun.maxRange || 0) * 1.02;
      const los0 = canShoot0 ? losClear(u.x, u.y, target.px, target.py, o.smokes, spec.eyeHeight) : false;
      const lane0 = canShoot0 && los0 ? friendlyInLane(u, target.px, target.py, units) : false;
      let firePt = null;
      if (!dodge && canShoot0 && (!los0 || lane0) && u.kind === "mbt" && hpFrac >= 0.3 &&
          (["artillery","missile","apc"].includes(target.kind) || CFG.firePosAll))
        firePt = findFirePos(u, target, units, o.smokes, baseObj);
      if (dodge) {
        const a = angTo(dodge.x, dodge.y, u.x, u.y) / FULL * 2 * Math.PI + Math.PI / 2;
        movePt = [u.x + Math.cos(a) * 8 * FP, u.y + Math.sin(a) * 8 * FP];
      } else if (CFG.drone1 && u.kind === "drone") {
        let nd = 1e9, nc = null;
        for (const c of contacts) { const d = dist(u.x, u.y, c.px, c.py); if (d < nd) { nd = d; nc = c; } }
        if (nc && nd < 27 * FP) {
          const a = angTo(nc.px, nc.py, u.x, u.y) / FULL * 2 * Math.PI + 0.6;
          movePt = [u.x + Math.cos(a) * 10 * FP, u.y + Math.sin(a) * 10 * FP];
        } else if (goalPt) movePt = goalPt;
      } else if (u.kind === "scout" && target && target.kind !== "drone" && tDist < 11 * FP) {
        // kite: back away from armed enemy while shooting
        const a = angTo(target.px, target.py, u.x, u.y) / FULL * 2 * Math.PI;
        movePt = [u.x + Math.cos(a) * 10 * FP, u.y + Math.sin(a) * 10 * FP];
      } else if (CFG.retreat === 1 && hpFrac < CFG.retreatHp && target && tDist < 16 * FP && u.kind !== "apc") {
        const a = angTo(target.px, target.py, u.x, u.y) / FULL * 2 * Math.PI;
        movePt = [u.x + Math.cos(a) * 12 * FP, u.y + Math.sin(a) * 12 * FP];
      } else if (CFG.chase && u.kind === "mbt" && target && target.visible && hpFrac >= 0.3 &&
          tDist > (gun.maxRange || 30 * FP) * 0.92 && tDist < 50 * FP &&
          (CFG.chase === 2 || ["missile", "artillery"].includes(target.kind))) {
        // close to standoff range vs out-of-range attacker instead of eating shells on the point
        const dd = Math.max(1, tDist), st = 23 * FP;
        movePt = navigate(u, target.px + (u.x - target.px) / dd * st, target.py + (u.y - target.py) / dd * st);
      } else if (CFG.advance && u.kind === "mbt" && target && target.visible && u.reload > 16 &&
          tDist > CFG.advance * FP && tDist <= (gun.maxRange || 30 * FP) && los0 && hpFrac >= 0.3) {
        const dd = Math.max(1, tDist), st = (CFG.advance - 3) * FP;
        movePt = navigate(u, target.px + (u.x - target.px) / dd * st, target.py + (u.y - target.py) / dd * st);
      } else if (firePt && dist(u.x, u.y, firePt[0], firePt[1]) > 1.2 * FP) {
        movePt = navigate(u, firePt[0], firePt[1]);
      } else if (!atGoal || distGoal > 2.2 * FP) {
        if (goalField && distGoal > 40 * FP) {
          const wp = waypoint(goalField, u.x, u.y, 6);
          movePt = wp ? [wp[0], wp[1]] : goalPt;
        } else if (goalPt) movePt = navigate(u, goalPt[0], goalPt[1]);
      }
      // halt to shoot: MBT/APC with clear LOS target in range and roughly at/near objective or close fight
      const canShoot = target && gun.mode === "direct" && tDist <= (gun.maxRange || 0) && target.visible;
      const los = canShoot ? los0 : false;
      const haltShoot = canShoot && los && u.kind === "mbt" &&
        (CFG.hold2 ? (u.reload <= 14 || tDist < (gun.maxRange || 30 * FP) * 0.85)
                   : (atGoal || tDist < CFG.haltDist * FP || u.reload <= CFG.haltReload));
      if (haltShoot && !dodge) movePt = null;
      if (movePt && o.canMove) {
        // separation from friendlies
        let mx = movePt[0], my = movePt[1];
        for (const f of units) {
          if (f.id === u.id || f.kind === "drone" || u.kind === "drone") continue;
          const d = dist(u.x, u.y, f.x, f.y);
          if (d > 0 && d < 2.4 * FP) { mx += (u.x - f.x) / d * 2 * FP; my += (u.y - f.y) / d * 2 * FP; }
        }
        if (u.kind !== "drone" && !passableXY(mx, my)) {
          // fan search for passable heading
          const want0 = angTo(u.x, u.y, mx, my);
          for (const off of [0, 256, -256, 512, -512, 768, -768, 1024, -1024]) {
            const a = (want0 + off) & (FULL - 1), rad = a / FULL * 2 * Math.PI;
            const px = u.x + Math.cos(rad) * 2.5 * FP, py = u.y + Math.sin(rad) * 2.5 * FP;
            if (passableXY(px, py)) { mx = px; my = py; break; }
          }
        }
        const want = angTo(u.x, u.y, mx, my);
        const dAng = angDiff(u.heading, want);
        order.steer = Math.max(-FP, Math.min(FP, Math.round(dAng / Math.max(1, spec.turnRate) * FP)));
        order.throttle = Math.round(FP * throttleScale * (Math.abs(dAng) > 700 ? 0.25 : Math.abs(dAng) > 350 ? 0.6 : 1));
        if (u.blocked) {
          if (!BLOCKED_UNTIL[u.id] || o.tick > BLOCKED_UNTIL[u.id]) BLOCKED_UNTIL[u.id] = o.tick + 14;
          order.throttle = -FP;
          order.steer = ((u.id + ((o.tick / 14) | 0)) % 2 ? FP : -FP);
        }
      } else if (atGoal && !target) {
        // face enemy spawn (front armor) while holding
        const want = angTo(u.x, u.y, ESPAWN[0] * FP, ESPAWN[1] * FP);
        const dAng = angDiff(u.heading, want);
        order.steer = Math.max(-FP, Math.min(FP, Math.round(dAng / Math.max(1, spec.turnRate) * FP)));
        order.throttle = 0;
      }
      // --- v6: armor facing / reload-period movement / reverse retreat ---
      if (o.canMove && u.kind !== "drone" && !dodge) {
        const closeRev = CFG.closeRev && u.kind === "mbt" && target && target.visible && los &&
          ["mbt", "apc"].includes(target.kind) && tDist < 13 * FP && u.reload > 10 && hpFrac >= 0.3;
        if (closeRev) {
          const want = angTo(u.x, u.y, target.px, target.py);
          const dAng = angDiff(u.heading, want);
          order.steer = Math.max(-FP, Math.min(FP, Math.round(dAng / Math.max(1, spec.turnRate) * FP)));
          const bx = u.x - Math.cos(u.heading / FULL * 2 * Math.PI) * 3 * FP;
          const by = u.y - Math.sin(u.heading / FULL * 2 * Math.PI) * 3 * FP;
          order.throttle = passableXY(bx, by) && Math.abs(dAng) <= FULL / 6 ? -FP : 0;
        }
        const revRetreat = !closeRev && CFG.retreat === 2 && hpFrac < CFG.retreatHp && target && tDist < 18 * FP && u.kind !== "apc";
        if (revRetreat) {
          const want = angTo(u.x, u.y, target.px, target.py);
          const dAng = angDiff(u.heading, want);
          order.steer = Math.max(-FP, Math.min(FP, Math.round(dAng / Math.max(1, spec.turnRate) * FP)));
          const bx = u.x - Math.cos(u.heading / FULL * 2 * Math.PI) * 3 * FP;
          const by = u.y - Math.sin(u.heading / FULL * 2 * Math.PI) * 3 * FP;
          order.throttle = passableXY(bx, by) ? -FP : 0;
          movePt = null;
        } else if (!movePt && (CFG.face || CFG.reloadMove)) {
          // weighted threat direction (visible armed contacts)
          let vx = 0, vy = 0, threatD = 1e9;
          for (const c of contacts) {
            if (!c.visible || c.kind === "drone") continue;
            const eg = (R.units[c.kind] || {}).gun || {};
            if (!eg.damage) continue;
            const d = dist(u.x, u.y, c.px, c.py);
            if (d > 36 * FP || d < 1) continue;
            const w = eg.damage / (1 + d / FP / 12);
            vx += (c.px - u.x) / d * w; vy += (c.py - u.y) / d * w;
            if (d < threatD) threatD = d;
          }
          if (vx || vy) {
            const want = angTo(0, 0, vx, vy);
            const dAng = angDiff(u.heading, want);
            const willFire = u.reload === 0 && canShoot && los;
            if (CFG.reloadMove && u.kind === "mbt" && target && target.visible && u.reload > 16 && threatD < 32 * FP) {
              if (CFG.reloadMove === 1 || CFG.reloadMove === 3) {
                // reverse away keeping front armor, stay inside objective radius
                const back = u.reload > 42 ? -FP : (CFG.reloadMove === 3 && u.reload > 22 ? Math.round(FP * 0.45) : 0);
                const dirx = Math.cos(u.heading / FULL * 2 * Math.PI), diry = Math.sin(u.heading / FULL * 2 * Math.PI);
                const px = u.x + dirx * (back < 0 ? -3.5 : 2) * FP, py = u.y + diry * (back < 0 ? -3.5 : 2) * FP;
                const inObj = !baseObj || dist(px, py, baseObj.x, baseObj.y) < (baseObj.radius || 4 * FP) * 0.98;
                order.steer = Math.max(-FP, Math.min(FP, Math.round(dAng / Math.max(1, spec.turnRate) * FP)));
                order.throttle = back && passableXY(px, py) && inObj ? back : 0;
              } else if (CFG.reloadMove === 2) {
                // perpendicular wiggle, sign flips every 36 ticks
                const sgn = ((o.tick / 36 | 0) + u.id) % 2 ? 1 : -1;
                const perp = want + sgn * FULL / 4;
                const dA2 = angDiff(u.heading, perp);
                order.steer = Math.max(-FP, Math.min(FP, Math.round(dA2 / Math.max(1, spec.turnRate) * FP)));
                order.throttle = Math.abs(dA2) > 700 ? Math.round(FP * 0.3) : FP;
                const px = u.x + Math.cos(perp / FULL * 2 * Math.PI) * 3 * FP;
                const py = u.y + Math.sin(perp / FULL * 2 * Math.PI) * 3 * FP;
                if (baseObj && dist(px, py, baseObj.x, baseObj.y) > (baseObj.radius || 4 * FP) * 0.98) order.throttle = 0;
              }
            } else if (CFG.face && (u.kind === "mbt" || (CFG.face === 1 && u.kind === "apc"))) {
              const want2 = CFG.face === 5 && target ? angTo(u.x, u.y, target.px, target.py) : want;
              const dA = angDiff(u.heading, want2);
              const gated = (CFG.face === 2 || CFG.face === 4) && Math.abs(dA) <= FULL / 6;
              const speedGate = CFG.face === 4 && Math.abs(u.speed || 0) > 2500;
              if (!gated && !speedGate) {
                order.steer = willFire ? 0 :
                  Math.max(-FP, Math.min(FP, Math.round(dA / Math.max(1, spec.turnRate) * FP)));
                order.throttle = 0;
              }
            }
          }
        }
      }
      // weapons
      if (target && u.kind !== "drone") {
        // lead
        const shellSpeed = gun.shellSpeed || 2 * FP;
        const flight = tDist / Math.max(1, shellSpeed);
        let lvx = target.vx || 0, lvy = target.vy || 0;
        if (CFG.lead2 && target.visible && target.speed) {
          const rad = (target.heading || 0) / FULL * 2 * Math.PI;
          lvx = target.speed * Math.cos(rad); lvy = target.speed * Math.sin(rad);
        }
        const leadX = Math.round(target.px + lvx * flight);
        const leadY = Math.round(target.py + lvy * flight);
        if (gun.lockTicks) {
          order.target = target.id; order.aimAt = [leadX, leadY];
          if (u.reload === 0 && (u.lockTicks || 0) >= gun.lockTicks && tDist >= (gun.minRange || 0) && tDist <= gun.maxRange && target.visible)
            order.fire = true;
        } else if (gun.mode === "direct") {
          order.aimAt = [leadX, leadY];
          const aimed = Math.abs(angDiff(u.turret, angTo(u.x, u.y, leadX, leadY))) <= (gun.aimTolerance || 100);
          const movingFast = Math.abs(u.speed || 0) > (spec.maxSpeed || FP) * 0.35;
          let dispersionOk = !(u.kind === "mbt" && Math.abs(u.speed || 0) > CFG.dispSpeed && tDist > 11 * FP);
          if (CFG.disp2 && gun.moveDispersion) {
            const frac = Math.min(1, Math.abs(u.speed || 0) / Math.max(1, spec.maxSpeed || FP));
            const lat = Math.tan(gun.moveDispersion * frac / FULL * 2 * Math.PI) * tDist;
            dispersionOk = lat < 0.45 * FP;
          }
          if (u.reload === 0 && aimed && tDist <= gun.maxRange && target.visible && los && dispersionOk &&
              !friendlyInLane(u, leadX, leadY, units)) order.fire = [leadX, leadY];
        } else if (gun.mode === "indirect") {
          if (u.reload === 0 && tDist >= gun.minRange && tDist <= gun.maxRange && target.age < 40) {
            const tof = 40 + tDist / FP * 1; // ~2s + .05s/tile in ticks approx
            const ax2 = Math.round(target.px + (target.vx || 0) * tof), ay2 = Math.round(target.py + (target.vy || 0) * tof);
            let friendNear = false;
            for (const f of units) if (dist(f.x, f.y, ax2, ay2) < 3.5 * FP) friendNear = true;
            if (!friendNear) order.fire = [ax2, ay2];
          }
        } else if (gun.mode === "lock" || u.kind === "missile") {
          order.target = target.id;
          if (u.reload === 0 && tDist >= (gun.minRange || 0) && tDist <= (gun.maxRange || 40 * FP)) order.fire = true;
        }
        if (spec.secondary && u.reload2 === 0 && tDist <= spec.secondary.maxRange && target.visible) {
          if (gun.mode === "none" || u.kind === "engineer") order.fire = true;
        }
      } else if (baseObj) {
        // pre-aim turret toward enemy side of objective
        order.aimAt = [Math.round(baseObj.x + (ESPAWN[0] * FP - baseObj.x) * 0.3), Math.round(baseObj.y + (ESPAWN[1] * FP - baseObj.y) * 0.3)];
      }
      // engineer abilities
      if (u.kind === "engineer" && u.charges) {
        if (atGoal && u.charges.mine > 0 && o.tick % 200 === ui) order.ability = "mine";
        else if (target && tDist < 14 * FP && hpFrac < 0.6 && u.charges.smoke > 0) order.ability = "smoke";
      }
      orders.push(order);
    });
    return { units: orders };
  },
};
