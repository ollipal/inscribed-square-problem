// index_figs.rs -- exact computations for the paper "A local degree for arcs of Jordan curves, and an odd number of
// inscribed squares": the arc of index 1 (Section "An arc of index 1") and the curves in the figures.
// Build: cargo build --release --manifest-path rust/Cargo.toml (in the directory code/).
// All coordinates are rational (BigRational).  Floating point is used only to discard candidates by bounding boxes that
// are enlarged by 1e-7 (coordinates of size < 1e3, conversion error < 1e-12), to propose the size of the box (verified exactly),
// to choose how long sides are subdivided, and to print decimals.
// A square is p0, p1 = p0+v, p2 = p0+(1+i)v, p3 = p0+iv, v != 0: its corners go counterclockwise.  "p_k on the line of side
// s_k" is one linear equation in (p0, v); four of them are solved exactly.  A singular system is examined as a family.
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

fn q(a: i64, b: i64) -> Q { Q::new(BigInt::from(a), BigInt::from(b)) }
fn f(x: &Q) -> f64 { x.to_f64().unwrap() }
#[derive(Clone, Debug, PartialEq)]
pub struct P { x: Q, y: Q }
fn p(x: Q, y: Q) -> P { P { x, y } }
fn mul(a: &P, b: &P) -> P { p(&a.x * &b.x - &a.y * &b.y, &a.x * &b.y + &a.y * &b.x) }
fn sub(a: &P, b: &P) -> P { p(&a.x - &b.x, &a.y - &b.y) }
fn cross(a: &P, b: &P) -> Q { &a.x * &b.y - &a.y * &b.x }
fn n2(a: &P) -> Q { &a.x * &a.x + &a.y * &a.y }

/// a side [a,b]; `ord` is its place along the curve, `tag` a label (level or name)
#[derive(Clone, Debug)]
pub struct S { a: P, b: P, ord: i64, tag: i64, bb: [f64; 4] }
fn side(a: P, b: P, ord: i64, tag: i64) -> S {
    let (ax, ay, bx, by) = (f(&a.x), f(&a.y), f(&b.x), f(&b.y));
    S { a, b, ord, tag, bb: [ax.min(bx), ax.max(bx), ay.min(by), ay.max(by)] }
}
#[derive(Clone, Debug)]
pub struct Sq { pts: [P; 4], sd: [usize; 4], t: [Q; 4], cyclic: bool, plus: bool, open: bool }

/// closed sides that share a point (exact)
fn meet(s: &S, t: &S) -> bool {
    if s.bb[0] > t.bb[1] + 1e-7 || t.bb[0] > s.bb[1] + 1e-7 || s.bb[2] > t.bb[3] + 1e-7 || t.bb[2] > s.bb[3] + 1e-7 { return false; }
    let o = |a: &P, b: &P, c: &P| cross(&sub(b, a), &sub(c, a)).signum();
    let on = |a: &P, b: &P, c: &P| { let d = sub(b, a); let e = sub(c, a); let u = &d.x * &e.x + &d.y * &e.y; cross(&d, &e).is_zero() && !u.is_negative() && u <= n2(&d) };
    if on(&s.a, &s.b, &t.a) || on(&s.a, &s.b, &t.b) || on(&t.a, &t.b, &s.a) || on(&t.a, &t.b, &s.b) { return true; }
    (o(&s.a, &s.b, &t.a) * o(&s.a, &s.b, &t.b)).is_negative() && (o(&t.a, &t.b, &s.a) * o(&t.a, &t.b, &s.b)).is_negative()
}
/// coefficient row of "p_k on the line of s": n.p0 + n.(w_k v) = n.a
fn row(k: usize, s: &S) -> [Q; 5] {
    let d = sub(&s.b, &s.a); let (nx, ny) = (-d.y, d.x); let c = &nx * &s.a.x + &ny * &s.a.y;
    let (vx, vy) = match k { 0 => (Q::zero(), Q::zero()), 1 => (nx.clone(), ny.clone()), 2 => (&nx + &ny, &ny - &nx), _ => (ny.clone(), -&nx) };
    [nx, ny, vx, vy, c]
}
fn corner(k: usize, z: &[Q; 4]) -> P {
    match k { 0 => p(z[0].clone(), z[1].clone()), 1 => p(&z[0] + &z[2], &z[1] + &z[3]),
        2 => p(&z[0] + &z[2] - &z[3], &z[1] + &z[3] + &z[2]), _ => p(&z[0] - &z[3], &z[1] + &z[2]) }
}
/// reduced echelon form; returns pivots, or None if inconsistent
fn solve(mut a: Vec<[Q; 5]>) -> Option<(Vec<[Q; 5]>, Vec<usize>)> {
    let m = a.len(); let mut piv = vec![]; let mut r = 0;
    for c in 0..4 { if r == m { break; }
        if let Some(i) = (r..m).find(|&i| !a[i][c].is_zero()) { a.swap(r, i); let d = a[r][c].clone();
            for j in c..5 { a[r][j] = &a[r][j] / &d; }
            for i in 0..m { if i != r && !a[i][c].is_zero() { let g = a[i][c].clone(); for j in c..5 { let u = &g * &a[r][j]; a[i][j] -= u; } } }
            piv.push(c); r += 1; } }
    if (r..m).any(|i| !a[i][4].is_zero()) { return None; }
    Some((a, piv))
}
/// what a corner has to lie on: a closed side, or the box |x|,|y| <= d
#[derive(Clone, Copy)]
enum On<'a> { Side(&'a S), Box(&'a Q) }
fn param(s: &S, z: &P) -> Q { let d = sub(&s.b, &s.a); let e = sub(z, &s.a); (&d.x * &e.x + &d.y * &e.y) / n2(&d) }

/// all squares (v != 0) with p_k in on[k].  Ok(list of solutions z = (p0,v)); Err = a whole family of squares.
fn squares_on(on: [On; 4]) -> Result<Option<[Q; 4]>, String> {
    let rows: Vec<[Q; 5]> = (0..4).filter_map(|k| if let On::Side(s) = on[k] { Some(row(k, s)) } else { None }).collect();
    let (a, piv) = match solve(rows) { None => return Ok(None), Some(x) => x };
    let zero: [Q; 4] = std::array::from_fn(|_| Q::zero());
    if piv.len() == 4 {
        let z: [Q; 4] = std::array::from_fn(|i| a[i][4].clone());
        if z[2].is_zero() && z[3].is_zero() { return Ok(None); }
        for k in 0..4 { let c = corner(k, &z); match on[k] { On::Side(s) => { let t = param(s, &c); if t.is_negative() || t > Q::one() { return Ok(None); } } On::Box(_) => unreachable!() } }
        return Ok(Some(z));
    }
    if piv.len() < 3 { // two or more free parameters: only harmless if v = 0 is forced
        return if piv.contains(&2) && piv.contains(&3) { Err("rank".into()) } else { Err(format!("rank {}", piv.len())) }; }
    let free = (0..4).find(|c| !piv.contains(c)).unwrap();
    let (mut z0, mut dz) = (zero.clone(), zero); dz[free] = Q::one();
    for (i, &c) in piv.iter().enumerate() { z0[c] = a[i][4].clone(); dz[c] = -a[i][free].clone(); }
    // interval of parameters t with all corners in place
    let (mut lo, mut hi): (Option<Q>, Option<Q>) = (None, None); let mut ok = true;
    let mut con = |c0: Q, c1: Q, l: Q, u: Q| { // l <= c0 + c1 t <= u
        if c1.is_zero() { if c0 < l || c0 > u { ok = false; } return; }
        let (mut s, mut t) = ((l - &c0) / &c1, (u - &c0) / &c1); if s > t { std::mem::swap(&mut s, &mut t); }
        if lo.as_ref().map_or(true, |x| s > *x) { lo = Some(s); } if hi.as_ref().map_or(true, |x| t < *x) { hi = Some(t); } };
    let z1: [Q; 4] = std::array::from_fn(|i| &z0[i] + &dz[i]);
    for k in 0..4 { let (c0, c1) = (corner(k, &z0), corner(k, &z1)); match on[k] {
        On::Side(s) => { let (u, w) = (param(s, &c0), param(s, &c1)); let e = &w - &u; con(u, e, Q::zero(), Q::one()); }
        On::Box(d) => { con(c0.x.clone(), &c1.x - &c0.x, -d.clone(), d.clone()); con(c0.y.clone(), &c1.y - &c0.y, -d.clone(), d.clone()); } } }
    if !ok { return Ok(None); }
    let (lo, hi) = (lo.unwrap(), hi.unwrap()); if lo > hi { return Ok(None); }
    // v = 0 at one parameter at most, or identically
    if z0[2].is_zero() && z0[3].is_zero() && dz[2].is_zero() && dz[3].is_zero() { return Ok(None); }
    if lo == hi { let z: [Q; 4] = std::array::from_fn(|i| &z0[i] + &dz[i] * &lo); if z[2].is_zero() && z[3].is_zero() { return Ok(None); } }
    Err("family of squares".into())
}
fn bbox(o: &On) -> [f64; 4] { match o { On::Side(s) => s.bb, On::Box(d) => { let d = f(d); [-d, d, -d, d] } } }
/// bounding boxes of p2 and p3 when p0, p1 run through boxes: p2 = p1 + i(p1-p0), p3 = p0 + i(p1-p0)
fn hull(b0: &[f64; 4], b1: &[f64; 4]) -> ([f64; 4], [f64; 4]) {
    let e = 1e-7;
    // p2 = (x1 - y1 + y0, y1 + x1 - x0); p3 = (x0 - y1 + y0, y0 + x1 - x0)
    ([b1[0] - b1[3] + b0[2] - e, b1[1] - b1[2] + b0[3] + e, b1[2] + b1[0] - b0[1] - e, b1[3] + b1[1] - b0[0] + e],
     [b0[0] - b1[3] + b0[2] - e, b0[1] - b1[2] + b0[3] + e, b0[2] + b1[0] - b0[1] - e, b0[3] + b1[1] - b0[0] + e])
}
fn over(a: &[f64; 4], b: &[f64; 4]) -> bool { a[0] <= b[1] && b[0] <= a[1] && a[2] <= b[3] && b[2] <= a[3] }

/// all squares with corners on the sides; `first(i)` says which sides may carry p0; if `boxq` is given, squares with exactly one
/// corner (not p0) in the box count too (index usize::MAX)
fn census(sd: &[S], first: &(dyn Fn(usize) -> bool + Sync), boxq: Option<&Q>) -> Result<Vec<([usize; 4], [Q; 4])>, String> {
    let n = sd.len(); let out = Mutex::new(vec![]); let err: Mutex<Option<String>> = Mutex::new(None); let next = AtomicUsize::new(0);
    let on: Vec<On> = sd.iter().map(On::Side).chain(boxq.iter().map(|d| On::Box(d))).collect();
    let bbs: Vec<[f64; 4]> = on.iter().map(bbox).collect(); let m = on.len();
    let jobs: Vec<usize> = (0..n).filter(|&i| first(i)).collect();
    std::thread::scope(|sc| { for _ in 0..8 { sc.spawn(|| loop {
        let j = next.fetch_add(1, Ordering::Relaxed); if j >= jobs.len() * m { break; } let (i0, i1) = (jobs[j / m], j % m);
        let (h2, h3) = hull(&bbs[i0], &bbs[i1]);
        let c2: Vec<usize> = (0..m).filter(|&k| over(&h2, &bbs[k])).collect(); let c3: Vec<usize> = (0..m).filter(|&k| over(&h3, &bbs[k])).collect();
        for &i2 in &c2 { for &i3 in &c3 { let id = [i0, i1, i2, i3]; if id.iter().filter(|&&k| k >= n).count() > 1 { continue; }
            if i0 == i1 && i1 == i2 && i2 == i3 { continue; } // four corners on one side: impossible
            match squares_on([on[i0], on[i1], on[i2], on[i3]]) {
                Ok(None) => {} Ok(Some(z)) => out.lock().unwrap().push((id, z)),
                Err(e) => { *err.lock().unwrap() = Some(format!("{} at sides {:?}", e, id)); } } } }
    }); } });
    if let Some(e) = err.into_inner().unwrap() { return Err(e); }
    let mut v = out.into_inner().unwrap(); v.sort_by(|a, b| a.0.cmp(&b.0)); Ok(v) // sorted: the output does not depend on the threads
}
/// remove double listings (a corner at a vertex lies on two sides; four labellings), classify by the order along the curve
fn classify(sd: &[S], raw: Vec<([usize; 4], [Q; 4])>) -> Vec<Sq> {
    let mut v: Vec<Sq> = vec![];
    for (id, z) in raw { let pts: [P; 4] = std::array::from_fn(|k| corner(k, &z));
        if v.iter().any(|s| (0..4).any(|r| (0..4).all(|k| s.pts[(k + r) % 4] == pts[k]))) { continue; }
        let t: [Q; 4] = std::array::from_fn(|k| param(&sd[id[k]], &pts[k]));
        let pos: Vec<Q> = (0..4).map(|k| Q::from_integer(BigInt::from(sd[id[k]].ord)) + &t[k]).collect();
        let asc = (0..4).filter(|&k| pos[(k + 1) % 4] > pos[k]).count();
        let open = t.iter().all(|x| x.is_positive() && *x < Q::one());
        v.push(Sq { pts, sd: id, t, cyclic: asc == 3 || asc == 1, plus: asc == 3, open }); }
    v
}
fn polygon(v: &[P]) -> Vec<S> { let n = v.len(); (0..n).map(|i| side(v[i].clone(), v[(i + 1) % n].clone(), i as i64, 0)).collect() }
fn simple(sd: &[S]) -> bool { let n = sd.len(); // closed polygon
    for i in 0..n { for j in i + 1..n { let adj = j == i + 1 || (i == 0 && j == n - 1); if !adj && meet(&sd[i], &sd[j]) { return false; }
        if adj { let (s, t) = if j == i + 1 { (&sd[i], &sd[j]) } else { (&sd[j], &sd[i]) }; let (d, e) = (sub(&s.b, &s.a), sub(&t.b, &t.a));
            if cross(&d, &e).is_zero() && (&d.x * &e.x + &d.y * &e.y).is_negative() { return false; } } } } true }
fn area2(sd: &[S]) -> Q { sd.iter().map(|s| cross(&s.a, &s.b)).fold(Q::zero(), |a, b| a + b) }
fn all_squares(sd: &[S]) -> Vec<Sq> { classify(sd, census(sd, &|_| true, None).unwrap()) }
fn show(s: &Sq) -> String { format!("({:.5},{:.5}) ({:.5},{:.5}) ({:.5},{:.5}) ({:.5},{:.5}) side {:.5} sides {:?} t {:.3?} {} {}", f(&s.pts[0].x), f(&s.pts[0].y), f(&s.pts[1].x), f(&s.pts[1].y),
    f(&s.pts[2].x), f(&s.pts[2].y), f(&s.pts[3].x), f(&s.pts[3].y), f(&n2(&sub(&s.pts[0], &s.pts[1]))).sqrt(), s.sd, s.t.iter().map(f).collect::<Vec<_>>(),
    if s.cyclic { if s.plus { "cyclic+" } else { "cyclic-" } } else { "not cyclic" }, if s.open { "open" } else { "AT A VERTEX" }) }

/// The arc T(rho,u) = A u {0} u B, A with vertices rho^k, B with vertices u rho^k, k in Z.  Level of a side = k.
/// W = part of levels >= 0.  Checks in exact arithmetic:
///  (1) T is a simple arc;  (2) no square has its corners on T;  (3) the squares of the capped arc U (levels < 0 and the segment
///  from 1 to u) that touch the cap: finitely many, counted by their order; their number modulo 2 is the index of W.
struct Spiral { rho: P, u: P, pw: Vec<P>, ipw: Vec<P> }
impl Spiral {
    fn new(rho: P, u: P, n: usize) -> Self { let i = { let m = n2(&rho); p(&rho.x / &m, -&rho.y / &m) }; let one = p(Q::one(), Q::zero());
        let mut pw = vec![one.clone()]; let mut ipw = vec![one]; for k in 0..n + 1 { let a = mul(&pw[k], &rho); pw.push(a); let b = mul(&ipw[k], &i); ipw.push(b); } Spiral { rho, u, pw, ipw } }
    fn v(&self, arm: usize, k: i64) -> P { let z = if k >= 0 { &self.pw[k as usize] } else { &self.ipw[(-k) as usize] }; if arm == 0 { z.clone() } else { mul(&self.u, z) } }
    fn side(&self, arm: usize, k: i64) -> S { if arm == 0 { side(self.v(0, k), self.v(0, k + 1), k, k) } else { side(self.v(1, k + 1), self.v(1, k), 1_000_000 - k, k) } }
}
fn check_spiral(rho: P, u: P, levels: usize, verbose: bool) -> Option<Vec<Sq>> {
    let r2 = n2(&rho); assert!(r2 < Q::one());
    let sp = Spiral::new(rho.clone(), u.clone(), levels + 2); let kk = levels as i64;
    // bounds: points of level k have |z|^2 between lo2 r2^k and hi2 r2^k
    let foot2 = |a: &P, b: &P| { let d = sub(b, a); let t = -(&a.x * &d.x + &a.y * &d.y) / n2(&d); if t.is_negative() || t > Q::one() { n2(a).min(n2(b)) } else { let c = cross(&d, a); &c * &c / n2(&d) } };
    let (l0, l1) = (foot2(&sp.v(0, 0), &sp.v(0, 1)), foot2(&sp.v(1, 0), &sp.v(1, 1))); let lo2 = l0.min(l1); let hi2 = Q::one().max(n2(&u));
    let rk = |k: usize| { let mut x = Q::one(); for _ in 0..k { x = &x * &r2; } x };
    // delta^2 = hi2 r2^levels; all points of level >= levels, and 0, lie in |z| <= delta; take a rational d >= delta
    let del2 = &hi2 * rk(levels); let d = { let x = f(&del2).sqrt() * 1.0001; let y = Q::from_float(x).unwrap(); assert!(&y * &y >= del2); y };
    assert!(q(16, 1) * &del2 < lo2, "too few levels");
    // (1) simple: side of level 0 against levels 0..kk (beyond that the moduli are disjoint, as 16 delta^2 < lo2)
    let all: Vec<S> = (0..kk).flat_map(|k| [sp.side(0, k), sp.side(1, k)]).collect();
    for i in 0..2 { for j in 0..all.len() { if i == j { continue; } let same = i % 2 == j % 2; if same && all[j].tag == 1 { continue; } if meet(&all[i], &all[j]) { if verbose { println!("not simple"); } return None; } } }
    { let (a, b) = (sub(&sp.v(0, 1), &sp.v(0, 0)), sub(&sp.v(0, 2), &sp.v(0, 1))); assert!(!cross(&a, &b).is_zero()); }
    // (2) squares on T: normalised so that p0 has level 0 and is of least level; at most one corner in the box |x|,|y| <= d
    let raw = match census(&all, &|i| i < 2, Some(&d)) { Ok(x) => x, Err(e) => { if verbose { println!("squares on T (or in reach of the box): {}", e); } return None; } };
    if !raw.is_empty() { if verbose { println!("T has {} labelled squares, e.g. sides {:?}", raw.len(), raw[0].0); } return None; }
    // (3) the capped arc; a square that touches the cap has all corners on the cap or on levels -kk .. -1, by (2) after rescaling
    let mut ev = vec![side(sp.v(0, 0), sp.v(1, 0), 500_000, 0)]; for k in 1..=kk { ev.push(sp.side(0, -k)); ev.push(sp.side(1, -k)); }
    for j in 3..ev.len() { if meet(&ev[0], &ev[j]) { if verbose { println!("cap meets the arms"); } return None; } }
    for j in 1..3 { let z = if j == 1 { &ev[j].a } else { &ev[j].b }; let c = cross(&sub(&ev[0].b, &ev[0].a), &sub(z, &ev[0].a)); assert!(!c.is_zero()); }
    let cap = classify(&ev, census(&ev, &|i| i == 0, None).ok()?);
    if verbose { println!("T(rho,u): rho = ({}) + ({})i, u = ({}) + ({})i, levels {}, box {:.6}", rho.x, rho.y, u.x, u.y, levels, f(&d));
        println!("  T is a simple arc and carries no square; squares of the capped arc that touch the cap: {}", cap.len()); for s in &cap { println!("  {}", show(s)); } }
    Some(cap)
}
fn spiral_main(a: &[String]) { let g: Vec<i64> = a.iter().map(|x| x.parse().unwrap()).collect(); // p q n  ux uy ud  levels
    let c = check_spiral(p(q(g[0], g[2]), q(g[1], g[2])), p(q(g[3], g[5]), q(g[4], g[5])), g[6] as usize, true);
    if let Some(c) = c { let (pl, mi) = (c.iter().filter(|s| s.cyclic && s.plus).count(), c.iter().filter(|s| s.cyclic && !s.plus).count());
        assert!(c.iter().all(|s| s.open)); println!("  cyclic squares at the cap: {} counterclockwise, {} clockwise; index (h+,h-) = ({},{})", pl, mi, pl % 2, mi % 2); } }
/// long sides are divided into pieces of length about 0.1 (straight vertices), so that the bounding boxes are small
fn divide(pts: &[P]) -> Vec<P> { let mut o = vec![]; for w in pts.windows(2) { let d = sub(&w[1], &w[0]); let m = (f(&n2(&d)).sqrt() / 0.1).ceil().max(1.0) as i64;
        for j in 0..m { let t = q(j, m); o.push(p(&w[0].x + &d.x * &t, &w[0].y + &d.y * &t)); } } o.push(pts[pts.len() - 1].clone()); o }
/// B = (levels >= 0 of T) u c, c a polygonal arc from u to 1 through the points `mid`.  None if not simple or if a corner may lie
/// within the box; otherwise all inscribed squares of B (T has none: check_spiral), found exactly.
fn closed_spiral(rho: &P, u: &P, mid: &[P], levels: usize) -> Option<Vec<Sq>> {
    let sp = Spiral::new(rho.clone(), u.clone(), levels + 2); let kk = levels as i64;
    let mut pts = vec![u.clone()]; pts.extend(mid.iter().cloned()); pts.push(p(Q::one(), Q::zero())); let pts = divide(&pts);
    let nc = pts.len() - 1; let mut ev: Vec<S> = (0..nc).map(|i| side(pts[i].clone(), pts[i + 1].clone(), 2_000_000 + i as i64, -1 - i as i64)).collect();
    for k in 0..kk { ev.push(sp.side(0, k)); ev.push(sp.side(1, k)); }
    for i in 0..nc { for j in i + 1..ev.len() { let adj = j == i + 1 && j < nc || (i == nc - 1 && j == nc) || (i == 0 && j == nc + 1);
        if adj { let (s, t) = if i == 0 && j == nc + 1 { (&ev[j], &ev[i]) } else { (&ev[i], &ev[j]) }; let (g, h) = (sub(&s.b, &s.a), sub(&t.b, &t.a)); if cross(&g, &h).is_zero() && (&g.x * &h.x + &g.y * &h.y).is_negative() { return None; } }
        else if meet(&ev[i], &ev[j]) { println!("  not simple {} {}", i, j); return None; } } }
    let d = { let r2 = n2(rho); let mut x = n2(u).max(Q::one()); for _ in 0..levels { x = &x * &r2; } let y = Q::from_float(f(&x).sqrt() * 1.0001).unwrap(); assert!(&y * &y >= x); y };
    let raw = match census(&ev, &|i| i < nc, Some(&d)) { Ok(x) => x, Err(e) => { println!("  refused: {}", e); return None; } };
    if raw.iter().any(|(id, _)| id.iter().any(|&k| k >= ev.len())) { return None; }
    Some(classify(&ev, raw))
}
// ---- pictures: every curve is checked to be simple and all its squares are found exactly; then decimals are printed ----
fn pt(z: &P) -> String { format!("({:.3},{:.3})", f(&z.x), f(&z.y)) }
fn path(v: &[P]) -> String { v.chunks(9).map(|c| c.iter().map(pt).collect::<Vec<_>>().join("--")).collect::<Vec<_>>().join("--\n ") }
/// a square: thin outline, small filled corners; dashed if negatively oriented
fn tikz_square(s: &Sq, scale: f64) -> String { let c: Vec<String> = s.pts.iter().map(pt).collect();
    format!("\\draw[sqC,line width=0.9pt,fill=sqC,fill opacity=0.05{}] {}--cycle;\n\\foreach \\p in {{{}}} \\fill[sqC] \\p circle[radius={:.3}pt];\n", if s.plus { "" } else { ",densely dashed" }, c.join("--"), c.iter().map(|x| format!("{{{}}}", x)).collect::<Vec<_>>().join(","), 2.3 / scale) }
/// the arc W = levels 0..n-1 of T(rho,u), from 1 through (almost) 0 to u
fn arc_w(n: i64) -> Vec<P> { let sp = Spiral::new(p(q(14, 15), q(3, 15)), p(q(-1, 1), q(-1, 4)), n as usize + 2);
    let mut v: Vec<P> = (0..=n).map(|k| sp.v(0, k)).collect(); v.push(p(Q::zero(), Q::zero())); v.extend((0..=n).rev().map(|k| sp.v(1, k))); v }
fn mids(t: &[(i64, i64)]) -> Vec<P> { t.iter().map(|&(x, y)| p(q(x, 10), q(y, 10))).collect() }
const LEFT1: [(i64, i64); 5] = [(-19, -2), (-15, -11), (0, -21), (18, -14), (12, 2)];
const LEFT2: [(i64, i64); 5] = [(-14, -3), (-15, -11), (0, -22), (16, -12), (14, -5)];
const RIGHT2: [(i64, i64); 4] = [(-16, 4), (-6, 19), (9, 17), (17, 5)];
fn closed(m: &[(i64, i64)]) -> (Vec<P>, Vec<Sq>) { let (rho, u) = (p(q(14, 15), q(3, 15)), p(q(-1, 1), q(-1, 4))); let m = mids(m);
    let v = closed_spiral(&rho, &u, &m, 110).expect("simple"); assert!(v.iter().all(|s| s.cyclic && s.open));
    let mut c = vec![u]; c.extend(m); c.push(p(Q::one(), Q::zero())); (c, v) }
/// a similarity z -> c conj?(z) + t
fn sim(z: &P, c: &P, conj: bool, t: &P) -> P { let w = if conj { p(z.x.clone(), -z.y.clone()) } else { z.clone() }; let m = mul(c, &w); p(&m.x + &t.x, &m.y + &t.y) }
fn draw(dir: &str) { let w = |n: &str, mut s: String| { if n.ends_with(".tikz") { s += "\\end{tikzpicture}\n"; } std::fs::write(format!("{}/{}", dir, n), s).unwrap() };
    let nl = 95; let spiral = path(&arc_w(nl));
    let count = |v: &[Sq]| (v.iter().filter(|s| s.plus).count(), v.iter().filter(|s| !s.plus).count());
    // Figure 1 and the readme picture
    let (c, v) = closed(&LEFT1); println!("figure 1: squares (+,-) = {:?}", count(&v)); assert_eq!(count(&v), (4, 0));
    let mut t = format!("\\begin{{tikzpicture}}[scale=2.6,line join=round]\n\\draw[line width=1.3pt] {};\n\\draw[famC,line width=1.3pt] {};\n", path(&c), spiral); for s in &v { t += &tikz_square(s, 2.6); }
    for z in [&c[0], &c[2], &c[4], &c[c.len() - 1]] { t += &format!("\\draw[fill=white,line width=0.7pt] {} circle[radius=0.95pt];\n", pt(z)); } t += "\\node[left] at (-1.8,-0.75) {$0$};\\node[below left] at (-0.85,-1.55) {$0$};\\node[right] at (1.62,-0.7) {$0$};\\node[famC,above left] at (-0.28,0.55) {$1$};\n"; w("figone.tikz", t);
    { let (sx, x0, y0) = (112.0, 236.0, 126.0); let g = |z: &P| (x0 + sx * f(&z.x), y0 - sx * f(&z.y)); let pl = |v: &[P]| v.iter().map(|z| { let (x, y) = g(z); format!("{:.2},{:.2}", x, y) }).collect::<Vec<_>>().join(" ");
      let mut t = String::from("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 472 412\" width=\"472\" height=\"412\">\n<rect width=\"472\" height=\"412\" fill=\"#ffffff\"/>\n");
      t += &format!("<polyline points=\"{}\" fill=\"none\" stroke=\"#000000\" stroke-width=\"2\" stroke-linejoin=\"round\"/>\n<polyline points=\"{}\" fill=\"none\" stroke=\"#7A3DB8\" stroke-width=\"2\" stroke-linejoin=\"round\"/>\n", pl(&c), pl(&arc_w(nl)));
      for s in &v { t += &format!("<polygon points=\"{}\" fill=\"none\" stroke=\"#D1342F\" stroke-width=\"1.4\"/>\n", pl(&s.pts)); for z in &s.pts { let (x, y) = g(z); t += &format!("<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"2.8\" fill=\"#D1342F\"/>\n", x, y); } }
      for z in [&c[0], &c[2], &c[4], &c[c.len() - 1]] { let (x, y) = g(z); t += &format!("<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"3.4\" fill=\"#ffffff\" stroke=\"#000000\" stroke-width=\"1.2\"/>\n", x, y); }
      t += "</svg>\n"; w("readme-figure.svg", t); }
    // two curves through one arc
    let mut t = String::from("\\begin{tikzpicture}[scale=1.75,line join=round]\n");
    for (i, m) in [&LEFT2[..], &RIGHT2[..]].iter().enumerate() { let (c, v) = closed(m); println!("two curves, {}: squares (+,-) = {:?}", i, count(&v)); assert_eq!(count(&v), if i == 0 { (4, 0) } else { (3, 1) });
        t += &format!("\\begin{{scope}}[xshift={}cm]\n\\draw[line width=1.2pt] {};\n\\draw[famC,line width=1.2pt] {};\n", if i == 0 { "0" } else { "4.1" }, path(&c), spiral); for s in &v { t += &tikz_square(s, 1.75); } t += "\\node[famC,left] at (-0.42,0.45) {$G$};\n\\end{scope}\n"; } w("figtwo.tikz", t);
    // two arcs that cancel
    let loc: Vec<P> = [(0, 0), (6, 12), (13, 3), (10, -9), (21, -5), (19, 8), (29, 13), (27, 1), (33, -7), (40, 0)].iter().map(|&(x, y)| p(q(x, 10), q(y, 10))).collect();
    let (c1, t1) = (p(q(-1, 1), q(0, 1)), p(q(20, 10), q(24, 10))); let (c2, t2) = (p(q(3, 10), q(-4, 10)), p(q(11, 10), q(-13, 10)));
    let a: Vec<P> = loc.iter().map(|z| sim(z, &c1, false, &t1)).collect(); let b: Vec<P> = a.iter().map(|z| sim(z, &c2, true, &t2)).collect();
    println!("cancel: W {} .. {}, W' {} .. {}", pt(&a[0]), pt(&a[9]), pt(&b[0]), pt(&b[9])); w("cancel_probe.txt", format!("{}\n{}\n", path(&a), path(&b)));
    // polygon: W, then black arc 1, then W' (backwards if needed), black arc 2
    let g1 = mids(&[(-34, 9), (-32, -13), (-20, -23)]); let g2 = mids(&[(20, -28), (35, -8), (34, 14)]); let mut bb = b.clone(); if b[0].x > b[9].x { bb.reverse(); }
    let mut poly = a.clone(); poly.extend(g1.iter().cloned()); poly.extend(bb.iter().cloned()); poly.extend(g2.iter().cloned()); let sd = polygon(&poly);
    if !simple(&sd) { println!("cancel: NOT SIMPLE"); return; } let sq = all_squares(&sd); println!("cancel: area2 {:.3}, {} squares, cyclic + {} - {}", f(&area2(&sd)), sq.len(), sq.iter().filter(|s| s.cyclic && s.plus).count(), sq.iter().filter(|s| s.cyclic && !s.plus).count());
    assert!(sq.iter().all(|s| s.open)); let mut cy: Vec<&Sq> = sq.iter().filter(|s| s.cyclic).collect(); cy.sort_by(|x, y| n2(&sub(&y.pts[0], &y.pts[1])).cmp(&n2(&sub(&x.pts[0], &x.pts[1])))); for s in &cy { println!("  {}", show(s)); }
    let mut cc = poly.clone(); cc.push(poly[0].clone()); let mut t = format!("\\begin{{tikzpicture}}[scale=1.15,line join=round]\n\\draw[line width=1.3pt] {};\n\\draw[famC,line width=1.3pt] {};\n\\draw[famC,line width=1.3pt] {};\n", path(&cc), path(&a), path(&b)); if let Some(s) = cy.first() { t += &tikz_square(s, 1.15); }
    for z in [&a[0], &a[9], &b[0], &b[9]] { t += &format!("\\draw[fill=white,line width=0.7pt] {} circle[radius=2.1pt];\n", pt(z)); } t += "\\node[famC,below] at (0.35,2.0) {$W$};\\node[famC,right] at (0.95,-1.75) {$W'$};\n"; w("figcancel.tikz", t);
    // triangles
    let mut t = String::from("\\begin{tikzpicture}[scale=0.3,line join=round]\n");
    for (i, v) in [[(0i64, 0i64), (14, 0), (5, 12)], [(0, 0), (14, 0), (-5, 6)]].iter().enumerate() { let v: Vec<P> = v.iter().map(|&(x, y)| p(q(x, 1), q(y, 1))).collect(); let sq = all_squares(&polygon(&v)); println!("triangle {}: {} squares", i, sq.len()); assert_eq!(sq.len(), [3, 1][i]);
        t += &format!("\\begin{{scope}}[xshift={}cm]\n\\draw[line width=1.3pt] {}--cycle;\n", [0, 25][i], path(&v)); for s in &sq { t += &tikz_square(s, 0.3); } t += "\\end{scope}\n"; } w("figtri.tikz", t);
}

fn main() { let a: Vec<String> = std::env::args().collect(); validate();
    match a.get(1).map(|s| s.as_str()) { Some("spiral") => spiral_main(&a[2..]), Some("draw") => draw(&a[2]), _ => println!("usage: index_figs spiral p q n ux uy ud levels | draw DIR") } }

fn validate() {
    // known answers: an acute triangle has 3 inscribed squares, an obtuse one 1 (paper, Lemma on triangles); a square family is refused
    let tri = |v: [(i64, i64); 3]| { let sd = polygon(&v.map(|(x, y)| p(q(x, 1), q(y, 1)))); assert!(simple(&sd)); all_squares(&sd) };
    let ac = tri([(0, 0), (14, 0), (5, 12)]); let ob = tri([(0, 0), (14, 0), (-5, 6)]);
    assert!(ac.len() == 3 && ac.iter().all(|s| s.cyclic && s.plus && s.open)); assert!(ob.len() == 1 && ob[0].cyclic && ob[0].plus);
    let mut cw = [(0, 0), (14, 0), (5, 12)]; cw.reverse(); assert!(tri(cw).iter().all(|s| s.cyclic && !s.plus));
    let sq = polygon(&[(0, 0), (1, 0), (1, 1), (0, 1)].map(|(x, y)| p(q(x, 1), q(y, 1)))); assert!(census(&sq, &|_| true, None).is_err());
    let bow = polygon(&[(0, 0), (2, 2), (2, 0), (0, 2)].map(|(x, y)| p(q(x, 1), q(y, 1)))); assert!(!simple(&bow));
    println!("validation: acute triangle 3 squares, obtuse triangle 1, clockwise order seen, the unit square (infinitely many squares) refused, a crossed polygon refused: OK");
}
