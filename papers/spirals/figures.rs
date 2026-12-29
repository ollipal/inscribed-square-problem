// Figures of "Inscribed rectangles on Jordan curves that are regular off finitely many spiral points".
// Build and run:  rustc -O figures.rs -o figures && ./figures OUTDIR
// Writes OUTDIR/fig1.tikz (Figure 1), fig3.tikz with cap3.tex (Figure 2, index of a square), fig2.tikz (Figure 3, cutting) and OUTDIR/readme-figure.svg.
//
// What is exact: the corners of the square in Figure 1 (and in the README figure). The curve is drawn as a polygon with vertices in
// 10^-4 Z^2 and is checked to be simple in integer arithmetic; the four corners solve the linear equations of a square on four edges of this polygon in rational arithmetic (i128), and it is
// checked exactly that they lie inside the edges. What is floating point: the search for the squares, the picture of the cutting (from formulas), and
// the squares on an analytic curve in Figure 2 (solved to 1e-12, with turning T and degree; the inequality that decides the degree holds with a printed margin).
// The program first runs a validation block with known answers and stops if one of them fails.
use std::f64::consts::PI;
use std::fmt::Write as W;
use std::fs;

type P = (f64, f64);
fn add(a: P, b: P) -> P { (a.0 + b.0, a.1 + b.1) }
fn sub(a: P, b: P) -> P { (a.0 - b.0, a.1 - b.1) }
fn mul(a: P, b: P) -> P { (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0) }
fn conj(a: P) -> P { (a.0, -a.1) }
fn sc(k: f64, a: P) -> P { (k * a.0, k * a.1) }
fn cis(t: f64) -> P { (t.cos(), t.sin()) }
fn abs(a: P) -> f64 { a.0.hypot(a.1) }
fn arg(a: P) -> f64 { a.1.atan2(a.0) }
fn cross(a: P, b: P) -> f64 { a.0 * b.1 - a.1 * b.0 }
fn wrap(d: f64) -> f64 { let mut d = d; while d > PI { d -= 2.0 * PI } while d <= -PI { d += 2.0 * PI } d }

struct Rng(u64);
impl Rng { fn f(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 } }

// ---------------------------------------------------------------- linear algebra
fn solve4(mut a: [[f64; 5]; 4]) -> Option<[f64; 4]> {
    for i in 0..4 {
        let mut p = i; for r in i..4 { if a[r][i].abs() > a[p][i].abs() { p = r } }
        if a[p][i].abs() < 1e-13 { return None } a.swap(i, p);
        for r in 0..4 { if r != i { let f = a[r][i] / a[i][i]; for c in i..5 { a[r][c] -= f * a[i][c] } } }
    }
    Some([a[0][4] / a[0][0], a[1][4] / a[1][1], a[2][4] / a[2][2], a[3][4] / a[3][3]])
}

/// theta-rectangle on a closed curve c(t), period per: corners t = (z, w, z', w'), z+w = z'+w', z'-w' = e^{i theta}(z-w).
fn newton<F: Fn(f64) -> P>(c: &F, th: f64, mut t: [f64; 4], tol: f64) -> Option<[f64; 4]> {
    let res = |t: &[f64; 4]| -> [f64; 4] {
        let (z, w, z1, w1) = (c(t[0]), c(t[1]), c(t[2]), c(t[3]));
        let a = sub(add(z, w), add(z1, w1)); let b = sub(sub(z1, w1), mul(cis(th), sub(z, w))); [a.0, a.1, b.0, b.1] };
    for _ in 0..60 {
        let r = res(&t); let n: f64 = r.iter().map(|x| x.abs()).sum();
        if n < tol { return Some(t) }
        let mut a = [[0.0; 5]; 4]; let h = 1e-6;
        for j in 0..4 { let (mut p, mut m) = (t, t); p[j] += h; m[j] -= h; let (rp, rm) = (res(&p), res(&m)); for i in 0..4 { a[i][j] = (rp[i] - rm[i]) / (2.0 * h) } }
        for i in 0..4 { a[i][4] = r[i] }
        let d = solve4(a)?; let m = d.iter().fold(0.0f64, |x, y| x.max(y.abs())); let k = if m > 0.2 { 0.2 / m } else { 1.0 };
        for j in 0..4 { t[j] -= k * d[j] }
    }
    None
}

// ---------------------------------------------------------------- degree of a rectangle (Theorem 11 and Corollary 12 of the paper)
struct Info { t: f64, act: f64, deg: i64, margin: f64, lift: [f64; 4] }
/// q = (z,w,z',w') as parameters on c (period 2 pi, positively oriented); returns turning T, action, degree
fn info<F: Fn(f64) -> P>(c: &F, th: f64, q: [f64; 4]) -> Info {
    let per = 2.0 * PI; let dc = |t: f64| { let h = 1e-6; sc(0.5 / h, sub(c(t + h), c(t - h))) };
    let norm = |a: f64, b: f64| { let mut b = b; while b <= a { b += per } while b > a + per { b -= per } (a, b) };
    let (a0, b0) = norm(q[0], q[1]); let (a1, b1) = norm(q[2], q[3]);
    let n = 20000;
    let run = |a1: f64, b1: f64| -> (f64, f64, f64) { // change of chord direction, turning, area
        let (mut ch, mut tu, mut ar) = (0.0, 0.0, 0.0);
        let f = |s: f64| (a0 + s * (a1 - a0), b0 + s * (b1 - b0)); let (mut p, mut o) = f(0.0);
        for k in 1..=n { let (p1, o1) = f(k as f64 / n as f64);
            let (z, w, z1, w1) = (c(p), c(o), c(p1), c(o1));
            ch += wrap(arg(sub(z1, w1)) - arg(sub(z, w)));
            tu += wrap(arg(dc(p1)) - arg(dc(p))) + wrap(arg(dc(o1)) - arg(dc(o)));
            ar += 0.5 * (cross(z, z1) + cross(w, w1)); p = p1; o = o1 }
        (ch, tu, ar) };
    let (ch, _, _) = run(a1, b1); let k = ((th - ch) / per).round();
    let (ch, tu, ar) = run(a1 + k * per, b1 + k * per); assert!((ch - th).abs() < 1e-6, "chord direction {} {}", ch, th);
    let al = [arg(dc(q[0])), arg(dc(q[1])), arg(dc(q[2])), arg(dc(q[3]))];
    let (deg, margin) = degree(th, tu, al);
    Info { t: tu, act: ar, deg, margin, lift: [a0, b0, a1 + k * per, b1 + k * per] }
}
/// Corollary 12: al = tangent angles at z, w, z', w'
fn degree(th: f64, t: f64, al: [f64; 4]) -> (i64, f64) {
    let (p, q) = (al[0] - al[1], al[2] - al[3]);
    let cc = th.cos() * p.cos() * q.cos() + p.sin() * q.sin(); let g = cc - (t - th).cos();
    let d0 = ((t - th) / PI).floor() as i64 + 1; // candidates d0, d0+1 (|T-theta-pi(d-1)| < pi)
    let even = g > 0.0; let d = if (d0.rem_euclid(2) == 0) == even { d0 } else { d0 + 1 };
    (d, g.abs())
}
/// Theorem 11: canonical angles from R_theta(T_P L) to T_{R_theta P} L, from the eigenvalues of N N^T
fn angles(th: f64, al: [f64; 4]) -> (f64, f64) {
    let (c, s) = ((th / 2.0).cos(), (th / 2.0).sin()); let u = [[(c, 0.0), (0.0, s)], [(0.0, s), (c, 0.0)]]; // R_theta^{-1} up to e^{-i theta/2}
    let l = [cis(-al[0]), cis(-al[1])]; let r = [cis(al[2]), cis(al[3])]; let mut n = [[(0.0, 0.0); 2]; 2];
    for i in 0..2 { for j in 0..2 { n[i][j] = mul(cis(-th / 2.0), mul(l[i], mul(u[i][j], r[j]))) } }
    let w = |i: usize, j: usize| add(mul(n[i][0], n[j][0]), mul(n[i][1], n[j][1]));
    let tr = add(w(0, 0), w(1, 1)); let det = sub(mul(w(0, 0), w(1, 1)), mul(w(0, 1), w(1, 0)));
    let disc = sub(mul(tr, tr), sc(4.0, det)); let (m, a) = (abs(disc).sqrt(), arg(disc) / 2.0); let q = sc(m, cis(a));
    let f = |z: P| { let mut k = arg(z) / 2.0; if k <= 0.0 { k += PI } k };
    (f(sc(0.5, add(tr, q))), f(sc(0.5, sub(tr, q))))
}

// ---------------------------------------------------------------- exact part: polygons with integer vertices
type V = (i128, i128);
fn orient(a: V, b: V, c: V) -> i128 { ((b.0 - a.0) * (c.1 - a.1) - (b.1 - a.1) * (c.0 - a.0)).signum() }
fn on(a: V, b: V, c: V) -> bool { c.0 >= a.0.min(b.0) && c.0 <= a.0.max(b.0) && c.1 >= a.1.min(b.1) && c.1 <= a.1.max(b.1) }
fn meet(a: V, b: V, c: V, d: V) -> bool {
    let (o1, o2, o3, o4) = (orient(a, b, c), orient(a, b, d), orient(c, d, a), orient(c, d, b));
    (o1 != o2 && o3 != o4) || (o1 == 0 && on(a, b, c)) || (o2 == 0 && on(a, b, d)) || (o3 == 0 && on(c, d, a)) || (o4 == 0 && on(c, d, b))
}
/// closed polygon without repeated vertices: no two edges meet except neighbours in their common vertex
fn simple(p: &[V]) -> bool {
    let n = p.len();
    for i in 0..n { let (a, b) = (p[i], p[(i + 1) % n]); if a == b { return false }
        for j in i + 1..n { let (c, d) = (p[j], p[(j + 1) % n]);
            if j == i + 1 || (i == 0 && j == n - 1) { // neighbours: they must not overlap
                let (s, m, e) = if j == i + 1 { (a, b, d) } else { (c, d, b) };
                if orient(s, m, e) == 0 && (s.0 - m.0) * (e.0 - m.0) + (s.1 - m.1) * (e.1 - m.1) > 0 { return false }
            } else if meet(a, b, c, d) { return false } } }
    true
}
fn det(m: &Vec<Vec<i128>>) -> i128 {
    if m.len() == 1 { return m[0][0] }
    (0..m.len()).map(|c| { let s: Vec<Vec<i128>> = m[1..].iter().map(|r| r.iter().enumerate().filter(|(k, _)| *k != c).map(|(_, v)| *v).collect()).collect();
        (if c % 2 == 0 { 1 } else { -1 }) * m[0][c] * det(&s) }).sum()
}
/// corners a, b, c, d of a square in cyclic order (b - d = i(a - c)), a on edge e[0], ..., d on edge e[3].
/// Returns numerators of the edge parameters t_k and their common denominator > 0, if all 0 < t_k < 1.
fn exact(p: &[V], e: [usize; 4]) -> Option<([i128; 4], i128)> {
    let n = p.len(); let o: Vec<V> = e.iter().map(|&k| p[k]).collect(); let d: Vec<V> = e.iter().map(|&k| (p[(k + 1) % n].0 - p[k].0, p[(k + 1) % n].1 - p[k].1)).collect();
    // a + c - b - d = 0;  (b - d) - i(a - c) = 0, i(x,y) = (-y,x)
    let sg = [1, -1, 1, -1]; let mut m = vec![vec![0i128; 4]; 4]; let mut r = vec![0i128; 4];
    for k in 0..4 { m[0][k] = sg[k] * d[k].0; m[1][k] = sg[k] * d[k].1; r[0] -= sg[k] * o[k].0; r[1] -= sg[k] * o[k].1; }
    let s2 = [1, 1, -1, -1]; // a:+, b:+, c:-, d:-
    for k in [1usize, 3] { m[2][k] = s2[k] * d[k].0; m[3][k] = s2[k] * d[k].1; r[2] -= s2[k] * o[k].0; r[3] -= s2[k] * o[k].1; }
    for k in [0usize, 2] { m[2][k] = s2[k] * d[k].1; m[3][k] = -s2[k] * d[k].0; r[2] -= s2[k] * o[k].1; r[3] += s2[k] * o[k].0; }
    let mut q = det(&m); if q == 0 { return None }
    let mut t = [0i128; 4];
    for k in 0..4 { let mut c = m.clone(); for i in 0..4 { c[i][k] = r[i] } t[k] = det(&c) }
    if q < 0 { q = -q; for x in t.iter_mut() { *x = -*x } }
    if t.iter().all(|&x| x > 0 && x < q) { Some((t, q)) } else { None }
}
fn corner(p: &[V], k: usize, t: i128, q: i128) -> P { let n = p.len(); let (a, b) = (p[k], p[(k + 1) % n]); let f = t as f64 / q as f64; ((a.0 as f64 + f * (b.0 - a.0) as f64) * 1e-4, (a.1 as f64 + f * (b.1 - a.1) as f64) * 1e-4) }

/// inscribed squares of a polygon: random starts in floating point, every solution certified by `exact`
fn squares(p: &[V], starts: usize, seed: u64) -> Vec<([usize; 4], [i128; 4], i128)> {
    let n = p.len(); let nf = n as f64; let f: Vec<P> = p.iter().map(|v| (v.0 as f64 * 1e-4, v.1 as f64 * 1e-4)).collect();
    let c = |t: f64| { let t = t.rem_euclid(nf); let k = (t as usize).min(n - 1); let s = t - k as f64; add(sc(1.0 - s, f[k]), sc(s, f[(k + 1) % n])) };
    let mut r = Rng(seed); let mut out: Vec<([usize; 4], [i128; 4], i128)> = vec![];
    for _ in 0..starts {
        let mut t = [r.f() * nf, r.f() * nf, r.f() * nf, r.f() * nf]; // z, w, z', w'
        let mut ok = false;
        for it in 0..80 {
            let g = |t: &[f64; 4]| { let (z, w, z1, w1) = (c(t[0]), c(t[1]), c(t[2]), c(t[3])); let a = sub(add(z, w), add(z1, w1)); let b = sub(sub(z1, w1), mul((0.0, 1.0), sub(z, w))); [a.0, a.1, b.0, b.1] };
            let v = g(&t); let e: f64 = v.iter().map(|x| x.abs()).sum(); if e < 1e-9 { ok = true; break }
            let h = 1e-4; let mut a = [[0.0; 5]; 4];
            for j in 0..4 { let mut s = t; s[j] += h; let w = g(&s); for i in 0..4 { a[i][j] = (w[i] - v[i]) / h; } } for i in 0..4 { a[i][4] = v[i] }
            let Some(d) = solve4(a) else { break }; let m = d.iter().fold(0.0f64, |x, y| x.max(y.abs())); let cap = if it < 40 { nf / 40.0 } else { 3.0 }; let k = if m > cap { cap / m } else { 1.0 };
            for j in 0..4 { t[j] = (t[j] - k * d[j]).rem_euclid(nf) }
        }
        if !ok || abs(sub(c(t[0]), c(t[1]))) < 1e-3 { continue }
        let e = [t[0], t[2], t[1], t[3]].map(|x| (x as usize).min(n - 1)); // cyclic order z, z', w, w'
        if let Some((s, q)) = exact(p, e) { let mut key = e; key.sort(); if !out.iter().any(|o| { let mut k = o.0; k.sort(); k == key }) { out.push((e, s, q)) } }
    }
    out
}

// ---------------------------------------------------------------- output
fn path(p: &[P], close: bool) -> String { let mut s = String::new(); for (i, q) in p.iter().enumerate() { if i > 0 { s.push_str(if i % 9 == 0 { "--\n" } else { "--" }) } write!(s, "({:.4},{:.4})", q.0, q.1).unwrap() } if close { s.push_str("--cycle") } s }
fn square_tikz(q: [P; 4], scale: f64) -> String { let mut s = format!("\\fill[squareC!12] {};\n\\draw[squareC,line width=0.9pt] {};\n", path(&q, true), path(&q, true));
    for c in q { write!(s, "\\fill[squareC] ({:.5},{:.5}) circle ({:.3}pt);\n", c.0, c.1, 1.9 / scale).unwrap() } s }
fn hermite(a: P, da: P, b: P, db: P, n: usize) -> Vec<P> { (1..n).map(|k| { let t = k as f64 / n as f64; let (t2, t3) = (t * t, t * t * t);
    add(add(sc(2.0 * t3 - 3.0 * t2 + 1.0, a), sc(t3 - 2.0 * t2 + t, da)), add(sc(3.0 * t2 - 2.0 * t3, b), sc(t3 - t2, db))) }).collect() }
fn unit(a: P) -> P { sc(1.0 / abs(a), a) }

// ---------------------------------------------------------------- the arcs
/// second kind: +-r e^{i th(r)}; r = r0 e^{-0.55 u}, u >= 0; the argument swings to and fro with growing amplitude
fn th2(u: f64) -> f64 { 1.45 + (1.75 + 0.55 * u) * (1.55 * u).sin() }
/// first kind: radii of the two arcs at depth t >= 0; period 2 pi in the exponent, so they alternate on every ray
fn e1(t: f64) -> f64 { 1.0 + 0.30 * (3.0 * t).cos() + 0.14 * (5.0 * t + 1.0).cos() }
fn r1(t: f64) -> f64 { 1.35 * (-0.085 * (t + 1.2) * e1(t)).exp() }
fn r2(t: f64) -> f64 { 1.35 * (-0.085 * (t + 1.2 + PI) * e1(t)).exp() }

const R0: f64 = 1.25; const PC: P = (-1.62, 0.0); const QC: P = (1.55, 0.0); const UM: f64 = 6.3; const TM: f64 = 33.0; const DEC: f64 = 0.55;
fn curve1() -> Vec<P> {
    let pa = |u: f64, s: f64| add(PC, sc(s * R0 * (-DEC * u).exp(), cis(th2(u)))); let qa = |t: f64| add(QC, sc(r1(t), cis(PI / 2.0 - t))); let qb = |t: f64| add(QC, sc(r2(t), cis(PI / 2.0 - t)));
    let mut v: Vec<P> = vec![]; let n = 330;
    for k in 0..=n { v.push(pa(UM * (1.0 - k as f64 / n as f64), 1.0)) }
    let h = 1e-5; let (a, da) = (pa(0.0, 1.0), sc(-1.0, sub(pa(h, 1.0), pa(0.0, 1.0)))); let (b, db) = (qa(0.0), sub(qa(h), qa(0.0)));
    v.extend(hermite(a, sc(1.7, unit(da)), b, sc(3.0, unit(db)), 40));
    let m = 420; for k in 0..=m { v.push(qa(TM * k as f64 / m as f64)) }
    let t0 = -PI / 2.0; for k in 0..=m { v.push(qb(TM + (t0 - TM) * k as f64 / m as f64)) }
    let (mut lo, mut hi) = (0.0f64, 1.0f64); while hi - lo > 1e-12 { let m = 0.5 * (lo + hi); if th2(m) < PI { lo = m } else { hi = m } } let u0 = lo; // the second arc at p starts on the right of p
    let (a, da) = (qb(t0), sub(qb(t0), qb(t0 + h))); let (b, db) = (pa(u0, -1.0), sub(pa(u0 + h, -1.0), pa(u0, -1.0)));
    v.extend(hermite(a, sc(5.0, unit(da)), b, sc(5.0, unit(db)), 60));
    for k in 0..n { v.push(pa(u0 + (UM - u0) * k as f64 / n as f64, -1.0)) }
    v.push(pa(UM, -1.0)); v
}
fn to_grid(v: &[P]) -> Vec<V> { let mut o: Vec<V> = vec![]; for p in v { let q = ((p.0 * 1e4).round() as i128, (p.1 * 1e4).round() as i128); if o.last() != Some(&q) { o.push(q) } } if o.first() == o.last() { o.pop(); } o }

// ---------------------------------------------------------------- Figure 2: an ellipse twisted about its centre
const K3: f64 = 5.0; const B3: f64 = 0.45;
fn curve3(t: f64) -> P { let e = (t.cos(), B3 * t.sin()); mul(e, cis(K3 * (1.0 - e.0 * e.0 - e.1 * e.1))) }
fn all_squares<F: Fn(f64) -> P>(c: &F, starts: usize, seed: u64) -> Vec<[f64; 4]> {
    let mut r = Rng(seed); let mut out: Vec<[f64; 4]> = vec![]; let per = 2.0 * PI;
    for _ in 0..starts { let t = [r.f() * per, r.f() * per, r.f() * per, r.f() * per];
        if let Some(s) = newton(c, PI / 2.0, t, 1e-12) { let s = s.map(|x| x.rem_euclid(per)); if abs(sub(c(s[0]), c(s[1]))) < 1e-3 { continue }
            let key = |a: &[f64; 4]| { let mut p: Vec<f64> = a.to_vec(); p.sort_by(|x, y| x.partial_cmp(y).unwrap()); p };
            let k = key(&s); if !out.iter().any(|o| { let j = key(o); (0..4).all(|i| wrap(j[i] - k[i]).abs() < 1e-6) }) { out.push(s) } } }
    out
}
fn star(q: [f64; 4]) -> [f64; 4] { [q[2], q[3], q[1], q[0]] } // the same square, read from the other diagonal

fn validate() {
    println!("VALIDATION");
    // 1. exact solver: triangle (0,0),(6,0),(2,3): the square on the base has side 6*3/(6+3) = 2 and the upper corners (4/3,2), (10/3,2)
    let tri = [(0, 0), (60000, 0), (20000, 30000)]; let (t, q) = exact(&tri, [2, 0, 0, 1]).or_else(|| exact(&tri, [0, 0, 1, 2])).expect("square in the triangle");
    let found = squares(&tri, 4000, 7); let ok = found.iter().any(|(e, t, q)| (0..4).all(|k| { let c = corner(&tri, e[k], t[k], *q); [(4.0 / 3.0, 0.0), (10.0 / 3.0, 0.0), (10.0 / 3.0, 2.0), (4.0 / 3.0, 2.0)].iter().any(|d| abs(sub(c, *d)) < 1e-9) }));
    println!("  exact solver, square on the base of the triangle: {} ({:?}/{})", ok, t, q); assert!(ok);
    // 2. simple polygons: a convex one, and a negative case (bow tie), and one that touches itself
    let (s1, s2, s3) = (simple(&[(0, 0), (4, 0), (5, 3), (1, 4)]), simple(&[(0, 0), (4, 4), (4, 0), (0, 4)]), simple(&[(0, 0), (4, 0), (4, 4), (2, 0), (0, 4)]));
    println!("  simple: convex {} bow tie {} touching {}", s1, s2, s3); assert!(s1 && !s2 && !s3);
    // 3. ellipse with half axes 1 and 1/2: one inscribed square; its two readings have the degrees 1 and 2, actions that add up to the area, turnings that add up to 2 pi
    let c = |t: f64| (t.cos(), 0.5 * t.sin()); let s = all_squares(&c, 3000, 11); assert!(s.len() == 1, "ellipse: {} squares", s.len());
    let (a, b) = (info(&c, PI / 2.0, s[0]), info(&c, PI / 2.0, star(s[0])));
    println!("  ellipse: 1 square, degrees {} and {}, actions {:.6} + {:.6} = {:.6} (area {:.6}), turnings {:.6} + {:.6} (2 pi = {:.6})", a.deg, b.deg, a.act, b.act, a.act + b.act, PI / 2.0, a.t, b.t, 2.0 * PI);
    assert!(a.deg + b.deg == 3 && (a.deg == 1 || a.deg == 2) && (a.act + b.act - PI / 2.0).abs() < 1e-5 && (a.t + b.t - 2.0 * PI).abs() < 1e-5);
    // 4. the corollary on the parity and the theorem with the two angles give the same degree
    let dc = |f: &dyn Fn(f64) -> P, t: f64| arg(sub(f(t + 1e-6), f(t - 1e-6))); let mut n = 0;
    for (f, q) in s.iter().map(|q| (&c as &dyn Fn(f64) -> P, *q)).chain(all_squares(&curve3, 3000, 5).into_iter().map(|q| (&curve3 as &dyn Fn(f64) -> P, q))) {
        for p in [q, star(q)] { let i = info(&f, PI / 2.0, p); let k = angles(PI / 2.0, [dc(f, p[0]), dc(f, p[1]), dc(f, p[2]), dc(f, p[3])]);
            let d = 2.0 + (i.t - PI / 2.0 - k.0 - k.1) / PI; assert!((d - i.deg as f64).abs() < 1e-3, "degree {} {}", d, i.deg); n += 1 } }
    println!("  degree from the two angles is an integer and agrees with the parity rule: {} readings of squares", n);
    println!("VALIDATION PASSED\n");
}

fn main() {
    let dir = std::env::args().nth(1).unwrap_or(".".into()); validate();
    // ---- Figure 1
    let g = to_grid(&curve1()); println!("Figure 1: polygon with {} vertices, simple: {}", g.len(), simple(&g)); if !simple(&g) { let n = g.len(); for i in 0..n { for j in i + 2..n { if !(i == 0 && j == n - 1) && meet(g[i], g[i + 1], g[j], g[(j + 1) % n]) { println!("  edges {} {} meet near {:?}", i, j, g[i]) } } } panic!("polygon is not simple") }
    let sq = squares(&g, 30000, 3); println!("  certified inscribed squares found: {}", sq.len());
    let mut l: Vec<(f64, usize)> = sq.iter().enumerate().map(|(i, s)| (abs(sub(corner(&g, s.0[0], s.1[0], s.2), corner(&g, s.0[1], s.1[1], s.2))), i)).collect(); l.sort_by(|a, b| b.partial_cmp(a).unwrap());
    let near = |i: usize, o: P, r: f64| { let q = &sq[i]; (0..4).any(|k| abs(sub(corner(&g, q.0[k], q.1[k], q.2), o)) < r) };
    l.retain(|x| near(x.1, PC, 0.85) && near(x.1, QC, 0.95)); println!("  with a corner on each of the two spirals: {}", l.len()); assert!(!l.is_empty());
    for (s, i) in l.iter().take(12) { let q = &sq[*i]; let c: Vec<String> = (0..4).map(|k| { let p = corner(&g, q.0[k], q.1[k], q.2); format!("({:.3},{:.3})", p.0, p.1) }).collect(); println!("  #{} side {:.4} {}", i, s, c.join(" ")) }
    let pick = std::env::args().nth(2).map(|x| x.parse::<usize>().unwrap()).unwrap_or(0).min(l.len() - 1); let q = &sq[l[pick].1];
    println!("  shown: edges {:?}, parameters {:?} / {}", q.0, q.1, q.2);
    let c: Vec<P> = (0..4).map(|k| corner(&g, q.0[k], q.1[k], q.2)).collect(); let f: Vec<P> = g.iter().map(|v| (v.0 as f64 * 1e-4, v.1 as f64 * 1e-4)).collect();
    let mut s = String::from("\\begin{tikzpicture}[scale=1.95,line join=round]\n"); let four = [c[0], c[1], c[2], c[3]];
    write!(s, "\\fill[squareC!12] {};\n\\draw[line width=1.1pt] {};\n", path(&four, true), path(&f, true)).unwrap(); s += &square_tikz(four, 1.95).split_once('\n').unwrap().1.to_string();
    for (o, l, n) in [(PC, (-2.98, -0.95), "p"), (QC, (3.05, -0.95), "q")] { write!(s, "\\draw[discC,line width=0.4pt] ({},{})--({},{});\n\\fill[discC] ({},{}) circle (1.1pt);\n\\node[discC,fill=white,inner sep=1.5pt] at ({},{}) {{${}$}};\n", l.0, l.1, o.0, o.1, o.0, o.1, l.0, l.1, n).unwrap() }
    s += "\\end{tikzpicture}\n";
    fs::write(format!("{}/fig1.tikz", dir), s).unwrap();
    // readme picture, 472 x 412
    let (x0, x1) = f.iter().fold((9.0f64, -9.0f64), |a, p| (a.0.min(p.0), a.1.max(p.0))); let (y0, y1) = f.iter().fold((9.0f64, -9.0f64), |a, p| (a.0.min(p.1), a.1.max(p.1)));
    let k = 440.0 / (x1 - x0); let m = |p: P| (236.0 + k * (p.0 - (x0 + x1) / 2.0), 206.0 - k * (p.1 - (y0 + y1) / 2.0));
    let d = |v: &[P]| { let mut s = String::from("M"); for (i, p) in v.iter().enumerate() { let q = m(*p); write!(s, "{}{:.2} {:.2}", if i > 0 { "L" } else { "" }, q.0, q.1).unwrap() } s + "Z" };
    let mut v = format!("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 472 412\" width=\"472\" height=\"412\">\n<rect width=\"472\" height=\"412\" fill=\"#ffffff\"/>\n<path d=\"{}\" fill=\"#D1342F\" fill-opacity=\"0.12\"/>\n<path d=\"{}\" fill=\"none\" stroke=\"#000000\" stroke-width=\"1.7\" stroke-linejoin=\"round\"/>\n<path d=\"{}\" fill=\"none\" stroke=\"#D1342F\" stroke-width=\"1.8\"/>\n", d(&four), d(&f), d(&four));
    for p in four { let q = m(p); write!(v, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"3.4\" fill=\"#D1342F\"/>\n", q.0, q.1).unwrap() } for p in [PC, QC] { let q = m(p); write!(v, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"3\" fill=\"#2A7DE1\"/>\n", q.0, q.1).unwrap() } v += "</svg>\n";
    fs::write(format!("{}/readme-figure.svg", dir), v).unwrap();
    fig2(&dir); fig3(&dir);
}

fn fig2(dir: &str) {
    let mut s = String::from("\\begin{tikzpicture}[line join=round]\n");
    // left: first kind, cut at depth tc
    let qa = |t: f64| sc(1.9 * r1(t), cis(t + 0.6)); let qb = |t: f64| sc(1.9 * r2(t), cis(t + 0.6)); let te = 36.0; let tc = (700..1000).map(|k| k as f64 * 0.01).max_by(|a, b| (r1(*a) - r2(*a)).partial_cmp(&(r1(*b) - r2(*b))).unwrap()).unwrap(); // a direction in which the two arcs are far apart
   
    let seg = |f: &dyn Fn(f64) -> P, a: f64, b: f64, n: usize| -> Vec<P> { (0..=n).map(|k| f(a + (b - a) * k as f64 / n as f64)).collect() };
    s += "\\begin{scope}\n";
    for f in [&qa as &dyn Fn(f64) -> P, &qb] { write!(s, "\\draw[gray!55,line width=0.7pt] {};\n", path(&seg(f, tc, te, 360), false)).unwrap(); write!(s, "\\draw[line width=1.2pt] {};\n", path(&seg(f, 0.0, tc, 300), false)).unwrap() }
    let (a, b) = (qa(tc), qb(tc)); write!(s, "\\draw[gray,dashed,line width=0.5pt] (0,0)--({:.4},{:.4});\n\\draw[squareC,line width=2pt] {};\n\\fill[discC] (0,0) circle (1.5pt);\n\\node at (0,-2.75) {{\\small first kind}};\n\\end{{scope}}\n", 2.95 * unit(a).0, 2.95 * unit(a).1, path(&[a, b], false)).unwrap();
    // right: second kind, cut at u = uc
    let r = 2.45; let w = |u: f64, g: f64| sc(g * r * (-DEC * u).exp(), cis(th2(u) + 0.3)); let (uc, ue) = (2.1, 7.0);
    s += "\\begin{scope}[xshift=7.2cm]\n";
    for g in [1.0, -1.0] { let f = |u: f64| w(u, g); write!(s, "\\draw[gray!55,line width=0.7pt] {};\n", path(&seg(&f, uc, ue, 420), false)).unwrap(); write!(s, "\\draw[line width=1.2pt] {};\n", path(&seg(&f, 0.0, uc, 240), false)).unwrap() }
    let rc = r * (-DEC * uc as f64).exp(); let a0 = th2(uc) + 0.3; let cap: Vec<P> = (0..=60).map(|k| sc(rc, cis(a0 + PI * k as f64 / 60.0))).collect();
    write!(s, "\\draw[gray,dashed,line width=0.5pt] (0,0) circle ({:.4});\n\\draw[squareC,line width=2pt] {};\n\\fill[discC] (0,0) circle (1.5pt);\n\\node at (0,-2.75) {{\\small second kind}};\n\\end{{scope}}\n\\end{{tikzpicture}}\n", rc, path(&cap, false)).unwrap();
    fs::write(format!("{}/fig2.tikz", dir), s).unwrap();
}

fn fig3(dir: &str) {
    let c = curve3; let sq = all_squares(&c, 40000, 21); println!("Figure 2: twisted ellipse, K = {}, b = {}: {} squares found (floating point, a lower bound)", K3, B3, sq.len());
    // one reading (P or P*) for each square, sorted by degree
    let mut l: Vec<([f64; 4], Info)> = sq.iter().flat_map(|q| [*q, star(*q)]).map(|q| { let i = info(&c, PI / 2.0, q); (q, i) }).collect(); l.sort_by(|a, b| (a.1.deg, a.1.t).partial_cmp(&(b.1.deg, b.1.t)).unwrap());
    let area = { let n = 200000; (0..n).map(|k| { let h = 2.0 * PI / n as f64; 0.5 * cross(c(k as f64 * h), c((k + 1) as f64 * h)) }).sum::<f64>() }; println!("  area {:.6} (pi b = {:.6})", area, PI * B3);
    let mut hist = std::collections::BTreeMap::new(); for (_, i) in &l { *hist.entry(i.deg).or_insert(0) += 1 } println!("  readings by degree: {:?}", hist);
    let mg = l.iter().map(|x| x.1.margin).fold(9.0f64, f64::min); println!("  least margin in the parity rule: {:.4}", mg);
    for (q, i) in &l { let side = abs(sub(c(q[0]), c(q[1]))); println!("  deg {:>3}  T {:>9.4}  action/area {:>8.4}  diagonal {:.4}  margin {:.3}", i.deg, i.t, i.act / area, side, i.margin) }
    // shown: a square of degree 1 with the smallest action, and one with the largest turning
    let a = l.iter().filter(|x| x.1.deg == 1 && x.1.act > 0.0 && x.1.act < area).min_by(|x, y| x.1.act.partial_cmp(&y.1.act).unwrap()).expect("degree 1");
    let b = l.iter().max_by(|x, y| (x.1.t).partial_cmp(&y.1.t).unwrap()).unwrap();
    let n = 900; let f: Vec<P> = (0..n).map(|k| c(2.0 * PI * k as f64 / n as f64)).collect(); let mut s = String::from("\\begin{tikzpicture}[line join=round]\n");
    for (j, (q, i)) in [a, b].iter().enumerate() {
        write!(s, "\\begin{{scope}}[xshift={}cm,scale=3.1]\n\\draw[line width=1.1pt] {};\n", 7.3 * j as f64, path(&f, true)).unwrap();
        for (u, v, col) in [(i.lift[0], i.lift[2], "discC"), (i.lift[1], i.lift[3], "famC")] { let m = 40 + ((v - u).abs() * 60.0) as usize; let p: Vec<P> = (0..=m).map(|k| c(u + (v - u) * k as f64 / m as f64)).collect(); write!(s, "\\draw[{},line width=1.9pt,-latex,shorten >=1.5pt] {};\n", col, path(&p, false)).unwrap() }
        let z = [c(q[0]), c(q[2]), c(q[1]), c(q[3])]; s += &square_tikz(z, 3.1).split_once('\n').unwrap().1.to_string();
        let m = sc(0.25, add(add(z[0], z[1]), add(z[2], z[3]))); for (p, t) in z.iter().zip(["z", "z'", "w", "w'"]) { let o = add(*p, sc(0.13, unit(sub(*p, m)))); write!(s, "\\node[squareC] at ({:.4},{:.4}) {{\\small ${}$}};\n", o.0, o.1, t).unwrap() }
        s += "\\end{scope}\n"; println!("  shown {}: deg {} T {:.4} = {:.4} pi, action/area {:.4}", j, i.deg, i.t, i.t / PI, i.act / area);
    }
    s += "\\end{tikzpicture}\n"; fs::write(format!("{}/fig3.tikz", dir), s).unwrap();
    let cap = format!("Two inscribed squares on the curve $E(t)e^{{{}i(1-|E(t)|^2)}}$, $E(t)=\\cos t+{}\\,i\\sin t$, an ellipse that is twisted about its centre. The paths from $z$ to $z'$ (blue) and from $w$ to $w'$ (violet) are those along which the chord turns by $\\theta=\\frac\\pi2$. Left: turning $\\turn\\approx{:.2}\\pi$, action about ${:.2}$ of the area, degree ${}$. Right: $\\turn\\approx{:.2}\\pi$, action about ${:.2}$ of the area, degree ${}$. The numbers are rounded.\n", K3, B3, a.1.t / PI, a.1.act / area, a.1.deg, b.1.t / PI, b.1.act / area, b.1.deg);
    fs::write(format!("{}/cap3.tex", dir), cap).unwrap();
}
