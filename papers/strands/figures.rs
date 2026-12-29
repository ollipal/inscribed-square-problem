// Figures of the paper on squares between two Lipschitz graphs. Build and run: rustc -O -C overflow-checks=on figures.rs && ./figures OUTDIR
// The squares are computed in rational arithmetic (i128, overflow checked): for every choice of edges a linear system for the centre and the half diagonal.
// Prints a validation block first (known answers, one negative case), then the data of the pictures. Floating point is used only for the plot of the function A.
use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Neg, Sub};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q { n: i128, d: i128 }
fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn q(n: i128, d: i128) -> Q { assert!(d != 0); let g = gcd(n, d).max(1); let s = if d < 0 { -1 } else { 1 }; Q { n: s * n / g, d: s * d / g } }
fn z(n: i128) -> Q { Q { n, d: 1 } }
impl Add for Q { type Output = Q; fn add(self, o: Q) -> Q { let g = gcd(self.d, o.d); q(self.n * (o.d / g) + o.n * (self.d / g), self.d / g * o.d) } }
impl Neg for Q { type Output = Q; fn neg(self) -> Q { Q { n: -self.n, d: self.d } } }
impl Sub for Q { type Output = Q; fn sub(self, o: Q) -> Q { self + (-o) } }
impl Mul for Q { type Output = Q; fn mul(self, o: Q) -> Q { let g = gcd(self.n, o.d).max(1); let h = gcd(o.n, self.d).max(1); q((self.n / g) * (o.n / h), (self.d / h) * (o.d / g)) } }
impl Div for Q { type Output = Q; fn div(self, o: Q) -> Q { assert!(o.n != 0); self * q(o.d, o.n) } }
impl PartialOrd for Q { fn partial_cmp(&self, o: &Q) -> Option<Ordering> { Some((*self - *o).n.cmp(&0)) } }
fn f(a: Q) -> f64 { a.n as f64 / a.d as f64 }

#[derive(Clone)]
struct Pl { x: Vec<Q>, y: Vec<Q> }
fn pl(p: &[(i128, i128)], d: i128) -> Pl { Pl { x: p.iter().map(|t| q(t.0, d)).collect(), y: p.iter().map(|t| q(t.1, d)).collect() } }
impl Pl {
    fn at(&self, s: Q) -> Q {
        let n = self.x.len();
        if s <= self.x[0] { return self.y[0]; } if s >= self.x[n - 1] { return self.y[n - 1]; }
        let mut i = 0; while self.x[i + 1] < s { i += 1; }
        self.y[i] + (self.y[i + 1] - self.y[i]) * (s - self.x[i]) / (self.x[i + 1] - self.x[i])
    }
    fn lip(&self) -> Q { let mut m = z(0); for i in 0..self.x.len() - 1 { let s = (self.y[i + 1] - self.y[i]) / (self.x[i + 1] - self.x[i]); let s = if s < z(0) { -s } else { s }; if s > m { m = s; } } m }
    fn fl(&self) -> (Vec<f64>, Vec<f64>) { (self.x.iter().map(|t| f(*t)).collect(), self.y.iter().map(|t| f(*t)).collect()) }
    fn tikz(&self) -> String { (0..self.x.len()).map(|i| format!("({:.4},{:.4})", f(self.x[i]), f(self.y[i]))).collect::<Vec<_>>().join("--") }
}
fn det(m: [[Q; 3]; 3]) -> Q {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}
#[derive(Clone, Copy)]
struct Sq { x: Q, p: Q, q: Q }
/// All squares P1 = (x-p, u), P2 = (x+q, u), P3 = (x+p, v), P4 = (x-q, v) with p + q > 0, and the number of edge choices that carry a whole family of squares (0 means that the list is complete).
fn squares(u: &Pl, v: &Pl) -> (Vec<Sq>, usize) {
    let (n, m) = (u.x.len() - 1, v.x.len() - 1);
    let line = |g: &Pl, i: usize| { let b = (g.y[i + 1] - g.y[i]) / (g.x[i + 1] - g.x[i]); (g.y[i] - b * g.x[i], b) };
    let (mut out, mut sing): (Vec<Sq>, usize) = (vec![], 0); let c = z(2);
    for i1 in 0..n { for i2 in i1..n { for i4 in 0..m { for i3 in i4..m {
        let ((a1, b1), (a2, b2), (a3, b3), (a4, b4)) = (line(u, i1), line(u, i2), line(v, i3), line(v, i4));
        let mm = [[b3 - b1, b3 + b1, -c], [b4 - b2, -c, -(b4 + b2)], [b3 - b4 + b1 - b2, b3 - b1, b4 - b2]];
        let r = [a1 - a3, a2 - a4, a4 - a3 + a2 - a1];
        let d = det(mm);
        let mut s = [z(0); 3];
        for k in 0..3 { let mut t = mm; for j in 0..3 { t[j][k] = r[j]; } s[k] = det(t); }
        if d.n == 0 { if family_on_edges(mm, r, u, v, [i1, i2, i3, i4]) { sing += 1; } continue; }
        let (x, p, qq) = (s[0] / d, s[1] / d, s[2] / d);
        if p + qq <= z(0) { continue; }
        let ok = |g: &Pl, i: usize, t: Q| g.x[i] <= t && t <= g.x[i + 1];
        if ok(u, i1, x - p) && ok(u, i2, x + qq) && ok(v, i3, x + p) && ok(v, i4, x - qq) && !out.iter().any(|o| o.x == x && o.p == p && o.q == qq) { out.push(Sq { x, p, q: qq }); }
    } } } }
    out.sort_by(|a, b| a.x.partial_cmp(&b.x).unwrap());
    (out, sing)
}
/// Singular system m (x, p, q) = r on the edges e: is there a solution with p + q > 0 and the four corners on these edges? Exact: the line of solutions is clipped by the edges.
fn family_on_edges(m: [[Q; 3]; 3], r: [Q; 3], u: &Pl, v: &Pl, e: [usize; 4]) -> bool {
    let cross = |a: [Q; 3], b: [Q; 3]| [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
    let dot = |a: [Q; 3], b: [Q; 3]| a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
    let mut found = None;
    for (i, j, k) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] { let d = cross(m[i], m[j]); if d.iter().any(|t| t.n != 0) { found = Some((i, j, k, d)); break; } }
    let (i, j, k, d) = found.expect("rank below two: not treated");
    let mm = [m[i], m[j], d]; let rr = [r[i], r[j], z(0)]; let dd = det(mm); let mut o = [z(0); 3];
    for c in 0..3 { let mut t = mm; for w in 0..3 { t[w][c] = rr[w]; } o[c] = det(t) / dd; }
    if dot(m[k], o) != r[k] { return false; }
    // o + t d, clipped
    let (one, neg, nul) = (z(1), -z(1), z(0)); let (mut lo, mut hi): (Option<Q>, Option<Q>) = (None, None);
    let cons = [([one, neg, nul], u.x[e[0]], u.x[e[0] + 1]), ([one, nul, one], u.x[e[1]], u.x[e[1] + 1]), ([one, one, nul], v.x[e[2]], v.x[e[2] + 1]), ([one, nul, neg], v.x[e[3]], v.x[e[3] + 1])];
    for (c, a, b) in cons { let (s, w) = (dot(c, d), dot(c, o));
        if s.n == 0 { if w < a || w > b { return false; } continue; }
        let (t1, t2) = ((a - w) / s, (b - w) / s); let (t1, t2) = if t1 < t2 { (t1, t2) } else { (t2, t1) };
        if lo.map_or(true, |x| t1 > x) { lo = Some(t1); } if hi.map_or(true, |x| t2 < x) { hi = Some(t2); } }
    let (lo, hi) = (lo.expect("unbounded"), hi.expect("unbounded")); if lo > hi { return false; }
    let at = |t: Q| o[1] + o[2] + t * (d[1] + d[2]); at(lo) > z(0) || at(hi) > z(0)
}
fn corners(s: &Sq, u: &Pl, v: &Pl) -> [(Q, Q); 4] {
    let (a, b) = (s.p + s.q, s.q - s.p);
    let c = [(s.x - s.p, u.at(s.x - s.p)), (s.x + s.q, u.at(s.x + s.q)), (s.x + s.p, v.at(s.x + s.p)), (s.x - s.q, v.at(s.x - s.q))];
    assert!(c[1].0 - c[0].0 == a && c[1].1 - c[0].1 == b && c[3].0 - c[0].0 == -b && c[3].1 - c[0].1 == a && c[2].0 - c[1].0 == -b && c[2].1 - c[1].1 == a, "not a square");
    c
}
fn sqtikz(c: &[(Q, Q); 4]) -> String { c.iter().map(|t| format!("({:.4},{:.4})", f(t.0), f(t.1))).collect::<Vec<_>>().join("--") + "--cycle" }
fn ev(g: &(Vec<f64>, Vec<f64>), s: f64) -> f64 { let n = g.0.len(); if s <= g.0[0] { return g.1[0]; } if s >= g.0[n - 1] { return g.1[n - 1]; } let mut i = 0; while g.0[i + 1] < s { i += 1; } g.1[i] + (g.1[i + 1] - g.1[i]) * (s - g.0[i]) / (g.0[i + 1] - g.0[i]) }
fn int(g: &(Vec<f64>, Vec<f64>), a: f64, b: f64) -> f64 { // exact up to rounding: split at the nodes
    let mut t = vec![a, b]; for x in &g.0 { if *x > a && *x < b { t.push(*x); } } t.sort_by(|p, q| p.partial_cmp(q).unwrap()); t.windows(2).map(|w| (w[1] - w[0]) * (ev(g, w[0]) + ev(g, w[1])) / 2.0).sum()
}
/// The square of the family with centre over x (mu = 1) and the value A(x), floating point.
fn family(u: &(Vec<f64>, Vec<f64>), v: &(Vec<f64>, Vec<f64>), x: f64) -> (f64, f64, f64) {
    let (mut a, mut b) = (0.0, 0.0);
    for _ in 0..400 { let (p, r) = ((a - b) / 2.0, (a + b) / 2.0); let (u1, u2, v3, v4) = (ev(u, x - p), ev(u, x + r), ev(v, x + p), ev(v, x - r)); a = (v3 + v4 - u1 - u2) / 2.0; b = (v3 - v4 + u2 - u1) / 2.0; }
    let (p, r) = ((a - b) / 2.0, (a + b) / 2.0);
    (a, b, (b * b - a * a) / 2.0 + int(v, x - r, x + p) - int(u, x - p, x + r))
}
fn main() {
    let dir = std::env::args().nth(1).expect("output directory"); let save = |n: &str, s: &str| std::fs::write(format!("{}/{}", dir, n), s).unwrap();
    println!("== validation");
    for (k, l) in [(q(1, 2), q(1, 2)), (q(1, 5), q(9, 10)), (z(0), q(3, 5))] {
        let w = z(4); let e = w / (k + l);
        let (u, v) = (Pl { x: vec![-e, z(0), e], y: vec![k * e, z(0), k * e] }, Pl { x: vec![-e, z(0), e], y: vec![w - l * e, w, w - l * e] });
        let (s, g) = squares(&u, &v); let a = w / (z(1) + (k + l) * q(1, 2));
        assert!(g == 0 && s.len() == 1 && s[0].x == z(0) && s[0].p == s[0].q && s[0].p + s[0].q == a); println!("kite {}/{}, {}/{}: one square, side {}/{} as predicted", k.n, k.d, l.n, l.d, a.n, a.d);
    }
    { // negative case: strands that open at rate 2/5 > 2*(2/5)^2
        let u = pl(&[(-10, 4), (0, 0), (50, 20)], 10); let v = Pl { x: u.x.clone(), y: (0..3).map(|i| u.y[i] + z(1) + q(2, 5) * u.x[i]).collect() };
        let (s, g) = squares(&u, &v); assert!(s.is_empty() && g == 0); println!("fast opening strands: no square");
    }
    println!("== figure 1: three wide places, two necks");
    let v = pl(&[(0, 0), (40, 22), (70, 8), (110, 30), (130, 28), (165, 10), (195, 24), (240, 2)], 10);
    let u = pl(&[(0, 0), (35, -18), (75, -5), (120, -26), (160, -4), (200, -16), (240, 2)], 10);
    let (s, g) = squares(&u, &v); let (ku, kv) = (u.lip(), v.lip());
    println!("Lipschitz constants {}/{} and {}/{}; squares: {}; families: {}", ku.n, ku.d, kv.n, kv.d, s.len(), g);
    assert!(g == 0 && s.len() == 5 && ku < z(1) && kv < z(1));
    let mut o = format!("\\draw[curve] {};\n\\draw[curve] {};\n", v.tikz(), u.tikz());
    let (fu, fv) = (u.fl(), v.fl());
    for (i, k) in s.iter().enumerate() { let c = corners(k, &u, &v); let w = v.at(k.x) - u.at(k.x); let side2 = (c[1].0 - c[0].0) * (c[1].0 - c[0].0) + (c[1].1 - c[0].1) * (c[1].1 - c[0].1); let (_, _, a) = family(&fu, &fv, f(k.x));
        println!("square {}: centre over {:.4}, side {:.4}, W there {:.4}, A = {:.4}", i + 1, f(k.x), f(side2).sqrt(), f(w), a);
        o += &format!("\\draw[sq{}] {};\n", if i % 2 == 1 { "n" } else { "" }, sqtikz(&c)); for t in c { o += &format!("\\fill[sqC] ({:.4},{:.4}) circle (1.3pt);\n", f(t.0), f(t.1)); }
        o += &format!("\\draw[aux] ({:.4},-3.1)--({:.4},{:.4});\n", f(k.x), f(k.x), -7.6 + 0.22 * a); o += &format!("\\fill[sqC] ({:.4},{:.4}) circle (1.6pt);\n", f(k.x), -7.6 + 0.22 * a); }
    o += "\\draw[curveA] "; o += &(0..=240).map(|i| { let x = i as f64 / 10.0; let (_, _, a) = family(&fu, &fv, x); format!("({:.2},{:.4})", x, -7.6 + 0.22 * a) }).collect::<Vec<_>>().join("--"); o += ";\n"; save("fig1.tex", &o);
    { // readme-figure.svg: the curve of figure 1, its five squares and the function A
      let (sx, ox, oy) = (18.0, 20.0, 108.0); let pt = |x: f64, y: f64| format!("{:.2},{:.2}", ox + sx * x, oy - sx * y); let ya = 372.0; let pa = |x: f64, a: f64| format!("{:.2},{:.2}", ox + sx * x, ya - 12.0 * a);
      let line = |g: &Pl| (0..g.x.len()).map(|i| pt(f(g.x[i]), f(g.y[i]))).collect::<Vec<_>>().join(" ");
      let mut o = String::from("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 472 412\" width=\"944\" height=\"824\">\n<rect width=\"100%\" height=\"100%\" fill=\"white\"/>\n");
      for k in &s { let (_, _, a) = family(&fu, &fv, f(k.x)); o += &format!("<polyline points=\"{} {}\" fill=\"none\" stroke=\"#808080\" stroke-width=\"0.8\" stroke-dasharray=\"4 4\"/>\n", pt(f(k.x), -3.2), pa(f(k.x), a)); }
      for g in [&v, &u] { o += &format!("<polyline points=\"{}\" fill=\"none\" stroke=\"black\" stroke-width=\"2.2\" stroke-linejoin=\"round\"/>\n", line(g)); }
      for (i, k) in s.iter().enumerate() { let c = corners(k, &u, &v); let (_, _, a) = family(&fu, &fv, f(k.x));
        o += &format!("<polygon points=\"{}\" fill=\"none\" stroke=\"#D1342F\" stroke-width=\"1.6\" stroke-linejoin=\"round\"{}/>\n", c.iter().map(|t| pt(f(t.0), f(t.1))).collect::<Vec<_>>().join(" "), if i % 2 == 1 { " stroke-dasharray=\"5 3\"" } else { "" });
        for t in c { o += &format!("<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"2.4\" fill=\"#D1342F\"/>\n", ox + sx * f(t.0), oy - sx * f(t.1)); }
        o += &format!("<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"3\" fill=\"#D1342F\"/>\n", ox + sx * f(k.x), ya - 12.0 * a); }
      o += &format!("<line x1=\"14\" y1=\"{0}\" x2=\"458\" y2=\"{0}\" stroke=\"#808080\" stroke-width=\"0.8\"/>\n", ya);
      o += &format!("<polyline points=\"{}\" fill=\"none\" stroke=\"#7A3DB8\" stroke-width=\"2\" stroke-linejoin=\"round\"/>\n</svg>\n", (0..=240).map(|i| { let x = i as f64 / 10.0; pa(x, family(&fu, &fv, x).2) }).collect::<Vec<_>>().join(" ")); save("readme-figure.svg", &o); }
    println!("== figure 2: a square of the family that is not inscribed");
    { let x = 13.9; let (a, b, _) = family(&fu, &fv, x); let (p, r) = ((a - b) / 2.0, (a + b) / 2.0); let (u1, u2, v3, v4) = (ev(&fu, x - p), ev(&fu, x + r), ev(&fv, x + p), ev(&fv, x - r)); let y = (u1 + u2 + v3 + v4) / 4.0;
      let c = [(x - p, y - (a + b) / 2.0), (x + r, y - (a - b) / 2.0), (x + p, y + (a + b) / 2.0), (x - r, y + (a - b) / 2.0)]; let e = [u1 - c[0].1, u2 - c[1].1, v3 - c[2].1, v4 - c[3].1]; println!("errors at the corners {:?}", e);
      let h = 1e-5; let d = (family(&fu, &fv, x + h).2 - family(&fu, &fv, x - h).2) / (2.0 * h); println!("A' / 4 = {:.6}", d / 4.0); assert!((d / 4.0 - e[0]).abs() < 1e-4 && (e[0] + e[1]).abs() < 1e-9 && (e[0] - e[2]).abs() < 1e-9 && (e[0] + e[3]).abs() < 1e-9);
      let mut o = String::new(); for t in c { o += &format!("({:.4},{:.4})--", t.0, t.1); } o += "cycle\n"; for k in 0..4 { o += &format!("P{} ({:.4},{:.4}) graph height {:.4}\n", k + 1, c[k].0, c[k].1, c[k].1 + e[k]); } o += &format!("centre ({:.4},{:.4})\n", x, y); print!("{}", o); }
    println!("== figure 3: a kite, and a neck that forces nothing");
    { let e = q(4, 1) / q(6, 5); let u = Pl { x: vec![-e, z(0), e], y: vec![q(2, 5) * e, z(0), q(2, 5) * e] }; let v = Pl { x: u.x.clone(), y: vec![z(4) - q(4, 5) * e, z(4), z(4) - q(4, 5) * e] }; let (s, g) = squares(&u, &v); assert!(s.len() == 1 && g == 0);
      println!("kite u {}\n     v {}\n     square {}", u.tikz(), v.tikz(), sqtikz(&corners(&s[0], &u, &v)));
      let v = pl(&[(0, 0), (300, 270), (390, 189), (780, 540), (1380, 0)], 100); let u = pl(&[(0, 0), (1380, 0)], 100); let (s, g) = squares(&u, &v); println!("neck: Lipschitz constant {:?}, squares {}, families {}", v.lip(), s.len(), g); assert!(s.len() == 1 && g == 0 && v.lip() == q(9, 10));
      println!("     v {}\n     square {}", v.tikz(), sqtikz(&corners(&s[0], &u, &v))); }
    println!("== figure 4: strands that open");
    { let u = pl(&[(-20, 8), (0, 0), (30, 12)], 10); let v = Pl { x: u.x.clone(), y: (0..3).map(|i| u.y[i] + q(121, 125) + q(8, 25) * u.x[i]).collect() }; let (s, g) = squares(&u, &v); println!("rate 8/25 = 2(2/5)^2: squares {}, families {}, slopes of v at most {:?}", s.len(), g, v.lip());
      println!("     u {}\n     v {}", u.tikz(), v.tikz()); for k in &s { println!("     square {}", sqtikz(&corners(k, &u, &v))); }
      let u = pl(&[(-20, 0), (-15, 2), (-10, 0), (-6, 1), (0, -1), (5, 1), (10, 0), (20, 4), (30, 0)], 10); let v = Pl { x: u.x.clone(), y: (0..u.x.len()).map(|i| u.y[i] + q(121, 125) + q(2, 5) * u.x[i]).collect() };
      let (s, g) = squares(&u, &v); println!("rate 2/5: Lipschitz constants {:?}, {:?}; squares {}, families {}", u.lip(), v.lip(), s.len(), g); assert!(s.is_empty() && g == 0 && u.lip() <= q(2, 5) && v.lip() < z(1));
      println!("     u {}\n     v {}", u.tikz(), v.tikz()); }
}
