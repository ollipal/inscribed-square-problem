// figures: computes the pictures of "Very rough Jordan curves without small inscribed squares" and readme-figure.svg.
//   rustc -O -o figures figures.rs && ./figures OUTDIR
// writes fig1.tikz ... fig4.tikz and readme-figure.svg into OUTDIR.
// Floating point: the program draws; it proves nothing.  The square on the ellipse is given by its formula.  The double
// spirals are drawn with strands that approach the circle much more slowly than those of the paper (function rad);
// only the left part of Figure 2 uses the function h of the paper, with kappa = 6.
use std::f64::consts::PI;
use std::fmt::Write as _;
type P = (f64, f64);
fn add(a: P, b: P) -> P { (a.0 + b.0, a.1 + b.1) }
fn sub(a: P, b: P) -> P { (a.0 - b.0, a.1 - b.1) }
fn mul(s: f64, a: P) -> P { (s * a.0, s * a.1) }
fn len(a: P) -> f64 { a.0.hypot(a.1) }
fn pol(r: f64, t: f64) -> P { (r * t.cos(), r * t.sin()) }
fn smooth(t: f64) -> f64 { let t = t.clamp(0.0, 1.0); t * t * (3.0 - 2.0 * t) }

// radius of the strand at the parameter p in the sketches; b = (circle, size, rate)
fn rad(p: f64, b: (f64, f64, f64)) -> f64 { b.0 + b.1 * (-b.2 * p).exp() + 0.25 * (-4.0 * p).exp() }
// the outer end of the strand: modulus from 3 down to rad(0), bent to the real axis at modulus 3
fn outer(r: &dyn Fn(f64) -> f64, n: usize) -> Vec<P> {
    let (mut lo, mut hi) = (-3.0, 0.0);
    for _ in 0..80 { let m = 0.5 * (lo + hi); if r(m) > 3.0 { lo = m } else { hi = m } }
    let p0 = hi;
    (0..n).map(|k| { let p = p0 * (1.0 - k as f64 / n as f64); let m = r(p); pol(m, p * smooth(3.0 - m)) }).collect()
}
// the double spiral with T turns: strand A (from (3,0) inwards), turning arc, strand B (outwards to (-3,0))
fn double(t: usize, b: (f64, f64, f64), m: usize) -> [Vec<P>; 3] {
    let r = |p: f64| rad(p, b);
    let q = 2.0 * PI * t as f64;
    let mut a = outer(&r, 24);
    let mut bb = a.clone();
    let steps = |to: f64| (to / (2.0 * PI) * m as f64).ceil() as usize;
    let n = steps(q + PI);
    for k in 0..=n { let p = (q + PI) * k as f64 / n as f64; a.push(pol(r(p), p)); }
    let n = steps(q);
    for k in 0..=n { let p = q * k as f64 / n as f64; bb.push(pol(r(p), p)); }
    let mut bb: Vec<P> = bb.into_iter().map(|z| mul(-1.0, z)).collect();
    bb.reverse();
    let e = r(q) - r(q + PI);
    let mut h = vec![];
    for k in 0..=16 {
        let u = PI * k as f64 / 16.0;
        let (x, y) = (0.5 * u.sin(), 0.5 * (1.0 - u.cos()));
        let ang = PI + e * x;
        h.push(pol((1.0 - y) * r(q + PI + e * x) + y * r(q + e * x), ang));
    }
    [a, h, bb]
}
fn join(v: &[Vec<P>; 3]) -> Vec<P> { let mut o = v[0].clone(); o.extend(&v[1][1..]); o.extend(&v[2][1..]); o }

// insert copies of the open curve s (from (3,0) to (-3,0), here run through from left to right) with scale rho at the
// arc length positions pos of the polygon c, in the coordinates (arc length, distance along the normal)
fn insert(c: &[P], s: &[P], pos: &[(f64, f64)]) -> Vec<P> {
    let mut l = vec![0.0];
    for w in c.windows(2) { let d = l[l.len() - 1] + len(sub(w[1], w[0])); l.push(d); }
    let tot = l[l.len() - 1];
    let at = |x: f64| -> P {
        let x = x.clamp(0.0, tot);
        let i = l.partition_point(|&y| y < x).clamp(1, l.len() - 1);
        let t = (x - l[i - 1]) / (l[i] - l[i - 1]).max(1e-12);
        add(c[i - 1], mul(t, sub(c[i], c[i - 1])))
    };
    let tube = |x: f64, y: f64, w: f64| -> P {
        let d = sub(at(x + w), at(x - w));
        let n = len(d).max(1e-12);
        add(at(x), (-y * d.1 / n, y * d.0 / n))
    };
    let mut o = vec![];
    let mut i = 0;
    for &(x, rho) in pos {
        while i < c.len() && l[i] < x - 3.0 * rho { o.push(c[i]); i += 1; }
        for &z in s.iter().rev() { o.push(tube(x + rho * z.0, rho * z.1, 0.3 * rho)); }
        while i < c.len() && l[i] <= x + 3.0 * rho { i += 1; }
    }
    o.extend(&c[i..]);
    o
}
fn length(c: &[P]) -> f64 { c.windows(2).map(|w| len(sub(w[1], w[0]))).sum() }

fn num(x: f64, d: usize) -> String { let y = format!("{:.*}", d, x); if y.trim_start_matches('-').chars().all(|c| c == '0' || c == '.') { "0".into() } else { y } }
fn tikz(v: &[P], style: &str, sc: f64, o: P, d: usize) -> String {
    let mut t = format!("\\draw[{}]", style);
    let mut last = String::new();
    let mut k = 0;
    for z in v {
        let s = format!("({},{})", num(o.0 + z.0 * sc, d), num(o.1 + z.1 * sc, d));
        if s == last { continue; }
        if k > 0 { t.push_str("--"); }
        if k % 9 == 0 { t.push('\n'); }
        t.push_str(&s);
        last = s;
        k += 1;
    }
    t.push_str(";\n");
    t
}
fn tsq(q: &[P], sc: f64, o: P) -> String {
    let mut t = String::from("\\draw[sq] ");
    for z in q { write!(t, "({:.3},{:.3})--", o.0 + z.0 * sc, o.1 + z.1 * sc).unwrap(); }
    t.push_str("cycle;\n");
    for z in q { writeln!(t, "\\fill[squareC] ({:.3},{:.3}) circle (1.5pt);", o.0 + z.0 * sc, o.1 + z.1 * sc).unwrap(); }
    t
}
fn svg(v: &[P], col: &str, w: f64, o: P, sc: f64, close: bool) -> String {
    let mut t = format!("<path fill=\"none\" stroke-linejoin=\"round\" stroke-linecap=\"round\" stroke=\"{}\" stroke-width=\"{}\" d=\"M", col, w);
    for (i, z) in v.iter().enumerate() { write!(t, "{}{:.2} {:.2}", if i > 0 { "L" } else { "" }, o.0 + sc * z.0, o.1 - sc * z.1).unwrap(); }
    if close { t.push('Z'); }
    t.push_str("\"/>\n");
    t
}
// the curve of the paper: power h(p) = exp(-k(e^p-1)), first strand up to the parameter pmax
fn true_strand(k: f64, pmax: f64) -> Vec<P> {
    let mut v = vec![];
    for i in 0..=30 { let m = 3.0 - i as f64 / 30.0; let p = (1.0 - (m * m - 1.0).ln() / k).ln(); v.push(pol(m, p * smooth(3.0 - m))); }
    let p2 = (1.0 - 3f64.ln() / k).ln();
    let n = 160;
    for i in 1..=n { let p = p2 + (pmax - p2) * i as f64 / n as f64; v.push(pol((1.0 + (-k * (p.exp() - 1.0)).exp()).sqrt(), p)); }
    v
}
fn main() {
    let dir = std::env::args().nth(1).expect("OUTDIR");
    let save = |n: &str, s: &str| std::fs::write(format!("{}/{}", dir, n), s).unwrap();
    let loose = (0.35, 1.45, 0.16);
    let tiny = (0.75, 1.0, 0.2);

    // ---- Figure 1: an ellipse with its square; double spirals inserted; zoom with the next generation
    let (a, b): P = (2.0, 1.45);
    let sq = a * b / (a * a + b * b).sqrt();
    let square = [(sq, sq), (-sq, sq), (-sq, -sq), (sq, -sq)];
    let t0 = (sq / b).atan2(sq / a); // parameter of the first corner
    let ell: Vec<P> = (0..=2400).map(|k| { let t = t0 + 2.0 * PI * k as f64 / 2400.0; (a * t.cos(), b * t.sin()) }).collect();
    println!("square on the ellipse: corners (+-s, +-s), s = {:.6}; s^2/a^2+s^2/b^2-1 = {:.1e}", sq, sq * sq / (a * a) + sq * sq / (b * b) - 1.0);
    // arc length of the four corners, spirals evenly between them
    let mut l = vec![0.0]; for w in ell.windows(2) { let d = l[l.len() - 1] + len(sub(w[1], w[0])); l.push(d); }
    let corner: Vec<f64> = [t0, PI - t0, PI + t0, 2.0 * PI - t0, 2.0 * PI + t0].iter().map(|&t| l[((t - t0) / (2.0 * PI) * 2400.0).round() as usize]).collect();
    let mut pos = vec![];
    for j in 0..4 { let n = if j % 2 == 0 { 4 } else { 3 }; for k in 0..n { pos.push((corner[j] + (corner[j + 1] - corner[j]) * (k as f64 + 0.5) / n as f64, 0.115)); } }
    let sp1 = join(&double(1, loose, 40));
    let one = insert(&ell, &sp1, &pos);
    let big = join(&double(1, loose, 160));
    let line: Vec<P> = big.iter().rev().cloned().collect();
    let tot = length(&line);
    let small = join(&double(1, tiny, 26));
    let n2 = 38;
    let pos2: Vec<(f64, f64)> = (0..n2).map(|k| (tot * (k as f64 + 0.5) / n2 as f64, 0.056)).collect();
    let two = insert(&line, &small, &pos2);
    let sc = 1.1;
    let mut f = String::new();
    f += &tikz(&ell[..].iter().step_by(24).cloned().collect::<Vec<P>>(), "curve,line width=1pt", sc, (0.0, 0.0), 2);
    f += &tsq(&square, sc, (0.0, 0.0));
    let o2 = (5.05, 0.0);
    f += &tikz(&one, "curve,line width=0.6pt", sc, o2, 2);
    f += &tsq(&square, sc, o2);
    // the spiral with the zoom: the one at the right end
    let zi = 12usize;
    let zc = { let i = l.partition_point(|&y| y < pos[zi].0); ell[i] };
    let zz = (o2.0 + sc * zc.0, o2.1 + sc * zc.1);
    let zr = 0.115 * 2.6 * sc;
    let (o3, s3) = ((10.6, 0.0), 0.86);
    writeln!(f, "\\draw[discC,line width=0.8pt] ({:.3},{:.3}) circle ({:.3});", zz.0, zz.1, zr).unwrap();
    writeln!(f, "\\draw[discC,line width=0.8pt] ({:.3},{:.3}) circle ({:.3});", o3.0, o3.1, 2.6 * s3).unwrap();
    // two tangent lines of the circles
    let dv = sub(o3, zz); let dl = len(dv); let al = dv.1.atan2(dv.0); let be = ((zr - 2.6 * s3) / dl).acos();
    for sg in [1.0, -1.0] { let p = add(zz, pol(zr, al + sg * be)); let q = add(o3, pol(2.6 * s3, al + sg * be)); writeln!(f, "\\draw[discC,line width=0.4pt] ({:.3},{:.3})--({:.3},{:.3});", p.0, p.1, q.0, q.1).unwrap(); }
    let inside: Vec<P> = two.iter().cloned().filter(|z| len(*z) <= 2.6).collect();
    f += &tikz(&inside, "curve,line width=0.5pt", s3, o3, 2);
    save("fig1.tikz", &f);

    // ---- README figure
    let mut g = String::from("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 472 412\" width=\"472\" height=\"412\">\n<rect width=\"472\" height=\"412\" fill=\"#fff\"/>\n");
    let (c1, k1) = ((150.0, 270.0), 66.0);
    let (c2, k2) = ((345.0, 122.0), 41.0);
    g += &svg(&one, "#000", 1.1, c1, k1, false);
    g += &svg(&square, "#D1342F", 2.2, c1, k1, true);
    for z in square { writeln!(g, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"4\" fill=\"#D1342F\"/>", c1.0 + k1 * z.0, c1.1 - k1 * z.1).unwrap(); }
    let zi = 3usize;
    let zc = { let i = l.partition_point(|&y| y < pos[zi].0); ell[i] };
    let zz = (c1.0 + k1 * zc.0, c1.1 - k1 * zc.1);
    let (r1, r2) = (0.115 * 2.6 * k1, 2.6 * k2);
    let dv = sub(c2, zz); let dl = len(dv); let al = dv.1.atan2(dv.0); let be = ((r1 - r2) / dl).acos();
    for sg in [1.0, -1.0] { let p = add(zz, pol(r1, al + sg * be)); let q = add(c2, pol(r2, al + sg * be)); g += &svg(&[(p.0, -p.1), (q.0, -q.1)], "#2A7DE1", 0.9, (0.0, 0.0), 1.0, false); }
    writeln!(g, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"{:.2}\" fill=\"none\" stroke=\"#2A7DE1\" stroke-width=\"1.6\"/>", zz.0, zz.1, r1).unwrap();
    writeln!(g, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"{:.2}\" fill=\"#fff\" stroke=\"#2A7DE1\" stroke-width=\"1.6\"/>", c2.0, c2.1, r2).unwrap();
    g += &svg(&inside, "#000", 0.9, c2, k2, false);
    g.push_str("</svg>\n");
    save("readme-figure.svg", &g);

    // ---- Figure 2: the double spiral (true and as a sketch) and the limit of the turning arc
    let mut f = String::new();
    let sc = 0.74;
    let st = true_strand(6.0, 3.0 * PI);
    let stm: Vec<P> = st.iter().map(|&z| mul(-1.0, z)).collect();
    let ends = |s: f64| vec![(3.0 * s, 0.0), (3.25 * s, 0.0)];
    for v in [&st, &stm, &ends(1.0), &ends(-1.0)] { f += &tikz(v, "curve,line width=0.9pt", sc, (0.0, 0.0), 2); }
    let sqc: Vec<P> = (0..4).map(|k| pol(1.0, 0.32 + PI / 2.0 * k as f64)).collect();
    f += &tsq(&sqc, sc, (0.0, 0.0));
    let o = (5.35, 0.0);
    let sc = 0.86;
    let wide = (0.95, 0.85, 0.12);
    let [aa, hh, bb] = double(2, wide, 60);
    f += &tikz(&aa, "famC,line width=0.9pt,line join=round", sc, o, 2);
    f += &tikz(&hh, "curve,line width=0.9pt", sc, o, 3);
    f += &tikz(&bb, "curve,line width=0.9pt", sc, o, 2);
    writeln!(f, "\\draw[help] ({:.3},{:.3}) circle ({:.3});", o.0, o.1, sc * wide.0).unwrap();
    let q = 4.0 * PI;
    let e1 = mul(-rad(q + PI, wide), (1.0, 0.0));
    writeln!(f, "\\node[famC] at ({:.3},{:.3}) {{$A$}};\n\\node at ({:.3},{:.3}) {{$B$}};", o.0 + 2.75 * sc, 0.25, o.0 - 2.75 * sc, -0.25).unwrap();
    writeln!(f, "\\draw[discC,line width=0.8pt] ({:.3},{:.3}) circle ({:.3});", o.0 + sc * (e1.0 - 0.03), o.1, 0.17).unwrap();
    let (u0, k) = ((11.8, -0.75), 1.5);
    let half: Vec<P> = (0..=32).map(|i| { let t = PI * i as f64 / 32.0; (0.5 * t.sin(), 0.5 * (1.0 - t.cos())) }).collect();
    let mut u = vec![(-1.9, 0.0)]; u.extend(&half); u.push((-1.9, 1.0));
    f += &tikz(&u, "curve,line width=1pt", k, u0, 3);
    f += &tsq(&[(-1.0, 0.0), (0.0, 0.0), (0.0, 1.0), (-1.0, 1.0)], k, u0);
    let mut l1 = |x: f64, y: f64, s: &str| writeln!(f, "\\node at ({:.3},{:.3}) {{{}}};", u0.0 + k * x, u0.1 + k * y, s).unwrap();
    l1(0.0, -0.22, "$\\zeta_3$"); l1(-1.0, -0.22, "$\\zeta_4$"); l1(-1.0, 1.22, "$\\zeta_1$"); l1(0.0, 1.22, "$\\zeta_2$");
    l1(0.68, 0.5, "$H$"); l1(-1.7, 1.2, "$B$"); l1(-1.7, -0.2, "$A$");
    save("fig2.tikz", &f);

    // ---- Figure 4: one singular point, and singular points everywhere
    let mut f = String::new();
    let base: Vec<P> = (0..=6000).map(|i| (15.0 * i as f64 / 6000.0, 0.0)).collect();
    let mut ps: Vec<(f64, f64)> = (0..13).map(|k| { let c = 12.7 * 0.66f64.powi(k); (c, 0.054 * c) }).collect();
    ps.reverse();
    let bead = insert(&base, &join(&double(1, loose, 44)), &ps);
    let thin = |v: &[P]| -> Vec<P> { let mut o: Vec<P> = vec![v[0]]; for i in 1..v.len() - 1 { let (p, q) = (o[o.len() - 1], v[i + 1]); let d = sub(q, p); let n = len(d); let e = sub(v[i], p); if n > 0.0 && ((d.0 * e.1 - d.1 * e.0).abs() / n > 0.004 || len(e) > 1.0) { o.push(v[i]); } } o.push(v[v.len() - 1]); o };
    f += &tikz(&thin(&bead), "curve,line width=0.6pt", 1.0, (0.0, 0.0), 2);
    f += "\\fill (0,0) circle (1.6pt) node[above] {$x$};\n";
    let p1: Vec<(f64, f64)> = (0..3).map(|k| (2.5 + 5.0 * k as f64, 0.72)).collect();
    let l1c = insert(&base, &big, &p1);
    let tot = length(&l1c);
    let n2 = 96;
    let p2: Vec<(f64, f64)> = (0..n2).map(|k| (tot * (k as f64 + 0.5) / n2 as f64, 0.042)).collect();
    let l2 = insert(&l1c, &small, &p2);
    f += &tikz(&thin(&l2), "curve,line width=0.45pt", 1.0, (0.0, -2.6), 2);
    save("fig4.tikz", &f);

    // ---- Figure 3: left, the nested choice of v; right, the curve through the small sets in two cells
    let mut f = String::new();
    let (e1, d1, e2, d2, e3) = (0.62, 0.26, 0.17, 0.07, 0.05);
    let s = 0.72; // one unit of the discs in cm
    let w = (0.13, 0.21);
    let v0 = (4.6, 0.0);
    let cm = |a: P, b: P| (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0);
    let near = |z: P, e: f64| ((z.0 / e).round() * e, (z.1 / e).round() * e);
    // v_m: the point nearest to v with w + c v in the lattice e Z[i]
    let step = |v: P, c: P, e: f64| { let z = near(add(w, cm(c, v)), e); let n = c.0 * c.0 + c.1 * c.1; mul(1.0 / n, cm((c.0, -c.1), sub(z, w))) };
    let c = [(1.0, 0.0), (0.0, 1.0), (1.0, 1.0)];
    let v1 = step(v0, c[0], e1); let v2 = step(v1, c[1], e2); let v3 = step(v2, c[2], e3);
    println!("figure 3: |v1-v0| = {:.3} <= {:.3}, |v2-v1| = {:.3} <= {:.3}, |v3-v2| = {:.3} <= {:.3}", len(sub(v1, v0)), e1 / 2f64.sqrt(), len(sub(v2, v1)), e2 / 2f64.sqrt(), len(sub(v3, v2)), e3 / 2.0);
    let put = |z: P| mul(s, z);
    let circ = |f: &mut String, z: P, r: f64, st: &str| { let q = put(z); writeln!(f, "\\{} ({:.3},{:.3}) circle ({:.3});", st, q.0, q.1, r * s).unwrap(); };
    let dots = |f: &mut String, ctr: P, r: f64, e: f64, d: f64| {
        let n = (r / e).ceil() as i64 + 1; let g = near(ctr, e);
        for i in -n..=n { for j in -n..=n { let z = add(g, (i as f64 * e, j as f64 * e)); if len(sub(z, ctr)) + d <= r { circ(f, z, d, "fill[black!45]"); } } }
    };
    let p = [add(w, cm(c[0], v0)), add(w, cm(c[1], v0)), add(w, cm(c[2], v0))];
    dots(&mut f, p[0], 1.0, e1, 0.16);
    dots(&mut f, p[1], 1.0, e2, 0.045);
    dots(&mut f, add(w, cm(c[2], v1)), d1 * 2f64.sqrt(), e3, 0.014);
    for (k, r) in [(0usize, 1.0), (1, 1.0), (2, 2f64.sqrt())] {
        circ(&mut f, p[k], r, "draw[discC,line width=0.8pt]");
        circ(&mut f, add(w, cm(c[k], v1)), r * d1, "draw[discC,line width=0.5pt]");
    }
    let q: Vec<P> = [(0.0, 0.0), c[0], c[2], c[1]].iter().map(|&c| add(w, cm(c, v3))).collect();
    let _ = d2;
    f += &tsq(&q, s, (0.0, 0.0));
    let lab = |f: &mut String, z: P, t: &str| writeln!(f, "\\node at ({:.3},{:.3}) {{{}}};", z.0, z.1, t).unwrap();
    let q0 = put(q[0]);
    lab(&mut f, (q0.0 - 0.25, q0.1 - 0.2), "$w$");
    lab(&mut f, add(put(p[0]), (0.0, -1.0)), "$w+B$");
    lab(&mut f, add(put(p[1]), (0.0, 1.0)), "$w+iB$");
    lab(&mut f, add(put(p[2]), (0.0, 1.27)), "$w+(1+i)B$");
    // right: two cells
    let o = (6.3, 1.75);
    let mid = |x: f64| 0.22 * (1.1 * x).sin();
    let edge = |sg: f64| -> Vec<P> { (0..=80).map(|i| { let x = 8.6 * i as f64 / 80.0; (x, mid(x) + sg * (1.45 + 0.08 * (2.3 * x).cos())) }).collect() };
    let fc: Vec<P> = (0..=300).map(|i| { let x = 8.6 * i as f64 / 300.0; (x, mid(x) + 0.16 * (7.0 * x).sin() + 0.07 * (17.0 * x).cos()) }).collect();
    f += &tikz(&edge(1.0), "gray,line width=0.8pt", 1.0, o, 2);
    f += &tikz(&edge(-1.0), "gray,line width=0.8pt", 1.0, o, 2);
    f += &tikz(&fc, "gray,line width=0.5pt", 1.0, o, 2);
    let hexa = |c: P, r: f64| -> Vec<P> { (0..=6).map(|k| add(c, pol(r, PI / 3.0 * k as f64 + PI / 6.0))).collect() };
    let walls = [0.45, 4.3, 8.15];
    for (j, &x) in walls.iter().enumerate() {
        let t = 0.08 * (j as f64 - 1.0);
        let top = mid(x) + 1.45 + 0.08 * (2.3 * x).cos(); let bot = mid(x) - 1.45 - 0.08 * (2.3 * x).cos();
        f += &tikz(&[(x, bot), (x + 0.07, 0.5 * bot), (x, 0.0), (x - 0.06 + t, 0.5 * top), (x, top)], "help", 1.0, o, 2);
    }
    let ys = [0.75, -0.55, 0.95, -0.95, 0.3, -0.8, 0.85, 0.05, 1.0, -0.6];
    let small_h = 0.866 * 0.045;
    let mut path = vec![(0.0, 0.05), (walls[0], 0.0)];
    let mut hex = String::new();
    for (i, y) in ys.iter().enumerate() {
        let cell = i / 5;
        let c = (walls[cell] + 0.6 + 0.665 * (i % 5) as f64, y + mid(walls[cell] + 0.6 + 0.665 * (i % 5) as f64));
        let r = 0.26; let hw = 0.866 * r;
        hex += &tikz(&hexa(c, r), "discC,fill=discC!10,line width=0.6pt", 1.0, o, 3);
        path.push((c.0 - hw, c.1 + 0.03));
        for (k, dy) in [0.09, -0.08, 0.07].iter().enumerate() {
            let sgn = if i % 2 == 0 { 1.0 } else { -1.0 };
            let e = (c.0 + 0.12 * (k as f64 - 1.0), c.1 + sgn * dy);
            hex += &tikz(&hexa(e, 0.045), "discC,fill=discC!45,line width=0.3pt", 1.0, o, 3);
            path.push((e.0 - small_h, e.1)); path.push((e.0 + small_h, e.1));
        }
        path.push((c.0 + hw, c.1 - 0.02));
        if i % 5 == 4 { path.push((walls[cell + 1], 0.0)); }
    }
    path.push((8.6, 0.12));
    f += &hex;
    f += &tikz(&path, "curve,line width=0.8pt", 1.0, o, 3);
    for (j, &x) in walls.iter().enumerate() { writeln!(f, "\\fill ({:.3},{:.3}) circle (1.3pt);", o.0 + x, o.1).unwrap(); lab(&mut f, (o.0 + x, o.1 - 1.85 + mid(x)), ["$\\mu_{j}$", "$\\mu_{j+1}$", "$\\mu_{j+2}$"][j]); }
    save("fig3.tikz", &f);
}
