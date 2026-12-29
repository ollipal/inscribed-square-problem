// figures: computes the pictures of "Arcs and spirals without inscribed squares" and the file readme-figure.svg.
//   rustc -O -o figures figures.rs && ./figures OUTDIR
// writes fig1a.tikz ... fig4b.tikz and readme-figure.svg into OUTDIR and prints the squares that are drawn.
// Floating point: the program draws; it proves nothing.  Every drawn curve is a polygon through points of the
// curve computed from its formula; every drawn square is exact or solved by Newton's method (residuals printed).
use std::f64::consts::PI;
use std::fmt::Write as _;
type P = (f64, f64);

fn h(p: f64) -> f64 { (-8.0 * (p / 2.0).sinh()).exp() }
fn r(p: f64) -> f64 { (1.0 + h(p)).sqrt() }
fn ell(p: f64) -> f64 { 4.0 * (p / 2.0).cosh() }
fn slope(p: f64) -> f64 { ell(p) * h(p) / (2.0 * (1.0 + h(p))) }
fn psi() -> f64 { -1.0 - PI / 2.0 + slope(-1.0).atan() }
fn delta() -> f64 { r(-1.0) * (-1.0 - psi()).sin() }
fn tj() -> f64 { r(-1.0) * (-1.0 - psi()).cos() }
// arm A in the coordinates (t,y), z = t u + y v, u = e^{i psi}
fn arm(p: f64) -> P { let a = p - psi(); (r(p) * a.cos(), r(p) * a.sin()) }
fn neg(z: P) -> P { (-z.0, -z.1) }
fn s(w: f64) -> f64 { w * w * (3.0 - 2.0 * w) }
// the outer piece of A: height y over t >= t_J
fn outer(t: f64) -> f64 { if t <= 10.0 { delta() } else if t < 90.0 { delta() * (1.0 - s((t - 10.0) / 80.0)) } else { 0.0 } }

// one spiral of the arc, centre c, scale q, as three polygons: A with its outer piece, B with its outer piece, the circle
fn spiral(c: f64, q: f64) -> [Vec<P>; 3] {
    let mut a: Vec<P> = vec![];
    for k in 0..=40 { let t = 90.0 - 2.0 * k as f64; a.push((t, outer(t))); }
    a.push((tj(), delta()));
    for k in 1..=60 { a.push(arm(-1.0 + 3.0 * k as f64 / 60.0)); }
    let b: Vec<P> = a.iter().map(|&z| neg(z)).collect();
    let o: Vec<P> = (0..=60).map(|k| { let x = 2.0 * PI * k as f64 / 60.0; (x.cos(), x.sin()) }).collect();
    let m = |v: Vec<P>| v.into_iter().map(|z| (c + q * z.0, q * z.1)).collect::<Vec<P>>();
    [m(a), m(b), m(o)]
}
fn tikz(v: &[P], style: &str, sc: f64, d: usize) -> String {
    let mut o = format!("\\draw[{}]", style);
    for (i, z) in v.iter().enumerate() {
        if i > 0 { o.push_str("--"); }
        if i % 8 == 0 { o.push('\n'); }
        let f = |x: f64| { let y = format!("{:.*}", d, x * sc); if y.trim_start_matches('-').chars().all(|c| c == '0' || c == '.') { "0".to_string() } else { y } };
        write!(o, "({},{})", f(z.0), f(z.1)).unwrap();
    }
    o.push_str(";\n");
    o
}
fn tsq(q: &[P; 4], sc: f64) -> String {
    let mut o = String::from("\\draw[sq] ");
    for z in q { write!(o, "({:.4},{:.4})--", z.0 * sc, z.1 * sc).unwrap(); }
    o.push_str("cycle;\n");
    for z in q { writeln!(o, "\\fill[sqC] ({:.4},{:.4}) circle (1.5pt);", z.0 * sc, z.1 * sc).unwrap(); }
    o
}
fn svg(v: &[P], col: &str, w: f64, o: P, sc: f64) -> String {
    let mut t = String::from("<path fill=\"none\" stroke-linejoin=\"round\" stroke-linecap=\"round\" ");
    write!(t, "stroke=\"{}\" stroke-width=\"{}\" d=\"M", col, w).unwrap();
    for (i, z) in v.iter().enumerate() { write!(t, "{}{:.2} {:.2}", if i > 0 { "L" } else { "" }, o.0 + sc * z.0, o.1 - sc * z.1).unwrap(); }
    t.push_str("\"/>\n");
    t
}
// sketch of the inner turns: the same construction with T = 1 and the radius 1 + 0.6 exp(-0.15 p)
fn sketch() -> [Vec<P>; 3] {
    let rs = |p: f64| 1.0 + 0.6 * (-0.15 * p).exp();
    let at = |p: f64| (rs(p) * p.cos(), rs(p) * p.sin());
    let a: Vec<P> = (0..=150).map(|k| at(3.0 * PI * k as f64 / 150.0)).collect();
    let b: Vec<P> = (0..=100).map(|k| neg(at(2.0 * PI * k as f64 / 100.0))).collect();
    let (p0, p1) = (at(3.0 * PI), neg(at(2.0 * PI)));
    let e = rs(2.0 * PI) - rs(3.0 * PI);
    let tan = |p: f64, sg: f64| { let d = -0.09 * (-0.15 * p).exp(); let v = (d * p.cos() - rs(p) * p.sin(), d * p.sin() + rs(p) * p.cos()); let n = v.0.hypot(v.1); (sg * v.0 / n, sg * v.1 / n) };
    let (t0, t1) = (tan(3.0 * PI, 1.0), tan(2.0 * PI, -1.0));
    let c = (0..=24).map(|k| { let t = k as f64 / 24.0; let (f0, f1) = (1.0 - s(t), s(t)); let (g0, g1) = (2.0 * e * t * (1.0 - t) * (1.0 - t), 2.0 * e * t * t * (1.0 - t));
        (f0 * p0.0 + f1 * p1.0 + g0 * t0.0 + g1 * t1.0, f0 * p0.1 + f1 * p1.1 + g0 * t0.1 + g1 * t1.1) }).collect();
    [a, b, c]
}
fn newton<const N: usize>(f: &dyn Fn(&[f64; N]) -> [f64; N], mut x: [f64; N]) -> ([f64; N], f64) {
    for _ in 0..60 {
        let y = f(&x);
        let mut m = [[0.0; 8]; 8];
        for j in 0..N { let mut z = x; let e = 1e-6 * (1.0 + x[j].abs()); z[j] += e; let yp = f(&z); z[j] -= 2.0 * e; let ym = f(&z);
            for i in 0..N { m[i][j] = (yp[i] - ym[i]) / (2.0 * e); } }
        for i in 0..N { m[i][N] = -y[i]; }
        for c in 0..N { let mut b = c; for i in c..N { if m[i][c].abs() > m[b][c].abs() { b = i; } } m.swap(c, b);
            if m[c][c].abs() < 1e-14 { return (x, 1e9); }
            for i in 0..N { if i != c { let q = m[i][c] / m[c][c]; for k in c..=N { m[i][k] -= q * m[c][k]; } } } }
        for i in 0..N { x[i] += (m[i][N] / m[i][i]).clamp(-0.5, 0.5); }
    }
    let e = f(&x).iter().fold(0.0f64, |a, b| a.max(b.abs()));
    (x, e)
}

fn main() {
    let dir = std::env::args().nth(1).expect("output directory");
    let put = |n: &str, t: &str| std::fs::write(format!("{}/{}", dir, n), t).unwrap();
    println!("psi {:.6}  delta {:.6}  t_J {:.6}  r(-1) {:.6}", psi(), delta(), tj(), r(-1.0));
    assert!((psi() + 1.4230781).abs() < 1e-6 && (delta() - 3.326254).abs() < 2e-6);

    // Figure 1: the arc to scale (t from 0 to 300), one double spiral to scale, the inner turns as a sketch
    let mut f = String::new();
    let mut g = String::new();
    for n in 0..4 { let q = 3f64.powi(-n); let v = spiral(200.0 * q, q);
        for (k, w) in v.iter().enumerate() { f += &tikz(w, if n > 1 { "curve,line width=0.5pt" } else { "curve,line width=0.8pt" }, 0.05, 4); let _ = k;
            g += &svg(w, "#000", if n > 1 { 0.9 } else { 1.2 }, (18.0, 62.0), 1.46); }
        let (hi, lo) = (110.0 * q, 290.0 * q / 3.0);
        f += &tikz(&[(lo, 0.0), (if n < 3 { hi } else { hi }, 0.0)], "curve,line width=0.8pt", 0.05, 4);
        g += &svg(&[(lo, 0.0), (hi, 0.0)], "#000", 1.2, (18.0, 62.0), 1.46); }
    put("fig1a.tikz", &f);
    let v = spiral(0.0, 1.0);
    let cut = |w: &[P], q: f64| w.iter().cloned().filter(|z| z.0.hypot(z.1) <= q).collect::<Vec<P>>();
    let mut f = String::new();
    f += &tikz(&cut(&v[0], 15.0), "curve", 0.17, 3); f += &tikz(&cut(&v[1], 15.0), "curveB", 0.17, 3); f += &tikz(&v[2], "curve", 0.17, 3);
    put("fig1b.tikz", &f);
    let o1 = (112.0, 270.0);
    g += "<circle cx=\"310\" cy=\"62\" r=\"21\" fill=\"none\" stroke=\"#2A7DE1\" stroke-width=\"1.2\" stroke-dasharray=\"4 3\"/>\n";
    g += &svg(&cut(&v[0], 15.0), "#000", 1.5, o1, 6.6); g += &svg(&cut(&v[1], 15.0), "#7A3DB8", 1.5, o1, 6.6); g += &svg(&v[2], "#000", 1.5, o1, 6.6);
    g += "<circle cx=\"112\" cy=\"270\" r=\"101\" fill=\"none\" stroke=\"#2A7DE1\" stroke-width=\"1.2\" stroke-dasharray=\"4 3\"/>\n";
    g += "<circle cx=\"112\" cy=\"270\" r=\"11\" fill=\"none\" stroke=\"#2A7DE1\" stroke-width=\"1.2\" stroke-dasharray=\"3 2\"/>\n";
    let k = sketch();
    put("fig1c.tikz", &(tikz(&k[0], "curve", 1.55, 3) + &tikz(&k[1], "curveB", 1.55, 3) + &tikz(&k[2], "curve,sqC", 1.55, 3)));
    let o2 = (346.0, 270.0);
    g += &svg(&k[0], "#000", 1.5, o2, 60.0); g += &svg(&k[1], "#7A3DB8", 1.5, o2, 60.0); g += &svg(&k[2], "#000", 1.5, o2, 60.0);
    g += "<circle cx=\"346\" cy=\"270\" r=\"60\" fill=\"none\" stroke=\"#888\" stroke-width=\"1\" stroke-dasharray=\"4 3\"/>\n";
    g += "<circle cx=\"346\" cy=\"270\" r=\"108\" fill=\"none\" stroke=\"#2A7DE1\" stroke-width=\"1.2\" stroke-dasharray=\"4 3\"/>\n";
    g += "<path stroke=\"#2A7DE1\" stroke-width=\"1\" stroke-dasharray=\"4 3\" d=\"M301 81L175 191M123 270L238 270\"/>\n";
    g += "<circle cx=\"18\" cy=\"62\" r=\"3\" fill=\"#000\"/>\n";
    g += "<text x=\"14\" y=\"84\" font-family=\"serif\" font-style=\"italic\" font-size=\"17\">x</text>\n";
    put("readme-figure.svg", &format!("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 472 412\" width=\"472\" height=\"412\">\n<rect width=\"472\" height=\"412\" fill=\"#fff\"/>\n{}</svg>\n", g));

    // Figure 3: logarithmic spirals.  z_k = e^{w theta_k}, w = i - kappa; unknowns theta_0..theta_3, kappa; gauge theta_0 = 0
    let zk = |ka: f64, th: f64| -> P { let m = (-ka * th).exp(); (m * th.cos(), m * th.sin()) };
    let eqs = |x: &[f64; 4]| -> [f64; 4] { // corners z0 (theta=0), z1, z2, z3 with z1 - z0 = i (z3 - z0)... in the order z0,z1,z2,z3
        let (a, b, c, d) = (zk(x[3], 0.0), zk(x[3], x[0]), zk(x[3], x[1]), zk(x[3], x[2]));
        let e = (b.0 - a.0, b.1 - a.1);
        [c.0 - (b.0 - e.1), c.1 - (b.1 + e.0), d.0 - (a.0 - e.1), d.1 - (a.1 + e.0)] };
    let mut best: Option<[f64; 4]> = None;
    for i in -22..=22 { for j in -22..=22 { for l in -22..=22 {
        let x0 = [i as f64 * 0.4 + 0.1, j as f64 * 0.4 + 0.1, l as f64 * 0.4 + 0.1, 0.1002746561];
        let e = eqs(&x0); if e.iter().map(|v| v * v).sum::<f64>() > 0.25 { continue; }
        let (x, err) = newton(&eqs, x0);
        let q = zk(x[3], x[0]); let side = (q.0 - 1.0).hypot(q.1);
        if err < 1e-11 && side > 0.05 && (x[3] - 0.1002746561).abs() < 1e-6 { best = Some(x); }
    } } }
    let x = best.expect("square on the logarithmic spiral");
    println!("log spiral: kappa* = {:.12}, angles 0, {:.6}, {:.6}, {:.6}, residual {:.1e}", x[3], x[0], x[1], x[2], eqs(&x).iter().fold(0.0f64, |a, b| a.max(b.abs())));
    let ka = x[3];
    let q = [zk(ka, 0.0), zk(ka, x[0]), zk(ka, x[1]), zk(ka, x[2])];
    let big = q.iter().map(|z| z.0.hypot(z.1)).fold(0.0, f64::max);
    let lo = -(1.12 * big).ln() / ka;
    let c: Vec<P> = (0..=420).map(|k| zk(ka, lo + 0.08 * k as f64)).collect();
    let sc = 2.0 / (1.12 * big);
    put("fig3a.tikz", &(tikz(&c, "curve", sc, 3) + &tsq(&q, sc)));
    let kb = 10.0 / 43.0;
    let c: Vec<P> = (0..=300).map(|k| zk(kb, 0.08 * k as f64)).collect();
    let d: Vec<P> = c.iter().map(|&z| neg(z)).collect();
    put("fig3b.tikz", &(tikz(&c, "curve", 2.0, 3) + &tikz(&d, "curveB", 2.0, 3)));
    let c: Vec<P> = (0..=1200).map(|k| { let u = 6.0 * (k as f64 / 1200.0).powf(2.0 / 3.0); (u * (u * u).cos(), u * (u * u).sin()) }).collect();
    let d: Vec<P> = c.iter().map(|&z| neg(z)).collect();
    put("fig3c.tikz", &(tikz(&c, "curve", 1.0 / 3.0, 3) + &tikz(&d, "curveB", 1.0 / 3.0, 3)));

    // Figure 4a: gamma, the segment to t = -100, two half circles of radius 100 and the segment y = 200
    let strip = |sc: f64| { let mut f = String::new(); for n in 0..4 { let q = 3f64.powi(-n); for w in spiral(200.0 * q, q).iter() { f += &tikz(w, "curve,line width=0.6pt", sc, 4); } f += &tikz(&[(290.0 * q / 3.0, 0.0), (110.0 * q, 0.0)], "curve,line width=0.6pt", sc, 4); } f += &tikz(&[(0.0, 0.0), (3.6, 0.0)], "curve,line width=0.6pt", sc, 4); f };
    let sc = 0.0155;
    let mut c: Vec<P> = vec![(290.0, 0.0), (300.0, 0.0)];
    for k in 1..=40 { let a = -PI / 2.0 + PI * k as f64 / 40.0; c.push((300.0 + 100.0 * a.cos(), 100.0 + 100.0 * a.sin())); }
    for k in 0..=40 { let a = PI / 2.0 + PI * k as f64 / 40.0; c.push((-100.0 + 100.0 * a.cos(), 100.0 + 100.0 * a.sin())); }
    c.push((0.0, 0.0));
    let q = [(100.0, 0.0), (300.0, 0.0), (300.0, 200.0), (100.0, 200.0)];
    put("fig4a.tikz", &(strip(sc) + &tikz(&c, "curve", sc, 4) + &tsq(&q, sc)));

    // Figure 4b: J_*; one corner on the arc at t in (110,190), one on the ray at angle 1, two on the circle of radius 300
    let e1 = (1f64.cos(), 1f64.sin());
    let on = |t: f64| -> P { (t, -outer(200.0 - t)) };
    let eq = |x: &[f64; 3]| -> [f64; 3] { let a = on(100.0 * x[0]); let w = (100.0 * x[1], 100.0 * x[2]); let b = (a.0 + w.0, a.1 + w.1); let c = (b.0 + w.1, b.1 - w.0); let d = (a.0 + w.1, a.1 - w.0);
        [(b.0 * e1.1 - b.1 * e1.0) / 100.0, (c.0.hypot(c.1) - 300.0) / 100.0, (d.0.hypot(d.1) - 300.0) / 100.0] };
    let (x, err) = newton(&eq, [1.58, -0.72, 1.33]);
    let a = on(100.0 * x[0]); let w = (100.0 * x[1], 100.0 * x[2]);
    let q = [a, (a.0 + w.0, a.1 + w.1), (a.0 + w.0 + w.1, a.1 + w.1 - w.0), (a.0 + w.1, a.1 - w.0)];
    println!("J_*: corners {:?}, residual {:.1e}", q.map(|z| (format!("{:.3}", z.0), format!("{:.3}", z.1))), err);
    let ang = |z: P| z.1.atan2(z.0);
    assert!(err < 1e-10 && (110.0..190.0).contains(&a.0) && ang(q[2]) < 0.99 && ang(q[2]) > 0.01 && ang(q[3]) > 0.01 && ang(q[3]) < 0.99);
    let tf = (1.0f64 / 299.0).asin(); let al = (299.0f64 * 299.0 - 1.0).sqrt();
    let mut c: Vec<P> = vec![(290.0, 0.0), (al, 0.0)];
    for k in 1..=6 { let f = (PI / 2.0 + tf) * k as f64 / 6.0; c.push((al + f.sin(), 1.0 - f.cos())); }
    for k in 0..=50 { let t = tf + (1.0 - 2.0 * tf) * k as f64 / 50.0; c.push((300.0 * t.cos(), 300.0 * t.sin())); }
    let refl = |z: P| { let (c1, s1) = (1f64.cos(), 1f64.sin()); (c1 * z.0 + s1 * z.1, s1 * z.0 - c1 * z.1) };
    for k in (0..=6).rev() { let f = (PI / 2.0 + tf) * k as f64 / 6.0; c.push(refl((al + f.sin(), 1.0 - f.cos()))); }
    c.push((0.0, 0.0));
    put("fig4b.tikz", &(strip(sc) + &tikz(&c, "curve", sc, 4) + &tsq(&q, sc)));
}
