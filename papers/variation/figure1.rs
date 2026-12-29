// Koch-type curve of Figure 1 and its inscribed rectangles.
// Step n replaces every segment by four segments of ratio r_n=(n+1)/(2(n+2)); start: the quadrilateral named in the .tex.
// Vertices are rounded to integers (unit = 1/10000 of a picture unit); the polygon with these INTEGER vertices is the drawn one.
// Everything reported about it (simple, corners on it) is decided in integer arithmetic (i128).
use std::io::Write;
type P=(i64,i64);
fn orient(a:P,b:P,c:P)->i128{(b.0-a.0) as i128*(c.1-a.1) as i128-(b.1-a.1) as i128*(c.0-a.0) as i128}
fn onseg(a:P,b:P,c:P)->bool{orient(a,b,c)==0&&c.0>=a.0.min(b.0)&&c.0<=a.0.max(b.0)&&c.1>=a.1.min(b.1)&&c.1<=a.1.max(b.1)}
fn meet(a:P,b:P,c:P,d:P)->bool{
 let s=|x:i128|x.signum();
 let(o1,o2,o3,o4)=(s(orient(a,b,c)),s(orient(a,b,d)),s(orient(c,d,a)),s(orient(c,d,b)));
 if o1*o2<0&&o3*o4<0{return true}
 onseg(a,b,c)||onseg(a,b,d)||onseg(c,d,a)||onseg(c,d,b)}
fn simple(v:&[P])->bool{let n=v.len();
 for i in 0..n{let(a,b)=(v[i],v[(i+1)%n]);if a==b{return false}
  for j in i+1..n{let(c,d)=(v[j],v[(j+1)%n]);
   if j==i+1{ if onseg(a,b,d)||onseg(c,d,a){return false} continue}
   if i==0&&j==n-1{ if onseg(a,b,c)||onseg(c,d,b){return false} continue}
   if meet(a,b,c,d){return false}}}
 true}
fn det3(m:[[i128;3];3])->i128{m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])}
fn det4(m:&[[i128;4];4])->i128{let mut r=0;for k in 0..4{let mut s=[[0i128;3];3];
 for i in 1..4{let mut c=0;for j in 0..4{if j!=k{s[i-1][c]=m[i][j];c+=1}}}
 let t=m[0][k]*det3(s);if k%2==0{r+=t}else{r-=t}}r}
// corners p=A1+s d1,q=A2+t d2 (one diagonal), u=A3+a d3,w=A4+b d4 (other): u+w=p+q, 5(u-w)=R(p-q), R=[c,-sn;sn,c]
// returns numerators of (s,t,a,b) and the common denominator, if all lie in [0,1]
fn solve(e:[(P,P);4],c:i128,sn:i128)->Option<([i128;4],i128)>{
 let d=|k:usize|((e[k].1.0-e[k].0.0) as i128,(e[k].1.1-e[k].0.1) as i128);
 let a=|k:usize|(e[k].0.0 as i128,e[k].0.1 as i128);
 let(d1,d2,d3,d4)=(d(0),d(1),d(2),d(3));let(a1,a2,a3,a4)=(a(0),a(1),a(2),a(3));
 // u+w-p-q=0 ; 5(u-w)-R(p-q)=0
 let m=[[-d1.0,-d2.0,d3.0,d4.0],[-d1.1,-d2.1,d3.1,d4.1],
  [-(c*d1.0-sn*d1.1),c*d2.0-sn*d2.1,5*d3.0,-5*d4.0],[-(sn*d1.0+c*d1.1),sn*d2.0+c*d2.1,5*d3.1,-5*d4.1]];
 let pq=(a1.0-a2.0,a1.1-a2.1);
 let r=[a1.0+a2.0-a3.0-a4.0,a1.1+a2.1-a3.1-a4.1,c*pq.0-sn*pq.1-5*(a3.0-a4.0),sn*pq.0+c*pq.1-5*(a3.1-a4.1)];
 let mut dt=det4(&m);if dt==0{return None}
 let mut x=[0i128;4];for k in 0..4{let mut mm=m;for i in 0..4{mm[i][k]=r[i]}x[k]=det4(&mm)}
 if dt<0{dt=-dt;for k in 0..4{x[k]=-x[k]}}
 if x.iter().all(|&t|t>=0&&t<=dt){Some((x,dt))}else{None}}
fn curve(steps:usize)->Vec<P>{
 
 // clockwise start so that the new vertices lie outside
 let mut v:Vec<(f64,f64)>=vec![(0.0,0.05),(0.18,0.80),(0.90,0.92),(1.12,0.0)];
 for n in 1..=steps{let r=(n as f64+1.0)/(2.0*(n as f64+2.0));let ht=(r-0.25).sqrt();let k=v.len();let mut w=vec![];
  for i in 0..k{let(a,b)=(v[i],v[(i+1)%k]);let d=(b.0-a.0,b.1-a.1);let nn=(-d.1,d.0);
   w.push(a);w.push((a.0+r*d.0,a.1+r*d.1));w.push((a.0+0.5*d.0+ht*nn.0,a.1+0.5*d.1+ht*nn.1));w.push((b.0-r*d.0,b.1-r*d.1));}
  v=w}
 v.iter().map(|p|((p.0*60000.0).round() as i64,(p.1*60000.0).round() as i64)).collect()}
fn main(){
 // validation: unit square data
 let sq=[(0,0),(10,0),(10,10),(0,10)];assert!(simple(&sq));assert!(!simple(&[(0,0),(10,10),(10,0),(0,10)]));
 let e=[((0,0),(10,0)),((10,10),(0,10)),((10,0),(10,10)),((0,10),(0,0))];
 // p on bottom,q on top,u right,w left: square with corners at the midpoints exists only as degenerate family -> singular
 assert!(solve(e,0,5).is_none());
 let e2=[((0,0),(10,1)),((10,10),(0,9)),((10,1),(10,10)),((0,9),(0,0))];let _=e2;
 println!("validation: simple(square)=true simple(bow-tie)=false singular system rejected: ok");
 let steps:usize=std::env::args().nth(1).unwrap().parse().unwrap();
 let minlen:f64=std::env::args().nth(2).unwrap().parse().unwrap();
 let v=curve(steps);let n=v.len();println!("steps {} vertices {} simple {}",steps,n,simple(&v));
 let mut f=std::fs::File::create(std::env::args().nth(3).unwrap()).unwrap();for p in &v{writeln!(f,"{} {}",p.0,p.1).unwrap()}
 let ed:Vec<(P,P)>=(0..n).map(|i|(v[i],v[(i+1)%n])).collect();
 for (c,sn,name) in [(0i128,5i128,"1:1"),(3,4,"2:1"),(4,3,"3:1")]{
  let mut out:Vec<(f64,[usize;4],[f64;8])>=vec![];
  let(cf,sf)=(c as f64/5.0,sn as f64/5.0);
  for i in 0..n{for j in 0..n{ if i==j||(c==0&&j<i){continue}
   let g=|p:P,q:P|{let(px,py,qx,qy)=(p.0 as f64,p.1 as f64,q.0 as f64,q.1 as f64);let(dx,dy)=(px-qx,py-qy);
     let(rx,ry)=(cf*dx-sf*dy,sf*dx+cf*dy);((px+qx+rx)/2.0,(py+qy+ry)/2.0,(px+qx-rx)/2.0,(py+qy-ry)/2.0)};
   let dd=((ed[i].0.0-ed[j].0.0) as f64).hypot((ed[i].0.1-ed[j].0.1) as f64);if dd<minlen{continue}
   let q=[g(ed[i].0,ed[j].0),g(ed[i].0,ed[j].1),g(ed[i].1,ed[j].0),g(ed[i].1,ed[j].1)];
   let mut b=[1e18,-1e18,1e18,-1e18,1e18,-1e18,1e18,-1e18f64];
   for z in q{let zz=[z.0,z.1,z.2,z.3];for k in 0..4{b[2*k]=b[2*k].min(zz[k]);b[2*k+1]=b[2*k+1].max(zz[k])}}
   let hit=|o:usize|->Vec<usize>{(0..n).filter(|&k|{let(a,d)=ed[k];
     (a.0.max(d.0) as f64)>=b[o]-1.0&&(a.0.min(d.0) as f64)<=b[o+1]+1.0&&(a.1.max(d.1) as f64)>=b[o+2]-1.0&&(a.1.min(d.1) as f64)<=b[o+3]+1.0}).collect()};
   let h1=hit(0);if h1.is_empty(){continue}let h2=hit(4);
   for &k in &h1{for &l in &h2{ if let Some((x,dt))=solve([ed[i],ed[j],ed[k],ed[l]],c,sn){
     let pt=|m:usize,w:usize|{let t=x[w] as f64/dt as f64;(ed[m].0.0 as f64+t*(ed[m].1.0-ed[m].0.0) as f64,ed[m].0.1 as f64+t*(ed[m].1.1-ed[m].0.1) as f64)};
     let(p,q,u,w)=(pt(i,0),pt(j,1),pt(k,2),pt(l,3));let dg=(p.0-q.0).hypot(p.1-q.1);
     out.push((dg,[i,j,k,l],[p.0,p.1,u.0,u.1,q.0,q.1,w.0,w.1]))}}}
  }}
  out.sort_by(|a,b|b.0.partial_cmp(&a.0).unwrap());
  println!("shape {} found {}",name,out.len());
  for o in out.iter(){println!("{} {:.0} {:?} {}",name,o.0,o.1,o.2.iter().map(|x|format!("{:.1}",x)).collect::<Vec<_>>().join(" "))}
 }
}
