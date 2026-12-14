{
const $=id=>document.getElementById(id);
const esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const fmt=m=>(m/1000).toLocaleString('it-IT',{minimumFractionDigits:1,maximumFractionDigits:1});
const LS={get(k){try{return JSON.parse(localStorage.getItem(k))}catch(_){return null}},set(k,v){try{localStorage.setItem(k,JSON.stringify(v));return true}catch(_){return false}},del(k){try{localStorage.removeItem(k)}catch(_){}}};
const DEMO=JSON.parse($('demo-data').textContent);
const HABIT=['Via Ugo Bassi','Via Francesco Rizzoli','Strada Maggiore'];
const OVERPASS=['https://overpass-api.de/api/interpreter','https://overpass.private.coffee/api/interpreter','https://maps.mail.ru/osm/tools/overpass/api/interpreter','https://overpass.kumi.systems/api/interpreter'];
const hav=(a,b,c,d)=>{const R=6371000,r=Math.PI/180,x=(d-b)*r*Math.cos((a+c)/2*r),y=(c-a)*r;return Math.hypot(x,y)*R};

/* ---------- geometry ---------- */
function wob(p,seed,amp,ov){
  const q=p.map(a=>a.slice()),L=q.length-1;
  const ext=(i,j)=>{const dx=p[i][0]-p[j][0],dy=p[i][1]-p[j][1],l=Math.hypot(dx,dy)||1;q[i]=[p[i][0]+dx/l*ov,p[i][1]+dy/l*ov]};
  if(ov){ext(0,1);ext(L,L-1)}
  const out=[];let dist=0;
  for(let k=0;k<L;k++){const a=q[k],b=q[k+1],dx=b[0]-a[0],dy=b[1]-a[1],l=Math.hypot(dx,dy)||1,nx=-dy/l,ny=dx/l,n=Math.max(1,Math.ceil(l/6));
    for(let j=0;j<n;j++){const t=j/n,dd=dist+l*t,o=amp*(Math.sin(dd*.11+seed)*.7+Math.sin(dd*.29+seed*3.1)*.3);out.push([a[0]+dx*t+nx*o,a[1]+dy*t+ny*o])}dist+=l}
  out.push(q[L].slice());return out;
}
function along(p,ns){const seg=[];let tot=0;for(let k=1;k<p.length;k++){const l=Math.hypot(p[k][0]-p[k-1][0],p[k][1]-p[k-1][1]);seg.push(l);tot+=l}
  const out=[];let k=0,acc=0;for(let i=0;i<ns;i++){const d=tot*i/(ns-1);while(k<seg.length-1&&acc+seg[k]<d){acc+=seg[k];k++}
    const t=seg[k]?Math.min(1,(d-acc)/seg[k]):0;out.push([p[k][0]+(p[k+1][0]-p[k][0])*t,p[k][1]+(p[k+1][1]-p[k][1])*t])}return out}
function simp(pts,eps){if(pts.length<3)return pts;const a=pts[0],b=pts[pts.length-1],dx=b[0]-a[0],dy=b[1]-a[1],L=Math.hypot(dx,dy)||1e-9;let i=0,m=0;
  for(let k=1;k<pts.length-1;k++){const d=Math.abs(dy*(pts[k][0]-a[0])-dx*(pts[k][1]-a[1]))/L;if(d>m){m=d;i=k}}
  return m>eps?simp(pts.slice(0,i+1),eps).slice(0,-1).concat(simp(pts.slice(i),eps)):[a,b]}

/* ---------- OpenStreetMap ---------- */
async function fetchZone(lat,lon,R=1000){
  const q=`[out:json][timeout:25];way(around:${R},${lat},${lon})[highway~"^(primary|secondary|tertiary|unclassified|residential|living_street|pedestrian|footway|path|steps|service|track|cycleway)$"];out body;>;out skel qt;`;
  let last;
  for(const url of OVERPASS){const ac=new AbortController(),tm=setTimeout(()=>ac.abort(),30000);
    try{status('Scarico le strade da OpenStreetMap… ('+new URL(url).host+')');
      const r=await fetch(url+'?data='+encodeURIComponent(q),{signal:ac.signal});clearTimeout(tm);
      if(!r.ok)throw new Error(new URL(url).host+': HTTP '+r.status);const j=await r.json();if(!j.elements)throw new Error(new URL(url).host+': risposta vuota');return parseOSM(j,lat,lon)}
    catch(e){clearTimeout(tm);last=e.name==='AbortError'?new Error(new URL(url).host+': troppo lento'):e}}
  throw last;
}
function parseOSM(j,lat0,lon0){
  const kx=111320*Math.cos(lat0*Math.PI/180),ky=110540,P=([la,lo])=>[Math.round((lo-lon0)*kx*10)/10,Math.round(-(la-lat0)*ky*10)/10];
  const nd=new Map();let ways=[];
  for(const el of j.elements){if(el.type==='node')nd.set(el.id,[el.lat,el.lon]);else if(el.type==='way')ways.push(el)}
  ways=ways.filter(w=>{const t=w.tags||{},h=t.highway;if(t.access==='private'||t.foot==='no'||t.area==='yes')return false;
    if(h==='service'&&!t.name)return false;if(h==='footway'&&(t.footway==='sidewalk'||t.footway==='crossing'))return false;return true});
  const use=new Map();ways.forEach(w=>w.nodes.forEach((n,i)=>use.set(n,(use.get(n)||0)+(i===0||i===w.nodes.length-1?2:1))));
  const vid=new Map(),nodes=[],names=[''],ni=new Map([['',0]]),edges=[];
  const V=id=>{if(!vid.has(id)){vid.set(id,nodes.length);nodes.push(P(nd.get(id)))}return vid.get(id)};
  for(const w of ways){const nm=String((w.tags||{}).name||'').slice(0,80);if(!ni.has(nm)){ni.set(nm,names.length);names.push(nm)}
    let seg=[w.nodes[0]];
    for(let i=1;i<w.nodes.length;i++){seg.push(w.nodes[i]);
      if(use.get(w.nodes[i])>=2||i===w.nodes.length-1){
        if(seg.length>1&&seg[0]!==seg[seg.length-1]&&seg.every(id=>nd.has(id))){const pts=seg.map(id=>P(nd.get(id)));let len=0;
          for(let k=1;k<pts.length;k++)len+=Math.hypot(pts[k][0]-pts[k-1][0],pts[k][1]-pts[k-1][1]);
          if(len>1){const s=simp(pts,1).slice(1,-1).flat();edges.push([V(seg[0]),V(seg[seg.length-1]),ni.get(nm),Math.round(len*10)/10,s])}}
        seg=[w.nodes[i]]}}}
  return {lat0,lon0,names,nodes,edges,when:Date.now()};
}

/* ---------- state ---------- */
let A=null,mode='none',walked=new Set(),compS=new Set(),grid=new Map(),P={};
let tracks=LS.get('vn-tracks')||[],rec=null,me=null,meAcc=0,route=null,sim=null,fast=false,follow=true,liveToasts=false;
function init(area,m){
  mode=m;const kx=111320*Math.cos(area.lat0*Math.PI/180),ky=110540;
  A={...area,proj:(la,lo)=>[(lo-area.lon0)*kx,-(la-area.lat0)*ky]};
  A.E=area.edges.map(([a,b,n,len,f],i)=>{const p=[area.nodes[a]];for(let k=0;k<f.length;k+=2)p.push([f[k],f[k+1]]);p.push(area.nodes[b]);
    const ns=Math.max(2,Math.round(len/5)+1);return {u:a,v:b,n,len,p,ns,cov:new Uint8Array(ns),cnt:0,sp:along(p,ns),w1:wob(p,i*1.37,1.1,1.8),w2:wob(p,i*2.11+5,1.5,0)}});
  A.adj=area.nodes.map(()=>[]);A.E.forEach((e,i)=>{A.adj[e.u].push([i,e.v]);A.adj[e.v].push([i,e.u])});
  A.total=A.E.reduce((s,e)=>s+e.len,0);A.sLen=area.names.map(()=>0);A.E.forEach(e=>A.sLen[e.n]+=e.len);
  A.named=area.names.map((n,i)=>i).filter(i=>area.names[i]&&A.sLen[i]>0);
  grid=new Map();A.E.forEach((e,i)=>e.sp.forEach(([x,y],j)=>{const k=Math.floor(x/25)+','+Math.floor(y/25);if(!grid.has(k))grid.set(k,[]);grid.get(k).push([i,j,x,y])}));
  let bx=[1e9,1e9,-1e9,-1e9];area.nodes.forEach(([x,y])=>{bx=[Math.min(bx[0],x),Math.min(bx[1],y),Math.max(bx[2],x),Math.max(bx[3],y)]});A.bx=bx;
  P.p1=mk(A.E,'w1');P.p2=mk(A.E,'w2');walked=new Set();route=null;sim=null;
  liveToasts=false;
  if(m==='demo'){A.E.forEach((e,i)=>{if(HABIT.includes(area.names[e.n]))fill(i)});me=A.nodes[nearestNode(A.proj(44.49433,11.34668))].slice()}
  else{for(const t of tracks)replay(t);me=null}
  liveToasts=true;$('zname').textContent=m==='demo'?'Demo: centro di Bologna':'La tua zona';
  rebuild();if(W)fit();ui();req();
}
function nearestNode(pt){let b=0,bd=1e18;A.nodes.forEach((n,i)=>{const d=(n[0]-pt[0])**2+(n[1]-pt[1])**2;if(d<bd){bd=d;b=i}});return b}
function setWalked(i){const e=A.E[i];if(walked.has(i)||e.cnt/e.ns<.7)return false;const n=e.n,before=streetPct(n);walked.add(i);
  if(liveToasts&&A.names[n]&&before<.9&&streetPct(n)>=.9)toast(`<b>${esc(A.names[n])}</b>Via completata. Ora ha il suo nome sulla mappa.`);return true}
function fill(i){const e=A.E[i];e.cov.fill(1);e.cnt=e.ns;return setWalked(i)}
function cover(x,y,r){let ch=false;const cx=Math.floor(x/25),cy=Math.floor(y/25);
  for(let a=-1;a<=1;a++)for(let b=-1;b<=1;b++){const g=grid.get((cx+a)+','+(cy+b));if(!g)continue;
    for(const [i,j,sx,sy] of g){if((sx-x)**2+(sy-y)**2<=r*r){const e=A.E[i];if(!e.cov[j]){e.cov[j]=1;e.cnt++;if(setWalked(i))ch=true}}}}return ch}
function addPt(la,lo,ctx){const p=A.proj(la,lo);let ch=false;
  if(ctx.prev){const d=Math.hypot(p[0]-ctx.prev[0],p[1]-ctx.prev[1]);if(d<150){const n=Math.ceil(d/5);for(let k=1;k<=n;k++)ch=cover(ctx.prev[0]+(p[0]-ctx.prev[0])*k/n,ctx.prev[1]+(p[1]-ctx.prev[1])*k/n,18)||ch}else ch=cover(p[0],p[1],18)}
  else ch=cover(p[0],p[1],18);ctx.prev=p;return ch}
function replay(t){const c={prev:null};for(const [la,lo] of t.p)addPt(la,lo,c)}
function streetPct(n){let w=0;A.E.forEach((e,i)=>{if(e.n===n&&walked.has(i))w+=e.len});return A.sLen[n]?w/A.sLen[n]:0}

/* ---------- routes ---------- */
function dijkstra(a,b,cost){
  const n=A.nodes.length,dist=new Float64Array(n).fill(Infinity),prev=new Int32Array(n).fill(-1),h=[[0,a]];dist[a]=0;
  const push=x=>{h.push(x);let i=h.length-1;while(i){const p=(i-1)>>1;if(h[p][0]<=h[i][0])break;[h[p],h[i]]=[h[i],h[p]];i=p}};
  const pop=()=>{const t=h[0],l=h.pop();if(h.length){h[0]=l;let i=0;for(;;){let m=i;const L=2*i+1,R=L+1;if(L<h.length&&h[L][0]<h[m][0])m=L;if(R<h.length&&h[R][0]<h[m][0])m=R;if(m===i)break;[h[m],h[i]]=[h[i],h[m]];i=m}}return t};
  while(h.length){const [d,x]=pop();if(d>dist[x])continue;if(x===b)break;for(const [e,m] of A.adj[x]){const nd=d+cost(e);if(nd<dist[m]){dist[m]=nd;prev[m]=e;push([nd,m])}}}
  if(dist[b]===Infinity)return null;const steps=[];let x=b;while(x!==a){const e=prev[x],E=A.E[e],o=E.u===x?E.v:E.u;steps.push([e,E.u===o]);x=o}return steps.reverse();
}
const stepEnd=([e,f])=>f?A.E[e].v:A.E[e].u;
function startNode(){return nearestNode(me||[(A.bx[0]+A.bx[2])/2,(A.bx[1]+A.bx[3])/2])}
function suggest(L){const s0=startNode();let best=null;
  for(let t=0;t<220;t++){let n=s0,prev=-1,len=0;const steps=[],used=new Set();
    while(len<L*.5){const o=A.adj[n].filter(([e])=>e!==prev);if(!o.length)break;
      const w=o.map(([e])=>(used.has(e)?.05:1)*(walked.has(e)?.4:4));let r=Math.random()*w.reduce((a,b)=>a+b,0),k=0;while(k<w.length-1&&(r-=w[k])>0)k++;
      const [e,m]=o[k];steps.push([e,A.E[e].u===n]);used.add(e);len+=A.E[e].len;prev=e;n=m}
    const back=dijkstra(n,s0,e=>A.E[e].len*(walked.has(e)||used.has(e)?1.8:1));if(!back)continue;
    for(const s of back){steps.push(s);used.add(s[0]);len+=A.E[s[0]].len}
    let nw=0;used.forEach(e=>{if(!walked.has(e))nw+=A.E[e].len});const sc=nw-Math.abs(len-L)*.8;if(len>0&&(!best||sc>best.sc))best={steps,sc}}
  return best&&build(best.steps,s0)}
function build(steps,s0){const pts=[A.nodes[s0].slice()],cum=[0],ends=[];let d=0,nw=0;const seen=new Set();
  for(const [e,f] of steps){const p=f?A.E[e].p:[...A.E[e].p].reverse();
    for(let k=1;k<p.length;k++){const a=pts[pts.length-1];d+=Math.hypot(p[k][0]-a[0],p[k][1]-a[1]);pts.push(p[k]);cum.push(d)}
    ends.push(d);if(!walked.has(e)&&!seen.has(e)){seen.add(e);nw+=A.E[e].len}}
  return {steps,pts,cum,ends,len:d,nw}}
function goTo(t){const e=A.E[t],s0=startNode(),cost=i=>A.E[i].len*(walked.has(i)?2.2:1);
  const a=dijkstra(s0,e.u,cost),b=dijkstra(s0,e.v,cost);if(!a&&!b){toast('<b>Non ci arrivo</b>Questa via non è collegata alle altre.');return}
  const c=x=>x?x.reduce((s,[i])=>s+cost(i),0):Infinity;let steps=c(a)<=c(b)?[...a,[t,true]]:[...b,[t,false]];
  if(steps.length>1&&steps[steps.length-2][0]===t)steps.pop();show(build(steps,s0))}

/* ---------- canvas ---------- */
const cv=$('cv'),ctx=cv.getContext('2d'),fog=document.createElement('canvas'),fx=fog.getContext('2d');
let W=0,H=0,dpr=1,cam={x:0,y:0,s:1},fitS=1,C={},pattern=null;
const probe=document.createElement('i');probe.style.display='none';document.body.append(probe);
function colors(){for(const k of ['paper','ink','pencil','wash','acc','sheet']){probe.style.color=`var(--${k})`;C[k]=getComputedStyle(probe).color}
  const t=document.createElement('canvas');t.width=t.height=96;const c=t.getContext('2d');c.fillStyle=C.ink;
  for(let i=0;i<500;i++){c.globalAlpha=Math.random()*.05;c.fillRect(Math.random()*96,Math.random()*96,1,1)}pattern=ctx.createPattern(t,'repeat')}
function mk(list,key){const p=new Path2D();for(const e of list){const q=e[key];p.moveTo(q[0][0],q[0][1]);for(let k=1;k<q.length;k++)p.lineTo(q[k][0],q[k][1])}return p}
function rebuild(){if(!A)return;const l=[...walked].map(i=>A.E[i]);P.i1=mk(l,'w1');P.i2=mk(l,'w2');P.c=mk(l,'p');stats()}
function fit(){if(!A)return;const b=A.bx;fitS=Math.min(W/(b[2]-b[0]+30),(H-90)/(b[3]-b[1]+30));
  if(mode==='gps'){fitS=Math.max(fitS,Math.min(W,H)/700)}cam={x:(b[0]+b[2])/2,y:(b[1]+b[3])/2-30/fitS,s:fitS};if(me&&mode==='gps'){cam.x=me[0];cam.y=me[1]}}
function resize(){const r=cv.getBoundingClientRect();const first=!W;W=r.width;H=r.height;dpr=Math.min(devicePixelRatio||1,2.5);
  cv.width=fog.width=Math.round(W*dpr);cv.height=fog.height=Math.round(H*dpr);if(first)fit();req()}
const setW=c=>c.setTransform(dpr*cam.s,0,0,dpr*cam.s,dpr*(W/2-cam.x*cam.s),dpr*(H/2-cam.y*cam.s));
const toS=([x,y])=>[(x-cam.x)*cam.s+W/2,(y-cam.y)*cam.s+H/2];
const toW=(sx,sy)=>[(sx-W/2)/cam.s+cam.x,(sy-H/2)/cam.s+cam.y];
function posAt(d){const c=route.cum;let i=1;while(i<c.length-1&&c[i]<d)i++;const t=Math.max(0,Math.min(1,(d-c[i-1])/((c[i]-c[i-1])||1)));const a=route.pts[i-1],b=route.pts[i];return {p:[a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t],i}}
function trail(){if(!sim)return null;const {p,i}=posAt(sim.d);const t=new Path2D();t.moveTo(route.pts[0][0],route.pts[0][1]);for(let k=1;k<i;k++)t.lineTo(route.pts[k][0],route.pts[k][1]);t.lineTo(p[0],p[1]);return {t,p}}
function recPath(){if(!rec||rec.t.p.length<2)return null;const t=new Path2D();rec.t.p.forEach(([la,lo],k)=>{const p=A.proj(la,lo);k?t.lineTo(p[0],p[1]):t.moveTo(p[0],p[1])});return t}
function render(now){
  ctx.setTransform(1,0,0,1,0,0);ctx.globalAlpha=1;ctx.fillStyle=C.paper;ctx.fillRect(0,0,cv.width,cv.height);ctx.fillStyle=pattern;ctx.fillRect(0,0,cv.width,cv.height);
  if(!A){blank();return}
  const s=cam.s;setW(ctx);ctx.lineCap=ctx.lineJoin='round';ctx.strokeStyle=C.pencil;
  ctx.globalAlpha=.65;ctx.lineWidth=1.3/s;ctx.stroke(P.p1);ctx.globalAlpha=.35;ctx.lineWidth=.8/s;ctx.stroke(P.p2);
  const tr=trail(),rp=recPath();if(tr)me=tr.p;
  fx.setTransform(1,0,0,1,0,0);fx.globalCompositeOperation='source-over';fx.clearRect(0,0,fog.width,fog.height);fx.globalAlpha=.8;fx.fillStyle=C.paper;fx.fillRect(0,0,fog.width,fog.height);
  setW(fx);fx.globalCompositeOperation='destination-out';fx.lineCap=fx.lineJoin='round';
  for(const [w,a] of [[80,.22],[56,.4],[34,1]]){fx.globalAlpha=a;fx.lineWidth=w;fx.stroke(P.c);if(tr)fx.stroke(tr.t);if(rp)fx.stroke(rp);if(me){fx.beginPath();fx.arc(me[0],me[1],w*.75,0,7);fx.fill()}}
  ctx.setTransform(1,0,0,1,0,0);ctx.globalAlpha=1;ctx.drawImage(fog,0,0);
  setW(ctx);ctx.strokeStyle=C.wash;ctx.globalAlpha=.3;ctx.lineWidth=Math.max(10/s,8);ctx.stroke(P.c);if(tr)ctx.stroke(tr.t);
  ctx.strokeStyle=C.ink;ctx.globalAlpha=.92;ctx.lineWidth=2.4/s;ctx.stroke(P.i1);if(tr)ctx.stroke(tr.t);ctx.globalAlpha=.5;ctx.lineWidth=1.1/s;ctx.stroke(P.i2);
  if(rp){ctx.strokeStyle=C.acc;ctx.globalAlpha=.45;ctx.lineWidth=1.6/s;ctx.stroke(rp)}
  if(route){ctx.globalAlpha=.95;ctx.strokeStyle=C.acc;ctx.lineWidth=3.2/s;ctx.setLineDash([.1/s,8/s]);ctx.lineDashOffset=sim?0:-(now||0)/120/s;
    const r=new Path2D(),st=tr?posAt(sim.d).i:1;r.moveTo(...(tr?tr.p:route.pts[0]));for(let k=st;k<route.pts.length;k++)r.lineTo(...route.pts[k]);ctx.stroke(r);ctx.setLineDash([])}
  if(me&&meAcc>12&&!sim){ctx.globalAlpha=.15;ctx.fillStyle=C.wash;ctx.beginPath();ctx.arc(me[0],me[1],meAcc,0,7);ctx.fill()}
  ctx.setTransform(dpr,0,0,dpr,0,0);ctx.globalAlpha=1;labels();if(mode==='demo')landmarks();
  if(me){const [mx,my]=toS(me);
    if((sim||rec)&&!matchMedia('(prefers-reduced-motion:reduce)').matches){const ph=((now||0)%1400)/1400;ctx.globalAlpha=1-ph;ctx.strokeStyle=C.acc;ctx.lineWidth=2;ctx.beginPath();ctx.arc(mx,my,7+14*ph,0,7);ctx.stroke()}
    ctx.globalAlpha=1;ctx.fillStyle=C.acc;ctx.strokeStyle=C.sheet;ctx.lineWidth=3;ctx.beginPath();ctx.arc(mx,my,7,0,7);ctx.fill();ctx.stroke()}
}
function blank(){ctx.setTransform(dpr,0,0,dpr,0,0);ctx.strokeStyle=C.pencil;ctx.lineCap='round';
  for(let k=0;k<9;k++){ctx.globalAlpha=.18;ctx.lineWidth=1.2;ctx.beginPath();const y=H*(k+1)/10;ctx.moveTo(-10,y+Math.sin(k)*20);
    for(let x=0;x<=W+20;x+=30)ctx.lineTo(x,y+Math.sin(x*.01+k)*14);ctx.stroke();
    ctx.beginPath();const x0=W*(k+1)/10;ctx.moveTo(x0,-10);for(let y=0;y<=H+20;y+=30)ctx.lineTo(x0+Math.sin(y*.012+k*2)*12,y);ctx.stroke()}ctx.globalAlpha=1}
function landmarks(){const T=A.proj(44.49433,11.34668),PM=A.proj(44.49371,11.34311);
  const [x,y]=toS(T);ctx.strokeStyle=C.ink;ctx.fillStyle=C.sheet;ctx.lineWidth=1.6;ctx.globalAlpha=.85;
  ctx.beginPath();ctx.moveTo(x-9,y+2);ctx.lineTo(x-8,y-30);ctx.lineTo(x-3,y-30.5);ctx.lineTo(x-2.5,y+2);ctx.closePath();ctx.fill();ctx.stroke();
  ctx.beginPath();ctx.moveTo(x+1,y+2);ctx.lineTo(x+4,y-17);ctx.lineTo(x+9,y-16);ctx.lineTo(x+7,y+2);ctx.closePath();ctx.fill();ctx.stroke();
  ctx.globalAlpha=1;ctx.font='700 16px Caveat, cursive';ctx.textAlign='left';halo('Due Torri',x+12,y-8);
  const [px,py]=toS(PM);ctx.globalAlpha=.7;ctx.font='600 15px Caveat, cursive';ctx.textAlign='center';halo('Piazza Maggiore',px,py+4);ctx.globalAlpha=1}
function halo(t,x,y){ctx.lineWidth=4;ctx.strokeStyle=C.paper;ctx.lineJoin='round';ctx.strokeText(t,x,y);ctx.fillStyle=C.ink;ctx.fillText(t,x,y)}
function labels(){if(cam.s<fitS*1.25&&cam.s<1.2)return;
  const done=new Map();for(const i of walked){const e=A.E[i];if(!compS.has(e.n))continue;const b=done.get(e.n);if(!b||e.len>b.len)done.set(e.n,e)}
  const boxes=[];ctx.font='700 15px Caveat, cursive';ctx.textAlign='center';ctx.textBaseline='middle';
  for(const [n,e] of done){const p=e.p,a=toS(p[0]),b=toS(p[p.length-1]),len=Math.hypot(b[0]-a[0],b[1]-a[1]),tw=ctx.measureText(A.names[n]).width;if(len<tw*.35)continue;
    const cx=(a[0]+b[0])/2,cy=(a[1]+b[1])/2;if(cx<0||cy<0||cx>W||cy>H)continue;const q=[cx-tw/2-4,cy-10,cx+tw/2+4,cy+10];
    if(boxes.some(o=>o[0]<q[2]&&q[0]<o[2]&&o[1]<q[3]&&q[1]<o[3]))continue;boxes.push(q);
    let ang=Math.atan2(b[1]-a[1],b[0]-a[0]);if(ang>Math.PI/2)ang-=Math.PI;if(ang<-Math.PI/2)ang+=Math.PI;
    ctx.save();ctx.translate(cx,cy);ctx.rotate(ang);halo(A.names[n],0,-7);ctx.restore()}ctx.textBaseline='alphabetic'}
let raf=0,last=0;const req=()=>{if(!raf)raf=requestAnimationFrame(frame)};
function frame(t){raf=0;const dt=Math.min(.05,last?(t-last)/1000:0);last=t;
  if(sim&&!sim.paused){sim.d+=dt*(fast?140:45);let ch=false;
    while(sim.i<route.steps.length&&sim.d>=route.ends[sim.i]){ch=fill(route.steps[sim.i][0])||ch;sim.i++}if(ch)rebuild();
    if(follow){const p=posAt(sim.d).p,[sx,sy]=toS(p);if(sx<W*.2||sx>W*.8||sy<H*.25||sy>H*.75){cam.x+=(p[0]-cam.x)*.04;cam.y+=(p[1]-cam.y)*.04}}
    if(sim.d>=route.len){me=route.pts[route.pts.length-1].slice();sim=null;route=null;ui();toast('<b>Giro finito</b>La mappa si è allargata un po\'.')}}
  render(t);if((sim&&!sim.paused)||route||rec)req();else last=0}

/* ---------- stats & ui ---------- */
function stats(){let w=0;walked.forEach(i=>w+=A.E[i].len);const pc=Math.round(w/A.total*100);
  const sp=A.names.map(()=>0);walked.forEach(i=>sp[A.E[i].n]+=A.E[i].len);const cl=A.named.filter(n=>sp[n]/A.sLen[n]>=.9);compS=new Set(cl);
  $('pct').textContent=pc+'%';$('km').textContent=fmt(w);$('kmt').textContent=fmt(A.total);$('vie').textContent=cl.length;$('vlab').textContent=cl.length===1?'via completata':'vie completate';$('viet').textContent=A.named.length;$('bar').style.width=Math.max(pc,1)+'%'}
let tt=0;
function toast(html,act,fn,stay){$('tmsg').innerHTML=html;const b=$('tact');b.hidden=!act;if(act){b.textContent=act;b.onclick=()=>{hideT();fn()}}
  $('toast').classList.add('on');clearTimeout(tt);if(!stay)tt=setTimeout(hideT,4200)}
const hideT=()=>$('toast').classList.remove('on');$('tx').onclick=hideT;
function status(t){const s=$('status');s.hidden=!t;s.textContent=t||''}
function ui(){$('intro').hidden=!!A;$('main').hidden=!A;$('zoom').hidden=$('pctw').hidden=!A;if(!A)return;const demo=mode==='demo';
  $('recA').hidden=demo||!!rec;$('recB').hidden=!rec;$('pA').hidden=!!route;$('pB').hidden=!route;
  $('swap').textContent=demo?(LS.get('vn-area')?'Torna alla mia zona':'Carica la mia zona'):'Demo di Bologna';
  $('fast').hidden=!demo;$('reset').hidden=!demo;$('here').hidden=demo;$('exp').hidden=!tracks.length;
  if(route){$('ptxt').innerHTML=`<b>Giro di ${fmt(route.len)} km</b><br>di cui ${fmt(route.nw)} su vie mai fatte`;
    $('go').hidden=!demo&&!!rec;$('go').textContent=demo?(sim?(sim.paused?'Riprendi':'Pausa'):'Simula'):'Parti'}
  $('warn').textContent=demo?'Demo con le strade del centro di Bologna: la camminata è simulata.':
    'Tieni lo schermo acceso mentre cammini. Se blocchi l\'iPhone o cambi app, il browser smette di leggere il GPS e quel tratto non viene contato.';
  liveTxt()}
function liveTxt(){if(!rec)return;const s=Math.floor((Date.now()-rec.start)/1000),t=`${Math.floor(s/60)}:${String(s%60).padStart(2,'0')}`;
  $('live').innerHTML=`<b>In cammino · ${t}</b>${fmt(rec.dist)} km · ${rec.newE} tratti nuovi`;$('dtime').textContent=t;$('ddist').textContent=`${fmt(rec.dist)} km · ${rec.newE} tratti nuovi`}
function show(r){if(!r){toast('<b>Nessun giro trovato</b>Prova un\'altra lunghezza.');return}route=r;sim=null;ui();req()}

/* ---------- GPS ---------- */
const geo=()=>new Promise((res,rej)=>{if(!navigator.geolocation)return rej(new Error('nogeo'));navigator.geolocation.getCurrentPosition(res,rej,{enableHighAccuracy:true,timeout:20000,maximumAge:60000})});
function geoErr(e){const m=e&&e.code===1?'Hai negato la posizione. Su iPhone: Impostazioni › Privacy › Localizzazione › Safari, poi riprova.':
  e&&e.message==='nogeo'?'Questo browser non dà la posizione.':'Non riesco a leggere la posizione. Se stai guardando l\'anteprima dentro Claude, apri la versione pubblicata.';
  toast(`<b>Posizione non disponibile</b>${m}`,null,null,true)}
async function loadZone(){status('Cerco la tua posizione…');let pos;
  try{pos=await geo()}catch(e){status();geoErr(e);return}
  const {latitude:la,longitude:lo}=pos.coords;status('Scarico le strade da OpenStreetMap…');
  try{const area=await fetchZone(la,lo);status();if(!area.edges.length){toast('<b>Nessuna strada trovata</b>Qui OpenStreetMap non ha vie pedonali.');return}
    if(!LS.set('vn-area',area))toast('<b>Zona caricata</b>Non sono riuscito a salvarla: al prossimo avvio andrà riscaricata.');
    me=null;init(area,'gps');me=A.proj(la,lo);meAcc=pos.coords.accuracy;fit();req()}
  catch(e){status();toast('<b>Download non riuscito</b>I server di OpenStreetMap non rispondono. Riprova tra poco.<br><small>'+esc(e&&e.message||e)+'</small>','Riprova',loadZone,true)}}
let wl=null;
async function lock(){try{if(navigator.wakeLock&&rec&&document.visibilityState==='visible')wl=await navigator.wakeLock.request('screen')}catch(_){}}
function startRec(){if(!navigator.geolocation){geoErr(new Error('nogeo'));return}
  const t={s:Date.now(),p:[]};tracks.push(t);rec={t,ctx:{prev:null},dist:0,newE:0,start:Date.now(),hidden:0};follow=true;
  rec.watch=navigator.geolocation.watchPosition(onPos,e=>{if(e.code===1){stopRec();geoErr(e)}},{enableHighAccuracy:true,maximumAge:0,timeout:30000});
  rec.timer=setInterval(liveTxt,1000);lock();ui();req()}
function onPos(pos){if(!A||!rec)return;const {latitude:la,longitude:lo,accuracy:ac}=pos.coords;me=A.proj(la,lo);meAcc=ac;
  if(ac<=40){const p=rec.t.p,l=p[p.length-1];let ok=true;
    if(l){const d=hav(l[0],l[1],la,lo),dt=Math.max(1,(pos.timestamp-l[2])/1000);if(d<4||d/dt>12)ok=false;else rec.dist+=d}
    if(ok){const before=walked.size;p.push([+la.toFixed(6),+lo.toFixed(6),pos.timestamp]);if(addPt(la,lo,rec.ctx)){rec.newE+=walked.size-before;rebuild()}
      if(p.length%5===0)saveTracks()}}
  if(follow){const [sx,sy]=toS(me);if(sx<W*.25||sx>W*.75||sy<H*.25||sy>H*.75){cam.x=me[0];cam.y=me[1]}}req()}
function saveTracks(){if(!LS.set('vn-tracks',tracks))toast('<b>Memoria piena</b>Esporta le camminate in GPX e cancellane qualcuna.')}
function stopRec(){if(!rec)return;navigator.geolocation.clearWatch(rec.watch);clearInterval(rec.timer);
  if(rec.t.p.length<2)tracks=tracks.filter(t=>t!==rec.t);saveTracks();const r=rec;rec=null;try{wl&&wl.release()}catch(_){}wl=null;$('dark').hidden=true;
  ui();toast(`<b>Camminata salvata</b>${fmt(r.dist)} km, ${r.newE} tratti nuovi.`)}
document.addEventListener('visibilitychange',()=>{if(!rec)return;if(document.visibilityState==='hidden')rec.hidden=Date.now();
  else{lock();if(rec.hidden&&Date.now()-rec.hidden>30000)toast('<b>Il GPS si è fermato</b>Mentre lo schermo era spento non ho registrato: quel tratto non conta.');rec.hidden=0;rec.ctx.prev=null}});

/* ---------- GPX ---------- */
function importGPX(files){let n=0,pts=0;const rd=f=>f.text().then(txt=>{const x=new DOMParser().parseFromString(txt,'application/xml');
    const seg=[...x.getElementsByTagName('trkseg')];const groups=seg.length?seg.map(s=>[...s.getElementsByTagName('trkpt')]):[[...x.getElementsByTagName('rtept')]];
    for(const g of groups){const p=g.map(e=>[+e.getAttribute('lat'),+e.getAttribute('lon'),Date.parse((e.getElementsByTagName('time')[0]||{}).textContent)||0]).filter(q=>isFinite(q[0])&&isFinite(q[1]));
      if(p.length>1){tracks.push({s:p[0][2]||Date.now(),p,imp:1});n++;pts+=p.length}}});
  Promise.all([...files].map(rd)).then(()=>{saveTracks();if(mode==='gps'){const before=walked.size;liveToasts=false;tracks.slice(-n).forEach(replay);liveToasts=true;rebuild();
      toast(`<b>${n} ${n===1?'traccia importata':'tracce importate'}</b>${walked.size-before} tratti nuovi in questa zona.`)}
    else toast(`<b>${n} ${n===1?'traccia importata':'tracce importate'}</b>Le vedi quando torni alla tua zona.`);ui();req()})
  .catch(()=>toast('<b>File non letto</b>Serve un file .gpx.'))}
function exportGPX(){const x=s=>new Date(s).toISOString();
  const body=tracks.map(t=>`<trk><name>Vie nuove ${x(t.s)}</name><trkseg>${t.p.map(([la,lo,ts])=>`<trkpt lat="${la}" lon="${lo}">${ts?`<time>${x(ts)}</time>`:''}</trkpt>`).join('')}</trkseg></trk>`).join('');
  const blob=new Blob([`<?xml version="1.0" encoding="UTF-8"?><gpx version="1.1" creator="Vie nuove" xmlns="http://www.topografix.com/GPX/1/1">${body}</gpx>`],{type:'application/gpx+xml'});
  const a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download='vie-nuove.gpx';document.body.append(a);a.click();a.remove();
  toast('<b>Copia pronta</b>Se non parte il download, apri la webapp nel browser e non dentro un\'altra app.')}

/* ---------- events ---------- */
$('load').onclick=loadZone;$('demo').onclick=()=>init(DEMO,'demo');
$('swap').onclick=()=>{if(mode==='demo'){const a=LS.get('vn-area');a?init(a,'gps'):loadZone()}else{if(rec)stopRec();init(DEMO,'demo')}};
$('here').onclick=()=>{if(rec){toast('<b>Prima termina la camminata</b>');return}loadZone()};
$('rec').onclick=startRec;$('stop').onclick=stopRec;
$('darkb').onclick=()=>{$('dark').hidden=false;liveTxt()};$('dark').ondblclick=()=>{$('dark').hidden=true};
let lastTap=0;$('dark').addEventListener('touchend',e=>{const n=Date.now();if(n-lastTap<350){$('dark').hidden=true;e.preventDefault()}lastTap=n});
$('imp').onclick=()=>$('file').click();$('file').onchange=e=>{if(e.target.files.length)importGPX(e.target.files);e.target.value=''};
$('exp').onclick=exportGPX;
let wipeArm=0;$('wipe').onclick=()=>{if(Date.now()-wipeArm>4000){wipeArm=Date.now();toast('<b>Sicuro?</b>Tocca di nuovo per cancellare tutte le camminate salvate.');return}
  tracks=[];LS.del('vn-tracks');if(rec)stopRec();if(mode==='gps'){const a=LS.get('vn-area');if(a)init(a,'gps')}ui();toast('<b>Camminate cancellate</b>')};
document.querySelectorAll('[data-km]').forEach(b=>b.onclick=()=>{hideT();show(suggest(+b.dataset.km*1000))});
$('go').onclick=()=>{if(mode==='demo'){if(!sim){sim={d:0,i:0,paused:false};follow=true}else sim.paused=!sim.paused;ui();req()}else{if(!rec)startRec();ui()}};
$('cancel').onclick=()=>{sim=null;route=null;ui();req()};
$('fast').onclick=e=>{fast=!fast;e.currentTarget.setAttribute('aria-pressed',fast)};
$('reset').onclick=()=>{init(DEMO,'demo');toast('<b>Si riparte dalle solite vie</b>Ugo Bassi, Rizzoli, Strada Maggiore: il giro di sempre.')};
const zoomAt=(f,sx,sy)=>{const [wx,wy]=toW(sx,sy);cam.s=Math.max(Math.min(fitS*.8,.3),Math.min(8,cam.s*f));cam.x=wx-(sx-W/2)/cam.s;cam.y=wy-(sy-H/2)/cam.s;req()};
$('zin').onclick=()=>zoomAt(1.5,W/2,H/2);$('zout').onclick=()=>zoomAt(1/1.5,W/2,H/2);
cv.addEventListener('wheel',e=>{e.preventDefault();const r=cv.getBoundingClientRect();zoomAt(Math.exp(-e.deltaY*.0015),e.clientX-r.left,e.clientY-r.top)},{passive:false});
const ptr=new Map();let gest=null;
cv.addEventListener('pointerdown',e=>{cv.setPointerCapture(e.pointerId);const r=cv.getBoundingClientRect();ptr.set(e.pointerId,[e.clientX-r.left,e.clientY-r.top]);gest={tap:ptr.size===1,start:[e.clientX,e.clientY]}});
cv.addEventListener('pointermove',e=>{if(!ptr.has(e.pointerId))return;const r=cv.getBoundingClientRect(),np=[e.clientX-r.left,e.clientY-r.top],op=ptr.get(e.pointerId);
  if(ptr.size===1){cam.x-=(np[0]-op[0])/cam.s;cam.y-=(np[1]-op[1])/cam.s;if(Math.hypot(e.clientX-gest.start[0],e.clientY-gest.start[1])>8){gest.tap=false;follow=false}}
  else if(ptr.size===2){gest.tap=false;follow=false;const o=[...ptr.entries()].find(([k])=>k!==e.pointerId)[1];
    const d0=Math.hypot(op[0]-o[0],op[1]-o[1]),d1=Math.hypot(np[0]-o[0],np[1]-o[1]),m=[(np[0]+o[0])/2,(np[1]+o[1])/2],m0=[(op[0]+o[0])/2,(op[1]+o[1])/2];
    cam.x-=(m[0]-m0[0])/cam.s;cam.y-=(m[1]-m0[1])/cam.s;if(d0>0)zoomAt(d1/d0,m[0],m[1])}
  ptr.set(e.pointerId,np);req()});
cv.addEventListener('pointerup',e=>{if(!ptr.has(e.pointerId))return;const p=ptr.get(e.pointerId);ptr.delete(e.pointerId);if(gest&&gest.tap&&!ptr.size)tap(p[0],p[1]);if(ptr.size)gest.tap=false});
cv.addEventListener('pointercancel',e=>ptr.delete(e.pointerId));
function segD(p,a,b){const dx=b[0]-a[0],dy=b[1]-a[1],l=dx*dx+dy*dy||1,t=Math.max(0,Math.min(1,((p[0]-a[0])*dx+(p[1]-a[1])*dy)/l));return Math.hypot(p[0]-a[0]-dx*t,p[1]-a[1]-dy*t)}
function tap(sx,sy){if(!A)return;const w=toW(sx,sy);let best=-1,bd=18/cam.s;
  A.E.forEach((e,i)=>{for(let k=1;k<e.p.length;k++){const d=segD(w,e.p[k-1],e.p[k]);if(d<bd){bd=d;best=i}}});
  if(best<0){hideT();return}const e=A.E[best],nm=A.names[e.n]||'Via senza nome',pc=A.names[e.n]?Math.round(streetPct(e.n)*100):(walked.has(best)?100:0);
  toast(`<b>${esc(nm)}</b>${pc?`Percorsa al ${pc}%`:'Mai percorsa'}`,sim?null:'Portami qui',()=>goTo(best),true)}

/* ---------- start ---------- */
colors();new ResizeObserver(resize).observe(cv);
matchMedia('(prefers-color-scheme:dark)').addEventListener('change',()=>{colors();req()});
new MutationObserver(()=>{colors();req()}).observe(document.documentElement,{attributes:true,attributeFilter:['data-theme']});
document.fonts&&document.fonts.ready.then(req);
const saved=LS.get('vn-area');if(saved&&saved.edges){init(saved,'gps');geo().then(p=>{if(mode!=='gps'||rec)return;me=A.proj(p.coords.latitude,p.coords.longitude);meAcc=p.coords.accuracy;req()}).catch(()=>{})}else ui();
if('serviceWorker' in navigator&&location.protocol==='https:')navigator.serviceWorker.register('sw.js').catch(()=>{});
}
