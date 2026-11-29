import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';import{join}from'node:path';const c2=process.env.MAKEFUN_INPUT_DIR??'/input';const cg=process.env.MAKEFUN_OUTPUT_DIR??'/output';const v='URFDLB';const B=100_000_000;const bk=14;const aI=0.5;const bz=100;const ax=(e)=>e.k*1e12-e.at;const z=[[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]];function E(c){const au=(c/9)|0,ap=((c%9)/3)|0,d=c%3;switch(au){case 0:return[d-1,1,ap-1];case 1:return[1,1-ap,1-d];case 2:return[d-1,1-ap,1];case 3:return[d-1,-1,1-ap];case 4:return[-1,1-ap,d-1];default:return[1-d,1-ap,-1];}}
const aQ=(bA,p)=>bA.join(',')+'|'+p.join(',');const a5=new Map();for(let c=0;c<54;c++)a5.set(aQ(E(c),z[(c/9)|0]),c);const M=(p)=>z.findIndex((q)=>q[0]===p[0]&&q[1]===p[1]&&q[2]===p[2]);function ab(aY){const F=new Int32Array(54);for(let c=0;c<54;c++)F[c]=a5.get(aQ(aY(E(c)),aY(z[(c/9)|0])));return F;}
const bB=[];for(let au=0;au<6;au++){const r=z[au];const aY=(q)=>{const al=r[0]*q[0]+r[1]*q[1]+r[2]*q[2];const dk=r[1]*q[2]-r[2]*q[1],dl=r[2]*q[0]-r[0]*q[2],dm=r[0]*q[1]-r[1]*q[0];return[-dk+r[0]*al,-dl+r[1]*al,-dm+r[2]*al];};const F=new Int32Array(54);for(let c=0;c<54;c++){const bA=E(c),p=z[(c/9)|0];const bl=bA[0]*r[0]+bA[1]*r[1]+bA[2]*r[2]===1;F[c]=bl?a5.get(aQ(aY(bA),aY(p))):c;}
bB.push(F);}
function N(o,G){let r=o.split('');for(const j of G){const au=(j/3)|0,a6=(j%3)+1;for(let e=0;e<a6;e++){const aa=new Array(54);for(let c=0;c<54;c++)aa[bB[au][c]]=r[c];r=aa;}}
return r.join('');}
const n='UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB';const ch=(q)=>[q[1],q[2],q[0]];const a7=ab(ch);const V=z.map((p)=>M(ch(p)));function s(o){const aa=new Array(54);for(let c=0;c<54;c++)aa[a7[c]]=v[V[v.indexOf(o[c])]];return aa.join('');}
const f=[[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];const g=[[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];const O=['URF','UFL','ULB','UBR','DFR','DLF','DBL','DRB'];const i=['UR','UF','UL','UB','DR','DF','DL','DB','FR','FL','BL','BR'];function h(o){const d=new Int8Array(40);for(let a=0;a<8;a++){let P=0;while(o[f[a][P]]!=='U'&&o[f[a][P]]!=='D')P++;const b6=o[f[a][(P+1)%3]],a8=o[f[a][(P+2)%3]];const m=O.findIndex((p)=>p[1]===b6&&p[2]===a8);d[a]=m;d[8+a]=P;}
for(let a=0;a<12;a++){const r=o[g[a][0]],aa=o[g[a][1]];const m=i.findIndex((p)=>(p[0]===r&&p[1]===aa)||(p[0]===aa&&p[1]===r));d[16+a]=m;d[28+a]=i[m][0]===r?0:1;}
return d;}
function H(d){const o=n.split('');for(let a=0;a<8;a++)for(let c=0;c<3;c++)o[f[a][(c+d[8+a])%3]]=O[d[a]][c];for(let a=0;a<12;a++)for(let c=0;c<2;c++)o[g[a][(c+d[28+a])%2]]=i[d[16+a]][c];return o.join('');}
function ci(r,aa){const d=new Int8Array(40);for(let a=0;a<8;a++){d[a]=r[aa[a]];d[8+a]=(r[8+aa[a]]+aa[8+a])%3;}
for(let a=0;a<12;a++){d[16+a]=r[16+aa[16+a]];d[28+a]=(r[28+aa[16+a]]+aa[28+a])&1;}
return d;}
function bm(r){const d=new Int8Array(40);for(let a=0;a<8;a++){d[r[a]]=a;d[8+r[a]]=(3-r[8+a])%3;}
for(let a=0;a<12;a++){d[16+r[16+a]]=a;d[28+r[16+a]]=r[28+a];}
return d;}
const ay=[];for(let j=0;j<18;j++)ay.push(h(N(n,[j])));const C=(d)=>{let e=0;for(let a=0;a<7;a++)e=e*3+d[8+a];return e;};const Q=(d)=>{let e=0;for(let a=0;a<11;a++)e=e*2+d[28+a];return e;};const ac=[];for(let p=0;p<13;p++){ac.push([]);for(let c=0;c<13;c++)ac[p].push(c===0?1:p===0?0:ac[p-1][c-1]+ac[p-1][c]);}
const y=(d)=>{let r=0,by=0;for(let m=11;m>=0;m--)if(d[16+m]>=8){r+=ac[11-m][by+1];by++;}return r;};function u(d,cj,p,W){let bC=0;for(let a=0;a<p;a++){let c=0;for(let m=a+1;m<p;m++)if(d[cj+m]<d[cj+a])c++;bC=bC*(p-a)+c;}
return bC;}
const aM=(d)=>u(d,0,8);const bn=(d)=>u(d,16,8);const bo=(d)=>u(d,24,4);const aN=new Int32Array([0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5]);const T=[0,1,2,9,10,11,4,13,7,16];function l(size,b7,G){const a9=G.length;const e=new Int32Array(size*a9).fill(-1);const aO=new Array(size);aO[0]=new Int8Array(ay[0].length);for(let a=0;a<8;a++)aO[0][a]=a;for(let a=0;a<12;a++)aO[0][16+a]=a;const aR=[0];for(let bp=0;bp<aR.length;bp++){const by=aR[bp];for(let c=0;c<a9;c++){const p=ci(aO[by],ay[G[c]]);const ck=b7(p);e[by*a9+c]=ck;if(aO[ck]===undefined){aO[ck]=p;aR.push(ck);}}}
return e;}
const bg=Array.from({length:18},(_,a)=>a);const aZ=l(2187,C,bg);const a0=l(2048,Q,bg);const aP=l(495,y,bg);const cl=l(40320,aM,bg);const cm=l(40320,bn,T);const bD=l(24,bo,T);function w(dn,b8,bE,bF,a9){const size=dn*b8,e=new Uint8Array(size).fill(255);e[0]=0;let a1=1,al=0;while(a1<size){let ag=0;for(let a=0;a<size;a++){if(e[a]!==al)continue;const r=(a/b8)|0,aa=a-r*b8;for(let j=0;j<a9;j++){const m=bE[r*a9+j]*b8+bF[aa*a9+j];if(e[m]===255){e[m]=al+1;ag++;}}}
if(ag===0)break;a1+=ag;al++;}
return e;}
const c3=w(495,2187,aP,aZ,18);const cn=w(40320,24,cm,bD,10);function bG(c4){const e=new Int32Array(40320*10);for(let a=0;a<40320;a++)for(let c=0;c<10;c++)e[a*10+c]=c4[a*18+T[c]];return e;}
const bH=bG(cl);const co=w(40320,24,bH,bD,10);const aq=ay.map((dp)=>dp.slice(16,28));const ah=[];for(const c5 of[1,-1])for(const dq of[0,1])for(const c6 of[1,-1])for(const c7 of[1,-1])
ah.push((q)=>(dq?[c6*q[2],c5*q[1],c7*q[0]]:[c6*q[0],c5*q[1],c7*q[2]]));const bq=ah.map((c1)=>ah.findIndex((bp)=>[[1,0,0],[0,1,0],[0,0,1]].every((aS)=>bp(c1(aS)).join()===aS.join())));function az(o,F,br){const aa=new Array(54);for(let c=0;c<54;c++)aa[F[c]]=v[br[v.indexOf(o[c])]];return aa.join('');}
const aA=ah.map((c1)=>ab(c1));const aB=ah.map((c1)=>z.map((p)=>M(c1(p))));const ba=ah.map((c1,o)=>{const F=aA[o],c8=aB[o];const bI=[],ai=[],aT=[],R=[];for(let a=0;a<12;a++){const r=F[g[a][0]];const m=g.findIndex((aS)=>aS[0]===r||aS[1]===r);bI.push(m);ai.push(g[m][0]===r?0:1);const cC=v[c8[v.indexOf(i[a][0])]],b6=v[c8[v.indexOf(i[a][1])]];const a6=i.findIndex((p)=>(p[0]===cC&&p[1]===b6)||(p[0]===b6&&p[1]===cC));aT.push(a6);R.push(i[a6][0]===cC?0:1);}
return{bI,ai,aT,R};});function a2(d,o){const e=ba[o],P=new Int8Array(40);for(let a=0;a<12;a++){const m=e.bI[a],bA=d[16+a];P[16+m]=e.aT[bA];P[28+m]=d[28+a]^e.ai[a]^e.R[bA];}
return P;}
const am=new Array(495);for(let r=0;r<12;r++)for(let aa=r+1;aa<12;aa++)for(let d=aa+1;d<12;d++)for(let al=d+1;al<12;al++){const aS=new Int8Array(40);let dr=0,c=8;for(let a=0;a<12;a++)aS[16+a]=a===r||a===aa||a===d||a===al?c++:dr++;am[y(aS)]=[r,aa,d,al];}
function bs(cp){const ar=cp&2047,as=cp>>11,aS=new Int8Array(40),dx=am[as];let dr=0,c=8,cq=0;for(let a=0;a<12;a++)aS[16+a]=dx.includes(a)?c++:dr++;for(let a=10;a>=0;a--){aS[28+a]=(ar>>(10-a))&1;cq^=aS[28+a];}
aS[39]=cq;return aS;}
const bJ=495*2048;const x=new Int32Array(bJ).fill(-1);const av=[],ad=[];for(let ap=0;ap<bJ;ap++){if(x[ap]!==-1)continue;const d=av.length,c9=bs(ap);av.push(ap);let bK=0;for(let o=0;o<16;o++){const P=a2(c9,o),ck=y(P)*2048+Q(P);if(ck===ap)bK|=1<<o;if(x[ck]===-1)x[ck]=(d<<4)|bq[o];}
ad.push(bK);}
const aC=av.length;{const da=w(495,2048,aP,a0,18);for(let a=0;a<bJ;a++)x[a]|=da[a]<<24;}
const an=new Int32Array(16*2187);for(let e=0;e<2187;e++){const d=new Int8Array(40);let by=e,cr=0;for(let a=0;a<8;a++)d[a]=a;for(let a=0;a<12;a++)d[16+a]=a;for(let a=6;a>=0;a--){d[8+a]=by%3;cr+=by%3;by=(by/3)|0;}
d[15]=(3-(cr%3))%3;const au=H(d);for(let o=0;o<16;o++)an[o*2187+e]=C(h(az(au,aA[o],aB[o])));}
const aj=8;const L=new Uint8Array(aC*2187).fill(255);{const bb=new Int32Array(aC*18);for(let d=0;d<aC;d++){const ap=av[d],ar=ap&2047,as=ap>>11;for(let j=0;j<18;j++)bb[d*18+j]=x[aP[as*18+j]*2048+a0[ar*18+j]]&0xffffff;}
const bc=new Uint16Array(16*2187*18);for(let o=0;o<16;o++)for(let e=0;e<2187;e++)for(let j=0;j<18;j++)bc[(o*2187+e)*18+j]=an[o*2187+aZ[e*18+j]];const bh=[];for(let d=0;d<aC;d++)if(ad[d]!==1)bh.push(d);L[0]=0;let cD=new Int32Array(1);for(let al=0;al<aj;al++){if(al<7){const bt=[];for(let a6=0;a6<cD.length;a6++){const a=cD[a6],d=(a/2187)|0,A=a-d*2187,bL=d*18;for(let j=0;j<18;j++){const X=bb[bL+j],m=(X>>4)*2187+bc[((X&15)*2187+A)*18+j];if(L[m]===255){L[m]=al+1;bt.push(m);}}}
for(let a6=0,p=bt.length;a6<p;a6++){const d=(bt[a6]/2187)|0,b=ad[d];if(b===1)continue;const A=bt[a6]-d*2187;for(let o=1;o<16;o++)if(b&(1<<o)){const m=d*2187+an[o*2187+A];if(L[m]===255){L[m]=al+1;bt.push(m);}}}
cD=Int32Array.from(bt);continue;}
for(let d=0;d<aC;d++){const W=d*2187,bL=d*18;for(let A=0;A<2187;A++){if(L[W+A]!==al)continue;for(let j=0;j<18;j++){const X=bb[bL+j];const m=(X>>4)*2187+bc[((X&15)*2187+A)*18+j];if(L[m]===255)L[m]=al+1;}}}
for(const d of bh){const b=ad[d],W=d*2187;for(let A=0;A<2187;A++){if(L[W+A]!==al+1)continue;for(let o=1;o<16;o++)if(b&(1<<o)){const m=W+an[o*2187+A];if(L[m]===255)L[m]=al+1;}}}}
for(let a=0;a<L.length;a++)if(L[a]===255)L[a]=aj+1;}
const Y=aj+1;const aD=Array.from({length:18},(_,j)=>V[(j/3)|0]*3+(j%3));const bM=aD.map((j)=>aD[j]);let U=0,bN=0,D=false;let k=0,ao=null;let S=new Int32Array(40);let bi=null;const bd=new Int8Array(12),cs=new Int8Array(12);function ds(A,ar,as){const X=x[as*2048+ar];return L[((X>>4)&0xfffff)*2187+an[(X&15)*2187+A]];}
const bu=new Int32Array(18),aJ=new Int32Array(18),aU=new Int32Array(18),b9=new Int32Array(18),ca=new Int32Array(18),cb=new Int32Array(18);const cE=new Int32Array(18),cF=new Int32Array(18),cG=new Int32Array(18),cH=new Int32Array(18),cI=new Int32Array(18),cJ=new Int32Array(18);function bO(b,c,aK){const Z=aK-c,aE=k-2-c,I=b.cK[c];const cL=b.A[c]*18,cM=b.ar[c]*18,cN=b.as[c]*18;let p=0;for(let j=0;j<18;j++){const au=aN[j];if(au===I||au===I-3){j+=2;continue;}
const bP=aZ[cL+j],bQ=aP[cN+j];if(c3[bQ*2187+bP]>=Z)continue;const ct=a0[cM+j],X=x[bQ*2048+ct];if(X>>>24>=Z)continue;bu[p]=j;b9[p]=bP;ca[p]=ct;cb[p]=bQ;aJ[p]=((X>>4)&0xfffff)*2187+an[(X&15)*2187+bP];p++;}
for(let a=0;a<p;a++)aU[a]=L[aJ[a]];let d=0;for(let a=0;a<p;a++)if(aU[a]<Z){bu[d]=bu[a];b9[d]=b9[a];ca[d]=ca[a];cb[d]=cb[a];d++;}
p=d;const cO=b.bR[c]*18,cP=b.a3[c]*18,cQ=b.bS[c]*18,cR=b.bT[c]*18,cS=b.bU[c]*18,cT=b.bV[c]*18;for(let a=0;a<p;a++){const bE=aD[bu[a]],bF=bM[bu[a]];cE[a]=aZ[cO+bE];cG[a]=aP[cQ+bE];cF[a]=a0[cP+bE];cH[a]=aZ[cR+bF];cJ[a]=aP[cT+bF];cI[a]=a0[cS+bF];}
if(aE<Y){d=0;for(let a=0;a<p;a++){const cU=x[cG[a]*2048+cF[a]];if(cU>>>24>aE)continue;aU[d]=a;aJ[d]=((cU>>4)&0xfffff)*2187+an[(cU&15)*2187+cE[a]];d++;}
for(let m=0;m<d;m++)aJ[m]=L[aJ[m]];let a8=0;for(let m=0;m<d;m++){if(aJ[m]>aE)continue;const a=aU[m],cV=x[cJ[a]*2048+cI[a]];if(cV>>>24>aE)continue;aU[a8]=a;aJ[a8]=((cV>>4)&0xfffff)*2187+an[(cV&15)*2187+cH[a]];a8++;}
for(let m=0;m<a8;m++)aJ[m]=L[aJ[m]];d=0;for(let m=0;m<a8;m++)if(aJ[m]<=aE)aU[d++]=aU[m];}else{for(let a=0;a<p;a++)aU[a]=a;d=p;}
const W=c*18;for(let m=0;m<d;m++){const a=aU[m],P=W+m;b.db[P]=bu[a];b.dc[P]=b9[a];b.dd[P]=ca[a];b.X[P]=cb[a];b.cu[P]=cE[a];b.cv[P]=cF[a];b.cw[P]=cG[a];b.cx[P]=cH[a];b.cy[P]=cI[a];b.cz[P]=cJ[a];}
b.cW[c]=d;b.de[c]=0;}
function bW(b,aK){const dt=b.A,du=b.ar,dv=b.as,cX=b.aV,df=b.cK,cY=b.cW,dg=b.de;let c=b.c;while(c>=0){if(++U>bN){D=true;b.c=c;return true;}
if(c===aK){const j=c>0?S[c-1]:-1,au=(j/3)|0;if(c===0||(j%3!==1&&au!==0&&au!==3)){if(aL(cX[c],c,df[c])){b.c=c;return true;}}
c--;continue;}
if(cY[c]<0)bO(b,c,aK);if(dg[c]>=cY[c]){c--;continue;}
const P=c*18+dg[c]++,j=b.db[P];S[c]=j;dt[c+1]=b.dc[P];du[c+1]=b.dd[P];dv[c+1]=b.X[P];b.bR[c+1]=b.cu[P];b.a3[c+1]=b.cv[P];b.bS[c+1]=b.cw[P];b.bT[c+1]=b.cx[P];b.bU[c+1]=b.cy[P];b.bV[c+1]=b.cz[P];cX[c+1]=cl[cX[c]*18+j];df[c+1]=aN[j];cY[c+1]=-1;c++;}
b.c=-1;return false;}
function aL(aV,J,I){let aw=k-1-J;if(aw>13)aw=13;if(aw<0)return false;for(let a=0;a<12;a++)bd[a]=bi[a];for(let al=0;al<J;al++){const bA=aq[S[al]];for(let a=0;a<12;a++)cs[a]=bd[bA[a]];for(let a=0;a<12;a++)bd[a]=cs[a];}
const aS=u(bd,0,8),o=u(bd,8,4);let bp=co[aV*24+o];const bX=cn[aS*24+o];if(bX>bp)bp=bX;for(let cc=bp;cc<=aw;cc++){if(a4(aV,aS,o,cc,I,J)){if(D)return true;k=J+cc;ao=Array.from(S.subarray(0,k));return false;}
if(D)return true;}
return false;}
function a4(aV,aS,o,Z,I,J){if(++U>bN){D=true;return true;}
if(Z===0)return true;for(let c=0;c<10;c++){const j=T[c],au=(j/3)|0;if(au===I||au===I-3)continue;const cA=bH[aV*10+c],dh=cm[aS*10+c],cZ=bD[o*10+c];let bp=co[cA*24+cZ];const bX=cn[dh*24+cZ];if(bX>bp)bp=bX;if(bp>Z-1)continue;S[J]=j;if(a4(cA,dh,cZ,Z-1,au,J+1))return true;}
return false;}
const di=[-1];function cd(t){const K=[],by=h(t);for(const aF of di){let o=aF<0?t:H(ci(ay[aF],by));for(let ap=0;ap<3;ap++){const d=h(o);K.push({aF,ap,cB:false,d},{aF,ap,cB:true,d:bm(d)});o=s(o);}}
return K;}
const bv=(j)=>j-(j%3)+(2-(j%3));function bY(q,G){let ak=q.cB?G.slice().reverse().map(bv):G.slice();for(let e=0;e<q.ap;e++)ak=ak.map((j)=>V.indexOf((j/3)|0)*3+(j%3));if(q.aF>=0)ak.push(q.aF);return be(ak);}
function be(ak){const K=[];for(const j of ak){const au=(j/3)|0,a6=(j%3)+1;let aW=K.length-1;if(aW>=0&&((K[aW]/3)|0)!==au&&((K[aW]/3)|0)%3===au%3)aW--;if(aW>=0&&((K[aW]/3)|0)===au){const ap=(((K[aW]%3)+1+a6)%4);if(ap===0)K.splice(aW,1);else K[aW]=au*3+ap-1;}else K.push(j);}
return K;}
function bw(t){const c0=cd(t).map((q)=>{const a3=s(H(q.d)),r=h(a3),aa=h(s(a3));return{...q,ce:q.aF<0?0:1,A:C(q.d),ar:Q(q.d),as:y(q.d),aV:aM(q.d),bd:q.d.slice(16,28),bR:C(r),a3:Q(r),bS:y(r),bT:C(aa),bU:Q(aa),bV:y(aa)};});const bx=()=>new Int32Array(32),b5=()=>new Int32Array(32*18);const b={c:-1,A:bx(),ar:bx(),as:bx(),aV:bx(),cW:bx(),de:bx(),cK:bx(),bR:bx(),a3:bx(),bS:bx(),bT:bx(),bU:bx(),bV:bx(),db:b5(),dc:b5(),dd:b5(),X:b5(),cu:b5(),cv:b5(),cw:b5(),cx:b5(),cy:b5(),cz:b5()};return{t,c0,aK:0,cf:0,k:23,ae:null,aG:false,at:0,b,bf:false,S:new Int32Array(40)};}
function bZ(e,b0){if(e.aG)return;U=0;bN=b0;D=false;S=e.S;for(;e.aK<e.k;e.aK++,e.cf=0){for(;e.cf<e.c0.length;e.cf++){const q=e.c0[e.cf],b=e.b;k=e.k-q.ce;if(e.aK>=k||ds(q.A,q.ar,q.as)>e.aK)continue;bi=q.bd;if(!e.bf){b.c=0;b.A[0]=q.A;b.ar[0]=q.ar;b.as[0]=q.as;b.aV[0]=q.aV;b.cW[0]=-1;b.cK[0]=-1;b.bR[0]=q.bR;b.a3[0]=q.a3;b.bS[0]=q.bS;b.bT[0]=q.bT;b.bU[0]=q.bU;b.bV[0]=q.bV;e.bf=true;}
const b1=k;const b2=bW(b,e.aK);if(k<b1){const ak=bY(q,ao);if(ak.length<e.k&&N(e.t,ak)===n){e.ae=ak;e.k=ak.length;}}
if(b2){e.at+=U;return;}
e.bf=false;if(e.k<=bk){e.aG=true;e.at+=U;return;}}}
e.aG=true;e.at+=U;}
const dj=(ak)=>ak.map((j)=>v[(j/3)|0]+['','2',"'"][j%3]).join(' ');const b3=readdirSync(c2).sort();const af=b3.map((dw)=>bw(readFileSync(join(c2,dw,'cube.txt'),'utf8').trim()));const p=Math.max(1,af.length);const bj=Math.floor((B*aI)/p);for(const e of af)bZ(e,bj);let b4=B-bj*p;const aX=Math.floor(B/bz);while(b4>=aX){let aH=null;for(const e of af)if(!e.aG&&(aH===null||ax(e)>ax(aH)))aH=e;if(aH===null)break;bZ(aH,aX);b4-=aX;}
for(const e of af)if(e.ae===null){e.k=40;e.aG=false;bZ(e,50_000_000);}
af.forEach((e,a)=>{mkdirSync(join(cg,b3[a]),{recursive:true});writeFileSync(join(cg,b3[a],'solution.txt'),(e.ae?dj(e.ae):'')+'\n');});
