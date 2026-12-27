\\ Ravel Project, various models. Original integral lattice, before field projection.
srows(a)=vector(matsize(a)[1],i,Vec(a[i,]))
srat(v)=vector(#v,i,ratpair(v[i]))
smod(v,q)=vector(#v,i,v[i]%q)
slevel(B)={
  my(d=matdet(B),f=factor(abs(d)));
  if(!d,error("singular scalar level"));
  return([d,d*B^-1,vector(matsize(f)[1],i,[f[i,1],f[i,2],f[i,1]^f[i,2]])]);
}
smark(v,levels,aux)={
  my(first=-1,rr=vector(#levels),a,f);
  for(i=1,#levels,
    a=levels[i][2]*v~;f=levels[i][3];
    rr[i]=vector(#f,j,smod(a,f[j][3]));
    if(first<0 && a%abs(levels[i][1])!=a*0,first=i));
  return([v,first,rr,vector(#aux,j,smod(v,aux[j]))]);
}
\\ Four axes use the paired order of FirstEntryContraction. Other dimensions
\\ use the integral alternating nearest-neighbor pairing unless supplied.
sgenerators(n,custom,scale)={
  my(v,J,g,h);
  if(#custom,
    if(#custom!=n,error("one transport per axis required"));
    h=#custom[1];if(!h,error("empty transport"));
    g=vector(n,i,matrix(h,h,a,b,custom[i][a][b]));
    for(i=1,n,if(#custom[i]!=h || vecmin(vector(h,j,#custom[i][j]==h))==0 || abs(matdet(g[i]))!=1,error("expected square unimodular transport")));
    return(g));
  v=if(n==4,[1,0,1,0;0,0,1,0;0,1,0,0;0,0,0,1],matid(n));
  J=if(n==4,[0,0,1,0;0,0,0,1;-1,0,0,0;0,-1,0,0],matrix(n,n,i,j,(j==i+1)-(i==j+1)));
  return(vector(n,i,matid(n)+scale*v[,i]*(J*v[,i])~));
}
\\ Per-cell dynamic programming in actual topological order. Each state
\\ stores one path matrix and a distinct witness if one exists. Appending
\\ an invertible generator preserves a disagreement.
\\ Row-major vectorization of X -> X g.
sright(g)={
  my(h=#g);
  return(matrix(h*h,h*h,i,j,if((i-1)\h==(j-1)\h,g[1+(j-1)%h,1+(i-1)%h],0)));
}
slattice(H,ps,k)={
  my(s=if(#H,Vecrev(select(x->x!=0,matsnf(H))),[]));
  return([vector(#H,j,Vec(H[,j])),s,vector(#ps,j,[ps[j],vector(k,l,sum(i=1,#s,max(0,l-valuation(s[i],ps[j]))))])]);
}
shistory(C,parents,ticks,targets,via,full,G,B,ell,nf,placeset,depth)={
  my(n=#G,N=#C,order=vecsort(ticks,,1),needed=vector(N),state=vector(N),signs=Map(),unit=matid(#G[1]),zero=vector(n),z,cand,idx,best,arcs,cmp,delta,r,sv,axis,p,first,alt,ways,tot,wt,quad,flag,content,H,rightop=vector(n,j,sright(G[j])));
  for(i=1,#targets,needed[targets[i]+1]=1);
  forstep(ii=N,1,-1,
    idx=order[ii];if(!needed[idx] || !ticks[idx],next);
    for(j=1,n,p=parents[idx][j];if(p && ticks[p],
      if(ticks[p]>=ticks[idx],error("noncausal pulse edge"));
      needed[p]=1)));
  for(ii=1,N,
    idx=order[ii];if(!needed[idx] || !ticks[idx],next);
    best=zero;arcs=List();
    for(j=1,n,p=parents[idx][j];if(!p || !ticks[p],next);
      cand=state[p][1]+Vec(B[,j]);delta=cand-best;
      if(!mapisdefined(signs,delta,&cmp),
        cmp=if(ell*delta~==0,0,nfeltsign(nf,ell*delta~)[nf.sign[1]]);mapput(signs,delta,cmp));
      if(cmp<0,next);
      if(cmp>0,best=cand;arcs=List());
      listput(arcs,[p-1,j-1]));
    H=matrix(0,0);ways=0;content=0;tot=0*unit;first=0;alt=0;wt=zero;quad=matrix(n,n);flag=0;
    for(j=1,#arcs,
      p=arcs[j][1]+1;axis=arcs[j][2]+1;sv=state[p];
      ways+=sv[3];tot+=sv[4]*G[axis];wt+=sv[5];wt[axis]+=sv[3];
      quad+=sv[6];quad[,axis]+=sv[5]~;
      r=sv[7]*G[axis];
      if(!flag,first=r;flag=1);
      if(r!=first,content=gcd(content,gcd(concat(srows(r-first)))));content=gcd(content,sv[9]);
      if(#sv[10],H=concat(H,rightop[axis]*sv[10]));
      if(r!=first,H=concat(H,Mat(concat(srows(r-first))~)));
      if(alt==0 && r!=first,alt=r);
      if(alt==0 && sv[8]!=0,alt=sv[8]*G[axis]));
    if(!flag,ways=1;tot=unit;first=unit);
    if(#H,H=mathnf(H));state[idx]=[best,Vec(arcs),ways,tot,wt,quad,first,alt,content,H]);
  my(nodes=List(),answers=List(),refs,roots,squares,suffix,rootmats,loop,arc,viaCounts);
  for(i=1,#targets,
    idx=targets[i]+1;
    if(!ticks[idx],listput(answers,[idx-1,0,[],[],[],[],[],[],[],[],[],[],0,[],[],[],[],[]]);next);
    refs=vector(N);refs[idx]=1;roots=List();squares=List();
    suffix=vector(N);suffix[idx]=unit;rootmats=List();
    forstep(ii=N,1,-1,
      p=order[ii];if(!refs[p],next);
      sv=state[p];
      if(!#sv[2],listput(roots,[p-1,refs[p],C[idx]-C[p]]);listput(rootmats,srows(suffix[p])));
      for(j=1,#sv[2],
        arc=sv[2][j];refs[arc[1]+1]+=refs[p];
        suffix[arc[1]+1]+=G[arc[2]+1]*suffix[p];
        for(k=1,j-1,
          my(other=sv[2][k],left=arc[1]+1,right=other[1]+1,a=arc[2]+1,b=other[2]+1,o=parents[left][b]);
          if(o && o==parents[right][a] && ticks[o] && setsearch(Set(state[left][2]),[o-1,b-1]) && setsearch(Set(state[right][2]),[o-1,a-1]),
            listput(squares,[o-1,left-1,right-1,p-1,b-1,a-1,G[b]*G[a]==G[a]*G[b]])))));
    sv=state[idx];if(sum(j=1,#roots,roots[j][2])!=sv[3],error("history multiplicity mismatch"));
    viaCounts=vector(#via,j,if(refs[via[j]+1],refs[via[j]+1]*state[via[j]+1][3],0));
    if(sum(j=1,#roots,suffix[roots[j][1]+1])!=sv[4],error("inconsistent root transport"));
    loop=if(sv[8]==0,unit,sv[7]^-1*sv[8]);
    listput(answers,concat([idx-1,sv[3],Vec(roots),viaCounts,srows(sv[4]),sv[5],srows(sv[6]),srows(sv[7]),if(sv[8]==0,[],srows(sv[8])),srows(loop),Vec(squares),sv[1],sv[9],vector(#placeset,j,[placeset[j],if(sv[9],1+valuation(sv[9],placeset[j]),-1)])],concat(slattice(sv[10],placeset,depth),[Vec(rootmats)]))));
  if(full,for(i=1,N,if(needed[i] && ticks[i],listput(nodes,[i-1,state[i][1],state[i][2],state[i][3]]))));
  return([Vec(nodes),Vec(answers)]);
}
swordprod(w,G)={
  my(u=matid(#G[1]));
  for(i=1,#w,u=u*G[w[i]+1]);return(u);
}
\\ Each prefix is evaluated with its previous level's complete word products.
soccurrences(rules,actions,kinds,paths,G,points,inv,m)={
  if(!#kinds,return([]));
  my(n=#G,stride=#actions+1,words=G,unit=matid(#G[1]),table=vector(#kinds,j,List()),prod=vector(#kinds,j,unit),s,k,p,w,g,q,prior,child,left,right);
  for(t=1,#actions,
    s=rules[actions[t]+1];
    for(i=1,#kinds,
      k=kinds[i][t+1]+1;p=paths[i][stride-t];w=s[k];
      if(w[p+1]!=kinds[i][t],error("occurrence letter mismatch"));
      g=swordprod(vecextract(w,vector(p,j,j)),words);
      prod[i]=g*prod[i];
      q=(i-1)*stride+t;
      prior=inv[t]*(points[q+1][2]~-points[q][2]~);
      if(prior!=vector(n,j,sum(b=1,p,w[b]==j-1))~,error("occurrence prefix mismatch"));
      left=points[q+1][2]-points[(i-1)*stride+1][2];
      right=left+Vec(matid(n)[,kinds[i][1]+1]);
      listput(table[i],[p,Vec(prior),left,right,srows(prod[i]),srows(prod[i]*G[kinds[i][1]+1])]));
    if(t<#actions,words=vector(n,j,swordprod(s[j],words))));
  return(vector(#kinds,i,Vec(table[i])));
}
spair(pair,kinds,points,inv,m,actions,occ)={
  my(stride=#inv,a=pair[1]+1,b=pair[2]+1,typed=max(a,b)<=#kinds,rows=List(),first=-1,last=-1,v,u,R,delta,now,prev,step,equal,g,h,res,start);
  forstep(t=stride,1,-1,
    delta=points[(a-1)*stride+t][2]-points[(b-1)*stride+t][2];
    now=inv[t]*delta~;
    if(t==stride,start=now;R=matid(#now);u=0*now;step=u,
      v=m[actions[t]+1];step=now-v*prev;R=v*R;u=v*u+step);
    if(now!=R*start+u,error("exit transport mismatch"));
    equal=(delta==vector(#delta)) && (!typed || kinds[a][t]==kinds[b][t]);
    if(equal && first<0,first=stride-t);
    if(!equal && last<0,last=stride-t);
    res=[];
    if(typed && t>1,
      g=occ[a][t-1][5];h=occ[b][t-1][5];
      res=srows(matrix(#g,#g,i,j,g[i][j])^-1*matrix(#h,#h,i,j,h[i][j])));
    listput(rows,[t-1,delta,srat(now),srat(step),srat(u),equal,res]);prev=now);
  return([pair,typed,first,last,Vec(rows)]);
}
\\ Exact geometry in the original numerator length. At level t the lengths
\\ are ell * P_t. Refine from the last action toward the seed. Two sorted
\\ words partition the same interval; retain positive intersections only.
ssign(nf,z)=if(z==0,0,nfeltsign(nf,z)[nf.sign[1]])
smin(nf,a,b)=if(ssign(nf,a-b)<0,a,b)
swidth(nf,L,a,b,v)=smin(nf,L[a],L*v~+L[b])+smin(nf,0,-L*v~)
scontacts(seed,m,rules,actions,inv,G,ell,nf)={
  my(n=#G,d=#actions,unit=matid(#G[1]),a=seed[1]+1,b=seed[2]+1,v=seed[3],upper=inv[d+1]^-1,
     mass=swidth(nf,ell*upper,a,b,v),words=vector(d),gs=G,T=matid(n),out=List(),edges=List(),live=List(),
     states=List(),hit=0,rootco=(a==b && v==0*v),deg=poldegree(nf.pol));
  if(ssign(nf,mass)<=0,error("entry seed has no positive overlap"));
  for(t=1,d,words[t]=gs;if(t<d,gs=vector(n,j,swordprod(rules[actions[t]+1][j],gs))));
  listput(states,[0,a,b,v,1,mass,unit,unit,1,rootco]);
  if(rootco,hit=mass,listput(live,1));
  forstep(t=d,1,-1,
    if(!#live,break);
    my(rule=rules[actions[t]+1],M=m[actions[t]+1],L=ell*(inv[t]^-1),seen=Map(),later=List());
    T=M*T;
    for(j=1,#live,
      my(pid=live[j],p=states[pid],u=rule[p[2]],w=rule[p[3]],left=vector(n),right=left,sh=Vec(M*p[4]~),i=1,k=1,
         gl=unit,gr=unit,part=0,ai,bi,xl,xr,delta,vol,key,cid,same,co,h,hs,z,ix);
      while(i<=#u && k<=#w,
        ai=u[i]+1;bi=w[k]+1;
        delta=sh+right-left;vol=swidth(nf,L,ai,bi,delta);
        if(ssign(nf,vol)>0,
          part+=vol;key=[ai,bi,delta];co=(ai==bi && delta==0*delta);
          h=gl^-1*p[7]*gr;hs=gl^-1*p[8]*gr;
          if(!mapisdefined(seen,key,&cid),
            cid=#states+1;mapput(seen,key,cid);
            listput(states,[d-t+1,ai,bi,delta,p[5],vol,h,hs,p[9],co]);
            if(!co,listput(later,cid)),
            z=states[cid];z[5]+=p[5];z[8]+=hs;z[9]=z[9] && p[9] && z[7]==h;states[cid]=z);
          if(co,hit+=vol*p[5]);
          listput(edges,[pid-1,cid-1,i-1,k-1,left,right,srows(gl),srows(gr),coeffs(vol/p[6],deg)]));
        xl=left;xr=right;xl[ai]++;xr[bi]++;
        ix=ssign(nf,L*(xl-sh-xr)~);
        if(ix<=0,left=xl;gl=gl*words[t][ai];i++);
        if(ix>=0,right=xr;gr=gr*words[t][bi];k++));
      if(part!=p[6],error("unbalanced contact partition")));
    live=later);
  if(mass!=hit+sum(j=1,#live,states[live[j]][5]*states[live[j]][6]),error("unbalanced first entry"));
  for(i=1,#states,
    my(p=states[i],R=inv[d-p[1]+1]*upper,prefix=Vec(R*v~)-p[4]);
    listput(out,[p[1],p[2]-1,p[3]-1,p[4],prefix,p[5],coeffs(p[6],deg),srows(p[7]),srows(p[8]),p[9],p[10]]));
  return([Vec(out),Vec(edges),coeffs(mass,deg),coeffs(hit/mass,deg),vector(#live,j,live[j]-1)]);
}
\\ A path is its ordered sequence of indexed edges, including its root.
\\ Propagate the set of supporting runs through each step. Intersect
\\ support, never take a union of parent choices across different runs.
sjoin(H,C,parents,targets)={
  my(N=#C,n=#parents[1],ord=vecsort(vector(N,i,vecsum(C[i])),,1),maps=vector(#H),out=List(),node,cache);
  for(j=1,#H,
    cache=Map();for(i=1,#H[j][3],node=H[j][3][i];mapput(cache,node[1]+1,node[3]));maps[j]=cache);
  for(t=1,#targets,
    my(idx=targets[t]+1,front=vector(N),start=List(),classes=Map(),i,keys,w,k,member,active,stops,paths,support,g,a,count,key,pending,axis,parent,tot,ans);
    for(j=1,#H,if(mapisdefined(maps[j],idx),listput(start,j)));
    front[idx]=Map();mapput(front[idx],Vec(start),1);
    forstep(ii=N,1,-1,
      i=ord[ii];if(type(front[i])!="t_LIST",next);
      keys=Mat(front[i]);
      for(j=1,matsize(keys)[1],
        support=keys[j,1];count=keys[j,2];stops=List();active=vector(n,k,List());
        for(k=1,#support,
          member=support[k];a=mapget(maps[member],i);
          if(!#a,listput(stops,member-1));
          for(u=1,#a,listput(active[a[u][2]+1],member)));
        if(#stops,key=Vec(stops);mapput(classes,key,count+if(mapisdefined(classes,key,&w),w,0)));
        for(axis=1,n,if(#active[axis],
          parent=parents[i][axis];key=Vec(active[axis]);
          pending=if(type(front[parent])=="t_LIST",front[parent],Map());
          mapput(pending,key,count+if(mapisdefined(pending,key,&w),w,0));front[parent]=pending))));
    ans=Mat(classes);tot=vector(#H);
    for(i=1,matsize(ans)[1],for(j=1,#ans[i,1],tot[1+ans[i,1][j]]+=ans[i,2]));
    for(i=1,#H,if(tot[i]!=H[i][4][t][2],error("incompatible path accounting")));
    listput(out,[idx-1,sum(i=1,matsize(ans)[1],ans[i,2]),srows(ans)]));
  return(Vec(out));
}
scompute(cfg,m,actions,points,pairs,inv,ell,nf)={
  my(pr=cfg[1],depth=cfg[2],targets=cfg[3],via=cfg[4],full=cfg[5],C=cfg[7],runs=cfg[8],kinds=cfg[9],paths=cfg[10],rules=cfg[11],extra=cfg[12],n=#m[1],G=sgenerators(n,cfg[6],cfg[13]),aux=vector(#pr),B=inv[#inv]^-1,H=B,ls=List(),tr=List(),a,history=List(),lookup=Map(),parents,allv=List(),occ,ps,rec);
  for(i=1,#pr,if(!isprime(pr[i]),error("auxiliary place is not prime"));aux[i]=pr[i]^depth);
  for(i=2,#inv,listput(ls,slevel(inv[i]^-1)));
  for(i=1,#extra,H=H*m[extra[i]+1];if(!matdet(H),error("singular continuation"));listput(ls,slevel(H)));
  occ=soccurrences(rules,actions,kinds,paths,G,points,inv,m);
  for(i=1,#occ,for(j=1,#occ[i],listput(allv,occ[i][j][3]);listput(allv,occ[i][j][4])));
  ps=vector(#pairs,i,spair(pairs[i],kinds,points,inv,m,actions,occ));
  for(i=1,#points,listput(allv,points[i][2]);listput(allv,points[i][2]-points[i][3]));
  my(placeset=Set(pr));for(i=1,#ls,for(j=1,#ls[i][3],placeset=setunion(placeset,[ls[i][3][j][1]])));
  if(#targets,
    for(i=1,#C,mapput(lookup,C[i],i));
    parents=vector(#C,i,vector(n,j,if(mapisdefined(lookup,C[i]-Vec(B[,j]),&a),a,0)));
    for(t=1,#runs,
      rec=shistory(C,parents,runs[t][3],targets,via,full,G,B,ell,nf,placeset,depth);
      for(i=1,#rec[1],listput(allv,rec[1][i][2]));
      for(i=1,#rec[2],for(j=1,#rec[2][i][3],listput(allv,rec[2][i][3][j][3])));
      listput(history,[runs[t][1],runs[t][2],rec[1],rec[2]])));
  my(contacts=vector(#cfg[14],i,scontacts(cfg[14][i],m,rules,actions,inv,G,ell,nf)));
  for(i=1,#contacts,for(j=1,#contacts[i][1],listput(allv,contacts[i][1][j][4]);listput(allv,contacts[i][1][j][5]))); 
  my(V=Set(Vec(allv)),levels=Vec(ls),marks=vector(#V,i,smark(V[i],levels,aux)));
  my(pointids=vector(#points,i,[setsearch(V,points[i][2])-1,setsearch(V,points[i][2]-points[i][3])-1]));
  return([vector(#levels,i,[levels[i][1],srows(levels[i][2]),levels[i][3]]),aux,marks,pointids,occ,ps,vector(n,i,srows(G[i])),Vec(history),contacts,if(full && #targets,sjoin(history,C,parents,targets),[])]);
}
\\ For z in K, read p^h z modulo P^(k+e*h) in the integral basis.
\\ h clears only rational p denominators. This keeps denominators and
\\ residues even when z is not integral at the chosen prime.
slocal(nf,values,primes,k)={
  my(places=List(),p,split,pr,e,seen,q,H,hi,entry,h,den,v,u,a,z,modulus,orders);
  for(i=1,#primes,
    p=primes[i];split=idealprimedec(nf,p);
    for(j=1,#split,
      pr=split[j];e=pr[3];seen=Map();orders=List();entry=vector(#values);
      for(l=1,#values,
        z=values[l];v=nfalgtobasis(nf,z);den=denominator(v);h=valuation(den,p);
        if(!mapisdefined(seen,h,&q),
          modulus=k+e*h;H=idealhnf(nf,idealpow(nf,pr,modulus));
          q=[H,H^-1,p^ceil(modulus/e),#orders];
          listput(orders,[h,modulus,srows(H)]);mapput(seen,h,q));
        u=lift(Mod(den/p^h,q[3])^-1);a=(den*v)*u;
        entry[l]=[q[4],Vec(a-q[1]*floor(q[2]*a))]);
      listput(places,[p,e,pr[4],srows(idealhnf(nf,pr)),Vec(orders),entry])));
  return(Vec(places));
}
\\ Canonical section on the dense integer orbit. Use algebraic comparisons
\\ even when a coordinate is integral or close to a carry boundary.
sceiling(nf,t,h)={
  my(lo=min(0,h)-1,hi=max(0,h),mid);
  while(hi-lo>1,
    mid=floor((hi+lo)/2);
    if(ssign(nf,t-mid)>0,lo=mid,hi=mid));
  return(hi);
}
sclass(h,axis,u,ell,levels,ps,k,nf)={
  my(n=#u,q=vector(n,i,sceiling(nf,h*u[i],h)),ceilings=q,proj,digits,phases,D,s,r,rows,modulus);
  q[axis]+=h-vecsum(q);
  if(vecsum(q)!=h,error("unbalanced quotient representative"));
  proj=q~-(ell*q~)/(ell*u)*u;
  if(ell*proj!=0,error("unstable projection"));
  digits=vector(#ps,i,smod(q,ps[i]^k));
  phases=vector(#levels);
  for(l=1,#levels,
    D=levels[l][1];rows=levels[l][2]*q~;
    phases[l]=vector(#levels[l][3],i,
      my(f=levels[l][3][i]);
      modulus=f[3];s=lift(Mod(D/modulus,modulus)^-1);
      [f[1],f[2],s,smod(s*rows,modulus)]));
  return([h,q,vector(n,i,coeffs(proj[i],poldegree(nf.pol))),digits,phases,ceilings]);
}
srealization(sc,A,beta,ell,nf,cfg)={
  my(n=#A,axis=cfg[16]+1,k=cfg[2],s=matker(A-beta*matid(n))[,1],u=s/vecsum(s),
     levels=vector(k,i,slevel(A^i)),ps=Set(cfg[1]),V=vector(#sc[3],i,sc[3][i][1]),
     heights=Set(vector(#V,i,vecsum(V[i]))),classes,markids,links=List(),test,tt,ix,cid,loc);
  if(A*u!=beta*u || vecsum(u)!=1,error("invalid Perron section"));
  for(i=1,n,if(ssign(nf,u[i])<=0,error("nonpositive direction")));
  for(i=1,#sc[1],for(j=1,#sc[1][i][3],ps=setunion(ps,[sc[1][i][3][j][1]])));
  for(i=1,#levels[1][3],ps=setunion(ps,[levels[1][3][i][1]]));
  classes=vector(#heights,i,sclass(heights[i],axis,u,ell,levels,ps,k,nf));
  markids=vector(#V,i,setsearch(heights,vecsum(V[i]))-1);
  for(i=1,#sc[8],for(j=1,#sc[8][i][4],
    tt=sc[8][i][4][j];
    for(t=1,#tt[3],
      ix=setsearch(V,tt[3][t][3]);cid=markids[ix];
      listput(links,[i-1,j-1,t-1,ix-1,cid,tt[18][t]]))));
  return([cfg[16],vector(n,i,coeffs(u[i],poldegree(nf.pol))),ps,k,markids,classes,Vec(links),#sc[7][1]]);
}
