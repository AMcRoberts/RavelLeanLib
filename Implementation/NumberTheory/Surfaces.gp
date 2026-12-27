\\ Ravel Project, various models
\\ References and scope in docs/AbelianSurfaces.md.
\\ All polynomials in input vectors are in ascending powers.
ravelForm(N,B)={
  my(m=mfinit([N,2],0),s,H);
  if(!mfdim(m),return([]));
  s=mfsplit(m,1)[1]; H=mfbasis(m);
  return(vector(matsize(s)[2],i,mfcoefs(mflinear(H,s[,i]),B)[2..B+1]))
};
ravelRecover(N,v,H)={
  my(b=max(1,mfsturm([N,2])),C,E,t,c,u,F,g,pr=primes([2,min(19,#v)]));
  if(#v<b,error("coefficients do not reach the Sturm bound"));
  if(!setsearch(Set(ravelForm(N,#v)),v),error("input is not a normalized rational weight-two newform at that level"));
  for(h=0,H,
    for(a1=0,1,for(a2=-1,1,for(a3=0,1,for(a4=-h,h,for(a6=-h,h,
      if(max(abs(a4),abs(a6))!=h,next);
      C=[a1,a2,a3,a4,a6];E=ellinit(C);if(!#E,next);
      if(!iferr(ellglobalred(E)[1]==N,err,0),next);
      if(ellan(E,#v)!=v,next);
      F=mffromell(E);g=mfcoefs(F[2],#v)[2..#v+1];
      if(g!=v,error("modular form comparison failed"));
      return([ellminimalmodel(E)[1..5],b,g,h])
    )))))
  );
  return([])
};
ravelEll(v,B,compare)={
 my(E=ellinit(v),N,q,t,s,test=[],b=0,u);
 if(!#E,error("singular elliptic model"));
 E=ellminimalmodel(E);N=ellglobalred(E)[1];q=ellan(E,B);
 if(compare,b=max(1,mfsturm([N,2]));t=mffromell(E);test=mfcoefs(t[2],max(B,b))[2..max(B,b)+1];if(test!=ellan(E,max(B,b)),error("failed modular form check")));
 u=Vec(factor(N)[,1]);
 return([E[1..5],N,q,b,test,vector(#u,i,[u[i],valuation(N,u[i]),ellap(E,u[i]),elllocalred(E,u[i])[2]])])
};
ravelCurve(v,h,B)={
 my(P=Polrev(v),Q=Polrev(h),g=4*P+Q^2,d=poldegree(g),disc=poldisc(g),L=List(),U=List(),A,t,pr=primes([2,B]),red,K);
 if(d<5||d>6||!disc,error("not a smooth genus two equation"));
 K=if(d==5,pollead(g)^2*disc,disc);
 red=genus2red([P,Q]);
 for(i=1,#pr,
   my(p=pr[i]);
   if(p==2||K%p==0,
     listput(U,p);next
   );
   A=hyperellcharpoly([Mod(1,p)*P,Mod(1,p)*Q]);
   listput(L,[p,vector(4,k,polcoef(A,4-k))])
 );
 return([K,Vec(L),Vec(U),vector(matsize(red[2])[1],i,[red[2][i,1],red[2][i,2]])])
};
ravelWedge(F,G,B)={
 my(f=Ser(F,'q,B+1),g=Ser(G,'q,B+1),w='q*(f*deriv(g,'q)-g*deriv(f,'q)),U=vector(7,i,f^(7-i)*g^(i-1)),A,b,s);
 A=matrix(B+1,7,i,j,polcoef(U[j],i-1));b=vector(B+1,i,polcoef(w^2,i-1))~;
 if(matrank(A)!=7,return([]));
 s=matinverseimage(A,b);
 if(!#s,return([]));
 if(A*s!=b,error("inexact modular equation"));
 return([denominator(s),Vec(s*denominator(s))])
};
ravelNew(N,bound)={
 my(m=mfinit([N,2],0),s,H,B=max(16,mfsturm([N,12])),V=List(),F,G,E,P,k,a,b,D);
 if(!mfdim(m),return([]));
 s=mfsplit(m,2);H=mfcoefs(m,max(B,bound));
 for(j=1,#s[2],
   P=s[2][j];k=poldegree(P);
   E=H*s[1][,j];
   F=vector(#E,i,polcoef(lift(E[i]),0));
   G=vector(#E,i,polcoef(lift(E[i]),1));
   D=if(k==2,ravelWedge(F,G,B),[]);
   listput(V,[Vecrev(Vec(P)),k,B,F,G,D])
 );
 return(Vec(V))
};
