\\ Exact changes of coordinates, Bézout bounds, and canonical-height inequalities.
coeffnorm(f)=sum(i=0,poldegree(f),abs(polcoef(f,i)));
integral(f)=prod(i=0,poldegree(f),denominator(polcoef(f,i))==1);
expsmall(t,n)=sum(i=0,n,t^i/i!);

check(k)={
  my(E,M,P,G,T,f,g,fr,gr,b,U,V,R,L,Lr,x256,exponent,lower);
  E=ellinit([0,3*k+2,0,2*k*k+6*k,4*k*k]);
  M=ellchangecurve(E,[1,-k-1,0,0]);
  P=[2-2*k,2*k-4];
  G=[0,k-1];
  T=[k-1,0];
  if(M[1..5]!=[0,-1,0,-(k-1)^2,(k-1)^2],error("wrong minimal model"));
  if(ellchangepoint(P,[1,-k-1,0,0])!=ellsub(M,T,G),error("wrong signed coset"));
  if(ellmul(M,T,2)!=[0],error("wrong torsion"));
  if(ellglobalred(E)[1]!=if(k==9,336,960),error("wrong conductor"));

  b=(2*k-2)*(k-2);
  f=(x^2+4*x+4-b)^2-8*(x+2)*(x+k)*(x+2*k);
  g=4*(x+2)*(x+k)*(x+2*k);
  fr=Polrev(Vec(f));
  gr=x*Polrev(Vec(g));
  U=polresultantext(f,g);
  V=polresultantext(fr,gr);
  R=U[3];
  if(R<=0||V[3]!=R,error("different resultants"));
  if(!integral(U[1])||!integral(U[2])||!integral(V[1])||!integral(V[2]),error("nonintegral Bezout coefficients"));
  if(U[1]*f+U[2]*g!=R||V[1]*fr+V[2]*gr!=R,error("wrong Bezout identity"));
  L=coeffnorm(U[1])+coeffnorm(U[2]);
  Lr=coeffnorm(V[1])+coeffnorm(V[2]);
  if(max(L,Lr)>=10^20,error("lower height bound failed"));
  if(max(coeffnorm(f),coeffnorm(g))>20121,error("upper height bound failed"));
  if(expsmall(10,30)<=20121||expsmall(5/2,10)<=10,error("logarithm bound failed"));

  x256=ellmul(E,P,256)[1];
  exponent=logint(max(abs(numerator(x256)),denominator(x256)),2);
  if(exponent!=if(k==9,70557,108373),error("unexpected exact bit-length"));
  if(sum(i=0,2,2/(3^(2*i+1)*(2*i+1)))<=693/1000,error("log 2 bound failed"));
  lower=(exponent*693/1000-17)/4^8;
  if(lower<=if(k==9,745/1000,1145/1000),error("lower generator height failed"));
  print([k,R,L,Lr,exponent,lower]);
};

check(9);
check(10);
quit;
