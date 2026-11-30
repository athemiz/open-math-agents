\\ Reproducible rank and parity checks for the two progressions.

curve(k)=ellinit([0,3*k+2,0,2*k^2+6*k,4*k^2]);

progression(E,k,G,m)={
  my(P=[0,2*k],Q,r,u1,u2,uk,den,roots,a,b);
  if(!ellisoncurve(E,G) || !ellisoncurve(E,P),error("point outside the curve"));
  Q=elladd(E,P,ellmul(E,G,2*m));
  if(#Q==1,error("infinite point"));
  r=Q[1]/(2*k);
  if(r<=0 || (k==9 && r>=1),error("wrong real branch"));
  if(!issquare(1+r,&u1) || !issquare(1+2*r,&u2) || !issquare(1+k*r,&uk),
     error("failed square condition"));
  den=lcm([denominator(u1),denominator(u2),denominator(uk)]);
  roots=den*[1,u1,u2,uk];
  if(k==9,a=roots[1];b=roots[2],a=roots[2];b=roots[3]);
  if(gcd(a,b)!=1 || a%2==0 || b%2==0 || b^2>=2*a^2,error("wrong primitive direction"));
  if(roots[3]^2-roots[1]^2!=2*(roots[2]^2-roots[1]^2)
     || roots[4]^2-roots[1]^2!=k*(roots[2]^2-roots[1]^2),error("wrong progression"));
  [roots,a,b];
};

verify_rank(k)={
  my(E=curve(k),R=ellrank(E),T=elltors(E));
  if(R[1]!=1 || R[2]!=1 || T[1]!=4 || T[2]!=[2,2],error("rank or torsion"));
  print("k=",k," model=",E[1..5]," rank certificate=",R," torsion=",T);
};

verify_close(P,k)={
  if(50*P[3]>=51*P[2],error("direction too far from one"));
  print("near 1 k=",k," ratio=",precision((1.*P[3])/P[2],12)," a digits=",#Str(P[2]));
};

E9=curve(9);E10=curve(10);
verify_rank(9);verify_rank(10);
P9=progression(E9,9,[-16,14],18);
P10=progression(E10,10,[-18,16],3);
verify_close(P9,9);verify_close(P10,10);
P10small=progression(E10,10,[-18,16],1);
if(P10small!=[[41,85,113,239],85,113],error("small example"));
q=2*P10small[3]^2-P10small[2]^2;
if(q!=18313 || !isprime(q),error("remaining term is not prime"));
print("k=10 roots=",P10small[1]," remaining prime=",q);
