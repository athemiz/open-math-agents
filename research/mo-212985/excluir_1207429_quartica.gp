default(parisizemax,650000000);
default(nbthreads,1);
candidate120()={
  my(p=1207429, Y=54047322253, U=4811907078);
  my(a=8*Y, d=8*(Y+U), f=4*p*(p+1));
  my(A=a*(f-d),D=d*(f-a),E=ellinit([0,A+D,0,A*D,0]),change);
  my(F=ellminimalmodel(E,&change),P=ellchangepoint([a*d,a*d*f],change));
  return([a,d,f,E,F,change,P]);
};
check120()={
  my(data=candidate120(),a=data[1],d=data[2],f=data[3],F=data[5],ch=data[6],P=data[7]);
  my(target=(a*d*(f+1)-ch[2])/ch[1]^2);
  my(rank=ellrank(F,0,[P]), S=ellsaturation(F,[P],3)[1]);
  print(["rank",rank,"P",P,"independent_2_saturated",S,"target",target]);
  my(c=a+d-f, b=a-d+f, z=-a+d+f, fac=factor(abs(c*b*z)));
  print(["factors",fac]);
  for(i=1,matsize(fac)[1],my(l=fac[i,1]);
    if(F.disc%l==0,next);
    my(G=ellinit(F,l),PS=reduce_point(S,l));
    print(["local",l,ellcard(G),factor(ellcard(G)),ellorder(G,PS),lift(Mod(target,l)),lift(Mod(P[1],l))]);
  );
};
reduce_point(P,l)={
  if(P==[0] || denominator(P[1])%l==0 || denominator(P[2])%l==0,return([0]));
  return(vector(2,i,Mod(P[i],l)));
};
projection(F,S,P,target,l)={
  if(F.disc%l==0 || denominator(target)%l==0,return([]));
  my(G=ellinit(F,l),y=ellordinate(G,Mod(target,l)));
  if(#y==0,return([]));
  my(n=ellcard(G),m=n/2^valuation(n,2));
  my(base=ellmul(G,reduce_point(P,l),m), step=ellmul(G,reduce_point(S,l),2*m));
  my(J=ellorder(G,step), states=vector(J,i,elladd(G,base,ellmul(G,step,i-1))));
  my(proj=vector(#y,i,ellmul(G,[Mod(target,l),y[i]],m)));
  if(!sum(i=1,#proj,sum(j=1,#states,proj[i]==states[j])),
    return([l,n,m,J,states,proj]));
  return([]);
};
search120(cap,excluded)={
  my(data=candidate120(),a=data[1],d=data[2],f=data[3],F=data[5],ch=data[6],P=data[7]);
  my(target=(a*d*(f+1)-ch[2])/ch[1]^2);
  my(S=ellsaturation(F,[P],3)[1],seen=0);
  forprime(l=5,cap,
    if(kronecker(1+d,l)!=1,next);
    my(w=projection(F,S,P,target,l));
    if(#w,print(w);seen++;if(seen>=excluded,break)));
  for(j=1,4,my(l=[852889,860317,616036447151,724131091657][j]);
    if(kronecker(1+d,l)==1,print(["fourth_power_test",l,projection(F,S,P,target,l)])));
};
certify120()={
  my(data=candidate120(),a=data[1],d=data[2],f=data[3],F=data[5],ch=data[6],P=data[7]);
  my(target=(a*d*(f+1)-ch[2])/ch[1]^2,rank=ellrank(F,0,[P]));
  if(rank[1]!=1 || rank[2]!=1,error("rank certificate failed"));
  if(ellsaturation(F,[P],3)!=[P],error("unexpected 2-saturation result"));
  if(elltors(F)[2]!=[2,2],error("torsion certificate failed"));
  if(!isprime(271) || kronecker(1+d,271)!=1,error("bad reduction test inputs"));
  my(w=projection(F,P,P,target,271));
  if(#w!=6 || w[2]!=280 || w[3]!=35 || w[4]!=1,error("projection certificate failed"));
  print(["rank",rank,"torsion",elltors(F),"projection",w]);
};
