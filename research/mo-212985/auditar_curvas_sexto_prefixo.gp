default(parisizemax,650000000);
default(nbthreads,1);
check(p, Y, U, omissions, effort)={
  my(s = [0, 8*Y, 8*(Y+U), 4*p*(p+1)]);
  for(i=1,#omissions,
    my(omit=omissions[i], k=select(j->j!=omit,[1,2,3,4]));
    my(a=s[k[2]]-s[k[1]], d=s[k[3]]-s[k[1]], x=s[k[1]]+1);
    my(E=ellinit([0,a+d,0,a*d,0]), change, Emin=ellminimalmodel(E,&change));
    print(["input",p,omit,a,d,x,vector(5,j,Emin[j]),change]);
    my(rank=ellrank(Emin,effort));
    print(["rank",p,omit,rank,"torsion",elltors(Emin),"ms",gettime()]);
    print(["values",p,omit,vector(3,j,issquare(x+[0,a,d][j]))]);
  );
};
quartic(p,Y,U,effort)={
  my(a=8*Y,b=8*(Y+U),c=4*p*(p+1));
  my(A=a*(c-b),D=b*(c-a), x=a*b*(c+1));
  my(E=ellinit([0,A+D,0,A*D,0]),change,Emin=ellminimalmodel(E,&change));
  print(["quartic_input",p,A,D,x,vector(5,j,Emin[j]),change]);
  my(r=ellrank(Emin,effort));
  print(["quartic_rank",p,r,elltors(Emin),elllocalred(Emin,2)]);
  if(r[1]==r[2] && #r[4]==r[1] && r[1],
     my(sat=ellsaturation(Emin,r[4],3));
     print(["quartic_2sat",p,sat]);
     for(i=1,#sat,print(["quartic_double_v2",p,i,valuation(ellmul(Emin,sat[i],2)[1],2)])));
};
