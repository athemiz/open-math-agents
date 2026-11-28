\\ Run with gp -q -f verify_previous_prime_classes.gp.
\\ Test class relations intrinsically; generator order and sign can vary.
default(parisizemax,1000000000);
setrand(1);
check(d,p,expected,order2,allow,ratio)={
  my(K=bnfinit(x^2-x+(1-d)/4,1));
  if(!bnfcertify(K),error("ordinary number field not certified"));
  my(R=bnrinit(K,[1,[1,1]],1), T=idealprimedec(K,2), S=idealprimedec(K,p));
  if(#T!=2 || #S!=2 || R.no!=expected,error("split or group order"));
  my(t=bnrisprincipal(R,T[1],0), s=bnrisprincipal(R,S[1],0), cyc=R.cyc);
  my(ord=1, same=1, opposite=1, r1=1, r2=1);
  for(i=1,#cyc,
    ord=lcm(ord,cyc[i]/gcd(cyc[i],t[i]));
    if((s[i]-t[i])%cyc[i],same=0);
    if((s[i]+t[i])%cyc[i],opposite=0);
    if((s[i]-ratio*t[i])%cyc[i],r1=0);
    if((s[i]+ratio*t[i])%cyc[i],r2=0)
  );
  if(ord!=order2 || (same||opposite)!=allow || !(r1||r2),error("class data"));
  print([p,d,R.no,ord,allow]);
};
check(4009,67,22,22,0,5);
check(2081,37,5,5,0,2);
check(211564784441,832747,2,1,1,0);
check(230987736673,832747,1,1,1,0);
if(1965^2-4009*31^2!=536*16,error("rational solution"));
if(3799^2-4009*60^2!=1,error("unit"));
for(y=0,15,if(issquare(4009*y^2+536),error("small solution")));
print("All four class tests, unit, rational witness and small norms verified.");
quit
