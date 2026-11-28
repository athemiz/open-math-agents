\\ Enumerate the locally admissible positive squareclasses through 1000.
\\ From the directory containing this script:
\\ gp -q -f verify_twist_ranks_upto1000.gp
allowed(d) = {
  my(f = factor(d));
  if (!issquarefree(d), return(0));
  for (i = 1, matsize(f)[1],
    if (f[i,1]%8!=1 && f[i,1]%8!=7, return(0));
  );
  1
};
curve(d) = ellinit([0,5*d,0,4*d^2,0]);
setrand(1);
print("PARI/GP ", version());
print("[d, rank lower bound, rank upper bound, torsion order]");
checked = 0;
{
  forstep (d = 1, 1000, 24,
    if (allowed(d),
      E = curve(d);
      v = ellrank(E,0);
      print([d,v[1],v[2],elltors(E)[1]]);
      if (v[1]!=v[2] || !(v[2]==0 || v[2]==2),
        error("Unexpected rank bounds at ",d);
      );
      checked++;
    );
  );
};
if(checked!=20,error("Unexpected admissible class count: ",checked));
print("Admissible classes checked: ",checked);
