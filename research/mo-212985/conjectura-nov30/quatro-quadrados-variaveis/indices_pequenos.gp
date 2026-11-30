\\ Necessary tests for a genuine lower overlap with log(B) > 31.4.
\\ Run: gp -q -f indices_pequenos.gp
check_indices(k) = {
  my(E = ellinit([0, 3*k+2, 0, 2*k^2+6*k, 4*k^2]));
  my(G = [2-2*k, 2*k-4], torsion = [[0], [-2*k,0], [-k,0], [-2,0]]);
  my(Q = [0], survivors = List(), P, x, bit, delta, ratio, a, b, missing);
  for(n = 0, 200,
    for(i = 1, #torsion,
      P = elladd(E, Q, torsion[i]);
      if(#P == 1, next);
      x = P[1];
      if(x <= 0, next);
      bit = logint(max(abs(numerator(x)), denominator(x)), 2);
      if(x*max(31, bit/3-3) >= 24, next);
      delta = x/(2*k);
      if(!issquare(1+delta) || !issquare(1+2*delta) || !issquare(1+k*delta), next);
      ratio = if(k==9, 1+delta, (1+2*delta)/(1+delta));
      if(!issquare(ratio, &a), error("ratio"));
      b = abs(numerator(a)); a = denominator(a);
      listput(survivors, [n,i,a,b]);
      if(k!=10, error("unexpected survivor at k=9"));
      if(x<=6/25, error("height of surviving direction"));
      missing = 2*b^2-a^2;
      if(valuation(missing,23)!=1 || valuation(missing,2521)!=1 || !isprime(2521), error("squareclass certificate"))
    );
    Q = elladd(E,Q,G)
  );
  if(Vec(survivors) != if(k==9, [], [[7,3,883119105289,888388693921]]), error("survivors"));
  print([k,Vec(survivors)])
};
check_indices(9);
check_indices(10);
