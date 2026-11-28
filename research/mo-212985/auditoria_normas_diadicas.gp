\\ PARI/GP 2.19.1. Write each checked list of representatives to stdout.
K = bnfinit(x^2 - 2);
if (!bnfcertify(K) || K.no != 1, error("Q(sqrt(2)) was not certified of class number one"));

audit(e) = {
  my(N = 2^(e+3) + 1, fac = factor(N), n = matsize(fac)[1], sols, expected);
  for (i = 1, n,
    if (!isprime(fac[i,1]) || kronecker(2,fac[i,1]) != 1, error("uncertified or nonsplit factor", e, i));
  );
  addprimes(fac[,1]);
  sols = bnfisintnorm(K, N);
  expected = prod(i = 1, n, fac[i,2]+1);
  if (#sols != expected, error("unexpected number of norm classes", e, #sols, expected));
  print([e, N, vector(n,i,[fac[i,1],fac[i,2]]), vector(#sols,i,[polcoef(sols[i],0),polcoef(sols[i],1)])]);
};

forstep(e = 89, 253, 4, audit(e));
quit();
