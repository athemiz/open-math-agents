\\ Independent enumeration by certified norm orbits in maximal quadratic orders.

coeff0(z) = polcoef(lift(z), 0);
coeff1(z) = polcoef(lift(z), 1);

signquad(z, d) = {
  my(a = coeff0(z), b = coeff1(z));
  if(!a, return(sign(b)));
  if(!b || sign(a) == sign(b), return(sign(a)));
  return(sign(a) * sign(a^2 - d*b^2));
};

normquad(z, d) = coeff0(z)^2 - d*coeff1(z)^2;

firstexp(seed, unit, lo) = {
  my(low = 0, high = 1, mid);
  if(coeff0(seed) >= lo, return(0));
  while(coeff0(seed * unit^high) < lo, high *= 2);
  while(high - low > 1,
    mid = (high + low) \ 2;
    if(coeff0(seed * unit^mid) >= lo, high = mid, low = mid)
  );
  return(high);
};

emitmodel(gap, s, side, d, f, K, b, rlo, rhi, front) = {
  my(r, J);
  if(b <= 0 || denominator(b) != 1 || denominator(K) != 1, return(0));
  if(K^2 - d*b^2 != s^2, error("Pell norm mismatch"));
  if(side == 0,
    r = K;
    J = 2*d*f*b/s,
    r = (K - side*s)/2;
    J = d*f*b/s
  );
  if(denominator(r) != 1 || denominator(J) != 1 || J <= front || gcd(r,s) != 1,
    return(0)
  );
  if(r < rlo || r > rhi, error("Outside independently checked wide window"));
  if(side == 0,
    if(s^2*J^2 != 4*gap*(r^2-s^2), error("middle center mismatch")),
    if(s^2*J^2 != 4*gap*r*(r+side*s), error("outer center mismatch"))
  );
  print("M,", gap, ",", s, ",", side, ",", r, ",", J, ",", K, ",", b);
  return(1);
};

audit(cap) = {
  my(fields = Map(), normcache = Map(), front = 36200000000000);
  my(certified = 0, orbits = 0, models = 0, normtypes = 0, boundchecks = 0);
  my(parts, d, f, field, unit, fu, normrecord, seeds, key, a, K, b);
  my(rlo, rhi, lo, hi, n, left, right, lower);
  forstep(gap = 2, cap, 2,
    parts = core(gap, 1);
    d = parts[1];
    f = parts[2];
    if(gap != d*f^2 || !issquarefree(d), error("invalid factorization"));
    if(d > 1,
      if(!mapisdefined(fields, d, &field),
        field = bnfinit(x^2-d, 1);
        if(!bnfcertify(field), error("class group or units failed certification: ",d));
        mapput(fields, d, field);
        certified++
      );
      fu = field.fu[1];
      if(normquad(fu, d) == -1, fu = fu^2);
      if(normquad(fu, d) != 1, error("not a positive norm unit"));
      if(signquad(fu, d) < 0, fu = -fu);
      if(signquad(fu - 1, d) < 0, fu = 1/fu);
      if(signquad(fu - 1, d) <= 0, error("nonpositive growth unit"));
      unit = fu
    );
    for(i = 0, 3,
      s = 2^i;
      rlo = max(s+1, floor((2*s*2^floor(1000*gap/2776))/gap));
      rhi = ceil((3*s*2^ceil(1000*(gap+5)/2772))/gap);
      if(rlo > rhi, error("bad direct r window"));
      if(d > 1,
        key = Str(d, ",", s);
        if(!mapisdefined(normcache, key, &normrecord),
          seeds = bnfisintnorm(field, s^2);
          for(j = 1, #seeds,
            a = seeds[j];
            if(normquad(a, d) != s^2, error("seed norm mismatch"));
            if(signquad(a, d) < 0, a = -a);
            while(signquad(a - s, d) < 0, a *= unit);
            while(signquad(a/unit - s, d) >= 0, a /= unit);
            if(signquad(a - s, d) < 0 || signquad(a/unit - s, d) >= 0,
              error("seed normalization mismatch")
            );
            seeds[j] = a
          );
          normrecord = seeds;
          mapput(normcache, key, normrecord);
          normtypes++
        );
        seeds = normrecord
      );
      for(side = -1, 1,
        lo = if(side == 0, rlo, 2*rlo+side*s);
        hi = if(side == 0, rhi, 2*rhi+side*s);
        if(d == 1,
          for(left = 1, s,
            if(s^2 % left, next);
            right = s^2/left;
            if(right <= left || (right-left)%2, next);
            K = (left+right)/2;
            b = (right-left)/2;
            if(lo <= K && K <= hi,
              models += emitmodel(gap,s,side,d,f,K,b,rlo,rhi,front)
            )
          ),
          for(j = 1, #seeds,
            a = seeds[j];
            n = firstexp(a, unit, lo);
            lower = a*unit^n;
            if(coeff0(lower) < lo || (n > 0 && coeff0(lower/unit) >= lo),
              error("first exponent fails exact bracket")
            );
            boundchecks++;
            while(coeff0(lower) <= hi,
              K = coeff0(lower);
              b = coeff1(lower);
              models += emitmodel(gap,s,side,d,f,K,b,rlo,rhi,front);
              lower *= unit
            );
            if(coeff0(lower) <= hi, error("last exponent fails exact bracket"));
            boundchecks++;
            orbits++
          )
        )
      )
    )
  );
  print("S,",cap,",",certified,",",normtypes,",",orbits,",",boundchecks,",",models)
};

audit(1600);
quit;
