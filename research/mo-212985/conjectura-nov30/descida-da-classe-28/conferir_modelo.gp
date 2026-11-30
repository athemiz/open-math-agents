\\ Independent checks of the point counts and formal coefficients.
s=Mod(x,x^2-2);
q=-178/361;
d=-122775500/235215687-(2312932/12379773)*s;
c=-257046952/86658411-(3045580/4560969)*s;
b=-4185670/4560969-(15842/240051)*s;
a=(98067+40090*s)/80017;
B=d*b-4*q^2*a;
C=q^2*b^2+a*d^2-4*q^2*a*c;
E=ellinit([0,c,0,B,C]);
P=[43979664/4126591+(129940/217189)*s,1011560/34293+(51976/34293)*s];
if(!ellisoncurve(E,P),error("P is off the curve"));
D=ellmul(E,P,24);
w=lift(-D[1]/D[2]);
formal=[lift(Mod(subst(w,x,244),17^2))/17,lift(Mod(subst(w,x,45),17^2))/17];
if(formal!=[8,9],error("unexpected formal residues"));
print(formal);

reduce_at(u,p,r)=Mod(subst(lift(u),x,r),p);
card_at(p,r)=ellcard(ellinit([0,reduce_at(c,p,r),0,reduce_at(B,p,r),reduce_at(C,p,r)]));
counts=[card_at(17,6),card_at(17,11),card_at(31,8)];
if(counts!=[24,24,28],error("unexpected point counts"));
print(counts);
quit;
