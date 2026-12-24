# coefficients c with  goal = c*(x^2+y^2-1)  for the reflection in the unit circle, d = x+y p, e = y-x p
R.<x,y,p> = QQ[]
d=x+y*p; e=y-x*p
for G in [2*p-(2*d*e-2*(2*d*e*x+(e^2-d^2)*y)*x), (p^2-1)-((e^2-d^2)-2*(2*d*e*x+(e^2-d^2)*y)*y)]:
    q,r = G.quo_rem(x^2+y^2-1); print(q,'|',r)
