# Quick test: explicit kernel of the 7-isogeny of y^2 = x^3 - 35x - 98 (j = -3375) in Q[t]/(h), h = t^3 + 7t^2 - 21t - 91.
R.<t> = QQ[]
h = t^3 + 7*t^2 - 21*t - 91
f = t^3 - 35*t - 98
K.<T> = NumberField(h)
fT = T^3 - 35*T - 98
# doubling: x2 = l^2 - 2T, l = (3T^2 - 35)/(2y); y2 = -(l (x2 - T) + y). Write y2 = y * s2.
x2 = (3*T^2 - 35)^2/(4*fT) - 2*T
s2 = -((3*T^2 - 35)/(2*fT) * (x2 - T) + 1)        # y2 = y*s2 since l = (3T^2-35) y /(2 f)
print("x2 =", x2.polynomial(), "  s2 =", s2.polynomial())
# 3Q = 2Q + Q: slope = (y2 - y)/(x2 - T) = y (s2 - 1)/(x2 - T); x3 = slope^2 - x2 - T = f (s2-1)^2/(x2-T)^2 - x2 - T
x3 = fT*(s2 - 1)^2/(x2 - T)^2 - x2 - T
s3 = -((s2 - 1)/(x2 - T)*(x3 - x2) + s2)            # y3 = -(slope (x3 - x2) + y2) = y * s3
print("x3 =", x3.polynomial(), "  s3 =", s3.polynomial())
print("h(x2), h(x3):", h(x2.polynomial()(T)), h(x3.polynomial()(T)))
# 6Q = 3Q + 3Q
l6 = (3*x3^2 - 35)/(2*s3)                            # slope = l6 / y  ... (3x3^2-35)/(2 y s3) = l6/y
x6 = l6^2/fT - 2*x3
s6 = -(l6/fT*(x6 - x3) + s3)
print("x6 - T =", x6 - T, "  s6 =", s6)
print("resultant(h, f) =", h.resultant(f).factor(), "  disc(h) =", h.discriminant().factor())
print("x2 - T, x3 - T, x3 - x2 norms:", (x2-T).norm().factor(), (x3-T).norm().factor(), (x3-x2).norm().factor())
print("s3 norm", s3.norm().factor(), " 3x3^2-35 norm", (3*x3^2-35).norm().factor())
# Velu sums over S = {Q, 2Q, 3Q}: t_R = 6 x_R^2 - 70, u_R = 4 f(x_R), w_R = u_R + x_R t_R
xs = [T, x2, x3]
v = sum(6*x^2 - 70 for x in xs); w = sum(4*(x^3 - 35*x - 98) + x*(6*x^2 - 70) for x in xs)
print("v =", v, " w =", w, " A4 =", -35 - 5*v, " A6 =", -98 - 7*w)
# closed form of veluX: x + sum (t_R/(x-x_R) + u_R/(x-x_R)^2)
S.<x> = K[]
X = x + sum((6*xr^2-70)/(x - xr) + 4*(xr^3-35*xr-98)/(x - xr)^2 for xr in xs)
num = X.numerator(); den = X.denominator()
print("veluX numerator:", num, "\n denominator:", den)
