from fractions import Fraction as F
def phi2(X,Y):
    return (X**3 + Y**3 - X**2*Y**2 + 1488*(X**2*Y + X*Y**2) - 162000*(X**2 + Y**2)
            + 40773375*X*Y + 8748000000*(X + Y) - 157464000000000)
jSn=lambda x: 16*(x+12)**3/(x-4)**2
jT=lambda x: 256*(x-3)**3/(x-4)
for x in [F(0),F(3),F(9,2),F(1,7),F(-5,3),F(11),F(2),F(36)]:
    print(x, jSn(x), jT(x), phi2(jSn(x),jT(x)))
print('phi2(0,0)', phi2(0,0), 'phi2(1728,1728)', phi2(1728,1728), 'phi2(0,54000)', phi2(0,54000))
