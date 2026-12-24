# (r^2+5)^3 - 216 r  divided by (r-1)^2, with r0 = 1
num=[1,0,15,0,75,-216,125]  # r^6 ... const
def polydiv(n,d):
    n=n[:]; q=[]
    while len(n)>=len(d):
        c=n[0]/d[0]; q.append(c)
        for i in range(len(d)): n[i]-=c*d[i]
        n.pop(0)
    return q,n
q,rem=polydiv(num,[1,-2,1])
print('quotient',q,'remainder',rem)
