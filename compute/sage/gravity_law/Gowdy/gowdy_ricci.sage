# Ricci tensor of the T3 Gowdy metric from the definitions of Defs.lean, over a jet ring.
# E = exp(P), S = exp(-tau), W = exp((tau-lam)/2)
names = ['Q','P0','P1','Q0','Q1','L0','L1','P00','P01','P11','Q00','Q01','Q11','L00','L01','L11','E','S','W']
R = PolynomialRing(QQ, names); K = R.fraction_field(); K.inject_variables()
def D(i,f):
    f=K(f)
    d={Q:[Q0,Q1],P0:[P00,P01],P1:[P01,P11],Q0:[Q00,Q01],Q1:[Q01,Q11],L0:[L00,L01],L1:[L01,L11],
       E:[P0*E,P1*E],S:[-S,0],W:[(1-L0)/2*W,-L1/2*W]}
    return K(0) if i>1 else sum(f.derivative(R(v))*d[v][i] for v in d)
g=matrix(K,4,4,0)
g[0,0]=-W*S^2; g[1,1]=W; g[2,2]=S*E; g[2,3]=g[3,2]=S*E*Q; g[3,3]=S*(E*Q^2+1/E)
gi=g.inverse()
G=[[[sum(gi[k,l]*(D(i,g[j,l])+D(j,g[i,l])-D(l,g[i,j])) for l in range(4))/2 for j in range(4)] for i in range(4)] for k in range(4)]
Ric=matrix(K,4,4,lambda k,j: sum(D(l,G[l][j][k])-D(j,G[l][l][k])+sum(G[m][j][k]*G[l][l][m]-G[m][l][k]*G[l][j][m] for m in range(4)) for l in range(4)))
if __name__=='__main__':
    print(gi)
    for k in range(4):
        for i in range(4):
            for j in range(i,4):
                if G[k][i][j]!=0: print('G',k,i,j,factor(G[k][i][j]))
    wP=P00-S^2*P11-E^2*(Q0^2-S^2*Q1^2); wQ=Q00-S^2*Q11+2*(P0*Q0-S^2*P1*Q1)
    cT=L0-(P0^2+S^2*P1^2+E^2*(Q0^2+S^2*Q1^2)); cX=L1-2*(P0*P1+E^2*Q0*Q1)
    for i in range(4):
        for j in range(i,4): print('Ric',i,j,Ric[i,j].numerator().factor() if Ric[i,j]!=0 else 0,'/',Ric[i,j].denominator())
    print('R01 + cX/4?', factor(Ric[0,1]/cX) )
    print('sum', factor((Ric[0,0]+S^2*Ric[1,1])/cT), factor(Ric[0,0]-S^2*Ric[1,1]))
    print('R22', factor(Ric[2,2]/wP)); print('R23', Ric[2,3]-Q*Ric[2,2]-E*wQ/(2*S*W)==0)
    print('R33', Ric[3,3]-(E*Q^2-1/E)/(2*S*W)*wP-Q*E/(S*W)*wQ==0)
