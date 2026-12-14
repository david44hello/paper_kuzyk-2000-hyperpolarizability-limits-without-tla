#!/usr/bin/env python3
"""iterate defect majorants
version 0.20 — Use the same complex orientation within each contraction and explicit residual weights.
"""
from fractions import Fraction as F
from identity import Table,array,plus,constant


def combo(matrix,first,second):
    return plus(*[(aa*bb,matrix[ii][jj]) for ii,aa in enumerate(first) if aa
                  for jj,bb in enumerate(second) if bb])


class Enhanced(Table):
    def fourth(self,odd):
        # order x², xy, z, x4, x3y, x2z
        order=[('g',2),('y',1),('z',0),('g',4),('y',3),('z',2)]
        dc=[1,0,0,F(3,2),F(3,2),F(3,4)-self.mid/2]
        mc=(self.hi+self.lo)/2
        dt=[0,1,0,0,0,-mc/2]
        anchor=[mc,self.mid,0,mc*dc[3],mc*dc[4],mc*dc[5]]
        opx=[(0,0,0)]*3+[(1,0,0),(1,0,0),(F(1,2),0,1)]
        opy=[(0,0,0)]*3+[(0,0,0),(1,0,0),(F(1,2),0,0)]
        sub=[row[2:] for row in odd[2:]]
        mu=[self.moment('g',*vec) for vec in order]
        weight=F(4,3)*(F(1,2)-self.mid+self.width)
        def entry(ii,jj):
            # Bound the t term by a common vector plus a separate residual.
            pad=self.width**2*(10*dc[ii]*dc[jj]+10*dt[ii]*dt[jj])
            if ii==jj==5:
                pad+=self.width**4*5
            return plus(self.defect(order[ii],order[jj]),(anchor[ii],mu[jj]),(anchor[jj],mu[ii]),
                        constant(pad-anchor[ii]*anchor[jj]),
                        (weight,combo(sub,opx[ii],opx[jj])),
                        (weight,combo(sub,opy[ii],opy[jj])))
        return array(range(6),entry)

    def fifth(self,even):
        order=[('g',3),('y',2),('z',1),('g',5),('y',4),('z',3),('g',1),('y',0)]
        opx=[(1,0,0,0,0,0),(F(1,2),1,0,0,0,0),(F(1,2),1,1,0,0,0),
             (2,0,0,1,0,0),(2,0,0,1,0,0),
             (F(1,2)+(2-self.mid)/3,1,1,F(1,3),0,1)]+[(0,)*6]*2
        opy=[(0,)*6]*4+[(0,0,0,1,0,0),(0,0,0,F(1,3),0,0)]+[(0,)*6]*2
        weight=F(16,15)*(F(1,2)-self.mid+self.width)
        def entry(ii,jj):
            extra=16*self.width**2/16 if ii==jj==5 else 0
            return plus(self.defect(order[ii],order[jj]),constant(extra),
                        (weight,combo(even,opx[ii],opx[jj])),
                        (weight,combo(even,opy[ii],opy[jj])))
        return array(range(8),entry)

    def constraints(self):
        blocks,cuts=super().constraints()
        if self.degree>=4:
            blocks.append(self.fourth(blocks[-1]))
        if self.degree>=5:
            blocks.append(self.fifth(blocks[-1]))
        return blocks,cuts
