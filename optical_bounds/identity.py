#!/usr/bin/env python3
"""exact unscaled coefficient table
version 0.10 — Fraction-only real moment pencils for g, y, z with an affine t lift.
"""
from fractions import Fraction as F
from math import factorial


def plus(*parts):
    out={}
    for element in parts:
        number,record=element if isinstance(element,tuple) else (1,element)
        for name,value in record.items():
            out[name]=out.get(name,0)+value*number
    return {name:value for name,value in out.items() if value}


def constant(number):
    return {'one':F(number)} if number else {}


def array(items,func):
    return [[func(left,right) for right in items] for left in items]


def diagonal(items):
    return [[entry if idx==jdx else {} for jdx in range(len(items))]
            for idx,entry in enumerate(items)]


def identity_label(left,right,power):
    low,high=sorted([left,right])
    if low=='g' and high=='g' and power==1:
        return None
    if low=='g' and high!='g' and not power:
        return None
    if low=='g' and high=='z' and power==1:
        return 'yy1'
    return low+high+str(power)


def cell_indices(grid):
    return [(ii,jj) for ii in range(grid) for jj in range(ii+1) if (jj+1)*grid>ii**2]


class Table:
    def __init__(self,degree,grid,col,row):
        self.degree=degree
        self.basis=[(key,idx) for order,key in enumerate("gyz")
                    for idx in range(degree-order+1)]
        self.lo=F(col,2*grid)
        self.hi=F(col+1,2*grid)
        self.mid=F(2*row+1,4*grid)
        self.width=F(1,4*grid)
        self.pivots={}
        self.gram=self.form_gram(False)
        self.aux=self.form_gram(True)
        self.variables=['one']+list(self.pivots)+['d'+label for label in self.pivots]
        self.blocks,self.cuts=self.constraints()
        self.goals=self.responses()

    def moment(self,left,right,power,aux=False):
        label=identity_label(left,right,power)
        if label is None:
            return {}
        if label=='gg0':
            return {'gy1':1/self.width,'one':-self.mid/self.width} if aux else constant(1)
        return {('d' if aux else '')+label:F(1)}

    def form_gram(self,aux):
        ret=[]
        for ii,(name,pp) in enumerate(self.basis):
            row=[]
            for jj,(other,qq) in enumerate(self.basis):
                label=identity_label(name,other,pp+qq)
                if label and label!='gg0':
                    self.pivots.setdefault(label,(ii,jj))
                row.append(self.moment(name,other,pp+qq,aux))
            ret.append(row)
        return ret

    def times_t(self,left,right,power):
        return plus((self.mid,self.moment(left,right,power)),
                    (self.width,self.moment(left,right,power,True)))

    def source(self,left,right,power):
        if left=='g':
            return {}
        if left=='y':
            return self.moment('g',right,power+1)
        return plus(self.moment('y',right,power+1),(-1,self.times_t('g',right,power)))

    def energy(self,first,second):
        left,pp=first
        right,qq=second
        total=pp+qq
        if not total:
            return self.source(left,right,0)
        terms=[(F(qq,total),self.source(left,right,total)),
               (F(pp,total),self.source(right,left,total))]
        if pp*qq:
            terms.append((F(pp*qq,2),self.moment(left,right,total-2)))
        return plus(*terms)

    def defect(self,first,second):
        return plus(self.energy(first,second),(-1,self.moment(first[0],second[0],first[1]+second[1])))

    def ranges(self,vec):
        name,pp=vec
        if not pp or vec==('g',1):
            return F(0),F(0)
        if vec==('g',2):
            return (self.lo+self.hi)/2,self.width
        if vec==('y',1):
            return self.mid,self.width
        if vec==('g',4):
            return F(5,8),F(5,8)
        known={('g',3):F(3,4),('y',2):F(3,4),('y',3):F(2),('z',1):F(1),('z',2):F(3,2)}
        radius=factorial(pp//2)*factorial((pp+1)//2) if name=='g' else 2*factorial(pp)
        return F(0),known.get(vec,F(radius))

    def gap_block(self,vectors):
        ranges={vec:self.ranges(vec) for vec in vectors}
        weight={vec:8 if vec in [('g',2),('y',1)] else 1 for vec in vectors}
        normalizer=sum(weight[vec] for vec in vectors if ranges[vec][1])
        def entry(first,second):
            aa,rad=ranges[first]
            bb,_=ranges[second]
            pad=normalizer*rad**2/weight[first] if first==second else 0
            return plus(self.defect(first,second),constant(pad-aa*bb),
                        (aa,self.moment('g',*second)),(bb,self.moment('g',*first)))
        return array(vectors,entry)

    def odd_block(self,even):
        odd=[('g',1),('y',0),('g',3),('y',2),('z',1)]
        ax=[(0,0),(0,0),(1,0),(F(1,2),1),(F(1,2),1)]
        by=[0,0,0,0,1]
        weight=F(1,2)-self.mid+self.width
        def entry(ii,jj):
            terms=[(weight*by[ii]*by[jj],even[1][1])]
            for kk in range(2):
                for ll in range(2):
                    terms.append((weight*ax[ii][kk]*ax[jj][ll],even[kk][ll]))
            return plus(self.defect(odd[ii],odd[jj]),*terms)
        return array(range(5),entry)

    def constraints(self):
        def lifted(sign):
            return array(range(len(self.basis)),
                         lambda ii,jj:plus(self.gram[ii][jj],(sign,self.aux[ii][jj])))
        rest=self.basis[1:]
        small=self.gap_block([('g',2),('y',1),('z',0)])
        blocks=[lifted(1),lifted(-1),self.gap_block(rest),array(rest,self.energy),
                small,self.odd_block(small)]
        mval=self.moment('g','g',2)
        tval=self.moment('g','y',1)
        cuts=[plus(mval,constant(-self.lo)),plus(constant(self.hi),(-1,mval)),
              plus(mval,(-1,tval)),plus(tval,(-2*self.lo,mval))]
        return blocks,cuts

    def responses(self):
        pos=plus(self.moment('y','z',1),(-1,self.times_t('y','y',0)))
        return dict(beta=self.moment('y','y',1),positive=pos,negative=plus((-1,pos)))
