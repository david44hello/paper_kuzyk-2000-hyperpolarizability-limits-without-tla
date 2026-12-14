#!/usr/bin/env python3
"""continuum Dirichlet witnesses
version 0.30 — Use a two-sided ground norm before measuring distance from one.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from os import environ
import json
from pathlib import Path
from flint import arb,ctx


def inner(left,right):
    return sum((aa*bb for aa,bb in zip(left,right,strict=True)),arb(0))


def norm(items):
    """Upper estimate for terms that increase with the norm."""
    return sum((val.abs_upper()**2 for val in items),arb(0)).sqrt()


def radius(value,err):
    return (value-err).union(value+err)


def potential(params,ii,jj):
    size=len(params)
    delta=abs(ii-jj)
    first=params[delta-1] if 1<=delta<=size else arb(0)
    last=params[ii+jj-1] if ii+jj<=size else arb(0)
    return (first-last)/2


def count(params,point,penalty,size):
    # Inertia by unpivoted band LDL with all pivot signs certified.
    band=len(params)
    prior=[[arb(0)]*band for _ in range(size)]
    pivots=[]
    for ii in range(size):
        for jj in range(max(0,ii-band),ii):
            value=potential(params,ii+1,jj+1)
            for kk in range(max(0,ii-band),jj):
                value-=prior[ii][ii-kk-1]*prior[jj][jj-kk-1]*pivots[kk]
            prior[ii][ii-jj-1]=value/pivots[jj]
        value=arb((ii+1)**2)/2+potential(params,ii+1,ii+1)-point
        if ii>=size-band:
            value-=penalty
        for kk in range(max(0,ii-band),ii):
            value-=prior[ii][ii-kk-1]**2*pivots[kk]
        assert value>0 or value<0
        pivots.append(value)
    return sum(val<0 for val in pivots)


def enclose(params,levels):
    band=len(params)
    size=max(80,3*band)
    vnorm=sum(abs(val) for val in params)
    result=[]
    for idx,est in enumerate(levels):
        err=arb('1e-10')
        low,high=est-err,est+err
        floor=arb((size+1)**2)/2-vnorm-low
        assert floor>0
        assert count(params,low,vnorm**2/floor,size)==idx
        assert count(params,high,arb(0),size)==idx+1
        result.append(low.union(high))
    return result[0],result[1]-result[0]


def shifted(params,energy,vec):
    size=len(vec)
    result=[]
    for ii in range(1,size+1):
        value=(arb(ii**2)/2-energy)*vec[ii-1]
        for jj in range(max(1,ii-len(params)),min(size,ii+len(params))+1):
            value+=potential(params,ii,jj)*vec[jj-1]
        result.append(value)
    return result


def dipoles(vecs,mean):
    size=len(vecs[0])
    kernel=[arb(0)]+[-2/arb.pi()/idx**2 for idx in range(1,2*size+1)]
    products=[[-mean*val for val in vec] for vec in vecs]
    for ii in range(1,size+1):
        for jj in range(ii+1,size+1,2):
            weight=kernel[jj-ii]-kernel[jj+ii]
            for vec,out in zip(vecs,products):
                out[ii-1]+=weight*vec[jj-1]
                out[jj-1]+=weight*vec[ii-1]
    return products


def high_tail(vec):
    size=len(vec)
    top=sum(idx*abs(val)/(1-(arb(idx)/(size+1))**2)**2
            for idx,val in enumerate(vec,1))
    return 8*top/arb.pi()/(arb(5*size**5)).sqrt()


def read_trial(path):
    obj=json.loads(path.read_text(),parse_float=arb,parse_int=arb)
    params=obj['params']
    vecs=obj['vectors']
    assert len(obj['levels'])==2 and len(vecs)==3
    assert len(set(map(len,vecs)))==1 and len(vecs[0])>len(params)>0
    return params,vecs,obj['levels'],obj['moment'],obj['stat']


def residuals(params,vecs,energy,gap,mean,stat):
    ground,first,second=vecs
    dipg,dipy,dipz=dipoles(vecs,mean)
    vnorm=sum(abs(val) for val in params)
    full=[shifted(params,energy,vec) for vec in vecs]
    tail=[vnorm*norm(vec[-len(params):]) for vec in vecs]
    upper=arb.pi()/2+abs(mean)
    gain=2*(1+(vnorm+abs(energy))/gap)/(len(ground)+1)**2
    # Below one the distance from unity decreases as the norm increases.
    ground_norm=inner(ground,ground).sqrt()
    dg=abs(ground_norm-1)+2*(norm(full[0])/gap+gain*tail[0])
    assert ground_norm>arb('.99') and dg<arb('0.01')
    dm=abs(inner(ground,dipg))+upper*(1+ground_norm)*dg
    firsterr=norm([aa-bb for aa,bb in zip(full[1],dipg)])
    second_err=norm([aa-bb+stat*cc for aa,bb,cc in zip(full[2],dipy,ground)])
    dy=(firsterr+upper*dg)/gap+gain*(tail[1]+high_tail(ground))
    dy+=abs(inner(ground,first))+dg*norm(first)
    dz=(second_err+upper*dy+abs(stat)*dg)/gap+gain*(tail[2]+high_tail(first))
    dz+=abs(inner(ground,second))+dg*norm(second)
    return (dipg,dipy,dipz),(dg,dm,dy,dz)


def certify(path):
    ctx.prec=180
    params,vecs,levels,mean,stat=read_trial(path)
    energy,gap=enclose(params,levels)
    assert gap>0
    products,errors=residuals(params,vecs,energy,gap,mean,stat)
    dipg,dipy,dipz=products
    dg,dm,dy,dz=errors
    ground,first,second=vecs
    upper=arb.pi()/2+abs(mean)
    ynorm=norm(first)+dy
    tval=radius(inner(dipg,first),upper*(dy+dg*norm(first)))
    lval=radius(inner(first,first),(ynorm+norm(first))*dy)
    beta=radius(inner(first,dipy),upper*(ynorm+norm(first))*dy+dm*ynorm**2)
    mixed=radius(inner(first,dipz),upper*(ynorm*dz+dy*norm(second)))
    # Replace the trial center by the true center in <y,X z>.
    mixed=radius(mixed,dm*ynorm*(norm(second)+dz)+(upper+dm)*ynorm**2*dm/gap)
    gamma=(mixed-tval*lval)*gap**5
    beta*=arb(27).sqrt().sqrt()*gap**3*gap.sqrt()
    assert beta.is_finite() and gamma.is_finite()
    return path.name,beta,gamma,[str(val) for val in errors],str(gap)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--files',nargs='+',type=Path)
    args=parser.parse_args()
    if args.test:
        ctx.prec=180
        first,gap=enclose([arb(0)],[arb('.5'),arb(2)])
        assert first.contains(arb('.5')) and gap.contains(arb('1.5'))
        try:
            enclose([arb(0)],[arb('.8'),arb(2)])
        except AssertionError:
            print('PASS empty box and false ground rejection')
            return
        raise AssertionError('bad eigenvalue accepted')
    with ProcessPoolExecutor(max_workers=int(environ.get('WORKERS',1))) as pool:
        for result in pool.map(certify,args.files):
            print(*result,flush=True)


if __name__=='__main__':
    main()
