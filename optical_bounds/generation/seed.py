#!/usr/bin/env python3
"""use GPU winners as Ritz trials
version 0.10 — Generate approximate vectors for independent interval certification.
"""
import json
import argparse
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from os import environ
import numpy as np
import scipy.linalg as la


def ritz(params,size):
    idx=np.arange(1,size+1)
    diff=abs(idx[None,:]-idx[:,None])
    sums=idx[None,:]+idx[:,None]
    values=np.zeros(2*size+1)
    values[1:len(params)+1]=params
    ham=np.diag(.5*idx**2)+.5*(values[diff]-values[sums])
    coord=np.where(diff%2==1,-2/np.pi*(1/np.maximum(diff,1)**2-1/sums**2),0.)
    return ham,coord


def vectors(params,size):
    ham,coord=ritz(params,size)
    values,basis=la.eigh(ham,subset_by_index=[0,1])
    shift=values[0]-.2*(values[1]-values[0])
    lu=la.lu_factor(ham-shift*np.eye(size))
    ground=basis[:,0]
    for _ in range(6):
        ground=la.lu_solve(lu,ground)
        ground/=la.norm(ground)
    eig=ground@ham@ground
    moment=ground@coord@ground
    dipole=coord-moment*np.eye(size)
    factor=la.lu_factor(ham-eig*np.eye(size)+np.outer(ground,ground))
    resp=la.lu_solve(factor,dipole@ground)
    resp-=ground*(ground@resp)
    stat=ground@dipole@resp
    second=la.lu_solve(factor,dipole@resp-stat*ground)
    second-=ground*(ground@second)
    return dict(params=params,levels=[eig,values[1]],moment=moment,stat=stat,
                vectors=[ground.tolist(),resp.tolist(),second.tolist()])


def generate(job):
    name,coefs,size=job
    output=vectors(coefs,size)
    path=Path(f"witness-{name}-{size}.json")
    tmp=path.with_suffix('.pending')
    tmp.write_text(json.dumps(output,allow_nan=False)+'\n')
    tmp.replace(path)
    print(path,output['levels'],flush=True)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--sizes',nargs='+',type=int,default=[128,256,512])
    parser.add_argument('--test',action='store_true')
    args=parser.parse_args()
    if args.test:
        check=vectors([0.,0.],20)
        assert max(abs(np.array(check['levels'])-[.5,2.]))<1e-12
        assert abs(check['moment'])<1e-13
        print('Empty Dirichlet box passed')
        return
    gpu=json.loads(Path('search.json').read_text())['runs'][1]
    cases=[(name,gpu['coefficients'][idx],size) for name,idx in
           zip(['beta','positive','negative'],gpu['winners'],strict=True) for size in args.sizes]
    with ProcessPoolExecutor(max_workers=int(environ['WORKERS'])) as pool:
        list(pool.map(generate,cases))


if __name__=='__main__':
    main()
