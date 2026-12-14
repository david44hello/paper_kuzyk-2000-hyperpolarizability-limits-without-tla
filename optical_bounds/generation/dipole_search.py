#!/usr/bin/env python3
"""one-dimensional local-potential search with continuum follow-up
version 0.10 — Batched Dirichlet sine Ritz optimizer in binary64, with parity and reference controls.
"""
import argparse
import json
import os
from pathlib import Path
import math
import time
import traceback


def geometry(order,terms):
    idx=torch.arange(1,order+1,dtype=torch.int64,device="cuda")
    diff=(idx[:,None]-idx[None,:]).abs()
    plus=idx[:,None]+idx[None,:]
    dipole=torch.where(diff%2==1,(-2/math.pi)*(diff.double().clamp_min(1)**-2-plus.double()**-2),0.)
    harmonics=torch.arange(1,terms+1,dtype=torch.int64,device="cuda")[:,None,None]
    basis=((diff[None]==harmonics).double()-(plus[None]==harmonics).double())*.5
    kinetic=torch.diag(.5*idx.double()**2)
    return kinetic,dipole,basis.flatten(1)


def responses(params,setup):
    kinetic,dipole,basis=setup
    size=kinetic.shape[0]
    hmat=kinetic+(params@basis).reshape(-1,size,size)
    vals,vecs=torch.linalg.eigh(hmat)
    excited=vecs[:,:,1:]
    ground=vecs[:,:,0:1]
    energy=vals[:,1:]-vals[:,0:1]
    gap=energy[:,0]
    mean=(ground.transpose(-1,-2)@(dipole@ground))
    dx=excited.transpose(-1,-2)@(dipole@ground)
    resp=dx[:,:,0]/energy
    ystate=excited@resp[:,:,None]
    xystate=dipole@ystate-mean*ystate
    coeff=(excited.transpose(-1,-2)@xystate)[:,:,0]
    beta=3**.75*gap**3.5*(resp*coeff).sum(-1)
    gamma=gap**5*((coeff**2/energy).sum(-1)-(dx[:,:,0]*resp).sum(-1)*(resp**2).sum(-1))
    return torch.stack([beta,gamma,-gamma,gap],dim=1)


def controls():
    setup=geometry(24,12)
    base=torch.zeros(3,12,device="cuda")
    sample=torch.arange(1,13,device='cuda')
    base[1]=torch.sin(sample.double())*2
    base[2]=base[1]*(-1.)**sample
    observed=responses(base,setup)
    assert abs(float(observed[0,0]))<1e-12
    assert abs(float(observed[1,0]+observed[2,0]))<1e-10
    assert abs(float(observed[1,1]-observed[2,1]))<1e-10
    assert abs(float(observed[0,3])-1.5)<1e-12
    return observed.tolist()


def choose_batch(terms,batch):
    gen=torch.Generator(device="cuda").manual_seed(19122026+terms)
    params=torch.randn(batch,terms,device="cuda",generator=gen)
    index=torch.arange(1,terms+1,device='cuda')
    params*=3*(index.double()/3).clamp_min(1)**-.55
    params[:,1]+=torch.linspace(-5,12,batch,device='cuda')
    choices=torch.arange(batch,device='cuda')%3
    mask=torch.ones_like(params)
    mask[(choices!=0)&(torch.arange(batch,device='cuda')%2==0),::2]=0
    return params,choices,mask


def optimize(terms,batch,order,steps):
    setup=geometry(order,terms)
    params,choices,mask=choose_batch(terms,batch)
    rows=torch.arange(batch,device="cuda")
    params.requires_grad_()
    optimizer=torch.optim.Adam([params],lr=.12)
    best=torch.full_like(params[:,0],-float('inf'))
    saved=torch.zeros_like(params)
    for iteration in range(steps):
        optimizer.param_groups[0]["lr"]=.002+.14*(1+math.cos(math.pi*iteration/steps))
        optimizer.zero_grad(set_to_none=True)
        values=responses(params*mask,setup)
        score=values[rows,choices]-(.15-values[:,-1]).relu()
        with torch.no_grad():
            saved=torch.where((score>best)[:,None],params*mask,saved)
            best=torch.maximum(best,score)
        (-score.sum()).backward()
        optimizer.step()
        with torch.no_grad():
            params.clamp_(-35,35)
        if iteration%150==0:
            print(terms,iteration,[float(best[choices==idx].max()) for idx in range(3)],flush=True)
    assert torch.isfinite(saved).all()
    with torch.no_grad():
        larger=responses(saved,geometry(2*order,terms))
        winner=[int((larger[:,idx].masked_fill(choices!=idx,-float('inf'))).argmax()) for idx in range(3)]
        return dict(terms=terms,order=order,steps=steps,coefficients=saved.tolist(),
                    winners=winner,training=responses(saved,setup).tolist(),validation=larger.tolist())


def run(test):
    torch.set_default_dtype(torch.float64)
    assert torch.cuda.is_available()
    output={'device':torch.cuda.get_device_name(),'version':str(torch.__version__),'controls':controls()}
    if test:
        print(output)
        return output
    output['runs']=[optimize(12,60,26,650),optimize(22,60,32,950)]
    return output


def main():
    global torch
    parser=argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true')
    args=parser.parse_args()
    dest=Path(os.environ['COLAB_OUTPUT_DIR'])
    dest.mkdir(parents=True,exist_ok=True)
    start=time.monotonic()
    try:
        import torch
        result=run(args.test)
        result['ok']=True
    except Exception:
        # Return a diagnostic file so that the uploader can stop the lease.
        result={'ok':False,'error':traceback.format_exc()}
        print(result['error'],flush=True)
    result['seconds']=time.monotonic()-start
    (dest/'search.json').write_text(json.dumps(result,allow_nan=False,indent=1)+'\n')
    print('RESULT',result['ok'],result['seconds'],flush=True)


if __name__=='__main__':
    main()
