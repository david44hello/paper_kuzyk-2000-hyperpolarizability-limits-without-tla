#!/usr/bin/env python3
"""Replay the static optical response bounds.
version 2.00 — Check two-sided ground norms on interval inputs and on each exact decimal trial.
"""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path
from types import SimpleNamespace
import argparse
import hashlib
import json
import os

from identity import Table,cell_indices,constant,plus
from even import Enhanced
from verify import decode,positive,validate

BASE=Path(__file__).resolve().parent


def integrity():
    manifest=(BASE/'SHA256SUMS').read_text().splitlines()
    expected={}
    for line in manifest:
        digest,name=line.split('  ',1)
        assert name not in expected
        expected[name]=digest
    actual={str(item.relative_to(BASE)) for item in BASE.rglob('*')
            if item.is_file() and '__pycache__' not in item.parts and item.name!='SHA256SUMS'}
    assert actual==set(expected)
    for name,digest in expected.items():
        assert hashlib.sha256((BASE/name).read_bytes()).hexdigest()==digest,name
    print('Verified',len(expected),'file hashes',flush=True)


def single():
    table=Table(2,1,0,0)
    ordinary=[row[:5] for row in table.gram[:5]]
    first,second=table.moment('g','g',2),table.moment('g','y',1)
    cuts=[first,second,plus(constant(F(1,2)),(-1,first)),plus(constant(F(1,2)),(-1,second))]
    short=SimpleNamespace(blocks=[ordinary,table.gap_block(table.basis[1:5])],
                          goals={'beta':table.goals['beta']},cuts=cuts)
    doc=json.loads((BASE/'beta.json').read_text())
    dual=decode(doc['dual'])
    cap=validate(short,'beta',dual)
    assert cap==F(doc['cap'])==F(271269601583,800000000000)
    assert 27*cap**4 < F(772952,10**6)**4
    print('Single-cell proof verified',cap)
    return short,dual


def cell(path):
    doc=json.loads(path.read_text())
    spec=tuple(doc['box'])
    degree,grid,ii,jj=spec
    assert degree==5 and grid in (16,32,64) and (ii,jj) in cell_indices(grid)
    assert path.stem=='-'.join(map(str,spec))
    table=Enhanced(*spec)
    scores=[]
    for name in ('beta','positive','negative'):
        item=doc['results'][name]
        cap=validate(table,name,decode(item['dual']))
        assert cap==F(item['cap'])
        scores.append(cap)
    return spec,tuple(scores)


def leaves(results):
    kept={}
    for spec,values in results.items():
        degree,grid,ii,jj=spec
        sub=[(degree,grid*2,kk,ll) for kk in (2*ii,2*ii+1) for ll in (2*jj,2*jj+1)
             if ll<=kk and (ll+1)*2*grid>kk**2]
        if not all(item in results for item in sub):
            kept[spec]=values
    return kept


def require_cover(boxes):
    covered=set()
    for _,grid,ii,jj in boxes:
        step=64//grid
        for row in range(ii*step,(ii+1)*step):
            for col in range(jj*step,(jj+1)*step):
                assert (row,col) not in covered
                covered.add((row,col))
    required=set(cell_indices(64))
    assert len(required)==768 and required<=covered
    for ii in range(64):
        for jj in range(ii+1):
            if (jj+1)*64==ii**2:
                assert (ii,jj+1) in covered


def upper(workers):
    files=sorted((BASE/'parity').glob('*.json'))
    if workers==1:
        results=dict(map(cell,files))
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            results=dict(pool.map(cell,files))
    assert len(results)==len(files)==117
    kept=leaves(results)
    assert len(kept)==103
    require_cover(kept)
    caps=[max(column) for column in zip(*kept.values())]
    assert 27*caps[0]**4<F(709247,10**6)**4
    assert caps[1]<F(618096,10**6)
    assert caps[2]<F(150516,10**6)
    print('117 exact certificate sets, 103 leaves, 768 subcells, 2808 positive matrices')
    print('Maximum raw beta, positive gamma and negative gamma magnitude')
    for cap in caps:
        print(cap)
    return kept


def reject(callback):
    try:
        callback()
    except (AssertionError,ArithmeticError):
        return
    raise AssertionError('invalid negative control passed')


def controls(short,dual,kept):
    reject(lambda:positive([[F(1),F(2)],[F(2),F(1)]]))
    reject(lambda:positive([[F(3),F(2)],[F(1),F(3)]]))
    reject(lambda:require_cover(list(kept)[1:]))
    dual[-1][0]+=F(1,10**13)
    reject(lambda:validate(short,'beta',dual))
    dual[-1][0]=F(-1)
    reject(lambda:validate(short,'beta',dual))
    print('Five negative controls passed')


def check_norm_defect():
    """For a free ground mode the normalization defect is the entire error."""
    from flint import arb,fmpq
    from continuum import residuals
    zero=[arb(0),arb(0)]
    for low,high in [('0.994','0.998'),('0.998','1.002'),('1.002','1.006')]:
        trial=[arb(low).union(arb(high)),arb(0)]
        _,errors=residuals([arb(0)],[trial,zero,zero],arb('.5'),arb('1.5'),arb(0),arb(0))
        needed=max(abs(1-F(low)),abs(1-F(high)))
        assert errors[0].upper()>=arb(fmpq(needed.numerator,needed.denominator))
        assert errors[0]<arb('.007')
    print('Norm defects below, across and above one passed')


def check_trial_norm(path):
    from flint import fmpq
    from continuum import inner,read_trial
    source=json.loads(path.read_text(),parse_float=F,parse_int=F)
    ground=source['vectors'][0]
    assert len(ground)==512
    squared=sum(val**2 for val in ground)
    intervals=read_trial(path)[1][0]
    assert inner(intervals,intervals).contains(fmpq(squared.numerator,squared.denominator))


def continuum():
    from flint import arb,ctx
    from continuum import certify,enclose
    ctx.prec=180
    check_norm_defect()
    levels=[arb('.5'),arb(2)]
    low,gap=enclose([arb(0)],levels)
    assert low.contains(levels[0]) and gap.contains(arb('1.5'))
    reject(lambda:enclose([arb(0)],[arb('.8'),arb(2)]))
    print('Free box and incorrect spectrum controls passed')
    for which in ('beta','positive','negative'):
        path=BASE/f'witness-{which}-512.json'
        check_trial_norm(path)
        name,beta,gamma,errors,actual_gap=certify(path)
        print(name,'beta',beta,'gamma',gamma,'gap',actual_gap,flush=True)
        if which=='beta':
            assert beta>arb('0.7088996')
        elif which=='positive':
            assert gamma>arb('0.5996681')
        else:
            assert gamma<arb('-0.14998195')


def main():
    if not __debug__:
        raise SystemExit('Assertions required. Remove -O or PYTHONOPTIMIZE.')
    parser=argparse.ArgumentParser()
    parser.add_argument('--workers',type=int,default=int(os.environ.get('WORKERS','1')))
    parser.add_argument('--rational-only',action='store_true')
    parser.add_argument('--test',action='store_true',help='Run the complete replay, including negative controls')
    args=parser.parse_args()
    assert args.workers>=1
    integrity()
    short,dual=single()
    kept=upper(args.workers)
    controls(short,dual,kept)
    if args.rational_only:
        print('PASS rational portion only. Continuum checks omitted.')
        return
    continuum()
    print('PASS all exact upper certificates and all three interval witnesses')


if __name__=='__main__':
    main()
