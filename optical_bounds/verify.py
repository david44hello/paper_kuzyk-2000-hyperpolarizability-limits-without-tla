#!/usr/bin/env python3
"""pure Python upper bound verifier
version 0.10 — Exact identity recombination and strict positive definiteness by fraction-free pivots.
"""
from fractions import Fraction as F
from math import lcm


def positive(matrix):
    size=len(matrix)
    divisor=lcm(*(val.denominator for row in matrix for val in row))
    rows=[[int(val*divisor) for val in row] for row in matrix]
    assert all(rows[ii][jj]==rows[jj][ii] for ii in range(size) for jj in range(ii))
    prior=1
    for kk in range(size):
        pivot=rows[kk][kk]
        if pivot<=0:
            raise ArithmeticError(f"nonpositive leading minor {kk}")
        for ii in range(kk+1,size):
            for jj in range(ii,size):
                diff=pivot*rows[ii][jj]-rows[kk][ii]*rows[kk][jj]
                rows[ii][jj],rem=divmod(diff,prior)
                assert rem==0
        prior=pivot


def total(table,goal,dual):
    terms=table.goals[goal].copy()
    for matrix,weight in zip(table.blocks,dual[:-1],strict=True):
        for row,vals in zip(matrix,weight,strict=True):
            for entry,multiplier in zip(row,vals,strict=True):
                for label,coeff in entry.items():
                    terms[label]=terms.get(label,0)+coeff*multiplier
    for cut,weight in zip(table.cuts,dual[-1],strict=True):
        for label,coeff in cut.items():
            terms[label]=terms.get(label,0)+coeff*weight
    return terms


def validate(table,goal,dual):
    for idx,matrix in enumerate(dual[:-1]):
        try:
            positive(matrix)
        except ArithmeticError as error:
            raise ArithmeticError(f"block {idx}, {error}") from error
    assert min(dual[-1])>=0
    result=total(table,goal,dual)
    cap=result.pop('one',F(0))
    assert all(val==0 for val in result.values())
    return cap


def decode(weights):
    return [[[F(val) for val in row] for row in matrix] for matrix in weights[:-1]]+[
            [F(val) for val in weights[-1]]]


