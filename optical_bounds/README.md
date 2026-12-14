# Static optical response bounds
## version 2.00 — The continuum check encloses the ground norm on both sides before taking its distance from one.

The ground norm can be above or below one. An upper estimate alone can underestimate the error when the norm is below one. This release computes the square root of the interval inner product of the ground trial with itself. The rational certificates, three trial files and reported bounds are unchanged.

### Replay

Use Python 3.11 or newer and python-flint 0.9.0. Only the continuum part needs python-flint. A full check with four processes can be run inside this directory with

```sh
python3 -m pip install python-flint==0.9.0
python3 -B verify_all.py --workers 4
```

Install dependencies in an environment outside the extracted directory. Keep assertions enabled. The default is one worker. The verifier makes no network calls, requires no optimization software or GPU and leaves the proof data unchanged. To check only the rational portion with the Python standard library run

```sh
python3 -B verify_all.py --rational-only
```

### What the checks establish

1. File integrity is checked against SHA256SUMS. The archive does not authenticate its own origin.
2. The optional short analytical bound is checked by one rational trace identity in beta.json. Its five vectors are g, Xg, X²g, y and Xy. The gap block uses the last four. Both nonzero means m,t lie in [0,1/2]. The scalar inequalities are m, t, 1/2−m and 1/2−t. The raw objective is the first intrinsic coefficient divided by 3^(3/4).
3. The 117 records in parity/ supply 103 disjoint leaves after subdivided parents are removed. Every parent is also checked, but only leaves determine the final bounds. Projection onto the 64-grid checks coverage including the parabolic boundary. The eight ordered positive blocks, coefficient maps and scalar cuts are given in identity.py and even.py. verify.py implements exact coefficient cancellation and strict matrix positivity. It clears denominators before fraction-free elimination, equivalent to testing the signs of the pivots in an LDL transpose factorization. Five negative controls check rejection of an indefinite matrix, asymmetry, a missing leaf, an altered multiplier and a negative multiplier.
4. The raw first response upper bound is compared after taking fourth powers. In intrinsic units the results are |beta| < 0.709247 and −0.150516 < gamma < 0.618096.
5. For three distinct 22-term cosine potentials on (0,pi) with Dirichlet endpoints, continuum.py bounds the first two energies by band inertia and a high-mode Schur bound. It checks trial vectors against the infinite-dimensional equations, including their omitted-mode tails and the dipole-center correction. Trial data are interpreted as exact decimal numbers and evaluated with outward-rounded Arb arithmetic at 180 bits. The three tests certify respectively beta > 0.7088996, gamma > 0.5996681 and gamma < −0.14998195. The verifier also checks an empty box and rejects an incorrect eigenvalue.
6. For a free ground mode with zero eigenvalue residual, three interval trials test the norm error below, across and above one. For example, a norm in [0.994, 0.998] needs an upper error of at least 0.006. Each archived trial's squared norm is also computed from the exact decimal coefficients as a rational number and checked against the interval inner product.

### Interpretation of records

A parity file has a box [degree,G,i,j] and results keyed by beta, positive and negative. The cell spans [i/(2G),(i+1)/(2G)] and [j/(2G),(j+1)/(2G)]. Each result contains a cap, an ordered list of rational dual matrices followed by four scalar multipliers, and a search margin ignored by verification. All matrix entries are in the physical unscaled basis. The last objective maximizes the negative of gamma. There is no assumption that every value between the bounds is realized.

Each witness file contains the cosine coefficients in order starting at one, two proposed energy centers, an estimated dipole center relative to pi/2, a trial scalar overlap, and three real sine vectors in the orthonormal basis sqrt(2/pi) sin(jx), j=1,...,512. The kinetic diagonal is j²/2. The archived vectors serve as arbitrary trials. Their validity is checked from scratch.

### Optional search history

generation/ contains the numerical search script, its original candidate table and the script used to obtain the finite sine trial vectors. The discovery step used GPU double precision, a CUDA build of PyTorch and random seeds specified in the source. The trial generator uses NumPy and SciPy. These programs are unnecessary for replay. Discovery output can vary across platforms. To experiment, work in a separate copy of generation/ and run

```sh
COLAB_OUTPUT_DIR=trial python3 dipole_search.py
WORKERS=1 python3 seed.py --sizes 512
```

The first command produces trial/search.json. The second reads the archived search.json. The rigorous certificates do not depend on the search history or a claim of global numerical optimality.
