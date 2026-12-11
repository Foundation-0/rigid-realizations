#!/usr/bin/env python3
"""Run the dossier checks from any directory with Python 3.10 or newer.

Check declared geometry, not just root counts of a file-specified system.
This harness calls the generators and verifiers in separate isolated processes.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
CERTS = ROOT/'certs'


def require(ok, why):
    if not ok:
        raise ValueError(why)


def run(*args, fail=None, quiet=False):
    result = subprocess.run([sys.executable, '-I', '-B', *args], cwd=ROOT,
                            capture_output=True, text=True)
    if fail is not None:
        require(result.returncode == 1 and fail in result.stderr,
                f'wrong failure for {args}, got {result}')
        print('PASS expected rejection', result.stderr.strip())
    else:
        require(result.returncode == 0, str(result))
        if not quiet:
            print(result.stdout.rstrip())
    return result.stdout


def mapping(edges, lengths):
    table = {}
    for (i, j), value in zip(edges, lengths, strict=True):
        key = tuple(sorted((i, j)))
        require(key not in table and i != j and value > 0, 'invalid bar')
        table[key] = value
    return table


def dist2(x, y):
    return sum((a-b)**2 for a, b in zip(x, y))


def caps():
    maxima = []
    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        scores = Counter(tuple(h.count(i) for i in range(n)) for h in product(*edges))
        maxima.append(max(scores.values())*2**n)
    require(maxima == [2, 4, 16, 64] and scores[1, 1, 2, 2] == 4, 'bad orientation count')
    require(64**3 > 396**2, 'exponent comparison')
    print('PASS tournament caps', maxima)


def check_moderate():
    for sign, name in [(1, 'plus'), (-1, 'minus')]:
        path = CERTS/(name+'.json')
        d = json.loads(path.read_text())
        require(d['anchors'] == [[0,0,0], [0,0,4000], [0,400000,0],
                                 [8000*sign,0,6000*sign], [-126000,200000,168000]],
                'wrong support')
        bars = {(0,5): 4, (0,6): 4, (1,5): 16000004, (2,6): 160000000004,
                (3,7): 104000000, (4,8): 84104000000, (5,6): 8, (7,8): 8000000}
        bars.update({(i,j): 4000002 for i in (5,6) for j in (7,8)})
        require(mapping(d['edges'], d['squared']) == bars, 'wrong moderate block')
        run('check.py', path, '--expect', '64')
    path = CERTS/'g160.json'
    d = json.loads(path.read_text())
    edges = '12 13 23 14 15 16 26 27 28 34 37 45 47 56 57 58 68 78'.split()
    vals = [120,87,87,386,260,118,57,614,55,375,610,427,717,265,651,260,27,610]
    target = mapping([(int(e[0])-1, int(e[1])-1) for e in edges], vals)
    pos = d['anchors']
    bars = mapping(d['edges'], d['squared'])
    require(len(pos) == 3, 'wrong G160 pins')
    bars.update({(i,j): dist2(pos[i], pos[j]) for i,j in combinations(range(3), 2)})
    require(bars == {e: (29*v)**2 for e,v in target.items()}, 'wrong G160 bars')
    run('check.py', path, '--expect', '144')
    return target


def examples(seed):
    for k, j, r in [(0,0,0), (1,0,0), (2,1,0), (3,2,1), (8,3,3)]:
        doc = json.loads(run('family.py', str(k), '--seeds', str(j), '--extra', str(r),
                             quiet=True))
        n = 5+4*k+5*j+r
        bars = mapping(doc['edges'], map(F, doc['lengths']))
        require(doc['n'] == n and len(bars) == 3*n-6, 'wrong size')
        require(doc['pinned'] == [0,2,4] and doc['lower_bound_SE3'] == 4*64**k*144**j*2**r,
                'wrong pin or claim')
        g = F(1, 10**(42+36*k))

        def rounded(i, l, target):
            length = bars.pop(tuple(sorted((i, l))))
            require(length % g == 0 and length**2 <= target < (length+g)**2,
                    'rounded length outside bracket')

        for (i,l), t in zip([(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(2,3),(2,4),(3,4)],
                            [4,40000,25,21025,40004,20693,40025,21025,21050], strict=True):
            rounded(i, l, t)
        for i in range(k):
            a = 5+4*i
            z = F(1, 10**(36*(k-i)))
            for offset in range(2):
                rounded(a+offset, a-4 if i else 0, z)
                rounded(a+offset, 1+offset, (4 if offset == 0 else 40000)+z)
                rounded(a+2+offset, 3+offset, 26 if offset == 0 else 21026)
            for u, v in combinations(range(4), 2):
                t = 2*z if v == 1 else (2 if u == 2 else 1+z/2)
                rounded(a+u, a+v, t)
        start = 5+4*k
        for i in range(j):
            remap = [2,0,4,*range(start, start+5)]
            for (a,b), length in seed.items():
                if b >= 3:
                    edge = tuple(sorted([remap[a], remap[b]]))
                    require(bars.pop(edge) == F(length*5, 3), 'wrong seed scale')
            start += 5
        for v in range(start, n):
            for u in [0,2,4]:
                require(bars.pop((u,v)) == 200, 'wrong padding')
        require(not bars, 'unaccounted bar')
        print(f'PASS rational graph k={k} j={j} r={r} n={n} direct >= {doc["lower_bound_SE3"]}')


def archive():
    for file, count in [('64.json', 64), ('408.json', 408)]:
        doc = json.loads((ROOT/file).read_text())
        a, b, c, *rest = doc['anchors']
        for p in rest:
            u, v, w = [[x-y for x,y in zip(q, p)] for q in [a,b,c]]
            det = sum(u[i]*(v[i-2]*w[i-1]-w[i-2]*v[i-1]) for i in range(3))
            require(det != 0, 'flat auxiliary support')
        run('check.py', file, '--expect', str(count))


def main():
    caps()
    run('check_baseline.py')
    for mode, msg in [('duplicate','overlapping'), ('singular','contract'),
                      ('length','edge lengths'), ('pin','misses sqrt'), ('stress','equilibrium')]:
        run('check_baseline.py', '--corrupt', mode, fail=msg)
    run('check.py', '--self-test')
    run('check_chain.py')
    run('check_chain.py', '--excess-scale', fail='no uniform contraction')
    examples(check_moderate())
    archive()
    with TemporaryDirectory() as tmp:
        run('generate.py', tmp, quiet=True)
        for path in sorted(CERTS.iterdir()):
            require(path.read_bytes() == (Path(tmp)/path.name).read_bytes(),
                    f'regeneration mismatch {path.name}')
        print('PASS byte-identical regeneration of all five main certificate files')
        d = json.loads((CERTS/'plus.json').read_text())
        d['squared'][0] += 1
        bad = Path(tmp)/'bad.json'
        bad.write_text(json.dumps(d))
        run('check.py', bad, '--expect', '64', fail='contraction failed')
    print('PASS complete dossier')


if __name__ == '__main__':
    main()
