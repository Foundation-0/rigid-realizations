#!/usr/bin/env python3
"""Optional comparison with the two pinned Besevic G1664 data files.

This translator only accepts the specified upstream file digests. The
dossier's mathematical lower bound does not depend on these inputs.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

COUNT = {
    'a09337040d5c87ffd701b6773b9161c9e0e26e37718b92cdc53865935acbbe0d': 390,
    'f8f189af7e885521f34a913bdc0b7ad4873f18a3e8ed8f5d8c9737135b4a5a05': 396,
}


def compare(path):
    raw = Path(path).read_bytes()
    n = COUNT.get(hashlib.sha256(raw).hexdigest())
    if not n:
        sys.exit('unknown source checksum')
    d = json.loads(raw)
    base = d['base_pts']
    if not (len(base) == 4 and base[0] == [0,0,0] and base[1][1:] == [0,0]
            and base[2][2] == 0 and all(base[i+1][i] > 0 for i in range(3))):
        sys.exit('bad support')
    for (i, j), q in zip(d['edges'][:6], d['l2'][:6]):
        if sum((x-y)**2 for x, y in zip(base[i], base[j])) != q:
            sys.exit('bad tetrahedron bar')
    cert = dict(anchors=base, free=6, count=n, scale=d['BC'], inverse=d['BA'],
                radius=d['BR'], edges=d['edges'][6:], squared=d['l2'][6:],
                centers=[c['c'] for c in d['certs']],
                preconditioners=[c['A'] for c in d['certs']])
    with TemporaryDirectory() as folder:
        file = Path(folder)/'converted.json'
        file.write_text(json.dumps(cert))
        subprocess.run([sys.executable, '-I', '-B', Path(__file__).with_name('check.py'),
                        file, '--expect', str(n)], check=True)
    print('PASS with reflected support, direct lower bound', 2*n, flush=True)


if __name__ == '__main__':
    if len(sys.argv) < 2:
        sys.exit('usage: python3 compare.py witness_g1664_396.json [witness_g1664_390.json]')
    for path in sys.argv[1:]:
        compare(path)
