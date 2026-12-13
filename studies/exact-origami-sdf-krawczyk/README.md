# Which fold or contact did Newton find?

**Claimed, pending independent review.** A crease can acquire the wrong
mountain–valley sign with a computed residual of zero. In a contact search
even a Newton step strictly inside the bracket can throw away its only
root. Both decisions depend on the sign of a small difference.

The examples below use rational inputs. The [origami derivation](ORIGAMI.md)
explains which modes are counted and the [contact derivation](CONTACT.md)
gives the physical sign, unit normal and gap for each pair.

| Question | Result on these inputs |
|---|---|
| How many configurations can the six rays have at the same drives? | Four. Two have the same six signs. At zero drive there are two nonflat solutions in addition to the flat crossing. |
| What survives splitting the vertex? | Each of the two four-crease vertices admits two modes. All four combinations pass local crimping at both ends of the seam. Just one passes on the recombined fan. |
| Do four passing tolerance corners suffice? | The centre locks at drive 56/33. A second interior point has no real configuration there. |
| Can a bracket with correct endpoint signs lose a root? | At the quartic trial point the exact residual is positive and the binary64 residual is negative. The retained interval contains zero roots. |
| Can grazing and separation look identical? | A transverse sweep has two, one or zero distinct contacts. All three rounded heights agree. |

These are spherical linkage configurations and fixed-orientation signed
distance calculations. A loop can close while panels intersect. The counts
say nothing about global layering, material thickness, arbitrary six-crease
vertices or the extremal graph counts in [NOTE.md](../../NOTE.md). The
examples were constructed here. No simulation or upstream solver was run.

## Reproduce

From the repository root, on Linux with Python 3.10+, GCC, its address and
undefined behaviour sanitizers, and binary64 arithmetic in round-to-nearest
mode, run

```sh
sh studies/exact-origami-sdf-krawczyk/check.sh
```

To keep all the rational boxes and examine a particular case, run

```sh
cd studies/exact-origami-sdf-krawczyk
out=$(mktemp -d)
python3 -I -B proof.py "$out" > "$out/roots"
cmp roots.txt "$out/roots"
cat "$out/counts" "$out/boxes.json"
python3 -I -B traps.py
```

[roots.txt](roots.txt) gives the name, open left and right endpoints,
then integer coefficients in ascending order. Each row is one inclusion
test. Several rows describe the same polynomial. The 51 rows include
slope charts, both sides of each support equation and deflated equations.
The 27 whole-line counts include empty and multiple-root cases.

## Where the checks meet

1. [proof.py](proof.py) reconstructs the polynomials and [exact.py](exact.py)
   counts distinct real roots by Sturm variations. It bisects away from
   zeros for the linkage and verifies the proposed contact brackets. On
   each bracket the derivative at the centre supplies the inverse used by
   Krawczyk. [boxes.py](boxes.py) also checks the three-component loop
   and the augmented two-component fold system.
2. For a bracket with centre $m$ and radius $r$, write $p(m+ru)=\sum a_i u^i$
   and clear denominators by a positive factor. [controls.py](controls.py)
   checks that change of variable at degree plus one points.
   [replay.c](replay.c) computes signed pseudo-remainders over integers,
   counts roots on the whole line or on $(-1,1)$ and, in the latter case,
   requires $|a_0|+\sum_{i\ge2} i|a_i| < |a_1|$. This bounds both the
   displacement at zero and the derivative of $u-p(m+ru)/(r p'(m))$.
   Python checks the same inequality with derivatives in the original
   coordinate. The C reader accepts degrees 1 through 4 and coefficients
   of at most 450 bits. Overflow aborts the check.
3. The [separate sweep](SWEEP.md) uses four integer Newton starts at each
   of 256 signed drives and geometries. Its independent oracle uses
   Rodrigues rotations and rational bisection. The floating-point
   diagnostics in [traps.py](traps.py) and [traps.c](traps.c) run in
   separate processes. They supply no inputs to the proof.
4. The script compares files byte for byte across isolated Python,
   optimised Python and warnings-as-errors Python, then compares both
   strict C11 builds against the oracle. Negative controls include
   a boundary root, a singular Jacobian and non-strict contraction.
   Both builds also check all 240 nonconstant polynomials of degrees
   one through four with coefficients in $\{-1,0,1\}$.

Each timing uses one CPU thread. A sweep solve finds and encloses **both**
roots for one drive. A contact solve rechecks **one** of the seven
normalised contact brackets, including its Sturm chain. The script requires
100,000 solves/s for each repeated workload in each build. It excludes
input parsing, output, geometric reduction, multivariate verification
and compilation. Machine speed can affect this check.

The independent implementations can still share an error in the geometric
model, the choice of constraints or the interpretation of a sign.
The contact verifier receives its polynomial from Python. The replay
comparisons alone cannot establish that a polynomial measures the
intended contact or that a fold is physically accessible.
