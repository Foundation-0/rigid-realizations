"""Small univariate certificate kernel. Coefficients run from constant up."""
from fractions import Fraction as Q
from math import comb, gcd, lcm
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def evaluate(p, x):
    value = Q(0)
    for a in reversed(p):
        value = value*x + a
    return value


def derivative(p):
    return [i*p[i] for i in range(1, len(p))]


def remainder(p, q):
    p = list(p)
    while len(p) >= len(q):
        k = len(p) - len(q)
        factor = Q(p[-1], q[-1])
        for i, a in enumerate(q):
            p[k+i] -= a*factor
        p = trim(p)
    return p


def sturm(poly):
    poly = list(poly)
    require(all(type(x) in (int, Q) for x in poly), "non-rational coefficient")
    p = trim(poly)
    require(p, "zero polynomial")
    chain = [p]
    q = derivative(p)
    while q:
        chain.append(q)
        p, q = q, [-x for x in remainder(p, q)]
    return chain


def changes(values):
    signs = [x > 0 for x in values if x]
    return sum(x != y for x, y in zip(signs, signs[1:]))


def variations(chain, x):
    return changes(evaluate(p, x) for p in chain)


def count(poly):
    """Sturm variations at negative and positive infinity, counting each root once."""
    chain = sturm(poly)
    return changes(p[-1]*(-1)**(len(p)-1) for p in chain) - changes(p[-1] for p in chain)


def isolate(poly, bits=20):
    """Enclose every distinct real root, avoiding even rational split points."""
    seq = sturm(poly)
    p = seq[0]
    bound = 2 + int(max((abs(Q(x, p[-1])) for x in p[:-1]), default=0))
    stack = [(Q(-bound), Q(bound))]
    boxes = []
    while stack:
        a, b = stack.pop()
        n = variations(seq, a) - variations(seq, b)
        if not n:
            continue
        if n == 1 and (b - a)*2**bits <= 1:
            boxes.append((a, b))
            continue
        mid = (a + b)/2
        while not evaluate(p, mid):
            mid = (mid + b)/2
        stack.extend(((mid, b), (a, mid)))
    require(len(boxes) == count(p), "incomplete isolation")
    return boxes


def primitive(p):
    scale = lcm(*(x.denominator for x in p))
    values = [int(x*scale) for x in p]
    content = gcd(*values)
    require(content, "identically zero")
    return [x//content for x in values]


def local(poly, m, r):
    return primitive([sum(a*comb(i, k)*m**(i-k)*r**k for i, a in enumerate(poly) if i >= k)
                      for k in range(len(poly))])


records = {}


def certify(name, poly, lo, hi):
    """Certify in original coordinates, then export x = m + r*u for C."""
    require(re.fullmatch('[a-z0-9_-]{1,63}', name) and name not in records, "bad label")
    require(all(type(x) in (int, Q) for x in (lo, hi)) and lo < hi, "bad interval")
    chain = sturm(poly)
    p = chain[0]
    require(2 <= len(p) <= 5, "unsupported degree")
    m, r = Q(lo+hi, 2), Q(hi-lo, 2)
    a = local(p, m, r)
    require(max(abs(x).bit_length() for x in a) <= 450, "C coefficient limit")
    # Recompute endpoint variations in the original variable.
    left, right = variations(chain, lo), variations(chain, hi)
    require(evaluate(p, lo)*evaluate(p, hi) < 0 and left-right == 1, name + " Sturm")
    # Enclose F'(X)-F'(m) by the absolute Taylor tail of F' on X.
    tail = sum(abs(evaluate(derivative_n, m))*r**(j-1) / factorial
               for j, factorial, derivative_n in higher_terms(p))
    slope = evaluate(derivative(p), m)
    require(abs(evaluate(p, m)) + r*tail < r*abs(slope), name + " Krawczyk")
    records[name] = (primitive(p), (lo, hi), a, left, right, 1 if slope > 0 else -1)


def higher_terms(p):
    """Derivatives of order j >= 2 with divisor (j-1)!."""
    d = derivative(p)
    factorial = 1
    for j in range(2, len(p)):
        d = derivative(d)
        factorial *= j-1
        yield j, factorial, d


totals = {}


def census(name, poly, expected):
    require(name not in totals and count(poly) == expected, name+" whole-line count")
    totals[name] = (primitive(poly), expected)
