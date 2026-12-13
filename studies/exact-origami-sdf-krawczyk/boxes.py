"""Centred rational intervals and a small, parameter-uniform Krawczyk test."""
from dataclasses import dataclass

from exact import Q, require


@dataclass(frozen=True)
class Ball:
    m: Q
    r: Q = Q(0)

    def __post_init__(self):
        require(type(self.m) in (Q, int) and type(self.r) in (Q, int) and self.r >= 0,
                "invalid interval")

    def __add__(self, other):
        if isinstance(other, Ball):
            return Ball(self.m+other.m, self.r+other.r)
        return Ball(self.m+other, self.r)

    __radd__ = __add__

    def __neg__(self):
        return Ball(-self.m, self.r)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, Ball):
            return Ball(self.m*other.m, abs(self.m)*other.r + self.r*abs(other))
        return Ball(self.m*other, self.r*abs(other))

    __rmul__ = __mul__

    def __abs__(self):
        return abs(self.m) + self.r

    def ends(self):
        return self.m-self.r, self.m+self.r


def inverse(matrix):
    n = len(matrix)
    rows = [list(row) + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        k = max(range(j, n), key=lambda i: abs(rows[i][j]))
        rows[j], rows[k] = rows[k], rows[j]
        pivot = rows[j][j]
        require(pivot != 0, "singular centre")
        rows[j] = [Q(x, pivot) for x in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [x-rows[i][j]*y for x, y in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def krawczyk(box, residual, jac):
    """Bound the fixed point map in the sup norm weighted by box radii."""
    n = len(box)
    y = inverse([[x.m if isinstance(x, Ball) else x for x in row] for row in jac])
    for i in range(n):
        image = abs(sum(y[i][k]*residual[k] for k in range(n)))
        for j in range(n):
            entry = int(i == j) - sum(y[i][k]*jac[k][j] for k in range(n))
            image += abs(entry)*box[j].r
        require(image < box[i].r, "noncontractive Krawczyk image")
