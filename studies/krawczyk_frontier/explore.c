/* C11 numerical search only. No residual or deduplication threshold is a proof. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { DIM = 21, CAP = 1280 };
typedef struct {
    double x, y, z;
} Vec;
typedef struct {
    Vec p[11];
} Shape;
typedef struct {
    int a, b;
    double length;
} Edge;
typedef struct {
    Edge e[DIM];
    int m;
} System;
typedef struct {
    Shape s[CAP];
    int n;
} Pool;
static unsigned long attempts;
static const Vec base[] = {{0, 0, 0}, {0, 0, 0}, {1.2, 0, 0}, {.6, .63, 0}};

static Vec add(Vec a, Vec b) {
    return (Vec){a.x + b.x, a.y + b.y, a.z + b.z};
}
static Vec sub(Vec a, Vec b) {
    return (Vec){a.x - b.x, a.y - b.y, a.z - b.z};
}
static Vec mul(Vec a, double k) {
    return (Vec){a.x * k, a.y * k, a.z * k};
}
static double dot(Vec a, Vec b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}
static Vec cross(Vec a, Vec b) {
    return (Vec){a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x};
}
static Vec unit(Vec a) {
    return mul(a, 1 / sqrt(dot(a, a)));
}

static int spheres(Vec *out, Vec a, Vec b, Vec c, double r, double s, double t, int flip) {
    Vec u = sub(b, a), v = sub(c, a), e = unit(u);
    double d = dot(e, u), p = dot(e, v);
    Vec f = unit(sub(v, mul(e, p)));
    double x = (r * r + d * d - s * s) / (2 * d),
           y = (r * r + dot(v, v) - t * t - 2 * p * x) / (2 * dot(f, v));
    double h = r * r - x * x - y * y;
    if (!(h > 0)) return 0;
    *out = add(add(a, mul(e, x)), add(mul(f, y), mul(cross(e, f), flip ? -sqrt(h) : sqrt(h))));
    return 1;
}

/* Solve J dx = -F with partial pivoting. The first three vertices stay fixed. */
static double step(const System *g, Shape *x) {
    const int m = g->m;
    double a[DIM][DIM + 1] = {{0}}, dx[DIM];
    for (int i = 0; i < m; i++) {
        Edge e = g->e[i];
        Vec v = sub(x->p[e.a], x->p[e.b]);
        int j = 3 * (e.a - 4), k = 3 * (e.b - 4);
        if (j >= 0) {
            a[i][j] = v.x;
            a[i][j + 1] = v.y;
            a[i][j + 2] = v.z;
        }
        a[i][k] = -v.x;
        a[i][k + 1] = -v.y;
        a[i][k + 2] = -v.z;
        a[i][m] = (e.length * e.length - dot(v, v)) / 2;
    }
    for (int j = 0; j < m; j++) {
        int p = j;
        for (int i = j + 1; i < m; i++)
            if (fabs(a[i][j]) > fabs(a[p][j])) p = i;
        if (!(fabs(a[p][j]) > 1e-16)) return INFINITY;
        if (p != j)
            for (int k = j; k <= m; k++) {
                double tmp = a[p][k];
                a[p][k] = a[j][k];
                a[j][k] = tmp;
            }
        for (int i = j + 1; i < m; i++) {
            if (!a[i][j]) continue;
            double r = a[i][j] / a[j][j];
            for (int k = j + 1; k <= m; k++)
                a[i][k] -= r * a[j][k];
        }
    }
    double sum = 0;
    for (int j = m - 1; j >= 0; j--) {
        double z = a[j][m];
        for (int k = j + 1; k < m; k++)
            z -= a[j][k] * dx[k];
        dx[j] = z / a[j][j];
        sum += dx[j] * dx[j];
    }
    for (int j = 0; j < m; j += 3) {
        int i = 4 + j / 3;
        x->p[i] = add(x->p[i], (Vec){dx[j], dx[j + 1], dx[j + 2]});
    }
    return sum;
}

static void attempt(Pool *pool, const System *g, Shape x) {
    attempts++;
    for (int k = 0; k < 25; k++) {
        double q = step(g, &x);
        if (!(q < 100)) return;
        if (q > 1e-19) continue;
        int n = 3 + g->m / 3;
        if (x.p[7].z < 0)
            for (int i = 4; i <= n; i++)
                x.p[i].z *= -1;
        for (int j = 0; j < pool->n; j++) {
            int i = 4;
            for (; i <= n; i++) {
                Vec v = sub(x.p[i], pool->s[j].p[i]);
                if (dot(v, v) > 1e-16) break;
            }
            if (i > n) return;
        }
        if (pool->n == CAP) exit(EXIT_FAILURE);
        pool->s[pool->n++] = x;
        return;
    }
}

static System core(double r) {
    return (System){{{1, 4, 3.86},
                     {1, 5, r},
                     {1, 6, 1.18},
                     {2, 6, .57},
                     {2, 7, 6.14},
                     {2, 8, .55},
                     {3, 4, 3.75},
                     {3, 7, 6.1},
                     {4, 5, 4.27},
                     {4, 7, 7.17},
                     {5, 6, 2.65},
                     {5, 7, 6.51},
                     {5, 8, 2.6},
                     {6, 8, .27},
                     {7, 8, 6.1}},
                    15};
}

/* Open 58. Scan the 7-circle and choose both sides at each trilateration. */
static void scan(Pool *pool, const System *g) {
    Shape x = {0};
    Vec *p = x.p;
    for (int i = 1; i <= 3; i++)
        p[i] = base[i];
    double y = (6.14 * 6.14 + .87 * .87 - 6.1 * 6.1) / 1.74, rho = sqrt(6.14 * 6.14 - y * y);
    Vec centre = add(p[2], mul(unit(sub(p[3], p[2])), y));
    for (int i = 0; i <= 1024; i++) {
        double t = i * acos(-1.) / 1024;
        p[7] = add(centre, (Vec){rho * cos(t) * 21 / 29, rho * cos(t) * 20 / 29, rho * sin(t)});
        for (int b = 0; b < 16; b++) {
            if (!spheres(p + 4, p[1], p[3], p[7], 3.86, 3.75, 7.17, b & 1) ||
                !spheres(p + 5, p[1], p[4], p[7], g->e[1].length, 4.27, 6.51, b & 2) ||
                !spheres(p + 6, p[1], p[2], p[5], 1.18, .57, 2.65, b & 4) ||
                !spheres(p + 8, p[2], p[6], p[7], .55, .27, 6.1, b & 8))
                continue;
            Vec v = sub(p[5], p[8]);
            if (fabs(dot(v, v) - 2.6 * 2.6) < .65) attempt(pool, g, x);
        }
    }
}

static void emit(const Pool *pool, const System *g) {
    printf("%d %d\n", 3 + g->m / 3, pool->n);
    for (int i = 0; i < g->m; i++)
        printf("%d %d %.12g\n", g->e[i].a, g->e[i].b, g->e[i].length);
    for (int k = 0; k < pool->n; k++) {
        for (int i = 4; i <= 3 + g->m / 3; i++) {
            Vec p = pool->s[k].p[i];
            printf("%.17g %.17g %.17g ", p.x, p.y, p.z);
        }
        puts("");
    }
}

/* The two split graphs have the same pinned triangle. The three bar
   lengths inside it are implicit. Shifts are trial changes of lengths. */
static System nine_bars(double shift) {
    return (System){{{1, 4, 3.86012263},
                     {1, 5, 2.59571939},
                     {1, 6, 1.17992301},
                     {2, 6, .57003132},
                     {2, 8, .55000129},
                     {3, 4, 3.74964197},
                     {3, 7, 6.09989469},
                     {4, 5, 4.27029755},
                     {4, 7, 7.16928424},
                     {5, 6, 2.65116041},
                     {5, 7, 6.51058712},
                     {5, 8, 2.60091027},
                     {6, 8, .26996865},
                     {7, 8, 6.09978482},
                     {2, 9, .00256987 + shift},
                     {7, 9, 6.13937728},
                     {3, 9, .86999995},
                     {8, 9, .54999923}},
                    18};
}

/* Replace 27 by a new vertex next to 2. A predictor step in the old
   length 27 moves the seed along the mechanism left after deleting it.
   Start on both sides of the plane 238 and solve the full new system. */
static void single_split(Pool *out, const Pool *in, System g, const System *next) {
    for (int k = -12; k <= 12; k++) {
        g.e[4].length = 6.14 + .00032 * k;
        for (int i = 0; i < in->n; i++) {
            Shape x = in->s[i];
            if (!(step(&g, &x) < 25)) continue;
            Vec a = x.p[2];
            Vec axis = unit(cross(sub(x.p[3], a), sub(x.p[8], a)));
            for (int sign = -1; sign <= 1; sign += 2) {
                x.p[9] = add(a, mul(axis, sign * next->e[14].length));
                attempt(out, next, x);
            }
        }
    }
}

static System ten_bars(double h, double r, double c) {
    System g = core(2.598);
    /* Delete 57 and 58. Add two vertices sharing the small triangle. */
    g.e[11] = g.e[13];
    g.e[12] = g.e[14];
    g.m = 13;
    const Edge added[] = {{5, 9, h},      {7, 9, 6.51}, {4, 9, 4.27},  {8, 9, 2.6},
                          {5, 10, r * h}, {8, 10, 2.6}, {6, 10, 2.65}, {9, 10, c * h}};
    for (int i = 0; i < 8; i++)
        g.e[g.m++] = added[i];
    return g;
}

/* Collapse 5,9,10 onto vertex 5. In the limit write p9=p5+h*u and
   p10=p5+h*r*w for unit u,w. Then u is perpendicular to 54, w to
   56, and u-r*w is perpendicular to 58. Sample the common projection
   onto 58, retaining both signs on each circle. */
static void triangle(Pool *out, const Pool *in, const System *g) {
    double h = g->e[13].length, r = g->e[17].length / h;
    for (int i = 0; i < in->n; i++) {
        Shape x = in->s[i];
        Vec o = x.p[5], a = unit(sub(x.p[4], o)), b = unit(sub(x.p[6], o)),
            z = unit(sub(x.p[8], o));
        Vec e = unit(sub(z, mul(a, dot(z, a)))), f = cross(a, e);
        Vec k = unit(sub(z, mul(b, dot(z, b)))), l = cross(b, k);
        double A = dot(e, z), B = r * dot(k, z);
        for (int j = -63; j <= 63; j++) {
            double t = fmin(A, B) * j / 64, u = t / A, w = t / B;
            for (int s = -1; s <= 1; s += 2)
                for (int q = -1; q <= 1; q += 2) {
                    x.p[9] = add(o, mul(add(mul(e, u), mul(f, s * sqrt(1 - u * u))), h));
                    x.p[10] = add(o, mul(add(mul(k, w), mul(l, q * sqrt(1 - w * w))), h * r));
                    attempt(out, g, x);
                }
        }
    }
}

/* Compare nearby rational lengths by the number of distinct numerical
   candidates. Always send the selected parameters and centres to stdout. */
static void explore(int sweep) {
    static Pool eight, starts, trial, winner;
    System g = core(2.598);
    scan(&eight, &g);
    emit(&eight, &g);
    System predictor = core(2.597);
    scan(&starts, &predictor);
    System best = nine_bars(0);
    for (int i = 0; i <= (sweep ? 12 : 0); i++) {
        int offset = (i % 2 ? -1 : 1) * ((i + 1) / 2);
        System f = nine_bars(offset * .000015);
        trial.n = 0;
        single_split(&trial, &starts, predictor, &f);
        if (sweep)
            fprintf(stderr, "G640 length29=%.9g candidates=%d\n", f.e[14].length, 2 * trial.n);
        if (trial.n > winner.n) {
            winner = trial;
            best = f;
        }
    }
    emit(&winner, &best);
    winner.n = 0;
    for (int j = 0; j <= (sweep ? 8 : 0); j++) {
        double r = 9.904 + (j % 3 - 1) * .002, c = 9.846 + (j / 3 - 1) * .002;
        if (!sweep) {
            r = 9.904;
            c = 9.846;
        }
        System f = ten_bars(.00005, r, c);
        trial.n = 0;
        triangle(&trial, &eight, &f);
        if (sweep) fprintf(stderr, "G2560 r=%.5g c=%.5g candidates=%d\n", r, c, 2 * trial.n);
        if (trial.n > winner.n) {
            winner = trial;
            best = f;
        }
    }
    emit(&winner, &best);
}

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--sweep"))) {
        fputs("usage: explore [--sweep]\n", stderr);
        return EXIT_FAILURE;
    }
    explore(argc == 2);
    fprintf(stderr, "%lu starts, %.4f CPU s\n", attempts, (double)clock() / CLOCKS_PER_SEC);
    return fflush(stdout) == 0 && !ferror(stdout) ? EXIT_SUCCESS : EXIT_FAILURE;
}
