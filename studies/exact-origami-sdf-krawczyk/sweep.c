/* Exact degree-four closure. Coordinates x = GRID * c / b, b = n / DRIVE. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

enum { UNIT = 65, SCALE = UNIT * UNIT, DRIVE = 128, GRID = 16384, RADIUS = 2 };

typedef struct { int64_t x, y; } Axis;
typedef struct { int64_t p, q, r, t; } Geometry;
typedef struct { int64_t a, b, c; } Quadratic;
typedef struct { int64_t centre, margin; } Box;

static int64_t cross(Axis u, Axis v) { return u.x * v.y - u.y * v.x; }
static int64_t dot(Axis u, Axis v) { return u.x * v.x + u.y * v.y; }
static int64_t mag(int64_t x) { return x < 0 ? -x : x; }

static int prepare(Axis d, Geometry *g) {
    const Axis a = {65, 0}, b = {39, 52}, c = {-33, 56};
    if (dot(a, a) != SCALE || dot(b, b) != SCALE ||
        dot(c, c) != SCALE || dot(d, d) != SCALE) return 0;

    /* The chosen directions make all four coefficients integral at SCALE. */
    int64_t p = cross(b, a) * cross(b, d);
    int64_t q = cross(c, d) * cross(c, a);
    int64_t r = cross(b, a) * cross(c, d);
    if (p % SCALE || q % SCALE || r % SCALE) return 0;
    int64_t t = p + q - 2 * (r / SCALE) * dot(b, c);
    if (t % SCALE) return 0;
    *g = (Geometry){p / SCALE, q / SCALE, r / SCALE, t / SCALE};
    return 1;
}

static int64_t value(Quadratic f, int64_t x) {
    return (f.a * x + f.b) * x + f.c;
}

/* Truncate the Newton step towards zero. Require the final pair of
   consecutive integers to straddle the root, even if the step vanishes. */
static int search(Quadratic f, int side, int seed, int64_t *floor_x) {
    int64_t x = side * seed * GRID;
    for (int i = 0; i < 12; ++i) {
        if (side * x <= 0 || side * x > 4 * GRID) return 0;
        int64_t d = 2 * f.a * x + f.b;
        if (side * d >= 0) return 0;
        int64_t y = value(f, x);
        int64_t step = y / d;
        if (!step) {
            if (side * y < 0) --x;
            else if (side * value(f, x + 1) >= 0) ++x;
            if (side * value(f, x) < 0 || side * value(f, x + 1) >= 0) return 0;
            *floor_x = x;
            return 1;
        }
        x -= step;
    }
    return 0;
}

static int branch(Quadratic f, int side, int seed, Box *box) {
    int64_t x, other;
    if (!search(f, side, seed, &x) || !search(f, side, seed + 1, &other) ||
        x != other || side * x <= RADIUS) return 0;
    int64_t margin = RADIUS * mag(2 * f.a * x + f.b) - mag(value(f, x))
                     - 2 * mag(f.a) * RADIUS * RADIUS;
    if (margin <= 0) return 0;
    *box = (Box){x, margin};
    return 1;
}

static int solve(Geometry g, int n, Box *left, Box *right) {
    const int64_t k = DRIVE * DRIVE;
    /* |p|, |q|, |r| <= SCALE, |t| <= 4*SCALE. For |n| <= DRIVE/2
       and |x| <= 4*GRID+2, |f(x)| < 2^60. See SWEEP.md. */
    Quadratic f = {g.q * k + g.t * n * n, 2 * g.r * k * GRID,
                   g.p * k * GRID * GRID};
    return f.a < 0 && f.c > 0 &&
           branch(f, -1, 3, left) && branch(f, 1, 1, right);
}

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--bench"))) return 2;
    Geometry g[2];
    if (!prepare((Axis){-25, -60}, &g[0]) || !prepare((Axis){0, -65}, &g[1]))
        return 1;
    const int rounds = argc == 2 ? 2048 : 0;
    volatile uint64_t checksum = 0;
    uint64_t reference = 0;
    clock_t start = 0;
    for (int run = 0; run <= rounds; ++run) {
        if (run == 1) start = clock();
        for (int j = 0; j < 2; ++j) {
            for (int n = -DRIVE / 2; n <= DRIVE / 2; ++n) {
                if (!n) continue;
                Box l, r;
                if (!solve(g[j], n, &l, &r)) return 1;
                if (!run) {
                    reference += (uint64_t)(l.margin + r.margin);
                    printf("%c %d %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 "\n",
                           "KG"[j], n, l.centre, l.margin, r.centre, r.margin);
                } else {
                    checksum += (uint64_t)(l.margin + r.margin);
                }
            }
        }
    }
    if (rounds) {
        clock_t end = clock();
        if (checksum != reference * (uint64_t)rounds) return 1;
        if (start == (clock_t)-1 || end == (clock_t)-1 || end <= start) return 1;
        uint64_t solves = (uint64_t)rounds * 2 * DRIVE;
        fprintf(stderr, "sweep %" PRIu64 " solves/s\n",
                solves * (uint64_t)CLOCKS_PER_SEC / (uint64_t)(end - start));
    }
    return fflush(stdout) || ferror(stdout);
}
