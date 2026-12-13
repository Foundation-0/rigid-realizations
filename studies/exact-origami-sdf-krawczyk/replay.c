/* Replay a scalar certificate in the local coordinate -1 < u < 1,
 * or count distinct real roots of the original polynomial with --count.
 * Each row gives name, degree, then integer coefficients in ascending order.
 * All signs, including those in the Sturm chain, are evaluated over Z. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* A pseudo-division step on B- and D-bit operands costs at most B+D+1
 * bits. Starting at 450 and 452 bits, two eliminations per remainder
 * give bounds of 1356, 3166 and 7690 bits. A degree drop skips a stage. */
enum { LIMBS = 256, MAX_ROWS = 4096, MAX_DEG = 4 };

typedef struct {
    int sign, n;
    uint32_t v[LIMBS];  /* magnitude, least significant limb first */
} Integer;

typedef struct {
    int degree;
    Integer a[MAX_DEG + 1];
} Poly;

typedef struct { int left, right; } Counts;
static struct {
    char name[64];
    Poly p;
    Counts counts;
} rows[MAX_ROWS];

static void fail(const char *message)
{
    fprintf(stderr, "replay: %s\n", message);
    exit(EXIT_FAILURE);
}

static void copy(Integer *dst, const Integer *src)
{
    dst->n = src->n;
    dst->sign = src->sign;
    memcpy(dst->v, src->v, src->n * sizeof *src->v);
}

static void trim(Integer *x)
{
    while (x->n && !x->v[x->n - 1]) --x->n;
    if (!x->n) x->sign = 0;
}

/* Scale a magnitude and optionally append a decimal digit. */
static void scale(Integer *x, unsigned factor, unsigned digit)
{
    uint64_t carry = digit;
    for (int i = 0; i < x->n; ++i) {
        carry += (uint64_t)x->v[i] * factor;
        x->v[i] = (uint32_t)carry;
        carry >>= 32;
    }
    if (carry) {
        if (x->n == LIMBS) fail("scale overflow");
        x->v[x->n++] = (uint32_t)carry;
    }
}

static int compare_abs(const Integer *x, const Integer *y)
{
    if (x->n != y->n) return x->n - y->n;
    for (int i = x->n - 1; i >= 0; --i)
        if (x->v[i] != y->v[i]) return x->v[i] > y->v[i] ? 1 : -1;
    return 0;
}

/* x <- x + s*y, where s is +1 or -1. */
static void add(Integer *x, const Integer *y, int s)
{
    if (!y->n) return;
    if (!x->n) {
        copy(x, y);
        x->sign *= s;
        return;
    }

    uint64_t carry = 0;
    if (x->sign == s * y->sign) {
        int n = x->n > y->n ? x->n : y->n;
        for (int i = 0; i < n; ++i) {
            if (i < x->n) carry += x->v[i];
            if (i < y->n) carry += y->v[i];
            x->v[i] = (uint32_t)carry;
            carry >>= 32;
        }
        x->n = n;
        if (carry) {
            if (n == LIMBS) fail("addition overflow");
            x->v[x->n++] = 1;
        }
    } else {
        int swap = compare_abs(x, y) < 0;
        const Integer *large = swap ? y : x, *small = swap ? x : y;
        for (int i = 0; i < large->n; ++i) {
            uint64_t z = (uint64_t)large->v[i] - carry;
            if (i < small->n) z -= small->v[i];
            x->v[i] = (uint32_t)z;
            carry = z >> 63;  /* wrapped iff a borrow was needed */
        }
        x->n = large->n;
        if (swap) x->sign *= -1;
        trim(x);
    }
}

/* The maximum inner sum is (2^32-1)^2 + 2(2^32-1) = 2^64-1. */
static void product(Integer *out, const Integer *x, const Integer *y)
{
    out->sign = x->sign * y->sign;
    out->n = out->sign ? x->n + y->n : 0;
    if (!out->n) return;
    if (out->n > LIMBS) fail("product overflow");
    memset(out->v, 0, out->n * sizeof *out->v);
    for (int i = 0; i < x->n; ++i) {
        uint64_t carry = 0;
        for (int j = 0; j < y->n; ++j) {
            carry += (uint64_t)x->v[i] * y->v[j] + out->v[i + j];
            out->v[i + j] = (uint32_t)carry;
            carry >>= 32;
        }
        out->v[i + y->n] = (uint32_t)carry;
    }
    trim(out);
}

/* Replace p by a positive multiple of -rem(p,q). Multiplication by
 * |lead(q)|, even for negative leading terms, preserves Sturm signs. */
static void next_remainder(Poly *p, const Poly *q)
{
    const Integer *b = &q->a[q->degree];
    while (p->degree >= q->degree) {
        int shift = p->degree - q->degree;
        const Integer *a = &p->a[p->degree];
        for (int k = 0; k < p->degree; ++k) {
            Integer u, v;
            product(&u, b, &p->a[k]);
            u.sign *= b->sign;
            if (k >= shift) {
                product(&v, a, &q->a[k - shift]);
                add(&u, &v, -b->sign);
            }
            copy(&p->a[k], &u);
        }
        do { --p->degree; } while (p->degree >= 0 && !p->a[p->degree].sign);
    }
    for (int k = 0; k <= p->degree; ++k) p->a[k].sign *= -1;
}

static int endpoint(const Poly *p, int x, int whole_line)
{
    if (whole_line)
        return p->a[p->degree].sign * (p->degree % 2 ? x : 1);
    Integer value;
    copy(&value, &p->a[0]);
    for (int k = 1; k <= p->degree; ++k)
        add(&value, &p->a[k], k % 2 ? x : 1);
    return value.sign;
}

static void observe(int *changes, int *last, int sign)
{
    if (!sign) return;
    if (*last * sign < 0) ++*changes;
    *last = sign;
}

static Counts verify(const Poly *p, int whole_line)
{
    Poly first, second;
    Poly *f = &first, *g = &second;
    f->degree = p->degree;
    g->degree = p->degree - 1;
    for (int k = 0; k <= p->degree; ++k) {
        copy(&f->a[k], &p->a[k]);
        if (k) {
            copy(&g->a[k - 1], &p->a[k]);
            scale(&g->a[k - 1], k, 0);
        }
    }

    /* Krawczyk at 0 with preconditioner 1/a1. Clear |a1| to test
     * |a0| + sum_{k>=2} k |ak| < |a1| without any division. */
    if (!whole_line) {
        Integer bound;
        copy(&bound, &p->a[0]);
        if (bound.n) bound.sign = 1;
        for (int k = 1; k <= g->degree; ++k)
            if (g->a[k].sign) add(&bound, &g->a[k], g->a[k].sign);
        if (compare_abs(&bound, &p->a[1]) >= 0) fail("Krawczyk inclusion failed");
    }

    Counts result = {0, 0};
    int left = endpoint(f, -1, whole_line), right = endpoint(f, 1, whole_line);
    if (!left || !right) fail("root on boundary");
    while (g->degree >= 0) {
        observe(&result.left, &left, endpoint(g, -1, whole_line));
        observe(&result.right, &right, endpoint(g, 1, whole_line));
        if (!g->degree) break;
        next_remainder(f, g);
        Poly *tmp = f;
        f = g;
        g = tmp;
    }
    int roots = result.left - result.right;
    if (roots < 0 || roots > p->degree) fail("invalid Sturm count");
    if (!whole_line && roots != 1) fail("Sturm count differs from one");
    return result;
}

static void parse_integer(Integer *x, const char *s)
{
    int sign = (*s == '-') ? -1 : 1;
    if (sign < 0) ++s;
    if (!*s || strlen(s) > 136) fail("invalid coefficient length");
    x->n = 0;
    for (; *s; ++s) {
        if (*s < '0' || *s > '9') fail("invalid digit");
        scale(x, 10, *s - '0');
    }
    if (x->n > 15 || (x->n == 15 && x->v[14] >= 4)) fail("over 450 bits");
    x->sign = x->n ? sign : 0;
}

static int read_rows(void)
{
    int count = 0, ch;
    char line[1024];
    const char *sep = " \t\r";
    do {
        size_t n = 0;
        while ((ch = getchar()) != EOF && ch != '\n') {
            if (ch == 0 || n == sizeof line - 1) fail("invalid input row");
            line[n++] = (char)ch;
        }
        if (!n && ch == EOF) break;
        line[n] = '\0';
        if (count == MAX_ROWS) fail("too many rows");
        const char *name = strtok(line, sep);
        const char *d = strtok(NULL, sep);
        if (!name || strlen(name) >= sizeof rows[count].name ||
            name[strspn(name, "abcdefghijklmnopqrstuvwxyz0123456789_-")])
            fail("invalid name");
        for (int i = 0; i < count; ++i)
            if (!strcmp(rows[i].name, name)) fail("duplicate name");
        strcpy(rows[count].name, name);
        if (!d || d[1] || *d < '1' || *d > '0' + MAX_DEG) fail("invalid degree");
        Poly *p = &rows[count++].p;
        p->degree = *d - '0';
        for (int i = 0; i <= p->degree; ++i) {
            const char *a = strtok(NULL, sep);
            if (!a) fail("missing coefficient");
            parse_integer(&p->a[i], a);
        }
        if (!p->a[p->degree].n || strtok(NULL, sep)) fail("degree mismatch");
    } while (ch != EOF);
    if (!count || ferror(stdin)) fail("missing input or read error");
    return count;
}

static void benchmark(int count)
{
    volatile uint64_t digest = 0;
    uint64_t solves = 0, ticks, reference = 0;
    for (int i = 0; i < count; ++i)
        reference += (uint64_t)(rows[i].counts.left + rows[i].counts.right);
    clock_t start = clock();
    if (start == (clock_t)-1) fail("clock unavailable");
    do {
        for (int i = 0; i < count; ++i) {
            Counts v = verify(&rows[i].p, 0);
            digest += (uint64_t)(v.left + v.right);
        }
        solves += (uint64_t)count;
        clock_t now = clock();
        if (now == (clock_t)-1 || now < start) fail("clock unavailable");
        ticks = (uint64_t)now - (uint64_t)start;
    } while (ticks <= (uint64_t)CLOCKS_PER_SEC / 4);
    if (digest != reference * (solves / (uint64_t)count)) fail("benchmark mismatch");
    if (solves > UINT64_MAX / (uint64_t)CLOCKS_PER_SEC) fail("timer overflow");
    fprintf(stderr, "Sturm/Krawczyk: %" PRIu64 " solves in %" PRIu64
            " ticks, %" PRIu64 " solves/s (checksum %" PRIu64 ")\n",
            solves, ticks, solves * (uint64_t)CLOCKS_PER_SEC / ticks, digest);
}

int main(int argc, char **argv)
{
    int whole_line = argc == 2 && !strcmp(argv[1], "--count");
    int bench = argc == 2 && !strcmp(argv[1], "--bench");
    if (argc != 1 && !whole_line && !bench) fail("usage: replay [--bench|--count]");
    int count = read_rows();
    for (int i = 0; i < count; ++i) rows[i].counts = verify(&rows[i].p, whole_line);
    for (int i = 0; i < count; ++i) {
        Counts v = rows[i].counts;
        if (whole_line) printf("%s %d\n", rows[i].name, v.left - v.right);
        else printf("%s %d %d %d\n", rows[i].name, v.left, v.right, rows[i].p.a[1].sign);
    }
    if (bench) benchmark(count);
    return fflush(stdout) == EOF || ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
