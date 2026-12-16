/* Deliberately round every operation to binary64. Never use in a proof. */
#include <fenv.h>
#include <stdio.h>
#include <stdlib.h>

void contact_traps(void);
typedef struct { double x, y; } Axis;

static Axis direction(double t) {
    return (Axis){(1-t*t)/(1+t*t), 2*t/(1+t*t)};
}

static double cross(Axis u, Axis v) {
    return u.x*v.y - u.y*v.x;
}

int main(void) {
    if (fegetround() != FE_TONEAREST) return EXIT_FAILURE;
    volatile double u = 11.0/36;
    const Axis a = {1, 0}, b = direction(u);
    const Axis c = {b.x*b.x-b.y*b.y, b.x*b.y+b.y*b.x};
    const double defect[] = {0x1p-52, 0x1p-54};
    double z = 0;
    printf("origami");
    for (int i = 0; i < 2; ++i) {
        double h = defect[i];
        Axis v = direction((u+h)/(1-u*h));
        Axis d = {-v.x, -v.y};
        double p = cross(b,a)*cross(b,d), q = cross(c,d)*cross(c,a);
        double r = cross(b,a)*cross(c,d);
        double t = p+q-2*r*(b.x*c.x+b.y*c.y), s = q+t/16;
        for (int j = 0; j < 2; ++j)
            z -= ((s*z+2*r)*z+p)/(2*s*z+2*r);
        if ((s*z+2*r)*z+p != 0) return EXIT_FAILURE;
        if (i ? !(cross(b,d) == 0x1p-54 && z < 0) : !(cross(b,d) < 0 && z > 0))
            return EXIT_FAILURE;
        printf(" %.13a %.13a", cross(b,d), z);
    }
    putchar('\n');
    contact_traps();
    return fflush(stdout) || ferror(stdout);
}
