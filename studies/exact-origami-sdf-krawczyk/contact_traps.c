/* Diagnostic counterexamples. Keep all proof arithmetic separate. */
#include <float.h>
#include <stdio.h>
#include <stdlib.h>

#if FLT_RADIX != 2 || DBL_MANT_DIG != 53 || FLT_EVAL_METHOD != 0
#error "These witnesses require binary64 evaluation"
#endif

static double residual(double x) {
    volatile double square = x*x;
    volatile double fourth = square*square;
    return fourth - 0x1.0000009800002p+0;
}

void contact_traps(void) {
    volatile double low = 0x1.cd82b446159f3p+2;
    double high = low + 0x1p-50;
    volatile double left = low*low;
    volatile double right = high*high;
    if (!(left < 52 && 52 < right &&
          low - (left-52)/(2*low) == high &&
          high - (right-52)/(2*high) == low &&
          (low+high)/2 == high)) {
        fputs("expected rounded plane steps\n", stderr);
        exit(EXIT_FAILURE);
    }

    volatile double mid = 1 + 19*0x1p-31;
    double a = mid - 0x1p-52, b = mid + 0x1p-52;
    double trial = b - residual(b)/(4*(b*b)*b);
    if (!(residual(a) < 0 && residual(b) > 0 &&
          trial == mid && trial == (a+b)/2 && residual(trial) == -0x1p-52)) {
        fputs("expected quartic sign inversion\n", stderr);
        exit(EXIT_FAILURE);
    }

    volatile double offset = 0x1p-61;
    if (!(1-offset == 1 && 1+offset == 1)) {
        fputs("expected merged tangencies\n", stderr);
        exit(EXIT_FAILURE);
    }
    printf("contact %.13a %.13a %.13a %.13a %.13a\n",
           low, high, trial, residual(trial), 1-offset);
}
