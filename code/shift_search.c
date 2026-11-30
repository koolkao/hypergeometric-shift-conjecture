/* Exhaustive exact check of the Bartroff-Lorden-Wang "shifts never exceed a single point"
 * conjecture (Amer. Statist. 77 (2023) 151-159, Section 7), for all n in [1,N] and ALL alpha
 * in (0,1), using exact integer arithmetic (GMP).
 *
 * For fixed (N,n): w_M(x) = C(M,x) C(N-M,n-x), T = C(N,n), P_M(x) = w_M(x)/T.
 * For each M in [0, floor(N/2)] Algorithm 1 grows a nested chain of intervals; S_M(k) is the
 * (integer) mass of the k-point one.  With q = (1-alpha) T, Algorithm 1 returns the first
 * interval with S_M(k) >= q.  The output is constant for q in each cell (v_j, v_{j+1}] between
 * consecutive distinct values of {S_M(k)}, so evaluating at q = v for every distinct value v
 * covers every alpha in (0,1)  (v = T covers the top cell, i.e. alpha -> 0+).
 *
 * Ties: the P_M-maximizing intervals of size k are the windows of maximal mass.  There are two
 * of them exactly when Algorithm 1 sees PC == PD > 0 on the step that creates size k, or when
 * k = 1 and the mode is double; otherwise one.  (Checked against a brute-force enumeration of
 * all windows in shift_bruteforce.py.)  "any" variants take the worst case over all choices.
 *
 * Variants (maximum shift over all cells):
 *   alg/half  Algorithm 1 tie-breaking, Theorem 3.1 on M in [0, floor(N/2)]  (paper's eq. (6))
 *   alg/full  Algorithm 1 intervals reflected to M > N/2 (as in the authors' R code), on [0,N]
 *   any/half  worst case over all alpha max optimal interval collections, [0, floor(N/2)]
 *   any/full  same on [0,N]  (dominates every sub-interval of M values)
 *   impl      shifts made by the two sequential passes of the authors' R function AO()
 *
 * Usage: shift_search N0 N1 step outfile [seconds]
 *   processes N = N0, N0+step, ... <= N1; appends one line per N; skips N already in outfile;
 *   stops at an N boundary once `seconds` have elapsed.
 */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { mpz_t v; int M, k; } bp_t;

static int cmp_bp(const void *x, const void *y) {
    return mpz_cmp(((const bp_t *)x)->v, ((const bp_t *)y)->v);
}

#define NVAR 5
static const char *vname[NVAR] = {"alg/half", "alg/full", "any/half", "any/full", "impl"};

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: %s N0 N1 step outfile [seconds]\n", argv[0]); return 2; }
    int N0 = atoi(argv[1]), N1 = atoi(argv[2]), step = atoi(argv[3]);
    const char *outfile = argv[4];
    double budget = argc > 5 ? atof(argv[5]) : 1e18;
    time_t t0 = time(NULL);

    /* which N are already done */
    char *done = calloc(N1 + 2, 1);
    FILE *f = fopen(outfile, "r");
    if (f) {
        char line[4096]; int Nd;
        while (fgets(line, sizeof line, f))
            if (sscanf(line, "N %d ", &Nd) == 1 && Nd >= 0 && Nd <= N1 && strchr(line, '\n')) done[Nd] = 1;
        fclose(f);
    }

    for (int N = N0; N <= N1; N += step) {
        if (done[N]) continue;
        if (difftime(time(NULL), t0) > budget) break;
        int half = N / 2;
        int gmax[NVAR] = {0};
        unsigned long long cells = 0, cells_shift[NVAR] = {0}, ties = 0;
        int wit_n[NVAR] = {0}, wit_M[NVAR] = {0};

        size_t cap = (size_t)(half + 1) * (N + 1);
        bp_t *bp = malloc(cap * sizeof(bp_t));
        for (size_t i = 0; i < cap; i++) mpz_init(bp[i].v);
        /* per (M,k): left endpoints: Algorithm 1, least, greatest */
        short *calg = malloc(cap * sizeof(short)), *cmin = malloc(cap * sizeof(short)), *cmax = malloc(cap * sizeof(short));
        mpz_t *w = malloc((N + 2) * sizeof(mpz_t));
        for (int i = 0; i <= N + 1; i++) mpz_init(w[i]);
        mpz_t P, t1, t2;
        mpz_inits(P, t1, t2, NULL);
        int *ptr = malloc((half + 1) * sizeof(int)), *K = malloc((half + 1) * sizeof(int));
        int *aa = malloc((N + 1) * sizeof(int)), *ba = malloc((N + 1) * sizeof(int));
        int *alo = malloc((N + 1) * sizeof(int)), *ahi = malloc((N + 1) * sizeof(int));
        int *blo = malloc((N + 1) * sizeof(int)), *bhi = malloc((N + 1) * sizeof(int));

        for (int n = 1; n <= N; n++) {
            size_t nb = 0;
            for (int M = 0; M <= half; M++) {
                int lo = M + n - N > 0 ? M + n - N : 0, hi = n < M ? n : M;
                for (int x = lo; x <= hi; x++) {
                    mpz_bin_uiui(t1, M, x); mpz_bin_uiui(t2, N - M, n - x);
                    mpz_mul(w[x], t1, t2);
                }
                size_t base = (size_t)M * (N + 1);
                int C = (int)(((long)(n + 1) * (M + 1)) / (N + 2)), D = C;
                if (C < lo || C > hi) { fprintf(stderr, "mode out of support N=%d n=%d M=%d\n", N, n, M); return 1; }
                mpz_set(P, w[C]);
                int k = 1;
                calg[base] = cmin[base] = cmax[base] = (short)C;
                if (C > lo && mpz_cmp(w[C - 1], w[C]) == 0) { cmin[base] = (short)(C - 1); ties++; }
                if (C < hi && mpz_cmp(w[C + 1], w[C]) == 0) { fprintf(stderr, "unexpected right mode tie\n"); return 1; }
                mpz_set(bp[nb].v, P); bp[nb].M = M; bp[nb].k = 1; nb++;
                while (D - C < hi - lo) {
                    int hasC = C > lo, hasD = D < hi, c;
                    if (hasC && hasD) c = mpz_cmp(w[D + 1], w[C - 1]); else c = hasD ? 1 : -1;
                    int tie = (hasC && hasD && c == 0);
                    if (c > 0) { D++; mpz_add(P, P, w[D]); }
                    else       { C--; mpz_add(P, P, w[C]); }
                    k++;
                    calg[base + k - 1] = (short)C;
                    cmin[base + k - 1] = (short)C;
                    cmax[base + k - 1] = (short)(tie ? C + 1 : C);
                    if (tie) ties++;
                    mpz_set(bp[nb].v, P); bp[nb].M = M; bp[nb].k = k; nb++;
                }
                K[M] = k;
                mpz_bin_uiui(t1, N, n);
                if (mpz_cmp(P, t1) != 0) { fprintf(stderr, "mass check failed N=%d n=%d M=%d\n", N, n, M); return 1; }
                ptr[M] = 0;
            }
            qsort(bp, nb, sizeof(bp_t), cmp_bp);
            size_t i = 0;
            while (i < nb) {
                size_t j = i;
                while (j < nb && mpz_cmp(bp[j].v, bp[i].v) == 0) j++;
                /* evaluate at q = bp[i].v */
                for (int M = 0; M <= half; M++) {
                    size_t idx = (size_t)M * (N + 1) + ptr[M];
                    int k = ptr[M] + 1;
                    aa[M] = calg[idx]; ba[M] = calg[idx] + k - 1;
                    alo[M] = cmin[idx]; ahi[M] = cmax[idx];
                    blo[M] = cmin[idx] + k - 1; bhi[M] = cmax[idx] + k - 1;
                }
                for (int M = 0; M <= half; M++) {
                    int R = N - M;
                    if (R == M) continue;
                    aa[R] = n - ba[M]; ba[R] = n - aa[M];
                    alo[R] = n - bhi[M]; ahi[R] = n - blo[M];
                    blo[R] = n - ahi[M]; bhi[R] = n - alo[M];
                }
                int sh[NVAR] = {0}, sM[NVAR] = {0};
                for (int v = 0; v < 4; v++) {
                    int top = (v == 0 || v == 2) ? half : N;
                    const int *Lo = v < 2 ? aa : alo, *Hi = v < 2 ? aa : ahi;
                    const int *BLo = v < 2 ? ba : blo, *BHi = v < 2 ? ba : bhi;
                    int run = Hi[0];
                    for (int M = 1; M <= top; M++) {
                        int d = run - Lo[M];
                        if (d > sh[v]) { sh[v] = d; sM[v] = M; }
                        if (Hi[M] > run) run = Hi[M];
                    }
                    run = BLo[top];
                    for (int M = top - 1; M >= 0; M--) {
                        int d = BHi[M] - run;
                        if (d > sh[v]) { sh[v] = d; sM[v] = M; }
                        if (BLo[M] < run) run = BLo[M];
                    }
                }
                { /* impl: the authors' AO(): forward pass on a, then backward pass on the result */
                    int l1 = aa[0];
                    /* reuse alo/ahi? no: use small stack arrays via blo..: keep separate */
                    static int *bs = NULL; static int bsn = 0;
                    if (bsn < half + 1) { bs = realloc(bs, (half + 1) * sizeof(int)); bsn = half + 1; }
                    bs[0] = ba[0];
                    for (int M = 1; M <= half; M++) {
                        if (aa[M] < l1) { int d = l1 - aa[M]; bs[M] = ba[M] + d; if (d > sh[4]) { sh[4] = d; sM[4] = M; } }
                        else { l1 = aa[M]; bs[M] = ba[M]; }
                    }
                    int u1 = bs[half];
                    for (int M = half - 1; M >= 0; M--) {
                        if (bs[M] > u1) { int d = bs[M] - u1; if (d > sh[4]) { sh[4] = d; sM[4] = M; } }
                        else u1 = bs[M];
                    }
                }
                cells++;
                for (int v = 0; v < NVAR; v++) {
                    if (sh[v] >= 1) cells_shift[v]++;
                    if (sh[v] > gmax[v]) { gmax[v] = sh[v]; wit_n[v] = n; wit_M[v] = sM[v]; }
                    if (sh[v] >= 2) {
                        gmp_printf("VIOLATION %s N=%d n=%d M=%d shift=%d q=%Zd T=%Zd\n", vname[v], N, n, sM[v], sh[v], bp[i].v, t1);
                        fflush(stdout);
                    }
                }
                for (size_t r = i; r < j; r++) if (ptr[bp[r].M] + 1 < K[bp[r].M]) ptr[bp[r].M]++;
                i = j;
            }
        }
        f = fopen(outfile, "a");
        fprintf(f, "N %d cells %llu ties %llu", N, cells, ties);
        for (int v = 0; v < NVAR; v++)
            fprintf(f, " | %s max %d cells>=1 %llu wit(n,M)=(%d,%d)", vname[v], gmax[v], cells_shift[v], wit_n[v], wit_M[v]);
        fprintf(f, " | sec %.0f\n", difftime(time(NULL), t0));
        fclose(f);
        for (size_t i2 = 0; i2 < cap; i2++) mpz_clear(bp[i2].v);
        for (int i2 = 0; i2 <= N + 1; i2++) mpz_clear(w[i2]);
        mpz_clears(P, t1, t2, NULL);
        free(bp); free(calg); free(cmin); free(cmax); free(w); free(ptr); free(K);
        free(aa); free(ba); free(alo); free(ahi); free(blo); free(bhi);
    }
    return 0;
}
