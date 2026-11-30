# Cross-check against the authors' package hyperMCI 0.1.0 (github.com/bartroff792/hyper, commit 00986b6).
# usage: Rscript rcheck.R <path to hyperMCI.R> <Nmax> ; prints "N n alpha | AMO l.. | AMO u.. | AO l.. | AO u.."
args <- commandArgs(trailingOnly = TRUE)
source(args[1]); Nmax <- as.integer(args[2])
for (N in 4:Nmax) for (n in 1:N) for (a in c(0.2, 0.1, 0.05, 0.025, 0.01, 0.001)) {
  t <- AMO(N, n, a); s <- AO(N, n, a)
  cat(N, n, a, "|", t[1, ], "|", t[2, ], "|", s[1, ], "|", s[2, ], "\n")
}
