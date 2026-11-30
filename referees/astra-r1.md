CORRECT

Theorem 1 proves both shift bounds, and Corollary 2 resolves the stated conjecture. Fact 4 needs a nonemptiness qualification as a standalone statement. Its application in Theorem 1 already satisfies that qualification.

**Fact 1.** If \(P_{M_1}(x_2)P_{M_2}(x_1)=0\), the claimed inequality follows from nonnegativity. Otherwise all four masses are positive: the support endpoints \(L_M=\max(0,M+n-N)\) and \(U_M=\min(n,M)\) are nondecreasing, so
\[
L_{M_1}\le L_{M_2}\le x_1<x_2\le U_{M_1}\le U_{M_2}.
\]
Throughout this common support, for \(x_1\le x<x_2\),
\[
\frac{w_M(x+1)}{w_M(x)}
=\frac{M-x}{x+1}\frac{n-x}{N-M-n+x+1}.
\]
Going from \(M_1\) to \(M_2\) strictly increases the positive numerator \(M-x\) and strictly decreases the positive denominator \(N-M-n+x+1\). Multiplying the resulting strict inequalities over \(x\) gives Fact 1 with the asserted orientation and strictness.

**Fact 2.** Keep the sample fixed and relabel one uniformly chosen nonspecial population item as special. Given \(X=x\) of positive probability, exactly \(n-x\) of the \(N-M\) candidates are in the sample. Thus the count moves from \(x\) to \(x+1\) with probability \((n-x)/(N-M)\). The new count has law \(P_{M+1}\). Mass enters \([c,d]\) only from \(c-1\) and leaves only from \(d\), giving
\[
(N-M)\bigl(P_{M+1}([c,d])-P_M([c,d])\bigr)
=(n-c+1)P_M(c-1)-(n-d)P_M(d).
\]
A zero-mass starting state contributes zero. At \(c=0\) the incoming term vanishes because \(P_M(-1)=0\), and at \(d=n\) the outgoing coefficient is zero. Every application has \(M<N\), including the final step from \(N-1\) to \(N\).

**Facts 3 and 4.** The exchange in Fact 3 preserves cardinality. For nonempty intervals in Fact 4, the two exchanges give \(P_{M'}(b')P_M(a)>0\) and make this product at least \(P_{M'}(a)P_M(b')\). Fact 1 first forces the latter product to be positive and then gives the strict reverse inequality. Ties therefore cause no gap.

Literally, the empty set is maximizing at cardinality zero. For instance, take \(N=n=3\), \(M'=2\), \(M=3\), \([a',b']=[2,2]\), and \([a,b]=[1,0]=\varnothing\). Both sets are maximizing under the given definition, but \(1<2\) and \(0<2\). The false step in this standalone case is \(a\in[a,b]\). Add “nonempty” to Fact 4. Both intervals in Theorem 1 have mass at least \(1-\alpha>0\), so its proof uses exactly the valid case.

**Key Lemma and Theorem 1.** For \(d=v+1\le n\) and \(M''<M\), Fact 1 and the hypothesis give
\[
P_{M''}(d)P_M(u)\le P_{M''}(u)P_M(d)\le P_{M''}(u)P_M(u).
\]
The divisor \(P_M(u)\) is positive, even when \(P_{M''}(u)=0\). Fact 2 now bounds the scaled increment below by \((d-u)P_{M''}(u)\ge0\). For \(v=n\) and \(u<n\), the outgoing term vanishes. For \(u=v=n\), the shifted interval has mass zero because \(P_{M'}(n+1)=0\). In each case the final comparison uses precisely \(P_M(u)-P_M(v+1)\ge0\).

Under the contradiction hypothesis \(a\le a'-2\), Fact 4 gives \(b\ge b'\), so \(a+1\in[a,b]\) and \([a',b']\subseteq[a+2,b+1]\). The Key Lemma therefore makes \([a+1,b]\) level-\(\alpha\) with one fewer point, contradicting minimal cardinality. Reflection preserves every subset’s mass and cardinality under \(M\mapsto N-M\), and reverses parameter order, giving (b) with the stated sign. These arguments include \(M'=0\), \(M=N\), and \(n=N\). In the last case \(P_M\) is concentrated at \(M\).

**Corollary and sharpness.** The running maximum and minimum both include the current index, so the shifts are nonnegative. If an extremum occurs at the current index, its shift is zero. Otherwise (a) bounds the difference from the earlier maximizing index, and (b) bounds the difference from the later minimizing index. These are exactly the displacements in Bartroff–Lorden–Wang’s adjustment. Their closing conjecture refers specifically to those displacements. Reflection preserves max optimality for the unadjusted inputs, including any valid tie choice. The paper’s separate even-\(N\) midpoint modification is outside the shift conjecture. [Bartroff–Lorden–Wang, Theorem 3.1 and closing discussion](https://arxiv.org/pdf/2109.05624)

The example also checks. Its stated \(\alpha\)-range is exactly \(3360<7315(1-\alpha)\le3400\). At \(M=5\), the unique largest weight is \(3400\) at \(1\). At \(M=6\), every singleton falls short, and the unique best pair is \(\{0,1\}\), with weight \(1820+3360=5180\). Thus on \(\mathcal M=\{5,6\}\) the upward shift at \(6\) is exactly one. The remaining wording slip is the corollary’s quantifier: \(N,n\) have the integer ranges fixed in §1, and only \(\alpha\) belongs to \((0,1)\).
