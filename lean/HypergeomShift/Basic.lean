/-
The Bartroff–Lorden–Wang one-point shift conjecture: definitions and basic facts.

Source: J. Bartroff, G. Lorden, L. Wang, "Optimal and fast confidence intervals for hypergeometric
successes", The American Statistician 77(2) (2023) 151–159, arXiv:2109.05624; and NOTE.md of this
repository (Sections 1–3).

This file: the hypergeometric probability mass function, the acceptance-set definitions
(Definition 3.1 of the paper), total positivity (Fact 1 of NOTE.md) and the one-step difference
identity (Fact 2; eq. (27) of the paper).
-/
import Mathlib

namespace HypergeomShift

open Finset

/-! ## 1. The hypergeometric distribution -/

/-- The integer weight `w_M(x) = C(M, x) · C(N − M, n − x)`, with value `0` when `x > n`.
(`Nat.choose m j` is `0` for `j > m`, which is the convention of NOTE.md; the guard `x ≤ n` is needed
only because subtraction of natural numbers is truncated.) The intended range is `M ≤ N`. -/
def W (N n M x : ℕ) : ℕ :=
  if x ≤ n then M.choose x * (N - M).choose (n - x) else 0

/-- The hypergeometric probability mass function
`P_M(x) = C(M, x) · C(N − M, n − x) / C(N, n)`: the probability of `x` special items in a simple
random sample of size `n` from a population of `N` items of which `M` are special. -/
noncomputable def pmf (N n M x : ℕ) : ℝ :=
  (W N n M x : ℝ) / (N.choose n : ℝ)

/-- `P_M(S) = Σ_{x ∈ S} P_M(x)`. -/
noncomputable def prob (N n M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ x ∈ S, pmf N n M x

/-! ## 2. Acceptance sets (Bartroff–Lorden–Wang, Definition 3.1)

`[n] = {0, …, n}` is `Finset.range (n + 1)`; the interval `[a, b]` is `Finset.Icc a b`. -/

/-- `S ⊆ [n]` is a level-`α` acceptance set for `M`: `P_M(S) ≥ 1 − α`. -/
def IsLevel (N n : ℕ) (α : ℝ) (M : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ range (n + 1) ∧ 1 - α ≤ prob N n M S

/-- `S ⊆ [n]` is `α` optimal for `M`: `P_M(S) ≥ 1 − α`, and `P_M(S*) < 1 − α` for every
`S* ⊆ [n]` with fewer elements than `S`. -/
def IsAlphaOptimal (N n : ℕ) (α : ℝ) (M : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ range (n + 1) ∧ 1 - α ≤ prob N n M S ∧
    ∀ T : Finset ℕ, T ⊆ range (n + 1) → T.card < S.card → prob N n M T < 1 - α

/-- `S ⊆ [n]` is `P_M`-maximizing: every element of `S` has positive `P_M`-probability, and
`P_M(S) ≥ P_M(S*)` for every `S* ⊆ [n]` with as many elements as `S`. -/
def IsMaximizing (N n M : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ range (n + 1) ∧ (∀ x ∈ S, 0 < pmf N n M x) ∧
    ∀ T : Finset ℕ, T ⊆ range (n + 1) → T.card = S.card → prob N n M T ≤ prob N n M S

/-- `S` is `α` max optimal for `M`: `α` optimal and `P_M`-maximizing. -/
def IsAlphaMaxOptimal (N n : ℕ) (α : ℝ) (M : ℕ) (S : Finset ℕ) : Prop :=
  IsAlphaOptimal N n α M S ∧ IsMaximizing N n M S

/-! ## 3. Sanity lemmas: `pmf` is the hypergeometric distribution -/

variable {N n M M' M₁ M₂ x y x₁ x₂ u v d : ℕ}

lemma pmf_nonneg : 0 ≤ pmf N n M x := by
  unfold pmf; positivity

lemma prob_nonneg {S : Finset ℕ} : 0 ≤ prob N n M S :=
  sum_nonneg fun _ _ => pmf_nonneg

lemma pmf_eq_zero_of_gt (hx : n < x) : pmf N n M x = 0 := by
  simp [pmf, W, Nat.not_le.2 hx]

/-- The support: `P_M(x) > 0` exactly when `max(0, M + n − N) ≤ x ≤ min(n, M)`. -/
lemma pmf_pos_iff (hnN : n ≤ N) (hM : M ≤ N) :
    0 < pmf N n M x ↔ M + n ≤ N + x ∧ x ≤ n ∧ x ≤ M := by
  have hC : (0 : ℝ) < (N.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hnN
  constructor
  · intro h
    have hW : 0 < W N n M x := by
      by_contra h0
      have h00 : W N n M x = 0 := by omega
      simp [pmf, h00] at h
    by_cases hx : x ≤ n
    · simp only [W, hx, ite_true] at hW
      have h1 : x ≤ M := by
        by_contra hh
        rw [Nat.choose_eq_zero_of_lt (by omega)] at hW
        simp at hW
      have h2 : n - x ≤ N - M := by
        by_contra hh
        rw [Nat.choose_eq_zero_of_lt (by omega : N - M < n - x)] at hW
        simp at hW
      omega
    · simp [W, hx] at hW
  · rintro ⟨h1, h2, h3⟩
    have hW : 0 < W N n M x := by
      simp only [W, h2, ite_true]
      exact Nat.mul_pos (Nat.choose_pos h3) (Nat.choose_pos (by omega))
    exact div_pos (by exact_mod_cast hW) hC

/-- Vandermonde: the weights sum to `C(N, n)`. -/
lemma W_sum (hM : M ≤ N) : ∑ x ∈ range (n + 1), W N n M x = N.choose n := by
  have h := Nat.add_choose_eq M (N - M) n
  rw [Nat.add_sub_cancel' hM, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [h]
  refine sum_congr rfl fun x hx => ?_
  have hx' : x ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hx)
  simp [W, hx']

/-- `P_M` is a probability distribution on `[n]`. -/
theorem prob_univ (hnN : n ≤ N) (hM : M ≤ N) : prob N n M (range (n + 1)) = 1 := by
  have hC : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hnN).ne'
  unfold prob pmf
  rw [← sum_div, ← Nat.cast_sum, W_sum hM, div_self hC]

/-! ## 4. Interval sums -/

lemma prob_Icc_left (h : u ≤ v) :
    prob N n M (Icc u v) = pmf N n M u + prob N n M (Icc (u + 1) v) := by
  have e : Icc u v = insert u (Icc (u + 1) v) := by
    ext z; simp only [mem_Icc, mem_insert]; omega
  rw [prob, e, sum_insert (by simp)]
  rfl

lemma prob_Icc_right (h : u ≤ v + 1) :
    prob N n M (Icc u (v + 1)) = prob N n M (Icc u v) + pmf N n M (v + 1) := by
  have e : Icc u (v + 1) = insert (v + 1) (Icc u v) := by
    ext z; simp only [mem_Icc, mem_insert]; omega
  rw [prob, e, sum_insert (by simp), add_comm]
  rfl

/-! ## 5. Fact 1: total positivity (TP2 / monotone likelihood ratio) -/

/-- One step in `y` for binomial coefficients. -/
lemma choose_step_strict {A₁ A₂ : ℕ} (hA : A₁ < A₂) (hy : y + 1 ≤ A₁) :
    A₁.choose (y + 1) * A₂.choose y < A₁.choose y * A₂.choose (y + 1) := by
  have h1 : A₁.choose (y + 1) * (y + 1) = A₁.choose y * (A₁ - y) := Nat.choose_succ_right_eq A₁ y
  have h2 : A₂.choose (y + 1) * (y + 1) = A₂.choose y * (A₂ - y) := Nat.choose_succ_right_eq A₂ y
  have p1 : 0 < A₁.choose y := Nat.choose_pos (by omega)
  have p2 : 0 < A₂.choose y := Nat.choose_pos (by omega)
  have hlt : A₁ - y < A₂ - y := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := y + 1)
  calc A₁.choose (y + 1) * A₂.choose y * (y + 1)
      = (A₁.choose (y + 1) * (y + 1)) * A₂.choose y := by ring
    _ = (A₁.choose y * A₂.choose y) * (A₁ - y) := by rw [h1]; ring
    _ < (A₁.choose y * A₂.choose y) * (A₂ - y) :=
        mul_lt_mul_of_pos_left hlt (Nat.mul_pos p1 p2)
    _ = A₁.choose y * (A₂.choose (y + 1) * (y + 1)) := by rw [h2]; ring
    _ = A₁.choose y * A₂.choose (y + 1) * (y + 1) := by ring

/-- Binomial coefficients are strictly totally positive of order 2 on their support:
for `A₁ < A₂` and `y₁ < y₂ ≤ A₁`, `C(A₁, y₂) C(A₂, y₁) < C(A₁, y₁) C(A₂, y₂)`. -/
lemma choose_tp2_strict {A₁ A₂ y₁ : ℕ} (hA : A₁ < A₂) :
    ∀ y₂, y₁ + 1 ≤ y₂ → y₂ ≤ A₁ →
      A₁.choose y₂ * A₂.choose y₁ < A₁.choose y₁ * A₂.choose y₂ := by
  intro y₂ hy
  induction y₂, hy using Nat.le_induction with
  | base => intro h2; exact choose_step_strict hA h2
  | succ k hk ih =>
    intro h2
    have ih' := ih (by omega)
    have st := choose_step_strict (y := k) hA h2
    have g1 : 0 < A₂.choose y₁ := Nat.choose_pos (by omega)
    have g2 : 0 < A₂.choose (k + 1) := Nat.choose_pos (by omega)
    have gk : 0 < A₂.choose k := Nat.choose_pos (by omega)
    apply Nat.lt_of_mul_lt_mul_right (a := A₂.choose k)
    calc A₁.choose (k + 1) * A₂.choose y₁ * A₂.choose k
        = (A₁.choose (k + 1) * A₂.choose k) * A₂.choose y₁ := by ring
      _ < (A₁.choose k * A₂.choose (k + 1)) * A₂.choose y₁ := mul_lt_mul_of_pos_right st g1
      _ = (A₁.choose k * A₂.choose y₁) * A₂.choose (k + 1) := by ring
      _ < (A₁.choose y₁ * A₂.choose k) * A₂.choose (k + 1) := mul_lt_mul_of_pos_right ih' g2
      _ = A₁.choose y₁ * A₂.choose (k + 1) * A₂.choose k := by ring

/-- Binomial coefficients are totally positive of order 2:
for `A₁ ≤ A₂` and `y₁ ≤ y₂`, `C(A₁, y₂) C(A₂, y₁) ≤ C(A₁, y₁) C(A₂, y₂)`. -/
lemma choose_tp2 {A₁ A₂ y₁ y₂ : ℕ} (hA : A₁ ≤ A₂) (hy : y₁ ≤ y₂) :
    A₁.choose y₂ * A₂.choose y₁ ≤ A₁.choose y₁ * A₂.choose y₂ := by
  rcases hA.eq_or_lt with rfl | hA
  · exact Nat.le_of_eq (Nat.mul_comm _ _)
  rcases hy.eq_or_lt with rfl | hy
  · exact le_rfl
  by_cases h2 : y₂ ≤ A₁
  · exact (choose_tp2_strict hA y₂ hy h2).le
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- **Fact 1** for the integer weights: for `M₁ < M₂ ≤ N` and `x₁ < x₂`,
`w_{M₁}(x₂) w_{M₂}(x₁) ≤ w_{M₁}(x₁) w_{M₂}(x₂)`, strictly when the left side is positive. -/
lemma W_tp2 (hM : M₁ < M₂) (hMN : M₂ ≤ N) (hx : x₁ < x₂) :
    W N n M₁ x₂ * W N n M₂ x₁ ≤ W N n M₁ x₁ * W N n M₂ x₂ ∧
    (0 < W N n M₁ x₂ * W N n M₂ x₁ →
      W N n M₁ x₂ * W N n M₂ x₁ < W N n M₁ x₁ * W N n M₂ x₂) := by
  by_cases hx2 : x₂ ≤ n
  · have hx1 : x₁ ≤ n := by omega
    simp only [W, hx1, hx2, ite_true]
    have I1 := choose_tp2 (A₁ := M₁) (A₂ := M₂) hM.le hx.le
    have I2 := choose_tp2 (A₁ := N - M₂) (A₂ := N - M₁) (y₁ := n - x₂) (y₂ := n - x₁)
      (by omega) (by omega)
    refine ⟨?_, fun hpos => ?_⟩
    · calc M₁.choose x₂ * (N - M₁).choose (n - x₂) * (M₂.choose x₁ * (N - M₂).choose (n - x₁))
          = (M₁.choose x₂ * M₂.choose x₁) *
              ((N - M₂).choose (n - x₁) * (N - M₁).choose (n - x₂)) := by ring
        _ ≤ (M₁.choose x₁ * M₂.choose x₂) *
              ((N - M₂).choose (n - x₂) * (N - M₁).choose (n - x₁)) := Nat.mul_le_mul I1 I2
        _ = M₁.choose x₁ * (N - M₁).choose (n - x₁) *
              (M₂.choose x₂ * (N - M₂).choose (n - x₂)) := by ring
    · have hx2M : x₂ ≤ M₁ := by
        by_contra h
        rw [Nat.choose_eq_zero_of_lt (by omega : M₁ < x₂)] at hpos
        simp at hpos
      have I1s := choose_tp2_strict hM x₂ hx hx2M
      have hc : 0 < (N - M₂).choose (n - x₁) * (N - M₁).choose (n - x₂) := by
        rw [Nat.pos_iff_ne_zero] at hpos ⊢
        simp only [ne_eq, mul_eq_zero, not_or] at hpos ⊢
        tauto
      calc M₁.choose x₂ * (N - M₁).choose (n - x₂) * (M₂.choose x₁ * (N - M₂).choose (n - x₁))
          = (M₁.choose x₂ * M₂.choose x₁) *
              ((N - M₂).choose (n - x₁) * (N - M₁).choose (n - x₂)) := by ring
        _ < (M₁.choose x₁ * M₂.choose x₂) *
              ((N - M₂).choose (n - x₁) * (N - M₁).choose (n - x₂)) :=
            mul_lt_mul_of_pos_right I1s hc
        _ ≤ (M₁.choose x₁ * M₂.choose x₂) *
              ((N - M₂).choose (n - x₂) * (N - M₁).choose (n - x₁)) := Nat.mul_le_mul le_rfl I2
        _ = M₁.choose x₁ * (N - M₁).choose (n - x₁) *
              (M₂.choose x₂ * (N - M₂).choose (n - x₂)) := by ring
  · have h0 : W N n M₁ x₂ = 0 := by simp [W, hx2]
    simp [h0]

/-- **Fact 1 (total positivity).** For `M₁ < M₂ ≤ N` and `x₁ < x₂`,
`P_{M₁}(x₂) P_{M₂}(x₁) ≤ P_{M₁}(x₁) P_{M₂}(x₂)`. -/
theorem pmf_tp2 (hM : M₁ < M₂) (hMN : M₂ ≤ N) (hx : x₁ < x₂) :
    pmf N n M₁ x₂ * pmf N n M₂ x₁ ≤ pmf N n M₁ x₁ * pmf N n M₂ x₂ := by
  have key : ∀ A a B b, pmf N n A a * pmf N n B b
      = ((W N n A a * W N n B b : ℕ) : ℝ) * ((N.choose n : ℝ)⁻¹) ^ 2 := by
    intro A a B b; simp only [pmf]; push_cast; ring
  rw [key, key]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (W_tp2 hM hMN hx).1) (sq_nonneg _)

/-- **Fact 1, strict part.** The inequality is strict when the left side is positive (which
forces all four probabilities to be positive). -/
theorem pmf_tp2_strict (hM : M₁ < M₂) (hMN : M₂ ≤ N) (hx : x₁ < x₂)
    (hpos : 0 < pmf N n M₁ x₂ * pmf N n M₂ x₁) :
    pmf N n M₁ x₂ * pmf N n M₂ x₁ < pmf N n M₁ x₁ * pmf N n M₂ x₂ := by
  have key : ∀ A a B b, pmf N n A a * pmf N n B b
      = ((W N n A a * W N n B b : ℕ) : ℝ) * ((N.choose n : ℝ)⁻¹) ^ 2 := by
    intro A a B b; simp only [pmf]; push_cast; ring
  rw [key] at hpos
  rw [key, key]
  have hk : (0 : ℝ) < ((N.choose n : ℝ)⁻¹) ^ 2 := by
    rcases (sq_nonneg ((N.choose n : ℝ)⁻¹)).eq_or_lt with h | h
    · rw [← h] at hpos; simp at hpos
    · exact h
  have hW : 0 < W N n M₁ x₂ * W N n M₂ x₁ :=
    Nat.pos_of_ne_zero fun h => by rw [h] at hpos; simp at hpos
  exact mul_lt_mul_of_pos_right (by exact_mod_cast (W_tp2 hM hMN hx).2 hW) hk

/-! ## 6. Fact 2: the one-step difference (eq. (27) of Bartroff–Lorden–Wang) -/

lemma choose_aux (K j : ℕ) :
    (K + 1) * K.choose j + j * (K + 1).choose j = (K + 1) * (K + 1).choose j := by
  by_cases hj : j ≤ K + 1
  · have h := Nat.choose_mul_succ_eq K j
    calc (K + 1) * K.choose j + j * (K + 1).choose j
        = K.choose j * (K + 1) + j * (K + 1).choose j := by ring
      _ = (K + 1).choose j * (K + 1 - j) + j * (K + 1).choose j := by rw [h]
      _ = (K + 1).choose j * ((K + 1 - j) + j) := by ring
      _ = (K + 1) * (K + 1).choose j := by rw [Nat.sub_add_cancel hj]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : K < j), Nat.choose_eq_zero_of_lt (by omega : K + 1 < j)]
    simp

/-- Pointwise recursion in `M`, for `x = y + 1 ≥ 1`:
`(N − M) w_{M+1}(x) + (n − x) w_M(x) = (N − M) w_M(x) + (n − x + 1) w_M(x − 1)`. -/
lemma W_succ_step (hM : M < N) (hy : y + 1 ≤ n) :
    (N - M) * W N n (M + 1) (y + 1) + (n - (y + 1)) * W N n M (y + 1)
      = (N - M) * W N n M (y + 1) + (n - y) * W N n M y := by
  obtain ⟨K, rfl⟩ : ∃ K, N = M + 1 + K := ⟨N - M - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = y + 1 + j := ⟨n - y - 1, by omega⟩
  have e1 : M + 1 + K - M = K + 1 := by omega
  have e2 : M + 1 + K - (M + 1) = K := by omega
  have e3 : y + 1 + j - (y + 1) = j := by omega
  have e4 : y + 1 + j - y = j + 1 := by omega
  simp only [W, hy, (show y ≤ y + 1 + j by omega), ite_true, e1, e2, e3, e4]
  have a1 : (K + 1) * K.choose j = (K + 1).choose (j + 1) * (j + 1) := Nat.add_one_mul_choose_eq K j
  have a2 := choose_aux K j
  rw [Nat.choose_succ_succ M y]
  calc (K + 1) * ((M.choose y + M.choose (y + 1)) * K.choose j)
        + j * (M.choose (y + 1) * (K + 1).choose j)
      = M.choose y * ((K + 1) * K.choose j)
        + M.choose (y + 1) * ((K + 1) * K.choose j + j * (K + 1).choose j) := by ring
    _ = M.choose y * ((K + 1).choose (j + 1) * (j + 1))
        + M.choose (y + 1) * ((K + 1) * (K + 1).choose j) := by rw [a2, a1]
    _ = (K + 1) * (M.choose (y + 1) * (K + 1).choose j)
        + (j + 1) * (M.choose y * (K + 1).choose (j + 1)) := by ring

/-- Pointwise recursion in `M` at `x = 0`: `(N − M) w_{M+1}(0) + n w_M(0) = (N − M) w_M(0)`. -/
lemma W_zero_step (hM : M < N) :
    (N - M) * W N n (M + 1) 0 + n * W N n M 0 = (N - M) * W N n M 0 := by
  obtain ⟨K, rfl⟩ : ∃ K, N = M + 1 + K := ⟨N - M - 1, by omega⟩
  have e1 : M + 1 + K - M = K + 1 := by omega
  have e2 : M + 1 + K - (M + 1) = K := by omega
  simp only [W, Nat.zero_le, ite_true, e1, e2, Nat.choose_zero_right, one_mul, Nat.sub_zero]
  exact choose_aux K n

/-- Pointwise form of Fact 2 for `x = y + 1`:
`(N − M)[P_{M+1}(x) − P_M(x)] = (n − x + 1) P_M(x − 1) − (n − x) P_M(x)`. -/
lemma pmf_succ_step (hM : M < N) (hy : y + 1 ≤ n) :
    ((N : ℝ) - M) * (pmf N n (M + 1) (y + 1) - pmf N n M (y + 1))
      = ((n : ℝ) - y) * pmf N n M y - ((n : ℝ) - (y + 1 : ℕ)) * pmf N n M (y + 1) := by
  have hc := congrArg (Nat.cast : ℕ → ℝ) (W_succ_step (N := N) hM hy)
  push_cast [Nat.cast_sub hM.le, Nat.cast_sub hy, Nat.cast_sub (show y ≤ n by omega)] at hc
  simp only [pmf]
  push_cast
  linear_combination (1 / (N.choose n : ℝ)) * hc

/-- Pointwise form of Fact 2 at `x = 0`: `(N − M)[P_{M+1}(0) − P_M(0)] = − n P_M(0)`. -/
lemma pmf_zero_step (hM : M < N) :
    ((N : ℝ) - M) * (pmf N n (M + 1) 0 - pmf N n M 0) = -((n : ℝ) * pmf N n M 0) := by
  have hc := congrArg (Nat.cast : ℕ → ℝ) (W_zero_step (N := N) (n := n) hM)
  push_cast [Nat.cast_sub hM.le] at hc
  simp only [pmf]
  linear_combination (1 / (N.choose n : ℝ)) * hc

/-- **Fact 2 (eq. (27) of Bartroff–Lorden–Wang), case `c = u + 1 ≥ 1`.** For `M < N` and
`u ≤ d ≤ n` (so `c = u + 1 ≤ d + 1`; the interval is empty when `d = u`),
`(N − M)[P_{M+1}([c, d]) − P_M([c, d])] = (n − c + 1) P_M(c − 1) − (n − d) P_M(d)`. -/
theorem prob_succ_sub (hM : M < N) (hud : u ≤ d) (hd : d ≤ n) :
    ((N : ℝ) - M) * (prob N n (M + 1) (Icc (u + 1) d) - prob N n M (Icc (u + 1) d))
      = ((n : ℝ) - u) * pmf N n M u - ((n : ℝ) - d) * pmf N n M d := by
  induction d, hud using Nat.le_induction with
  | base => simp [prob]
  | succ k hk ih =>
    have e : ∀ A, prob N n A (Icc (u + 1) (k + 1))
        = prob N n A (Icc (u + 1) k) + pmf N n A (k + 1) :=
      fun A => prob_Icc_right (by omega)
    have pt := pmf_succ_step (N := N) hM hd
    rw [e, e]
    linear_combination ih (by omega) + pt

/-- **Fact 2 (eq. (27)), case `c = 0`** (where `P_M(c − 1) = P_M(−1) = 0`): for `M < N` and
`d ≤ n`, `(N − M)[P_{M+1}([0, d]) − P_M([0, d])] = − (n − d) P_M(d)`. -/
theorem prob_succ_sub_zero (hM : M < N) (hd : d ≤ n) :
    ((N : ℝ) - M) * (prob N n (M + 1) (Icc 0 d) - prob N n M (Icc 0 d))
      = -(((n : ℝ) - d) * pmf N n M d) := by
  have e : ∀ A, prob N n A (Icc 0 d) = pmf N n A 0 + prob N n A (Icc (0 + 1) d) :=
    fun A => prob_Icc_left (Nat.zero_le d)
  have h1 := prob_succ_sub (N := N) (n := n) (u := 0) hM (Nat.zero_le d) hd
  have h0 := pmf_zero_step (N := N) (n := n) hM
  rw [e, e]
  push_cast at h1
  linear_combination h1 + h0

end HypergeomShift
