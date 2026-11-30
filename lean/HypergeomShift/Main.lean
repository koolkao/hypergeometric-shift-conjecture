/-
The Bartroff–Lorden–Wang one-point shift conjecture: the proof.

Follows NOTE.md, Section 3: Fact 3 (exchange; Lemma B.4 of the paper), Fact 4 (Lemma B.5 of the
paper), the Key Lemma, Theorem 1 (a) and (b), and Corollary 2 (the conjecture).
-/
import HypergeomShift.Basic

namespace HypergeomShift

open Finset

variable {N n M M' M'' x y u v d a b a' b' : ℕ} {α : ℝ} {S : Finset ℕ}

/-! ## Fact 3 (exchange; Lemma B.4 of Bartroff–Lorden–Wang) -/

/-- **Fact 3.** If `S` is `P_M`-maximizing, `x ∈ S` and `y ∈ [n] \ S`, then `P_M(x) ≥ P_M(y)`.
(`P_M(x) > 0` is part of the definition of maximizing.) -/
theorem exchange (hS : IsMaximizing N n M S) (hx : x ∈ S) (hy : y ≤ n) (hyS : y ∉ S) :
    pmf N n M y ≤ pmf N n M x := by
  obtain ⟨hsub, -, hmax⟩ := hS
  have hye : y ∉ S.erase x := fun h => hyS (mem_of_mem_erase h)
  have hT := hmax (insert y (S.erase x))
    (by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_range.2 (by omega)
      · exact hsub (mem_of_mem_erase hz))
    (by
      rw [card_insert_of_notMem hye, card_erase_of_mem hx]
      have := card_pos.mpr ⟨x, hx⟩
      omega)
  have h1 : prob N n M (insert y (S.erase x)) = pmf N n M y + prob N n M (S.erase x) := by
    unfold prob; exact sum_insert hye
  have h2 : prob N n M (S.erase x) + pmf N n M x = prob N n M S := by
    unfold prob; exact sum_erase_add _ _ hx
  linarith

/-! ## Fact 4 (Lemma B.5 of Bartroff–Lorden–Wang) -/

/-- **Fact 4 (Lemma B.5).** Let `M' < M ≤ N`, let `[a', b']` be a nonempty `P_{M'}`-maximizing
interval and `[a, b]` a nonempty `P_M`-maximizing interval. If `a < a'` then `b ≥ b'`. -/
theorem lemma_B5 (hM : M' < M) (hMN : M ≤ N)
    (h' : IsMaximizing N n M' (Icc a' b')) (h : IsMaximizing N n M (Icc a b))
    (hab' : a' ≤ b') (hab : a ≤ b) (haa : a < a') : b' ≤ b := by
  by_contra hb
  push Not at hb
  have ha_mem : a ∈ Icc a b := mem_Icc.2 ⟨le_rfl, hab⟩
  have hb_mem : b' ∈ Icc a' b' := mem_Icc.2 ⟨hab', le_rfl⟩
  have ha_n : a ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (h.1 ha_mem))
  have hb_n : b' ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (h'.1 hb_mem))
  have e1 : pmf N n M b' ≤ pmf N n M a :=
    exchange h ha_mem hb_n (by simp only [mem_Icc]; omega)
  have e2 : pmf N n M' a ≤ pmf N n M' b' :=
    exchange h' hb_mem ha_n (by simp only [mem_Icc]; omega)
  have p1 : 0 < pmf N n M a := h.2.1 a ha_mem
  have p2 : 0 < pmf N n M' b' := h'.2.1 b' hb_mem
  have tp := pmf_tp2_strict (n := n) (x₁ := a) (x₂ := b') hM hMN (by omega) (mul_pos p2 p1)
  have le : pmf N n M' a * pmf N n M b' ≤ pmf N n M' b' * pmf N n M a :=
    mul_le_mul e2 e1 pmf_nonneg p2.le
  linarith

/-! ## The Key Lemma -/

/-- One step of the monotonicity in `M` of `P_M([u + 1, d])`. -/
lemma mono_step (hM : M'' < M) (hMN : M ≤ N) (hud : u ≤ d) (hd : d ≤ n)
    (hu : 0 < pmf N n M u) (h : d = n ∨ pmf N n M d ≤ pmf N n M u) :
    prob N n M'' (Icc (u + 1) d) ≤ prob N n (M'' + 1) (Icc (u + 1) d) := by
  have id := prob_succ_sub (N := N) (n := n) (M := M'') (u := u) (d := d) (by omega) hud hd
  have hNM : (0 : ℝ) < (N : ℝ) - M'' := by
    have : (M'' : ℝ) < N := by exact_mod_cast (by omega : M'' < N)
    linarith
  have hnd : (0 : ℝ) ≤ (n : ℝ) - d := by
    have : (d : ℝ) ≤ n := by exact_mod_cast hd
    linarith
  have hdu : (0 : ℝ) ≤ (d : ℝ) - u := by
    have : (u : ℝ) ≤ d := by exact_mod_cast hud
    linarith
  have pu : 0 ≤ pmf N n M'' u := pmf_nonneg
  have rhs : 0 ≤ ((n : ℝ) - u) * pmf N n M'' u - ((n : ℝ) - d) * pmf N n M'' d := by
    rcases h with hdn | h
    · have h0 : (n : ℝ) - d = 0 := by rw [hdn]; simp
      have : 0 ≤ ((d : ℝ) - u) * pmf N n M'' u := mul_nonneg hdu pu
      rw [h0, zero_mul, sub_zero]
      have e : (n : ℝ) = d := by rw [hdn]
      rwa [e]
    · have hle : pmf N n M'' d ≤ pmf N n M'' u := by
        rcases hud.eq_or_lt with rfl | hlt
        · exact le_rfl
        · have tp := pmf_tp2 (n := n) (x₁ := u) (x₂ := d) hM hMN hlt
          have h2 : pmf N n M'' u * pmf N n M d ≤ pmf N n M'' u * pmf N n M u :=
            mul_le_mul_of_nonneg_left h pu
          exact le_of_mul_le_mul_right (tp.trans h2) hu
      nlinarith [mul_nonneg hnd (sub_nonneg.2 hle), mul_nonneg hdu pu]
  rw [← id] at rhs
  by_contra hneg
  push Not at hneg
  nlinarith [mul_pos hNM (sub_pos.2 hneg)]

/-- `M ↦ P_M([u + 1, d])` is nondecreasing up to `M`, when `P_M(u) > 0` and either `d = n` or
`P_M(d) ≤ P_M(u)`. -/
lemma mono (hM : M' ≤ M) (hMN : M ≤ N) (hud : u ≤ d) (hd : d ≤ n)
    (hu : 0 < pmf N n M u) (h : d = n ∨ pmf N n M d ≤ pmf N n M u) :
    prob N n M' (Icc (u + 1) d) ≤ prob N n M (Icc (u + 1) d) := by
  have key : ∀ k, M' + k ≤ M →
      prob N n M' (Icc (u + 1) d) ≤ prob N n (M' + k) (Icc (u + 1) d) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans
        (mono_step (M'' := M' + k) (by omega) hMN hud hd hu h)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  exact key k le_rfl

/-- **Key Lemma.** Let `M' < M ≤ N` and `u ≤ v ≤ n` with `P_M(u) > 0` and
`P_M(u) ≥ P_M(v + 1)`. Then `P_M([u, v]) ≥ P_{M'}([u + 1, v + 1])`. -/
theorem key_lemma (hM : M' < M) (hMN : M ≤ N) (huv : u ≤ v) (hv : v ≤ n)
    (hu : 0 < pmf N n M u) (h : pmf N n M (v + 1) ≤ pmf N n M u) :
    prob N n M' (Icc (u + 1) (v + 1)) ≤ prob N n M (Icc u v) := by
  have right : ∀ A, prob N n A (Icc (u + 1) (v + 1))
      = prob N n A (Icc (u + 1) v) + pmf N n A (v + 1) :=
    fun A => prob_Icc_right (by omega)
  have left : prob N n M (Icc u v) = pmf N n M u + prob N n M (Icc (u + 1) v) :=
    prob_Icc_left huv
  rcases Nat.lt_or_ge v n with hvn | hvn
  · have m := mono (N := N) (n := n) (u := u) (d := v + 1) hM.le hMN (by omega) hvn hu (Or.inr h)
    rw [right M] at m
    linarith
  · have hv' : v = n := le_antisymm hv hvn
    have z : pmf N n M' (v + 1) = 0 := pmf_eq_zero_of_gt (by omega)
    have m := mono (N := N) (n := n) (u := u) (d := v) hM.le hMN huv hv hu (Or.inl hv')
    rw [right M', z]
    linarith

/-! ## Theorem 1 -/

/-- A set of probability at least `1 − α > 0` is nonempty; for an interval, `a ≤ b`. -/
lemma Icc_nonempty_of_level (hα : α < 1) (h : 1 - α ≤ prob N n M (Icc a b)) : a ≤ b := by
  by_contra hab
  rw [Finset.Icc_eq_empty (by omega)] at h
  simp [prob] at h
  linarith

/-- **Theorem 1(a).** Let `α < 1` and `M' < M ≤ N`. If `[a', b']` is a level-`α`,
`P_{M'}`-maximizing interval for `M'` and `[a, b]` is an `α` max optimal interval for `M`, then
`a ≥ a' − 1`. -/
theorem main_a (hα : α < 1) (hM : M' < M) (hMN : M ≤ N)
    (hlev : IsLevel N n α M' (Icc a' b')) (hmax : IsMaximizing N n M' (Icc a' b'))
    (hopt : IsAlphaMaxOptimal N n α M (Icc a b)) : a' ≤ a + 1 := by
  obtain ⟨⟨hsub, hge, hmin⟩, hmaxM⟩ := hopt
  have hab : a ≤ b := Icc_nonempty_of_level hα hge
  have hab' : a' ≤ b' := Icc_nonempty_of_level hα hlev.2
  by_contra hc
  push Not at hc
  have hb : b' ≤ b := lemma_B5 hM hMN hmax hmaxM hab' hab (by omega)
  have hbn : b ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (hsub (mem_Icc.2 ⟨hab, le_rfl⟩)))
  have hu_mem : a + 1 ∈ Icc a b := mem_Icc.2 ⟨by omega, by omega⟩
  have hu : 0 < pmf N n M (a + 1) := hmaxM.2.1 _ hu_mem
  have hv : pmf N n M (b + 1) ≤ pmf N n M (a + 1) := by
    rcases Nat.lt_or_ge b n with hlt | hge'
    · exact exchange hmaxM hu_mem (by omega) (by simp)
    · rw [pmf_eq_zero_of_gt (by omega)]; exact hu.le
  have k := key_lemma (N := N) (n := n) (u := a + 1) (v := b) hM hMN (by omega) hbn hu hv
  have s : prob N n M' (Icc a' b') ≤ prob N n M' (Icc (a + 1 + 1) (b + 1)) :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) (by omega))
      (fun _ _ _ => pmf_nonneg)
  have c := hmin (Icc (a + 1) b) ((Icc_subset_Icc (by omega) le_rfl).trans hsub)
    (by simp only [Nat.card_Icc]; omega)
  linarith [hlev.2]

/-! ### Reflection `x ↦ n − x`, `M ↦ N − M` -/

/-- The reflected set `n − S = {n − s : s ∈ S}`. -/
def reflect (n : ℕ) (S : Finset ℕ) : Finset ℕ := S.image fun x => n - x

lemma W_reflect (hM : M ≤ N) (hx : x ≤ n) : W N n (N - M) (n - x) = W N n M x := by
  simp only [W, hx, Nat.sub_le, ite_true, Nat.sub_sub_self hM, Nat.sub_sub_self hx]
  exact Nat.mul_comm _ _

lemma pmf_reflect (hM : M ≤ N) (hx : x ≤ n) : pmf N n (N - M) (n - x) = pmf N n M x := by
  simp only [pmf, W_reflect hM hx]

lemma reflect_subset : reflect n S ⊆ range (n + 1) := by
  intro z hz
  obtain ⟨x, -, rfl⟩ := mem_image.1 hz
  exact mem_range.2 (by omega)

lemma reflect_injOn (hS : S ⊆ range (n + 1)) : Set.InjOn (fun x => n - x) (S : Set ℕ) := by
  intro x hx y hy hxy
  have hx' := mem_range.1 (hS (mem_coe.1 hx))
  have hy' := mem_range.1 (hS (mem_coe.1 hy))
  simp only at hxy
  omega

lemma card_reflect (hS : S ⊆ range (n + 1)) : (reflect n S).card = S.card :=
  card_image_of_injOn (reflect_injOn hS)

lemma reflect_reflect (hS : S ⊆ range (n + 1)) : reflect n (reflect n S) = S := by
  ext z
  simp only [reflect, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have := mem_range.1 (hS hx)
    rwa [Nat.sub_sub_self (by omega)]
  · intro hz
    have := mem_range.1 (hS hz)
    exact ⟨n - z, ⟨z, hz, rfl⟩, Nat.sub_sub_self (by omega)⟩

/-- `P_{N−M}(n − S) = P_M(S)` for `S ⊆ [n]`. -/
lemma prob_reflect (hM : M ≤ N) (hS : S ⊆ range (n + 1)) :
    prob N n (N - M) (reflect n S) = prob N n M S := by
  unfold prob reflect
  rw [sum_image (reflect_injOn hS)]
  refine sum_congr rfl fun x hx => ?_
  exact pmf_reflect hM (Nat.lt_succ_iff.1 (mem_range.1 (hS hx)))

/-- `P_{N−M}(T) = P_M(n − T)` for `T ⊆ [n]`. -/
lemma prob_reflect' (hM : M ≤ N) {T : Finset ℕ} (hT : T ⊆ range (n + 1)) :
    prob N n (N - M) T = prob N n M (reflect n T) := by
  have := prob_reflect (N := N) (n := n) hM (S := reflect n T) reflect_subset
  rwa [reflect_reflect hT] at this

lemma reflect_Icc (hab : a ≤ b) (hb : b ≤ n) : reflect n (Icc a b) = Icc (n - b) (n - a) := by
  ext z
  simp only [reflect, mem_image, mem_Icc]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨n - z, ⟨by omega, by omega⟩, by omega⟩

lemma IsLevel.reflect (hM : M ≤ N) (h : IsLevel N n α M S) :
    IsLevel N n α (N - M) (reflect n S) :=
  ⟨reflect_subset, by rw [prob_reflect hM h.1]; exact h.2⟩

lemma IsAlphaOptimal.reflect (hM : M ≤ N) (h : IsAlphaOptimal N n α M S) :
    IsAlphaOptimal N n α (N - M) (reflect n S) := by
  obtain ⟨hsub, hge, hmin⟩ := h
  refine ⟨reflect_subset, by rw [prob_reflect hM hsub]; exact hge, fun T hT hcard => ?_⟩
  rw [prob_reflect' hM hT]
  exact hmin _ reflect_subset (by rw [card_reflect hT]; rwa [card_reflect hsub] at hcard)

lemma IsMaximizing.reflect (hM : M ≤ N) (h : IsMaximizing N n M S) :
    IsMaximizing N n (N - M) (reflect n S) := by
  obtain ⟨hsub, hpos, hmax⟩ := h
  refine ⟨reflect_subset, fun z hz => ?_, fun T hT hcard => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    rw [pmf_reflect hM (Nat.lt_succ_iff.1 (mem_range.1 (hsub hx)))]
    exact hpos x hx
  · rw [prob_reflect' hM hT, prob_reflect hM hsub]
    exact hmax _ reflect_subset (by rw [card_reflect hT, hcard, card_reflect hsub])

/-- **Theorem 1(b).** Let `α < 1` and `M' < M ≤ N`. If `[a', b']` is an `α` max optimal interval
for `M'` and `[a, b]` is a level-`α`, `P_M`-maximizing interval for `M`, then `b' ≤ b + 1`. -/
theorem main_b (hα : α < 1) (hM : M' < M) (hMN : M ≤ N)
    (hopt : IsAlphaMaxOptimal N n α M' (Icc a' b'))
    (hlev : IsLevel N n α M (Icc a b)) (hmax : IsMaximizing N n M (Icc a b)) : b' ≤ b + 1 := by
  have hM'N : M' ≤ N := by omega
  have hab : a ≤ b := Icc_nonempty_of_level hα hlev.2
  have hab' : a' ≤ b' := Icc_nonempty_of_level hα hopt.1.2.1
  have hbn : b ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (hlev.1 (mem_Icc.2 ⟨hab, le_rfl⟩)))
  have hbn' : b' ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (hopt.1.1 (mem_Icc.2 ⟨hab', le_rfl⟩)))
  have r1 := hlev.reflect hMN
  have r2 := hmax.reflect hMN
  have r3 : IsAlphaMaxOptimal N n α (N - M') (reflect n (Icc a' b')) :=
    ⟨hopt.1.reflect hM'N, hopt.2.reflect hM'N⟩
  rw [reflect_Icc hab hbn] at r1 r2
  rw [reflect_Icc hab' hbn'] at r3
  have key := main_a (N := N) (n := n) hα (by omega : N - M < N - M') (Nat.sub_le N M') r1 r2 r3
  omega

/-- **Theorem 1**, as stated in NOTE.md. Let `N ≥ 1`, `1 ≤ n ≤ N`, `α ∈ (0, 1)` and
`0 ≤ M' < M ≤ N`.

(a) If `[a', b']` is a level-`α`, `P_{M'}`-maximizing interval for `M'`, and `[a, b]` is an `α` max
optimal interval for `M`, then `a ≥ a' − 1`.

(b) If `[a', b']` is an `α` max optimal interval for `M'`, and `[a, b]` is a level-`α`,
`P_M`-maximizing interval for `M`, then `b' ≤ b + 1`.

(The hypotheses `N ≥ 1`, `1 ≤ n ≤ N` and `α > 0` are those of the paper; the proof does not use
them, see `main_a` and `main_b`.) -/
theorem one_point_shift (_hN : 1 ≤ N) (_hn : 1 ≤ n) (_hnN : n ≤ N) (_hα0 : 0 < α) (hα1 : α < 1)
    (hM : M' < M) (hMN : M ≤ N) :
    (IsLevel N n α M' (Icc a' b') → IsMaximizing N n M' (Icc a' b') →
        IsAlphaMaxOptimal N n α M (Icc a b) → a' ≤ a + 1) ∧
    (IsAlphaMaxOptimal N n α M' (Icc a' b') → IsLevel N n α M (Icc a b) →
        IsMaximizing N n M (Icc a b) → b' ≤ b + 1) :=
  ⟨fun h1 h2 h3 => main_a hα1 hM hMN h1 h2 h3, fun h1 h2 h3 => main_b hα1 hM hMN h1 h2 h3⟩

/-! ## Corollary 2: the conjecture -/

lemma IsAlphaMaxOptimal.isLevel (h : IsAlphaMaxOptimal N n α M S) : IsLevel N n α M S :=
  ⟨h.1.1, h.1.2.1⟩

/-- Pairwise form of the conjecture: in an `α` max optimal collection `{[a_M, b_M] : M ∈ 𝓜}`,
`a_{M'} ≤ a_M + 1` and `b_{M'} ≤ b_M + 1` whenever `M' ≤ M`. -/
theorem endpoints_pairwise (hα : α < 1) {𝓜 : Finset ℕ} (h𝓜 : ∀ M ∈ 𝓜, M ≤ N) {a b : ℕ → ℕ}
    (hopt : ∀ M ∈ 𝓜, IsAlphaMaxOptimal N n α M (Icc (a M) (b M)))
    {M' M : ℕ} (hM' : M' ∈ 𝓜) (hM : M ∈ 𝓜) (hle : M' ≤ M) :
    a M' ≤ a M + 1 ∧ b M' ≤ b M + 1 := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · exact ⟨main_a hα hlt (h𝓜 M hM) (hopt M' hM').isLevel (hopt M' hM').2 (hopt M hM),
      main_b hα hlt (h𝓜 M hM) (hopt M' hM') (hopt M hM).isLevel (hopt M hM).2⟩

/-- `ā_M = max {a_{M'} : M' ∈ 𝓜, M' ≤ M}` (eq. (3) of the paper), for `M ∈ 𝓜`. -/
def aBar (𝓜 : Finset ℕ) (a : ℕ → ℕ) (M : ℕ) (hM : M ∈ 𝓜) : ℕ :=
  (𝓜.filter (· ≤ M)).sup' ⟨M, mem_filter.2 ⟨hM, le_rfl⟩⟩ a

/-- `b̲_M = min {b_{M'} : M' ∈ 𝓜, M' ≥ M}` (eq. (3) of the paper), for `M ∈ 𝓜`. -/
def bLow (𝓜 : Finset ℕ) (b : ℕ → ℕ) (M : ℕ) (hM : M ∈ 𝓜) : ℕ :=
  (𝓜.filter (M ≤ ·)).inf' ⟨M, mem_filter.2 ⟨hM, le_rfl⟩⟩ b

/-- **Corollary 2 (the conjecture of Bartroff, Lorden and Wang).** For every `α < 1`, every finite
set `𝓜 ⊆ [N]` (in particular every set of consecutive integers) and every `α` max optimal
collection `{[a_M, b_M] : M ∈ 𝓜}`, the shifts `ā_M − a_M` and `b_M − b̲_M` of their Theorem 3.1
are `0` or `1`:

`a_M ≤ ā_M ≤ a_M + 1` and `b̲_M ≤ b_M ≤ b̲_M + 1` for all `M ∈ 𝓜`. -/
theorem shifts_le_one (hα : α < 1) (𝓜 : Finset ℕ) (h𝓜 : ∀ M ∈ 𝓜, M ≤ N) (a b : ℕ → ℕ)
    (hopt : ∀ M ∈ 𝓜, IsAlphaMaxOptimal N n α M (Icc (a M) (b M))) (M : ℕ) (hM : M ∈ 𝓜) :
    (a M ≤ aBar 𝓜 a M hM ∧ aBar 𝓜 a M hM ≤ a M + 1) ∧
    (bLow 𝓜 b M hM ≤ b M ∧ b M ≤ bLow 𝓜 b M hM + 1) := by
  have hmemA : M ∈ 𝓜.filter (· ≤ M) := mem_filter.2 ⟨hM, le_rfl⟩
  have hmemB : M ∈ 𝓜.filter (M ≤ ·) := mem_filter.2 ⟨hM, le_rfl⟩
  refine ⟨⟨le_sup' a hmemA, ?_⟩, ⟨inf'_le b hmemB, ?_⟩⟩
  · refine sup'_le _ _ fun M' hM' => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hM'
    exact (endpoints_pairwise hα h𝓜 hopt h1 hM h2).1
  · obtain ⟨M'', hM'', heq⟩ := exists_mem_eq_inf' ⟨M, hmemB⟩ b
    obtain ⟨h1, h2⟩ := mem_filter.1 hM''
    unfold bLow
    rw [heq]
    exact (endpoints_pairwise hα h𝓜 hopt hM h1 h2).2

/-- **Corollary 2 in the paper's setting**: `N ≥ 1`, `1 ≤ n ≤ N`, `α ∈ (0, 1)`, `𝓜 = {lo, …, hi}`
a set of consecutive integers in `[N]`. The two shifts of Theorem 3.1, `ā_M − a_M` and
`b_M − b̲_M`, are at most `1` (and are nonnegative: `a_M ≤ ā_M`, `b̲_M ≤ b_M`). -/
theorem conjecture (_hN : 1 ≤ N) (_hn : 1 ≤ n) (_hnN : n ≤ N) (_hα0 : 0 < α) (hα1 : α < 1)
    (lo hi : ℕ) (hhi : hi ≤ N) (a b : ℕ → ℕ)
    (hopt : ∀ M ∈ Icc lo hi, IsAlphaMaxOptimal N n α M (Icc (a M) (b M)))
    (M : ℕ) (hM : M ∈ Icc lo hi) :
    a M ≤ aBar (Icc lo hi) a M hM ∧ aBar (Icc lo hi) a M hM - a M ≤ 1 ∧
    bLow (Icc lo hi) b M hM ≤ b M ∧ b M - bLow (Icc lo hi) b M hM ≤ 1 := by
  have h := shifts_le_one (N := N) (n := n) hα1 (Icc lo hi)
    (fun M hM => (mem_Icc.1 hM).2.trans hhi) a b hopt M hM
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨h1, by omega, h3, by omega⟩

end HypergeomShift
