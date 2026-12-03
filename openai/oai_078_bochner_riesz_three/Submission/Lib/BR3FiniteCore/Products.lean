import Submission.Lib.BR3FiniteCore.Floor

/-!
# Product comparisons with actual marginals after simultaneous floors

Adapted from: here:o103
Written by session x0379 (Mathlib only), following the paper's finite core for
a point–parameter law (Section 7) and the zero-information lemma (Section 2).

* `likelihood_tail`: the mass where a law exceeds `e^v` times a reference law
  is at most `(KL + 1) / v`.
* `pair_product_of_floors`: on a retained set where the joint likelihood
  against a product of original marginals is at most `K` and both marginals
  have floors `δ`, the retained joint mass is at most `K δ⁻²` times the
  product of the retained marginals.
* `coord_product_of_floors`: the same for `k` coordinates conditional on a
  label, without counting the repeated label as an independent factor.
* `prefix_ratio_of_floors`: retained/original conditional masses of a nested
  child lie in `[δ, δ⁻¹]`.
* `tuple_product_of_floors`: products against arbitrary comparison weights
  become products of the actual retained marginals.
-/

namespace Submission.Lib.BR3FiniteCore

open Finset

section Likelihood

variable {Ω : Type*} [Fintype Ω]

/-- Markov's inequality for the log-likelihood: with
`D = ∑ π (log π - log Λ)`, the `π`-mass where `π > e^v Λ` is at most `(D+1)/v`. -/
theorem likelihood_tail (π Λ : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) (hΛ : ∀ ω, 0 ≤ Λ ω)
    (hΛ1 : ∑ ω, Λ ω ≤ 1) (hac : ∀ ω, Λ ω = 0 → π ω = 0) {v : ℝ} (hv : 0 < v) :
    ∑ ω ∈ univ.filter (fun ω => Real.exp v * Λ ω < π ω), π ω ≤
      ((∑ ω, π ω * (Real.log (π ω) - Real.log (Λ ω))) + 1) / v := by
  classical
  rw [le_div_iff₀ hv]
  -- pointwise lower bound for the log-likelihood terms
  have hpt : ∀ ω, (if Real.exp v * Λ ω < π ω then π ω else 0) * v - Λ ω ≤
      π ω * (Real.log (π ω) - Real.log (Λ ω)) := by
    intro ω
    by_cases h0 : π ω = 0
    · simp [h0, hΛ ω]
    have hπpos : 0 < π ω := lt_of_le_of_ne (hπ ω) (Ne.symm h0)
    have hΛpos : 0 < Λ ω := lt_of_le_of_ne (hΛ ω) (fun h => h0 (hac ω h.symm))
    have hlog : Real.log (π ω) - Real.log (Λ ω) = Real.log (π ω / Λ ω) := by
      rw [Real.log_div hπpos.ne' hΛpos.ne']
    rw [hlog]
    split_ifs with hbig
    · -- large ratio: the log exceeds v
      have hratio : Real.exp v < π ω / Λ ω := by rw [lt_div_iff₀ hΛpos]; exact hbig
      have hl : v < Real.log (π ω / Λ ω) := by
        rw [Real.lt_log_iff_exp_lt (div_pos hπpos hΛpos)]; exact hratio
      nlinarith [hΛ ω]
    · -- otherwise x log x ≥ x - 1 with x = π/Λ
      have hx : π ω / Λ ω - 1 ≤ π ω / Λ ω * Real.log (π ω / Λ ω) := by
        have h1 := Real.add_one_le_exp (-Real.log (π ω / Λ ω))
        have h2 : Real.exp (-Real.log (π ω / Λ ω)) = Λ ω / π ω := by
          rw [Real.exp_neg, Real.exp_log (div_pos hπpos hΛpos), inv_div]
        rw [h2] at h1
        have h3 : 0 < π ω / Λ ω := div_pos hπpos hΛpos
        have : π ω / Λ ω * (Λ ω / π ω) = 1 := by field_simp
        nlinarith
      have e : π ω * Real.log (π ω / Λ ω) = Λ ω * (π ω / Λ ω * Real.log (π ω / Λ ω)) := by
        field_simp
      rw [e]
      have : Λ ω * (π ω / Λ ω - 1) = π ω - Λ ω := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hx (hΛ ω), hπ ω]
  have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
  rw [sum_sub_distrib, ← sum_mul, ← sum_filter] at hsum
  linarith

end Likelihood

section Products

variable {Ω : Type*}

theorem fiberIn_le_of_subset {S : Type*} [DecidableEq S] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {T T' : Finset Ω} (h : T ⊆ T') (F : Ω → S) (v : S) : fiberIn p T F v ≤ fiberIn p T' F v :=
  fiberIn_mono hp h F v

/-- If a fiber has positive retained mass, some retained point lies in it. -/
theorem exists_of_fiberIn_pos {S : Type*} [DecidableEq S] {p : Ω → ℝ} {T : Finset Ω}
    {F : Ω → S} {v : S} (h : 0 < fiberIn p T F v) : ∃ ω ∈ T, F ω = v ∧ 0 < p ω := by
  by_contra hno
  push Not at hno
  have : fiberIn p T F v ≤ 0 := by
    unfold fiberIn
    refine sum_nonpos fun ω hω => ?_
    simp only [mem_filter] at hω
    exact hno ω hω.1 hω.2
  linarith

/-- Coarser fibers are heavier. -/
theorem fiberIn_le_fiberIn_comp {S S' : Type*} [DecidableEq S] [DecidableEq S'] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (T : Finset Ω) (F : Ω → S) (g : S → S') (v : S) :
    fiberIn p T F v ≤ fiberIn p T (fun ω => g (F ω)) (g v) := by
  unfold fiberIn
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => hp ω)
  intro ω hω
  simp only [mem_filter] at hω ⊢
  exact ⟨hω.1, by rw [hω.2]⟩

/-- Pair products with actual retained marginals. -/
theorem pair_product_of_floors {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (U T : Finset Ω) (hTU : T ⊆ U)
    (P : Ω → X) (θ : Ω → Y) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ)
    (hlik : ∀ ω ∈ T, 0 < p ω →
      fiberIn p U (fun ω => (P ω, θ ω)) (P ω, θ ω) ≤
        K * fiberIn p U P (P ω) * fiberIn p U θ (θ ω))
    (hfloorP : ∀ x, fiberIn p T P x = 0 ∨ δ * fiberIn p U P x ≤ fiberIn p T P x)
    (hfloorθ : ∀ t, fiberIn p T θ t = 0 ∨ δ * fiberIn p U θ t ≤ fiberIn p T θ t)
    (x : X) (t : Y) :
    fiberIn p T (fun ω => (P ω, θ ω)) (x, t) ≤
      K / δ ^ 2 * fiberIn p T P x * fiberIn p T θ t := by
  by_cases hpos : 0 < fiberIn p T (fun ω => (P ω, θ ω)) (x, t)
  · obtain ⟨ω, hωT, hωv, hωp⟩ := exists_of_fiberIn_pos hpos
    simp only [Prod.mk.injEq] at hωv
    obtain ⟨rfl, rfl⟩ := hωv
    have hP := fiberIn_le_fiberIn_comp hp T (fun ω => (P ω, θ ω)) Prod.fst (P ω, θ ω)
    have hθ := fiberIn_le_fiberIn_comp hp T (fun ω => (P ω, θ ω)) Prod.snd (P ω, θ ω)
    simp only at hP hθ
    have hPpos : 0 < fiberIn p T P (P ω) := hpos.trans_le hP
    have hθpos : 0 < fiberIn p T θ (θ ω) := hpos.trans_le hθ
    have fP : δ * fiberIn p U P (P ω) ≤ fiberIn p T P (P ω) :=
      (hfloorP (P ω)).resolve_left hPpos.ne'
    have fθ : δ * fiberIn p U θ (θ ω) ≤ fiberIn p T θ (θ ω) :=
      (hfloorθ (θ ω)).resolve_left hθpos.ne'
    have h1 : fiberIn p T (fun ω => (P ω, θ ω)) (P ω, θ ω) ≤
        fiberIn p U (fun ω => (P ω, θ ω)) (P ω, θ ω) := fiberIn_mono hp hTU _ _
    have h2 := hlik ω hωT hωp
    have hUP : 0 ≤ fiberIn p U P (P ω) := fiberIn_nonneg hp _ _ _
    have hUθ : 0 ≤ fiberIn p U θ (θ ω) := fiberIn_nonneg hp _ _ _
    have hprod : δ ^ 2 * (fiberIn p U P (P ω) * fiberIn p U θ (θ ω)) ≤
        fiberIn p T P (P ω) * fiberIn p T θ (θ ω) := by
      have := mul_le_mul fP fθ (mul_nonneg hδ.le hUθ) hPpos.le
      nlinarith
    have hδ2 : 0 < δ ^ 2 := by positivity
    calc fiberIn p T (fun ω => (P ω, θ ω)) (P ω, θ ω)
        ≤ K * fiberIn p U P (P ω) * fiberIn p U θ (θ ω) := h1.trans h2
      _ = K / δ ^ 2 * (δ ^ 2 * (fiberIn p U P (P ω) * fiberIn p U θ (θ ω))) := by
          field_simp
      _ ≤ K / δ ^ 2 * (fiberIn p T P (P ω) * fiberIn p T θ (θ ω)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  · have h0 : fiberIn p T (fun ω => (P ω, θ ω)) (x, t) ≤ 0 := not_lt.mp hpos
    have := fiberIn_nonneg hp T P x
    have := fiberIn_nonneg hp T θ t
    have : 0 ≤ K / δ ^ 2 * fiberIn p T P x * fiberIn p T θ t := by positivity
    linarith

/-- Coordinate products conditional on a label, with actual retained factors.
The label fiber of the reference appears to the power `1 - k`; it is not
counted again. -/
theorem coord_product_of_floors {Θ Q : Type*} [DecidableEq Θ] [DecidableEq Q] {k : ℕ}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (U T : Finset Ω) (hTU : T ⊆ U)
    (θ : Ω → Θ) (C : Fin k → Ω → Q) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ)
    (hlik : ∀ ω ∈ T, 0 < p ω →
      fiberIn p U (fun ω => (θ ω, fun j => C j ω)) (θ ω, fun j => C j ω) *
          fiberIn p U θ (θ ω) ^ (k - 1) ≤
        K * ∏ j, fiberIn p U (fun ω => (θ ω, C j ω)) (θ ω, C j ω))
    (hfloor : ∀ j t q, fiberIn p T (fun ω => (θ ω, C j ω)) (t, q) = 0 ∨
      δ * fiberIn p U (fun ω => (θ ω, C j ω)) (t, q) ≤ fiberIn p T (fun ω => (θ ω, C j ω)) (t, q))
    (t : Θ) (q : Fin k → Q) :
    fiberIn p T (fun ω => (θ ω, fun j => C j ω)) (t, q) * fiberIn p T θ t ^ (k - 1) ≤
      K / δ ^ k * ∏ j, fiberIn p T (fun ω => (θ ω, C j ω)) (t, q j) := by
  by_cases hpos : 0 < fiberIn p T (fun ω => (θ ω, fun j => C j ω)) (t, q)
  · obtain ⟨ω, hωT, hωv, hωp⟩ := exists_of_fiberIn_pos hpos
    simp only [Prod.mk.injEq] at hωv
    obtain ⟨rfl, rfl⟩ := hωv
    -- each coordinate fiber is positive, hence floored
    have hcoord : ∀ j, δ * fiberIn p U (fun ω => (θ ω, C j ω)) (θ ω, C j ω) ≤
        fiberIn p T (fun ω => (θ ω, C j ω)) (θ ω, C j ω) := by
      intro j
      have hle := fiberIn_le_fiberIn_comp hp T (fun ω => (θ ω, fun j => C j ω))
        (fun x => (x.1, x.2 j)) (θ ω, fun j => C j ω)
      simp only at hle
      exact (hfloor j _ _).resolve_left (hpos.trans_le hle).ne'
    have hprodU : δ ^ k * ∏ j, fiberIn p U (fun ω => (θ ω, C j ω)) (θ ω, C j ω) ≤
        ∏ j, fiberIn p T (fun ω => (θ ω, C j ω)) (θ ω, C j ω) := by
      rw [← Fin.prod_const k δ, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun j _ => mul_nonneg hδ.le (fiberIn_nonneg hp _ _ _))
        (fun j _ => hcoord j)
    have hθ : fiberIn p T θ (θ ω) ≤ fiberIn p U θ (θ ω) := fiberIn_mono hp hTU _ _
    have hθT : 0 ≤ fiberIn p T θ (θ ω) := fiberIn_nonneg hp _ _ _
    have h1 : fiberIn p T (fun ω => (θ ω, fun j => C j ω)) (θ ω, fun j => C j ω) ≤
        fiberIn p U (fun ω => (θ ω, fun j => C j ω)) (θ ω, fun j => C j ω) :=
      fiberIn_mono hp hTU _ _
    have hpow : fiberIn p T θ (θ ω) ^ (k - 1) ≤ fiberIn p U θ (θ ω) ^ (k - 1) :=
      pow_le_pow_left₀ hθT hθ _
    have h2 := hlik ω hωT hωp
    have hδk : 0 < δ ^ k := by positivity
    calc fiberIn p T (fun ω => (θ ω, fun j => C j ω)) (θ ω, fun j => C j ω) *
          fiberIn p T θ (θ ω) ^ (k - 1)
        ≤ fiberIn p U (fun ω => (θ ω, fun j => C j ω)) (θ ω, fun j => C j ω) *
          fiberIn p U θ (θ ω) ^ (k - 1) :=
          mul_le_mul h1 hpow (pow_nonneg hθT _) (fiberIn_nonneg hp _ _ _)
      _ ≤ K * ∏ j, fiberIn p U (fun ω => (θ ω, C j ω)) (θ ω, C j ω) := h2
      _ = K / δ ^ k * (δ ^ k * ∏ j, fiberIn p U (fun ω => (θ ω, C j ω)) (θ ω, C j ω)) := by
          field_simp
      _ ≤ K / δ ^ k * ∏ j, fiberIn p T (fun ω => (θ ω, C j ω)) (θ ω, C j ω) :=
          mul_le_mul_of_nonneg_left hprodU (by positivity)
  · have h0 : fiberIn p T (fun ω => (θ ω, fun j => C j ω)) (t, q) ≤ 0 := not_lt.mp hpos
    have hθT : 0 ≤ fiberIn p T θ t := fiberIn_nonneg hp _ _ _
    have hR : 0 ≤ K / δ ^ k * ∏ j, fiberIn p T (fun ω => (θ ω, C j ω)) (t, q j) :=
      mul_nonneg (by positivity) (prod_nonneg fun j _ => fiberIn_nonneg hp _ _ _)
    have : fiberIn p T (fun ω => (θ ω, fun j => C j ω)) (t, q) * fiberIn p T θ t ^ (k - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h0 (pow_nonneg hθT _)
    linarith

/-- Retained/original conditional masses of a nested child lie in `[δ, δ⁻¹]`. -/
theorem prefix_ratio_of_floors {A B : Type*} [DecidableEq A] [DecidableEq B]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (U T : Finset Ω) (hTU : T ⊆ U)
    (FB : Ω → B) (g : B → A) {δ : ℝ} (hδ : 0 < δ)
    (hfloorA : ∀ a, fiberIn p T (fun ω => g (FB ω)) a = 0 ∨
      δ * fiberIn p U (fun ω => g (FB ω)) a ≤ fiberIn p T (fun ω => g (FB ω)) a)
    (hfloorB : ∀ b, fiberIn p T FB b = 0 ∨ δ * fiberIn p U FB b ≤ fiberIn p T FB b)
    (b : B) (hb : 0 < fiberIn p T FB b) :
    δ * (fiberIn p U FB b * fiberIn p T (fun ω => g (FB ω)) (g b)) ≤
        fiberIn p T FB b * fiberIn p U (fun ω => g (FB ω)) (g b) ∧
      fiberIn p T FB b * fiberIn p U (fun ω => g (FB ω)) (g b) * δ ≤
        fiberIn p U FB b * fiberIn p T (fun ω => g (FB ω)) (g b) := by
  have hA := fiberIn_le_fiberIn_comp hp T FB g b
  have hApos : 0 < fiberIn p T (fun ω => g (FB ω)) (g b) := hb.trans_le hA
  have fA := (hfloorA (g b)).resolve_left hApos.ne'
  have fB := (hfloorB b).resolve_left hb.ne'
  have hBU : fiberIn p T FB b ≤ fiberIn p U FB b := fiberIn_mono hp hTU _ _
  have hAU : fiberIn p T (fun ω => g (FB ω)) (g b) ≤ fiberIn p U (fun ω => g (FB ω)) (g b) :=
    fiberIn_mono hp hTU _ _
  constructor
  · -- δ p_B r_A ≤ r_B p_A  since δ p_B ≤ r_B and r_A ≤ p_A
    have := mul_le_mul fB hAU hApos.le (fiberIn_nonneg hp T FB b)
    nlinarith
  · -- r_B p_A δ ≤ p_B r_A  since r_B ≤ p_B and δ p_A ≤ r_A
    have := mul_le_mul hBU fA (mul_nonneg hδ.le (fiberIn_nonneg hp _ _ _))
      (fiberIn_nonneg hp U FB b)
    nlinarith

/-- Tuple products with actual retained marginals (the paper's simultaneous
replacement by actual marginals): if the reference-side joint mass of a tuple
is at most `A` times a product of comparison weights, and every coordinate has
floors against its comparison weight, then the retained joint mass is at most
`A δ⁻ᵏ` times the product of the retained coordinate masses. -/
theorem tuple_product_of_floors {S : Type*} [DecidableEq S] {k : ℕ}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (U T : Finset Ω) (hTU : T ⊆ U)
    (G : Fin k → Ω → S) (w : Fin k → S → ℝ) (hw : ∀ j s, 0 ≤ w j s) {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ)
    (hcomp : ∀ ω ∈ T, 0 < p ω →
      fiberIn p U (fun ω => fun j => G j ω) (fun j => G j ω) ≤ A * ∏ j, w j (G j ω))
    (hfloor : ∀ j s, fiberIn p T (G j) s = 0 ∨ δ * w j s ≤ fiberIn p T (G j) s)
    (g : Fin k → S) :
    fiberIn p T (fun ω => fun j => G j ω) g ≤ A / δ ^ k * ∏ j, fiberIn p T (G j) (g j) := by
  by_cases hpos : 0 < fiberIn p T (fun ω => fun j => G j ω) g
  · obtain ⟨ω, hωT, rfl, hωp⟩ := exists_of_fiberIn_pos hpos
    have hcoord : ∀ j, δ * w j (G j ω) ≤ fiberIn p T (G j) (G j ω) := by
      intro j
      have hle := fiberIn_le_fiberIn_comp hp T (fun ω => fun j => G j ω) (fun x => x j)
        (fun j => G j ω)
      simp only at hle
      exact (hfloor j _).resolve_left (hpos.trans_le hle).ne'
    have hprod : δ ^ k * ∏ j, w j (G j ω) ≤ ∏ j, fiberIn p T (G j) (G j ω) := by
      rw [← Fin.prod_const k δ, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun j _ => mul_nonneg hδ.le (hw _ _)) (fun j _ => hcoord j)
    have h1 : fiberIn p T (fun ω => fun j => G j ω) (fun j => G j ω) ≤
        fiberIn p U (fun ω => fun j => G j ω) (fun j => G j ω) := fiberIn_mono hp hTU _ _
    have hδk : 0 < δ ^ k := by positivity
    calc fiberIn p T (fun ω => fun j => G j ω) (fun j => G j ω)
        ≤ A * ∏ j, w j (G j ω) := h1.trans (hcomp ω hωT hωp)
      _ = A / δ ^ k * (δ ^ k * ∏ j, w j (G j ω)) := by field_simp
      _ ≤ A / δ ^ k * ∏ j, fiberIn p T (G j) (G j ω) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
  · have h0 : fiberIn p T (fun ω => fun j => G j ω) g ≤ 0 := not_lt.mp hpos
    have : 0 ≤ A / δ ^ k * ∏ j, fiberIn p T (G j) (g j) :=
      mul_nonneg (by positivity) (prod_nonneg fun j _ => fiberIn_nonneg hp _ _ _)
    linarith

end Products

end Submission.Lib.BR3FiniteCore
