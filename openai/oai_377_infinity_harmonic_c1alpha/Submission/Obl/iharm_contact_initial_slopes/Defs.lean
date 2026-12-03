import Mathlib
import Submission.Seed.IHarm.Vocabulary

/-!
# Quadratic envelopes and subquadratic growth (shared definitions for o019)

`Penv r f z` and `Menv r f z` are the forward and backward quadratic envelopes, spelled exactly
as in the frozen statement of o019. `SubquadGrowth f S` says that `f` has subquadratic spatial
growth, uniformly for times in `S` on bounded time ranges. Under this growth the ranges in the
envelopes are bounded, so `le_Penv`, `Penv_le`, `Menv_le`, `le_Menv` describe them as a
genuine supremum and infimum.
-/

open Filter Set
open scoped Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.iharm_contact_initial_slopes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The forward envelope `P_r f (x, t) = sup_y (f (y, t + r) - ‖y - x‖² / (2r))`. -/
noncomputable def Penv (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) : ℝ :=
  sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))

/-- The backward envelope `M_r f (x, t) = inf_y (f (y, t - r) + ‖y - x‖² / (2r))`. -/
noncomputable def Menv (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) : ℝ :=
  sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))

/-- Subquadratic spatial growth for times in `S`, uniformly on bounded time ranges. -/
def SubquadGrowth (f : E × ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ T : ℝ, ∃ A : ℝ, ∀ (y : E) (t : ℝ), t ∈ S → |t| ≤ T →
    |f (y, t)| ≤ A + δ * ‖y‖ ^ 2

lemma SubquadGrowth.mono {f : E × ℝ → ℝ} {S S' : Set ℝ} (hf : SubquadGrowth f S)
    (h : S' ⊆ S) : SubquadGrowth f S' := by
  intro δ hδ T
  obtain ⟨A, hA⟩ := hf δ hδ T
  exact ⟨A, fun y t ht hT => hA y t (h ht) hT⟩

/-- A function squeezed between two functions of subquadratic growth has subquadratic growth. -/
lemma SubquadGrowth.of_le_of_le {f g h : E × ℝ → ℝ} {S : Set ℝ} (hg : SubquadGrowth g S)
    (hh : SubquadGrowth h S) (hgf : ∀ y t, t ∈ S → g (y, t) ≤ f (y, t))
    (hfh : ∀ y t, t ∈ S → f (y, t) ≤ h (y, t)) : SubquadGrowth f S := by
  intro δ hδ T
  obtain ⟨A, hA⟩ := hg δ hδ T
  obtain ⟨B, hB⟩ := hh δ hδ T
  refine ⟨max A B, fun y t ht hT => ?_⟩
  have h1 := hA y t ht hT
  have h2 := hB y t ht hT
  have h3 := hgf y t ht
  have h4 := hfh y t ht
  rw [abs_le] at h1 h2 ⊢
  constructor
  · nlinarith [le_max_left A B, le_max_right A B]
  · nlinarith [le_max_left A B, le_max_right A B]

/-- Adding a function of time bounded on bounded time ranges preserves subquadratic growth. -/
lemma SubquadGrowth.add_time {f : E × ℝ → ℝ} {S : Set ℝ} (hf : SubquadGrowth f S) (c : ℝ) :
    SubquadGrowth (fun z => f z + c * z.2) S := by
  intro δ hδ T
  obtain ⟨A, hA⟩ := hf δ hδ T
  refine ⟨A + |c| * |T|, fun y t ht hT => ?_⟩
  have h1 := hA y t ht hT
  have h2 : |c * t| ≤ |c| * |T| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hT.trans (le_abs_self T)) (abs_nonneg c)
  calc |f (y, t) + c * (y, t).2| ≤ |f (y, t)| + |c * t| := abs_add_le _ _
    _ ≤ A + δ * ‖y‖ ^ 2 + |c| * |T| := add_le_add h1 h2
    _ = A + |c| * |T| + δ * ‖y‖ ^ 2 := by ring

/-- The frozen logarithmic box bound gives subquadratic growth at all times. -/
theorem subquadGrowth_of_log_bound {f : E × ℝ → ℝ} {G : ℝ} (hG : 0 < G)
    (hb : ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
      |f (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) :
    SubquadGrowth f Set.univ := by
  intro δ hδ T
  -- `G (1 + log K)² / K → 0`
  have hlim : Tendsto (fun K : ℝ => G * (1 + Real.log K) ^ 2 / K) atTop (𝓝 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hsum := ((h0.add (h1.const_mul 2)).add h2).const_mul G
    simp only [one_mul, add_zero, pow_zero, pow_one, mul_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
    field_simp
    ring
  obtain ⟨K₁, hK₁⟩ := (eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ)))
  set K₀ : ℝ := max (max K₁ 2) (max T 1) with hK₀
  have hK₀2 : 2 ≤ K₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK₀T : T ≤ K₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK₀1 : K₁ ≤ K₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨G * K₀ * (1 + Real.log K₀) ^ 2, fun y t _ ht => ?_⟩
  have hpos : 0 ≤ G * K₀ * (1 + Real.log K₀) ^ 2 := by positivity
  by_cases hy : ‖y‖ ≤ K₀
  · have := hb K₀ hK₀2 y t hy (ht.trans hK₀T)
    nlinarith [sq_nonneg ‖y‖]
  · push Not at hy
    have hK : 2 ≤ ‖y‖ := hK₀2.trans hy.le
    have h := hb ‖y‖ hK y t le_rfl (ht.trans (hK₀T.trans hy.le))
    have hsmall := hK₁ ‖y‖ (hK₀1.trans hy.le)
    have hypos : 0 < ‖y‖ := by linarith
    have h' : G * ‖y‖ * (1 + Real.log ‖y‖) ^ 2 ≤ δ * ‖y‖ ^ 2 := by
      rw [div_lt_iff₀ hypos] at hsmall
      nlinarith
    linarith

section Envelope

variable {f : E × ℝ → ℝ} {S : Set ℝ}

/-- The forward envelope's expression is bounded above under subquadratic growth. -/
lemma exists_Penv_bound (hf : SubquadGrowth f S) {r : ℝ} (hr : 0 < r) (z : E × ℝ)
    (hS : z.2 + r ∈ S) :
    ∃ c : ℝ, ∀ y : E, f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r) ≤ c := by
  obtain ⟨A, hA⟩ := hf (1 / (4 * r)) (by positivity) (|z.2 + r|)
  refine ⟨A + ‖z.1‖ ^ 2 / (2 * r), fun y => ?_⟩
  have h1 := hA y (z.2 + r) hS le_rfl
  have h2 : ‖y‖ ^ 2 ≤ 2 * ‖y - z.1‖ ^ 2 + 2 * ‖z.1‖ ^ 2 := by
    have := norm_add_le (y - z.1) z.1
    simp only [sub_add_cancel] at this
    nlinarith [mul_self_le_mul_self (norm_nonneg y) this, sq_nonneg (‖y - z.1‖ - ‖z.1‖)]
  have h3 : f (y, z.2 + r) ≤ A + 1 / (4 * r) * ‖y‖ ^ 2 := (abs_le.1 h1).2
  have h4 : 1 / (4 * r) * ‖y‖ ^ 2 ≤ ‖y - z.1‖ ^ 2 / (2 * r) + ‖z.1‖ ^ 2 / (2 * r) := by
    calc 1 / (4 * r) * ‖y‖ ^ 2 ≤ 1 / (4 * r) * (2 * ‖y - z.1‖ ^ 2 + 2 * ‖z.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ‖y - z.1‖ ^ 2 / (2 * r) + ‖z.1‖ ^ 2 / (2 * r) := by field_simp; ring
  linarith

/-- The backward envelope's expression is bounded below under subquadratic growth. -/
lemma exists_Menv_bound (hf : SubquadGrowth f S) {r : ℝ} (hr : 0 < r) (z : E × ℝ)
    (hS : z.2 - r ∈ S) :
    ∃ c : ℝ, ∀ y : E, c ≤ f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r) := by
  obtain ⟨A, hA⟩ := hf (1 / (4 * r)) (by positivity) (|z.2 - r|)
  refine ⟨-A - ‖z.1‖ ^ 2 / (2 * r), fun y => ?_⟩
  have h1 := hA y (z.2 - r) hS le_rfl
  have h2 : ‖y‖ ^ 2 ≤ 2 * ‖y - z.1‖ ^ 2 + 2 * ‖z.1‖ ^ 2 := by
    have := norm_add_le (y - z.1) z.1
    simp only [sub_add_cancel] at this
    nlinarith [mul_self_le_mul_self (norm_nonneg y) this, sq_nonneg (‖y - z.1‖ - ‖z.1‖)]
  have h3 : -(A + 1 / (4 * r) * ‖y‖ ^ 2) ≤ f (y, z.2 - r) := (abs_le.1 h1).1
  have h4 : 1 / (4 * r) * ‖y‖ ^ 2 ≤ ‖y - z.1‖ ^ 2 / (2 * r) + ‖z.1‖ ^ 2 / (2 * r) := by
    calc 1 / (4 * r) * ‖y‖ ^ 2 ≤ 1 / (4 * r) * (2 * ‖y - z.1‖ ^ 2 + 2 * ‖z.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ‖y - z.1‖ ^ 2 / (2 * r) + ‖z.1‖ ^ 2 / (2 * r) := by field_simp; ring
  linarith

lemma bddAbove_Penv (hf : SubquadGrowth f S) {r : ℝ} (hr : 0 < r) (z : E × ℝ)
    (hS : z.2 + r ∈ S) :
    BddAbove (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r)) := by
  obtain ⟨c, hc⟩ := exists_Penv_bound hf hr z hS
  exact ⟨c, by rintro _ ⟨y, rfl⟩; exact hc y⟩

lemma bddBelow_Menv (hf : SubquadGrowth f S) {r : ℝ} (hr : 0 < r) (z : E × ℝ)
    (hS : z.2 - r ∈ S) :
    BddBelow (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r)) := by
  obtain ⟨c, hc⟩ := exists_Menv_bound hf hr z hS
  exact ⟨c, by rintro _ ⟨y, rfl⟩; exact hc y⟩

lemma le_Penv (hf : SubquadGrowth f S) {r : ℝ} (hr : 0 < r) (z : E × ℝ)
    (hS : z.2 + r ∈ S) (y : E) :
    f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r) ≤ Penv r f z :=
  le_csSup (bddAbove_Penv hf hr z hS) ⟨y, rfl⟩

lemma Menv_le (hf : SubquadGrowth f S) {r : ℝ} (hr : 0 < r) (z : E × ℝ)
    (hS : z.2 - r ∈ S) (y : E) :
    Menv r f z ≤ f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r) :=
  csInf_le (bddBelow_Menv hf hr z hS) ⟨y, rfl⟩

lemma Penv_le {r c : ℝ} (z : E × ℝ)
    (h : ∀ y : E, f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r) ≤ c) : Penv r f z ≤ c :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact h y)

lemma le_Menv {r c : ℝ} (z : E × ℝ)
    (h : ∀ y : E, c ≤ f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r)) : c ≤ Menv r f z :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact h y)

/-- Near-optimizers for the forward envelope. -/
lemma exists_near_Penv (r : ℝ) (z : E × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : E, Penv r f z - ε < f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r) := by
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty
    (fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) (sub_lt_self (Penv r f z) hε)
  exact ⟨y, hy⟩

/-- Near-optimizers for the backward envelope. -/
lemma exists_near_Menv (r : ℝ) (z : E × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : E, f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r) < Menv r f z + ε := by
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty
    (fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))) (lt_add_of_pos_right (Menv r f z) hε)
  exact ⟨y, hy⟩

/-- The forward envelope is monotone in the function, at times where the larger one grows
subquadratically. -/
lemma Penv_mono {g : E × ℝ → ℝ} (hg : SubquadGrowth g S) {r : ℝ} (hr : 0 < r) (z : E × ℝ)
    (hS : z.2 + r ∈ S) (hfg : ∀ y : E, f (y, z.2 + r) ≤ g (y, z.2 + r)) :
    Penv r f z ≤ Penv r g z :=
  Penv_le z fun y => (sub_le_sub_right (hfg y) _).trans (le_Penv hg hr z hS y)

/-- The backward envelope is monotone in the function, at times where the smaller one grows
subquadratically. -/
lemma Menv_mono {g : E × ℝ → ℝ} (hf : SubquadGrowth f S) {r : ℝ} (hr : 0 < r) (z : E × ℝ)
    (hS : z.2 - r ∈ S) (hfg : ∀ y : E, f (y, z.2 - r) ≤ g (y, z.2 - r)) :
    Menv r f z ≤ Menv r g z :=
  le_Menv z fun y => (Menv_le hf hr z hS y).trans (by linarith [hfg y])

/-- The forward envelope dominates the value at the center. -/
lemma self_le_Penv (hf : SubquadGrowth f S) {r : ℝ} (hr : 0 < r) (z : E × ℝ)
    (hS : z.2 + r ∈ S) : f (z.1, z.2 + r) ≤ Penv r f z := by
  simpa using le_Penv hf hr z hS z.1

end Envelope

section API

variable [FiniteDimensional ℝ E]

open Submission.Seed.IHarm

/-- The space-time direction `(∇ₓφ, 1)` from `L = Dφ(z)`, as in the frozen statement. -/
noncomputable def stDir (L : (E × ℝ) →L[ℝ] ℝ) : E × ℝ :=
  ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))

/-- (A1) Forward envelope slopes of a subsolution are nondecreasing in the length. -/
def ForwardSlopeMono (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (f : E × ℝ → ℝ) (a : ℝ), IsDirSubsolution stDir {z : E × ℝ | a < z.2} f →
    ContinuousOn f {z : E × ℝ | a < z.2} → SubquadGrowth f (Set.Ioi a) →
    ∀ z : E × ℝ, a < z.2 → ∀ ℓ₁ ℓ₂ : ℝ, 0 < ℓ₁ → ℓ₁ ≤ ℓ₂ →
      (Penv ℓ₁ f z - f z) / ℓ₁ ≤ (Penv ℓ₂ f z - f z) / ℓ₂

/-- (A2) For a subsolution, a lower bound on the small backward slopes bounds every forward
slope below (the slope order of Lemma 4.4). -/
def BackwardLowerForwardLower (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (f : E × ℝ → ℝ) (a : ℝ), IsDirSubsolution stDir {z : E × ℝ | a < z.2} f →
    ContinuousOn f {z : E × ℝ | a < z.2} → SubquadGrowth f (Set.Ioi a) →
    ∀ z : E × ℝ, a < z.2 → ∀ A ε : ℝ, 0 < ε →
      (∀ ℓ : ℝ, 0 < ℓ → ℓ < ε → A ≤ (f z - Menv ℓ f z) / ℓ) →
      ∀ h : ℝ, 0 < h → A ≤ (Penv h f z - f z) / h

/-- (A3) For a solution whose forward slopes at `z` are bounded below, both slopes have one
common real limit, which bounds every backward slope below. -/
def CommonLimitsOfForwardBddBelow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ v : E × ℝ → ℝ,
    (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z →
      ((∀ᶠ w in nhds z, v w ≤ φ w) →
        0 ≤ fderiv ℝ (fderiv ℝ φ) z (stDir (fderiv ℝ φ z)) (stDir (fderiv ℝ φ z))) ∧
      ((∀ᶠ w in nhds z, φ w ≤ v w) →
        fderiv ℝ (fderiv ℝ φ) z (stDir (fderiv ℝ φ z)) (stDir (fderiv ℝ φ z)) ≤ 0)) →
    Continuous v → SubquadGrowth v Set.univ →
    ∀ (z : E × ℝ) (B : ℝ), (∀ ℓ : ℝ, 0 < ℓ → B ≤ (Penv ℓ v z - v z) / ℓ) →
      ∃ H : ℝ,
        Tendsto (fun ℓ : ℝ => (Penv ℓ v z - v z) / ℓ) (𝓝[>] 0) (𝓝 H) ∧
        Tendsto (fun ℓ : ℝ => (v z - Menv ℓ v z) / ℓ) (𝓝[>] 0) (𝓝 H) ∧
        ∀ ℓ : ℝ, 0 < ℓ → H ≤ (v z - Menv ℓ v z) / ℓ

end API

end Submission.Obl.iharm_contact_initial_slopes
