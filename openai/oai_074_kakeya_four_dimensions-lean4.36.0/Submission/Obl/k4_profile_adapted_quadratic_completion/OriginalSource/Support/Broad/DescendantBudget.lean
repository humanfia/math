/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/Broad/DescendantBudget.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/Broad/DescendantBudget.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/Broad/DescendantBudget.lean. Existing attributions are retained below.
/- Adapted from this LOT tree, obligation o204, session x0706, branch x0706, commit
   7d685445d6f7737c24b290b9e94f6556b575e750, file Submission/Obl/k4_uniform_sampled_isotropic_branches/DescendantBudget.lean
   (namespace renamed to Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Broad; Native.* read as x0945's adapted Narrowing.*).
   The attributions that file carries are kept below. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Broad.PathFacts
import Submission.Obl.k4_true_forest_own_depth_preparation.IncidenceBudget
import Submission.Obl.k4_true_forest_own_depth_preparation.ForestPruning

/-!
# Original packet budgets below one actual ancestor

The accepted one-generation incidence budget iterates without a count
factor. All descendants remain charged to the same original packet mass.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Broad

open MeasureTheory Set
open scoped ENNReal

/-- The original mass of all descendants a fixed number of generations
below one label is at most that label's mass. -/
theorem forest_descendant_mass_budget {C : ℕ}
    (lev : Fin C → ℕ) (par : Fin C → Fin C) (mass : Fin C → ENNReal)
    (hpar : ∀ b, 0 < lev b → lev (par b) + 1 = lev b)
    (hbudget : ∀ a, (∑ b, if 0 < lev b ∧ par b = a then mass b else 0) ≤ mass a)
    (a : Fin C) (n : ℕ) :
    (∑ b, if lev b = lev a + n ∧ par^[n] b = a then mass b else 0) ≤ mass a := by
  classical
  induction n with
  | zero =>
    calc
      _ = ∑ b, if b = a then mass b else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b = a
        · subst b; simp
        · simp [hb]
      _ ≤ mass a := by simp
  | succ n ih =>
    have heq (b : Fin C) :
        (lev b = lev a + (n + 1) ∧ par^[n + 1] b = a) ↔
          (0 < lev b ∧ lev (par b) = lev a + n ∧ par^[n] (par b) = a) := by
      rw [Function.iterate_succ_apply]
      constructor
      · rintro ⟨hl, ha⟩
        have hb : 0 < lev b := by omega
        exact ⟨hb, by have := hpar b hb; omega, ha⟩
      · rintro ⟨hb, hl, ha⟩
        exact ⟨by have := hpar b hb; omega, ha⟩
    calc
      _ = ∑ b, if 0 < lev b ∧
          (lev (par b) = lev a + n ∧ par^[n] (par b) = a) then mass b else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        simp only [heq b]
      _ ≤ ∑ b, if lev b = lev a + n ∧ par^[n] b = a then mass b else 0 :=
        k4_true_forest_own_depth_preparation.parent_mass_charge lev par mass hbudget
          (fun b => lev b = lev a + n ∧ par^[n] b = a)
      _ ≤ mass a := ih

section Path

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ}
    {ν : Fin W → Measure Line} {E : Fin W → Set Event} {B : Fin W → ℝ}
    {f : ℝ → ℝ} {κ₁ : ℝ} {m : ℕ} {s : ℕ → ℝ} {δ₀ : ℝ}
    {Mp Dp : ℕ} {σ : ℝ} {r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ}
    {κ : ℝ} {C : ℕ} {lev : Fin C → ℕ} {par : Fin C → Fin C}
    {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {c u : Fin C → EuclideanSpace ℝ (Fin 2)}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {R : Fin C → MvPolynomial (Fin 4) ℝ}
    {A : Fin C → Set Line} {F : Fin C → Set Event}
    {lst : ℕ → Fin W → BaseObservation → Finset (Fin C)}
    (hp : path Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ
      C lev par γ j c u Q R A F lst)

include hp

/-- The actual determinant lower bound gives a common original-law mass
floor at every level, including the full three-dimensional time scaling. -/
theorem path_packet_original_mass_floor (hNk : 0 < Nk) (b : Fin C) :
    ENNReal.ofReal ((Nk ^ (-f (r (lev b))) / ((2 : ℝ) ^ T (lev b) * κ)) *
      (Nk ^ (-(nw (lev b) + δ₀ * L)) / (4 : ℝ) ^ T (lev b))) ≤
        (ν (γ b)).prod volume (F b) := by
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one hp.1
  rcases (hp.2.2.2.2.2.2.2 b).2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hex⟩
  have hd : Nk ^ (-(nw (lev b) + δ₀ * L)) / (4 : ℝ) ^ T (lev b) ≤
      |Matrix.det (Q b)| := (div_le_iff₀ (by positivity)).2 hex.2.2.1
  refine (ENNReal.ofReal_le_ofReal ?_).trans hex.1
  calc
    _ ≤ (Nk ^ (-f (r (lev b))) / ((2 : ℝ) ^ T (lev b) * κ)) *
        |Matrix.det (Q b)| := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

/-- Packet support and the original line-prior ceiling give a uniform
original-law mass upper bound at the old level. -/
theorem path_packet_original_mass_upper (hNk : 0 < Nk) (b : Fin C) :
    (ν (γ b)).prod volume (F b) ≤
      ENNReal.ofReal ((κ * Nk ^ (-f (r (lev b))) / (2 : ℝ) ^ T (lev b)) *
        (Nk ^ (-(nw (lev b) - δ₀ * L)) / (4 : ℝ) ^ T (lev b))) := by
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one hp.1
  rcases (hp.2.2.2.2.2.2.2 b).2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hex⟩
  have hd : |Matrix.det (Q b)| ≤
      Nk ^ (-(nw (lev b) - δ₀ * L)) / (4 : ℝ) ^ T (lev b) :=
    (le_div_iff₀ (by positivity)).2 hex.2.2.2.1
  have hsub : F b ⊆ A b ×ˢ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
      (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)) := by
    intro p hp'
    exact ⟨(path_packet_support hp b hp').2.1,
      (path_packet_support hp b hp').2.2.1⟩
  calc
    _ ≤ (ν (γ b)).prod volume (A b ×ˢ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
        (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b))) := measure_mono hsub
    _ = ν (γ b) (A b) * ENNReal.ofReal (1 / (2 : ℝ) ^ T (lev b)) := by
      rw [Measure.prod_prod, Real.volume_Icc]
      congr 2
      ring
    _ ≤ ENNReal.ofReal (κ * Nk ^ (-f (r (lev b))) * |Matrix.det (Q b)|) *
        ENNReal.ofReal (1 / (2 : ℝ) ^ T (lev b)) := mul_le_mul' hex.2.1 le_rfl
    _ = ENNReal.ofReal ((κ * Nk ^ (-f (r (lev b))) / (2 : ℝ) ^ T (lev b)) *
        |Matrix.det (Q b)|) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hd (by positivity))

/-- Every actual path packet spends its own original weighted incidence
mass at most once among all fine descendants at a fixed level. -/
theorem path_descendant_mass_budget (weight : Fin W → ENNReal) (a : Fin C) (n : ℕ) :
    (∑ b, if lev b = lev a + n ∧ par^[n] b = a then
      weight (γ b) * (ν (γ b)).prod volume (F b) else 0) ≤
        weight (γ a) * (ν (γ a)).prod volume (F a) := by
  have hparents : ∀ b, 0 < lev b → lev (par b) + 1 = lev b ∧
      γ (par b) = γ b ∧ F b ⊆ F (par b) := by
    intro b hb
    rcases (hp.2.2.2.2.2.2.2 b).2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hex⟩
    have h := hex.2.2.2.2.2 hb
    exact ⟨h.1, h.2.1, h.2.2.2.1⟩
  apply forest_descendant_mass_budget lev par
    (fun b => weight (γ b) * (ν (γ b)).prod volume (F b))
    (fun b hb => (hparents b hb).1)
  intro z
  apply k4_true_forest_own_depth_preparation.forest_child_budget ν weight T lev par γ j A F
    (fun b => (path_packet_measurable hp b).2) hp.2.2.2.2.2.2.1
    (fun b p h => ⟨(path_packet_support hp b h).2.1,
      (path_packet_support hp b h).2.2.1⟩) hparents

/-- The unweighted original-law descendant budget requires no lower bound
on the old world's mixture weight. -/
theorem path_descendant_original_mass_budget (a : Fin C) (n : ℕ) :
    (∑ b, if lev b = lev a + n ∧ par^[n] b = a then
      (ν (γ b)).prod volume (F b) else 0) ≤ (ν (γ a)).prod volume (F a) := by
  simpa only [one_mul] using path_descendant_mass_budget hp (fun _ => 1) a n

/-- The actual fine-packet floor bounds the number of descendants using
only the actual old-packet ceiling. In particular no ambient chart-count
bound or mixture-weight denominator occurs. -/
theorem path_descendant_count_budget (hNk : 0 < Nk) (a : Fin C) (n : ℕ) :
    (((Finset.univ.filter (fun b => lev b = lev a + n ∧ par^[n] b = a)).card : ℝ) *
      ((Nk ^ (-f (r (lev a + n))) / ((2 : ℝ) ^ T (lev a + n) * κ)) *
        (Nk ^ (-(nw (lev a + n) + δ₀ * L)) / (4 : ℝ) ^ T (lev a + n)))) ≤
      (κ * Nk ^ (-f (r (lev a))) / (2 : ℝ) ^ T (lev a)) *
        (Nk ^ (-(nw (lev a) - δ₀ * L)) / (4 : ℝ) ^ T (lev a)) := by
  classical
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one hp.1
  let s := Finset.univ.filter (fun b => lev b = lev a + n ∧ par^[n] b = a)
  let β := (Nk ^ (-f (r (lev a + n))) / ((2 : ℝ) ^ T (lev a + n) * κ)) *
    (Nk ^ (-(nw (lev a + n) + δ₀ * L)) / (4 : ℝ) ^ T (lev a + n))
  have hfloor (b : Fin C) (hb : b ∈ s) : ENNReal.ofReal β ≤
      (ν (γ b)).prod volume (F b) := by
    have hl := (Finset.mem_filter.mp hb).2.1
    simpa only [hl] using path_packet_original_mass_floor hp hNk b
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  calc
    _ = (s.card : ENNReal) * ENNReal.ofReal β := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ = ∑ b ∈ s, ENNReal.ofReal β := by simp
    _ ≤ ∑ b ∈ s, (ν (γ b)).prod volume (F b) := Finset.sum_le_sum hfloor
    _ = ∑ b, if lev b = lev a + n ∧ par^[n] b = a then
        (ν (γ b)).prod volume (F b) else 0 := by
      rw [Finset.sum_filter]
    _ ≤ (ν (γ a)).prod volume (F a) := path_descendant_original_mass_budget hp a n
    _ ≤ _ := path_packet_original_mass_upper hp hNk a

end Path

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Broad
