/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Filling/Broad/BaseFilling.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Filling/Broad/BaseFilling.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/Broad/BaseFilling.lean. Existing attributions are retained below.
/- Adapted from this LOT tree, obligation o204, session x0706, branch x0706, commit
   7d685445d6f7737c24b290b9e94f6556b575e750, file Submission/Obl/k4_uniform_sampled_isotropic_branches/BaseFilling.lean
   (namespace renamed to Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad; Native.* read as x0945's adapted Narrowing.*).
   The attributions that file carries are kept below. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.VelocityKakeya
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.PowerMean

/-!
An original three-dimensional multilinear Kakeya cell estimate forces base
filling in each potential group. The group's mass cancels exactly against
its OWN unnormalized trajectory occupation law. There is no assumption
that a small potential group retains an earlier full assignment floor.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad

open MeasureTheory Set
open scoped ENNReal NNReal
open Submission.Lib.K4ContinuousKakeya

noncomputable section

private theorem unit_three_determinant_bound
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hv : ∀ i, ‖v i‖ = 1) :
    |Matrix.det (Matrix.of fun i j : Fin 3 => v i j)| ≤ 18 := by
  have hh := abs_det_sub_le v (fun _ => 0) 1 (fun i => (hv i).le)
    (by intro i; simp) (by intro i; simpa only [sub_zero] using (hv i).le)
  have hz : (Matrix.of fun _i j : Fin 3 => (0 : EuclideanSpace ℝ (Fin 3)) j) = 0 := by
    ext i j
    simp
  rw [hz, Matrix.det_zero, sub_zero] at hh
  norm_num at hh
  exact hh

/-- Finiteness of each actual unit-direction determinant moment follows
from finiteness of the original cell trajectory law. -/
theorem unit_three_determinant_moment_finite
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (e : X → EuclideanSpace ℝ (Fin 3)) (he : ∀ l, ‖e l‖ = 1) :
    (∫⁻ l : Fin 3 → X, ENNReal.ofReal
      |Matrix.det (Matrix.of fun i j : Fin 3 => e (l i) j)|
      ∂Measure.pi (fun _ : Fin 3 => ν)) ≠ ⊤ := by
  have hpoint (l : Fin 3 → X) : ENNReal.ofReal
      |Matrix.det (Matrix.of fun i j : Fin 3 => e (l i) j)| ≤ ENNReal.ofReal 18 :=
    ENNReal.ofReal_le_ofReal (unit_three_determinant_bound (fun i => e (l i)) (fun i => he (l i)))
  have hbound := lintegral_mono (μ := Measure.pi (fun _ : Fin 3 => ν)) hpoint
  rw [lintegral_const] at hbound
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hbound

/-- Actual original cell laws, unit-volume disjoint base cells and a
positive original determinant moment imply geometric base filling. The
common trajectory reference is unnormalized, and its mass cancels. In an
application `c` is the original cell duration divided by the preceding
ordinary-time floor, so the result gives order mesh^(-3) occupied cells. -/
theorem original_three_dimensional_base_filling
    {X : Type*} [MeasurableSpace X] {m : ℕ}
    (θ : Measure X) [IsFiniteMeasure θ]
    (ν : Fin m → Measure X) (hν : ∀ i, IsFiniteMeasure (ν i))
    (a e : X → EuclideanSpace ℝ (Fin 3)) (ha : Measurable a) (he : Measurable e)
    (heunit : ∀ l, ‖e l‖ = 1) {B : ℝ} (hB : ∀ l, ‖a l‖ ≤ B)
    {C r R η : ℝ} (hC : 0 ≤ C) (hMK : FiniteMK 3 C) (hr : 0 < r) (hη : 0 ≤ η)
    (cell : Fin m → Set (EuclideanSpace ℝ (Fin 3)))
    (hcell : ∀ i, MeasurableSet (cell i))
    (hdisjoint : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint cell)
    (hball : ∀ i, cell i ⊆ Metric.closedBall 0 R)
    (hvolume : ∀ i, volume (cell i) = 1)
    (c : ℝ≥0) (hc : 0 < c)
    (hdom : ∀ i, ν i ≤ c • θ)
    (htube : ∀ i, ∀ x ∈ cell i, ∀ᵐ l ∂ν i, x ∈ tube r (a l) (e l))
    (hpositive : 0 < θ.real univ)
    (htotal : (∑ i, (ν i).real univ) = θ.real univ)
    (hbroad : ∀ i, ENNReal.ofReal η * (ν i univ) ^ 3 ≤
      ∫⁻ l : Fin 3 → X, ENNReal.ofReal
        |Matrix.det (Matrix.of fun i j : Fin 3 => e (l i) j)|
        ∂Measure.pi (fun _ : Fin 3 => ν i)) :
    η ≤ (m : ℝ) * (8 * C * r ^ 3) ^ 2 * (c : ℝ) ^ 3 := by
  have (i : Fin m) : IsFiniteMeasure (ν i) := hν i
  let moment (i : Fin m) : ENNReal :=
    ∫⁻ l : Fin 3 → X, ENNReal.ofReal
      |Matrix.det (Matrix.of fun i j : Fin 3 => e (l i) j)|
      ∂Measure.pi (fun _ : Fin 3 => ν i)
  have hmoment (i : Fin m) : moment i ≠ ⊤ :=
    unit_three_determinant_moment_finite (ν i) e heunit
  have hc0 : (c : ENNReal) ≠ 0 := by exact_mod_cast hc.ne'
  have hc3 : (c : ENNReal) ^ 3 ≠ 0 := pow_ne_zero _ hc0
  have hquot (i : Fin m) : moment i / (c : ENNReal) ^ 3 ≠ ⊤ :=
    ENNReal.div_ne_top (hmoment i) hc3
  let F (i : Fin m) : ℝ := (moment i / (c : ENNReal) ^ 3).toReal
  have hmain := VelocityGraph.determinant_moment_cell_bound (n := 3) (by norm_num)
    hC hMK θ ν hν a e ha he heunit hB hr R Finset.univ cell
      (fun i _ => hcell i) hdisjoint (fun i _ => hball i) c
      (fun i _ => hdom i) (fun i _ => htube i)
  simp only [hvolume, one_mul, Nat.cast_ofNat,
    show (3 : ℝ) - 1 = 2 by norm_num] at hmain
  have hright : ENNReal.ofReal (2 ^ 3 * C * r ^ 3) *
      (∏ _i : Fin 3, θ univ ^ ((1 : ℝ) / 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top (fun _ _ =>
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top θ univ)))
  have hreal := ENNReal.toReal_mono hright hmain
  rw [ENNReal.toReal_sum (fun i _ =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hquot i))] at hreal
  simp only [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (show 0 ≤ 2 ^ 3 * C * r ^ 3 by positivity)] at hreal
  have hlocal (i : Fin m) : η / (c : ℝ) ^ 3 * ((ν i).real univ) ^ 3 ≤ F i := by
    have hh := ENNReal.toReal_mono (hmoment i) (hbroad i)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hη] at hh
    dsimp [F]
    rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.coe_toReal]
    calc
      η / (c : ℝ) ^ 3 * ((ν i).real univ) ^ 3 =
          (η * ((ν i univ).toReal) ^ 3) / (c : ℝ) ^ 3 := by
        dsimp only [measureReal_def]
        ring
      _ ≤ (moment i).toReal / (c : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right hh (by positivity)
  have hbudget : (∑ i, F i ^ ((1 : ℝ) / 2)) ≤
      (8 * C * r ^ 3) * ∏ _i : Fin 3, θ.real univ ^ ((1 : ℝ) / 2) := by
    simpa only [F, measureReal_def, show (2 : ℝ) ^ 3 = 8 by norm_num] using hreal
  have hpow : (∏ _i : Fin 3, θ.real univ ^ ((1 : ℝ) / 2)) ^ 2 = (θ.real univ) ^ 3 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      ← Real.rpow_mul_natCast measureReal_nonneg]
    norm_num
  have hmean := SourceGeometry.broad_cell_constraint_three
    (fun i => (ν i).real univ) F (fun _ => measureReal_nonneg)
    (η / (c : ℝ) ^ 3) _ (by positivity) hlocal hbudget
  rw [htotal, mul_pow, hpow] at hmean
  have hcancel : η / (c : ℝ) ^ 3 ≤ (m : ℝ) * (8 * C * r ^ 3) ^ 2 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hpositive 3)).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hmean
  exact (div_le_iff₀ (pow_pos (show 0 < (c : ℝ) from hc) 3)).mp hcancel

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad
