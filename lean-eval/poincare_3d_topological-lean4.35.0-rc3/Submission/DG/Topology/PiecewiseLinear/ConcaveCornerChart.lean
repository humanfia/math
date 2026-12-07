-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ConcaveCornerMap.lean, DifferentialGeometry/Topology/PiecewiseLinear/ConcaveCornerChart.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ConcaveCornerMap.lean ======
section


open Complex Set
open scoped Real ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def concaveCornerRot : ℂ := exp (-((π / 4 : ℝ) : ℂ) * I)

noncomputable def concaveCornerMap (z : ℂ) : ℂ := (concaveCornerRot * z) ^ (2 / 3 : ℂ)

noncomputable def concaveCornerInv (w : ℂ) : ℂ := concaveCornerRot⁻¹ * w ^ (3 / 2 : ℂ)

def concaveQuadrant : Set ℂ := {z | 0 ≤ z.re ∨ 0 ≤ z.im}

theorem exp_log_norm_add_arg (z : ℂ) (hz : z ≠ 0) (θ : ℝ) :
    exp ((Real.log ‖z‖ : ℂ) + ((arg z + θ : ℝ) : ℂ) * I) = exp ((θ : ℂ) * I) * z := by
  have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : exp ((Real.log ‖z‖ : ℂ)) = (‖z‖ : ℂ) := by
    rw [← ofReal_exp, Real.exp_log hn]
  conv_rhs => rw [← norm_mul_exp_arg_mul_I z, ← h1]
  rw [← exp_add, ← exp_add]
  congr 1
  push_cast
  ring

theorem arg_ge_of_mem_concaveQuadrant {z : ℂ} (hz : z ∈ concaveQuadrant) :
    -(π / 2) ≤ arg z := by
  rcases hz with h | h
  · exact (abs_le.mp (abs_arg_le_pi_div_two_iff.mpr h)).1
  · have := arg_nonneg_iff.mpr h
    linarith [Real.pi_pos]

theorem concaveCornerRot_mul {z : ℂ} (hz : z ≠ 0) :
    concaveCornerRot * z = exp ((Real.log ‖z‖ : ℂ) + ((arg z - π / 4 : ℝ) : ℂ) * I) := by
  rw [sub_eq_add_neg, exp_log_norm_add_arg z hz]
  unfold concaveCornerRot
  push_cast
  ring_nf

theorem concaveCornerMap_eq {z : ℂ} (hz : z ∈ concaveQuadrant) (hz0 : z ≠ 0) :
    concaveCornerMap z = exp (((2 / 3 * Real.log ‖z‖ : ℝ) : ℂ) +
      ((2 / 3 * (arg z - π / 4) : ℝ) : ℂ) * I) := by
  have hge := arg_ge_of_mem_concaveQuadrant hz
  have hle := arg_le_pi z
  have hrot := concaveCornerRot_mul hz0
  have hne : concaveCornerRot * z ≠ 0 := by rw [hrot]; exact exp_ne_zero _
  have hlog : log (concaveCornerRot * z) =
      (Real.log ‖z‖ : ℂ) + ((arg z - π / 4 : ℝ) : ℂ) * I := by
    rw [hrot]
    apply log_exp
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      linarith [Real.pi_pos]
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      linarith [Real.pi_pos]
  unfold concaveCornerMap
  rw [cpow_def_of_ne_zero hne, hlog]
  congr 1
  push_cast
  ring

theorem concaveCornerMap_zero : concaveCornerMap 0 = 0 := by
  unfold concaveCornerMap
  rw [mul_zero, zero_cpow (by norm_num)]

theorem concaveCornerInv_zero : concaveCornerInv 0 = 0 := by
  unfold concaveCornerInv
  rw [zero_cpow (by norm_num), mul_zero]

theorem abs_arg_le_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) : |arg w| ≤ π / 2 :=
  abs_arg_le_pi_div_two_iff.mpr hw

theorem concaveCornerInv_eq {w : ℂ} (hw0 : w ≠ 0) :
    concaveCornerInv w = exp (((3 / 2 * Real.log ‖w‖ : ℝ) : ℂ) +
      ((3 / 2 * arg w + π / 4 : ℝ) : ℂ) * I) := by
  have hlog : log w = (Real.log ‖w‖ : ℂ) + (arg w : ℂ) * I := by
    apply Complex.ext <;> simp [log_re, log_im]
  unfold concaveCornerInv concaveCornerRot
  rw [cpow_def_of_ne_zero hw0, hlog, ← exp_neg, ← exp_add]
  congr 1
  push_cast
  ring

theorem concaveCornerMap_re_nonneg {z : ℂ} (hz : z ∈ concaveQuadrant) :
    0 ≤ (concaveCornerMap z).re := by
  by_cases hz0 : z = 0
  · rw [hz0, concaveCornerMap_zero, zero_re]
  rw [concaveCornerMap_eq hz hz0, exp_re]
  have hge := arg_ge_of_mem_concaveQuadrant hz
  have hle := arg_le_pi z
  apply mul_nonneg (Real.exp_pos _).le
  simp only [ofReal_re, ofReal_im, I_re, mul_zero, I_im, mul_one, add_zero, add_im, mul_im,
    zero_add]
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> nlinarith [Real.pi_pos]

theorem concaveCornerInv_mem {w : ℂ} (hw : 0 ≤ w.re) : concaveCornerInv w ∈ concaveQuadrant := by
  by_cases hw0 : w = 0
  · rw [hw0, concaveCornerInv_zero]
    exact Or.inl le_rfl
  have ha := abs_le.mp (abs_arg_le_of_re_nonneg hw)
  rw [concaveCornerInv_eq hw0]
  simp only [concaveQuadrant, mem_ofPred_eq, exp_re, exp_im, add_re, ofReal_re, mul_re,
    ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
  by_cases hθ : 3 / 2 * arg w + π / 4 ≤ π / 2
  · left
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos]
  · right
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> nlinarith [Real.pi_pos]

theorem concaveCornerInv_map {z : ℂ} (hz : z ∈ concaveQuadrant) :
    concaveCornerInv (concaveCornerMap z) = z := by
  by_cases hz0 : z = 0
  · rw [hz0, concaveCornerMap_zero, concaveCornerInv_zero]
  have hge := arg_ge_of_mem_concaveQuadrant hz
  have hle := arg_le_pi z
  set A : ℂ := ((2 / 3 * Real.log ‖z‖ : ℝ) : ℂ) + ((2 / 3 * (arg z - π / 4) : ℝ) : ℂ) * I
    with hA
  have hK : concaveCornerMap z = exp A := concaveCornerMap_eq hz hz0
  have hlog : log (exp A) = A := by
    apply log_exp
    · simp only [hA, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      nlinarith [Real.pi_pos]
    · simp only [hA, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      nlinarith [Real.pi_pos]
  have hpow : exp A ^ (3 / 2 : ℂ) = concaveCornerRot * z := by
    rw [cpow_def_of_ne_zero (exp_ne_zero A), hlog, concaveCornerRot_mul hz0]
    congr 1
    rw [hA]
    push_cast
    ring
  unfold concaveCornerInv
  rw [hK, hpow, ← mul_assoc, inv_mul_cancel₀ (by unfold concaveCornerRot; exact exp_ne_zero _),
    one_mul]

theorem concaveCornerMap_inv {w : ℂ} (hw : 0 ≤ w.re) :
    concaveCornerMap (concaveCornerInv w) = w := by
  by_cases hw0 : w = 0
  · rw [hw0, concaveCornerInv_zero, concaveCornerMap_zero]
  have ha := abs_le.mp (abs_arg_le_of_re_nonneg hw)
  set B : ℂ := ((3 / 2 * Real.log ‖w‖ : ℝ) : ℂ) + ((3 / 2 * arg w : ℝ) : ℂ) * I with hB
  have hrot : concaveCornerRot * concaveCornerInv w = exp B := by
    unfold concaveCornerInv
    rw [← mul_assoc, mul_inv_cancel₀ (by unfold concaveCornerRot; exact exp_ne_zero _), one_mul,
      cpow_def_of_ne_zero hw0]
    congr 1
    have hlog : log w = (Real.log ‖w‖ : ℂ) + (arg w : ℂ) * I := by
      apply Complex.ext <;> simp [log_re, log_im]
    rw [hlog, hB]
    push_cast
    ring
  have hlog : log (exp B) = B := by
    apply log_exp
    · simp only [hB, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      nlinarith [Real.pi_pos]
    · simp only [hB, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      nlinarith [Real.pi_pos]
  unfold concaveCornerMap
  rw [hrot, cpow_def_of_ne_zero (exp_ne_zero B), hlog]
  have hlogw : log w = (Real.log ‖w‖ : ℂ) + (arg w : ℂ) * I := by
    apply Complex.ext <;> simp [log_re, log_im]
  conv_rhs => rw [← exp_log hw0, hlogw]
  congr 1
  rw [hB]
  push_cast
  ring

theorem concaveCornerRot_mul_mem_slitPlane {z : ℂ} (hz : z ∈ concaveQuadrant) (hz0 : z ≠ 0) :
    concaveCornerRot * z ∈ slitPlane := by
  have hge := arg_ge_of_mem_concaveQuadrant hz
  have hle := arg_le_pi z
  rw [concaveCornerRot_mul hz0, mem_slitPlane_iff]
  simp only [exp_re, exp_im, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im,
    mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
  by_cases h : |arg z - π / 4| < π / 2
  · left
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp h))
  · right
    apply mul_ne_zero (Real.exp_pos _).ne'
    rcases le_or_gt 0 (arg z - π / 4) with h0 | h0
    · exact (Real.sin_pos_of_pos_of_lt_pi (by
        rw [abs_of_nonneg h0] at h
        linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt h0 (by linarith [Real.pi_pos])).ne

theorem mem_slitPlane_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) (hw0 : w ≠ 0) : w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hw.lt_or_eq with h | h
  · exact Or.inl h
  · right
    intro him
    exact hw0 (Complex.ext h.symm him)

theorem continuousOn_concaveCornerMap : ContinuousOn concaveCornerMap concaveQuadrant := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have hmul : ContinuousAt (fun x : ℂ => concaveCornerRot * x) z :=
    (continuous_const.mul continuous_id).continuousAt
  by_cases hz0 : z = 0
  · subst hz0
    have h := continuousAt_cpow_const_of_re_pos (z := concaveCornerRot * 0) (w := (2 / 3 : ℂ))
      (Or.inl (by simp)) (by norm_num)
    exact h.comp hmul
  · exact (continuousAt_cpow_const (concaveCornerRot_mul_mem_slitPlane hz hz0)).comp hmul

theorem continuousOn_concaveCornerInv : ContinuousOn concaveCornerInv {w | 0 ≤ w.re} := by
  intro w hw
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_const.mul
  by_cases hw0 : w = 0
  · subst hw0
    exact continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
  · exact continuousAt_cpow_const (mem_slitPlane_of_re_nonneg hw hw0)

theorem contDiffAt_cpow_const_of_mem_slitPlane {a c : ℂ} (ha : a ∈ slitPlane) :
    ContDiffAt ℝ ∞ (fun x : ℂ => x ^ c) a := by
  have ha0 : a ≠ 0 := slitPlane_ne_zero ha
  have h : ContDiffAt ℂ ∞ (fun x : ℂ => exp (log x * c)) a :=
    contDiff_exp.contDiffAt.comp a ((contDiffAt_log ha).mul contDiffAt_const)
  have heq : (fun x : ℂ => exp (log x * c)) =ᶠ[nhds a] (fun x : ℂ => x ^ c) := by
    filter_upwards [isOpen_ne.mem_nhds ha0] with x hx
    rw [cpow_def_of_ne_zero hx]
  exact (h.congr_of_eventuallyEq heq.symm).restrict_scalars ℝ

theorem contDiffAt_concaveCornerMap {z : ℂ} (hz : z ∈ concaveQuadrant) (hz0 : z ≠ 0) :
    ContDiffAt ℝ ∞ concaveCornerMap z :=
  (contDiffAt_cpow_const_of_mem_slitPlane (concaveCornerRot_mul_mem_slitPlane hz hz0)).comp z
    (contDiffAt_const.mul contDiffAt_id)

theorem contDiffAt_concaveCornerInv {w : ℂ} (hw : 0 ≤ w.re) (hw0 : w ≠ 0) :
    ContDiffAt ℝ ∞ concaveCornerInv w :=
  contDiffAt_const.mul (contDiffAt_cpow_const_of_mem_slitPlane (mem_slitPlane_of_re_nonneg hw hw0))

theorem norm_concaveCornerMap {z : ℂ} (hz : z ∈ concaveQuadrant) :
    ‖concaveCornerMap z‖ = ‖z‖ ^ (2 / 3 : ℝ) := by
  by_cases hz0 : z = 0
  · rw [hz0, concaveCornerMap_zero, norm_zero, Real.zero_rpow (by norm_num)]
  rw [concaveCornerMap_eq hz hz0, norm_exp]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero]
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hz0)]
  ring_nf

theorem concaveCornerMap_re_eq_zero_iff {z : ℂ} (hz : z ∈ concaveQuadrant) :
    (concaveCornerMap z).re = 0 ↔ (z.re = 0 ∧ z.im ≤ 0) ∨ (z.im = 0 ∧ z.re ≤ 0) := by
  by_cases hz0 : z = 0
  · rw [hz0, concaveCornerMap_zero]
    simp
  have hge := arg_ge_of_mem_concaveQuadrant hz
  have hle := arg_le_pi z
  rw [concaveCornerMap_eq hz hz0, exp_re]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  rw [mul_eq_zero, or_iff_right (Real.exp_pos _).ne']
  constructor
  · intro hcos
    have hnot : ¬ (-(π / 2) < 2 / 3 * (arg z - π / 4) ∧ 2 / 3 * (arg z - π / 4) < π / 2) :=
      fun h => (Real.cos_pos_of_mem_Ioo h).ne' hcos
    rcases le_or_gt (2 / 3 * (arg z - π / 4)) (-(π / 2)) with h1 | h1
    · left
      have harg : arg z = -(π / 2) := by linarith
      obtain ⟨h1, h2⟩ := arg_eq_neg_pi_div_two_iff.mp harg
      exact ⟨h1, h2.le⟩
    · have h2 : π / 2 ≤ 2 / 3 * (arg z - π / 4) := by
        by_contra h2
        exact hnot ⟨h1, lt_of_not_ge h2⟩
      right
      have harg : arg z = π := le_antisymm hle (by linarith)
      obtain ⟨h1, h2⟩ := arg_eq_pi_iff.mp harg
      exact ⟨h2, h1.le⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hlt : z.im < 0 := lt_of_le_of_ne h2 (fun h => hz0 (Complex.ext h1 h))
      have harg : arg z = -(π / 2) := arg_eq_neg_pi_div_two_iff.mpr ⟨h1, hlt⟩
      rw [harg]
      have : 2 / 3 * (-(π / 2) - π / 4) = -(π / 2) := by ring
      rw [this, Real.cos_neg, Real.cos_pi_div_two]
    · have hlt : z.re < 0 := lt_of_le_of_ne h2 (fun h => hz0 (Complex.ext h h1))
      have harg : arg z = π := arg_eq_pi_iff.mpr ⟨hlt, h1⟩
      rw [harg]
      have : 2 / 3 * (π - π / 4) = π / 2 := by ring
      rw [this, Real.cos_pi_div_two]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ConcaveCornerMap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ConcaveCornerChart.lean ======
section


open Set Complex
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def toHalfSpace (v : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 3 :=
  if h : 0 ≤ v 0 then ⟨v, h⟩ else ⟨0, by simp⟩

theorem toHalfSpace_val {v : EuclideanSpace ℝ (Fin 3)} (h : 0 ≤ v 0) :
    (toHalfSpace v).val = v := by
  simp only [toHalfSpace, dite_eq_left h]

theorem contMDiffWithinAt_toHalfSpace_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Y → EuclideanSpace ℝ (Fin 3)} {s : Set Y} {p : Y}
    (hg : ContDiffWithinAt ℝ ∞ g s p) (hs : ∀ q ∈ s, 0 ≤ g q 0) (hp : p ∈ s) :
    ContMDiffWithinAt 𝓘(ℝ, Y) (𝓡∂ 3) ∞ (fun q => toHalfSpace (g q)) s p := by
  have heq : ∀ q ∈ s, (toHalfSpace (g q)).val = g q := fun q hq =>
    toHalfSpace_val (hs q hq)
  rw [contMDiffWithinAt_iff]
  refine ⟨?_, ?_⟩
  · refine (Topology.IsInducing.subtypeVal
      (t := {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0})).continuousWithinAt_iff.mpr ?_
    exact hg.continuousWithinAt.congr heq (heq p hp)
  · simp only [extChartAt_self_eq, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq,
      preimage_id, inter_univ]
    exact hg.congr heq (heq p hp)

theorem contMDiffAt_comp_val_of_contDiffWithinAt {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {G : EuclideanSpace ℝ (Fin 3) → Y} {y : EuclideanHalfSpace 3}
    (hG : ContDiffWithinAt ℝ ∞ G {v | 0 ≤ v 0} y.val) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Y) ∞ (fun z : EuclideanHalfSpace 3 => G z.val) y := by
  have hrange : range (𝓡∂ 3) = {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0} :=
    range_modelWithCornersEuclideanHalfSpace 3
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · have hc : ContinuousWithinAt G {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0} y.val :=
      hG.continuousWithinAt
    have hv : ContinuousWithinAt (fun z : EuclideanHalfSpace 3 => z.val) univ y :=
      continuous_subtype_val.continuousWithinAt
    exact (continuousWithinAt_univ _ _).mp (hc.comp hv fun z _ => z.2)
  · simp only [extChartAt_self_eq, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
    rw [hrange]
    have heq : ∀ v ∈ {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0},
        ((fun z : EuclideanHalfSpace 3 => G z.val) ∘ (𝓡∂ 3).symm) v = G v := by
      intro v hv
      simp only [Function.comp_apply]
      congr 1
      exact (𝓡∂ 3).right_inv (by rw [hrange]; exact hv)
    exact hG.congr heq (heq _ y.2)

noncomputable def cornerChartVec (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(concaveCornerMap (a + b * I)).re,
    (2 + (concaveCornerMap (a + b * I)).im) * u 0,
    (2 + (concaveCornerMap (a + b * I)).im) * u 1]

noncomputable def cornerChartPlane (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y 1, y 2]

noncomputable def cornerChartInvZ (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  concaveCornerInv (y 0 + (‖cornerChartPlane y‖ - 2) * I)

theorem cornerChartVec_zero_coord (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    cornerChartVec a b u 0 = (concaveCornerMap (a + b * I)).re := rfl

theorem cornerChartVec_plane (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    cornerChartPlane (cornerChartVec a b u) = (2 + (concaveCornerMap (a + b * I)).im) • u := by
  ext i
  fin_cases i <;> simp [cornerChartPlane, cornerChartVec]

theorem cornerChartVec_nonneg {a b : ℝ} (hab : a + b * I ∈ concaveQuadrant)
    (u : EuclideanSpace ℝ (Fin 2)) : 0 ≤ cornerChartVec a b u 0 :=
  concaveCornerMap_re_nonneg hab

theorem abs_im_concaveCornerMap_lt {z : ℂ} (hz : z ∈ concaveQuadrant) (hz1 : ‖z‖ < 1) :
    |(concaveCornerMap z).im| < 1 := by
  calc |(concaveCornerMap z).im| ≤ ‖concaveCornerMap z‖ := abs_im_le_norm _
    _ = ‖z‖ ^ (2 / 3 : ℝ) := norm_concaveCornerMap hz
    _ < 1 := Real.rpow_lt_one (norm_nonneg z) hz1 (by norm_num)

theorem norm_cornerChartPlane_cornerChartVec {a b : ℝ} (hab : a + b * I ∈ concaveQuadrant)
    (hab1 : ‖a + b * I‖ < 1) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ‖cornerChartPlane (cornerChartVec a b u)‖ = 2 + (concaveCornerMap (a + b * I)).im := by
  have h := abs_im_concaveCornerMap_lt hab hab1
  rw [cornerChartVec_plane, norm_smul, hu, mul_one, Real.norm_of_nonneg]
  linarith [(abs_lt.mp h).1]

theorem cornerChartInvZ_cornerChartVec {a b : ℝ} (hab : a + b * I ∈ concaveQuadrant)
    (hab1 : ‖a + b * I‖ < 1) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    cornerChartInvZ (cornerChartVec a b u) = a + b * I := by
  unfold cornerChartInvZ
  rw [norm_cornerChartPlane_cornerChartVec hab hab1 hu, cornerChartVec_zero_coord]
  have : ((concaveCornerMap (a + b * I)).re : ℂ) +
      ((2 + (concaveCornerMap (a + b * I)).im - 2 : ℝ) : ℂ) * I =
      concaveCornerMap (a + b * I) := by
    apply Complex.ext <;> simp
  push_cast at this ⊢
  rw [this, concaveCornerInv_map hab]

theorem cornerChartPlane_normalize {a b : ℝ} (hab : a + b * I ∈ concaveQuadrant)
    (hab1 : ‖a + b * I‖ < 1) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ‖cornerChartPlane (cornerChartVec a b u)‖⁻¹ • cornerChartPlane (cornerChartVec a b u) = u := by
  have h := abs_im_concaveCornerMap_lt hab hab1
  have hpos : 0 < 2 + (concaveCornerMap (a + b * I)).im := by linarith [(abs_lt.mp h).1]
  rw [norm_cornerChartPlane_cornerChartVec hab hab1 hu, cornerChartVec_plane, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

theorem cornerChartInvZ_mem {y : EuclideanSpace ℝ (Fin 3)} (hy : 0 ≤ y 0) :
    cornerChartInvZ y ∈ concaveQuadrant :=
  concaveCornerInv_mem (by simpa using hy)

theorem cornerChartVec_inv {y : EuclideanSpace ℝ (Fin 3)} (hy : 0 ≤ y 0)
    (hv : cornerChartPlane y ≠ 0) :
    cornerChartVec (cornerChartInvZ y).re (cornerChartInvZ y).im
      (‖cornerChartPlane y‖⁻¹ • cornerChartPlane y) = y := by
  have hK : concaveCornerMap (cornerChartInvZ y) = y 0 + (‖cornerChartPlane y‖ - 2) * I :=
    concaveCornerMap_inv (by simpa using hy)
  have hn : ‖cornerChartPlane y‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h1 : (cornerChartPlane y) 0 = y 1 := rfl
  have h2 : (cornerChartPlane y) 1 = y 2 := rfl
  ext i
  fin_cases i
  · simp only [cornerChartVec, Complex.re_add_im, hK]
    simp
  · simp only [cornerChartVec, Complex.re_add_im, hK]
    simp [h1]
    field_simp
  · simp only [cornerChartVec, Complex.re_add_im, hK]
    simp [h2]
    field_simp

theorem cornerChartVec_zero_coord_eq_zero_iff {a b : ℝ} (hab : a + b * I ∈ concaveQuadrant)
    (u : EuclideanSpace ℝ (Fin 2)) :
    cornerChartVec a b u 0 = 0 ↔ (a = 0 ∧ b ≤ 0) ∨ (b = 0 ∧ a ≤ 0) := by
  rw [cornerChartVec_zero_coord, concaveCornerMap_re_eq_zero_iff hab]
  simp

theorem contDiffAt_cornerChartVec {a b : ℝ} (hab : a + b * I ∈ concaveQuadrant)
    (hab0 : a + b * I ≠ 0) (u : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => cornerChartVec q.1 q.2.1 q.2.2)
      (a, b, u) := by
  have hz : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) =>
      concaveCornerMap ((q.1 : ℂ) + (q.2.1 : ℂ) * I)) (a, b, u) := by
    have hl : ContDiff ℝ ∞ (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) =>
        (q.1 : ℂ) + (q.2.1 : ℂ) * I) :=
      (ofRealCLM.contDiff.comp contDiff_fst).add
        ((ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul contDiff_const)
    exact (contDiffAt_concaveCornerMap hab hab0).comp (a, b, u) hl.contDiffAt
  have hre := reCLM.contDiff.contDiffAt.comp (a, b, u) hz
  have him := imCLM.contDiff.contDiffAt.comp (a, b, u) hz
  have hu0 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => q.2.2 0) (a, b, u) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff.comp
      (contDiff_snd.comp contDiff_snd)).contDiffAt
  have hu1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => q.2.2 1) (a, b, u) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).contDiff.comp
      (contDiff_snd.comp contDiff_snd)).contDiffAt
  apply (contDiffAt_piLp 2).2
  intro i
  fin_cases i
  · exact hre
  · exact (contDiffAt_const.add him).mul hu0
  · exact (contDiffAt_const.add him).mul hu1

theorem contDiffAt_cornerChartInv {y : EuclideanSpace ℝ (Fin 3)} (hy : 0 ≤ y 0)
    (hv : cornerChartPlane y ≠ 0) (hz : cornerChartInvZ y ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) =>
      ((cornerChartInvZ y).re, (cornerChartInvZ y).im,
        ‖cornerChartPlane y‖⁻¹ • cornerChartPlane y)) y := by
  have hP : ContDiff ℝ ∞ cornerChartPlane := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i
    · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 1).contDiff
    · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).contDiff
  have hN : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => ‖cornerChartPlane y‖) y :=
    (contDiffAt_norm ℝ hv).comp y hP.contDiffAt
  have harg : (y 0 : ℂ) + ((‖cornerChartPlane y‖ - 2 : ℝ) : ℂ) * I ≠ 0 := by
    intro h
    apply hz
    unfold cornerChartInvZ
    push_cast at h
    rw [h, concaveCornerInv_zero]
  have hre : 0 ≤ ((y 0 : ℂ) + ((‖cornerChartPlane y‖ - 2 : ℝ) : ℂ) * I).re := by simpa using hy
  have hw : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) =>
      (y 0 : ℂ) + ((‖cornerChartPlane y‖ - 2 : ℝ) : ℂ) * I) y := by
    have h0 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => y 0) y :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0).contDiff.contDiffAt
    exact (ofRealCLM.contDiff.contDiffAt.comp y h0).add
      ((ofRealCLM.contDiff.contDiffAt.comp y (hN.sub contDiffAt_const)).mul contDiffAt_const)
  have hZ : ContDiffAt ℝ ∞ cornerChartInvZ y := by
    have h := (contDiffAt_concaveCornerInv hre harg).comp y hw
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' => ?_)
    simp only [Function.comp_apply, cornerChartInvZ]
    push_cast
    rfl
  refine (reCLM.contDiff.contDiffAt.comp y hZ).prodMk
    ((imCLM.contDiff.contDiffAt.comp y hZ).prodMk ?_)
  exact (hN.inv (norm_ne_zero_iff.mpr hv)).smul hP.contDiffAt

theorem continuousOn_cornerChartVec :
    ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => cornerChartVec q.1 q.2.1 q.2.2)
      {q | (q.1 : ℂ) + q.2.1 * I ∈ concaveQuadrant} := by
  have hl : Continuous (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) =>
      (q.1 : ℂ) + (q.2.1 : ℂ) * I) := by fun_prop
  have hz : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) =>
      concaveCornerMap ((q.1 : ℂ) + (q.2.1 : ℂ) * I))
      {q | (q.1 : ℂ) + q.2.1 * I ∈ concaveQuadrant} :=
    continuousOn_concaveCornerMap.comp hl.continuousOn fun q hq => hq
  have hre := continuous_re.comp_continuousOn hz
  have him := continuous_im.comp_continuousOn hz
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.2
  intro i
  fin_cases i
  · exact hre
  · exact (continuousOn_const.add him).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
        (continuous_snd.comp continuous_snd)).continuousOn
  · exact (continuousOn_const.add him).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
        (continuous_snd.comp continuous_snd)).continuousOn

theorem continuousOn_cornerChartInv :
    ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) =>
      ((cornerChartInvZ y).re, (cornerChartInvZ y).im,
        ‖cornerChartPlane y‖⁻¹ • cornerChartPlane y))
      {y | 0 ≤ y 0 ∧ cornerChartPlane y ≠ 0} := by
  have hP : Continuous cornerChartPlane := by
    unfold cornerChartPlane
    fun_prop
  have hw : Continuous (fun y : EuclideanSpace ℝ (Fin 3) =>
      (y 0 : ℂ) + ((‖cornerChartPlane y‖ - 2 : ℝ) : ℂ) * I) := by fun_prop
  have hZ : ContinuousOn cornerChartInvZ {y | 0 ≤ y 0 ∧ cornerChartPlane y ≠ 0} := by
    have h := continuousOn_concaveCornerInv.comp hw.continuousOn
      (fun y (hy : y ∈ {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 0 ∧ cornerChartPlane y ≠ 0}) => by
        change 0 ≤ ((y 0 : ℂ) + ((‖cornerChartPlane y‖ - 2 : ℝ) : ℂ) * I).re
        simpa using hy.1)
    refine h.congr fun y _ => ?_
    simp only [Function.comp_apply, cornerChartInvZ]
    push_cast
    rfl
  refine (continuous_re.comp_continuousOn hZ).prodMk
    ((continuous_im.comp_continuousOn hZ).prodMk ?_)
  intro y hy
  exact ((continuous_norm.comp hP).continuousAt.inv₀ (norm_ne_zero_iff.mpr hy.2)).smul
    hP.continuousAt |>.continuousWithinAt

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ConcaveCornerChart.lean ======
