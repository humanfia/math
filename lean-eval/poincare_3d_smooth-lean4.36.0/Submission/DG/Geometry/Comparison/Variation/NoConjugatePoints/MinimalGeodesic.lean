-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/IndexForm/Uniqueness.lean, DifferentialGeometry/Analysis/ODE/IndexForm/NegativeDirection.lean, DifferentialGeometry/Analysis/ODE/IndexForm/SmoothNegativeDirection.lean, DifferentialGeometry/Geometry/Comparison/Variation/SecondVariation/NegativeDirection.lean, DifferentialGeometry/Geometry/Comparison/Variation/NoConjugatePoints/MinimalGeodesic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Variation.PerpendicularFrame.IndexForm
import Submission.DG.Analysis.ODE.Gronwall.SecondOrder
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Analysis.Calculus.Cutoff.Profile
import Submission.DG.Analysis.Calculus.Cutoff.Compact
import Submission.DG.Analysis.Calculus.Cutoff.Clamp.Smooth
import Submission.DG.Geometry.Comparison.Variation.SecondVariation.Minimizer
import Submission.DG.Geometry.Exponential.Variation.Radial
import Submission.DG.Geometry.Exponential.ConjugatePoint.Basic
import Submission.DG.Geometry.Exponential.Intrinsic.Geodesic.Smoothness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/IndexForm/Uniqueness.lean ======
section


set_option autoImplicit false

open Set

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem ode2_zero
    {Y V W : ℝ → F} {C b : ℝ}
    (hC : 0 ≤ C)
    (hYcont : ContinuousOn Y (Icc 0 b))
    (hVcont : ContinuousOn V (Icc 0 b))
    (hYderiv : ∀ t ∈ Ico 0 b, HasDerivWithinAt Y (V t) (Ici t) t)
    (hVderiv : ∀ t ∈ Ico 0 b, HasDerivWithinAt V (W t) (Ici t) t)
    (hWbound : ∀ t ∈ Ico 0 b, ‖W t‖ ≤ C * ‖Y t‖)
    (hY0 : Y 0 = 0) (hV0 : V 0 = 0) :
    ∀ t ∈ Icc 0 b, Y t = 0 := by
  have hbound : ∀ t ∈ Ico 0 b, ‖W t‖ ≤ C * ‖Y t‖ + 0 := by
    intro t ht
    simpa using hWbound t ht
  have hnormY0 : ‖Y 0‖ ≤ 0 := by simp [hY0]
  have hnormV0 : ‖V 0‖ ≤ 0 := by simp [hV0]
  have hgronwall := DifferentialGeometry.norm_le_gronwall_secondOrder
    (Y := Y) (Y' := V) (Y'' := W) hC le_rfl hYcont hVcont
    hYderiv hVderiv hbound hnormY0 hnormV0
  have hzero : ∀ t : ℝ, gronwallBound 0 (max C 1) 0 t = 0 := by
    intro t
    have h := DifferentialGeometry.gronwallBound_zero_mul_eps
      (K := max C 1) (eps := (1 : ℝ)) (a := (0 : ℝ)) (x := t)
    simpa using h
  intro t ht
  have hnorm := hgronwall t ht
  rw [hzero t] at hnorm
  exact norm_le_zero_iff.mp hnorm

namespace IsJacobiFieldOn

theorem eq_zero_of_interior
    {R : ℝ → F →L[ℝ] F} {a b c C : ℝ} {y v : ℝ → F}
    (hsol : IsJacobiFieldOn R a b y v)
    (hc : c ∈ Ioo a b) (hC : 0 ≤ C)
    (hR : ∀ t ∈ Icc a b, ‖R t‖ ≤ C)
    (hyc : y c = 0) (hvc : v c = 0) :
    ∀ t ∈ Icc a b, y t = 0 ∧ v t = 0 := by
  let Bpos : ℝ := b - c
  let Ypos : ℝ → F := fun t => y (c + t)
  let Vpos : ℝ → F := fun t => v (c + t)
  let Wpos : ℝ → F := fun t => -(R (c + t)) (y (c + t))
  have hBpos : 0 < Bpos := by
    dsimp [Bpos]
    linarith [hc.2]
  have hmap_pos : MapsTo (fun t : ℝ => c + t) (Icc 0 Bpos) (Icc a b) := by
    intro t ht
    constructor
    · linarith [hc.1, ht.1]
    · dsimp [Bpos] at ht
      linarith [ht.2]
  have hYpos_cont : ContinuousOn Ypos (Icc 0 Bpos) := by
    exact hsol.contOn_fst.comp
      (continuous_const.add continuous_id).continuousOn hmap_pos
  have hVpos_cont : ContinuousOn Vpos (Icc 0 Bpos) := by
    exact hsol.contOn_snd.comp
      (continuous_const.add continuous_id).continuousOn hmap_pos
  have hYpos_deriv :
      ∀ t ∈ Ico 0 Bpos, HasDerivWithinAt Ypos (Vpos t) (Ici t) t := by
    intro t ht
    have hu : c + t ∈ Ioo a b := by
      constructor
      · linarith [hc.1, ht.1]
      · dsimp [Bpos] at ht
        linarith [ht.2]
    have hbase := (hsol.deriv_fst (c + t) (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)
    have hshift : HasDerivAt (fun s : ℝ => c + s) 1 t := by
      change HasDerivAt ((fun _ : ℝ => c) + id) 1 t
      simpa only [zero_add] using (hasDerivAt_const t c).add (hasDerivAt_id t)
    have hcomp := hbase.scomp t hshift
    change HasDerivWithinAt (y ∘ HAdd.hAdd c) (v (c + t)) (Ici t) t
    simpa only [one_smul] using hcomp.hasDerivWithinAt
  have hVpos_deriv :
      ∀ t ∈ Ico 0 Bpos, HasDerivWithinAt Vpos (Wpos t) (Ici t) t := by
    intro t ht
    have hu : c + t ∈ Ioo a b := by
      constructor
      · linarith [hc.1, ht.1]
      · dsimp [Bpos] at ht
        linarith [ht.2]
    have hbase := (hsol.deriv_snd (c + t) (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)
    have hshift : HasDerivAt (fun s : ℝ => c + s) 1 t := by
      change HasDerivAt ((fun _ : ℝ => c) + id) 1 t
      simpa only [zero_add] using (hasDerivAt_const t c).add (hasDerivAt_id t)
    have hcomp := hbase.scomp t hshift
    change HasDerivWithinAt (v ∘ HAdd.hAdd c)
      (-(R (c + t)) (y (c + t))) (Ici t) t
    simpa only [one_smul] using hcomp.hasDerivWithinAt
  have hWpos_bound : ∀ t ∈ Ico 0 Bpos, ‖Wpos t‖ ≤ C * ‖Ypos t‖ := by
    intro t ht
    have htIcc : t ∈ Icc 0 Bpos := Ico_subset_Icc_self ht
    have hu := hmap_pos htIcc
    calc
      ‖Wpos t‖ = ‖(R (c + t)) (y (c + t))‖ := by simp only [Wpos, norm_neg]
      _ ≤ ‖R (c + t)‖ * ‖y (c + t)‖ := (R (c + t)).le_opNorm _
      _ ≤ C * ‖y (c + t)‖ :=
        mul_le_mul_of_nonneg_right (hR (c + t) hu) (norm_nonneg _)
      _ = C * ‖Ypos t‖ := rfl
  have hYpos0 : Ypos 0 = 0 := by simpa [Ypos] using hyc
  have hVpos0 : Vpos 0 = 0 := by simpa [Vpos] using hvc
  have hpos_zero : ∀ t ∈ Icc 0 Bpos, Ypos t = 0 :=
    ode2_zero hC hYpos_cont hVpos_cont hYpos_deriv hVpos_deriv
      hWpos_bound hYpos0 hVpos0
  have hy_pos : ∀ t ∈ Icc c b, y t = 0 := by
    intro t ht
    have htc : t - c ∈ Icc 0 Bpos := by
      dsimp [Bpos]
      constructor <;> linarith [ht.1, ht.2]
    have hzero := hpos_zero (t - c) htc
    change y (c + (t - c)) = 0 at hzero
    have heq : c + (t - c) = t := by ring
    simpa only [heq] using hzero
  let Bneg : ℝ := c - a
  let Yneg : ℝ → F := fun t => y (c - t)
  let Vneg : ℝ → F := fun t => -v (c - t)
  let Wneg : ℝ → F := fun t => -(R (c - t)) (y (c - t))
  have hBneg : 0 < Bneg := by
    dsimp [Bneg]
    linarith [hc.1]
  have hmap_neg : MapsTo (fun t : ℝ => c - t) (Icc 0 Bneg) (Icc a b) := by
    intro t ht
    constructor
    · dsimp [Bneg] at ht
      linarith [ht.2]
    · linarith [hc.2, ht.1]
  have hYneg_cont : ContinuousOn Yneg (Icc 0 Bneg) := by
    exact hsol.contOn_fst.comp
      (continuous_const.sub continuous_id).continuousOn hmap_neg
  have hVneg_cont : ContinuousOn Vneg (Icc 0 Bneg) := by
    exact (hsol.contOn_snd.comp
      (continuous_const.sub continuous_id).continuousOn hmap_neg).neg
  have hYneg_deriv :
      ∀ t ∈ Ico 0 Bneg, HasDerivWithinAt Yneg (Vneg t) (Ici t) t := by
    intro t ht
    have hu : c - t ∈ Ioo a b := by
      constructor
      · dsimp [Bneg] at ht
        linarith [ht.2]
      · linarith [hc.2, ht.1]
    have hbase := (hsol.deriv_fst (c - t) (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)
    have hshift : HasDerivAt (fun s : ℝ => c - s) (-1) t := by
      change HasDerivAt ((fun _ : ℝ => c) - id) (-1) t
      simpa only [zero_sub] using (hasDerivAt_const t c).sub (hasDerivAt_id t)
    have hcomp := hbase.scomp t hshift
    change HasDerivWithinAt (y ∘ fun s : ℝ => c - s) (-v (c - t)) (Ici t) t
    simpa only [neg_one_smul] using hcomp.hasDerivWithinAt
  have hVneg_deriv :
      ∀ t ∈ Ico 0 Bneg, HasDerivWithinAt Vneg (Wneg t) (Ici t) t := by
    intro t ht
    have hu : c - t ∈ Ioo a b := by
      constructor
      · dsimp [Bneg] at ht
        linarith [ht.2]
      · linarith [hc.2, ht.1]
    have hbase := (hsol.deriv_snd (c - t) (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)
    have hshift : HasDerivAt (fun s : ℝ => c - s) (-1) t := by
      change HasDerivAt ((fun _ : ℝ => c) - id) (-1) t
      simpa only [zero_sub] using (hasDerivAt_const t c).sub (hasDerivAt_id t)
    have hcomp := (hbase.scomp t hshift).neg
    change HasDerivWithinAt (-v ∘ fun s : ℝ => c - s)
      (-(R (c - t)) (y (c - t))) (Ici t) t
    simpa only [neg_one_smul, neg_neg] using hcomp.hasDerivWithinAt
  have hWneg_bound : ∀ t ∈ Ico 0 Bneg, ‖Wneg t‖ ≤ C * ‖Yneg t‖ := by
    intro t ht
    have htIcc : t ∈ Icc 0 Bneg := Ico_subset_Icc_self ht
    have hu := hmap_neg htIcc
    calc
      ‖Wneg t‖ = ‖(R (c - t)) (y (c - t))‖ := by simp only [Wneg, norm_neg]
      _ ≤ ‖R (c - t)‖ * ‖y (c - t)‖ := (R (c - t)).le_opNorm _
      _ ≤ C * ‖y (c - t)‖ :=
        mul_le_mul_of_nonneg_right (hR (c - t) hu) (norm_nonneg _)
      _ = C * ‖Yneg t‖ := rfl
  have hYneg0 : Yneg 0 = 0 := by simpa [Yneg] using hyc
  have hVneg0 : Vneg 0 = 0 := by simpa [Vneg] using congrArg Neg.neg hvc
  have hneg_zero : ∀ t ∈ Icc 0 Bneg, Yneg t = 0 :=
    ode2_zero hC hYneg_cont hVneg_cont hYneg_deriv hVneg_deriv
      hWneg_bound hYneg0 hVneg0
  have hy_neg : ∀ t ∈ Icc a c, y t = 0 := by
    intro t ht
    have hct : c - t ∈ Icc 0 Bneg := by
      dsimp [Bneg]
      constructor <;> linarith [ht.1, ht.2]
    have hzero := hneg_zero (c - t) hct
    simpa only [Yneg, sub_sub_cancel] using hzero
  have hy_zero : ∀ t ∈ Icc a b, y t = 0 := by
    intro t ht
    rcases le_total t c with htc | hct
    · exact hy_neg t ⟨ht.1, htc⟩
    · exact hy_pos t ⟨hct, ht.2⟩
  have hab : a < b := hc.1.trans hc.2
  have hv_zero : ∀ t ∈ Icc a b, v t = 0 := by
    intro t ht
    have hzero_deriv : HasDerivWithinAt y 0 (Icc a b) t := by
      refine (hasDerivWithinAt_const t (Icc a b) (0 : F)).congr_of_mem ?_ ht
      intro s hs
      exact hy_zero s hs
    have hderiv_eq := (uniqueDiffOn_Icc hab t ht).eq_deriv
      (Icc a b) hzero_deriv (hsol.deriv_fst t ht)
    exact hderiv_eq.symm
  intro t ht
  exact ⟨hy_zero t ht, hv_zero t ht⟩

end IsJacobiFieldOn

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/IndexForm/Uniqueness.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/IndexForm/NegativeDirection.lean ======
section


set_option autoImplicit false

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section


namespace DifferentialGeometry.Analysis.ODE

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def indexTestFieldTo (L : ℝ) (q : F) (t : ℝ) : F :=
  (t * (L - t)) • q

def indexTestDerivTo (L : ℝ) (q : F) (t : ℝ) : F :=
  (L - 2 * t) • q

theorem indexTestFieldTo_hasDerivAt (L : ℝ) (q : F) (t : ℝ) :
    HasDerivAt (indexTestFieldTo L q) (indexTestDerivTo L q t) t := by
  have hscalar :
      HasDerivAt (fun s : ℝ => s * (L - s)) (L - 2 * t) t := by
    change HasDerivAt ((fun s : ℝ => s) * fun s => L - s) (L - 2 * t) t
    have hder : L - 2 * t = 1 * (L - t) + t * -1 := by ring
    rw [hder]
    exact (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub L)
  unfold indexTestFieldTo indexTestDerivTo
  exact hscalar.smul_const q

theorem indexTestFieldTo_continuous (L : ℝ) (q : F) :
    Continuous (indexTestFieldTo L q) := by
  unfold indexTestFieldTo
  fun_prop

theorem indexTestDerivTo_continuous (L : ℝ) (q : F) :
    Continuous (indexTestDerivTo L q) := by
  unfold indexTestDerivTo
  fun_prop

theorem indexTestFieldTo_contDiff (L : ℝ) (q : F) :
    ContDiff ℝ ∞ (indexTestFieldTo L q) := by
  unfold indexTestFieldTo
  fun_prop

abbrev indexTestField (q : F) (t : ℝ) : F :=
  indexTestFieldTo 1 q t

abbrev indexTestDeriv (q : F) (t : ℝ) : F :=
  indexTestDerivTo 1 q t

theorem indexTestField_hasDerivAt (q : F) (t : ℝ) :
    HasDerivAt (indexTestField q) (indexTestDeriv q t) t := by
  simpa only [indexTestField, indexTestDeriv] using indexTestFieldTo_hasDerivAt 1 q t

theorem indexTestField_continuous (q : F) : Continuous (indexTestField q) := by
  simpa only [indexTestField] using indexTestFieldTo_continuous 1 q

theorem indexTestDeriv_continuous (q : F) : Continuous (indexTestDeriv q) := by
  simpa only [indexTestDeriv] using indexTestDerivTo_continuous 1 q

theorem indexTestField_contDiff (q : F) :
    ContDiff ℝ ∞ (indexTestField q) := by
  simpa only [indexTestField] using indexTestFieldTo_contDiff 1 q

theorem contDiffOn_jacobi_system
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F} {J : Set ℝ}
    (hJ : IsOpen J)
    (hR : ContDiffOn ℝ ∞ R J)
    (hy : ∀ t ∈ J, HasDerivAt y (v t) t)
    (hv : ∀ t ∈ J, HasDerivAt v (-(R t) (y t)) t)
    (n : ℕ) :
    ContDiffOn ℝ n y J ∧ ContDiffOn ℝ n v J := by
  have hdy : DifferentiableOn ℝ y J :=
    fun t ht => (hy t ht).differentiableAt.differentiableWithinAt
  have hdv : DifferentiableOn ℝ v J :=
    fun t ht => (hv t ht).differentiableAt.differentiableWithinAt
  have hddy : ∀ t ∈ J, deriv y t = v t :=
    fun t ht => (hy t ht).deriv
  have hddv : ∀ t ∈ J, deriv v t = -(R t) (y t) :=
    fun t ht => (hv t ht).deriv
  induction n with
  | zero =>
      exact
        ⟨contDiffOn_zero.mpr hdy.continuousOn,
          contDiffOn_zero.mpr hdv.continuousOn⟩
  | succ n ih =>
      obtain ⟨hyn, hvn⟩ := ih
      have hRn : ContDiffOn ℝ n R J := contDiffOn_infty.mp hR n
      have hderiv_y : ContDiffOn ℝ n (deriv y) J :=
        hvn.congr hddy
      have hderiv_v : ContDiffOn ℝ n (deriv v) J :=
        ((hRn.clm_apply hyn).neg).congr hddv
      exact
        ⟨(contDiffOn_succ_iff_deriv_of_isOpen hJ).mpr
            ⟨hdy, by simp, hderiv_y⟩,
          (contDiffOn_succ_iff_deriv_of_isOpen hJ).mpr
            ⟨hdv, by simp, hderiv_v⟩⟩

theorem contDiffOn_infty_jacobi_system
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F} {J : Set ℝ}
    (hJ : IsOpen J)
    (hR : ContDiffOn ℝ ∞ R J)
    (hy : ∀ t ∈ J, HasDerivAt y (v t) t)
    (hv : ∀ t ∈ J, HasDerivAt v (-(R t) (y t)) t) :
    ContDiffOn ℝ ∞ y J ∧ ContDiffOn ℝ ∞ v J :=
  ⟨contDiffOn_infty.mpr fun n => (contDiffOn_jacobi_system hJ hR hy hv n).1,
    contDiffOn_infty.mpr fun n => (contDiffOn_jacobi_system hJ hR hy hv n).2⟩

private theorem exists_quad_neg {κ Q : ℝ} (hκ : 0 < κ) :
    ∃ s : ℝ, 2 * s * κ + s ^ 2 * Q < 0 := by
  have hden : 0 < |Q| + 1 := by positivity
  let s : ℝ := -κ / (|Q| + 1)
  have hsneg : s < 0 := by
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hκ) hden
  have hsQ : |s * Q| < κ := by
    simp only [s]
    rw [abs_mul, abs_div, abs_neg, abs_of_pos hκ, abs_of_pos hden,
      div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [abs_nonneg Q]
  have hsum : 0 < 2 * κ + s * Q := by
    linarith [(abs_lt.mp hsQ).1]
  refine ⟨s, ?_⟩
  calc
    2 * s * κ + s ^ 2 * Q = s * (2 * κ + s * Q) := by ring
    _ < 0 := mul_neg_of_neg_of_pos hsneg hsum

namespace IsJacobiFieldOn

theorem mono
    {R : ℝ → F →L[ℝ] F} {a b a' b' : ℝ} {y v : ℝ → F}
    (hsol : IsJacobiFieldOn R a b y v)
    (ha : a ≤ a') (hb : b' ≤ b) :
    IsJacobiFieldOn R a' b' y v := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  exact
    { deriv_fst := fun t ht => (hsol.deriv_fst t (hsub ht)).mono hsub
      deriv_snd := fun t ht => (hsol.deriv_snd t (hsub ht)).mono hsub }

theorem velocity_ne_zero_of_position_eq_zero
    {R : ℝ → F →L[ℝ] F} {a b c : ℝ} {y v : ℝ → F}
    (hsol : IsJacobiFieldOn R a b y v)
    (hc : c ∈ Ioo a b)
    (hR : ContinuousOn R (Icc a b))
    (hyc : y c = 0)
    (hne : ∃ t ∈ Icc a b, y t ≠ 0) :
    v c ≠ 0 := by
  have hnorm : ContinuousOn (fun t : ℝ => ‖R t‖) (Icc a b) :=
    continuous_norm.comp_continuousOn hR
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hnorm
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hRbound : ∀ t ∈ Icc a b, ‖R t‖ ≤ max C 0 := by
    intro t ht
    exact (hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  intro hvc
  have hzero := hsol.eq_zero_of_interior hc hC0 hRbound hyc hvc
  obtain ⟨t, ht, hyt⟩ := hne
  exact hyt (hzero t ht).1

theorem indexForm_indexTestFieldTo
    {R : ℝ → F →L[ℝ] F} {L c : ℝ} {y v : ℝ → F}
    (hsol : IsJacobiFieldOn R 0 c y v)
    (hc : 0 ≤ c)
    (hR : ContinuousOn R (Icc 0 c)) :
    indexForm R 0 c y v
        (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c))
      = c * (L - c) * ‖v c‖ ^ 2 := by
  rw [hsol.indexForm_eq_sub hc hR
    (fun t _ => (indexTestFieldTo_hasDerivAt L (v c) t).hasDerivWithinAt)
    (by
      unfold indexTestDerivTo
      fun_prop)]
  simp [indexTestFieldTo, real_inner_smul_right]

theorem indexForm_indexTestField
    {R : ℝ → F →L[ℝ] F} {c : ℝ} {y v : ℝ → F}
    (hsol : IsJacobiFieldOn R 0 c y v)
    (hc : 0 ≤ c)
    (hR : ContinuousOn R (Icc 0 c)) :
    indexForm R 0 c y v (indexTestField (v c)) (indexTestDeriv (v c))
      = c * (1 - c) * ‖v c‖ ^ 2 := by
  simpa only [indexTestField, indexTestDeriv] using
    hsol.indexForm_indexTestFieldTo (L := 1) hc hR

theorem indexForm_indexTestFieldTo_pos
    {R : ℝ → F →L[ℝ] F} {L c : ℝ} {y v : ℝ → F}
    (hsol : IsJacobiFieldOn R 0 c y v)
    (hc : c ∈ Ioo (0 : ℝ) L)
    (hR : ContinuousOn R (Icc 0 c))
    (hvc : v c ≠ 0) :
    0 < indexForm R 0 c y v
      (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c)) := by
  rw [hsol.indexForm_indexTestFieldTo hc.1.le hR]
  have hnorm : 0 < ‖v c‖ := norm_pos_iff.mpr hvc
  exact mul_pos (mul_pos hc.1 (sub_pos.mpr hc.2)) (sq_pos_of_pos hnorm)

theorem indexForm_indexTestField_pos
    {R : ℝ → F →L[ℝ] F} {c : ℝ} {y v : ℝ → F}
    (hsol : IsJacobiFieldOn R 0 c y v)
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hR : ContinuousOn R (Icc 0 c))
    (hvc : v c ≠ 0) :
    0 < indexForm R 0 c y v
      (indexTestField (v c)) (indexTestDeriv (v c)) := by
  simpa only [indexTestField, indexTestDeriv] using
    hsol.indexForm_indexTestFieldTo_pos (L := 1) hc hR hvc

theorem exists_split_neg_on
    {R : ℝ → F →L[ℝ] F} {L c : ℝ} {y v : ℝ → F}
    (hsol : IsJacobiFieldOn R 0 L y v)
    (hc : c ∈ Ioo (0 : ℝ) L)
    (hR : ContinuousOn R (Icc 0 L))
    (hSym : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hy0 : y 0 = 0) (hyc : y c = 0)
    (hne : ∃ t ∈ Icc (0 : ℝ) L, y t ≠ 0) :
    ∃ s : ℝ,
      indexForm R 0 c
          (y + s • indexTestFieldTo L (v c))
          (v + s • indexTestDerivTo L (v c))
          (y + s • indexTestFieldTo L (v c))
          (v + s • indexTestDerivTo L (v c))
        + indexForm R c L
          (s • indexTestFieldTo L (v c))
          (s • indexTestDerivTo L (v c))
          (s • indexTestFieldTo L (v c))
          (s • indexTestDerivTo L (v c)) < 0 := by
  have hsol0c : IsJacobiFieldOn R 0 c y v :=
    hsol.mono le_rfl hc.2.le
  have hR0c : ContinuousOn R (Icc 0 c) :=
    hR.mono (Icc_subset_Icc le_rfl hc.2.le)
  have hRcL : ContinuousOn R (Icc c L) :=
    hR.mono (Icc_subset_Icc hc.1.le le_rfl)
  have hvc : v c ≠ 0 :=
    hsol.velocity_ne_zero_of_position_eq_zero hc hR hyc hne
  have hcross : 0 < indexForm R 0 c y v
      (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c)) :=
    hsol0c.indexForm_indexTestFieldTo_pos hc hR0c hvc
  have hself : indexForm R 0 c y v y v = 0 :=
    hsol0c.indexForm_self_zero hc.1.le hR0c hy0 hyc
  have hyy : IntervalIntegrable
      (indexIntegrand R y v y v) MeasureTheory.volume 0 c :=
    intInt_indexIntegrand
      (by simpa only [uIcc_of_le hc.1.le] using hR0c)
      (by simpa only [uIcc_of_le hc.1.le] using hsol0c.contOn_fst)
      (by simpa only [uIcc_of_le hc.1.le] using hsol0c.contOn_snd)
      (by simpa only [uIcc_of_le hc.1.le] using hsol0c.contOn_fst)
      (by simpa only [uIcc_of_le hc.1.le] using hsol0c.contOn_snd)
  have hyz : IntervalIntegrable
      (indexIntegrand R y v
        (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c)))
      MeasureTheory.volume 0 c :=
    intInt_indexIntegrand
      (by simpa only [uIcc_of_le hc.1.le] using hR0c)
      (by simpa only [uIcc_of_le hc.1.le] using hsol0c.contOn_fst)
      (by simpa only [uIcc_of_le hc.1.le] using hsol0c.contOn_snd)
      (by
        simpa only [uIcc_of_le hc.1.le] using
          (indexTestFieldTo_continuous L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.1.le] using
          (indexTestDerivTo_continuous L (v c)).continuousOn)
  have hzz0c : IntervalIntegrable
      (indexIntegrand R
        (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c))
        (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c)))
      MeasureTheory.volume 0 c :=
    intInt_indexIntegrand
      (by simpa only [uIcc_of_le hc.1.le] using hR0c)
      (by
        simpa only [uIcc_of_le hc.1.le] using
          (indexTestFieldTo_continuous L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.1.le] using
          (indexTestDerivTo_continuous L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.1.le] using
          (indexTestFieldTo_continuous L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.1.le] using
          (indexTestDerivTo_continuous L (v c)).continuousOn)
  have hzzcL : IntervalIntegrable
      (indexIntegrand R
        (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c))
        (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c)))
      MeasureTheory.volume c L :=
    intInt_indexIntegrand
      (by simpa only [uIcc_of_le hc.2.le] using hRcL)
      (by
        simpa only [uIcc_of_le hc.2.le] using
          (indexTestFieldTo_continuous L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.2.le] using
          (indexTestDerivTo_continuous L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.2.le] using
          (indexTestFieldTo_continuous L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.2.le] using
          (indexTestDerivTo_continuous L (v c)).continuousOn)
  have hzero_cont : Continuous (fun _ : ℝ => (0 : F)) := continuous_const
  have h00 : IntervalIntegrable
      (indexIntegrand R (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0))
      MeasureTheory.volume c L :=
    intInt_indexIntegrand
      (by simpa only [uIcc_of_le hc.2.le] using hRcL)
      (by simpa only [uIcc_of_le hc.2.le] using hzero_cont.continuousOn)
      (by simpa only [uIcc_of_le hc.2.le] using hzero_cont.continuousOn)
      (by simpa only [uIcc_of_le hc.2.le] using hzero_cont.continuousOn)
      (by simpa only [uIcc_of_le hc.2.le] using hzero_cont.continuousOn)
  have h0z : IntervalIntegrable
      (indexIntegrand R (fun _ => 0) (fun _ => 0)
        (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c)))
      MeasureTheory.volume c L :=
    intInt_indexIntegrand
      (by simpa only [uIcc_of_le hc.2.le] using hRcL)
      (by simpa only [uIcc_of_le hc.2.le] using hzero_cont.continuousOn)
      (by simpa only [uIcc_of_le hc.2.le] using hzero_cont.continuousOn)
      (by
        simpa only [uIcc_of_le hc.2.le] using
          (indexTestFieldTo_continuous L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.2.le] using
          (indexTestDerivTo_continuous L (v c)).continuousOn)
  have hleft (s : ℝ) :
      indexForm R 0 c
          (y + s • indexTestFieldTo L (v c))
          (v + s • indexTestDerivTo L (v c))
          (y + s • indexTestFieldTo L (v c))
          (v + s • indexTestDerivTo L (v c))
        = indexForm R 0 c y v y v
          + 2 * s * indexForm R 0 c y v
            (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c))
          + s ^ 2 * indexForm R 0 c
            (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c))
            (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c)) :=
    indexForm_add_smul hSym hyy hyz hzz0c s
  have hright (s : ℝ) :
      indexForm R c L
          (s • indexTestFieldTo L (v c))
          (s • indexTestDerivTo L (v c))
          (s • indexTestFieldTo L (v c))
          (s • indexTestDerivTo L (v c))
        = s ^ 2 * indexForm R c L
            (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c))
            (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c)) := by
    have h := indexForm_add_smul
      (R := R) (a := c) (b := L)
      (y := fun _ => (0 : F)) (v := fun _ => (0 : F))
      (z := indexTestFieldTo L (v c)) (w := indexTestDerivTo L (v c))
      hSym h00 h0z hzzcL s
    simpa [indexForm, indexIntegrand] using h
  let κ : ℝ := indexForm R 0 c y v
    (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c))
  let Q : ℝ :=
    indexForm R 0 c
        (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c))
        (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c))
      + indexForm R c L
        (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c))
        (indexTestFieldTo L (v c)) (indexTestDerivTo L (v c))
  have hκ : 0 < κ := by simpa only [κ] using hcross
  obtain ⟨s, hs⟩ := exists_quad_neg hκ (Q := Q)
  refine ⟨s, ?_⟩
  calc
    indexForm R 0 c
          (y + s • indexTestFieldTo L (v c))
          (v + s • indexTestDerivTo L (v c))
          (y + s • indexTestFieldTo L (v c))
          (v + s • indexTestDerivTo L (v c))
        + indexForm R c L
          (s • indexTestFieldTo L (v c))
          (s • indexTestDerivTo L (v c))
          (s • indexTestFieldTo L (v c))
          (s • indexTestDerivTo L (v c))
        = 2 * s * κ + s ^ 2 * Q := by
          rw [hleft s, hright s, hself]
          simp only [zero_add]
          dsimp only [κ, Q]
          ring
    _ < 0 := hs

theorem exists_split_neg
    {R : ℝ → F →L[ℝ] F} {c : ℝ} {y v : ℝ → F}
    (hsol : IsJacobiFieldOn R 0 1 y v)
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hR : ContinuousOn R (Icc 0 1))
    (hSym : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hy0 : y 0 = 0) (hyc : y c = 0)
    (hne : ∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) :
    ∃ s : ℝ,
      indexForm R 0 c
          (y + s • indexTestField (v c))
          (v + s • indexTestDeriv (v c))
          (y + s • indexTestField (v c))
          (v + s • indexTestDeriv (v c))
        + indexForm R c 1
          (s • indexTestField (v c))
          (s • indexTestDeriv (v c))
          (s • indexTestField (v c))
          (s • indexTestDeriv (v c)) < 0 := by
  simpa only [indexTestField, indexTestDeriv] using
    hsol.exists_split_neg_on hc hR hSym hy0 hyc hne

theorem exists_smooth_split
    {R : ℝ → F →L[ℝ] F} {A B c : ℝ} {y v : ℝ → F}
    (hA : A < 0) (hB : 1 < B)
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hR : ContDiffOn ℝ ∞ R (Ioo A B))
    (hSym : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hy : ∀ t ∈ Ioo A B, HasDerivAt y (v t) t)
    (hv : ∀ t ∈ Ioo A B, HasDerivAt v (-(R t) (y t)) t)
    (hy0 : y 0 = 0) (hyc : y c = 0)
    (hne : ∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) :
    ∃ W₀ W₁ : ℝ → F,
      ContDiffOn ℝ ∞ W₀ (Ioo A B)
        ∧ ContDiff ℝ ∞ W₁
        ∧ W₀ 0 = 0
        ∧ W₁ 1 = 0
        ∧ W₀ c = W₁ c
        ∧ indexForm R 0 c W₀ (deriv W₀) W₀ (deriv W₀)
          + indexForm R c 1 W₁ (deriv W₁) W₁ (deriv W₁) < 0 := by
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo A B := by
    intro t ht
    exact ⟨hA.trans_le ht.1, ht.2.trans_lt hB⟩
  have hR01 : ContinuousOn R (Icc (0 : ℝ) 1) :=
    hR.continuousOn.mono h01
  have hsol : IsJacobiFieldOn R 0 1 y v :=
    { deriv_fst := fun t ht => (hy t (h01 ht)).hasDerivWithinAt
      deriv_snd := fun t ht => (hv t (h01 ht)).hasDerivWithinAt }
  obtain ⟨s, hs⟩ :=
    hsol.exists_split_neg hc hR01 hSym hy0 hyc hne
  let Z : ℝ → F := indexTestField (v c)
  let DZ : ℝ → F := indexTestDeriv (v c)
  have hZd : ∀ t, HasDerivAt Z (DZ t) t := by
    intro t
    exact indexTestField_hasDerivAt (v c) t
  have hW₀d : ∀ t ∈ Ioo A B,
      HasDerivAt (y + s • Z) (v t + s • DZ t) t := by
    intro t ht
    exact (hy t ht).add ((hZd t).const_smul s)
  have hdW₀ : ∀ t ∈ Ioo A B,
      deriv (y + s • Z) t = (v + s • DZ) t := by
    intro t ht
    simpa only [Pi.add_apply, Pi.smul_apply] using (hW₀d t ht).deriv
  have hdW₁ : ∀ t,
      deriv (s • Z) t = (s • DZ) t := by
    intro t
    simpa only [Pi.smul_apply] using ((hZd t).const_smul s).deriv
  have hySmooth : ContDiffOn ℝ ∞ y (Ioo A B) :=
    (contDiffOn_infty_jacobi_system isOpen_Ioo hR hy hv).1
  have hZSmooth : ContDiff ℝ ∞ Z := by
    exact indexTestField_contDiff (v c)
  have hW₀Smooth : ContDiffOn ℝ ∞ (y + s • Z) (Ioo A B) :=
    hySmooth.add (hZSmooth.const_smul s).contDiffOn
  have hW₁Smooth : ContDiff ℝ ∞ (s • Z) :=
    hZSmooth.const_smul s
  have h0c : Icc (0 : ℝ) c ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc le_rfl hc.2.le
  have hsub0c : Icc (0 : ℝ) c ⊆ Ioo A B :=
    h0c.trans h01
  have e₀ :
      indexForm R 0 c (y + s • Z) (deriv (y + s • Z))
          (y + s • Z) (deriv (y + s • Z))
        = indexForm R 0 c (y + s • Z) (v + s • DZ)
          (y + s • Z) (v + s • DZ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hc.1.le] at ht
    simp only [indexIntegrand]
    rw [hdW₀ t (hsub0c ht)]
  have e₁ :
      indexForm R c 1 (s • Z) (deriv (s • Z))
          (s • Z) (deriv (s • Z))
        = indexForm R c 1 (s • Z) (s • DZ)
          (s • Z) (s • DZ) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [indexIntegrand]
    rw [hdW₁ t]
  refine ⟨y + s • Z, s • Z, hW₀Smooth, hW₁Smooth, ?_, ?_, ?_, ?_⟩
  · simp [Z, indexTestField, indexTestFieldTo, hy0]
  · simp [Z, indexTestField, indexTestFieldTo]
  · simp [hyc]
  · rw [e₀, e₁]
    exact hs

end IsJacobiFieldOn

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/IndexForm/NegativeDirection.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/IndexForm/SmoothNegativeDirection.lean ======
section


set_option autoImplicit false

open Set intervalIntegral MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private def scaleCoeff (L : ℝ) (R : ℝ → F →L[ℝ] F) (t : ℝ) : F →L[ℝ] F :=
  L ^ 2 • R (L * t)

private def scaleField (L : ℝ) (W : ℝ → F) (t : ℝ) : F :=
  W (L * t)

private def scaleDeriv (L : ℝ) (V : ℝ → F) (t : ℝ) : F :=
  L • V (L * t)

private theorem indexForm_scale
    (L a b : ℝ) (R : ℝ → F →L[ℝ] F) (W V Z U : ℝ → F) :
    indexForm (scaleCoeff L R) a b
        (scaleField L W) (scaleDeriv L V)
        (scaleField L Z) (scaleDeriv L U) =
      L * indexForm R (L * a) (L * b) W V Z U := by
  unfold indexForm
  have hpoint (t : ℝ) :
      indexIntegrand (scaleCoeff L R)
          (scaleField L W) (scaleDeriv L V)
          (scaleField L Z) (scaleDeriv L U) t =
        L ^ 2 * indexIntegrand R W V Z U (L * t) := by
    simp only [indexIntegrand, scaleCoeff, scaleField, scaleDeriv,
      smul_apply, real_inner_smul_left,
      real_inner_smul_right]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  calc
    L ^ 2 * ∫ t in a..b, indexIntegrand R W V Z U (L * t) =
        L * (L * ∫ t in a..b, indexIntegrand R W V Z U (L * t)) := by ring
    _ = L * ∫ t in L * a..L * b, indexIntegrand R W V Z U t := by
      congr 1
      simpa only [smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_mul_left
          (f := fun t => indexIntegrand R W V Z U t) (a := a) (b := b) L)

private def splitWeight (c δ t : ℝ) : ℝ :=
  DifferentialGeometry.Analysis.CutoffProfile.value
    (1 + (t - (c - δ)) / (2 * δ))

private def smoothSplice (c δ : ℝ) (W₀ W₁ : ℝ → F) : ℝ → F :=
  fun t =>
    splitWeight c δ t • W₀ t +
      (1 - splitWeight c δ t) • W₁ t

private theorem splitWeight_contDiff {c δ : ℝ} :
    ContDiff ℝ ∞ (splitWeight c δ) := by
  unfold splitWeight
  apply DifferentialGeometry.Analysis.CutoffProfile.contDiff.comp
  fun_prop

private theorem splitWeight_mem {c δ t : ℝ} :
    splitWeight c δ t ∈ Icc (0 : ℝ) 1 :=
  DifferentialGeometry.Analysis.CutoffProfile.mem_Icc _

private theorem splitWeight_one {c δ t : ℝ} (hδ : 0 < δ)
    (ht : t ≤ c - δ) :
    splitWeight c δ t = 1 := by
  apply DifferentialGeometry.Analysis.CutoffProfile.one_of_le_one
  have hquot :
      (t - (c - δ)) / (2 * δ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

private theorem splitWeight_zero {c δ t : ℝ} (hδ : 0 < δ)
    (ht : c + δ ≤ t) :
    splitWeight c δ t = 0 := by
  apply DifferentialGeometry.Analysis.CutoffProfile.zero_of_two_le
  have hquot :
      1 ≤ (t - (c - δ)) / (2 * δ) :=
    (le_div_iff₀ (by positivity : 0 < 2 * δ)).mpr (by linarith)
  linarith

private theorem splitWeight_hasDeriv {c δ t : ℝ} :
    HasDerivAt (splitWeight c δ)
      (deriv DifferentialGeometry.Analysis.CutoffProfile.value
          (1 + (t - (c - δ)) / (2 * δ)) * (1 / (2 * δ))) t := by
  have harg :
      HasDerivAt (fun s : ℝ => 1 + (s - (c - δ)) / (2 * δ))
        (1 / (2 * δ)) t := by
    exact ((hasDerivAt_const t 1).add
      (((hasDerivAt_id t).sub_const (c - δ)).div_const (2 * δ))).congr_deriv (by ring)
  have hvalue :
      HasDerivAt DifferentialGeometry.Analysis.CutoffProfile.value
        (deriv DifferentialGeometry.Analysis.CutoffProfile.value
          (1 + (t - (c - δ)) / (2 * δ)))
        (1 + (t - (c - δ)) / (2 * δ)) :=
    ((DifferentialGeometry.Analysis.CutoffProfile.contDiff.differentiable
      (by simp)).differentiableAt).hasDerivAt
  exact (hvalue.comp t harg).congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun s => by rfl

private theorem splitWeight_deriv {c δ t : ℝ} :
    deriv (splitWeight c δ) t =
      deriv DifferentialGeometry.Analysis.CutoffProfile.value
          (1 + (t - (c - δ)) / (2 * δ)) * (1 / (2 * δ)) :=
  splitWeight_hasDeriv.deriv

private theorem splitWeight_deriv_le
    {c δ Cη t : ℝ} (hδ : 0 < δ)
    (hCη : ∀ s : ℝ,
      |deriv DifferentialGeometry.Analysis.CutoffProfile.value s| ≤ Cη) :
    |deriv (splitWeight c δ) t| ≤ Cη / (2 * δ) := by
  rw [splitWeight_deriv, abs_mul, abs_of_pos
    (by positivity : 0 < (1 / (2 * δ) : ℝ))]
  simpa only [div_eq_mul_inv, one_mul] using
    (mul_le_mul_of_nonneg_right
      (hCη (1 + (t - (c - δ)) / (2 * δ)))
      (by positivity : 0 ≤ (2 * δ)⁻¹))

private theorem splice_contDiff
    {c δ : ℝ} {W₀ W₁ : ℝ → F}
    (hW₀ : ContDiff ℝ ∞ W₀)
    (hW₁ : ContDiff ℝ ∞ W₁) :
    ContDiff ℝ ∞ (smoothSplice c δ W₀ W₁) := by
  unfold smoothSplice
  exact ((splitWeight_contDiff).smul hW₀).add
    ((contDiff_const.sub splitWeight_contDiff).smul hW₁)

private theorem splice_deriv
    {c δ : ℝ} {W₀ W₁ : ℝ → F}
    (hW₀ : ContDiff ℝ ∞ W₀)
    (hW₁ : ContDiff ℝ ∞ W₁)
    (t : ℝ) :
    deriv (smoothSplice c δ W₀ W₁) t =
        splitWeight c δ t • deriv W₀ t
      + (1 - splitWeight c δ t) • deriv W₁ t
      + deriv (splitWeight c δ) t • (W₀ t - W₁ t) := by
  have hη :
      HasDerivAt (splitWeight c δ)
        (deriv (splitWeight c δ) t) t :=
    (splitWeight_contDiff.differentiable (by simp) t).hasDerivAt
  have h₀ : HasDerivAt W₀ (deriv W₀ t) t :=
    (hW₀.differentiable (by simp) t).hasDerivAt
  have h₁ : HasDerivAt W₁ (deriv W₁ t) t :=
    (hW₁.differentiable (by simp) t).hasDerivAt
  have h :=
    (hη.smul h₀).add (((hasDerivAt_const t 1).sub hη).smul h₁)
  change deriv (splitWeight c δ • W₀ +
    ((fun _ : ℝ => (1 : ℝ)) - splitWeight c δ) • W₁) t = _
  rw [h.deriv]
  simp only [Pi.sub_apply]
  module

private theorem splice_eq_left
    {c δ t : ℝ} {W₀ W₁ : ℝ → F}
    (hδ : 0 < δ) (ht : t ≤ c - δ) :
    smoothSplice c δ W₀ W₁ t = W₀ t := by
  unfold smoothSplice
  rw [splitWeight_one hδ ht]
  simp

private theorem splice_eq_right
    {c δ t : ℝ} {W₀ W₁ : ℝ → F}
    (hδ : 0 < δ) (ht : c + δ ≤ t) :
    smoothSplice c δ W₀ W₁ t = W₁ t := by
  unfold smoothSplice
  rw [splitWeight_zero hδ ht]
  simp

private theorem splice_deriv_left
    {c δ t : ℝ} {W₀ W₁ : ℝ → F}
    (hδ : 0 < δ) (ht : t < c - δ) :
    deriv (smoothSplice c δ W₀ W₁) t = deriv W₀ t := by
  have heq : smoothSplice c δ W₀ W₁ =ᶠ[𝓝 t] W₀ := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact splice_eq_left hδ hs.le
  exact heq.deriv_eq

private theorem splice_deriv_right
    {c δ t : ℝ} {W₀ W₁ : ℝ → F}
    (hδ : 0 < δ) (ht : c + δ < t) :
    deriv (smoothSplice c δ W₀ W₁) t = deriv W₁ t := by
  have heq : smoothSplice c δ W₀ W₁ =ᶠ[𝓝 t] W₁ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact splice_eq_right hδ hs.le
  exact heq.deriv_eq

private theorem exists_global_ext
    {A B : ℝ} {W : ℝ → F}
    (hA : A < 0) (hB : 1 < B)
    (hW : ContDiffOn ℝ ∞ W (Ioo A B)) :
    ∃ Wg : ℝ → F,
      ContDiff ℝ ∞ Wg ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Wg t = W t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, deriv Wg t = deriv W t) := by
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo A B := by
    intro t ht
    exact ⟨hA.trans_le ht.1, ht.2.trans_lt hB⟩
  obtain ⟨χ, hχ, -, hχone, hχsupport, -⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact
      isCompact_Icc isOpen_Ioo hsub
  let Wg : ℝ → F := fun t => χ t • W t
  have hWg : ContDiff ℝ ∞ Wg := by
    exact DifferentialGeometry.Analysis.contDiff_cutoff_smul
      isOpen_Ioo hχ hχsupport hW
  refine ⟨Wg, hWg, ?_, ?_⟩
  · intro t ht
    have hχt :
        χ =ᶠ[𝓝 t] (fun _ : ℝ => (1 : ℝ)) :=
      hχone.filter_mono (nhds_le_nhdsSet ht)
    change χ t • W t = W t
    rw [hχt.self_of_nhds, one_smul]
  · intro t ht
    have hχt :
        χ =ᶠ[𝓝 t] (fun _ : ℝ => (1 : ℝ)) :=
      hχone.filter_mono (nhds_le_nhdsSet ht)
    have hWgW : Wg =ᶠ[𝓝 t] W := by
      filter_upwards [hχt] with s hs
      change χ s • W s = W s
      rw [hs, one_smul]
    exact hWgW.deriv_eq

private theorem exists_norm_bound
    {G : Type*} [NormedAddCommGroup G]
    {f : ℝ → G}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ C := by
  have hnorm : ContinuousOn (fun t : ℝ => ‖f t‖) (Icc (0 : ℝ) 1) :=
    continuous_norm.comp_continuousOn hf
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hnorm
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht
  exact (hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)

private theorem deriv_continuous {W : ℝ → F}
    (hW : ContDiff ℝ ∞ W) :
    Continuous (deriv W) :=
  (hW.of_le (by simp)).continuous_deriv_one

private theorem int_index_self
    {R : ℝ → F →L[ℝ] F} {W : ℝ → F} {a b : ℝ}
    (hR : ContinuousOn R (Icc (0 : ℝ) 1))
    (hW : ContDiff ℝ ∞ W)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable
      (indexIntegrand R W (deriv W) W (deriv W)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact ((deriv_continuous hW).continuousOn.inner
      (deriv_continuous hW).continuousOn).sub
    (((hR.mono (uIcc_subset_Icc ha hb)).clm_apply
      hW.continuous.continuousOn).inner hW.continuous.continuousOn)

private theorem index_splice_left
    {R : ℝ → F →L[ℝ] F} {c δ : ℝ} {W₀ W₁ : ℝ → F}
    (hδ : 0 < δ) (hδc : δ < min c (1 - c)) :
    indexForm R 0 (c - δ)
        (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
        (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) =
      indexForm R 0 (c - δ) W₀ (deriv W₀) W₀ (deriv W₀) := by
  unfold indexForm
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards
    [MeasureTheory.Measure.ae_ne MeasureTheory.volume (c - δ)] with t htne ht
  have h0le : (0 : ℝ) ≤ c - δ := by
    have hδltc : δ < c := hδc.trans_le (min_le_left _ _)
    linarith
  rw [uIoc_of_le h0le] at ht
  have htlt : t < c - δ := lt_of_le_of_ne ht.2 htne
  unfold indexIntegrand
  rw [splice_eq_left hδ htlt.le,
    splice_deriv_left hδ htlt]

private theorem index_splice_right
    {R : ℝ → F →L[ℝ] F} {c δ : ℝ} {W₀ W₁ : ℝ → F}
    (hδ : 0 < δ) (hδc : δ < min c (1 - c)) :
    indexForm R (c + δ) 1
        (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
        (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) =
      indexForm R (c + δ) 1 W₁ (deriv W₁) W₁ (deriv W₁) := by
  unfold indexForm
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards
    [MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 : ℝ)] with t _ ht
  have hle1 : c + δ ≤ (1 : ℝ) := by
    have hδlt1c : δ < 1 - c := hδc.trans_le (min_le_right _ _)
    linarith
  rw [uIoc_of_le hle1] at ht
  unfold indexIntegrand
  rw [splice_eq_right hδ ht.1.le,
    splice_deriv_right hδ ht.1]

private theorem integrand_abs_le
    {R : ℝ → F →L[ℝ] F} {W V : ℝ → F}
    {KR KW KV t : ℝ}
    (hKR : 0 ≤ KR) (hKW : 0 ≤ KW) (hKV : 0 ≤ KV)
    (hRt : ‖R t‖ ≤ KR) (hWt : ‖W t‖ ≤ KW) (hVt : ‖V t‖ ≤ KV) :
    |indexIntegrand R W V W V t| ≤ KV ^ 2 + KR * KW ^ 2 := by
  have hRW : ‖R t (W t)‖ ≤ KR * KW :=
    ((R t).le_opNorm (W t)).trans
      (mul_le_mul hRt hWt (norm_nonneg _) hKR)
  have hVV : ‖V t‖ * ‖V t‖ ≤ KV * KV := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hVt)
      (add_nonneg hKV (norm_nonneg (V t)))]
  have hRWW : ‖R t (W t)‖ * ‖W t‖ ≤ (KR * KW) * KW :=
    mul_le_mul hRW hWt (norm_nonneg _) (mul_nonneg hKR hKW)
  unfold indexIntegrand
  calc
    |⟪V t, V t⟫ - ⟪R t (W t), W t⟫|
        ≤ |⟪V t, V t⟫| + |⟪R t (W t), W t⟫| := abs_sub _ _
    _ ≤ ‖V t‖ * ‖V t‖ + ‖R t (W t)‖ * ‖W t‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ KV * KV + (KR * KW) * KW := add_le_add hVV hRWW
    _ = KV ^ 2 + KR * KW ^ 2 := by ring

private theorem index_abs_le
    {R : ℝ → F →L[ℝ] F} {W V : ℝ → F}
    {a b KR KW KV : ℝ}
    (hKR : 0 ≤ KR) (hKW : 0 ≤ KW) (hKV : 0 ≤ KV)
    (hR : ∀ t ∈ uIcc a b, ‖R t‖ ≤ KR)
    (hW : ∀ t ∈ uIcc a b, ‖W t‖ ≤ KW)
    (hV : ∀ t ∈ uIcc a b, ‖V t‖ ≤ KV) :
    |indexForm R a b W V W V| ≤
      (KV ^ 2 + KR * KW ^ 2) * |b - a| := by
  unfold indexForm
  have hbound :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := indexIntegrand R W V W V)
      (C := KV ^ 2 + KR * KW ^ 2)
      (fun t ht => by
        simpa only [Real.norm_eq_abs] using
          integrand_abs_le hKR hKW hKV
          (hR t (uIoc_subset_uIcc ht))
          (hW t (uIoc_subset_uIcc ht))
          (hV t (uIoc_subset_uIcc ht)))
  simpa only [Real.norm_eq_abs] using hbound

private theorem splice_norm_le
    {c δ N₀ N₁ t : ℝ} {W₀ W₁ : ℝ → F}
    (hN₀ : 0 ≤ N₀) (hN₁ : 0 ≤ N₁)
    (hW₀ : ‖W₀ t‖ ≤ N₀) (hW₁ : ‖W₁ t‖ ≤ N₁) :
    ‖smoothSplice c δ W₀ W₁ t‖ ≤ N₀ + N₁ := by
  have hη := splitWeight_mem (c := c) (δ := δ) (t := t)
  unfold smoothSplice
  calc
    ‖splitWeight c δ t • W₀ t + (1 - splitWeight c δ t) • W₁ t‖
        ≤ ‖splitWeight c δ t • W₀ t‖
            + ‖(1 - splitWeight c δ t) • W₁ t‖ := norm_add_le _ _
    _ = splitWeight c δ t * ‖W₀ t‖
          + (1 - splitWeight c δ t) * ‖W₁ t‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη.1,
        abs_of_nonneg (sub_nonneg.mpr hη.2)]
    _ ≤ N₀ + N₁ := by
      have hleft :
          splitWeight c δ t * ‖W₀ t‖ ≤ N₀ :=
        (mul_le_mul_of_nonneg_left hW₀ hη.1).trans
          (mul_le_of_le_one_left hN₀ hη.2)
      have hright :
          (1 - splitWeight c δ t) * ‖W₁ t‖ ≤ N₁ :=
        (mul_le_mul_of_nonneg_left hW₁ (sub_nonneg.mpr hη.2)).trans
          (mul_le_of_le_one_left hN₁ (by linarith [hη.1]))
      linarith

private theorem splice_diff_le
    {c δ M₀ M₁ t : ℝ} {W₀ W₁ : ℝ → F}
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hδc : δ < min c (1 - c))
    (hW₀ : ContDiff ℝ ∞ W₀)
    (hW₁ : ContDiff ℝ ∞ W₁)
    (hM₀ : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv W₀ s‖ ≤ M₀)
    (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv W₁ s‖ ≤ M₁)
    (hmatch : W₀ c = W₁ c)
    (ht : t ∈ Icc (c - δ) (c + δ)) :
    ‖W₀ t - W₁ t‖ ≤ (M₀ + M₁) * δ := by
  have hδltc : δ < c := hδc.trans_le (min_le_left _ _)
  have hδlt1c : δ < 1 - c := hδc.trans_le (min_le_right _ _)
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
  have hdiff₀ :
      ‖W₀ t - W₀ c‖ ≤ M₀ * ‖t - c‖ :=
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hW₀.differentiable (by simp) s)
      hM₀ hc01 ht01
  have hdiff₁ :
      ‖W₁ c - W₁ t‖ ≤ M₁ * ‖c - t‖ :=
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hW₁.differentiable (by simp) s)
      hM₁ ht01 hc01
  have htc : ‖t - c‖ ≤ δ := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hct : ‖c - t‖ ≤ δ := by
    calc
      ‖c - t‖ = ‖-(t - c)‖ := by congr 1; ring
      _ = ‖t - c‖ := norm_neg _
      _ ≤ δ := htc
  calc
    ‖W₀ t - W₁ t‖ =
        ‖(W₀ t - W₀ c) + (W₁ c - W₁ t)‖ := by
          rw [hmatch]
          congr 1
          abel
    _ ≤ ‖W₀ t - W₀ c‖ + ‖W₁ c - W₁ t‖ := norm_add_le _ _
    _ ≤ M₀ * ‖t - c‖ + M₁ * ‖c - t‖ :=
      add_le_add hdiff₀ hdiff₁
    _ ≤ M₀ * δ + M₁ * δ := by
      gcongr
      · exact (norm_nonneg _).trans (hM₀ c hc01)
      · exact (norm_nonneg _).trans (hM₁ c hc01)
    _ = (M₀ + M₁) * δ := by ring

private theorem exists_deriv_bound
    {c : ℝ} {W₀ W₁ : ℝ → F}
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hW₀ : ContDiff ℝ ∞ W₀)
    (hW₁ : ContDiff ℝ ∞ W₁)
    (hmatch : W₀ c = W₁ c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ δ : ℝ, 0 < δ → δ < min c (1 - c) →
        ∀ t ∈ Icc (c - δ) (c + δ),
          ‖deriv (smoothSplice c δ W₀ W₁) t‖ ≤ C := by
  obtain ⟨Cη, hCη, hη, -⟩ :=
    DifferentialGeometry.Analysis.CutoffProfile.exists_deriv_bounds
  obtain ⟨M₀, hM₀, hM₀bound⟩ :=
    exists_norm_bound (deriv_continuous hW₀).continuousOn
  obtain ⟨M₁, hM₁, hM₁bound⟩ :=
    exists_norm_bound (deriv_continuous hW₁).continuousOn
  let M : ℝ := M₀ + M₁
  let C : ℝ := (Cη + 1) * M
  have hM : 0 ≤ M := add_nonneg hM₀ hM₁
  have hC : 0 ≤ C := mul_nonneg (by linarith) hM
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδc t ht
  have hηmem := splitWeight_mem (c := c) (δ := δ) (t := t)
  have hdiff :
      ‖W₀ t - W₁ t‖ ≤ M * δ := by
    simpa only [M] using
      splice_diff_le hc hδc hW₀ hW₁ hM₀bound hM₁bound hmatch ht
  have hηderiv :
      |deriv (splitWeight c δ) t| ≤ Cη / (2 * δ) :=
    splitWeight_deriv_le hδ hη
  have hcross :
      |deriv (splitWeight c δ) t| * ‖W₀ t - W₁ t‖ ≤ Cη * M := by
    calc
      |deriv (splitWeight c δ) t| * ‖W₀ t - W₁ t‖
          ≤ (Cη / (2 * δ)) * (M * δ) := by
            exact mul_le_mul hηderiv hdiff (norm_nonneg _)
              (div_nonneg hCη (by positivity))
      _ = Cη * M / 2 := by field_simp [hδ.ne']
      _ ≤ Cη * M := by nlinarith [mul_nonneg hCη hM]
  rw [splice_deriv hW₀ hW₁]
  calc
    ‖splitWeight c δ t • deriv W₀ t
        + (1 - splitWeight c δ t) • deriv W₁ t
        + deriv (splitWeight c δ) t • (W₀ t - W₁ t)‖
      ≤ ‖splitWeight c δ t • deriv W₀ t‖
          + ‖(1 - splitWeight c δ t) • deriv W₁ t‖
          + ‖deriv (splitWeight c δ) t • (W₀ t - W₁ t)‖ := by
            exact (norm_add_le _ _).trans
              (add_le_add (norm_add_le _ _) le_rfl)
    _ = |splitWeight c δ t| * ‖deriv W₀ t‖
          + |1 - splitWeight c δ t| * ‖deriv W₁ t‖
          + |deriv (splitWeight c δ) t| * ‖W₀ t - W₁ t‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ M₀ + M₁ + Cη * M := by
      have ht01 : t ∈ Icc (0 : ℝ) 1 := by
        have hδltc : δ < c := hδc.trans_le (min_le_left _ _)
        have hδlt1c : δ < 1 - c := hδc.trans_le (min_le_right _ _)
        constructor <;> linarith [ht.1, ht.2]
      have hηabs : |splitWeight c δ t| = splitWeight c δ t :=
        abs_of_nonneg hηmem.1
      have h1ηabs :
          |1 - splitWeight c δ t| = 1 - splitWeight c δ t :=
        abs_of_nonneg (sub_nonneg.mpr hηmem.2)
      rw [hηabs, h1ηabs]
      have hleft :
          splitWeight c δ t * ‖deriv W₀ t‖ ≤ M₀ :=
        (mul_le_mul_of_nonneg_left (hM₀bound t ht01) hηmem.1).trans
          (mul_le_of_le_one_left hM₀ hηmem.2)
      have hright :
          (1 - splitWeight c δ t) * ‖deriv W₁ t‖ ≤ M₁ := by
        refine (mul_le_mul_of_nonneg_left (hM₁bound t ht01)
          (sub_nonneg.mpr hηmem.2)).trans ?_
        exact mul_le_of_le_one_left hM₁ (by linarith [hηmem.1])
      linarith
    _ = C := by simp only [C, M]; ring

private theorem exists_splice_error
    {R : ℝ → F →L[ℝ] F} {c : ℝ} {W₀ W₁ : ℝ → F}
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hR : ContinuousOn R (Icc (0 : ℝ) 1))
    (hW₀ : ContDiff ℝ ∞ W₀)
    (hW₁ : ContDiff ℝ ∞ W₁)
    (hmatch : W₀ c = W₁ c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ δ : ℝ, 0 < δ → δ < min c (1 - c) →
        |indexForm R 0 1
              (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
              (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) -
            (indexForm R 0 c W₀ (deriv W₀) W₀ (deriv W₀) +
              indexForm R c 1 W₁ (deriv W₁) W₁ (deriv W₁))| ≤ C * δ := by
  obtain ⟨KR, hKR, hRbound⟩ := exists_norm_bound hR
  obtain ⟨N₀, hN₀, hN₀bound⟩ :=
    exists_norm_bound hW₀.continuous.continuousOn
  obtain ⟨N₁, hN₁, hN₁bound⟩ :=
    exists_norm_bound hW₁.continuous.continuousOn
  obtain ⟨M₀, hM₀, hM₀bound⟩ :=
    exists_norm_bound (deriv_continuous hW₀).continuousOn
  obtain ⟨M₁, hM₁, hM₁bound⟩ :=
    exists_norm_bound (deriv_continuous hW₁).continuousOn
  obtain ⟨D, hD, hDbound⟩ :=
    exists_deriv_bound hc hW₀ hW₁ hmatch
  let Csp : ℝ := D ^ 2 + KR * (N₀ + N₁) ^ 2
  let C₀ : ℝ := M₀ ^ 2 + KR * N₀ ^ 2
  let C₁ : ℝ := M₁ ^ 2 + KR * N₁ ^ 2
  let C : ℝ := 2 * Csp + C₀ + C₁
  have hCsp : 0 ≤ Csp := by
    dsimp [Csp]
    positivity
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    positivity
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδc
  have hδltc : δ < c := hδc.trans_le (min_le_left _ _)
  have hδlt1c : δ < 1 - c := hδc.trans_le (min_le_right _ _)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
  have hlI : c - δ ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith
  have hrI : c + δ ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith
  have hlr : c - δ ≤ c + δ := by linarith
  have hWsp :
      ContDiff ℝ ∞ (smoothSplice c δ W₀ W₁) :=
    splice_contDiff hW₀ hW₁
  have hsp :
      |indexForm R (c - δ) (c + δ)
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))| ≤
        Csp * (2 * δ) := by
    have hraw := index_abs_le
      (R := R)
      (W := smoothSplice c δ W₀ W₁)
      (V := deriv (smoothSplice c δ W₀ W₁))
      (a := c - δ) (b := c + δ)
      hKR (add_nonneg hN₀ hN₁) hD
      (fun t ht => hRbound t (uIcc_subset_Icc hlI hrI ht))
      (fun t ht =>
        splice_norm_le hN₀ hN₁
          (hN₀bound t (uIcc_subset_Icc hlI hrI ht))
          (hN₁bound t (uIcc_subset_Icc hlI hrI ht)))
      (fun t ht => hDbound δ hδ hδc t (by
        simpa only [uIcc_of_le hlr] using ht))
    calc
      |indexForm R (c - δ) (c + δ)
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))|
          ≤ Csp * |(c + δ) - (c - δ)| := by
            simpa only [Csp] using hraw
      _ = Csp * (2 * δ) := by
        rw [abs_of_pos (by linarith : 0 < (c + δ) - (c - δ))]
        ring
  have hleft :
      |indexForm R (c - δ) c W₀ (deriv W₀) W₀ (deriv W₀)| ≤
        C₀ * δ := by
    have hraw := index_abs_le
      (R := R) (W := W₀) (V := deriv W₀)
      (a := c - δ) (b := c)
      hKR hN₀ hM₀
      (fun t ht => hRbound t (uIcc_subset_Icc hlI hcI ht))
      (fun t ht => hN₀bound t (uIcc_subset_Icc hlI hcI ht))
      (fun t ht => hM₀bound t (uIcc_subset_Icc hlI hcI ht))
    calc
      |indexForm R (c - δ) c W₀ (deriv W₀) W₀ (deriv W₀)|
          ≤ C₀ * |c - (c - δ)| := by
            simpa only [C₀] using hraw
      _ = C₀ * δ := by
        rw [abs_of_pos (by linarith : 0 < c - (c - δ))]
        ring
  have hright :
      |indexForm R c (c + δ) W₁ (deriv W₁) W₁ (deriv W₁)| ≤
        C₁ * δ := by
    have hraw := index_abs_le
      (R := R) (W := W₁) (V := deriv W₁)
      (a := c) (b := c + δ)
      hKR hN₁ hM₁
      (fun t ht => hRbound t (uIcc_subset_Icc hcI hrI ht))
      (fun t ht => hN₁bound t (uIcc_subset_Icc hcI hrI ht))
      (fun t ht => hM₁bound t (uIcc_subset_Icc hcI hrI ht))
    calc
      |indexForm R c (c + δ) W₁ (deriv W₁) W₁ (deriv W₁)|
          ≤ C₁ * |(c + δ) - c| := by
            simpa only [C₁] using hraw
      _ = C₁ * δ := by
        rw [abs_of_pos (by linarith : 0 < (c + δ) - c)]
        ring
  have hS0l := int_index_self hR hWsp h0I hlI
  have hSlr := int_index_self hR hWsp hlI hrI
  have hS0r := int_index_self hR hWsp h0I hrI
  have hSr1 := int_index_self hR hWsp hrI h1I
  have hSsplit₀ :
      indexForm R 0 (c - δ)
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) +
        indexForm R (c - δ) (c + δ)
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) =
        indexForm R 0 (c + δ)
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) :=
    intervalIntegral.integral_add_adjacent_intervals hS0l hSlr
  have hSsplit₁ :
      indexForm R 0 (c + δ)
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) +
        indexForm R (c + δ) 1
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) =
        indexForm R 0 1
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) :=
    intervalIntegral.integral_add_adjacent_intervals hS0r hSr1
  have hSdecomp :
      indexForm R 0 1
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) =
        indexForm R 0 (c - δ)
            (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
            (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) +
          indexForm R (c - δ) (c + δ)
            (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
            (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) +
          indexForm R (c + δ) 1
            (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
            (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) := by
    linarith
  have hW₀0l := int_index_self hR hW₀ h0I hlI
  have hW₀lc := int_index_self hR hW₀ hlI hcI
  have hW₁cr := int_index_self hR hW₁ hcI hrI
  have hW₁r1 := int_index_self hR hW₁ hrI h1I
  have hW₀decomp :
      indexForm R 0 c W₀ (deriv W₀) W₀ (deriv W₀) =
        indexForm R 0 (c - δ) W₀ (deriv W₀) W₀ (deriv W₀) +
          indexForm R (c - δ) c W₀ (deriv W₀) W₀ (deriv W₀) := by
    have h :=
      intervalIntegral.integral_add_adjacent_intervals hW₀0l hW₀lc
    exact h.symm
  have hW₁decomp :
      indexForm R c 1 W₁ (deriv W₁) W₁ (deriv W₁) =
        indexForm R c (c + δ) W₁ (deriv W₁) W₁ (deriv W₁) +
          indexForm R (c + δ) 1 W₁ (deriv W₁) W₁ (deriv W₁) := by
    have h :=
      intervalIntegral.integral_add_adjacent_intervals hW₁cr hW₁r1
    exact h.symm
  have herr :
      indexForm R 0 1
            (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
            (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) -
          (indexForm R 0 c W₀ (deriv W₀) W₀ (deriv W₀) +
            indexForm R c 1 W₁ (deriv W₁) W₁ (deriv W₁)) =
        indexForm R (c - δ) (c + δ)
            (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
            (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) -
          (indexForm R (c - δ) c W₀ (deriv W₀) W₀ (deriv W₀) +
            indexForm R c (c + δ) W₁ (deriv W₁) W₁ (deriv W₁)) := by
    rw [hSdecomp, hW₀decomp, hW₁decomp,
      index_splice_left hδ hδc,
      index_splice_right hδ hδc]
    ring
  rw [herr]
  calc
    |indexForm R (c - δ) (c + δ)
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
          (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁)) -
        (indexForm R (c - δ) c W₀ (deriv W₀) W₀ (deriv W₀) +
          indexForm R c (c + δ) W₁ (deriv W₁) W₁ (deriv W₁))|
        ≤ |indexForm R (c - δ) (c + δ)
              (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
              (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))| +
            |indexForm R (c - δ) c W₀ (deriv W₀) W₀ (deriv W₀) +
              indexForm R c (c + δ) W₁ (deriv W₁) W₁ (deriv W₁)| :=
          abs_sub _ _
    _ ≤ |indexForm R (c - δ) (c + δ)
              (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))
              (smoothSplice c δ W₀ W₁) (deriv (smoothSplice c δ W₀ W₁))| +
            (|indexForm R (c - δ) c W₀ (deriv W₀) W₀ (deriv W₀)| +
              |indexForm R c (c + δ) W₁ (deriv W₁) W₁ (deriv W₁)|) := by
          gcongr
          exact abs_add_le _ _
    _ ≤ Csp * (2 * δ) + (C₀ * δ + C₁ * δ) := by
          gcongr
    _ = C * δ := by
      simp only [C]
      ring

theorem exists_smooth_indexForm_neg_of_split
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {R : ℝ → F →L[ℝ] F}
    {A B c : ℝ} {W₀ W₁ : ℝ → F}
    (hA : A < 0) (hB : 1 < B)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hR : ContinuousOn R (Set.Icc (0 : ℝ) 1))
    (hW₀ : ContDiffOn ℝ ∞ W₀ (Set.Ioo A B))
    (hW₁ : ContDiffOn ℝ ∞ W₁ (Set.Ioo A B))
    (hW₀_zero : W₀ 0 = 0)
    (hW₁_zero : W₁ 1 = 0)
    (hmatch : W₀ c = W₁ c)
    (hneg :
      indexForm R 0 c W₀ (deriv W₀) W₀ (deriv W₀) +
          indexForm R c 1 W₁ (deriv W₁) W₁ (deriv W₁) < 0) :
    ∃ W : ℝ → F,
      ContDiff ℝ ∞ W ∧
      W 0 = 0 ∧
      W 1 = 0 ∧
      indexForm R 0 1 W (deriv W) W (deriv W) < 0 := by
  obtain ⟨W₀g, hW₀g, hW₀val, hW₀deriv⟩ :=
    exists_global_ext hA hB hW₀
  obtain ⟨W₁g, hW₁g, hW₁val, hW₁deriv⟩ :=
    exists_global_ext hA hB hW₁
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
  have hW₀g_zero : W₀g 0 = 0 :=
    (hW₀val 0 h0I).trans hW₀_zero
  have hW₁g_zero : W₁g 1 = 0 :=
    (hW₁val 1 h1I).trans hW₁_zero
  have hmatchg : W₀g c = W₁g c := by
    rw [hW₀val c hcI, hW₁val c hcI]
    exact hmatch
  have hindex₀ :
      indexForm R 0 c W₀g (deriv W₀g) W₀g (deriv W₀g) =
        indexForm R 0 c W₀ (deriv W₀) W₀ (deriv W₀) := by
    unfold indexForm
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht01 : t ∈ Icc (0 : ℝ) 1 :=
      uIcc_subset_Icc h0I hcI ht
    unfold indexIntegrand
    rw [hW₀val t ht01, hW₀deriv t ht01]
  have hindex₁ :
      indexForm R c 1 W₁g (deriv W₁g) W₁g (deriv W₁g) =
        indexForm R c 1 W₁ (deriv W₁) W₁ (deriv W₁) := by
    unfold indexForm
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht01 : t ∈ Icc (0 : ℝ) 1 :=
      uIcc_subset_Icc hcI h1I ht
    unfold indexIntegrand
    rw [hW₁val t ht01, hW₁deriv t ht01]
  have hnegg :
      indexForm R 0 c W₀g (deriv W₀g) W₀g (deriv W₀g) +
          indexForm R c 1 W₁g (deriv W₁g) W₁g (deriv W₁g) < 0 := by
    rw [hindex₀, hindex₁]
    exact hneg
  obtain ⟨C, hC, herror⟩ :=
    exists_splice_error hc hR hW₀g hW₁g hmatchg
  let S : ℝ :=
    indexForm R 0 c W₀g (deriv W₀g) W₀g (deriv W₀g) +
      indexForm R c 1 W₁g (deriv W₁g) W₁g (deriv W₁g)
  have hS : S < 0 := by
    simpa only [S] using hnegg
  obtain ⟨ε, hε, hCε⟩ :=
    exists_pos_mul_lt (neg_pos.mpr hS) C
  have hminc : 0 < min c (1 - c) := by
    exact lt_min hc.1 (by linarith [hc.2])
  have hmin : 0 < min ε (min c (1 - c)) :=
    lt_min hε hminc
  obtain ⟨δ, hδ, hδmin⟩ := exists_between hmin
  have hδε : δ < ε :=
    hδmin.trans_le (min_le_left _ _)
  have hδc : δ < min c (1 - c) :=
    hδmin.trans_le (min_le_right _ _)
  have hCδ : C * δ < -S :=
    (mul_le_mul_of_nonneg_left hδε.le hC).trans_lt hCε
  have herr := herror δ hδ hδc
  have hfinal :
      indexForm R 0 1
          (smoothSplice c δ W₀g W₁g) (deriv (smoothSplice c δ W₀g W₁g))
          (smoothSplice c δ W₀g W₁g) (deriv (smoothSplice c δ W₀g W₁g)) < 0 := by
    have hle :
        indexForm R 0 1
              (smoothSplice c δ W₀g W₁g) (deriv (smoothSplice c δ W₀g W₁g))
              (smoothSplice c δ W₀g W₁g) (deriv (smoothSplice c δ W₀g W₁g)) -
            S ≤
          |indexForm R 0 1
                (smoothSplice c δ W₀g W₁g) (deriv (smoothSplice c δ W₀g W₁g))
                (smoothSplice c δ W₀g W₁g) (deriv (smoothSplice c δ W₀g W₁g)) -
              S| :=
      le_abs_self _
    have herrS :
        |indexForm R 0 1
              (smoothSplice c δ W₀g W₁g) (deriv (smoothSplice c δ W₀g W₁g))
              (smoothSplice c δ W₀g W₁g) (deriv (smoothSplice c δ W₀g W₁g)) -
            S| ≤ C * δ := by
      simpa only [S] using herr
    linarith
  refine ⟨smoothSplice c δ W₀g W₁g,
    splice_contDiff hW₀g hW₁g, ?_, ?_, hfinal⟩
  · rw [splice_eq_left hδ (by
      have hδltc : δ < c := hδc.trans_le (min_le_left _ _)
      linarith)]
    exact hW₀g_zero
  · rw [splice_eq_right hδ (by
      have hδlt1c : δ < 1 - c := hδc.trans_le (min_le_right _ _)
      linarith)]
    exact hW₁g_zero

private theorem smooth_split_to
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {R : ℝ → F →L[ℝ] F}
    {L c : ℝ} {W₀ W₁ : ℝ → F}
    (hL : 0 < L)
    (hc : c ∈ Ioo (0 : ℝ) L)
    (hR : ContinuousOn R (Icc (0 : ℝ) L))
    (hW₀ : ContDiff ℝ ∞ W₀)
    (hW₁ : ContDiff ℝ ∞ W₁)
    (hW₀_zero : W₀ 0 = 0)
    (hW₁_zero : W₁ L = 0)
    (hmatch : W₀ c = W₁ c)
    (hneg :
      indexForm R 0 c W₀ (deriv W₀) W₀ (deriv W₀) +
          indexForm R c L W₁ (deriv W₁) W₁ (deriv W₁) < 0) :
    ∃ W : ℝ → F,
      ContDiff ℝ ∞ W ∧
      W 0 = 0 ∧
      W L = 0 ∧
      indexForm R 0 L W (deriv W) W (deriv W) < 0 := by
  let R₁ : ℝ → F →L[ℝ] F := scaleCoeff L R
  let W₀₁ : ℝ → F := scaleField L W₀
  let W₁₁ : ℝ → F := scaleField L W₁
  have hLne : L ≠ 0 := hL.ne'
  have hc₁ : c / L ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos hc.1 hL
    · exact (div_lt_one hL).mpr hc.2
  have hmap : MapsTo (fun t : ℝ => L * t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) L) := by
    intro t ht
    constructor
    · exact mul_nonneg hL.le ht.1
    · calc
        L * t ≤ L * 1 := mul_le_mul_of_nonneg_left ht.2 hL.le
        _ = L := mul_one L
  have hR₁ : ContinuousOn R₁ (Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun t : ℝ => L ^ 2 • R (L * t)) (Icc (0 : ℝ) 1)
    have hconst : ContinuousOn (fun _ : ℝ => (L ^ 2 : ℝ)) (Icc (0 : ℝ) 1) :=
      continuousOn_const
    exact hconst.smul
      (hR.comp (continuous_const.mul continuous_id).continuousOn hmap)
  have hW₀₁ : ContDiff ℝ ∞ W₀₁ := by
    exact hW₀.comp (contDiff_const.mul contDiff_id)
  have hW₁₁ : ContDiff ℝ ∞ W₁₁ := by
    exact hW₁.comp (contDiff_const.mul contDiff_id)
  have scale_deriv
      (W : ℝ → F) (hW : ContDiff ℝ ∞ W) (t : ℝ) :
      deriv (scaleField L W) t = scaleDeriv L (deriv W) t := by
    have houter :
        HasDerivAt W (deriv W (L * t)) (L * t) :=
      (hW.differentiable (by simp)).differentiableAt.hasDerivAt
    have hinner : HasDerivAt (fun s : ℝ => L * s) L t :=
      hasDerivAt_const_mul L
    have hcomp := (houter.scomp t hinner).deriv
    change deriv (fun s : ℝ => W (L * s)) t = L • deriv W (L * t)
    exact hcomp
  have hdW₀₁ : deriv W₀₁ = scaleDeriv L (deriv W₀) := by
    funext t
    exact scale_deriv W₀ hW₀ t
  have hdW₁₁ : deriv W₁₁ = scaleDeriv L (deriv W₁) := by
    funext t
    exact scale_deriv W₁ hW₁ t
  have hLc : L * (c / L) = c := by
    field_simp
  have hindex₀ :
      indexForm R₁ 0 (c / L) W₀₁ (deriv W₀₁) W₀₁ (deriv W₀₁) =
        L * indexForm R 0 c W₀ (deriv W₀) W₀ (deriv W₀) := by
    rw [hdW₀₁]
    simpa only [R₁, W₀₁, mul_zero, hLc] using
      indexForm_scale L 0 (c / L) R W₀ (deriv W₀) W₀ (deriv W₀)
  have hindex₁ :
      indexForm R₁ (c / L) 1 W₁₁ (deriv W₁₁) W₁₁ (deriv W₁₁) =
        L * indexForm R c L W₁ (deriv W₁) W₁ (deriv W₁) := by
    rw [hdW₁₁]
    simpa only [R₁, W₁₁, hLc, mul_one] using
      indexForm_scale L (c / L) 1 R W₁ (deriv W₁) W₁ (deriv W₁)
  have hneg₁ :
      indexForm R₁ 0 (c / L) W₀₁ (deriv W₀₁) W₀₁ (deriv W₀₁) +
          indexForm R₁ (c / L) 1 W₁₁ (deriv W₁₁) W₁₁ (deriv W₁₁) < 0 := by
    rw [hindex₀, hindex₁]
    nlinarith [mul_neg_of_pos_of_neg hL hneg]
  have hW₀₁_zero : W₀₁ 0 = 0 := by
    simpa only [W₀₁, scaleField, mul_zero] using hW₀_zero
  have hW₁₁_zero : W₁₁ 1 = 0 := by
    simpa only [W₁₁, scaleField, mul_one] using hW₁_zero
  have hmatch₁ : W₀₁ (c / L) = W₁₁ (c / L) := by
    simpa only [W₀₁, W₁₁, scaleField, hLc] using hmatch
  obtain ⟨W₁, hW₁, hW₁_zero, hW₁_one, hW₁_neg⟩ :=
    exists_smooth_indexForm_neg_of_split
      (A := -1) (B := 2) (c := c / L)
      (W₀ := W₀₁) (W₁ := W₁₁)
      (by norm_num) (by norm_num) hc₁ hR₁
      hW₀₁.contDiffOn hW₁₁.contDiffOn
      hW₀₁_zero hW₁₁_zero hmatch₁ hneg₁
  let W : ℝ → F := scaleField L⁻¹ W₁
  have hW : ContDiff ℝ ∞ W := by
    exact hW₁.comp (contDiff_const.mul contDiff_id)
  have back_deriv (t : ℝ) :
      deriv W t = scaleDeriv L⁻¹ (deriv W₁) t := by
    have houter :
        HasDerivAt W₁ (deriv W₁ (L⁻¹ * t)) (L⁻¹ * t) :=
      (hW₁.differentiable (by simp)).differentiableAt.hasDerivAt
    have hinner : HasDerivAt (fun s : ℝ => L⁻¹ * s) L⁻¹ t :=
      hasDerivAt_const_mul L⁻¹
    have hcomp := (houter.scomp t hinner).deriv
    change deriv (fun s : ℝ => W₁ (L⁻¹ * s)) t = L⁻¹ • deriv W₁ (L⁻¹ * t)
    exact hcomp
  have hfield : scaleField L W = W₁ := by
    funext t
    simp [scaleField, W, hLne]
  have hderiv : scaleDeriv L (deriv W) = deriv W₁ := by
    funext t
    simp [scaleDeriv, back_deriv, smul_smul, hLne]
  have hindex :
      indexForm R₁ 0 1 W₁ (deriv W₁) W₁ (deriv W₁) =
        L * indexForm R 0 L W (deriv W) W (deriv W) := by
    simpa only [R₁, mul_zero, mul_one, hfield, hderiv] using
      indexForm_scale L 0 1 R W (deriv W) W (deriv W)
  refine ⟨W, hW, ?_, ?_, ?_⟩
  · simpa only [W, scaleField, mul_zero] using hW₁_zero
  · have hback : L⁻¹ * L = 1 := inv_mul_cancel₀ hLne
    simpa only [W, scaleField, hback] using hW₁_one
  · have hmul_neg :
        L * indexForm R 0 L W (deriv W) W (deriv W) < 0 := by
      rwa [← hindex]
    exact lt_of_mul_lt_mul_left (by simpa using hmul_neg) hL.le

private theorem exists_contDiff_indexForm_neg_zero
    {R : ℝ → F →L[ℝ] F} {L c : ℝ} {y v : ℝ → F}
    (hsol : IsJacobiFieldOn R 0 L y v)
    (hc : c ∈ Ioo (0 : ℝ) L)
    (hR : ContinuousOn R (Icc (0 : ℝ) L))
    (hSym : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hySmooth : ContDiff ℝ ∞ y)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) L, deriv y t = v t)
    (hy0 : y 0 = 0) (hyc : y c = 0)
    (hne : ∃ t ∈ Icc (0 : ℝ) L, y t ≠ 0) :
    ∃ W : ℝ → F,
      ContDiff ℝ ∞ W ∧
      W 0 = 0 ∧
      W L = 0 ∧
      indexForm R 0 L W (deriv W) W (deriv W) < 0 := by
  obtain ⟨s, hs⟩ :=
    hsol.exists_split_neg_on hc hR hSym hy0 hyc hne
  let Z : ℝ → F := indexTestFieldTo L (v c)
  let DZ : ℝ → F := indexTestDerivTo L (v c)
  let W₀ : ℝ → F := y + s • Z
  let W₁ : ℝ → F := s • Z
  have hZSmooth : ContDiff ℝ ∞ Z := by
    simpa only [Z] using indexTestFieldTo_contDiff L (v c)
  have hW₀Smooth : ContDiff ℝ ∞ W₀ := by
    change ContDiff ℝ ∞ (fun x => y x + s • Z x)
    exact hySmooth.add (hZSmooth.const_smul s)
  have hW₁Smooth : ContDiff ℝ ∞ W₁ := by
    change ContDiff ℝ ∞ (fun x => s • Z x)
    exact hZSmooth.const_smul s
  have hZd (t : ℝ) : HasDerivAt Z (DZ t) t := by
    simpa only [Z, DZ] using indexTestFieldTo_hasDerivAt L (v c) t
  have hyDeriv (t : ℝ) : HasDerivAt y (deriv y t) t :=
    (hySmooth.differentiable (by simp)).differentiableAt.hasDerivAt
  have hW₀d (t : ℝ) :
      HasDerivAt W₀ (deriv y t + s • DZ t) t := by
    simpa only [W₀] using (hyDeriv t).add ((hZd t).const_smul s)
  have hW₁d (t : ℝ) :
      HasDerivAt W₁ (s • DZ t) t := by
    simpa only [W₁] using (hZd t).const_smul s
  have hdW₀ (t : ℝ) : deriv W₀ t = deriv y t + s • DZ t :=
    (hW₀d t).deriv
  have hdW₁ (t : ℝ) : deriv W₁ t = s • DZ t :=
    (hW₁d t).deriv
  have hW₀_zero : W₀ 0 = 0 := by
    simp [W₀, Z, indexTestFieldTo, hy0]
  have hW₁_zero : W₁ L = 0 := by
    simp [W₁, Z, indexTestFieldTo]
  have hmatch : W₀ c = W₁ c := by
    simp [W₀, W₁, hyc]
  have h0c : Icc (0 : ℝ) c ⊆ Icc (0 : ℝ) L :=
    Icc_subset_Icc le_rfl hc.2.le
  have hindex₀ :
      indexForm R 0 c W₀ (deriv W₀) W₀ (deriv W₀) =
        indexForm R 0 c
          (y + s • Z) (v + s • DZ)
          (y + s • Z) (v + s • DZ) := by
    unfold indexForm
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hc.1.le] at ht
    unfold indexIntegrand
    rw [hdW₀ t, hderiv t (h0c ht)]
    rfl
  have hindex₁ :
      indexForm R c L W₁ (deriv W₁) W₁ (deriv W₁) =
        indexForm R c L
          (s • Z) (s • DZ)
          (s • Z) (s • DZ) := by
    unfold indexForm
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hc.2.le] at ht
    unfold indexIntegrand
    rw [hdW₁ t]
    rfl
  have hneg :
      indexForm R 0 c W₀ (deriv W₀) W₀ (deriv W₀) +
          indexForm R c L W₁ (deriv W₁) W₁ (deriv W₁) < 0 := by
    rw [hindex₀, hindex₁]
    simpa only [Z, DZ] using hs
  exact smooth_split_to (W₀ := W₀) (W₁ := W₁)
    (hc.1.trans hc.2) hc hR hW₀Smooth hW₁Smooth
    hW₀_zero hW₁_zero hmatch hneg

theorem IsJacobiFieldOn.exists_contDiff_indexForm_neg
    {R : ℝ → F →L[ℝ] F} {a b c : ℝ} {y v : ℝ → F} {U : Set ℝ}
    (hsol : IsJacobiFieldOn R a b y v)
    (hc : c ∈ Ioo a b)
    (hR : ContinuousOn R (Icc a b))
    (hSym : ∀ t ∈ Icc a b, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hy : ContDiffOn ℝ ∞ y U) (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hya : y a = 0) (hyc : y c = 0)
    (hne : ∃ t ∈ Icc a b, y t ≠ 0) :
    ∃ W : ℝ → F, ContDiff ℝ ∞ W ∧ W a = 0 ∧ W b = 0 ∧
      indexForm R a b W (deriv W) W (deriv W) < 0 := by
  classical
  have hab : a < b := hc.1.trans hc.2
  obtain ⟨ρ, lo, hi, hlo, hhi, hρ, hρid, _, hρrange⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp_range_subset hU hab hsub
  let Y : ℝ → F := y ∘ ρ
  have hY : ContDiff ℝ ∞ Y := hy.comp_contDiff hρ hρrange
  have hYeq : EqOn Y y (Icc a b) := by
    intro t ht
    change y (ρ t) = y t
    rw [hρid ⟨hlo.le.trans ht.1, ht.2.trans hhi.le⟩]
    rfl
  have hYd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt Y (v t) t := by
    have hd : HasDerivAt Y (deriv Y t) t :=
      (hY.differentiable (by simp)).differentiableAt.hasDerivAt
    have hw : HasDerivWithinAt Y (v t) (Icc a b) t :=
      (hsol.deriv_fst t ht).congr_of_mem hYeq ht
    exact hd.congr_deriv ((hd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab t ht)).symm.trans
        (hw.derivWithin (uniqueDiffOn_Icc hab t ht)))
  let R₀ : ℝ → F →L[ℝ] F := fun t =>
    if t ∈ Icc (0 : ℝ) (b - a) then R (t + a) else 0
  let y₀ : ℝ → F := fun t => Y (t + a)
  let v₀ : ℝ → F := fun t => v (t + a)
  have hmap : MapsTo (fun t : ℝ => t + a) (Icc (0 : ℝ) (b - a)) (Icc a b) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hR₀eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (b - a)) :
      R₀ t = R (t + a) := ite_eq_left ht
  have hR₀ : ContinuousOn R₀ (Icc (0 : ℝ) (b - a)) :=
    (hR.comp (continuous_id.add continuous_const).continuousOn hmap).congr hR₀eq
  have hSym₀ (t : ℝ) (x x' : F) : ⟪R₀ t x, x'⟫ = ⟪x, R₀ t x'⟫ := by
    by_cases ht : t ∈ Icc (0 : ℝ) (b - a)
    · exact (congrArg (fun A : F →L[ℝ] F => ⟪A x, x'⟫) (hR₀eq t ht)).trans
        ((hSym (t + a) (hmap ht) x x').trans
          (congrArg (fun A : F →L[ℝ] F => ⟪x, A x'⟫) (hR₀eq t ht)).symm)
    · simp only [R₀, ite_eq_right ht, zero_apply, inner_zero_left, inner_zero_right]
  have hy₀ : ContDiff ℝ ∞ y₀ :=
    hY.comp (contDiff_id.add contDiff_const)
  have hy₀d (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (b - a)) :
      HasDerivAt y₀ (v₀ t) t := by
    simpa only [y₀, v₀, one_smul, Function.comp_def, id_eq] using
      (hYd (t + a) (hmap ht)).scomp t ((hasDerivAt_id t).add_const a)
  have hsol₀ : IsJacobiFieldOn R₀ 0 (b - a) y₀ v₀ := by
    refine ⟨fun t ht => (hy₀d t ht).hasDerivWithinAt, fun t ht => ?_⟩
    have hvd := (hsol.deriv_snd (t + a) (hmap ht)).scomp (h := fun t : ℝ => t + a) t
      ((hasDerivAt_id t).add_const a).hasDerivWithinAt hmap
    have hy₀eq : y₀ t = y (t + a) := hYeq (hmap ht)
    simpa only [v₀, Function.comp_def, id_eq, one_smul, hR₀eq t ht, hy₀eq] using hvd
  have hc₀ : c - a ∈ Ioo (0 : ℝ) (b - a) := by
    constructor <;> linarith [hc.1, hc.2]
  have hy₀zero : y₀ 0 = 0 := by
    simpa only [y₀, zero_add] using (hYeq ⟨le_rfl, hab.le⟩).trans hya
  have hy₀c : y₀ (c - a) = 0 := by
    simpa only [y₀, sub_add_cancel] using
      (hYeq ⟨hc.1.le, hc.2.le⟩).trans hyc
  have hne₀ : ∃ t ∈ Icc (0 : ℝ) (b - a), y₀ t ≠ 0 := by
    obtain ⟨t, ht, hyt⟩ := hne
    refine ⟨t - a, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simpa only [y₀, sub_add_cancel, hYeq ht] using hyt
  obtain ⟨W₀, hW₀, hW₀zero, hW₀end, hneg⟩ :=
    exists_contDiff_indexForm_neg_zero hsol₀ hc₀ hR₀ hSym₀ hy₀
      (fun t ht => (hy₀d t ht).deriv) hy₀zero hy₀c hne₀
  let W : ℝ → F := fun t => W₀ (t - a)
  have hW : ContDiff ℝ ∞ W := hW₀.comp (contDiff_id.sub contDiff_const)
  have hWd (t : ℝ) : deriv W t = deriv W₀ (t - a) := by
    have hd : HasDerivAt W₀ (deriv W₀ (t - a)) (t - a) :=
      (hW₀.differentiable (by simp)).differentiableAt.hasDerivAt
    exact (by simpa only [W, Function.comp_def, id_eq, one_smul] using
      hd.scomp t ((hasDerivAt_id t).sub_const a) :
        HasDerivAt W (deriv W₀ (t - a)) t).deriv
  refine ⟨W, hW, ?_, hW₀end, ?_⟩
  · simpa only [W, sub_self] using hW₀zero
  · have heq : indexForm R a b W (deriv W) W (deriv W) =
        indexForm R₀ 0 (b - a) W₀ (deriv W₀) W₀ (deriv W₀) := by
      unfold indexForm
      calc
        ∫ t in a..b, indexIntegrand R W (deriv W) W (deriv W) t =
            ∫ t in a..b, indexIntegrand R₀ W₀ (deriv W₀) W₀ (deriv W₀) (t - a) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hab.le] at ht
          have hshift : t - a ∈ Icc (0 : ℝ) (b - a) :=
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
          simp only [indexIntegrand, W, hWd, hR₀eq (t - a) hshift, sub_add_cancel]
        _ = ∫ t in 0..b - a, indexIntegrand R₀ W₀ (deriv W₀) W₀ (deriv W₀) t := by
          simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
            (a := a) (b := b) (indexIntegrand R₀ W₀ (deriv W₀) W₀ (deriv W₀)) a
    exact heq.trans_lt hneg

theorem IsJacobiFieldOn.exists_smooth_neg_on
    {R : ℝ → F →L[ℝ] F} {L c : ℝ} {y v : ℝ → F}
    (hsol : IsJacobiFieldOn R 0 L y v)
    (hc : c ∈ Ioo (0 : ℝ) L)
    (hR : ContinuousOn R (Icc (0 : ℝ) L))
    (hSym : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hySmooth : ContDiff ℝ ∞ y)
    (hy0 : y 0 = 0) (hyc : y c = 0)
    (hne : ∃ t ∈ Icc (0 : ℝ) L, y t ≠ 0) :
    ∃ W : ℝ → F,
      ContDiff ℝ ∞ W ∧
      W 0 = 0 ∧
      W L = 0 ∧
      indexForm R 0 L W (deriv W) W (deriv W) < 0 :=
  hsol.exists_contDiff_indexForm_neg hc hR (fun t _ => hSym t)
    hySmooth.contDiffOn isOpen_univ (subset_univ _) hy0 hyc hne

theorem IsJacobiFieldOn.exists_smooth_neg
    {R : ℝ → F →L[ℝ] F} {c : ℝ} {y v : ℝ → F}
    (hsol : IsJacobiFieldOn R 0 1 y v)
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hR : ContinuousOn R (Icc (0 : ℝ) 1))
    (hSym : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hySmooth : ContDiff ℝ ∞ y)
    (hy0 : y 0 = 0) (hyc : y c = 0)
    (hne : ∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) :
    ∃ W : ℝ → F,
      ContDiff ℝ ∞ W ∧
      W 0 = 0 ∧
      W 1 = 0 ∧
      indexForm R 0 1 W (deriv W) W (deriv W) < 0 :=
  hsol.exists_smooth_neg_on hc hR hSym hySmooth hy0 hyc hne

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/IndexForm/SmoothNegativeDirection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/SecondVariation/NegativeDirection.lean ======
section


set_option autoImplicit false

open Set Filter Manifold Bundle
open scoped Topology ContDiff Manifold

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem contDiffOn_perpCoeff
    {ι : Type*} [Fintype ι] {n : ℕ∞}
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (F : ι → ∀ t, TangentSpace I (γ t)) (Y : ∀ t, TangentSpace I (γ t))
    {U : Set ℝ}
    (hF : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n
      (fun t => (TotalSpace.mk' E (γ t) (F i t) : TangentBundle I M)) U)
    (hY : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n
      (fun t => (TotalSpace.mk' E (γ t) (Y t) : TangentBundle I M)) U) :
    ContDiffOn ℝ n (perpCoeff (I := I) g F Y) U := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hi (i : ι) : ContDiffOn ℝ n (fun t => g.inner (γ t) (F i t) (Y t)) U := by
    have h := ContMDiffOn.inner_bundle (F := E) (B := M)
      (E := (TangentSpace I : M → Type _)) (b := γ) (v := F i) (w := Y) (hF i) hY
    exact contMDiffOn_iff_contDiffOn.mp h
  have hpi : ContDiffOn ℝ n (fun t => fun i => g.inner (γ t) (F i t) (Y t)) U :=
    contDiffOn_pi.mpr hi
  exact (EuclideanSpace.equiv ι ℝ).symm.contDiff.comp_contDiffOn hpi

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_contMDiff_indexForm_neg_of_isJacobiAt
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t, TangentSpace I (γ t)) {L c : ℝ} {U : Set ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hJ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (J t) : TangentBundle I M)) U)
    (hU : IsOpen U) (hsub : Icc (0 : ℝ) L ⊆ U)
    (hgeo : IsGeodesicOn (I := I) g γ (Icc 0 L))
    (hJac : ∀ t ∈ Ioo (0 : ℝ) L, IsJacobiAt (I := I) g γ J t)
    (hvel : 0 < g.inner (γ 0) (curveVelocity (I := I) γ 0) (curveVelocity (I := I) γ 0))
    (hc : c ∈ Ioo (0 : ℝ) L) (hJ0 : J 0 = 0) (hJc : J c = 0)
    (hDJ0 : covDerivAlong (I := I) g γ J 0 ≠ 0) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t => (TotalSpace.mk' E (γ t) (V t) : TangentBundle I M)) ∧
      (∀ t ∈ Icc (0 : ℝ) L, g.inner (γ t) (V t) (curveVelocity (I := I) γ t) = 0) ∧
      V 0 = 0 ∧ V L = 0 ∧ indexForm (I := I) g γ 0 L V V < 0 := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hL : 0 < L := hc.1.trans hc.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) L := ⟨le_rfl, hL.le⟩
  have hcc : c ∈ Icc (0 : ℝ) L := Ioo_subset_Icc_self hc
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) I 2 γ := hγ.of_le (WithTop.coe_le_coe.mpr le_top)
  let DJ : ∀ t, TangentSpace I (γ t) := fun t => covDerivAlong (I := I) g γ J t
  have hDJ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (DJ t) : TangentBundle I M)) U := by
    intro t ht
    exact (contMDiffAt_covDerivAlong (I := I) g (m := ⊤) (n := ⊤) (by simp)
      ((hJ t ht).contMDiffAt (hU.mem_nhds ht))).contMDiffWithinAt
  have hJmdiff t (ht : t ∈ Icc (0 : ℝ) L) :
      MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
        (fun r => (TotalSpace.mk' E (γ r) (J r) : TangentBundle I M)) t :=
    ((hJ t (hsub ht)).contMDiffAt (hU.mem_nhds (hsub ht))).mdifferentiableAt (by simp)
  have hDJmdiff t (ht : t ∈ Icc (0 : ℝ) L) :
      MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
        (fun r => (TotalSpace.mk' E (γ r) (DJ r) : TangentBundle I M)) t :=
    ((hDJ t (hsub ht)).contMDiffAt (hU.mem_nhds (hsub ht))).mdifferentiableAt (by simp)
  have hJdiff t (ht : t ∈ Icc (0 : ℝ) L) :=
    (mdifferentiableAt_tangentField_iff.mp (hJmdiff t ht)).2
  have hDJdiff t (ht : t ∈ Icc (0 : ℝ) L) :=
    (mdifferentiableAt_tangentField_iff.mp (hDJmdiff t ht)).2
  have hJacInterior : ∀ t ∈ interior (Icc (0 : ℝ) L), IsJacobiAt (I := I) g γ J t := by
    simpa only [interior_Icc] using hJac
  have hinner0 : g.inner (γ 0) (J 0) (curveVelocity (I := I) γ 0) = 0 := by
    simp only [hJ0, map_zero, zero_apply]
  have hinnerc : g.inner (γ c) (J c) (curveVelocity (I := I) γ c) = 0 := by
    simp only [hJc, map_zero, zero_apply]
  have hJperp t (ht : t ∈ Icc (0 : ℝ) L) :
      g.inner (γ t) (J t) (curveVelocity (I := I) γ t) = 0 :=
    inner_curveVelocity_eq_zero_of_isJacobiAt (I := I) g γ J (convex_Icc _ _)
      (fun t _ => hγ2 t) (hgeo.mono interior_subset) hJmdiff hDJmdiff hJacInterior
      h0 hcc ht hc.1.ne hinner0 hinnerc
  have hDJperp : g.inner (γ 0) (DJ 0) (curveVelocity (I := I) γ 0) = 0 :=
    inner_covDerivAlong_curveVelocity_eq_zero_of_isJacobiAt (I := I) g γ J
      (convex_Icc _ _) (fun t _ => hγ2 t) (hgeo.mono interior_subset)
      hJmdiff hDJmdiff hJacInterior h0 hcc h0 hc.1.ne (hinner0.trans hinnerc.symm)
  have hveldiff t : DifferentiableAt ℝ
      (chartRepAt (I := I) γ (curveVelocity (I := I) γ) t) t :=
    differentiableAt_chartRepAt_curveVelocity (hγ2 t)
  have hvelpar t (ht : t ∈ Icc (0 : ℝ) L) :
      covDerivAlong (I := I) g γ (curveVelocity (I := I) γ) t = 0 :=
    covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 (I := I) g γ t
      (hγ2 t) (hgeo.hasGeodesicEquationAt ht)
  have hspeed t (ht : t ∈ Icc (0 : ℝ) L) :
      0 < g.inner (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) := by
    rw [parallel_transport_preserves_inner_product (I := I) g γ (N := 2) (by norm_num) hγ2
      (curveVelocity (I := I) γ) (curveVelocity (I := I) γ)
      (fun t _ => hveldiff t) (fun t _ => hveldiff t) hvelpar hvelpar t ht]
    exact hvel
  obtain ⟨F, hFdiff, hFpar, hON, hFperp, hFbundle⟩ :=
    exists_perp_par_pos (I := I) g γ hγ hL hgeo hvel
  let e : Fin (Module.finrank ℝ E - 1) → ∀ t, TangentSpace I (γ t) := fun i => (F i).toFun
  let R := perpCurvOp (I := I) g γ e
  let y := perpCoeff (I := I) g e J
  let v := perpCoeff (I := I) g e DJ
  have hR : ContDiff ℝ ∞ R :=
    perpCurv_smooth (I := I) g γ hγ e (fun i => hFbundle i)
  have hy : ContDiffOn ℝ ∞ y U :=
    contDiffOn_perpCoeff (I := I) g e J (fun i => (hFbundle i).contMDiffOn) hJ
  have hv : ContDiffOn ℝ ∞ v U :=
    contDiffOn_perpCoeff (I := I) g e DJ (fun i => (hFbundle i).contMDiffOn) hDJ
  have hode t (ht : t ∈ Ioo (0 : ℝ) L) :
      HasDerivAt y (v t) t ∧ HasDerivAt v (-(R t) (y t)) t := by
    have ht' := Ioo_subset_Icc_self ht
    exact perpCoeff_ode (I := I) (n := ∞) (by simp) g γ e J t (hγ t)
      (fun i => hFdiff i t ht') (hJdiff t ht') (hDJdiff t ht')
      (fun i => hFpar i t ht') (hJac t ht) (by simp) (hspeed t ht')
      (fun i => hFperp t ht' i) (hJperp t ht') (fun i j => hON t ht' i j)
  have hacc : ContinuousOn (fun t => -(R t) (y t)) (Icc (0 : ℝ) L) :=
    (hR.continuous.continuousOn.clm_apply (hy.continuousOn.mono hsub)).neg
  have hsol : DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn R 0 L y v :=
    DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn.of_hasDerivAt_Ioo
      (hy.continuousOn.mono hsub) (hv.continuousOn.mono hsub) hacc hode
  have hy0 : y 0 = 0 := perpCoeff_zero (I := I) g e J 0 hJ0
  have hyc : y c = 0 := perpCoeff_zero (I := I) g e J c hJc
  have hv0 : v 0 ≠ 0 :=
    perpCoeff_ne_zero (I := I) g e DJ 0 (by simp) hvel
      (fun i => hFperp 0 h0 i) hDJperp (fun i j => hON 0 h0 i j) hDJ0
  have hyd : HasDerivAt y (deriv y 0) 0 :=
    ((hy 0 (hsub h0)).contDiffAt (hU.mem_nhds (hsub h0))).differentiableAt (by simp)
      |>.hasDerivAt
  have hydv : HasDerivAt y (v 0) 0 :=
    hyd.congr_deriv ((hyd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL 0 h0)).symm.trans
      ((hsol.deriv_fst 0 h0).derivWithin (uniqueDiffOn_Icc hL 0 h0)))
  have hne : ∃ t ∈ Icc (0 : ℝ) L, y t ≠ 0 := by
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), y t ≠ 0 := by
      simpa only [hy0] using hydv.eventually_ne hv0
    have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t ≠ 0 :=
      hev.filter_mono (nhdsWithin_mono _ (fun t ht => by
        simpa only [mem_compl_iff, mem_singleton_iff] using (ne_of_gt ht)))
    have hlt : Iio L ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hL)
    have hboth : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t ≠ 0 ∧ 0 < t ∧ t < L := by
      filter_upwards [hgt, self_mem_nhdsWithin, hlt] with t ht ht0 htL
      exact ⟨ht, ht0, htL⟩
    obtain ⟨t, ht, ht0, htL⟩ := hboth.exists
    exact ⟨t, ⟨ht0.le, htL.le⟩, ht⟩
  obtain ⟨W, hW, hW0, hWL, hWneg⟩ :=
    hsol.exists_contDiff_indexForm_neg hc hR.continuous.continuousOn
      (fun t _ => perpCurv_symm (I := I) g γ e t) hy hU hsub hy0 hyc hne
  let V : ∀ t, TangentSpace I (γ t) := fun t => perpFrameLift (I := I) e W t
  have hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (V t) : TangentBundle I M)) :=
    perpLift_smooth (I := I) hγ e W hW (fun i => hFbundle i)
  have hVperp t (ht : t ∈ Icc (0 : ℝ) L) :
      g.inner (γ t) (V t) (curveVelocity (I := I) γ t) = 0 :=
    perpLift_perp (I := I) g e W t (curveVelocity (I := I) γ t)
      (fun i => hFperp t ht i)
  have hindex : indexForm (I := I) g γ 0 L V V =
      DifferentialGeometry.Analysis.ODE.indexForm R 0 L W (deriv W) W (deriv W) := by
    exact perpLift_indexForm (I := I) g γ e W W 0 L
      (fun t _ => hW.differentiable (by simp) t)
      (fun t _ => hW.differentiable (by simp) t)
      (fun i t ht => hFdiff i t (by simpa only [uIcc_of_le hL.le] using ht))
      (fun i t ht => hFpar i t (by simpa only [uIcc_of_le hL.le] using ht))
      (fun t ht i j => hON t (by simpa only [uIcc_of_le hL.le] using ht) i j)
  exact ⟨V, hV, hVperp, perpLift_zero (I := I) e W 0 hW0,
    perpLift_zero (I := I) e W L hWL, hindex.trans_lt hWneg⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem jacobi_field_ne_zero_of_minimising_geodesic
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t, TangentSpace I (γ t)) {L c : ℝ} {U : Set ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hJ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (J t) : TangentBundle I M)) U)
    (hU : IsOpen U) (hsub : Icc (0 : ℝ) L ⊆ U)
    (hgeo : IsGeodesicOn (I := I) g γ (Icc 0 L))
    (hJac : ∀ t ∈ Ioo (0 : ℝ) L, IsJacobiAt (I := I) g γ J t)
    (hunit : g.inner (γ 0) (curveVelocity (I := I) γ 0) (curveVelocity (I := I) γ 0) = 1)
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 L) →
      η 0 = γ 0 → η L = γ L →
      arcLength (I := I) g γ 0 L ≤ arcLength (I := I) g η 0 L)
    (hc : c ∈ Ioo (0 : ℝ) L) (hJ0 : J 0 = 0)
    (hDJ0 : covDerivAlong (I := I) g γ J 0 ≠ 0) :
    J c ≠ 0 := by
  intro hJc
  have hL : 0 < L := hc.1.trans hc.2
  obtain ⟨V, hV, hVperp, hV0, hVL, hneg⟩ :=
    exists_contMDiff_indexForm_neg_of_isJacobiAt (I := I) g γ J hγ hJ hU hsub hgeo
      hJac (by rw [hunit]; exact zero_lt_one) hc hJ0 hJc hDJ0
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) I 2 γ := hγ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hveldiff t : DifferentiableAt ℝ
      (chartRepAt (I := I) γ (curveVelocity (I := I) γ) t) t :=
    differentiableAt_chartRepAt_curveVelocity (hγ2 t)
  have hvelpar t (ht : t ∈ Icc (0 : ℝ) L) :
      covDerivAlong (I := I) g γ (curveVelocity (I := I) γ) t = 0 :=
    covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 (I := I) g γ t
      (hγ2 t) (hgeo.hasGeodesicEquationAt ht)
  have hUnit t (ht : t ∈ Icc (0 : ℝ) L) :
      g.inner (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) = 1 := by
    rw [parallel_transport_preserves_inner_product (I := I) g γ (N := 2) (by norm_num) hγ2
      (curveVelocity (I := I) γ) (curveVelocity (I := I) γ)
      (fun t _ => hveldiff t) (fun t _ => hveldiff t) hvelpar hvelpar t ht]
    exact hunit
  have hnonneg := indexForm_nonneg_of_minimising_geodesic (I := I) g γ L V hL.le
    (hV.of_le (WithTop.coe_le_coe.mpr le_top)) hgeo hmin hUnit hVperp hV0 hVL
  exact (not_lt_of_ge hnonneg) hneg

end DifferentialGeometry.Geometry.Riemannian.Variation
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/SecondVariation/NegativeDirection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/NoConjugatePoints/MinimalGeodesic.lean ======
section


set_option autoImplicit false

open Set Filter Manifold Bundle
open scoped Topology Manifold ContDiff

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem not_conj_of_min_len
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : E)
    (hunit :
      g.inner p
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm u)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm u) = 1)
    (L : ℝ)
    (hmin : ∀ η : ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 L) →
      η 0 = p →
      η L = intrinsicGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from u) L →
      arcLength (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from u)) 0 L ≤
        arcLength (I := I) g η 0 L)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) L) :
    ¬ IsConjVec (I := I) g hEnorm p (c • u) := by
  classical
  let eP : TangentSpace I p ≃L[ℝ] E :=
    tangentSpaceModelContinuousLinearEquiv (I := I) p
  have huP : (show TangentSpace I p from u) = eP.symm u := by
    apply eP.injective
    rfl
  have hunitLegacy :
      g.inner p
        (show TangentSpace I p from u)
        (show TangentSpace I p from u) = 1 := by
    rw [huP]
    exact hunit
  intro hconj
  obtain ⟨z, hz, hJc_raw⟩ :=
    conjVec_jacobi_at (I := I) g hEnorm p u hc.1.ne' hconj
  let f : ℝ → ℝ → M := fun s t =>
    intrinsicGeodesic (I := I) g hEnorm p
      (show TangentSpace I p from u + s • z) t
  let γ : ℝ → M := fun t => f 0 t
  have hγ :
      γ = intrinsicGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from u) := by
    funext t
    simp only [γ, f, zero_smul, add_zero]
  let J : ∀ t : ℝ, TangentSpace I (γ t) := fun t =>
    mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => f s t) 0 (1 : ℝ)
  let DJ : ∀ t : ℝ, TangentSpace I (γ t) :=
    fun t => covDerivAlong (I := I) g γ J t
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
    have hvar := intrinsicVar_smooth (I := I) g hEnorm p u 0
    have hincl : ContMDiff 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => ((0 : ℝ), t)) :=
      contMDiff_const.prodMk contMDiff_id
    have hcomp := hvar.comp hincl
    have heq :
        ((fun q : ℝ × ℝ =>
          intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from u + q.1 • (0 : E)) q.2) ∘
              fun t : ℝ => ((0 : ℝ), t)) = γ := by
      funext t
      simp only [γ, f, Function.comp_apply, zero_smul, add_zero]
    rw [← heq]
    exact hcomp
  have hgeo : IsGeodesic (I := I) g γ := by
    simpa only [γ, f, zero_smul, add_zero] using
      intrinsicGeodesic_isGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from u)
  have hf_infty :
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
        (fun q : ℝ × ℝ => f q.1 q.2) := by
    simpa only [f] using
      intrinsicVar_smooth (I := I) g hEnorm p u z
  have hJ_bundle : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t) (J t)) := by
    simpa only [γ, J] using
      varField_smooth (I := I) f hf_infty
  have hJacobian : IsJacobiAlong (I := I) g γ J := by
    rw [hγ]
    simpa only [J, f] using
      intrinsic_jacobi (I := I) g hEnorm p u z
  have hJ0 : J 0 = 0 := by
    simpa only [γ, f, J, zero_smul, add_zero] using
      jacobiVar_zero (I := I) g hEnorm p u z
  have hJc : J c = 0 := by
    simpa only [γ, f, J] using hJc_raw
  have hunit0 :
      g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) = 1 := by
    have hγ0 : γ 0 = p := by
      rw [hγ]
      simpa only using
        intrinsicGeodesic_zero (I := I) g hEnorm p
          (show TangentSpace I p from u)
    have hvel0 : (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = u := by
      rw [hγ]
      simpa only using
        intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p
          (show TangentSpace I p from u)
    rw [hγ0]
    change g.inner p
      (show E from mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))
      (show E from mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) = 1
    rw [hvel0]
    exact hunitLegacy
  have hDJ0 : (DJ 0 : E) = z := by
    change (covDerivAlong (I := I) g γ J 0 : E) = z
    have hcurve_ev :
        γ =ᶠ[𝓝 (0 : ℝ)]
          intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from u) :=
      Filter.Eventually.of_forall fun t => congrFun hγ t
    have hfield_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
        (J t : E) =
          (show TangentSpace I
              (intrinsicGeodesic (I := I) g hEnorm p
                (show TangentSpace I p from u) t) from
            mfderiv 𝓘(ℝ, ℝ) I
              (fun s : ℝ =>
                intrinsicGeodesic (I := I) g hEnorm p
                  (show TangentSpace I p from u + s • z) t)
              0 (1 : ℝ) : E) := by
      filter_upwards with t
      rfl
    have htransport :=
      covDerivAlong_congr_curve (I := I) g J
        (fun t : ℝ =>
          show TangentSpace I
              (intrinsicGeodesic (I := I) g hEnorm p
                (show TangentSpace I p from u) t) from
            mfderiv 𝓘(ℝ, ℝ) I
              (fun s : ℝ =>
                intrinsicGeodesic (I := I) g hEnorm p
                  (show TangentSpace I p from u + s • z) t)
              0 (1 : ℝ))
        hcurve_ev hfield_ev
    exact htransport.trans
      (intrinsic_jacobi_d0 (I := I) g hEnorm p u z)
  have hDJ0_ne : DJ 0 ≠ 0 := by
    intro hzero
    apply hz
    rw [← hDJ0]
    exact hzero
  have hminγ :
      ∀ η : ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 L) →
        η 0 = γ 0 → η L = γ L →
        arcLength (I := I) g γ 0 L ≤
          arcLength (I := I) g η 0 L := by
    intro η hη hη0 hηL
    have hη0' : η 0 = p := hη0.trans (by
      rw [hγ]
      exact intrinsicGeodesic_zero (I := I) g hEnorm p
        (show TangentSpace I p from u))
    have hηL' :
        η L = intrinsicGeodesic (I := I) g hEnorm p
          (show TangentSpace I p from u) L := hηL.trans (by rw [hγ])
    simpa only [hγ] using hmin η hη hη0' hηL'
  exact jacobi_field_ne_zero_of_minimising_geodesic (I := I) g γ J
    hγ_smooth hJ_bundle.contMDiffOn isOpen_univ (subset_univ _)
    (hgeo.isGeodesicOn (Icc 0 L)) (fun t _ => hJacobian t)
    hunit0 hminγ hc hJ0 hDJ0_ne hJc

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem not_conj_of_min
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : E)
    (hunit :
      g.inner p
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm u)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm u) = 1)
    (hmin : ∀ η : ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 1) →
      η 0 = p →
      η 1 = intrinsicGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from u) 1 →
      arcLength (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from u)) 0 1 ≤
        arcLength (I := I) g η 0 1)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ¬ IsConjVec (I := I) g hEnorm p (c • u) :=
  not_conj_of_min_len (I := I) g hEnorm p u hunit 1
    hmin hc

end Variation
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/NoConjugatePoints/MinimalGeodesic.lean ======
