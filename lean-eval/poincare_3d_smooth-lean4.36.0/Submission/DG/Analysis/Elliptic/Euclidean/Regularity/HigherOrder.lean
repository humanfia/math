-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/ZeroExtension.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Restriction.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/TestFunction/IntegralBound.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/MasterInequality/WeakSolution.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/DifferenceQuotient.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/SecondOrder.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/HigherOrder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.DeGiorgi.SobolevSpace.Approximation
import Submission.DG.External.DeGiorgi.Localization
import Submission.DG.Analysis.Sobolev.Nirenberg.TestFunction.Basic
import Submission.DG.Analysis.Sobolev.Nirenberg.TestFunction.CutoffDiffQuot
import Submission.DG.Analysis.Sobolev.Tools.DifferenceQuotient.WeakDerivativeBound
import Submission.DG.Analysis.Sobolev.Nirenberg.SubstitutionIdentity.Localization
import Submission.DG.Analysis.Sobolev.Nirenberg.SubstitutionIdentity.WeakSolution
import Submission.DG.Analysis.Sobolev.Nirenberg.SubstitutionIdentity.SubstitutionNonSmooth
import Submission.DG.Analysis.Sobolev.Euclidean.Localization
import Submission.DG.Analysis.Sobolev.Tools.DifferenceQuotient.LocalWeakLimit
import Submission.DG.Analysis.Integration.LpNorm
import Submission.DG.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev
import Submission.DG.Analysis.Elliptic.Euclidean.Regularity.Differentiation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/ZeroExtension.lean ======
section


noncomputable section

open MeasureTheory

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private noncomputable def zeroExtendWitness
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    {v : E → ℝ} (hv0 : MemH01 v W)
    (hv : MemW1pWitness 2 v W) :
    MemW1pWitness 2 (W.indicator v) Omega where
  memLp := by
    have hglobal : MemLp (W.indicator v) 2 (volume : Measure E) :=
      (memLp_indicator_iff_restrict hW.measurableSet.nullMeasurableSet).mpr hv.memLp
    exact hglobal.restrict Omega
  weakGrad := fun x => WithLp.toLp 2 fun i => W.indicator (fun y => hv.weakGrad y i) x
  weakGrad_component_memLp := by
    intro i
    have hglobal : MemLp (W.indicator (fun y => hv.weakGrad y i)) 2
        (volume : Measure E) :=
      (memLp_indicator_iff_restrict hW.measurableSet.nullMeasurableSet).mpr (hv.weakGrad_component_memLp i)
    exact hglobal.restrict Omega
  isWeakGrad := by
    intro i
    let : NeZero d := ⟨Nat.ne_zero_of_lt i.isLt⟩
    let hv0Real : MemW01p (ENNReal.ofReal (2 : ℝ)) v W := by simpa using hv0
    let hvReal : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) v W :=
      { memLp := by simpa using hv.memLp
        weakGrad := hv.weakGrad
        weakGrad_component_memLp := by
          intro j
          simpa using hv.weakGrad_component_memLp j
        isWeakGrad := hv.isWeakGrad }
    let hExt := zeroExtendMemW1pWitnessP hW (p := 2) (by norm_num) hv0Real hvReal
    exact (hExt.restrict hOmega (Set.subset_univ Omega)).isWeakGrad i

@[simp] private theorem zeroExtendWitness_weakGrad_apply
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    {v : E → ℝ} (hv0 : MemH01 v W)
    (hv : MemW1pWitness 2 v W) (x : E) (i : Fin d) :
    (zeroExtendWitness hOmega hW hv0 hv).weakGrad x i =
      W.indicator (fun y => hv.weakGrad y i) x := rfl

theorem MemH01.indicator_of_subset
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    (hsub : W ⊆ Omega) {v : E → ℝ}
    (hv0 : MemH01 v W) :
    MemH01 (W.indicator v) Omega := by
  classical
  rcases hv0 with
    ⟨hv_mem, hw, phi, hphi_smooth, hphi_compact, hphi_sub,
      hphi_fun, hphi_grad⟩
  let hv0' : MemH01 v W :=
    ⟨hv_mem, hw, phi, hphi_smooth, hphi_compact, hphi_sub,
      hphi_fun, hphi_grad⟩
  let hExt : MemW1pWitness 2 (W.indicator v) Omega :=
    zeroExtendWitness (d := d) hOmega hW hv0' hw
  refine ⟨hExt.memW1p, hExt, phi, hphi_smooth, hphi_compact, ?_, ?_, ?_⟩
  · intro n
    exact (hphi_sub n).trans hsub
  · have hEq :
        (fun n => eLpNorm (fun x => phi n x - W.indicator v x) 2
          ((volume : Measure E).restrict Omega)) =
        fun n => eLpNorm (fun x => phi n x - v x) 2
          ((volume : Measure E).restrict W) := by
      funext n
      have hFn :
          (fun x => phi n x - W.indicator v x) =
            W.indicator (fun x => phi n x - v x) := by
        funext x
        by_cases hx : x ∈ W
        · simp [hx]
        · have hphi_zero : phi n x = 0 :=
            zero_outside_of_tsupport_subset (hphi_sub n) hx
          simp [hx, hphi_zero]
      rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
        (μ := (volume : Measure E).restrict Omega) hW.measurableSet.nullMeasurableSet]
      rw [Measure.restrict_restrict_of_subset hsub]
    rw [hEq]
    exact hphi_fun
  · intro i
    have hEq :
        (fun n => eLpNorm
          (fun x => (fderiv ℝ (phi n) x) (EuclideanSpace.single i 1) -
            hExt.weakGrad x i) 2
          ((volume : Measure E).restrict Omega)) =
        fun n => eLpNorm
          (fun x => (fderiv ℝ (phi n) x) (EuclideanSpace.single i 1) -
            hw.weakGrad x i) 2
          ((volume : Measure E).restrict W) := by
      funext n
      have hFn :
          (fun x => (fderiv ℝ (phi n) x) (EuclideanSpace.single i 1) -
            hExt.weakGrad x i) =
            W.indicator (fun x =>
              (fderiv ℝ (phi n) x) (EuclideanSpace.single i 1) -
                hw.weakGrad x i) := by
        funext x
        by_cases hx : x ∈ W
        · simp [hExt, zeroExtendWitness_weakGrad_apply, hx]
        · have hdx :
              (fderiv ℝ (phi n) x) (EuclideanSpace.single i 1) = 0 :=
            zero_outside_of_tsupport_subset
              ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))).trans
                (hphi_sub n)) hx
          simp [hExt, zeroExtendWitness_weakGrad_apply, hx, hdx]
      rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
        (μ := (volume : Measure E).restrict Omega) hW.measurableSet.nullMeasurableSet]
      rw [Measure.restrict_restrict_of_subset hsub]
    rw [hEq]
    exact hphi_grad i

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/ZeroExtension.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Restriction.lean ======
section


noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

private noncomputable def zeroExtendTestWitness
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    {v : E → ℝ} (hv0 : MemH01 v W)
    (hv : MemW1pWitness 2 v W) :
    MemW1pWitness 2 (W.indicator v) Omega := by
  let hv0Real : MemW01p (ENNReal.ofReal (2 : ℝ)) v W := by
    simpa using hv0
  let hvReal : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) v W :=
    { memLp := by simpa using hv.memLp
      weakGrad := hv.weakGrad
      weakGrad_component_memLp := by
        intro i
        simpa using hv.weakGrad_component_memLp i
      isWeakGrad := hv.isWeakGrad }
  let hExtRaw : MemW1pWitness (ENNReal.ofReal (2 : ℝ))
      (W.indicator v) Set.univ :=
    zeroExtendMemW1pWitnessP (d := d) hW
      (p := 2) (by norm_num) hv0Real hvReal
  let hExt := hExtRaw.restrict hOmega (Set.subset_univ Omega)
  exact
    { memLp := by simpa using hExt.memLp
      weakGrad := hExt.weakGrad
      weakGrad_component_memLp := by
        intro i
        simpa using hExt.weakGrad_component_memLp i
      isWeakGrad := hExt.isWeakGrad }

@[simp] private theorem zeroExtendTestWitness_weakGrad_apply
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    {v : E → ℝ} (hv0 : MemH01 v W)
    (hv : MemW1pWitness 2 v W) (x : E) (i : Fin d) :
    (zeroExtendTestWitness (d := d) hOmega hW hv0 hv).weakGrad x i =
      W.indicator (fun y => hv.weakGrad y i) x := by
  simp [zeroExtendTestWitness, zeroExtendMemW1pWitnessP, MemW1pWitness.restrict]

private theorem bilinFormOfCoeff_restrict_eq_zeroExtend
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    (hsub : W ⊆ Omega) (A : EllipticCoeff d Omega)
    {u v : E → ℝ} (hu : MemW1pWitness 2 u Omega)
    (hv0 : MemH01 v W)
    (hv : MemW1pWitness 2 v W) :
    bilinFormOfCoeff (A.restrict hsub)
        (hu.restrict hW hsub) hv =
      bilinFormOfCoeff A hu
        (zeroExtendTestWitness (d := d) hOmega hW hv0 hv) := by
  let hExt : MemW1pWitness 2 (W.indicator v) Omega :=
    zeroExtendTestWitness (d := d) hOmega hW hv0 hv
  let A' : EllipticCoeff d W := A.restrict hsub
  let hu' : MemW1pWitness 2 u W := hu.restrict hW hsub
  let small : E → ℝ := fun x =>
    bilinFormIntegrandOfCoeff A' hu' hv x
  have hEq : (W.indicator small) =ᵐ[(volume : Measure E).restrict Omega]
      fun x => bilinFormIntegrandOfCoeff A hu hExt x := by
    filter_upwards with x
    by_cases hx : x ∈ W
    · have hgrad : hExt.weakGrad x = hv.weakGrad x := by
        apply PiLp.ext
        intro i
        simp [hExt, zeroExtendTestWitness_weakGrad_apply, hx]
      simp [A', hu', small, hExt, hgrad, EllipticCoeff.restrict,
        MemW1pWitness.restrict, hx,
        bilinFormIntegrandOfCoeff]
    · have hgrad : hExt.weakGrad x = 0 := by
        apply PiLp.ext
        intro i
        simp [hExt, zeroExtendTestWitness_weakGrad_apply, hx]
      simp [A', hu', small, hExt, hgrad, EllipticCoeff.restrict,
        MemW1pWitness.restrict, hx,
        bilinFormIntegrandOfCoeff]
  calc
    bilinFormOfCoeff A' hu' hv =
        ∫ x in W, small x ∂((volume : Measure E).restrict Omega) := by
          simp [bilinFormOfCoeff, small,
            Measure.restrict_restrict_of_subset hsub]
    _ = ∫ x, W.indicator small x ∂((volume : Measure E).restrict Omega) := by
          symm
          exact integral_indicator hW.measurableSet
    _ = ∫ x, bilinFormIntegrandOfCoeff A hu hExt x
          ∂((volume : Measure E).restrict Omega) := integral_congr_ae hEq
    _ = bilinFormOfCoeff A hu hExt := rfl

theorem bilinFormOfCoeff_restrict_eq_integral
    {Omega W : Set E} (hOmega : IsOpen Omega) (hW : IsOpen W)
    (hsub : W ⊆ Omega)
    {A : EllipticCoeff d Omega} {u f v : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hweak : ∀ z, MemH01 z Omega →
      ∀ hz : MemW1pWitness 2 z Omega,
        bilinFormOfCoeff A hu hz =
          ∫ x in Omega, f x * z x ∂(volume : Measure E))
    (hv0 : MemH01 v W)
    (hv : MemW1pWitness 2 v W) :
    bilinFormOfCoeff (A.restrict hsub)
        (hu.restrict hW hsub) hv =
      ∫ x in W, f x * v x ∂(volume : Measure E) := by
  let hExt : MemW1pWitness 2 (W.indicator v) Omega :=
    zeroExtendTestWitness (d := d) hOmega hW hv0 hv
  have hExt0 : MemH01 (W.indicator v) Omega :=
    MemH01.indicator_of_subset hOmega hW hsub hv0
  calc
    bilinFormOfCoeff (A.restrict hsub)
        (hu.restrict hW hsub) hv =
        bilinFormOfCoeff A hu hExt :=
      bilinFormOfCoeff_restrict_eq_zeroExtend (d := d) hOmega hW hsub A hu hv0 hv
    _ = ∫ x in Omega, f x * W.indicator v x
          ∂(volume : Measure E) := hweak _ hExt0 hExt
    _ = ∫ x, W.indicator (fun y => f y * v y) x
          ∂((volume : Measure E).restrict Omega) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ W <;> simp [hx]
    _ = ∫ x in W, f x * v x ∂((volume : Measure E).restrict Omega) :=
      integral_indicator hW.measurableSet
    _ = ∫ x in W, f x * v x ∂(volume : Measure E) := by
      rw [Measure.restrict_restrict_of_subset hsub]

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Restriction.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/TestFunction/IntegralBound.lean ======
section


noncomputable section

open MeasureTheory Filter
open DifferentialGeometry.Analysis.Sobolev

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma integral_indicator_mul
    {u : E → ℝ} (k : Fin d) (h : ℝ) (η : E → ℝ) (c : ℝ) :
    ∫ x, c * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2 ∂(volume : Measure E) =
      c * ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E) := by
  rw [show (fun x : E => c *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2) =
      fun x : E => c * (Set.indicator (tsupport η)
        (fun y : E => (diffQuot k h u y)^2) x) from by
      funext x
      by_cases hx : x ∈ tsupport η
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
        ring]
  rw [integral_const_mul,
    MeasureTheory.integral_indicator (isClosed_tsupport η).measurableSet]

omit [NeZero d] in
private lemma cutoff_derivative_sq_le
    {η u g : E → ℝ} (N : ℝ)
    (k : Fin d) (h : ℝ)
    (hη_sq_le_one : ∀ x, (η x) ^ 2 ≤ 1)
    (hderiv : ∀ x,
      |(fderiv ℝ (fun z => (η z) ^ 2) x) (EuclideanSpace.single k 1)| ≤ 2 * N) :
    ∀ x : E,
      ((η x)^2 * diffQuot k h g x +
        (fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1) *
          diffQuot k h u x)^2 ≤
        8 * N^2 *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          (diffQuot k h u x)^2 +
        2 * (η x)^2 * (diffQuot k h g x)^2 := by
  intro x
  set T1 : ℝ := (η x)^2 * diffQuot k h g x with hT1_def
  set T2 : ℝ :=
    (fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1) *
      diffQuot k h u x with hT2_def
  have h_sq_sum : (T1 + T2)^2 ≤ 2 * T1^2 + 2 * T2^2 := by
    nlinarith [sq_nonneg (T1 - T2)]
  refine h_sq_sum.trans ?_
  have hT1 : 2 * T1^2 ≤ 2 * (η x)^2 * (diffQuot k h g x)^2 := by
    have hη_four : (η x)^4 ≤ (η x)^2 := by
      nlinarith [sq_nonneg (η x), hη_sq_le_one x]
    calc
      2 * T1^2 = 2 * ((η x)^4 * (diffQuot k h g x)^2) := by
        rw [hT1_def]
        ring
      _ ≤ 2 * ((η x)^2 * (diffQuot k h g x)^2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hη_four (sq_nonneg _)) (by norm_num)
      _ = 2 * (η x)^2 * (diffQuot k h g x)^2 := by ring
  have hT2 : 2 * T2^2 ≤
      8 * N^2 * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2 := by
    rw [hT2_def]
    by_cases hx : x ∈ tsupport η
    · rw [Set.indicator_of_mem hx]
      have hsquare :
          ((fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1))^2 ≤
            4 * N^2 := by
        have habs_sq := pow_le_pow_left₀
          (abs_nonneg
            ((fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1)))
          (hderiv x) 2
        rw [sq_abs] at habs_sq
        nlinarith [habs_sq]
      calc
        2 * (((fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1) *
              diffQuot k h u x)^2)
            = 2 * (((fderiv ℝ (fun z => (η z)^2) x)
                (EuclideanSpace.single k 1))^2 * (diffQuot k h u x)^2) := by ring
        _ ≤ 2 * ((4 * N^2) * (diffQuot k h u x)^2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)) (by norm_num)
        _ = 8 * N^2 * 1 * (diffQuot k h u x)^2 := by ring
    · rw [Set.indicator_of_notMem hx]
      have heq : (fun y : E => (η y)^2) =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
        refine eventually_of_mem ((isClosed_tsupport η).isOpen_compl.mem_nhds hx) ?_
        intro y hy
        change (η y)^2 = 0
        rw [image_eq_zero_of_notMem_tsupport hy]
        norm_num
      have hfderiv : fderiv ℝ (fun y : E => (η y)^2) x =
          fderiv ℝ (fun _ : E => (0 : ℝ)) x :=
        Filter.EventuallyEq.fderiv_eq heq
      rw [hfderiv]
      simp
  calc
    2 * T1^2 + 2 * T2^2 ≤
        2 * (η x)^2 * (diffQuot k h g x)^2 +
          8 * N^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2 := add_le_add hT1 hT2
    _ = 8 * N^2 *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          (diffQuot k h u x)^2 +
        2 * (η x)^2 * (diffQuot k h g x)^2 := by ring

omit [NeZero d] in
theorem integral_sq_nirenbergTestFunction_le
    {u g : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hg_l2 : MemLp g 2 (volume : Measure E))
    (k : Fin d)
    (hwp : DeGiorgi.HasWeakPartialDeriv (d := d) k g u Set.univ)
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_supp : HasCompactSupport η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    {N : ℝ} (h_fderiv_η : ∀ x : E,
      |(fderiv ℝ η x) (EuclideanSpace.single k 1)| ≤ N)
    (h : ℝ) :
    ∫ x, (nirenbergTestFunction k h η u x)^2 ∂(volume : Measure E) ≤
      8 * N^2 *
        ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E) +
      2 * ∫ x, (η x)^2 * (diffQuot k h g x)^2
        ∂(volume : Measure E) := by
  by_cases hh : h = 0
  · subst h
    simp [nirenbergTestFunction]
  have hu_locInt :
      LocallyIntegrable u ((volume : Measure E).restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact hu_l2.locallyIntegrable (by norm_num)
  have hg_locInt :
      LocallyIntegrable g ((volume : Measure E).restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact hg_l2.locallyIntegrable (by norm_num)
  set F : E → ℝ := fun y => (η y)^2 * diffQuot k h u y with hF_def
  set G : E → ℝ := fun y =>
    (η y)^2 * diffQuot k h g y +
      (fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single k 1) *
        diffQuot k h u y with hG_def
  have hF_wp : DeGiorgi.HasWeakPartialDeriv (d := d) k G F Set.univ := by
    rw [hF_def, hG_def]
    exact hasWeakPartialDeriv_cutoff_sq_mul_diffQuot
      (d := d) k k h hη hu_locInt hg_locInt hwp
  have hη_sq_le_one : ∀ x, (η x)^2 ≤ 1 := fun x =>
    (sq_le_one_iff_abs_le_one (η x)).mpr (hη_bound x)
  have hN : 0 ≤ N :=
    (abs_nonneg ((fderiv ℝ η 0) (EuclideanSpace.single k 1))).trans (h_fderiv_η 0)
  have hη_sq_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => (η y)^2) :=
    hη.pow 2
  have hη_sq_cont : Continuous (fun y : E => (η y)^2) :=
    hη_sq_smooth.continuous
  have hderiv_cont : Continuous (fun y : E =>
      (fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single k 1)) :=
    (hη_sq_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hderiv_bound : ∀ y : E,
      |(fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single k 1)| ≤
        2 * N := by
    intro y
    rw [fderiv_cutoff_sq_apply hη, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcutoff : 2 * |η y| ≤ 2 := by linarith [hη_bound y]
    exact mul_le_mul hcutoff (h_fderiv_η y) (abs_nonneg _) (by norm_num)
  have h_dq_u_l2 : MemLp (diffQuot k h u) 2 (volume : Measure E) :=
    memLp_diffQuot (d := d) k h hu_l2
  have h_dq_g_l2 : MemLp (diffQuot k h g) 2 (volume : Measure E) :=
    memLp_diffQuot (d := d) k h hg_l2
  have hF_l2 : MemLp F 2 (volume : Measure E) := by
    have hmeas : AEStronglyMeasurable F (volume : Measure E) := by
      rw [hF_def]
      exact hη_sq_cont.aestronglyMeasurable.mul h_dq_u_l2.aestronglyMeasurable
    refine MemLp.mono h_dq_u_l2 hmeas ?_
    filter_upwards with x
    rw [hF_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (diffQuot k h u x), sq_nonneg (η x), hη_sq_le_one x]
  have hG_l2 : MemLp G 2 (volume : Measure E) := by
    have hT1 : MemLp (fun y : E => (η y)^2 * diffQuot k h g y) 2
        (volume : Measure E) := by
      refine MemLp.mono h_dq_g_l2
        (hη_sq_cont.aestronglyMeasurable.mul h_dq_g_l2.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (diffQuot k h g x), sq_nonneg (η x), hη_sq_le_one x]
    have hT2 : MemLp (fun y : E =>
        (fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single k 1) *
          diffQuot k h u y) 2 (volume : Measure E) := by
      refine MemLp.mono (h_dq_u_l2.const_mul (2 * N))
        (hderiv_cont.aestronglyMeasurable.mul h_dq_u_l2.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg (by norm_num) hN)]
      exact mul_le_mul_of_nonneg_right (hderiv_bound x) (abs_nonneg _)
    rw [hG_def]
    exact hT1.add hT2
  set Ω'' : Set E := Metric.thickening (|h| + 1) (tsupport η) with hΩ_def
  have h_radius : 0 < |h| + 1 := by positivity
  have hΩ_meas : MeasurableSet Ω'' := by
    rw [hΩ_def]
    exact Metric.isOpen_thickening.measurableSet
  have hΩ_compact : IsCompact (closure Ω'') := by
    have hsub : closure Ω'' ⊆ Metric.cthickening (|h| + 1) (tsupport η) := by
      rw [hΩ_def]
      exact Metric.closure_thickening_subset_cthickening _ _
    exact hη_supp.cthickening.of_isClosed_subset isClosed_closure hsub
  have h_outer :
      ∫ x in Ω'', (diffQuot k (-h) F x)^2 ∂(volume : Measure E) ≤
        ∫ x, (G x)^2 ∂(volume : Measure E) := by
    have h_energy := integral_sq_diffQuot_le_integral_sq_weakPartial_meas
      (d := d) hF_l2 hG_l2 k hF_wp MeasurableSet.univ hΩ_meas hΩ_compact
      (abs_pos.mpr (neg_ne_zero.mpr hh)) (fun _ _ => trivial)
      (neg_ne_zero.mpr hh) (le_refl |-h|)
    simpa only [Measure.restrict_univ] using h_energy
  have h_support : tsupport (nirenbergTestFunction k h η u) ⊆ Ω'' := by
    refine (tsupport_nirenbergTestFunction_subset (d := d) η u k h).trans ?_
    rw [hΩ_def]
    exact Metric.cthickening_subset_thickening' h_radius (by linarith) _
  have h_test_int :
      ∫ x, (nirenbergTestFunction k h η u x)^2 ∂(volume : Measure E) =
        ∫ x in Ω'', (diffQuot k (-h) F x)^2 ∂(volume : Measure E) := by
    have hfun : (fun x : E => (nirenbergTestFunction k h η u x)^2) =
        fun x : E => (diffQuot k (-h) F x)^2 := by
      funext x
      rw [hF_def]
      rfl
    rw [hfun]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro x hx
    have hzero : nirenbergTestFunction k h η u x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hxt => hx (h_support hxt))
    have hx_eq := congrFun hfun x
    rw [← hx_eq, hzero]
    ring
  rw [h_test_int]
  refine h_outer.trans ?_
  have hpoint : ∀ x : E, (G x)^2 ≤
      8 * N^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2 +
      2 * (η x)^2 * (diffQuot k h g x)^2 := by
    intro x
    rw [hG_def]
    exact cutoff_derivative_sq_le (d := d) N k h hη_sq_le_one hderiv_bound x
  have h_t1_int : Integrable (fun x : E =>
      8 * N^2 * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2) volume := by
    have hbase := (h_dq_u_l2.integrable_sq.indicator
      (isClosed_tsupport η).measurableSet).const_mul (8 * N^2)
    rw [show (fun x : E =>
          8 * N^2 * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2) =
        fun x : E => 8 * N^2 *
          (Set.indicator (tsupport η) (fun y : E => (diffQuot k h u y)^2) x) from by
        funext x
        by_cases hx : x ∈ tsupport η
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          ring
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
          ring]
    exact hbase
  have h_eta_dq_g_l2 : MemLp (fun x : E => η x * diffQuot k h g x) 2
      (volume : Measure E) := by
    refine MemLp.mono h_dq_g_l2
      (hη.continuous.aestronglyMeasurable.mul h_dq_g_l2.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (diffQuot k h g x), hη_bound x]
  have h_t2_int : Integrable
      (fun x : E => 2 * (η x)^2 * (diffQuot k h g x)^2) volume := by
    rw [show (fun x : E => 2 * (η x)^2 * (diffQuot k h g x)^2) =
        fun x : E => 2 * (η x * diffQuot k h g x)^2 from by
      funext x
      ring]
    exact h_eta_dq_g_l2.integrable_sq.const_mul 2
  refine (integral_mono hG_l2.integrable_sq (h_t1_int.add h_t2_int) hpoint).trans ?_
  simp only [Pi.add_apply]
  change (∫ x : E,
      8 * N^2 * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          (diffQuot k h u x)^2 +
        2 * (η x)^2 * (diffQuot k h g x)^2 ∂(volume : Measure E)) ≤ _
  rw [integral_add h_t1_int h_t2_int]
  rw [integral_indicator_mul (d := d) k h η (8 * N^2) (u := u)]
  rw [show (fun x : E => 2 * (η x)^2 * (diffQuot k h g x)^2) =
      fun x : E => 2 * ((η x)^2 * (diffQuot k h g x)^2) from by
      funext x
      ring]
  rw [integral_const_mul]

end DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/TestFunction/IntegralBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/MasterInequality/WeakSolution.lean ======
section


noncomputable section

open MeasureTheory
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.NirenbergSubstitutionNonSmooth
  (principal_term_ge_lambda_norm_sq_nonsmooth)

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_extension_nirenberg_master_inequality
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hweak : ∀ v, MemH01 v Omega →
      ∀ hv : MemW1pWitness 2 v Omega,
        bilinFormOfCoeff A hu hv =
          ∫ x in Omega, f x * v x ∂(volume : Measure E))
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    {eta : E → ℝ} (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (heta_cpt : HasCompactSupport eta)
    {R₀ : ℝ}
    (hK_Omega : Metric.cthickening R₀ (tsupport eta) ⊆ Omega)
    (hcoeff : ∀ x ∈ Metric.cthickening R₀ (tsupport eta),
      ∀ i j : Fin d, A.a x i j = rho * B.a x i j)
    (k : Fin d) :
    ∃ (U : E → ℝ) (hU : MemW1pWitness 2 U Set.univ),
      (∀ x ∈ Metric.cthickening R₀ (tsupport eta), U x = u x) ∧
      (∀ x ∈ Metric.cthickening R₀ (tsupport eta), ∀ i : Fin d,
        hU.weakGrad x i = hu.weakGrad x i) ∧
      ∀ {h : ℝ}, |h| ≤ R₀ →
        B.lam * ∫ x, eta x ^ 2 * ∑ i : Fin d,
            diffQuot k h (fun y => hU.weakGrad y i) x ^ 2
          ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
            2 * translate k h (fun y : E => B.a y i j) x * eta x *
              (fderiv ℝ eta x) (EuclideanSpace.single j 1) *
              diffQuot k h (fun y => hU.weakGrad y i) x * diffQuot k h U x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
            diffQuot k h (fun y : E => B.a y i j) x * eta x ^ 2 *
              hU.weakGrad x i * diffQuot k h (fun y => hU.weakGrad y j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
            2 * diffQuot k h (fun y : E => B.a y i j) x * eta x *
              (fderiv ℝ eta x) (EuclideanSpace.single j 1) *
              hU.weakGrad x i * diffQuot k h U x
            ∂(volume : Measure E)| +
        |rho⁻¹ * ∫ x in Omega,
            f x * nirenbergTestFunction k h eta u x ∂(volume : Measure E)| := by
  obtain ⟨U, hU, _, _, hU_eq, hgrad_eq⟩ :=
    hu.exists_compactly_supported_extension (by norm_num) hOmega
      heta_cpt.isCompact.cthickening hK_Omega
  have hU_eq' : ∀ x ∈ Metric.cthickening R₀ (tsupport eta), U x = u x :=
    fun _ hx => hU_eq hx
  have hgrad_eq' : ∀ x ∈ Metric.cthickening R₀ (tsupport eta), ∀ i : Fin d,
      hU.weakGrad x i = hu.weakGrad x i :=
    fun _ hx i => congrArg (fun z : E => z i) (hgrad_eq hx)
  refine ⟨U, hU, hU_eq', hgrad_eq', ?_⟩
  intro h hh_le
  have hroom : Metric.cthickening |h| (tsupport eta) ⊆
      Metric.cthickening R₀ (tsupport eta) := Metric.cthickening_mono hh_le _
  have hfour := nirenberg_substitution_identity_of_eqOn hu hU
    heta_cpt.isCompact.cthickening hK_Omega hU_eq' hgrad_eq' B hrho hcoeff
    heta heta_cpt k h hroom
  have hlocal := integral_sum_mul_diffQuot_eq_integral_mul_nirenbergTestFunction
    hOmega hu hweak heta heta_cpt k h (hroom.trans hK_Omega)
  rw [hlocal] at hfour
  have hg_l2 : ∀ i : Fin d, MemLp (fun x => hU.weakGrad x i) 2 volume := by
    intro i
    simpa only [Measure.restrict_univ] using hU.weakGrad_component_memLp i
  have hprincipal := principal_term_ge_lambda_norm_sq_nonsmooth B hg_l2 heta heta_cpt
    (Ω' := Set.univ) (Set.subset_univ _) (R₀ := R₀)
    (fun {_} _ => Set.subset_univ _) k hh_le
  linarith [neg_le_abs (∑ i : Fin d, ∑ j : Fin d, ∫ x,
            2 * translate k h (fun y : E => B.a y i j) x * eta x *
              (fderiv ℝ eta x) (EuclideanSpace.single j 1) *
              diffQuot k h (fun y => hU.weakGrad y i) x * diffQuot k h U x
            ∂(volume : Measure E)),
    neg_le_abs (∑ i : Fin d, ∑ j : Fin d, ∫ x,
            diffQuot k h (fun y : E => B.a y i j) x * eta x ^ 2 *
              hU.weakGrad x i * diffQuot k h (fun y => hU.weakGrad y j) x
            ∂(volume : Measure E)),
    neg_le_abs (∑ i : Fin d, ∑ j : Fin d, ∫ x,
            2 * diffQuot k h (fun y : E => B.a y i j) x * eta x *
              (fderiv ℝ eta x) (EuclideanSpace.single j 1) *
              hU.weakGrad x i * diffQuot k h U x
            ∂(volume : Measure E)),
    neg_le_abs (rho⁻¹ * ∫ x in Omega,
            f x * nirenbergTestFunction k h eta u x ∂(volume : Measure E))]

theorem IsSolution.exists_extension_nirenberg_master_inequality
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : EllipticCoeff d Omega} {u : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hsol : IsSolution A u)
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    {eta : E → ℝ} (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (heta_cpt : HasCompactSupport eta)
    {R₀ : ℝ}
    (hK_Omega : Metric.cthickening R₀ (tsupport eta) ⊆ Omega)
    (hcoeff : ∀ x ∈ Metric.cthickening R₀ (tsupport eta),
      ∀ i j : Fin d, A.a x i j = rho * B.a x i j)
    (k : Fin d) :
    ∃ (U : E → ℝ) (hU : MemW1pWitness 2 U Set.univ),
      (∀ x ∈ Metric.cthickening R₀ (tsupport eta), U x = u x) ∧
      (∀ x ∈ Metric.cthickening R₀ (tsupport eta), ∀ i : Fin d,
        hU.weakGrad x i = hu.weakGrad x i) ∧
      ∀ {h : ℝ}, |h| ≤ R₀ →
        B.lam * ∫ x, eta x ^ 2 * ∑ i : Fin d,
            diffQuot k h (fun y => hU.weakGrad y i) x ^ 2
          ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
            2 * translate k h (fun y : E => B.a y i j) x * eta x *
              (fderiv ℝ eta x) (EuclideanSpace.single j 1) *
              diffQuot k h (fun y => hU.weakGrad y i) x * diffQuot k h U x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
            diffQuot k h (fun y : E => B.a y i j) x * eta x ^ 2 *
              hU.weakGrad x i * diffQuot k h (fun y => hU.weakGrad y j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
            2 * diffQuot k h (fun y : E => B.a y i j) x * eta x *
              (fderiv ℝ eta x) (EuclideanSpace.single j 1) *
              hU.weakGrad x i * diffQuot k h U x
            ∂(volume : Measure E)| := by
  simpa using DeGiorgi.exists_extension_nirenberg_master_inequality (f := fun _ => 0)
    hOmega hu (fun _ hv0 hv => by
      simpa using hsol.bilinFormOfCoeff_eq_zero hOmega hu hv0 hv)
    B hrho heta heta_cpt hK_Omega hcoeff k

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/MasterInequality/WeakSolution.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/DifferenceQuotient.lean ======
section


noncomputable section

open MeasureTheory Set
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open scoped ENNReal BigOperators

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem nirenbergTestFunction_eq_of_eqOn
    {K : Set E} {eta u U : E → ℝ}
    (hU_eq : ∀ x ∈ K, U x = u x)
    (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    (hroom : Metric.cthickening |h| (tsupport eta) ⊆ K) :
    nirenbergTestFunction k h eta U = nirenbergTestFunction k h eta u := by
  unfold nirenbergTestFunction
  apply congrArg (diffQuot k (-h))
  funext x
  by_cases hx : x ∈ tsupport eta
  · have hxK : x ∈ K :=
      hroom ((Metric.self_subset_cthickening (tsupport eta)) hx)
    have hx_shiftK : x + h • EuclideanSpace.single k 1 ∈ K := by
      apply hroom
      refine Metric.mem_cthickening_of_dist_le _ x |h| (tsupport eta) hx ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      simp
    rw [diffQuot_apply_of_ne (d := d) k hh,
      diffQuot_apply_of_ne (d := d) k hh,
      hU_eq x hxK, hU_eq _ hx_shiftK]
  · have hetax : eta x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hetax]

omit [NeZero d] in
private theorem subset_tsupport_of_eq_one
    {V : Set E} {eta : E → ℝ}
    (heta_one : ∀ x ∈ V, eta x = 1) :
    V ⊆ tsupport eta := by
  intro x hx
  apply subset_tsupport eta
  intro hzero
  have hone := heta_one x hx
  rw [hzero] at hone
  norm_num at hone

omit [NeZero d] in
private theorem diffQuot_eqOn_of_cthickening_eqOn
    {eta : E → ℝ} {R₀ h : ℝ} (hh : h ≠ 0) (hh_le : |h| ≤ R₀)
    {V : Set E} (hV_tsupp : V ⊆ tsupport eta)
    {g G : E → ℝ}
    (hgrad_eq : ∀ x ∈ Metric.cthickening R₀ (tsupport eta), G x = g x)
    (k : Fin d) :
    ∀ x ∈ V, diffQuot k h G x = diffQuot k h g x := by
  intro x hxV
  have hx_tsupp : x ∈ tsupport eta := hV_tsupp hxV
  have hxK : x ∈ Metric.cthickening R₀ (tsupport eta) :=
    (Metric.self_subset_cthickening (tsupport eta)) hx_tsupp
  have hx_shiftK : x + h • EuclideanSpace.single k 1 ∈
      Metric.cthickening R₀ (tsupport eta) := by
    refine Metric.mem_cthickening_of_dist_le _ x R₀ (tsupport eta) hx_tsupp ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    simpa using hh_le
  rw [diffQuot_apply_of_ne (d := d) k hh,
    diffQuot_apply_of_ne (d := d) k hh,
    hgrad_eq _ hx_shiftK, hgrad_eq x hxK]

theorem exists_eLpNorm_diffQuot_weakGrad_le
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : DeGiorgi.EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Omega)
    (hf : MemLp f 2 ((volume : Measure E).restrict Omega))
    (hweak : ∀ v, DeGiorgi.MemH01 v Omega →
      ∀ hv : DeGiorgi.MemW1pWitness 2 v Omega,
        DeGiorgi.bilinFormOfCoeff A hu hv =
          ∫ x in Omega, f x * v x ∂(volume : Measure E))
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    {eta : E → ℝ} (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (heta_cpt : HasCompactSupport eta)
    (heta_range : Set.range eta ⊆ Set.Icc (0 : ℝ) 1)
    {R₀ : ℝ}
    (hK_Omega : Metric.cthickening R₀ (tsupport eta) ⊆ Omega)
    (hcoeff : ∀ x ∈ Metric.cthickening R₀ (tsupport eta),
      ∀ i j : Fin d, A.a x i j = rho * B.a x i j)
    {V : Set E} (hV_meas : MeasurableSet V)
    (heta_one : ∀ x ∈ V, eta x = 1)
    (i k : Fin d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, |h| ≤ R₀ →
      eLpNorm (diffQuot k h (fun x => hu.weakGrad x i)) 2
        ((volume : Measure E).restrict V) ≤ ENNReal.ofReal M := by
  classical
  by_cases hR₀ : 0 < R₀
  swap
  · refine ⟨0, le_rfl, ?_⟩
    intro h hh
    have hz : h = 0 := abs_nonpos_iff.mp (hh.trans (le_of_not_gt hR₀))
    simp [hz]
  obtain ⟨N, hderiv⟩ := (heta.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (heta_cpt.fderiv (𝕜 := ℝ))
  have hN : 0 ≤ N :=
    (norm_nonneg (fderiv ℝ eta (0 : E))).trans (hderiv 0)
  obtain ⟨U, hU, hU_eq, hgrad_eq, hmaster⟩ :=
    exists_extension_nirenberg_master_inequality hOmega hu hweak B hrho heta heta_cpt
      hK_Omega hcoeff k
  let g : Fin d → E → ℝ := fun j x => hU.weakGrad x j
  have hU_l2 : MemLp U 2 (volume : Measure E) := by
    simpa only [Measure.restrict_univ] using hU.memLp
  have hg_l2 : ∀ j : Fin d, MemLp (g j) 2 (volume : Measure E) := by
    intro j
    simpa only [g, Measure.restrict_univ] using hU.weakGrad_component_memLp j
  let fGlobal : E → ℝ := Omega.indicator (fun x => rho⁻¹ * f x)
  have hfGlobal : MemLp fGlobal 2 (volume : Measure E) := by
    change MemLp (Omega.indicator (fun x => rho⁻¹ * f x)) 2 (volume : Measure E)
    rw [MeasureTheory.memLp_indicator_iff_restrict hOmega.measurableSet.nullMeasurableSet]
    simpa only [smul_eq_mul] using hf.const_mul (rho⁻¹)
  have hfGlobal_loc : ∀ {W : Set E}, IsCompact (closure W) →
      MemLp fGlobal 2 ((volume : Measure E).restrict W) := by
    intro W _
    exact hfGlobal.restrict W
  let Omega' : Set E := Metric.thickening (R₀ + 1) (tsupport eta)
  have hOmega'_open : IsOpen Omega' := Metric.isOpen_thickening
  have hOmega'_compact : IsCompact (closure Omega') := by
    have hsub : closure Omega' ⊆
        Metric.cthickening (R₀ + 1) (tsupport eta) :=
      Metric.closure_thickening_subset_cthickening _ _
    exact heta_cpt.cthickening.of_isClosed_subset isClosed_closure hsub
  have hroom_Omega' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport eta) ⊆ Omega' := by
    intro h hh_le
    exact Metric.cthickening_subset_thickening' (by linarith) (by linarith) _
  have hFK : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport eta, (diffQuot k h U x) ^ 2
          ∂(volume : Measure E) ≤
        ∫ x in Omega', ∑ j : Fin d, (g j x) ^ 2
          ∂(volume : Measure E) := by
    intro h hh hh_le
    have htsupp_compact : IsCompact (closure (tsupport eta)) := by
      simpa only [(isClosed_tsupport eta).closure_eq] using heta_cpt.isCompact
    have hthick : Metric.cthickening R₀ (closure (tsupport eta)) ⊆ Omega' := by
      simpa only [(isClosed_tsupport eta).closure_eq] using
        (Metric.cthickening_subset_thickening' (by linarith : 0 < R₀ + 1)
          (by linarith : R₀ < R₀ + 1) (tsupport eta))
    have hsingle :=
      integral_sq_diffQuot_le_integral_sq_weakPartial_meas
        (d := d) hU_l2 (hg_l2 k) k (hU.isWeakGrad k)
        hOmega'_open.measurableSet (isClosed_tsupport eta).measurableSet
        htsupp_compact hR₀ hthick hh hh_le
    have hk_int : Integrable (fun x => (g k x) ^ 2)
        ((volume : Measure E).restrict Omega') :=
      ((hg_l2 k).mono_measure Measure.restrict_le_self).integrable_sq
    have hsum_int : Integrable (fun x => ∑ j : Fin d, (g j x) ^ 2)
        ((volume : Measure E).restrict Omega') :=
      integrable_finsetSum Finset.univ fun j _ =>
        ((hg_l2 j).mono_measure Measure.restrict_le_self).integrable_sq
    exact hsingle.trans (integral_mono hk_int hsum_int fun x =>
      Finset.single_le_sum (fun j _ => sq_nonneg (g j x)) (Finset.mem_univ k))
  have htest : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (nirenbergTestFunction k h eta U x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport eta, (diffQuot k h U x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, eta x ^ 2 * (diffQuot k h (g k) x) ^ 2
          ∂(volume : Measure E) := by
    intro h _ _
    refine integral_sq_nirenbergTestFunction_le hU_l2 (hg_l2 k) k (hU.isWeakGrad k)
      heta heta_cpt (fun x => ?_) (fun x => ?_) h
    · have hx := heta_range (Set.mem_range_self x)
      exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    · have hpartial := (fderiv ℝ eta x).le_opNorm (EuclideanSpace.single k 1)
      simpa [Real.norm_eq_abs] using hpartial.trans
        (mul_le_mul_of_nonneg_right (hderiv x) (norm_nonneg _))
  have hsource_eq {h : ℝ} (hh : h ≠ 0) (hh_le : |h| ≤ R₀) :
      ∫ x in (Set.univ : Set E),
          fGlobal x * nirenbergTestFunction k h eta U x
            ∂(volume : Measure E) =
        rho⁻¹ * ∫ x in Omega,
          f x * nirenbergTestFunction k h eta u x
            ∂(volume : Measure E) := by
    have hroom : Metric.cthickening |h| (tsupport eta) ⊆
        Metric.cthickening R₀ (tsupport eta) :=
      Metric.cthickening_mono hh_le _
    have htest_eq : nirenbergTestFunction k h eta U =
        nirenbergTestFunction k h eta u :=
      nirenbergTestFunction_eq_of_eqOn (d := d) hU_eq k hh hroom
    rw [setIntegral_univ]
    calc
      _ = ∫ x, Omega.indicator (fun y =>
          rho⁻¹ * (f y * nirenbergTestFunction k h eta u y)) x
            ∂(volume : Measure E) := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ Omega
        · rw [congrFun htest_eq x]
          simp only [fGlobal, Set.indicator_of_mem hx]
          ring
        · simp only [fGlobal, Set.indicator_of_notMem hx, zero_mul]
      _ = ∫ x in Omega,
          rho⁻¹ * (f x * nirenbergTestFunction k h eta u x)
            ∂(volume : Measure E) :=
        MeasureTheory.integral_indicator hOmega.measurableSet
      _ = _ := integral_const_mul _ _
  let C : ℝ := nirenbergMasterYoungConstant (d := d) B N hOmega'_compact k
  let energy : ℝ :=
    (∫ x in Omega', ∑ j : Fin d, (g j x) ^ 2 ∂(volume : Measure E)) +
      ∫ x in Omega', U x ^ 2 ∂(volume : Measure E) +
      ∫ x in Omega', fGlobal x ^ 2 ∂(volume : Measure E)
  let S : ℝ := C * energy / (B.lam / 2)
  have hlam_half : 0 < B.lam / 2 := half_pos B.ellipticity_pos
  refine ⟨Real.sqrt S, Real.sqrt_nonneg S, ?_⟩
  intro h hh_le
  by_cases hh : h = 0
  · simp [hh]
  have hquant_h :=
    nirenberg_diffQuot_g_localL2_bound_quantitative
      (d := d) (Ω := Set.univ) (u := U) (f := fGlobal) (g := g)
      B hU_l2 hfGlobal_loc hg_l2
      heta heta_cpt heta_range hN hderiv hOmega'_open (subset_univ _)
      hOmega'_compact hroom_Omega'
      heta_one hV_meas k
      hFK htest (fun {h} hh hh_le => by
        rw [hsource_eq hh hh_le]
        exact (hmaster hh_le).trans (le_add_of_nonneg_right (abs_nonneg _))) hh hh_le
  have hsum_le :
      ∫ x in V, ∑ j : Fin d, (diffQuot k h (g j) x) ^ 2
          ∂(volume : Measure E) ≤ S := by
    apply (le_div_iff₀ hlam_half).2
    calc
      (∫ x in V, ∑ j : Fin d, (diffQuot k h (g j) x) ^ 2
          ∂(volume : Measure E)) * (B.lam / 2) =
          (B.lam / 2) * ∫ x in V,
            ∑ j : Fin d, (diffQuot k h (g j) x) ^ 2
              ∂(volume : Measure E) := mul_comm _ _
      _ ≤ C * energy := by
        simpa [C, energy] using hquant_h
  have hU_bound : eLpNorm (diffQuot k h (g i)) 2 (volume.restrict V) ≤
      ENNReal.ofReal (Real.sqrt S) :=
    DifferentialGeometry.Analysis.Integration.eLpNorm_two_le_of_integral_sum_norm_sq_le
      (s := Finset.univ) (fun j _ => (memLp_diffQuot k h (hg_l2 j)).restrict V)
      (Finset.mem_univ i) (by simpa only [Real.norm_eq_abs, sq_abs] using hsum_le)
  have hV_tsupp : V ⊆ tsupport eta :=
    subset_tsupport_of_eq_one heta_one
  have hdq_eq : diffQuot k h (g i) =ᵐ[(volume : Measure E).restrict V]
      diffQuot k h (fun x => hu.weakGrad x i) := by
    filter_upwards [ae_restrict_mem hV_meas] with x hx
    exact diffQuot_eqOn_of_cthickening_eqOn (d := d) hh hh_le hV_tsupp
      (fun y hy => hgrad_eq y hy i) k x hx
  rw [← eLpNorm_congr_ae hdq_eq]
  exact hU_bound

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/DifferenceQuotient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/SecondOrder.lean ======
section


noncomputable section

open MeasureTheory Set
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_memLp_hasWeakPartialDeriv_weakGrad
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : DeGiorgi.EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Omega)
    (hf : MemLp f 2 ((volume : Measure E).restrict Omega))
    (hweak : ∀ v, DeGiorgi.MemH01 v Omega →
      ∀ hv : DeGiorgi.MemW1pWitness 2 v Omega,
        DeGiorgi.bilinFormOfCoeff A hu hv =
          ∫ x in Omega, f x * v x ∂(volume : Measure E))
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    {eta : E → ℝ} (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (heta_cpt : HasCompactSupport eta)
    (heta_range : Set.range eta ⊆ Set.Icc (0 : ℝ) 1)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hK_Omega : Metric.cthickening R₀ (tsupport eta) ⊆ Omega)
    (hcoeff : ∀ x ∈ Metric.cthickening R₀ (tsupport eta),
      ∀ i j : Fin d, A.a x i j = rho * B.a x i j)
    {V : Set E} (hV_open : IsOpen V)
    (heta_one : ∀ x ∈ V, eta x = 1)
    (i k : Fin d) :
    ∃ G : E → ℝ,
      MemLp G 2 ((volume : Measure E).restrict V) ∧
      DeGiorgi.HasWeakPartialDeriv (d := d) k G
        (fun x => hu.weakGrad x i) V := by
  obtain ⟨M, hM, hbound⟩ := exists_eLpNorm_diffQuot_weakGrad_le hOmega hu hf hweak B hrho
    heta heta_cpt heta_range hK_Omega hcoeff hV_open.measurableSet heta_one i k
  have hV_tsupp : closure V ⊆ tsupport eta := by
    apply closure_minimal _ (isClosed_tsupport eta)
    intro x hx
    apply subset_tsupport eta
    change eta x ≠ 0
    rw [heta_one x hx]
    exact one_ne_zero
  have hV_compact : IsCompact (closure V) :=
    heta_cpt.isCompact.of_isClosed_subset isClosed_closure hV_tsupp
  have hroom : Metric.cthickening R₀ (closure V) ⊆ Omega :=
    (Metric.cthickening_subset_of_subset R₀ hV_tsupp).trans hK_Omega
  obtain ⟨G, hG_l2, hG_weak, _hG_norm⟩ :=
    hasWeakPartialDeriv_of_diffQuot_uniform_bound_local
      (d := d) hOmega hV_open hV_compact hR₀ hroom
      (hu.weakGrad_component_memLp i) k hM
      (fun h _ hle => hbound h hle)
  exact ⟨G, hG_l2, hG_weak⟩

theorem memWkp_two_of_bilinFormOfCoeff_eq_integral_of_cutoff
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : DeGiorgi.EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Omega)
    (hf : MemLp f 2 ((volume : Measure E).restrict Omega))
    (hweak : ∀ v, DeGiorgi.MemH01 v Omega →
      ∀ hv : DeGiorgi.MemW1pWitness 2 v Omega,
        DeGiorgi.bilinFormOfCoeff A hu hv =
          ∫ x in Omega, f x * v x ∂(volume : Measure E))
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    {eta : E → ℝ} (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (heta_cpt : HasCompactSupport eta)
    (heta_range : Set.range eta ⊆ Set.Icc (0 : ℝ) 1)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hK_Omega : Metric.cthickening R₀ (tsupport eta) ⊆ Omega)
    (hcoeff : ∀ x ∈ Metric.cthickening R₀ (tsupport eta),
      ∀ i j : Fin d, A.a x i j = rho * B.a x i j)
    {V : Set E} (hV_open : IsOpen V)
    (heta_one : ∀ x ∈ V, eta x = 1) :
    MemWkp (d := d) 2 2 u V := by
  have hV_tsupp : closure V ⊆ tsupport eta := by
    apply closure_minimal _ (isClosed_tsupport eta)
    intro x hx
    apply subset_tsupport eta
    change eta x ≠ 0
    rw [heta_one x hx]
    exact one_ne_zero
  have htsupp_K : tsupport eta ⊆ Metric.cthickening R₀ (tsupport eta) :=
    Metric.self_subset_cthickening (tsupport eta)
  have hV_Omega : V ⊆ Omega :=
    ((subset_closure.trans hV_tsupp).trans htsupp_K).trans hK_Omega
  let huV : DeGiorgi.MemW1pWitness 2 u V := hu.restrict hV_open hV_Omega
  apply MemWkp.of_weakGrad_memWkp (k := 1) (by norm_num) hV_open huV
  intro i
  apply MemWkp.one_iff_memW1p.mpr
  refine ⟨huV.weakGrad_component_memLp i, ?_⟩
  intro k
  obtain ⟨G, hG_l2, hG_weak⟩ :=
    exists_memLp_hasWeakPartialDeriv_weakGrad (d := d) hOmega hu hf hweak B hrho heta heta_cpt heta_range
      hR₀ hK_Omega hcoeff hV_open heta_one i k
  refine ⟨G, hG_l2, ?_⟩
  simpa only [huV, DeGiorgi.MemW1pWitness.restrict] using hG_weak

theorem memWkp_two_of_bilinFormOfCoeff_eq_integral
    {Omega V : Set E} (hOmega : IsOpen Omega)
    (hV : IsOpen V) (hV_cpt : IsCompact (closure V))
    (hV_sub : closure V ⊆ Omega)
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hf : MemLp f 2 ((volume : Measure E).restrict Omega))
    (hweak : ∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, f x * v x ∂(volume : Measure E))
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * B.a x i j) :
    MemWkp 2 2 u V := by
  obtain ⟨eta, heta, heta_cpt, heta_one, heta_sub, heta_range⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact hV_cpt hOmega hV_sub
  obtain ⟨R₀, hR₀, hroom⟩ :=
    heta_cpt.isCompact.exists_cthickening_subset_open hOmega heta_sub
  exact memWkp_two_of_bilinFormOfCoeff_eq_integral_of_cutoff hOmega hu hf hweak
    B hrho heta heta_cpt heta_range hR₀ hroom (fun x hx => hcoeff x (hroom hx))
    hV (fun x hx => heta_one.self_of_nhdsSet (subset_closure hx))

theorem IsSolution.memWkp_two_of_cutoff
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : EllipticCoeff d Omega} {u : E → ℝ} (hsol : IsSolution A u)
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    {eta : E → ℝ} (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (heta_cpt : HasCompactSupport eta)
    (heta_range : Set.range eta ⊆ Set.Icc (0 : ℝ) 1)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hK_Omega : Metric.cthickening R₀ (tsupport eta) ⊆ Omega)
    (hcoeff : ∀ x ∈ Metric.cthickening R₀ (tsupport eta),
      ∀ i j : Fin d, A.a x i j = rho * B.a x i j)
    {V : Set E} (hV : IsOpen V) (heta_one : ∀ x ∈ V, eta x = 1) :
    MemWkp 2 2 u V := by
  let hu := MemW1p.someWitness hsol.1.1
  apply memWkp_two_of_bilinFormOfCoeff_eq_integral_of_cutoff (f := fun _ => 0)
    hOmega hu (by simp) (fun v hv0 hv => ?_) B hrho heta heta_cpt heta_range
    hR₀ hK_Omega hcoeff hV heta_one
  simpa using hsol.bilinFormOfCoeff_eq_zero hOmega hu hv0 hv

theorem IsSolution.memWkp_two
    {Omega V : Set E} (hOmega : IsOpen Omega)
    (hV : IsOpen V) (hV_cpt : IsCompact (closure V))
    (hV_sub : closure V ⊆ Omega)
    {A : EllipticCoeff d Omega} {u : E → ℝ} (hsol : IsSolution A u)
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * B.a x i j) :
    MemWkp 2 2 u V := by
  let hu := MemW1p.someWitness hsol.1.1
  apply memWkp_two_of_bilinFormOfCoeff_eq_integral (f := fun _ => 0)
    hOmega hV hV_cpt hV_sub hu (by simp) (fun v hv0 hv => ?_) B hrho hcoeff
  simpa using hsol.bilinFormOfCoeff_eq_zero hOmega hu hv0 hv

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/SecondOrder.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/HigherOrder.lean ======
section


noncomputable section

open MeasureTheory Set
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem memWkp_add_two_of_bilinFormOfCoeff_eq_integral
    (m : ℕ) {Omega V : Set E} (hOmega : IsOpen Omega)
    (hV_open : IsOpen V) (hV_compact : IsCompact (closure V))
    (hV_Omega : closure V ⊆ Omega)
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hf : MemWkp (d := d) m 2 f Omega)
    (hweak : ∀ v, MemH01 v Omega →
      ∀ hv : MemW1pWitness 2 v Omega,
        bilinFormOfCoeff A hu hv =
          ∫ x in Omega, f x * v x ∂(volume : Measure E))
    (B : SmoothEllipticBilinearForm d Set.univ)
    {rho : ℝ} (hrho : rho ≠ 0)
    (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d,
      A.a x i j = rho * B.a x i j) :
    MemWkp (d := d) (m + 2) 2 u V := by
  classical
  induction m generalizing Omega V A u f with
  | zero =>
      apply memWkp_two_of_bilinFormOfCoeff_eq_integral (d := d)
        hOmega hV_open hV_compact hV_Omega
        hu hf.memLp hweak B hrho hcoeff
  | succ m ih =>
      obtain ⟨U, hU_open, hV_U, hU_Omega, hU_compact⟩ :=
        exists_open_between_and_isCompact_closure hV_compact hOmega hV_Omega
      have hU_sub : U ⊆ Omega := subset_closure.trans hU_Omega
      have hV_sub_U : V ⊆ U := subset_closure.trans hV_U
      have hV_sub_Omega : V ⊆ Omega := hV_sub_U.trans hU_sub
      have huU_high : MemWkp (d := d) (m + 2) 2 u U :=
        ih (Omega := Omega) (V := U) (A := A) (u := u) (f := f)
          hOmega hU_open hU_compact hU_Omega hu hf.le_succ hweak hcoeff
      let AU : EllipticCoeff d U := A.restrict hU_sub
      let huU : MemW1pWitness 2 u U := hu.restrict hU_open hU_sub
      have hweakU : ∀ v, MemH01 v U →
          ∀ hv : MemW1pWitness 2 v U,
            bilinFormOfCoeff AU huU hv =
              ∫ x in U, f x * v x ∂(volume : Measure E) := by
        intro v hv0 hv
        simpa only [AU, huU] using
          bilinFormOfCoeff_restrict_eq_integral (d := d)
            hOmega hU_open hU_sub hu hweak hv0 hv
      have hcoeffU : ∀ x ∈ U, ∀ i j : Fin d,
          AU.a x i j = rho * B.a x i j := by
        intro x hx i j
        simpa only [AU, EllipticCoeff.restrict_a] using
          hcoeff x (hU_sub hx) i j
      have hfU : MemWkp (d := d) (m + 1) 2 f U :=
        hf.mono_set (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          hU_open hU_sub
      have hfU1 : MemWkp (d := d) 1 2 f U :=
        hfU.le_of_le (by omega)
      have huU2 : MemWkp (d := d) 2 2 u U :=
        huU_high.le_of_le (by omega)
      rw [show m.succ + 2 = (m + 2) + 1 by omega, MemWkp_succ]
      refine ⟨(hu.restrict hV_open hV_sub_Omega).memW1p, ?_⟩
      intro l
      have hduU1 : MemW1p 2
          (chosenWeakPartialOrZero 2 l u U) U :=
        (huU_high.chosenWeakPartial_mem l).memW1p
      let hw : MemW1pWitness 2
          (chosenWeakPartialOrZero 2 l u U) U := hduU1.someWitness
      let q : E → ℝ := fun x =>
        chosenWeakPartialOrZero 2 l f U x +
          rho * coefficientDerivativeSource 2 B.a u U l x
      have hdf : MemWkp (d := d) m 2
          (chosenWeakPartialOrZero 2 l f U) U :=
        hfU.chosenWeakPartial_mem l
      have hcoeff_source : MemWkp (d := d) m 2
          (coefficientDerivativeSource 2 B.a u U l) U :=
        memWkp_coefficientDerivativeSource m (by norm_num) hU_open hU_compact B.smooth_a huU_high l
      have hq : MemWkp (d := d) m 2 q U := by
        simpa only [q] using MemWkp.add (d := d)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2) hU_open hdf
          (hcoeff_source.const_smul (by norm_num : (1 : ℝ≥0∞) ≤ 2)
            hU_open rho)
      have hdu_weak : ∀ v, MemH01 v U →
          ∀ hv : MemW1pWitness 2 v U,
            bilinFormOfCoeff AU hw hv =
              ∫ x in U, q x * v x ∂(volume : Measure E) := by
        intro v hv0 hv
        simpa only [q] using bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral
          (d := d) (A := AU) (u := u) (f := f)
          hU_open hU_compact huU hweakU hfU1.memW1p B.smooth_a hcoeffU huU2
          l hw v hv0 hv
      have hdu_high : MemWkp (d := d) (m + 2) 2
          (chosenWeakPartialOrZero 2 l u U) V :=
        ih (Omega := U) (V := V) (A := AU)
          (u := chosenWeakPartialOrZero 2 l u U) (f := q)
          hU_open hV_open hV_compact hV_U hw hq hdu_weak hcoeffU
      have hmono := chosenWeakPartialOrZero_mono_set_ae (d := d)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) hV_open hV_sub_U huU.memW1p l
      exact (MemWkp_congr_ae (d := d)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) hV_open hmono).mp hdu_high


theorem IsSolution.memWkp
    (k : ℕ) {Omega V : Set E} (hOmega : IsOpen Omega)
    (hV : IsOpen V) (hcompact : IsCompact (closure V)) (hsub : closure V ⊆ Omega)
    {A : EllipticCoeff d Omega} {u : E → ℝ} (hsol : IsSolution A u)
    (B : SmoothEllipticBilinearForm d Set.univ) {rho : ℝ} (hrho : rho ≠ 0)
    (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * B.a x i j) :
    MemWkp k 2 u V := by
  let hu := MemW1p.someWitness hsol.1.1
  have hweak : ∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, (0 : ℝ) * v x := by
    intro v hv0 hv
    simpa only [zero_mul, integral_zero] using hsol.bilinFormOfCoeff_eq_zero hOmega hu hv0 hv
  exact (memWkp_add_two_of_bilinFormOfCoeff_eq_integral k hOmega hV hcompact hsub
    hu (MemWkp_zero_fun (by norm_num) hOmega) hweak B hrho hcoeff).le_of_le (by omega)

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/HigherOrder.lean ======
