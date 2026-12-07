-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/Euclidean/Duhamel/Laplacian.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Measurability.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Estimate.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/GradientEstimate.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatSemigroup/Schauder.lean, DifferentialGeometry/Analysis/Schauder/Holder/DerivativeLimit.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/WeakLaplacianRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Submission.DG.Analysis.Parabolic.Euclidean.Duhamel.Frozen
import Submission.DG.Analysis.Parabolic.Euclidean.HeatPotential.TimeRealization
import Submission.DG.Analysis.Schauder.Holder.Basic
import Submission.DG.Analysis.Schauder.Holder.Localization
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.Cauchy
import Submission.DG.Analysis.Schauder.Holder.Interpolation
import Mathlib.Topology.UniformSpace.HeineCantor
import Submission.DG.Analysis.Integration.Convolution.Laplacian
import Submission.DG.Analysis.Integration.Convolution.Approximation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/Duhamel/Laplacian.lean ======
section


noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [MeasurableSpace V] [BorelSpace V] [CompleteSpace F] in
theorem coreLap_eq_laplacian
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[ℝ] F))
    (d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V, HasFDerivAt (du : V → V →L[ℝ] F) (d2u x) x)
    (x : V) : coreLap d2u x = Laplacian.laplacian (u : V → F) x := by
  have he : fderiv ℝ (u : V → F) = (du : V → V →L[ℝ] F) :=
    funext fun y => (hu y).fderiv
  simp only [coreLap_apply, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, he, (hdu x).fderiv]

theorem eq_heatSup_sub_heatDuhamel [Nontrivial V]
    {t : ℝ} (ht : 0 < t)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[ℝ] F))
    (d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V, HasFDerivAt (du : V → V →L[ℝ] F) (d2u x) x) :
    (u : V → F) = (fun y => heatSup t u y) - heatDuhamel t (fun _ => coreLap d2u) := by
  have hulip : LipschitzWith ‖du‖₊ (u : V → F) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun y => (hu y).differentiableAt
    · intro y
      rw [(hu y).fderiv]
      exact_mod_cast du.norm_coe_le_norm y
  have huzero : HolderWith (2 * ‖u‖₊) 0 (u : V → F) :=
    holderWith_zero_of_norm_le u.norm_coe_le_norm
  have huhalf : HolderWith (max (2 * ‖u‖₊) ‖du‖₊) (1 / 2 : NNReal) (u : V → F) :=
    huzero.of_le_of_le hulip.holderWith (by positivity) (by norm_num)
  funext y
  rw [Pi.sub_apply, heatDuhamel_const_eq_integral_heatSup,
    heatSup_primitive ht u du d2u hu hdu huhalf y]
  abel

theorem eq_heatSup_sub_heatDuhamel_of_laplacian_eq
    [Nontrivial V]
    (u g : BoundedContinuousFunction V F) (hu : ContDiff ℝ 2 (u : V → F))
    (hcs : HasCompactSupport (u : V → F))
    (hΔ : ∀ x : V, Laplacian.laplacian (u : V → F) x = g x)
    {t : ℝ} (ht : 0 < t) (x : V) :
    u x = heatSup t u x - heatDuhamel t (fun _ => g) x := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ (u : V → F)) := hu.fderiv_right (by norm_num)
  let du : BoundedContinuousFunction V (V →L[ℝ] F) :=
    (⟨⟨fderiv ℝ (u : V → F), hdf.continuous⟩, hcs.fderiv ℝ⟩ :
      CompactlySupportedContinuousMap V (V →L[ℝ] F)).toBoundedContinuousFunction
  let d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F) :=
    (⟨⟨fderiv ℝ (fderiv ℝ (u : V → F)), hdf.continuous_fderiv (by norm_num)⟩,
      (hcs.fderiv ℝ).fderiv ℝ⟩ :
      CompactlySupportedContinuousMap V (V →L[ℝ] V →L[ℝ] F)).toBoundedContinuousFunction
  have hdu (y : V) : HasFDerivAt (u : V → F) (du y) y :=
    (hu.differentiable (by norm_num) y).hasFDerivAt
  have hd2u (y : V) : HasFDerivAt (du : V → V →L[ℝ] F) (d2u y) y :=
    (hdf.differentiable (by norm_num) y).hasFDerivAt
  have hcore : coreLap d2u = g := by
    apply BoundedContinuousFunction.ext
    intro y
    exact (coreLap_eq_laplacian u du d2u hdu hd2u y).trans (hΔ y)
  have hh := congrFun (eq_heatSup_sub_heatDuhamel ht u du d2u hdu hd2u) x
  simpa only [Pi.sub_apply, hcore] using hh

end DifferentialGeometry.Analysis.Parabolic.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/Duhamel/Laplacian.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Measurability.lean ======
section


noncomputable section

open MeasureTheory Real Set
open scoped Interval NNReal RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open DifferentialGeometry.Analysis.Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

omit [Nontrivial V] [CompleteSpace F] in
private theorem integral_time_aestronglyMeasurable_of_continuousOn
    {t : Real} {G : Real × V → F}
    (hG : ContinuousOn G (Ioo (0 : Real) t ×ˢ (Set.univ : Set V))) :
    AEStronglyMeasurable (fun s : Real => ∫ y : V, G (s, y))
      (volume.restrict (Ioc (0 : Real) t)) := by
  let A : Set (Real × V) := Ioo (0 : Real) t ×ˢ (Set.univ : Set V)
  have hGA : AEStronglyMeasurable G
      ((volume.prod (volume : Measure V)).restrict A) :=
    hG.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hind : AEStronglyMeasurable (A.indicator G)
      (volume.prod (volume : Measure V)) :=
    (aestronglyMeasurable_indicator_iff
      (measurableSet_Ioo.prod MeasurableSet.univ)).mpr hGA
  have hint := hind.integral_prod_right'
  have heq : (fun s : Real => ∫ y : V, A.indicator G (s, y)) =
      (Ioo (0 : Real) t).indicator (fun s : Real => ∫ y : V, G (s, y)) := by
    funext s
    by_cases hs : s ∈ Ioo (0 : Real) t
    · simp [A, hs]
    · simp [A, hs]
  rw [heq] at hint
  have hIoo : AEStronglyMeasurable (fun s : Real => ∫ y : V, G (s, y))
      (volume.restrict (Ioo (0 : Real) t)) :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mp hint
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hIoo

omit [Nontrivial V] [CompleteSpace F] in
theorem heatSup_timeSource_aestronglyMeasurable_of_continuousOn
    {t : Real} (ht : 0 ≤ t)
    (f : Real → BoundedContinuousFunction V F)
    (hsource : ContinuousOn (fun q : Real × V => f q.1 q.2)
      (Ioo (0 : Real) t ×ˢ (Set.univ : Set V)))
    (z : V) :
    AEStronglyMeasurable (fun s : Real => heatSup (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)) := by
  rw [uIoc_of_le ht]
  let A : Set (Real × V) := Ioo (0 : Real) t ×ˢ (Set.univ : Set V)
  let G : Real × V → F := fun q =>
    heatKernel (t - q.1) q.2 • f q.1 (z - q.2)
  apply integral_time_aestronglyMeasurable_of_continuousOn (G := G)
  rw [show Ioo (0 : Real) t ×ˢ (Set.univ : Set V) = A from rfl,
    continuousOn_iff_continuous_domRestrict]
  let phi : A → A := fun q => ⟨(q.1.1, z - q.1.2), q.2.1, Set.mem_univ _⟩
  have hphi : Continuous phi := by
    unfold phi
    fun_prop
  have hf : Continuous (fun q : A => f q.1.1 (z - q.1.2)) := by
    exact (continuousOn_iff_continuous_domRestrict.mp hsource).comp hphi
  have hr : Continuous (fun q : A => heatScale (t - q.1.1)) := by
    unfold heatScale
    fun_prop
  have hr0 : ∀ q : A, heatScale (t - q.1.1) ≠ 0 := by
    intro q
    exact (heatScale_pos (sub_pos.mpr q.2.1.2)).ne'
  have hrinv : Continuous (fun q : A => (heatScale (t - q.1.1))⁻¹) :=
    hr.inv₀ hr0
  have hbase : Continuous
      (fun q : A => baseHeat ((heatScale (t - q.1.1))⁻¹ • q.1.2)) := by
    unfold baseHeat baseHeatMass
    fun_prop
  unfold G heatKernel
  exact (((hr.pow _).inv₀ (fun q => pow_ne_zero _ (hr0 q))).mul hbase).smul hf

omit [Nontrivial V] [CompleteSpace F] in
theorem heatSup_timeSource_aestronglyMeasurable_of_parabolic_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha)
    {S t : Real} (ht : t ∈ Ioc (0 : Real) S)
    (f : Real → BoundedContinuousFunction V F)
    (hsource : HolderWith K alpha
      ((parabolicCylinder (Icc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (z : V) :
    AEStronglyMeasurable (fun s : Real => heatSup (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)) := by
  apply heatSup_timeSource_aestronglyMeasurable_of_continuousOn ht.1.le f ?_ z
  rw [continuousOn_iff_continuous_domRestrict]
  let A : Set (Real × V) := Ioo (0 : Real) t ×ˢ (Set.univ : Set V)
  let phi : A → parabolicCylinder (Icc (0 : Real) S) Set.univ := fun q =>
    ⟨parabolicPoint q.1.1 q.1.2,
      ⟨⟨q.2.1.1.le, q.2.1.2.le.trans ht.2⟩, Set.mem_univ _⟩⟩
  have hphi : Continuous phi := by
    unfold phi parabolicPoint
    fun_prop
  exact ((hsource.continuous halpha0).comp hphi).congr fun _ => rfl

omit [Nontrivial V] [CompleteSpace F] in
theorem heatSupGradient_timeSource_aestronglyMeasurable_of_continuousOn
    {t : Real} (ht : 0 ≤ t)
    (f : Real → BoundedContinuousFunction V F)
    (hsource : ContinuousOn (fun q : Real × V => f q.1 q.2)
      (Ioo (0 : Real) t ×ˢ (Set.univ : Set V)))
    (z : V) :
    AEStronglyMeasurable
      (fun s : Real => heatSupGradient (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)) := by
  rw [uIoc_of_le ht]
  let A : Set (Real × V) := Ioo (0 : Real) t ×ˢ (Set.univ : Set V)
  let G : Real × V → V →L[Real] F := fun q =>
    (heatD1Map (t - q.1) (z - q.2)).smulRight (f q.1 q.2)
  apply integral_time_aestronglyMeasurable_of_continuousOn (G := G)
  rw [show Ioo (0 : Real) t ×ˢ (Set.univ : Set V) = A from rfl,
    continuousOn_iff_continuous_domRestrict]
  have hf : Continuous (fun q : A => f q.1.1 q.1.2) :=
    continuousOn_iff_continuous_domRestrict.mp hsource
  have hr : Continuous (fun q : A => heatScale (t - q.1.1)) := by
    unfold heatScale
    fun_prop
  have hr0 : ∀ q : A, heatScale (t - q.1.1) ≠ 0 := by
    intro q
    exact (heatScale_pos (sub_pos.mpr q.2.1.2)).ne'
  have hrinv : Continuous (fun q : A => (heatScale (t - q.1.1))⁻¹) :=
    hr.inv₀ hr0
  have hcoef : Continuous (fun q : A =>
      ((heatScale (t - q.1.1)) ^ Module.finrank Real V)⁻¹ *
        (heatScale (t - q.1.1))⁻¹) :=
    ((hr.pow _).inv₀ (fun q => pow_ne_zero _ (hr0 q))).mul hrinv
  have hbase : Continuous (fun q : A =>
      baseD1Map ((heatScale (t - q.1.1))⁻¹ • (z - q.1.2))) := by
    unfold baseD1Map baseHeat baseHeatMass
    fun_prop
  have hmap : Continuous (fun q : A =>
      (((heatScale (t - q.1.1)) ^ Module.finrank Real V)⁻¹ *
        (heatScale (t - q.1.1))⁻¹) •
          baseD1Map ((heatScale (t - q.1.1))⁻¹ • (z - q.1.2))) :=
    hcoef.smul hbase
  unfold G heatD1Map
  exact (ContinuousLinearMap.smulRightL Real V F).continuous₂.comp₂ hmap hf

omit [Nontrivial V] [CompleteSpace F] in
theorem heatSupGradient_timeSource_aestronglyMeasurable_of_parabolic_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha)
    {S t : Real} (ht : t ∈ Ioc (0 : Real) S)
    (f : Real → BoundedContinuousFunction V F)
    (hsource : HolderWith K alpha
      ((parabolicCylinder (Icc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (z : V) :
    AEStronglyMeasurable
      (fun s : Real => heatSupGradient (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)) := by
  apply heatSupGradient_timeSource_aestronglyMeasurable_of_continuousOn ht.1.le f ?_ z
  rw [continuousOn_iff_continuous_domRestrict]
  let A : Set (Real × V) := Ioo (0 : Real) t ×ˢ (Set.univ : Set V)
  let phi : A → parabolicCylinder (Icc (0 : Real) S) Set.univ := fun q =>
    ⟨parabolicPoint q.1.1 q.1.2,
      ⟨⟨q.2.1.1.le, q.2.1.2.le.trans ht.2⟩, Set.mem_univ _⟩⟩
  have hphi : Continuous phi := by
    unfold phi parabolicPoint
    fun_prop
  exact ((hsource.continuous halpha0).comp hphi).congr fun _ => rfl

omit [Nontrivial V] [CompleteSpace F] in
theorem heatSupHessian_timeSource_aestronglyMeasurable_of_parabolic_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha)
    {S t : Real} (ht : t ∈ Ioc (0 : Real) S)
    (f : Real → BoundedContinuousFunction V F)
    (hsource : HolderWith K alpha
      ((parabolicCylinder (Icc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (z : V) :
    AEStronglyMeasurable
      (fun s : Real => heatSupHessian (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)) := by
  rw [uIoc_of_le ht.1.le]
  let A : Set (Real × V) := Ioo (0 : Real) t ×ˢ (Set.univ : Set V)
  let G : Real × V → V →L[Real] (V →L[Real] F) := fun q =>
    heatD2SmulRightMap (t - q.1) (z - q.2) (f q.1 q.2)
  apply integral_time_aestronglyMeasurable_of_continuousOn (G := G)
  rw [show Ioo (0 : Real) t ×ˢ (Set.univ : Set V) = A from rfl,
    continuousOn_iff_continuous_domRestrict]
  let phi : A → parabolicCylinder (Icc (0 : Real) S) Set.univ := fun q =>
    ⟨parabolicPoint q.1.1 q.1.2,
      ⟨⟨q.2.1.1.le, q.2.1.2.le.trans ht.2⟩, Set.mem_univ _⟩⟩
  have hphi : Continuous phi := by
    unfold phi parabolicPoint
    fun_prop
  have hf : Continuous (fun q : A => f q.1.1 q.1.2) := by
    exact ((hsource.continuous halpha0).comp hphi).congr fun _ => rfl
  have hr : Continuous (fun q : A => heatScale (t - q.1.1)) := by
    unfold heatScale
    fun_prop
  have hr0 : ∀ q : A, heatScale (t - q.1.1) ≠ 0 := by
    intro q
    exact (heatScale_pos (sub_pos.mpr q.2.1.2)).ne'
  have hrinv : Continuous (fun q : A => (heatScale (t - q.1.1))⁻¹) :=
    hr.inv₀ hr0
  have hcoef : Continuous (fun q : A =>
      ((heatScale (t - q.1.1)) ^ Module.finrank Real V)⁻¹ *
        (heatScale (t - q.1.1))⁻¹ *
          (heatScale (t - q.1.1))⁻¹) :=
    (((hr.pow _).inv₀ (fun q => pow_ne_zero _ (hr0 q))).mul hrinv).mul hrinv
  have hbase : Continuous (fun q : A =>
      baseD2CurriedMap
        ((heatScale (t - q.1.1))⁻¹ • (z - q.1.2))) := by
    let x : A → V := fun q =>
      (heatScale (t - q.1.1))⁻¹ • (z - q.1.2)
    have hx : Continuous x := by
      unfold x
      fun_prop
    have hd : Continuous (fun q : A => innerSL Real (x q)) :=
      (innerSL Real (E := V)).toContinuousLinearMap.continuous.comp hx
    have hb : Continuous (fun q : A => baseHeat (x q)) := by
      unfold baseHeat baseHeatMass
      fun_prop
    have hright : Continuous (fun q : A =>
        ((4 : Real)⁻¹ * baseHeat (x q)) • innerSL Real (x q)) := by
      fun_prop
    have hfirst : Continuous (fun q : A =>
        (innerSL Real (x q)).smulRight
          (((4 : Real)⁻¹ * baseHeat (x q)) • innerSL Real (x q))) :=
      (ContinuousLinearMap.smulRightL Real V (V →L[Real] Real)).continuous₂.comp₂
        hd hright
    have hsecond : Continuous (fun q : A =>
        ((2 : Real)⁻¹ * baseHeat (x q)) •
          (innerSL Real (E := V)).toContinuousLinearMap) := by
      fun_prop
    unfold baseD2CurriedMap
    exact hfirst.sub hsecond
  have hmap : Continuous (fun q : A =>
      (((heatScale (t - q.1.1)) ^ Module.finrank Real V)⁻¹ *
        (heatScale (t - q.1.1))⁻¹ *
          (heatScale (t - q.1.1))⁻¹) •
            baseD2CurriedMap
              ((heatScale (t - q.1.1))⁻¹ • (z - q.1.2))) :=
    hcoef.smul hbase
  have hleft : Continuous (fun q : A =>
      (ContinuousLinearMap.smulRightL Real V F).flip (f q.1.1 q.1.2)) :=
    (ContinuousLinearMap.smulRightL Real V F).flip.continuous.comp hf
  unfold G heatD2SmulRightMap heatD2CurriedMap
  exact (ContinuousLinearMap.compL Real V (V →L[Real] Real)
    (V →L[Real] F)).continuous₂.comp₂ hleft hmap

end DifferentialGeometry.Analysis.Parabolic.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Measurability.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Estimate.lean ======
section


noncomputable section

open MeasureTheory Real Set
open scoped Interval NNReal RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open DifferentialGeometry.Analysis.Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

def heatPotentialSchauderConst
    (alpha K B Csource : NNReal) (T : Real) : NNReal :=
  (heatPotentialC2HolderGaugeConst (V := V) alpha K B Csource
    (Real.toNNReal (T * (B : Real)))
    (Real.toNNReal (2 * (B : Real) * heatC1 V * Real.sqrt T)) T).toNNReal

def heatDuhamelConstSchauderConst
    (alpha K B : NNReal) (T : Real) : NNReal :=
  4 * heatPotentialSchauderConst (V := V) alpha K B K T

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem real_toNNReal_nnreal_mul (c : NNReal) (x : Real) :
    Real.toNNReal ((c : Real) * x) = c * Real.toNNReal x := by
  rw [Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe]

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelHolderConst_nnreal_mul
    (alpha : NNReal) (v w : V) (c K : NNReal) :
    d2DuhamelHolderConst alpha v w (c * K) =
      (c : Real) * d2DuhamelHolderConst alpha v w K := by
  simp [d2DuhamelHolderConst]
  ring

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelSpaceHolderConst_nnreal_mul
    (alpha : NNReal) (v w : V) (c K : NNReal) :
    d2DuhamelSpaceHolderConst alpha v w (c * K) =
      (c : Real) * d2DuhamelSpaceHolderConst alpha v w K := by
  simp [d2DuhamelSpaceHolderConst]
  ring

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelTimeHolderConst_nnreal_mul
    (alpha : NNReal) (v w : V) (c K : NNReal) :
    d2DuhamelTimeHolderConst alpha v w (c * K) =
      (c : Real) * d2DuhamelTimeHolderConst alpha v w K := by
  simp [d2DuhamelTimeHolderConst]
  ring

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelParabolicHolderConst_nnreal_mul
    (alpha : NNReal) (v w : V) (c K : NNReal) :
    d2DuhamelParabolicHolderConst alpha v w (c * K) =
      (c : Real) * d2DuhamelParabolicHolderConst alpha v w K := by
  rw [d2DuhamelParabolicHolderConst, d2DuhamelParabolicHolderConst,
    d2DuhamelSpaceHolderConst_nnreal_mul, d2DuhamelTimeHolderConst_nnreal_mul]
  ring

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelJetNormConst_nnreal_mul
    (alpha : NNReal) (c K : NNReal) (T : Real) :
    d2DuhamelJetNormConst (V := V) alpha (c * K) T =
      c * d2DuhamelJetNormConst (V := V) alpha K T := by
  rw [d2DuhamelJetNormConst, d2DuhamelJetNormConst, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro beta hbeta
  rw [d2DuhamelHolderConst_nnreal_mul]
  rw [show (c : Real) * d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) (beta 0))
      ((stdOrthonormalBasis Real V) (beta 1)) K *
        ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) =
      (c : Real) * (d2DuhamelHolderConst alpha
        ((stdOrthonormalBasis Real V) (beta 0))
        ((stdOrthonormalBasis Real V) (beta 1)) K *
          ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2))) by ring]
  exact real_toNNReal_nnreal_mul c _

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelJetHolderConst_nnreal_mul
    (alpha : NNReal) (c K : NNReal) :
    d2DuhamelJetHolderConst (V := V) alpha (c * K) =
      c * d2DuhamelJetHolderConst (V := V) alpha K := by
  rw [d2DuhamelJetHolderConst, d2DuhamelJetHolderConst, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro beta hbeta
  rw [d2DuhamelParabolicHolderConst_nnreal_mul,
    real_toNNReal_nnreal_mul]

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem lapDuhamelNormConst_nnreal_mul
    (alpha : NNReal) (c K : NNReal) (T : Real) :
    lapDuhamelNormConst (V := V) alpha (c * K) T =
      c * lapDuhamelNormConst (V := V) alpha K T := by
  rw [lapDuhamelNormConst, lapDuhamelNormConst, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [d2DuhamelHolderConst_nnreal_mul]
  rw [show (c : Real) * d2DuhamelHolderConst alpha
      ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i) K *
        ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) =
      (c : Real) * (d2DuhamelHolderConst alpha
        ((stdOrthonormalBasis Real V) i)
        ((stdOrthonormalBasis Real V) i) K *
          ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2))) by ring]
  exact real_toNNReal_nnreal_mul c _

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem lapDuhamelParabolicHolderConst_nnreal_mul
    (alpha : NNReal) (c K : NNReal) :
    lapDuhamelParabolicHolderConst (V := V) alpha (c * K) =
      (c : Real) * lapDuhamelParabolicHolderConst (V := V) alpha K := by
  rw [lapDuhamelParabolicHolderConst, lapDuhamelParabolicHolderConst,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact d2DuhamelParabolicHolderConst_nnreal_mul alpha _ _ c K

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem heatPotentialC2HolderGaugeConst_nnreal_mul
    (alpha : NNReal) (c K B Csource C0 C1 : NNReal) (T : Real) :
    heatPotentialC2HolderGaugeConst (V := V)
        alpha (c * K) (c * B) (c * Csource) (c * C0) (c * C1) T =
      c * heatPotentialC2HolderGaugeConst (V := V)
        alpha K B Csource C0 C1 T := by
  rw [heatPotentialC2HolderGaugeConst, heatPotentialC2HolderGaugeConst,
    d2DuhamelJetNormConst_nnreal_mul, lapDuhamelNormConst_nnreal_mul,
    d2DuhamelJetHolderConst_nnreal_mul,
    lapDuhamelParabolicHolderConst_nnreal_mul,
    real_toNNReal_nnreal_mul]
  push_cast
  ring

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem heatPotentialSchauderConst_nnreal_mul
    (alpha : NNReal) (c K B Csource : NNReal) (T : Real) :
    heatPotentialSchauderConst (V := V)
        alpha (c * K) (c * B) (c * Csource) T =
      c * heatPotentialSchauderConst (V := V) alpha K B Csource T := by
  have hC0 : Real.toNNReal (T * ((c * B : NNReal) : Real)) =
      c * Real.toNNReal (T * (B : Real)) := by
    rw [show T * ((c * B : NNReal) : Real) =
      (c : Real) * (T * (B : Real)) by push_cast; ring,
      real_toNNReal_nnreal_mul]
  have hC1 : Real.toNNReal
      (2 * ((c * B : NNReal) : Real) * heatC1 V * Real.sqrt T) =
      c * Real.toNNReal
        (2 * (B : Real) * heatC1 V * Real.sqrt T) := by
    rw [show 2 * ((c * B : NNReal) : Real) * heatC1 V * Real.sqrt T =
      (c : Real) *
        (2 * (B : Real) * heatC1 V * Real.sqrt T) by push_cast; ring,
      real_toNNReal_nnreal_mul]
  unfold heatPotentialSchauderConst
  rw [hC0, hC1, heatPotentialC2HolderGaugeConst_nnreal_mul,
    ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem heatDuhamelConstSchauderConst_nnreal_mul
    (alpha : NNReal) (c K B : NNReal) (T : Real) :
    heatDuhamelConstSchauderConst (V := V) alpha (c * K) (c * B) T =
      c * heatDuhamelConstSchauderConst (V := V) alpha K B T := by
  rw [heatDuhamelConstSchauderConst, heatDuhamelConstSchauderConst,
    heatPotentialSchauderConst_nnreal_mul]
  ring

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelHolderConst_add
    (alpha : NNReal) (v w : V) (K₁ K₂ : NNReal) :
    d2DuhamelHolderConst alpha v w (K₁ + K₂) =
      d2DuhamelHolderConst alpha v w K₁ +
        d2DuhamelHolderConst alpha v w K₂ := by
  simp [d2DuhamelHolderConst]
  ring

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelSpaceHolderConst_add
    (alpha : NNReal) (v w : V) (K₁ K₂ : NNReal) :
    d2DuhamelSpaceHolderConst alpha v w (K₁ + K₂) =
      d2DuhamelSpaceHolderConst alpha v w K₁ +
        d2DuhamelSpaceHolderConst alpha v w K₂ := by
  simp [d2DuhamelSpaceHolderConst]
  ring

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelTimeHolderConst_add
    (alpha : NNReal) (v w : V) (K₁ K₂ : NNReal) :
    d2DuhamelTimeHolderConst alpha v w (K₁ + K₂) =
      d2DuhamelTimeHolderConst alpha v w K₁ +
        d2DuhamelTimeHolderConst alpha v w K₂ := by
  simp [d2DuhamelTimeHolderConst]
  ring

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelParabolicHolderConst_add
    (alpha : NNReal) (v w : V) (K₁ K₂ : NNReal) :
    d2DuhamelParabolicHolderConst alpha v w (K₁ + K₂) =
      d2DuhamelParabolicHolderConst alpha v w K₁ +
        d2DuhamelParabolicHolderConst alpha v w K₂ := by
  rw [d2DuhamelParabolicHolderConst, d2DuhamelParabolicHolderConst,
    d2DuhamelParabolicHolderConst,
    d2DuhamelSpaceHolderConst_add, d2DuhamelTimeHolderConst_add]
  ring

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelHolderConst_nonneg'
    (alpha : NNReal) (v w : V) (K : NNReal) :
    0 ≤ d2DuhamelHolderConst alpha v w K := by
  unfold d2DuhamelHolderConst
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w)) K.coe_nonneg)
    (heatC2Holder_nonneg (V := V) alpha)

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelJetNormConst_add
    {alpha : NNReal} (K₁ K₂ : NNReal)
    {T : Real} (hT : 0 ≤ T) :
    d2DuhamelJetNormConst (V := V) alpha (K₁ + K₂) T =
      d2DuhamelJetNormConst (V := V) alpha K₁ T +
        d2DuhamelJetNormConst (V := V) alpha K₂ T := by
  rw [d2DuhamelJetNormConst, d2DuhamelJetNormConst, d2DuhamelJetNormConst,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro beta hbeta
  rw [d2DuhamelHolderConst_add]
  rw [show (d2DuhamelHolderConst alpha
        ((stdOrthonormalBasis Real V) (beta 0))
        ((stdOrthonormalBasis Real V) (beta 1)) K₁ +
      d2DuhamelHolderConst alpha
        ((stdOrthonormalBasis Real V) (beta 0))
        ((stdOrthonormalBasis Real V) (beta 1)) K₂) *
        ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) =
      d2DuhamelHolderConst alpha
          ((stdOrthonormalBasis Real V) (beta 0))
          ((stdOrthonormalBasis Real V) (beta 1)) K₁ *
          ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) +
        d2DuhamelHolderConst alpha
          ((stdOrthonormalBasis Real V) (beta 0))
          ((stdOrthonormalBasis Real V) (beta 1)) K₂ *
          ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) by ring,
    Real.toNNReal_add]
  · exact mul_nonneg (d2DuhamelHolderConst_nonneg' alpha _ _ K₁)
      (mul_nonneg (div_nonneg (by norm_num) alpha.coe_nonneg)
        (Real.rpow_nonneg hT _))
  · exact mul_nonneg (d2DuhamelHolderConst_nonneg' alpha _ _ K₂)
      (mul_nonneg (div_nonneg (by norm_num) alpha.coe_nonneg)
        (Real.rpow_nonneg hT _))

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem d2DuhamelJetHolderConst_add
    {alpha : NNReal} (halpha1 : alpha < 1) (K₁ K₂ : NNReal) :
    d2DuhamelJetHolderConst (V := V) alpha (K₁ + K₂) =
      d2DuhamelJetHolderConst (V := V) alpha K₁ +
        d2DuhamelJetHolderConst (V := V) alpha K₂ := by
  rw [d2DuhamelJetHolderConst, d2DuhamelJetHolderConst,
    d2DuhamelJetHolderConst, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro beta hbeta
  rw [d2DuhamelParabolicHolderConst_add, Real.toNNReal_add]
  · exact d2DuhamelParabolicHolderConst_nonneg halpha1.le _ _ K₁
  · exact d2DuhamelParabolicHolderConst_nonneg halpha1.le _ _ K₂

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem lapDuhamelNormConst_add
    {alpha : NNReal} (K₁ K₂ : NNReal)
    {T : Real} (hT : 0 ≤ T) :
    lapDuhamelNormConst (V := V) alpha (K₁ + K₂) T =
      lapDuhamelNormConst (V := V) alpha K₁ T +
        lapDuhamelNormConst (V := V) alpha K₂ T := by
  rw [lapDuhamelNormConst, lapDuhamelNormConst, lapDuhamelNormConst,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [d2DuhamelHolderConst_add]
  rw [show (d2DuhamelHolderConst alpha
        ((stdOrthonormalBasis Real V) i)
        ((stdOrthonormalBasis Real V) i) K₁ +
      d2DuhamelHolderConst alpha
        ((stdOrthonormalBasis Real V) i)
        ((stdOrthonormalBasis Real V) i) K₂) *
        ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) =
      d2DuhamelHolderConst alpha
          ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) K₁ *
          ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) +
        d2DuhamelHolderConst alpha
          ((stdOrthonormalBasis Real V) i)
          ((stdOrthonormalBasis Real V) i) K₂ *
          ((2 / (alpha : Real)) * T ^ ((alpha : Real) / 2)) by ring,
    Real.toNNReal_add]
  · exact mul_nonneg (d2DuhamelHolderConst_nonneg' alpha _ _ K₁)
      (mul_nonneg (div_nonneg (by norm_num) alpha.coe_nonneg)
        (Real.rpow_nonneg hT _))
  · exact mul_nonneg (d2DuhamelHolderConst_nonneg' alpha _ _ K₂)
      (mul_nonneg (div_nonneg (by norm_num) alpha.coe_nonneg)
        (Real.rpow_nonneg hT _))

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem lapDuhamelParabolicHolderConst_add
    (alpha : NNReal) (K₁ K₂ : NNReal) :
    lapDuhamelParabolicHolderConst (V := V) alpha (K₁ + K₂) =
      lapDuhamelParabolicHolderConst (V := V) alpha K₁ +
        lapDuhamelParabolicHolderConst (V := V) alpha K₂ := by
  rw [lapDuhamelParabolicHolderConst, lapDuhamelParabolicHolderConst,
    lapDuhamelParabolicHolderConst, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact d2DuhamelParabolicHolderConst_add alpha _ _ K₁ K₂

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem lapDuhamelParabolicHolderConst_nonneg'
    {alpha : NNReal} (halpha1 : alpha < 1) (K : NNReal) :
    0 ≤ lapDuhamelParabolicHolderConst (V := V) alpha K := by
  unfold lapDuhamelParabolicHolderConst
  exact Finset.sum_nonneg fun i hi ↦
    d2DuhamelParabolicHolderConst_nonneg halpha1.le _ _ K

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
private theorem heatPotentialC2HolderGaugeConst_add
    {alpha : NNReal} (halpha1 : alpha < 1)
    (K₁ K₂ B₁ B₂ Csource₁ Csource₂ C0₁ C0₂ C1₁ C1₂ : NNReal)
    {T : Real} (hT : 0 ≤ T) :
    heatPotentialC2HolderGaugeConst (V := V) alpha
        (K₁ + K₂) (B₁ + B₂) (Csource₁ + Csource₂)
        (C0₁ + C0₂) (C1₁ + C1₂) T =
      heatPotentialC2HolderGaugeConst (V := V)
          alpha K₁ B₁ Csource₁ C0₁ C1₁ T +
        heatPotentialC2HolderGaugeConst (V := V)
          alpha K₂ B₂ Csource₂ C0₂ C1₂ T := by
  rw [heatPotentialC2HolderGaugeConst,
    heatPotentialC2HolderGaugeConst,
    heatPotentialC2HolderGaugeConst,
    d2DuhamelJetNormConst_add K₁ K₂ hT,
    lapDuhamelNormConst_add K₁ K₂ hT,
    d2DuhamelJetHolderConst_add halpha1 K₁ K₂,
    lapDuhamelParabolicHolderConst_add]
  rw [Real.toNNReal_add
    (lapDuhamelParabolicHolderConst_nonneg' halpha1 K₁)
    (lapDuhamelParabolicHolderConst_nonneg' halpha1 K₂)]
  push_cast
  ring

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem heatPotentialSchauderConst_add
    {alpha : NNReal} (halpha1 : alpha < 1)
    (K₁ K₂ B₁ B₂ Csource₁ Csource₂ : NNReal)
    {T : Real} (hT : 0 ≤ T) :
    heatPotentialSchauderConst (V := V) alpha
        (K₁ + K₂) (B₁ + B₂) (Csource₁ + Csource₂) T =
      heatPotentialSchauderConst (V := V) alpha K₁ B₁ Csource₁ T +
        heatPotentialSchauderConst (V := V) alpha K₂ B₂ Csource₂ T := by
  have hC0 : Real.toNNReal (T * ((B₁ + B₂ : NNReal) : Real)) =
      Real.toNNReal (T * (B₁ : Real)) +
        Real.toNNReal (T * (B₂ : Real)) := by
    rw [show T * ((B₁ + B₂ : NNReal) : Real) =
      T * (B₁ : Real) + T * (B₂ : Real) by push_cast; ring,
      Real.toNNReal_add]
    · exact mul_nonneg hT B₁.coe_nonneg
    · exact mul_nonneg hT B₂.coe_nonneg
  have hC1 : Real.toNNReal
      (2 * ((B₁ + B₂ : NNReal) : Real) * heatC1 V * Real.sqrt T) =
      Real.toNNReal (2 * (B₁ : Real) * heatC1 V * Real.sqrt T) +
        Real.toNNReal
          (2 * (B₂ : Real) * heatC1 V * Real.sqrt T) := by
    rw [show 2 * ((B₁ + B₂ : NNReal) : Real) * heatC1 V * Real.sqrt T =
      2 * (B₁ : Real) * heatC1 V * Real.sqrt T +
        2 * (B₂ : Real) * heatC1 V * Real.sqrt T by push_cast; ring,
      Real.toNNReal_add]
    · exact mul_nonneg
        (mul_nonneg (mul_nonneg (by positivity) B₁.coe_nonneg)
          (heatC1_nonneg (V := V))) (Real.sqrt_nonneg T)
    · exact mul_nonneg
        (mul_nonneg (mul_nonneg (by positivity) B₂.coe_nonneg)
          (heatC1_nonneg (V := V))) (Real.sqrt_nonneg T)
  unfold heatPotentialSchauderConst
  rw [hC0, hC1, heatPotentialC2HolderGaugeConst_add halpha1
    K₁ K₂ B₁ B₂ Csource₁ Csource₂
    (Real.toNNReal (T * (B₁ : Real)))
    (Real.toNNReal (T * (B₂ : Real)))
    (Real.toNNReal
      (2 * (B₁ : Real) * heatC1 V * Real.sqrt T))
    (Real.toNNReal
      (2 * (B₂ : Real) * heatC1 V * Real.sqrt T)) hT,
    ENNReal.toNNReal_add]
  · simp [heatPotentialC2HolderGaugeConst]
  · simp [heatPotentialC2HolderGaugeConst]

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem heatDuhamelConstSchauderConst_add
    {alpha : NNReal} (halpha1 : alpha < 1)
    (K₁ K₂ B₁ B₂ : NNReal) {T : Real} (hT : 0 ≤ T) :
    heatDuhamelConstSchauderConst (V := V) alpha
        (K₁ + K₂) (B₁ + B₂) T =
      heatDuhamelConstSchauderConst (V := V) alpha K₁ B₁ T +
        heatDuhamelConstSchauderConst (V := V) alpha K₂ B₂ T := by
  rw [heatDuhamelConstSchauderConst, heatDuhamelConstSchauderConst,
    heatDuhamelConstSchauderConst,
    heatPotentialSchauderConst_add halpha1 K₁ K₂ B₁ B₂ K₁ K₂ hT]
  ring

omit [Nontrivial V] in
theorem coe_heatPotentialSchauderConst
    (alpha K B Csource : NNReal) (T : Real) :
    (heatPotentialSchauderConst (V := V) alpha K B Csource T : ENNReal) =
      heatPotentialC2HolderGaugeConst (V := V) alpha K B Csource
        (Real.toNNReal (T * (B : Real)))
        (Real.toNNReal (2 * (B : Real) * heatC1 V * Real.sqrt T)) T := by
  apply ENNReal.coe_toNNReal
  simp [heatPotentialC2HolderGaugeConst]

omit [CompleteSpace F] in
theorem heatDuhamelGradientMap_norm_le
    {t : Real} (ht : 0 < t) {B : NNReal}
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ s ∈ Icc (0 : Real) t, ‖f s‖ ≤ B)
    (x : V)
    (hmeas : AEStronglyMeasurable
      (fun s : Real => heatSupGradient (t - s) (f s) x)
      (volume.restrict (uIoc (0 : Real) t))) :
    ‖heatDuhamelGradientMap t f x‖ ≤
      2 * (B : Real) * heatC1 V * Real.sqrt t := by
  have hint := heatDuhamelGradient_int (V := V) ht f hbound x hmeas
  have hmajor := heatDuhamelGradientMajor_intble (V := V) (t := t) B
  unfold heatDuhamelGradientMap
  calc
    ‖∫ s : Real in 0..t, heatSupGradient (t - s) (f s) x‖ ≤
        ∫ s : Real in 0..t, ‖heatSupGradient (t - s) (f s) x‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.le
    _ ≤ ∫ s : Real in 0..t, heatDuhamelGradientMajor (V := V) B t s := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht.le hint.norm hmajor
      intro s hs
      have hpos : 0 < t - s := sub_pos.mpr hs.2
      calc
        ‖heatSupGradient (t - s) (f s) x‖ ≤
            (heatScale (t - s))⁻¹ * heatC1 V * ‖f s‖ :=
          heatSupGradient_norm_le hpos (f s) x
        _ ≤ (heatScale (t - s))⁻¹ * heatC1 V * (B : Real) :=
          mul_le_mul_of_nonneg_left (hbound s ⟨hs.1.le, hs.2.le⟩)
            (mul_nonneg (inv_nonneg.mpr (heatScale_pos hpos).le)
              (heatC1_nonneg (V := V)))
        _ = heatDuhamelGradientMajor (V := V) B t s := by
          rw [← heatScale12_eq hpos]
          unfold heatDuhamelGradientMajor
          ring
    _ = 2 * (B : Real) * heatC1 V * Real.sqrt t := by
      unfold heatDuhamelGradientMajor
      rw [intervalIntegral.integral_const_mul, timeScale12_int,
        Real.sqrt_eq_rpow]
      ring

omit [CompleteSpace F] in
theorem heatDuhamel_fderiv_norm_le
    {t : Real} (ht : 0 < t) {B : NNReal}
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ s ∈ Icc (0 : Real) t, ‖f s‖ ≤ B)
    (hmeas0 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSup (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeas1 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real => heatSupGradient (t - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) t)))
    (x : V) :
    ‖fderiv Real (heatDuhamel t f) x‖ ≤
      2 * (B : Real) * heatC1 V * Real.sqrt t := by
  rw [(heatDuhamel_hasFDerivAt ht f hbound hmeas0 hmeas1 x).fderiv]
  exact heatDuhamelGradientMap_norm_le ht f hbound x (hmeas1 x)

theorem heatDuhamel_schauder_estimate
    {alpha K B Csource : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {S T : Real} (hT : 0 ≤ T) (hTS : T < S)
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ r ∈ Icc (0 : Real) S, ‖f r‖ ≤ B)
    (hf : ∀ r ∈ Icc (0 : Real) S, HolderWith K alpha (f r))
    (hsource : HolderWith Csource alpha
      ((parabolicCylinder (Ioc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space)))
    (hmeas0 : ∀ t ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSup (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t)))
    (hmeas1 : ∀ t ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSupGradient (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t)))
    (hmeas2 : ∀ t ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real => heatSupHessian (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t))) :
    eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ)
      (fun t x => heatDuhamel t f x) ≤
      heatPotentialSchauderConst (V := V) alpha K B Csource T := by
  rw [coe_heatPotentialSchauderConst]
  apply eParabolicC2HolderGaugeOn_heatDuhamel_le_of_lower_jets
    halpha0 halpha1 hT hTS f
  · intro p hp
    unfold parabolicSpatialJet
    rw [norm_iteratedFDeriv_zero]
    have hbound' : ∀ s ∈ Icc (0 : Real) p.time, ‖f s‖ ≤ B := by
      intro s hs
      exact hbound s ⟨hs.1, hs.2.trans (hp.1.2.trans hTS.le)⟩
    have hraw := heatDuhamel_norm hp.1.1 f hbound' p.space
      (hmeas0 p.time ⟨hp.1.1, hp.1.2.trans hTS.le⟩ p.space)
    have hTB : 0 ≤ T * (B : Real) := mul_nonneg hT B.coe_nonneg
    rw [Real.coe_toNNReal _ hTB]
    exact hraw.trans
      (mul_le_mul_of_nonneg_right hp.1.2 B.coe_nonneg)
  · intro p hp
    unfold parabolicSpatialJet
    rw [norm_iteratedFDeriv_one]
    have hbound' : ∀ s ∈ Icc (0 : Real) p.time, ‖f s‖ ≤ B := by
      intro s hs
      exact hbound s ⟨hs.1, hs.2.trans (hp.1.2.trans hTS.le)⟩
    have hraw := heatDuhamel_fderiv_norm_le hp.1.1 f hbound'
      (hmeas0 p.time ⟨hp.1.1, hp.1.2.trans hTS.le⟩)
      (hmeas1 p.time ⟨hp.1.1, hp.1.2.trans hTS.le⟩) p.space
    have hcoef : 0 ≤ 2 * (B : Real) * heatC1 V :=
      mul_nonneg (mul_nonneg (by positivity) B.coe_nonneg)
        (heatC1_nonneg (V := V))
    have hC : 0 ≤ 2 * (B : Real) * heatC1 V * Real.sqrt T :=
      mul_nonneg hcoef (Real.sqrt_nonneg T)
    rw [Real.coe_toNNReal _ hC]
    exact hraw.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hp.1.2) hcoef)
  · exact hbound
  · exact hf
  · exact hsource
  · exact hmeas0
  · exact hmeas1
  · exact hmeas2

theorem heatDuhamel_schauder_estimate_of_parabolic_holder
    {alpha K B : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {S T : Real} (hT : 0 ≤ T) (hTS : T < S)
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ r ∈ Icc (0 : Real) S, ‖f r‖ ≤ B)
    (hsource : HolderWith K alpha
      ((parabolicCylinder (Icc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space))) :
    eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ)
      (fun t x => heatDuhamel t f x) ≤
      heatPotentialSchauderConst (V := V) alpha K B K T := by
  have hf : ∀ r ∈ Icc (0 : Real) S, HolderWith K alpha (f r) :=
    fun r hr => holderWith_slice_of_parabolicCylinder
      (f := fun s x => f s x) hsource hr
  have hsource' : HolderWith K alpha
      ((parabolicCylinder (Ioc (0 : Real) S) Set.univ).domRestrict
        (fun p => f p.time p.space)) := by
    rw [HolderWith.restrict_iff] at hsource ⊢
    exact hsource.mono fun p hp => ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩
  exact heatDuhamel_schauder_estimate halpha0 halpha1 hT hTS f hbound hf
    hsource'
    (fun t ht z =>
      heatSup_timeSource_aestronglyMeasurable_of_parabolic_holder
        halpha0 ht f hsource z)
    (fun t ht z =>
      heatSupGradient_timeSource_aestronglyMeasurable_of_parabolic_holder
        halpha0 ht f hsource z)
    (fun t ht z =>
      heatSupHessian_timeSource_aestronglyMeasurable_of_parabolic_holder
        halpha0 ht f hsource z)

theorem heatDuhamel_isParabolicC2HolderOn
    {alpha K B : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {S T : Real} (hT : 0 ≤ T) (hTS : T < S)
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ r ∈ Icc (0 : Real) S, ‖f r‖ ≤ B)
    (hsource : HolderWith K alpha
      ((parabolicCylinder (Icc (0 : Real) S) Set.univ).domRestrict
        (fun p ↦ f p.time p.space))) :
    IsParabolicC2HolderOn alpha
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ)
      (fun t x ↦ heatDuhamel t f x) := by
  let Q : Set (ParabolicPoint V) :=
    parabolicCylinder (Ioc (0 : Real) T) Set.univ
  let w : Real → V → F := fun t x ↦ heatDuhamel t f x
  let C : NNReal := heatPotentialSchauderConst (V := V) alpha K B K T
  have hf : ∀ r ∈ Icc (0 : Real) S, HolderWith K alpha (f r) :=
    fun r hr ↦ holderWith_slice_of_parabolicCylinder
      (f := fun s x ↦ f s x) hsource hr
  have hsource' : HolderWith K alpha
      ((parabolicCylinder (Ioc (0 : Real) S) Set.univ).domRestrict
        (fun p ↦ f p.time p.space)) := by
    rw [HolderWith.restrict_iff] at hsource ⊢
    exact hsource.mono fun p hp ↦ ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩
  have hmeas0 : ∀ t ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real ↦ heatSup (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t)) :=
    fun t ht z ↦
      heatSup_timeSource_aestronglyMeasurable_of_parabolic_holder
        halpha0 ht f hsource z
  have hmeas1 : ∀ t ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real ↦ heatSupGradient (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t)) :=
    fun t ht z ↦
      heatSupGradient_timeSource_aestronglyMeasurable_of_parabolic_holder
        halpha0 ht f hsource z
  have hmeas2 : ∀ t ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real ↦ heatSupHessian (t - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) t)) :=
    fun t ht z ↦
      heatSupHessian_timeSource_aestronglyMeasurable_of_parabolic_holder
        halpha0 ht f hsource z
  have hgauge : eParabolicC2HolderGaugeOn alpha Q w ≤ C :=
    heatDuhamel_schauder_estimate_of_parabolic_holder
      halpha0 halpha1 hT hTS f hbound hsource
  refine ⟨⟨?_, ?_⟩,
    (parabolicSpatialJet_holderWith_restrict hgauge).memHolder,
    (parabolicTimeDerivative_holderWith_restrict hgauge).memHolder⟩
  · intro p hp
    have htS : p.time ∈ Ioc (0 : Real) S :=
      ⟨hp.1.1, hp.1.2.trans hTS.le⟩
    have hbound' : ∀ s ∈ Icc (0 : Real) p.time, ‖f s‖ ≤ B := by
      intro s hs
      exact hbound s ⟨hs.1, hs.2.trans htS.2⟩
    have hf' : ∀ s ∈ Icc (0 : Real) p.time,
        HolderWith K alpha (f s) := by
      intro s hs
      exact hf s ⟨hs.1, hs.2.trans htS.2⟩
    have hslice := holderWith_slice_of_parabolicCylinder
      (f := fun t x ↦ parabolicSpatialJet 2 w (parabolicPoint t x))
      (parabolicSpatialJet_holderWith_restrict hgauge) hp.1
    have hhessHolder : HolderWith C alpha (heatDuhamelHessian p.time f) := by
      have hcomp := (hessianCurryEquiv V F).lipschitzWith.holderWith.comp hslice
      have hcomp' : HolderWith C alpha
          (hessianCurryEquiv V F ∘
            fun x ↦ parabolicSpatialJet 2 w (parabolicPoint p.time x)) := by
        simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul] using hcomp
      convert hcomp' using 1
      funext x
      exact (heatDuhamel_hessianCurryEquiv_iteratedFDeriv_two
        halpha0 halpha1.le hp.1.1 f hbound' hf'
        (hmeas0 p.time htS) (hmeas1 p.time htS)
        (hmeas2 p.time htS) x).symm
    have hhess : Continuous (heatDuhamelHessian p.time f) :=
      hhessHolder.continuous halpha0
    have hgrad : ContDiff Real 1 (heatDuhamelGradientMap p.time f) :=
      contDiff_one_iff_hasFDerivAt.mpr
        ⟨heatDuhamelHessian p.time f, hhess, fun x ↦
          heatDuhamelGradientMap_hasFDerivAt halpha0 halpha1.le hp.1.1
            f hbound' hf' (hmeas1 p.time htS) (hmeas2 p.time htS) x⟩
    exact ((contDiff_succ_iff_hasFDerivAt (n := 1)).mpr
      ⟨heatDuhamelGradientMap p.time f, hgrad, fun x ↦
        heatDuhamel_hasFDerivAt hp.1.1 f hbound'
          (hmeas0 p.time htS) (hmeas1 p.time htS) x⟩).contDiffAt
  · intro p hp
    have htS : p.time ∈ Ioo (0 : Real) S :=
      ⟨hp.1.1, hp.1.2.trans_lt hTS⟩
    exact (heatDuhamel_time halpha0 halpha1 htS f hf hsource'
      hmeas2 p.space).differentiableAt

theorem heatDuhamel_const_schauder_estimate
    {alpha K B : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {S T : Real} (hT : 0 < T) (hTS : T < S)
    (f : BoundedContinuousFunction V F)
    (hbound : ‖f‖ ≤ B) (hholder : HolderWith K alpha f) :
    eContDiffHolderGaugeOn 2 alpha Set.univ
      (heatDuhamel T (fun _ => f)) ≤
      heatDuhamelConstSchauderConst (V := V) alpha K B T := by
  have hpar := heatDuhamel_schauder_estimate_of_parabolic_holder
    halpha0 halpha1 hT.le hTS (fun _ => f)
    (fun _ _ => hbound)
    (holderWith_parabolic_const_time f hholder (Icc (0 : Real) S))
  have hslice := eContDiffHolderGaugeOn_slice_le
    (t := T) (J := Ioc (0 : Real) T) ⟨hT, le_rfl⟩ hpar
  unfold heatDuhamelConstSchauderConst
  convert hslice using 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ENNReal.coe_mul, ENNReal.coe_ofNat]
  ring

omit [Nontrivial V] in
theorem heatDuhamel_const_contDiff_two
    {α K : ℝ≥0} (hα : 0 < α) {t : ℝ} (ht : 0 < t)
    (f : BoundedContinuousFunction V F) (hf : HolderWith K α f) :
    ContDiff ℝ 2 (heatDuhamel t (fun _ => f)) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · let : Subsingleton V := hV
    have he : heatDuhamel t (fun _ => f) = fun _ : V => heatDuhamel t (fun _ => f) 0 := by
      funext x
      rw [Subsingleton.elim x 0]
    rw [he]
    exact contDiff_const
  · let : Nontrivial V := hV
    let β : ℝ≥0 := min α (1 / 2)
    have hβ0 : 0 < β := lt_min hα (by norm_num)
    have hβ1 : β < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hf0 : HolderWith (2 * ‖f‖₊) 0 (f : V → F) := holderWith_zero_of_norm_le f.norm_coe_le_norm
    have hfβ : HolderWith (max (2 * ‖f‖₊) K) β (f : V → F) :=
      hf0.of_le_of_le hf (by positivity) (min_le_left _ _)
    have hp := heatDuhamel_isParabolicC2HolderOn hβ0 hβ1 ht.le
      (show t < t + 1 by linarith) (fun _ => f)
      (B := ‖f‖₊) (fun _ _ => le_rfl)
      (holderWith_parabolic_const_time f hfβ (Icc (0 : ℝ) (t + 1)))
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact hp.1.1 (parabolicPoint t x) ⟨⟨ht, le_rfl⟩, mem_univ x⟩


end DifferentialGeometry.Analysis.Parabolic.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Estimate.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/GradientEstimate.lean ======
section


open MeasureTheory Set
open scoped NNReal

namespace DifferentialGeometry.Analysis

open Parabolic.Euclidean Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem fderiv_eq_heatSupGradient_sub_heatDuhamelGradientMap [Nontrivial V]
    {t : ℝ} (ht : 0 < t)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[ℝ] F))
    (d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V, HasFDerivAt (du : V → V →L[ℝ] F) (d2u x) x)
    (x : V) :
    fderiv ℝ (u : V → F) x = heatSupGradient t u x -
      heatDuhamelGradientMap t (fun _ => coreLap d2u) x := by
  have hsource : ContinuousOn (fun q : ℝ × V => coreLap d2u q.2)
      (Ioo (0 : ℝ) t ×ˢ (Set.univ : Set V)) :=
    ((coreLap d2u).continuous.comp continuous_snd).continuousOn
  have hmeas0 (z : V) : AEStronglyMeasurable
      (fun s : ℝ => heatSup (t - s) (coreLap d2u) z)
      (volume.restrict (uIoc (0 : ℝ) t)) :=
    heatSup_timeSource_aestronglyMeasurable_of_continuousOn ht.le
      (fun _ => coreLap d2u) hsource z
  have hmeas1 (z : V) : AEStronglyMeasurable
      (fun s : ℝ => heatSupGradient (t - s) (coreLap d2u) z)
      (volume.restrict (uIoc (0 : ℝ) t)) :=
    heatSupGradient_timeSource_aestronglyMeasurable_of_continuousOn ht.le
      (fun _ => coreLap d2u) hsource z
  have hb : ∀ s ∈ Icc (0 : ℝ) t, ‖coreLap d2u‖ ≤ ‖coreLap d2u‖₊ := by simp
  have hrep := eq_heatSup_sub_heatDuhamel ht u du d2u hu hdu
  have he := (heatSup_hasFDerivAt ht u x).sub
    (heatDuhamel_hasFDerivAt ht _ hb hmeas0 hmeas1 x)
  rw [← hrep] at he
  exact he.fderiv

private theorem norm_fderiv_le_of_bounded_laplacian
    {t : ℝ} (ht : 0 < t)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[ℝ] F))
    (d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V, HasFDerivAt (du : V → V →L[ℝ] F) (d2u x) x)
    (x : V) :
    ‖fderiv ℝ (u : V → F) x‖ ≤ (Real.sqrt t)⁻¹ * heatC1 V * ‖u‖ +
      2 * ‖coreLap d2u‖ * heatC1 V * Real.sqrt t := by
  classical
  rcases subsingleton_or_nontrivial V with hV | hV
  · let : Subsingleton V := hV
    have hz : fderiv ℝ (u : V → F) x = 0 := by
      ext v
      rw [Subsingleton.elim v 0]
      simp
    rw [hz, norm_zero]
    have hC := heatC1_nonneg (V := V)
    positivity
  · let : Nontrivial V := hV
    have hsource : ContinuousOn (fun q : ℝ × V => coreLap d2u q.2)
        (Ioo (0 : ℝ) t ×ˢ (Set.univ : Set V)) :=
      ((coreLap d2u).continuous.comp continuous_snd).continuousOn
    have hmeas := heatSupGradient_timeSource_aestronglyMeasurable_of_continuousOn
      ht.le (fun _ => coreLap d2u) hsource x
    have hb : ∀ s ∈ Icc (0 : ℝ) t, ‖coreLap d2u‖ ≤ ‖coreLap d2u‖₊ := by simp
    rw [fderiv_eq_heatSupGradient_sub_heatDuhamelGradientMap ht u du d2u hu hdu x]
    exact (norm_sub_le _ _).trans (add_le_add (heatSupGradient_norm_le ht u x)
      (heatDuhamelGradientMap_norm_le ht _ hb x hmeas))

private theorem norm_fderiv_sub_le_of_bounded_laplacian
    {alpha : NNReal} (halpha : alpha < 1) {t : ℝ} (ht : 0 < t)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[ℝ] F))
    (d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V, HasFDerivAt (du : V → V →L[ℝ] F) (d2u x) x)
    (x y : V) :
    ‖fderiv ℝ (u : V → F) x - fderiv ℝ (u : V → F) y‖ ≤
      (heatC2 V + 2 * heatC1 V) *
        (‖u‖ * t ^ (-(1 + (alpha : ℝ)) / 2) +
          2 * ‖coreLap d2u‖ / (1 - (alpha : ℝ)) * t ^ ((1 - (alpha : ℝ)) / 2)) *
        ‖x - y‖ ^ (alpha : ℝ) := by
  have ha : (alpha : ℝ) < 1 := by exact_mod_cast halpha
  have hC1 := heatC1_nonneg (V := V)
  have hC2 := heatC2_nonneg (V := V)
  rcases subsingleton_or_nontrivial V with hV | hV
  · let : Subsingleton V := hV
    rw [Subsingleton.elim x y, sub_self, norm_zero]
    positivity
  · let : Nontrivial V := hV
    have hsource : ContinuousOn (fun q : ℝ × V => coreLap d2u q.2)
        (Ioo (0 : ℝ) t ×ˢ (Set.univ : Set V)) :=
      ((coreLap d2u).continuous.comp continuous_snd).continuousOn
    have hmeas := heatSupGradient_timeSource_aestronglyMeasurable_of_continuousOn
      ht.le (fun _ => coreLap d2u) hsource
    have hb : ∀ s ∈ Icc (0 : ℝ) t, ‖coreLap d2u‖ ≤ ‖coreLap d2u‖₊ := by simp
    have h1 := (heatSupGradient_holderWith halpha.le ht u).dist_le x y
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 := heatDuhamelGradientMap_norm_sub_le halpha ht
      (fun _ => coreLap d2u) hb hmeas x y
    rw [fderiv_eq_heatSupGradient_sub_heatDuhamelGradientMap ht u du d2u hu hdu x,
      fderiv_eq_heatSupGradient_sub_heatDuhamelGradientMap ht u du d2u hu hdu y,
      sub_sub_sub_comm]
    refine ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq ?_
    change ((heatC2 V + 2 * heatC1 V) * ‖u‖ * t ^ (-(1 + (alpha : ℝ)) / 2)) *
      ‖x - y‖ ^ (alpha : ℝ) +
      ((2 / (1 - (alpha : ℝ))) * (heatC2 V + 2 * heatC1 V) * ‖coreLap d2u‖ *
        t ^ ((1 - (alpha : ℝ)) / 2)) * ‖x - y‖ ^ (alpha : ℝ) = _
    ring

private theorem norm_fderiv_le_of_bounded_laplacian_bound
    {t B : ℝ} (ht : 0 < t)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[ℝ] F))
    (d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V, HasFDerivAt (du : V → V →L[ℝ] F) (d2u x) x)
    (hbound : ∀ x : V, ‖Laplacian.laplacian (u : V → F) x‖ ≤ B)
    (x : V) :
    ‖fderiv ℝ (u : V → F) x‖ ≤ (Real.sqrt t)⁻¹ * heatC1 V * ‖u‖ +
      2 * B * heatC1 V * Real.sqrt t := by
  have hB : 0 ≤ B := (norm_nonneg (Laplacian.laplacian (u : V → F) 0)).trans (hbound 0)
  have hb : ‖coreLap d2u‖ ≤ B := (BoundedContinuousFunction.norm_le hB).2 (fun y => by
    rw [coreLap_eq_laplacian u du d2u hu hdu y]
    exact hbound y)
  have h := norm_fderiv_le_of_bounded_laplacian ht u du d2u hu hdu x
  have hC := heatC1_nonneg (V := V)
  have hcoef : 0 ≤ 2 * heatC1 V * Real.sqrt t := by positivity
  have hm := mul_le_mul_of_nonneg_right hb hcoef
  nlinarith only [h, hm]

theorem norm_fderiv_le_of_laplacian_bound
    {f : V → F} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    {t M B : ℝ} (ht : 0 < t)
    (hM : ∀ x : V, ‖f x‖ ≤ M)
    (hB : ∀ x : V, ‖Laplacian.laplacian f x‖ ≤ B) (x : V) :
    ‖fderiv ℝ f x‖ ≤ (Real.sqrt t)⁻¹ * heatC1 V * M +
      2 * B * heatC1 V * Real.sqrt t := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  let u : BoundedContinuousFunction V F :=
    (⟨⟨f, hf.continuous⟩, hcs⟩ : CompactlySupportedContinuousMap V F).toBoundedContinuousFunction
  let du : BoundedContinuousFunction V (V →L[ℝ] F) :=
    (⟨⟨fderiv ℝ f, hdf.continuous⟩, hcs.fderiv ℝ⟩ :
      CompactlySupportedContinuousMap V (V →L[ℝ] F)).toBoundedContinuousFunction
  let d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F) :=
    (⟨⟨fderiv ℝ (fderiv ℝ f), hdf.continuous_fderiv (by norm_num)⟩,
      (hcs.fderiv ℝ).fderiv ℝ⟩ :
      CompactlySupportedContinuousMap V (V →L[ℝ] V →L[ℝ] F)).toBoundedContinuousFunction
  have hu (y : V) : HasFDerivAt (u : V → F) (du y) y :=
    (hf.differentiable (by norm_num) y).hasFDerivAt
  have hdu (y : V) : HasFDerivAt (du : V → V →L[ℝ] F) (d2u y) y :=
    (hdf.differentiable (by norm_num) y).hasFDerivAt
  have h := norm_fderiv_le_of_bounded_laplacian_bound ht u du d2u hu hdu hB x
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  have hnorm : ‖u‖ ≤ M := (BoundedContinuousFunction.norm_le hM0).2 hM
  have hcoef : 0 ≤ (Real.sqrt t)⁻¹ * heatC1 V :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t)) (heatC1_nonneg (V := V))
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hnorm hcoef) le_rfl)

theorem norm_fderiv_sub_le_of_laplacian_bound
    {f : V → F} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    {alpha : NNReal} (halpha : alpha < 1) {t M B : ℝ} (ht : 0 < t)
    (hM : ∀ x : V, ‖f x‖ ≤ M)
    (hB : ∀ x : V, ‖Laplacian.laplacian f x‖ ≤ B) (x y : V) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤
      (heatC2 V + 2 * heatC1 V) *
        (M * t ^ (-(1 + (alpha : ℝ)) / 2) +
          2 * B / (1 - (alpha : ℝ)) * t ^ ((1 - (alpha : ℝ)) / 2)) *
        ‖x - y‖ ^ (alpha : ℝ) := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  let u : BoundedContinuousFunction V F :=
    (⟨⟨f, hf.continuous⟩, hcs⟩ : CompactlySupportedContinuousMap V F).toBoundedContinuousFunction
  let du : BoundedContinuousFunction V (V →L[ℝ] F) :=
    (⟨⟨fderiv ℝ f, hdf.continuous⟩, hcs.fderiv ℝ⟩ :
      CompactlySupportedContinuousMap V (V →L[ℝ] F)).toBoundedContinuousFunction
  let d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F) :=
    (⟨⟨fderiv ℝ (fderiv ℝ f), hdf.continuous_fderiv (by norm_num)⟩,
      (hcs.fderiv ℝ).fderiv ℝ⟩ :
      CompactlySupportedContinuousMap V (V →L[ℝ] V →L[ℝ] F)).toBoundedContinuousFunction
  have hu (y : V) : HasFDerivAt (u : V → F) (du y) y :=
    (hf.differentiable (by norm_num) y).hasFDerivAt
  have hdu (y : V) : HasFDerivAt (du : V → V →L[ℝ] F) (d2u y) y :=
    (hdf.differentiable (by norm_num) y).hasFDerivAt
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  have hB0 : 0 ≤ B := (norm_nonneg (Laplacian.laplacian f 0)).trans (hB 0)
  have hnorm : ‖u‖ ≤ M := (BoundedContinuousFunction.norm_le hM0).2 hM
  have hnormΔ : ‖coreLap d2u‖ ≤ B := (BoundedContinuousFunction.norm_le hB0).2
    (fun z => by
      rw [coreLap_eq_laplacian u du d2u hu hdu z]
      exact hB z)
  have h := norm_fderiv_sub_le_of_bounded_laplacian halpha ht u du d2u hu hdu x y
  have ha : (alpha : ℝ) < 1 := by exact_mod_cast halpha
  have hC1 := heatC1_nonneg (V := V)
  have hC2 := heatC2_nonneg (V := V)
  refine h.trans ?_
  gcongr

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/GradientEstimate.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatSemigroup/Schauder.lean ======
section


noncomputable section

open MeasureTheory Real Set Filter
open scoped NNReal RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open DifferentialGeometry.Analysis.Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

def parabolicLaplacian (u : Real → V → F) : ParabolicPoint V → F :=
  fun p ↦ lapEval (hessianCurryEquiv V F (parabolicSpatialJet 2 u p))

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
  [CompleteSpace F] in
theorem parabolicLaplacian_add
    (u v : Real → V → F) (p : ParabolicPoint V)
    (hu : ContDiffAt Real 2 (u p.time) p.space)
    (hv : ContDiffAt Real 2 (v p.time) p.space) :
    parabolicLaplacian (fun t x ↦ u t x + v t x) p =
      parabolicLaplacian u p + parabolicLaplacian v p := by
  unfold parabolicLaplacian
  rw [parabolicSpatialJet_add 2 u v p hu hv, map_add, map_add]

omit [CompleteSpace F] in
theorem heatD3Convolution_int_of_bounded {t : Real} (ht : 0 < t)
    (h v w : V) (u : BoundedContinuousFunction V F) (x : V) :
    Integrable (fun y : V => heatD3 t h v w y • u (x - y)) := by
  refine ((heatD3Maj_int (V := V) ht).const_mul
    (‖h‖ * ‖v‖ * ‖w‖ * ‖u‖)).mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable <| by
      unfold heatD3 baseD3 baseHeat baseHeatMass heatScale
      fun_prop)
  · filter_upwards with y
    rw [norm_smul]
    calc
      ‖heatD3 t h v w y‖ * ‖u (x - y)‖ ≤
          (‖h‖ * ‖v‖ * ‖w‖ * heatD3Maj t y) * ‖u‖ := by
        exact mul_le_mul (heatD3_bound ht h v w y)
          (u.norm_coe_le_norm (x - y)) (norm_nonneg _)
          (mul_nonneg
            (mul_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg v))
              (norm_nonneg w))
            (heatD3Maj_nonneg ht y))
      _ = (‖h‖ * ‖v‖ * ‖w‖ * ‖u‖) * heatD3Maj t y := by ring

omit [CompleteSpace F] in
theorem heatD3Convolution_norm_of_bounded {t : Real} (ht : 0 < t)
    (h v w : V) (u : BoundedContinuousFunction V F) (x : V) :
    ‖heatD3Convolution t h v w u x‖ ≤
      ‖h‖ * ‖v‖ * ‖w‖ * ‖u‖ * t⁻¹ * (heatScale t)⁻¹ * heatC3 V := by
  unfold heatD3Convolution
  calc
    ‖∫ y : V, heatD3 t h v w y • u (x - y)‖ ≤
        ∫ y : V, ‖heatD3 t h v w y‖ * ‖u‖ := by
      exact norm_integral_le_of_norm_le
        ((heatD3_int (V := V) ht h v w).norm.mul_const ‖u‖)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left
            (u.norm_coe_le_norm (x - y)) (norm_nonneg _))
    _ = (∫ y : V, ‖heatD3 t h v w y‖) * ‖u‖ := by
      rw [integral_mul_const]
    _ ≤ (‖h‖ * ‖v‖ * ‖w‖ * t⁻¹ * (heatScale t)⁻¹ * heatC3 V) * ‖u‖ := by
      gcongr
      exact integral_norm_D3 ht h v w
    _ = ‖h‖ * ‖v‖ * ‖w‖ * ‖u‖ * t⁻¹ * (heatScale t)⁻¹ * heatC3 V := by
      ring

omit [CompleteSpace F] in
theorem heatD3_path_integrable_of_bounded {t : Real} (ht : 0 < t)
    (h v w : V) (u : BoundedContinuousFunction V F) (x : V) :
    Integrable
      (fun z : Real × V ↦
        (-heatD3 t h v w (z.2 + z.1 • (-h))) • u (x - z.2))
      ((volume.restrict (Ioc 0 1)).prod volume) := by
  let μ : Measure Real := volume.restrict (Ioc 0 1)
  let G : Real × V → F := fun z ↦
    (-heatD3 t h v w (z.2 + z.1 • (-h))) • u (x - z.2)
  let A : Real := ‖h‖ * ‖v‖ * ‖w‖ * ‖u‖
  let C : Real := A * (t⁻¹ * (heatScale t)⁻¹ * heatC3 V)
  have hGmeas : AEStronglyMeasurable G (μ.prod (volume : Measure V)) := by
    apply Continuous.aestronglyMeasurable
    unfold G heatD3 baseD3 baseHeat baseHeatMass heatScale
    fun_prop
  have hslice_int : ∀ s : Real, Integrable (fun y : V ↦ G (s, y)) := by
    intro s
    have hs := (heatD3Convolution_int_of_bounded ht h v w u (x - s • h)).neg
      |>.comp_add_right (s • (-h))
    refine hs.congr (Eventually.of_forall fun y ↦ ?_)
    have hfarg : x - s • h - (y + s • (-h)) = x - y := by
      rw [smul_neg]
      abel
    simp only [G, hfarg, Pi.neg_apply, neg_smul]
  have hslice_bound : ∀ s : Real, (∫ y : V, ‖G (s, y)‖) ≤ C := by
    intro s
    have hmajor : Integrable
        (fun y : V ↦ A * heatD3Maj t (y + s • (-h))) :=
      ((heatD3Maj_int (V := V) ht).comp_add_right (s • (-h))).const_mul A
    have hpoint : ∀ y : V,
        ‖G (s, y)‖ ≤ A * heatD3Maj t (y + s • (-h)) := by
      intro y
      rw [norm_smul]
      calc
        ‖-heatD3 t h v w (y + s • (-h))‖ * ‖u (x - y)‖ ≤
            (‖h‖ * ‖v‖ * ‖w‖ * heatD3Maj t (y + s • (-h))) * ‖u‖ := by
          rw [norm_neg]
          exact mul_le_mul (heatD3_bound ht h v w _)
            (u.norm_coe_le_norm (x - y)) (norm_nonneg _)
            (mul_nonneg
              (mul_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg v))
                (norm_nonneg w))
              (heatD3Maj_nonneg ht _))
        _ = A * heatD3Maj t (y + s • (-h)) := by
          unfold A
          ring
    calc
      (∫ y : V, ‖G (s, y)‖) ≤
          ∫ y : V, A * heatD3Maj t (y + s • (-h)) :=
        integral_mono (hslice_int s).norm hmajor hpoint
      _ = A * ∫ y : V, heatD3Maj t (y + s • (-h)) := by
        rw [integral_const_mul]
      _ = A * ∫ y : V, heatD3Maj t y := by
        rw [MeasureTheory.integral_add_right_eq_self]
      _ = C := by
        rw [integral_heatD3Maj ht]
  have hCnonneg : 0 ≤ C := by
    unfold C A
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg v))
          (norm_nonneg w))
        (norm_nonneg u))
      (mul_nonneg
        (mul_nonneg (inv_nonneg.mpr ht.le)
          (inv_nonneg.mpr (heatScale_pos ht).le))
        (heatC3_nonneg (V := V)))
  have houter : Integrable (fun s : Real ↦ ∫ y : V, ‖G (s, y)‖) μ := by
    have hconst : Integrable (fun _ : Real ↦ C) μ := by
      change IntegrableOn (fun _ : Real ↦ C) (Ioc 0 1) volume
      exact integrableOn_const (C := C) measure_Ioc_lt_top.ne
    refine hconst.mono hGmeas.norm.integral_prod_right' ?_
    filter_upwards with s
    rw [Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun y ↦ norm_nonneg (G (s, y))),
      Real.norm_eq_abs, abs_of_nonneg hCnonneg]
    exact hslice_bound s
  exact (integrable_prod_iff hGmeas).2
    ⟨Eventually.of_forall hslice_int, houter⟩

omit [CompleteSpace F] in
theorem heatD2Convolution_space_sub_eq_integral_kernel_diff_of_bounded
    {t : Real} (ht : 0 < t) (h v w : V)
    (u : BoundedContinuousFunction V F) (x : V) :
    heatD2Convolution t v w u (x - h) - heatD2Convolution t v w u x =
      ∫ z : V, (heatD2 t v w (z - h) - heatD2 t v w z) • u (x - z) := by
  have hzero := supKernel_int (heatD2_int ht v w) u x
  have hone0 := supKernel_int (heatD2_int ht v w) u (x - h)
  change Integrable (fun z : V ↦ heatD2 t v w z • u (x - z)) at hzero
  change Integrable (fun z : V ↦ heatD2 t v w z • u (x - h - z)) at hone0
  have hone : Integrable
      (fun z : V ↦ heatD2 t v w (z - h) • u (x - z)) := by
    have htranslated := hone0.comp_add_right (-h)
    refine htranslated.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    have hk : z + -h = z - h := by abel
    have hfarg : x - h - (z - h) = x - z := by abel
    simp only [hk, hfarg]
  rw [heatD2Convolution_translate_kernel]
  unfold heatD2Convolution
  rw [← integral_sub hone hzero]
  apply integral_congr_ae
  filter_upwards with z
  rw [sub_smul]

theorem heatD2Convolution_space_sub_eq_integral_heatD3Convolution_of_bounded
    {t : Real} (ht : 0 < t) (h v w : V)
    (u : BoundedContinuousFunction V F) (x : V) :
    heatD2Convolution t v w u (x - h) - heatD2Convolution t v w u x =
      ∫ s : Real in 0..1, -heatD3Convolution t h v w u (x - s • h) := by
  let μ : Measure Real := volume.restrict (Ioc 0 1)
  let G : Real × V → F := fun z ↦
    (-heatD3 t h v w (z.2 + z.1 • (-h))) • u (x - z.2)
  have hGint : Integrable G (μ.prod (volume : Measure V)) := by
    simpa only [G, μ] using heatD3_path_integrable_of_bounded ht h v w u x
  rw [heatD2Convolution_space_sub_eq_integral_kernel_diff_of_bounded ht]
  calc
    (∫ z : V, (heatD2 t v w (z - h) - heatD2 t v w z) • u (x - z)) =
        ∫ z : V, (∫ s : Real in 0..1,
          -heatD3 t h v w (z + s • (-h))) • u (x - z) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [heatD2_space_sub_eq_integral_heatD3]
    _ = ∫ z : V, ∫ s : Real in 0..1,
        (-heatD3 t h v w (z + s • (-h))) • u (x - z) := by
      apply integral_congr_ae
      filter_upwards with z
      exact (intervalIntegral.integral_smul_const
        (fun s : Real ↦ -heatD3 t h v w (z + s • (-h))) (u (x - z))).symm
    _ = ∫ z : V, (∫ s : Real, G (s, z) ∂μ) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [intervalIntegral.integral_of_le (by norm_num)]
    _ = ∫ s : Real, (∫ z : V, G (s, z)) ∂μ := by
      have huncurry : Integrable
          (Function.uncurry (fun s : Real ↦ fun z : V ↦ G (s, z)))
          (μ.prod (volume : Measure V)) := by
        change Integrable G (μ.prod (volume : Measure V))
        exact hGint
      have hswap :
          (∫ s : Real, (∫ z : V, G (s, z)) ∂μ) =
            ∫ z : V, (∫ s : Real, G (s, z) ∂μ) :=
        integral_integral_swap huncurry
      exact hswap.symm
    _ = ∫ s : Real in 0..1, -heatD3Convolution t h v w u (x - s • h) := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      apply integral_congr_ae
      filter_upwards with s
      simpa only [G] using integral_heatD3_path_eq_neg_heatD3Convolution t h v w u x s

omit [CompleteSpace F] in
theorem heatD3Convolution_path_intervalIntegrable_of_bounded
    {t : Real} (ht : 0 < t) (h v w : V)
    (u : BoundedContinuousFunction V F) (x : V) :
    IntervalIntegrable
      (fun s : Real ↦ heatD3Convolution t h v w u (x - s • h)) volume 0 1 := by
  let μ : Measure Real := volume.restrict (Ioc 0 1)
  let G : Real × V → F := fun z ↦
    (-heatD3 t h v w (z.2 + z.1 • (-h))) • u (x - z.2)
  have hGint : Integrable G (μ.prod (volume : Measure V)) := by
    simpa only [G, μ] using heatD3_path_integrable_of_bounded ht h v w u x
  have hneg : Integrable
      (fun s : Real ↦ -heatD3Convolution t h v w u (x - s • h)) μ := by
    refine hGint.integral_prod_left.congr (Eventually.of_forall fun s ↦ ?_)
    simpa only [G] using integral_heatD3_path_eq_neg_heatD3Convolution t h v w u x s
  have hconv : Integrable
      (fun s : Real ↦ heatD3Convolution t h v w u (x - s • h)) μ := by
    refine hneg.neg.congr (Eventually.of_forall fun s ↦ ?_)
    simp
  rw [intervalIntegrable_iff,
    uIoc_of_le (by norm_num : (0 : Real) ≤ 1)]
  change Integrable
    (fun s : Real ↦ heatD3Convolution t h v w u (x - s • h))
    (volume.restrict (Ioc 0 1)) at hconv
  exact hconv

theorem heatD2Convolution_space_sub_norm_le_of_bounded
    {t : Real} (ht : 0 < t) (h v w : V)
    (u : BoundedContinuousFunction V F) (x : V) :
    ‖heatD2Convolution t v w u (x - h) - heatD2Convolution t v w u x‖ ≤
      ‖h‖ * ‖v‖ * ‖w‖ * ‖u‖ * t⁻¹ * (heatScale t)⁻¹ * heatC3 V := by
  let M : Real :=
    ‖h‖ * ‖v‖ * ‖w‖ * ‖u‖ * t⁻¹ * (heatScale t)⁻¹ * heatC3 V
  have hpath := heatD3Convolution_path_intervalIntegrable_of_bounded ht h v w u x
  have hconst : IntervalIntegrable (fun _ : Real ↦ M) volume 0 1 :=
    (continuous_const : Continuous (fun _ : Real ↦ M)).intervalIntegrable
      (μ := volume) 0 1
  rw [heatD2Convolution_space_sub_eq_integral_heatD3Convolution_of_bounded ht]
  calc
    ‖∫ s : Real in 0..1, -heatD3Convolution t h v w u (x - s • h)‖ ≤
        ∫ s : Real in 0..1, ‖-heatD3Convolution t h v w u (x - s • h)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ _s : Real in 0..1, M := by
      refine intervalIntegral.integral_mono (by norm_num) hpath.neg.norm hconst ?_
      intro s
      dsimp only
      rw [norm_neg]
      simpa only [M] using heatD3Convolution_norm_of_bounded ht h v w u (x - s • h)
    _ = M := by simp
    _ = ‖h‖ * ‖v‖ * ‖w‖ * ‖u‖ * t⁻¹ * (heatScale t)⁻¹ * heatC3 V := by
      rfl

def heatD2SupHolderConst (t : Real)
    (u : BoundedContinuousFunction V F) : NNReal :=
  max
    (2 * Real.toNNReal (t⁻¹ * heatC2 V * ‖u‖))
    (Real.toNNReal (‖u‖ * t⁻¹ * (heatScale t)⁻¹ * heatC3 V))

theorem heatD2Convolution_holder_of_norm_le_one
    {alpha : NNReal} (halpha : alpha ≤ 1)
    {t : Real} (ht : 0 < t) (v w : V)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (u : BoundedContinuousFunction V F) :
    HolderWith (heatD2SupHolderConst (V := V) t u) alpha
      (fun x ↦ heatD2Convolution t v w u x) := by
  let B₀ : NNReal := Real.toNNReal (t⁻¹ * heatC2 V * ‖u‖)
  let B₁ : NNReal :=
    Real.toNNReal (‖u‖ * t⁻¹ * (heatScale t)⁻¹ * heatC3 V)
  have hnorm : ∀ x : V, ‖heatD2Convolution t v w u x‖ ≤ B₀ := by
    intro x
    have hraw := heatD2Sup_norm ht v w u x
    have hunit :
        (‖v‖ * ‖w‖ * t⁻¹ * heatC2 V) * ‖u‖ ≤
          t⁻¹ * heatC2 V * ‖u‖ := by
      have hvw : ‖v‖ * ‖w‖ ≤ 1 := by
        exact (mul_le_mul hv hw (norm_nonneg w) (by positivity)).trans_eq (one_mul 1)
      have hcoef : 0 ≤ t⁻¹ * heatC2 V * ‖u‖ := by
        exact mul_nonneg
          (mul_nonneg (inv_nonneg.mpr ht.le) (heatC2_nonneg (V := V)))
          (norm_nonneg u)
      calc
        (‖v‖ * ‖w‖ * t⁻¹ * heatC2 V) * ‖u‖ =
            (‖v‖ * ‖w‖) * (t⁻¹ * heatC2 V * ‖u‖) := by ring
        _ ≤ 1 * (t⁻¹ * heatC2 V * ‖u‖) :=
          mul_le_mul_of_nonneg_right hvw hcoef
        _ = t⁻¹ * heatC2 V * ‖u‖ := one_mul _
    have hraw' : ‖heatD2Convolution t v w u x‖ ≤
        t⁻¹ * heatC2 V * ‖u‖ := by
      simpa only [heatD2Convolution, heatD2Sup, supKernel] using hraw.trans hunit
    exact hraw'.trans (Real.le_coe_toNNReal _)
  have hzero : HolderWith (2 * B₀) 0
      (fun x ↦ heatD2Convolution t v w u x) :=
    holderWith_zero_of_norm_le hnorm
  have hlip : LipschitzWith B₁
      (fun x ↦ heatD2Convolution t v w u x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have hraw := heatD2Convolution_space_sub_norm_le_of_bounded ht (y - x) v w u y
    have hxy : y - (y - x) = x := by abel
    rw [hxy] at hraw
    have hunit :
        ‖y - x‖ * ‖v‖ * ‖w‖ * ‖u‖ * t⁻¹ *
            (heatScale t)⁻¹ * heatC3 V ≤
          (‖u‖ * t⁻¹ * (heatScale t)⁻¹ * heatC3 V) * ‖x - y‖ := by
      rw [norm_sub_rev]
      have hvw : ‖v‖ * ‖w‖ ≤ 1 := by
        exact (mul_le_mul hv hw (norm_nonneg w) (by positivity)).trans_eq (one_mul 1)
      have hcoef : 0 ≤
          ‖x - y‖ * ‖u‖ * t⁻¹ * (heatScale t)⁻¹ * heatC3 V := by
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (norm_nonneg _) (norm_nonneg u))
              (inv_nonneg.mpr ht.le))
            (inv_nonneg.mpr (heatScale_pos ht).le))
          (heatC3_nonneg (V := V))
      calc
        ‖x - y‖ * ‖v‖ * ‖w‖ * ‖u‖ * t⁻¹ *
            (heatScale t)⁻¹ * heatC3 V =
            (‖v‖ * ‖w‖) *
              (‖x - y‖ * ‖u‖ * t⁻¹ * (heatScale t)⁻¹ * heatC3 V) := by
          ring
        _ ≤ 1 * (‖x - y‖ * ‖u‖ * t⁻¹ *
            (heatScale t)⁻¹ * heatC3 V) :=
          mul_le_mul_of_nonneg_right hvw hcoef
        _ = (‖u‖ * t⁻¹ * (heatScale t)⁻¹ * heatC3 V) * ‖x - y‖ := by
          ring
    exact hraw.trans (hunit.trans (by
      unfold B₁
      gcongr
      exact Real.le_coe_toNNReal _))
  have hone : HolderWith B₁ 1
      (fun x ↦ heatD2Convolution t v w u x) := hlip.holderWith
  have hinterp := hzero.of_le_of_le hone bot_le halpha
  simpa only [heatD2SupHolderConst, B₀, B₁] using hinterp

def heatSupSpatialJetConst (t : Real)
    (u : BoundedContinuousFunction V F) : Nat → NNReal
  | 0 => ⟨‖u‖, norm_nonneg u⟩
  | 1 => Real.toNNReal ((heatScale t)⁻¹ * heatC1 V * ‖u‖)
  | _ => Real.toNNReal (t⁻¹ * heatC2 V * ‖u‖)

def heatSupHessianHolderConst (t : Real)
    (u : BoundedContinuousFunction V F) : NNReal :=
  ∑ _β : Fin 2 → Fin (Module.finrank Real V),
    heatD2SupHolderConst (V := V) t u

def heatSupHessianMapHolderConst (t : Real)
    (u : BoundedContinuousFunction V F) : NNReal :=
  ∑ _i : Fin (Module.finrank Real V),
    ∑ _j : Fin (Module.finrank Real V),
      heatD2SupHolderConst (V := V) t u

def heatSupSchauderConst (t : Real)
    (u : BoundedContinuousFunction V F) : NNReal :=
  (∑ j ∈ Finset.range 3, heatSupSpatialJetConst (V := V) t u j) +
    heatSupHessianHolderConst (V := V) t u

omit [CompleteSpace F] in
theorem heatSup_spatialJet_norm_le
    {t : Real} (ht : 0 < t) (u : BoundedContinuousFunction V F)
    {j : Nat} (hj : j ≤ 2) (x : V) :
    ‖iteratedFDeriv Real j (fun z : V ↦ heatSup t u z) x‖ ≤
      heatSupSpatialJetConst (V := V) t u j := by
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  obtain rfl | rfl | rfl := hcases
  · rw [norm_iteratedFDeriv_zero]
    change ‖heatSup t u x‖ ≤ ‖u‖
    exact heatSup_contract ht u x
  · rw [norm_iteratedFDeriv_one, (heatSup_hasFDerivAt ht u x).fderiv]
    change ‖heatSupGradient t u x‖ ≤
      Real.toNNReal ((heatScale t)⁻¹ * heatC1 V * ‖u‖)
    have hnonneg : 0 ≤ (heatScale t)⁻¹ * heatC1 V * ‖u‖ :=
      mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (heatScale_pos ht).le)
          (heatC1_nonneg (V := V)))
        (norm_nonneg u)
    rw [Real.coe_toNNReal _ hnonneg]
    refine ContinuousLinearMap.opNorm_le_bound (𝕜 := Real) (𝕜₂ := Real)
      (heatSupGradient t u x) ?_ ?_
    · exact hnonneg
    · intro v
      rw [heatSupGradient_apply ht]
      have hraw := heatD1Sup_norm ht v u x
      exact hraw.trans_eq (by ring)
  · refine ContinuousMultilinearMap.opNorm_le_bound ?_ ?_
    · change 0 ≤ Real.toNNReal (t⁻¹ * heatC2 V * ‖u‖)
      positivity
    · intro m
      rw [heatSup_iteratedFDeriv_two_apply ht, heatSupHessian_apply ht]
      have hraw := heatD2Sup_norm ht (m 1) (m 0) u x
      have hraw' : ‖heatD2Convolution t (m 1) (m 0) u x‖ ≤
          (‖m 1‖ * ‖m 0‖ * t⁻¹ * heatC2 V) * ‖u‖ := by
        simpa only [heatD2Convolution, heatD2Sup, supKernel] using hraw
      have hnonneg : 0 ≤ t⁻¹ * heatC2 V * ‖u‖ :=
        mul_nonneg
          (mul_nonneg (inv_nonneg.mpr ht.le) (heatC2_nonneg (V := V)))
          (norm_nonneg u)
      calc
        ‖heatD2Convolution t (m 1) (m 0) u x‖ ≤
            (‖m 1‖ * ‖m 0‖ * t⁻¹ * heatC2 V) * ‖u‖ := hraw'
        _ = (t⁻¹ * heatC2 V * ‖u‖) * ∏ i, ‖m i‖ := by
          rw [Fin.prod_univ_two]
          ring
        _ = (heatSupSpatialJetConst (V := V) t u 2 : Real) *
            ∏ i, ‖m i‖ := by
          change (t⁻¹ * heatC2 V * ‖u‖) * ∏ i, ‖m i‖ =
            (Real.toNNReal (t⁻¹ * heatC2 V * ‖u‖) : Real) * ∏ i, ‖m i‖
          rw [Real.coe_toNNReal _ hnonneg]

theorem heatSup_iteratedFDeriv_two_holder
    {alpha : NNReal} (halpha : alpha ≤ 1)
    {t : Real} (ht : 0 < t) (u : BoundedContinuousFunction V F) :
    HolderWith (heatSupHessianHolderConst (V := V) t u) alpha
      (iteratedFDeriv Real 2 (fun z : V ↦ heatSup t u z)) := by
  apply holderWith_continuousMultilinearMap_of_stdOrthonormalBasis
    (C := fun _ ↦ heatD2SupHolderConst (V := V) t u)
  intro β
  have h := heatD2Convolution_holder_of_norm_le_one halpha ht
    ((stdOrthonormalBasis Real V) (β 1))
    ((stdOrthonormalBasis Real V) (β 0))
    (by simp) (by simp) u
  simpa only [heatSupHessianHolderConst,
    heatSup_iteratedFDeriv_two_apply ht, heatSupHessian_apply ht] using h

theorem heatSupHessian_holder
    {alpha : NNReal} (halpha : alpha ≤ 1)
    {t : Real} (ht : 0 < t) (u : BoundedContinuousFunction V F) :
    HolderWith (heatSupHessianMapHolderConst (V := V) t u) alpha
      (heatSupHessian t u) := by
  unfold heatSupHessianMapHolderConst
  apply holderWith_continuousLinearMap_two_of_stdOrthonormalBasis
    (A := heatSupHessian t u)
    (C := fun _ _ ↦ heatD2SupHolderConst (V := V) t u)
  intro i j
  have h := heatD2Convolution_holder_of_norm_le_one halpha ht
    ((stdOrthonormalBasis Real V) j)
    ((stdOrthonormalBasis Real V) i)
    (by simp) (by simp) u
  simpa only [heatSupHessian_apply ht] using h

theorem heatSup_contDiff_two
    {t : Real} (ht : 0 < t) (u : BoundedContinuousFunction V F) :
    ContDiff Real 2 (fun x : V ↦ heatSup t u x) := by
  have hhess : Continuous (heatSupHessian t u) :=
    (heatSupHessian_holder (alpha := 1) le_rfl ht u).continuous (by norm_num)
  have hgrad : ContDiff Real 1 (heatSupGradient t u) :=
    contDiff_one_iff_hasFDerivAt.mpr
      ⟨heatSupHessian t u, hhess, heatSupGradient_hasFDerivAt ht u⟩
  exact (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨heatSupGradient t u, hgrad, heatSup_hasFDerivAt ht u⟩

theorem heatSup_schauder_estimate
    {alpha : NNReal} (halpha : alpha ≤ 1)
    {t : Real} (ht : 0 < t) (u : BoundedContinuousFunction V F) :
    eContDiffHolderGaugeOn 2 alpha Set.univ
      (fun x : V ↦ heatSup t u x) ≤
      heatSupSchauderConst (V := V) t u := by
  have h := eContDiffHolderGaugeOn_le
    (heatSupSpatialJetConst (V := V) t u)
    (heatSupHessianHolderConst (V := V) t u)
    (fun j hj x _ ↦ heatSup_spatialJet_norm_le ht u hj x)
    ((heatSup_iteratedFDeriv_two_holder halpha ht u).holderOnWith
      Set.univ).holderWith
  simpa only [heatSupSchauderConst, ENNReal.coe_add,
    ENNReal.ofNNReal_finsetSum] using h

omit [CompleteSpace F] in
theorem heatScaled_integrable (t : Real)
    (u : BoundedContinuousFunction V F) (x : V) :
    Integrable (fun z : V ↦
      baseHeat z • u (x - heatScale t • z)) := by
  refine ((baseHeat_int (V := V)).norm.mul_const ‖u‖).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold baseHeat heatScale
    fun_prop
  · filter_upwards with z
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (baseHeat_nonneg z)]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _)
        (baseHeat_nonneg z)

omit [CompleteSpace F] in
theorem heatScaled_space_sub_norm_le_of_holder
    {alpha K : NNReal} (t : Real)
    (u : BoundedContinuousFunction V F) (hu : HolderWith K alpha u)
    (x y : V) :
    ‖heatScaled t u x - heatScaled t u y‖ ≤
      (K : Real) * dist x y ^ (alpha : Real) := by
  have heq : heatScaled t u x - heatScaled t u y =
      ∫ z : V, baseHeat z •
        (u (x - heatScale t • z) - u (y - heatScale t • z)) := by
    unfold heatScaled
    rw [← integral_sub (heatScaled_integrable t u x)
      (heatScaled_integrable t u y)]
    apply integral_congr_ae
    filter_upwards with z
    rw [smul_sub]
  rw [heq]
  have hmajor : Integrable
      (fun z : V ↦ ((K : Real) * dist x y ^ (alpha : Real)) * baseHeat z) :=
    (baseHeat_int (V := V)).const_mul
      ((K : Real) * dist x y ^ (alpha : Real))
  calc
    ‖∫ z : V, baseHeat z •
        (u (x - heatScale t • z) - u (y - heatScale t • z))‖ ≤
        ∫ z : V,
          ((K : Real) * dist x y ^ (alpha : Real)) * baseHeat z := by
      apply norm_integral_le_of_norm_le hmajor
      filter_upwards with z
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (baseHeat_nonneg z)]
      have hdist : dist (x - heatScale t • z)
          (y - heatScale t • z) = dist x y := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        abel
      calc
        baseHeat z *
            ‖u (x - heatScale t • z) - u (y - heatScale t • z)‖ ≤
            baseHeat z *
              ((K : Real) * dist x y ^ (alpha : Real)) := by
          rw [← dist_eq_norm, ← hdist]
          exact mul_le_mul_of_nonneg_left
            (hu.dist_le _ _) (baseHeat_nonneg z)
        _ = ((K : Real) * dist x y ^ (alpha : Real)) * baseHeat z := by
          ring
    _ = (K : Real) * dist x y ^ (alpha : Real) := by
      rw [integral_const_mul, integral_baseHeat, mul_one]

omit [CompleteSpace F] in
theorem heatScaled_time_sub_norm_le_of_holder
    {alpha K : NNReal} (halpha : alpha ≤ 1)
    (u : BoundedContinuousFunction V F) (hu : HolderWith K alpha u)
    (t s : Real) (x : V) :
    ‖heatScaled t u x - heatScaled s u x‖ ≤
      (K : Real) * |heatScale t - heatScale s| ^ (alpha : Real) *
        heatC0Holder (V := V) alpha := by
  have heq : heatScaled t u x - heatScaled s u x =
      ∫ z : V, baseHeat z •
        (u (x - heatScale t • z) - u (x - heatScale s • z)) := by
    unfold heatScaled
    rw [← integral_sub (heatScaled_integrable t u x)
      (heatScaled_integrable s u x)]
    apply integral_congr_ae
    filter_upwards with z
    rw [smul_sub]
  rw [heq]
  let A : Real := (K : Real) *
    |heatScale t - heatScale s| ^ (alpha : Real)
  have hA : 0 ≤ A := mul_nonneg K.coe_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hmajor : Integrable
      (fun z : V ↦ A * baseHeatHolder alpha z) :=
    (baseHeatHolder_int (V := V) halpha).const_mul A
  calc
    ‖∫ z : V, baseHeat z •
        (u (x - heatScale t • z) - u (x - heatScale s • z))‖ ≤
        ∫ z : V, A * baseHeatHolder alpha z := by
      apply norm_integral_le_of_norm_le hmajor
      filter_upwards with z
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (baseHeat_nonneg z)]
      have hdist : dist (x - heatScale t • z)
          (x - heatScale s • z) =
          |heatScale t - heatScale s| * ‖z‖ := by
        rw [dist_eq_norm]
        have heq' :
            (x - heatScale t • z) - (x - heatScale s • z) =
              (heatScale s - heatScale t) • z := by
          module
        rw [heq', norm_smul, Real.norm_eq_abs, abs_sub_comm]
      calc
        baseHeat z *
            ‖u (x - heatScale t • z) - u (x - heatScale s • z)‖ ≤
            baseHeat z * ((K : Real) *
              (|heatScale t - heatScale s| * ‖z‖) ^
                (alpha : Real)) := by
          rw [← dist_eq_norm, ← hdist]
          exact mul_le_mul_of_nonneg_left
            (hu.dist_le _ _) (baseHeat_nonneg z)
        _ = A * baseHeatHolder alpha z := by
          rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
          unfold A baseHeatHolder
          ring
    _ = A * heatC0Holder (V := V) alpha := by
      rw [integral_const_mul]
      rfl
    _ = (K : Real) * |heatScale t - heatScale s| ^ (alpha : Real) *
        heatC0Holder (V := V) alpha := by rfl

theorem abs_heatScale_sub_heatScale_le
    {t s : Real} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |heatScale t - heatScale s| ≤ Real.sqrt |t - s| := by
  wlog hst : s ≤ t generalizing t s
  · rw [abs_sub_comm (heatScale t), abs_sub_comm t]
    exact this hs ht (le_of_not_ge hst)
  have hsqrt : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt hst
  have hleft : 0 ≤ Real.sqrt t - Real.sqrt s := sub_nonneg.mpr hsqrt
  have hright : 0 ≤ Real.sqrt (t - s) := Real.sqrt_nonneg _
  have hmul : (Real.sqrt s) ^ 2 ≤ Real.sqrt s * Real.sqrt t := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg s)
  have hsquare : (Real.sqrt t - Real.sqrt s) ^ 2 ≤
      (Real.sqrt (t - s)) ^ 2 := by
    calc
      (Real.sqrt t - Real.sqrt s) ^ 2 =
          (Real.sqrt t) ^ 2 + (Real.sqrt s) ^ 2 -
            2 * (Real.sqrt s * Real.sqrt t) := by ring
      _ =
          t + s - 2 * (Real.sqrt s * Real.sqrt t) := by
        rw [Real.sq_sqrt ht, Real.sq_sqrt hs]
      _ ≤ t - s := by
        rw [Real.sq_sqrt hs] at hmul
        nlinarith
      _ = (Real.sqrt (t - s)) ^ 2 := by
        rw [Real.sq_sqrt (sub_nonneg.mpr hst)]
  unfold heatScale
  rw [abs_of_nonneg (sub_nonneg.mpr hsqrt),
    abs_of_nonneg (sub_nonneg.mpr hst)]
  exact (sq_le_sq₀ hleft hright).mp hsquare

def heatScaledParabolicHolderConst
    (alpha K : NNReal) : NNReal :=
  K * (1 + Real.toNNReal (heatC0Holder (V := V) alpha))

omit [CompleteSpace F] in
theorem heatScaled_parabolic_sub_norm_le_of_holder
    {alpha K : NNReal} (halpha : alpha ≤ 1)
    (u : BoundedContinuousFunction V F) (hu : HolderWith K alpha u)
    {t s : Real} (ht : 0 ≤ t) (hs : 0 ≤ s) (x y : V) :
    ‖heatScaled t u x - heatScaled s u y‖ ≤
      (heatScaledParabolicHolderConst (V := V) alpha K : Real) *
        dist (parabolicPoint t x) (parabolicPoint s y) ^ (alpha : Real) := by
  let D : Real := dist (parabolicPoint t x) (parabolicPoint s y)
  have hspace : dist x y ≤ D := by
    unfold D
    rw [dist_parabolicPoint]
    exact le_max_right _ _
  have htime : |heatScale t - heatScale s| ≤ D := by
    refine (abs_heatScale_sub_heatScale_le ht hs).trans ?_
    unfold D
    rw [dist_parabolicPoint, Real.sqrt_eq_rpow]
    exact le_max_left _ _
  have hspacePow : dist x y ^ (alpha : Real) ≤ D ^ (alpha : Real) :=
    Real.rpow_le_rpow dist_nonneg hspace alpha.coe_nonneg
  have htimePow : |heatScale t - heatScale s| ^ (alpha : Real) ≤
      D ^ (alpha : Real) :=
    Real.rpow_le_rpow (abs_nonneg _) htime alpha.coe_nonneg
  have hC0 : 0 ≤ heatC0Holder (V := V) alpha :=
    heatC0Holder_nonneg alpha
  calc
    ‖heatScaled t u x - heatScaled s u y‖ ≤
        ‖heatScaled t u x - heatScaled t u y‖ +
          ‖heatScaled t u y - heatScaled s u y‖ := by
      have hsplit : heatScaled t u x - heatScaled s u y =
          (heatScaled t u x - heatScaled t u y) +
            (heatScaled t u y - heatScaled s u y) := by abel
      rw [hsplit]
      exact norm_add_le _ _
    _ ≤ (K : Real) * dist x y ^ (alpha : Real) +
        (K : Real) * |heatScale t - heatScale s| ^ (alpha : Real) *
          heatC0Holder (V := V) alpha :=
      add_le_add
        (heatScaled_space_sub_norm_le_of_holder t u hu x y)
        (heatScaled_time_sub_norm_le_of_holder halpha u hu t s y)
    _ ≤ (K : Real) * D ^ (alpha : Real) +
        (K : Real) * D ^ (alpha : Real) *
          heatC0Holder (V := V) alpha := by
      gcongr
    _ = (heatScaledParabolicHolderConst (V := V) alpha K : Real) *
        D ^ (alpha : Real) := by
      unfold heatScaledParabolicHolderConst
      push_cast
      rw [Real.coe_toNNReal _ hC0]
      ring

omit [CompleteSpace F] in
theorem heatScaled_parabolic_holder
    {alpha K : NNReal} (halpha : alpha ≤ 1)
    (u : BoundedContinuousFunction V F) (hu : HolderWith K alpha u) :
    HolderWith (heatScaledParabolicHolderConst (V := V) alpha K) alpha
      ((parabolicCylinder (Ici (0 : Real)) Set.univ).domRestrict
        (fun p ↦ heatScaled p.time u p.space)) := by
  intro p q
  rw [edist_dist, edist_dist]
  have hreal := heatScaled_parabolic_sub_norm_le_of_holder halpha u hu
    p.2.1 q.2.1 p.1.space q.1.space
  rw [← dist_eq_norm] at hreal
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity :
      0 ≤ (heatScaledParabolicHolderConst (V := V) alpha K : Real)),
    ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg alpha.coe_nonneg,
    Subtype.dist_eq, parabolicPoint_time_space,
    parabolicPoint_time_space]

omit [CompleteSpace F] in
theorem heatSup_parabolic_holder
    {alpha K : NNReal} (halpha : alpha ≤ 1)
    (u : BoundedContinuousFunction V F) (hu : HolderWith K alpha u) :
    HolderWith (heatScaledParabolicHolderConst (V := V) alpha K) alpha
      ((parabolicCylinder (Ioi (0 : Real)) Set.univ).domRestrict
        (fun p ↦ heatSup p.time u p.space)) := by
  have hscaled := heatScaled_parabolic_holder (V := V) halpha u hu
  rw [HolderWith.restrict_iff] at hscaled ⊢
  intro p hp q hq
  have hp_pos : 0 < p.time := by simpa only [mem_Ioi] using hp.1
  have hq_pos : 0 < q.time := by simpa only [mem_Ioi] using hq.1
  have hp0 : p.time ∈ Ici (0 : Real) := by
    simpa only [mem_Ici] using hp_pos.le
  have hq0 : q.time ∈ Ici (0 : Real) := by
    simpa only [mem_Ici] using hq_pos.le
  have h := hscaled p ⟨hp0, hp.2⟩ q ⟨hq0, hq.2⟩
  change edist (heatSup p.time u p.space) (heatSup q.time u q.space) ≤ _
  rw [heatSup_scaled hp_pos u p.space,
    heatSup_scaled hq_pos u q.space]
  exact h

omit [CompleteSpace F] in
theorem heatSup_fderiv_eq
    {t : Real} (ht : 0 < t)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x) (x : V) :
    fderiv Real (fun y : V ↦ heatSup t u y) x = heatSup t du x := by
  have hscaled := heatScaled_space t u du hu x
  have hfun : (fun y : V ↦ heatSup t u y) =
      fun y : V ↦ heatScaled t u y := by
    funext y
    exact heatSup_scaled ht u y
  rw [hfun, hscaled.fderiv, ← heatSup_scaled ht du x]

omit [CompleteSpace F] in
theorem heatSup_hessianCurryEquiv_iteratedFDeriv_two
    {t : Real} (ht : 0 < t)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V,
      HasFDerivAt (du : V → V →L[Real] F) (d2u x) x) (x : V) :
    hessianCurryEquiv V F
        (iteratedFDeriv Real 2 (fun y : V ↦ heatSup t u y) x) =
      heatSup t d2u x := by
  have hfd : fderiv Real (fun y : V ↦ heatSup t u y) =
      fun y : V ↦ heatSup t du y := by
    funext y
    exact heatSup_fderiv_eq ht u du hu y
  ext v w
  simp only [hessianCurryEquiv, LinearIsometryEquiv.trans_apply,
    continuousMultilinearCurryFin1_apply,
    continuousMultilinearCurryRightEquiv_apply', iteratedFDeriv_two_apply]
  rw [hfd, heatSup_fderiv_eq ht du d2u hdu x]
  rfl

theorem heatSup_parabolicLaplacian_eq
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V,
      HasFDerivAt (du : V → V →L[Real] F) (d2u x) x)
    (p : ParabolicPoint V) (ht : 0 < p.time) :
    parabolicLaplacian (fun t x ↦ heatSup t u x) p =
      heatSup p.time (coreLap d2u) p.space := by
  unfold parabolicLaplacian parabolicSpatialJet
  rw [heatSup_hessianCurryEquiv_iteratedFDeriv_two ht u du d2u hu hdu]
  unfold heatSup supKernel
  rw [← (lapEval (V := V) (F := F)).integral_comp_comm
    (supKernel_int (heatKernel_int ht) d2u p.space)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [map_smul, coreLap, BoundedContinuousFunction.coe_mk]

omit [CompleteSpace F] in
theorem heatSup_parabolicTimeDerivative_eq
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V,
      HasFDerivAt (du : V → V →L[Real] F) (d2u x) x)
    (p : ParabolicPoint V) (ht : 0 < p.time) :
    parabolicTimeDerivative (fun t x ↦ heatSup t u x) p =
      heatSup p.time (coreLap d2u) p.space := by
  unfold parabolicTimeDerivative
  rw [(heatSup_time ht u du d2u hu hdu p.space).hasFDerivAt.fderiv]
  simp

theorem heatSup_parabolicTimeDerivative_eq_laplacian
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V,
      HasFDerivAt (du : V → V →L[Real] F) (d2u x) x)
    (p : ParabolicPoint V) (ht : 0 < p.time) :
    parabolicTimeDerivative (fun t x ↦ heatSup t u x) p =
      parabolicLaplacian (fun t x ↦ heatSup t u x) p := by
  rw [heatSup_parabolicTimeDerivative_eq u du d2u hu hdu p ht,
    heatSup_parabolicLaplacian_eq u du d2u hu hdu p ht]

theorem heatDuhamel_parabolicLaplacian_eq_heatLapDuhamel
    {alpha K B : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    (p : ParabolicPoint V) (ht : 0 < p.time)
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ s ∈ Icc (0 : Real) p.time, ‖f s‖ ≤ B)
    (hf : ∀ s ∈ Icc (0 : Real) p.time, HolderWith K alpha (f s))
    (hmeas0 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real ↦ heatSup (p.time - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) p.time)))
    (hmeas1 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real ↦ heatSupGradient (p.time - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) p.time)))
    (hmeas2 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real ↦ heatSupHessian (p.time - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) p.time))) :
    parabolicLaplacian (fun t x ↦ heatDuhamel t f x) p =
      heatLapDuhamel p.time (fun s ↦ f s) p.space := by
  unfold parabolicLaplacian parabolicSpatialJet
  rw [heatDuhamel_hessianCurryEquiv_iteratedFDeriv_two
    halpha0 halpha1 ht f hbound hf hmeas0 hmeas1 hmeas2]
  rw [lapEval_apply]
  unfold heatLapDuhamel
  apply Finset.sum_congr rfl
  intro i _hi
  exact heatDuhamelHessian_apply halpha0 halpha1 ht f hbound hf hmeas1 hmeas2
    p.space ((stdOrthonormalBasis Real V) i)
      ((stdOrthonormalBasis Real V) i)

theorem heatDuhamel_parabolicTimeDerivative_eq_source_add_laplacian
    {alpha K B : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {S : Real} (p : ParabolicPoint V) (hp : p.time ∈ Ioo (0 : Real) S)
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ r ∈ Icc (0 : Real) S, ‖f r‖ ≤ B)
    (hsource : HolderWith K alpha
      ((parabolicCylinder (Icc (0 : Real) S) Set.univ).domRestrict
        (fun q ↦ f q.time q.space))) :
    parabolicTimeDerivative (fun t x ↦ heatDuhamel t f x) p =
      f p.time p.space + parabolicLaplacian (fun t x ↦ heatDuhamel t f x) p := by
  have htIoc : p.time ∈ Ioc (0 : Real) S := ⟨hp.1, hp.2.le⟩
  have hf : ∀ r ∈ Icc (0 : Real) S, HolderWith K alpha (f r) :=
    fun r hr ↦ holderWith_slice_of_parabolicCylinder
      (f := fun s x ↦ f s x) hsource hr
  have hsource' : HolderWith K alpha
      ((parabolicCylinder (Ioc (0 : Real) S) Set.univ).domRestrict
        (fun q ↦ f q.time q.space)) := by
    rw [HolderWith.restrict_iff] at hsource ⊢
    exact hsource.mono fun q hq ↦ ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩
  have hbound' : ∀ r ∈ Icc (0 : Real) p.time, ‖f r‖ ≤ B := by
    intro r hr
    exact hbound r ⟨hr.1, hr.2.trans hp.2.le⟩
  have hf' : ∀ r ∈ Icc (0 : Real) p.time,
      HolderWith K alpha (f r) := by
    intro r hr
    exact hf r ⟨hr.1, hr.2.trans hp.2.le⟩
  have hmeas0 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real ↦ heatSup (p.time - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) p.time)) :=
    fun z ↦ heatSup_timeSource_aestronglyMeasurable_of_parabolic_holder
      halpha0 htIoc f hsource z
  have hmeas1 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real ↦ heatSupGradient (p.time - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) p.time)) :=
    fun z ↦ heatSupGradient_timeSource_aestronglyMeasurable_of_parabolic_holder
      halpha0 htIoc f hsource z
  have hmeas2All : ∀ q ∈ Ioc (0 : Real) S, ∀ z : V,
      AEStronglyMeasurable
        (fun s : Real ↦ heatSupHessian (q - s) (f s) z)
        (volume.restrict (uIoc (0 : Real) q)) :=
    fun q hq z ↦
      heatSupHessian_timeSource_aestronglyMeasurable_of_parabolic_holder
        halpha0 hq f hsource z
  have hmeas2 : ∀ z : V, AEStronglyMeasurable
      (fun s : Real ↦ heatSupHessian (p.time - s) (f s) z)
      (volume.restrict (uIoc (0 : Real) p.time)) :=
    hmeas2All p.time htIoc
  have htime := heatDuhamel_time halpha0 halpha1 hp f hf hsource'
    hmeas2All p.space
  have htimeEq : parabolicTimeDerivative (fun t x ↦ heatDuhamel t f x) p =
      f p.time p.space + heatLapDuhamel p.time (fun s ↦ f s) p.space := by
    unfold parabolicTimeDerivative
    rw [htime.hasFDerivAt.fderiv]
    simp only [heatDuhamelTimeDerivativeField, heatDuhamelTimeDerivative,
      parabolicPoint_time, parabolicPoint_space,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [htimeEq, heatDuhamel_parabolicLaplacian_eq_heatLapDuhamel
    halpha0 halpha1.le p hp.1 f hbound' hf' hmeas0 hmeas1 hmeas2]

def heatSupParabolicSchauderConst
    (alpha B0 B1 B2 K2 : NNReal) : NNReal :=
  B0 + B1 + B2 + Module.finrank Real V * B2 +
    heatScaledParabolicHolderConst (V := V) alpha K2 +
      heatScaledParabolicHolderConst (V := V) alpha
        (Module.finrank Real V * K2)

omit [CompleteSpace F] in
theorem heatSup_parabolic_schauder_estimate
    {alpha B0 B1 B2 K2 : NNReal} (halpha : alpha ≤ 1)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V,
      HasFDerivAt (du : V → V →L[Real] F) (d2u x) x)
    (hB0 : ‖u‖ ≤ B0) (hB1 : ‖du‖ ≤ B1) (hB2 : ‖d2u‖ ≤ B2)
    (hK2 : HolderWith K2 alpha d2u) :
    eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Ioi (0 : Real)) Set.univ)
      (fun t x ↦ heatSup t u x) ≤
        heatSupParabolicSchauderConst (V := V) alpha B0 B1 B2 K2 := by
  let Q : Set (ParabolicPoint V) :=
    parabolicCylinder (Ioi (0 : Real)) Set.univ
  let w : Real → V → F := fun t x ↦ heatSup t u x
  let Cspatial : Nat → NNReal
    | 0 => B0
    | 1 => B1
    | _ => B2
  have hspatial : ∀ j < 3, ∀ p ∈ Q,
      ‖parabolicSpatialJet j w p‖ ≤ Cspatial j := by
    intro j hj p hp
    have ht : 0 < p.time := hp.1
    interval_cases j
    · unfold parabolicSpatialJet w
      rw [norm_iteratedFDeriv_zero]
      exact (heatSup_contract ht u p.space).trans hB0
    · unfold parabolicSpatialJet w
      rw [norm_iteratedFDeriv_one, heatSup_fderiv_eq ht u du hu p.space]
      exact (heatSup_contract ht du p.space).trans hB1
    · unfold parabolicSpatialJet w
      rw [← (hessianCurryEquiv V F).norm_map,
        heatSup_hessianCurryEquiv_iteratedFDeriv_two ht u du d2u hu hdu]
      exact (heatSup_contract ht d2u p.space).trans hB2
  have htime : ∀ p ∈ Q,
      ‖parabolicTimeDerivative w p‖ ≤
        ((Module.finrank Real V : NNReal) * B2 : NNReal) := by
    intro p hp
    have ht : 0 < p.time := hp.1
    rw [heatSup_parabolicTimeDerivative_eq u du d2u hu hdu p ht]
    calc
      ‖heatSup p.time (coreLap d2u) p.space‖ ≤ ‖coreLap d2u‖ :=
        heatSup_contract ht (coreLap d2u) p.space
      _ ≤ Module.finrank Real V * ‖d2u‖ := coreLap_norm_le d2u
      _ ≤ Module.finrank Real V * B2 :=
        mul_le_mul_of_nonneg_left hB2 (Nat.cast_nonneg _)
      _ = ((Module.finrank Real V : NNReal) * B2 : NNReal) := by
        simp only [NNReal.coe_mul, NNReal.coe_natCast]
  have hspatialHolder : HolderWith
      (heatScaledParabolicHolderConst (V := V) alpha K2) alpha
      (Q.domRestrict (parabolicSpatialJet 2 w)) := by
    have hraw := heatSup_parabolic_holder (V := V) halpha d2u hK2
    have hcomp := (hessianCurryEquiv V F).symm.lipschitzWith.holderWith.comp hraw
    have hcomp' : HolderWith
        (heatScaledParabolicHolderConst (V := V) alpha K2) alpha
        ((hessianCurryEquiv V F).symm ∘
          Q.domRestrict (fun p ↦ heatSup p.time d2u p.space)) := by
      simpa only [Q, NNReal.coe_one, NNReal.rpow_one, one_mul] using hcomp
    convert hcomp' using 1
    funext p
    apply (hessianCurryEquiv V F).injective
    simp only [Function.comp_apply, Set.domRestrict_apply,
      LinearIsometryEquiv.apply_symm_apply]
    exact heatSup_hessianCurryEquiv_iteratedFDeriv_two p.2.1
      u du d2u hu hdu p.1.space
  have htimeHolder : HolderWith
      (heatScaledParabolicHolderConst (V := V) alpha
        (Module.finrank Real V * K2)) alpha
      (Q.domRestrict (parabolicTimeDerivative w)) := by
    have hlap := coreLap_holder d2u hK2
    have hraw := heatSup_parabolic_holder (V := V) halpha (coreLap d2u) hlap
    convert hraw using 1
    funext p
    exact heatSup_parabolicTimeDerivative_eq u du d2u hu hdu p.1 p.2.1
  have hresult := eParabolicC2HolderGaugeOn_le Cspatial
    (Module.finrank Real V * B2)
    (heatScaledParabolicHolderConst (V := V) alpha K2)
    (heatScaledParabolicHolderConst (V := V) alpha
      (Module.finrank Real V * K2))
    hspatial htime hspatialHolder htimeHolder
  unfold heatSupParabolicSchauderConst
  simpa only [Q, w, Cspatial, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, ENNReal.coe_add, ENNReal.coe_mul,
    NNReal.coe_natCast] using hresult

omit [CompleteSpace F] in
theorem heatSup_parabolic_schauder_estimate_nnnorm
    {alpha K2 : NNReal} (halpha : alpha ≤ 1)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[Real] F))
    (d2u : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V,
      HasFDerivAt (du : V → V →L[Real] F) (d2u x) x)
    (hK2 : HolderWith K2 alpha d2u) :
    eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Ioi (0 : Real)) Set.univ)
      (fun t x ↦ heatSup t u x) ≤
        heatSupParabolicSchauderConst (V := V) alpha
          ‖u‖₊ ‖du‖₊ ‖d2u‖₊ K2 := by
  apply heatSup_parabolic_schauder_estimate halpha u du d2u hu hdu
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact hK2

def heatSolution
    (u0 : BoundedContinuousFunction V F)
    (f : Real → BoundedContinuousFunction V F) : Real → V → F :=
  fun t x ↦ heatSup t u0 x + heatDuhamel t f x

theorem heatSolution_parabolicTimeDerivative_eq_source_add_laplacian
    {alpha K B : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {S : Real} (p : ParabolicPoint V) (hp : p.time ∈ Ioo (0 : Real) S)
    (u0 : BoundedContinuousFunction V F)
    (du0 : BoundedContinuousFunction V (V →L[Real] F))
    (d2u0 : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu0 : ∀ x : V, HasFDerivAt (u0 : V → F) (du0 x) x)
    (hdu0 : ∀ x : V,
      HasFDerivAt (du0 : V → V →L[Real] F) (d2u0 x) x)
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ r ∈ Icc (0 : Real) S, ‖f r‖ ≤ B)
    (hsource : HolderWith K alpha
      ((parabolicCylinder (Icc (0 : Real) S) Set.univ).domRestrict
        (fun q ↦ f q.time q.space))) :
    parabolicTimeDerivative (heatSolution u0 f) p =
      f p.time p.space + parabolicLaplacian (heatSolution u0 f) p := by
  let uh : Real → V → F := fun t x ↦ heatSup t u0 x
  let uf : Real → V → F := fun t x ↦ heatDuhamel t f x
  have hpQ : p ∈ parabolicCylinder (Ioc (0 : Real) p.time) Set.univ :=
    ⟨⟨hp.1, le_rfl⟩, Set.mem_univ p.space⟩
  have huhSpatial : ContDiffAt Real 2 (uh p.time) p.space :=
    (heatSup_contDiff_two hp.1 u0).contDiffAt
  have huhTime : DifferentiableAt Real (fun t ↦ uh t p.space) p.time :=
    (heatSup_time hp.1 u0 du0 d2u0 hu0 hdu0 p.space).differentiableAt
  have huf := (heatDuhamel_isParabolicC2HolderOn
    halpha0 halpha1 hp.1.le hp.2 f hbound hsource).1
  have hufSpatial : ContDiffAt Real 2 (uf p.time) p.space :=
    huf.1 p hpQ
  have hufTime : DifferentiableAt Real (fun t ↦ uf t p.space) p.time :=
    huf.2 p hpQ
  change parabolicTimeDerivative (fun t x ↦ uh t x + uf t x) p =
    f p.time p.space +
      parabolicLaplacian (fun t x ↦ uh t x + uf t x) p
  rw [parabolicTimeDerivative_add uh uf p huhTime hufTime,
    parabolicLaplacian_add uh uf p huhSpatial hufSpatial,
    heatSup_parabolicTimeDerivative_eq_laplacian
      u0 du0 d2u0 hu0 hdu0 p hp.1,
    heatDuhamel_parabolicTimeDerivative_eq_source_add_laplacian
      halpha0 halpha1 p hp f hbound hsource]
  abel

theorem heatSolution_parabolicTimeDerivative_sub_laplacian
    {alpha K B : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {S : Real} (p : ParabolicPoint V) (hp : p.time ∈ Ioo (0 : Real) S)
    (u0 : BoundedContinuousFunction V F)
    (du0 : BoundedContinuousFunction V (V →L[Real] F))
    (d2u0 : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu0 : ∀ x : V, HasFDerivAt (u0 : V → F) (du0 x) x)
    (hdu0 : ∀ x : V,
      HasFDerivAt (du0 : V → V →L[Real] F) (d2u0 x) x)
    (f : Real → BoundedContinuousFunction V F)
    (hbound : ∀ r ∈ Icc (0 : Real) S, ‖f r‖ ≤ B)
    (hsource : HolderWith K alpha
      ((parabolicCylinder (Icc (0 : Real) S) Set.univ).domRestrict
        (fun q ↦ f q.time q.space))) :
    parabolicTimeDerivative (heatSolution u0 f) p -
        parabolicLaplacian (heatSolution u0 f) p =
      f p.time p.space := by
  rw [heatSolution_parabolicTimeDerivative_eq_source_add_laplacian
    halpha0 halpha1 p hp u0 du0 d2u0 hu0 hdu0 f hbound hsource]
  abel

def heatSolutionSchauderConst
    (alpha B0 B1 B2 K2 Kf Bf : NNReal) (T : Real) : NNReal :=
  heatSupParabolicSchauderConst (V := V) alpha B0 B1 B2 K2 +
    heatPotentialSchauderConst (V := V) alpha Kf Bf Kf T

theorem heatSolution_parabolic_schauder_estimate
    {alpha B0 B1 B2 K2 Kf Bf : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {S T : Real} (hT : 0 ≤ T) (hTS : T < S)
    (u0 : BoundedContinuousFunction V F)
    (du0 : BoundedContinuousFunction V (V →L[Real] F))
    (d2u0 : BoundedContinuousFunction V (V →L[Real] V →L[Real] F))
    (hu0 : ∀ x : V, HasFDerivAt (u0 : V → F) (du0 x) x)
    (hdu0 : ∀ x : V,
      HasFDerivAt (du0 : V → V →L[Real] F) (d2u0 x) x)
    (hB0 : ‖u0‖ ≤ B0) (hB1 : ‖du0‖ ≤ B1) (hB2 : ‖d2u0‖ ≤ B2)
    (hK2 : HolderWith K2 alpha d2u0)
    (f : Real → BoundedContinuousFunction V F)
    (hBf : ∀ r ∈ Icc (0 : Real) S, ‖f r‖ ≤ Bf)
    (hKf : HolderWith Kf alpha
      ((parabolicCylinder (Icc (0 : Real) S) Set.univ).domRestrict
        (fun p ↦ f p.time p.space))) :
    eParabolicC2HolderGaugeOn alpha
      (parabolicCylinder (Ioc (0 : Real) T) Set.univ)
      (heatSolution u0 f) ≤
        heatSolutionSchauderConst (V := V)
          alpha B0 B1 B2 K2 Kf Bf T := by
  let Q : Set (ParabolicPoint V) :=
    parabolicCylinder (Ioc (0 : Real) T) Set.univ
  let uh : Real → V → F := fun t x ↦ heatSup t u0 x
  let uf : Real → V → F := fun t x ↦ heatDuhamel t f x
  have hQ : Q ⊆ parabolicCylinder (Ioi (0 : Real)) Set.univ := by
    intro p hp
    exact ⟨hp.1.1, hp.2⟩
  have huhGauge : eParabolicC2HolderGaugeOn alpha Q uh ≤
      heatSupParabolicSchauderConst (V := V) alpha B0 B1 B2 K2 := by
    exact (eParabolicC2HolderGaugeOn_mono hQ alpha uh).trans
      (heatSup_parabolic_schauder_estimate halpha1.le
        u0 du0 d2u0 hu0 hdu0 hB0 hB1 hB2 hK2)
  have hufGauge : eParabolicC2HolderGaugeOn alpha Q uf ≤
      heatPotentialSchauderConst (V := V) alpha Kf Bf Kf T :=
    heatDuhamel_schauder_estimate_of_parabolic_holder
      halpha0 halpha1 hT hTS f hBf hKf
  have huh : IsParabolicC2On Q uh := by
    constructor
    · intro p hp
      exact (heatSup_contDiff_two hp.1.1 u0).contDiffAt
    · intro p hp
      exact (heatSup_time hp.1.1 u0 du0 d2u0 hu0 hdu0 p.space).differentiableAt
  have huf : IsParabolicC2On Q uf :=
    (heatDuhamel_isParabolicC2HolderOn
      halpha0 halpha1 hT hTS f hBf hKf).1
  have hadd := eParabolicC2HolderGaugeOn_add_le alpha Q uh uf huh huf
  unfold heatSolutionSchauderConst
  exact hadd.trans (add_le_add huhGauge hufGauge)

end DifferentialGeometry.Analysis.Parabolic.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatSemigroup/Schauder.lean ======

-- ====== begin DifferentialGeometry/Analysis/Schauder/Holder/DerivativeLimit.lean ======
section


noncomputable section
open Set Filter
open scoped Topology NNReal
namespace DifferentialGeometry.Analysis.Schauder

private theorem derivative_uniform_cauchy
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    (hα : 0 < α) (hf : ∀ i, Differentiable ℝ (f i))
    (hD : ∀ i, HolderWith C α (fderiv ℝ (f i)))
    (hu : TendstoUniformly f u l) :
    UniformCauchySeqOn (fun i => fderiv ℝ (f i)) l univ := by
  intro s hs
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_uniformity_dist.mp hs
  have hlim : Tendsto (fun δ : ℝ => (C + C : ℝ≥0) * δ ^ (α : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using tendsto_const_nhds.mul
      ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero
        (show 0 < (α : ℝ) from hα))
  obtain ⟨δ, hδ, hδsmall⟩ := (eventually_mem_nhdsWithin.and
    (hlim.eventually (gt_mem_nhds (half_pos hε)))).exists
  change 0 < δ at hδ
  have hsmall := (Metric.tendstoUniformly_iff.mp hu) (ε * δ / 16) (by positivity)
  filter_upwards [hsmall.prod_mk hsmall] with p hp
  intro x _
  apply hεs
  change dist (fderiv ℝ (f p.1) x) (fderiv ℝ (f p.2) x) < ε
  have hsub : ∀ z, ‖(f p.1 - f p.2) z‖ ≤ ε * δ / 8 := by
    intro z
    have hh := dist_triangle (f p.1 z) (u z) (f p.2 z)
    have h1 := hp.1 z
    have h2 := hp.2 z
    rw [dist_comm] at h1
    change ‖f p.1 z - f p.2 z‖ ≤ _
    rw [← dist_eq_norm]
    linarith
  have hder : fderiv ℝ (f p.1 - f p.2) =
      fderiv ℝ (f p.1) - fderiv ℝ (f p.2) := by
    funext z
    exact fderiv_sub (hf p.1 z) (hf p.2 z)
  have hhold : HolderWith (C + C) α (fderiv ℝ (f p.1 - f p.2)) := by
    rw [hder]
    exact holderWith_sub (hD p.1) (hD p.2)
  have hest := norm_fderiv_le_at_scale (M := ⟨ε * δ / 8, by positivity⟩)
    ((hf p.1).sub (hf p.2)) hhold hsub hδ x
  rw [hder] at hest
  simp only [Pi.sub_apply] at hest
  rw [dist_eq_norm]
  have heq : 2 * (ε * δ / 8) / δ = ε / 4 := by field_simp [hδ.ne']; ring
  change ‖fderiv ℝ (f p.1) x - fderiv ℝ (f p.2) x‖ ≤
    2 * (ε * δ / 8) / δ + (C + C : ℝ≥0) * δ ^ (α : ℝ) at hest
  rw [heq] at hest
  linarith

private theorem differentiable_holder_of_tendstoUniformly
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} [NeBot l] {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    (hα : 0 < α) (hf : ∀ i, Differentiable ℝ (f i))
    (hD : ∀ i, HolderWith C α (fderiv ℝ (f i)))
    (hu : TendstoUniformly f u l) :
    Differentiable ℝ u ∧ HolderWith C α (fderiv ℝ u) ∧
      TendstoUniformly (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l := by
  have hc := derivative_uniform_cauchy hα hf hD hu
  have hpt : ∀ x : E, ∃ v : E →L[ℝ] F,
      Tendsto (fun i => fderiv ℝ (f i) x) l (𝓝 v) :=
    fun x => cauchy_map_iff_exists_tendsto.mp (hc.cauchy_map (mem_univ x))
  choose v hv using hpt
  have hun : TendstoUniformly (fun i => fderiv ℝ (f i)) v l := by
    rw [← tendstoUniformlyOn_univ]
    exact hc.tendstoUniformlyOn_of_tendsto (fun x _ => hv x)
  have hd (x : E) : HasFDerivAt u (v x) x :=
    hasFDerivAt_of_tendstoUniformly hun (fun i x => (hf i x).hasFDerivAt) (fun x => hu.tendsto_at x) x
  have he : fderiv ℝ u = v := funext (fun x => (hd x).fderiv)
  refine ⟨fun x => (hd x).differentiableAt, ?_, ?_⟩
  · rw [he, ← holderOnWith_univ]
    exact holderOnWith_of_tendsto (Eventually.of_forall fun i => (hD i).holderOnWith univ)
      (fun x _ => hv x)
  · rwa [he]

theorem differentiable_of_tendstoUniformly_of_holder_fderiv
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} [NeBot l] {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    (hα : 0 < α) (hf : ∀ i, Differentiable ℝ (f i))
    (hD : ∀ i, HolderWith C α (fderiv ℝ (f i)))
    (hu : TendstoUniformly f u l) :
    Differentiable ℝ u :=
  (differentiable_holder_of_tendstoUniformly hα hf hD hu).1

theorem holder_fderiv_of_tendstoUniformly
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} [NeBot l] {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    (hα : 0 < α) (hf : ∀ i, Differentiable ℝ (f i))
    (hD : ∀ i, HolderWith C α (fderiv ℝ (f i)))
    (hu : TendstoUniformly f u l) :
    HolderWith C α (fderiv ℝ u) :=
  (differentiable_holder_of_tendstoUniformly hα hf hD hu).2.1

theorem tendstoUniformly_fderiv_of_holder
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} [NeBot l] {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    (hα : 0 < α) (hf : ∀ i, Differentiable ℝ (f i))
    (hD : ∀ i, HolderWith C α (fderiv ℝ (f i)))
    (hu : TendstoUniformly f u l) :
    TendstoUniformly (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l :=
  (differentiable_holder_of_tendstoUniformly hα hf hD hu).2.2

end DifferentialGeometry.Analysis.Schauder
end
end
-- ====== end DifferentialGeometry/Analysis/Schauder/Holder/DerivativeLimit.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/WeakLaplacianRegularity.lean ======
section


noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Convolution NNReal
namespace DifferentialGeometry.Analysis
open Parabolic.Euclidean Schauder

theorem exists_holder_fderiv_of_bounded_weak_laplacian
    {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u g : V → F} (hu : Continuous u) (hcu : HasCompactSupport u)
    (hg : AEStronglyMeasurable g volume) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B)
    (hw : ∀ φ : V → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ y, Laplacian.laplacian φ y • u y) = ∫ y, φ y • g y)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ContDiff ℝ 1 u ∧ HolderWith C α (fderiv ℝ u) := by
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  obtain ⟨M, hM⟩ := hcu.exists_bound_of_continuous hu
  have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0)
  let φ (n : ℕ) : ContDiffBump (0 : V) :=
    ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  let v (n : ℕ) : V → F := (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u
  have hvc (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      hu.locallyIntegrable
  have hv2 (n : ℕ) : ContDiff ℝ 2 (v n) := (hvc n).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hcs (n : ℕ) : HasCompactSupport (v n) :=
    (φ n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcu
  have hconvnorm {f : V → F} {A : ℝ} (hf : AEStronglyMeasurable f volume)
      (hA : ∀ x, ‖f x‖ ≤ A) (n : ℕ) (x : V) :
      ‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) x‖ ≤ A := by
    have hA0 : 0 ≤ A := (norm_nonneg (f 0)).trans (hA 0)
    simpa only [dist_zero_right] using
      dist_convolution_le (x₀ := x) (z₀ := 0) hA0 (φ n).support_normed_eq.subset (φ n).nonneg_normed
        (φ n).integral_normed hf (fun y _ => by simpa only [dist_zero_right] using hA y)
  have hvM (n : ℕ) (x : V) : ‖v n x‖ ≤ M := hconvnorm hu.aestronglyMeasurable hM n x
  have hvB (n : ℕ) (x : V) : ‖Laplacian.laplacian (v n) x‖ ≤ B := by
    change ‖Laplacian.laplacian ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u) x‖ ≤ B
    rw [laplacian_convolution_of_weak_laplacian hu.locallyIntegrable hw
      (φ n).contDiff_normed (φ n).hasCompactSupport_normed]
    exact hconvnorm hg hB n x
  have hC0 : 0 ≤ (heatC2 V + 2 * heatC1 V) * (M + 2 * B / (1 - (α : ℝ))) := by
    have h1 := heatC1_nonneg (V := V)
    have h2 := heatC2_nonneg (V := V)
    have ha : (α : ℝ) < 1 := hα1
    positivity
  let C : ℝ≥0 := ⟨(heatC2 V + 2 * heatC1 V) * (M + 2 * B / (1 - (α : ℝ))), hC0⟩
  have hvhold (n : ℕ) : HolderWith C α (fderiv ℝ (v n)) := by
    intro x y
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simp only [coe_nndist, NNReal.coe_mul, NNReal.coe_rpow]
    change dist (fderiv ℝ (v n) x) (fderiv ℝ (v n) y) ≤
      (heatC2 V + 2 * heatC1 V) * (M + 2 * B / (1 - (α : ℝ))) * dist x y ^ (α : ℝ)
    have hh := norm_fderiv_sub_le_of_laplacian_bound (hv2 n) (hcs n) hα1
      (t := 1) zero_lt_one (hvM n) (hvB n) x y
    simpa only [Real.one_rpow, mul_one, dist_eq_norm] using hh
  have hr : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hun : TendstoUniformly v u atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution hr (hcu.uniformContinuous_of_continuous hu)
  have hd := differentiable_of_tendstoUniformly_of_holder_fderiv hα
    (fun n => (hv2 n).differentiable (by norm_num)) hvhold hun
  have hh := holder_fderiv_of_tendstoUniformly hα
    (fun n => (hv2 n).differentiable (by norm_num)) hvhold hun
  refine ⟨C, ?_, hh⟩
  exact contDiff_one_iff_fderiv.mpr ⟨hd, hh.continuous hα⟩

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem heatSup_lipschitzWith [Nontrivial V] {t : ℝ} (ht : 0 < t) (x : V) :
    LipschitzWith 1 (fun u : BoundedContinuousFunction V F => heatSup t u x) := by
  apply LipschitzWith.mk_one
  intro u v
  rw [dist_eq_norm, dist_eq_norm]
  change ‖supKernel (heatKernel t) u x - supKernel (heatKernel t) v x‖ ≤ ‖u - v‖
  rw [← supKernel_sub (heatKernel_int ht)]
  exact heatSup_contract ht (u - v) x

omit [CompleteSpace F] in
private theorem heatDuhamel_const_lipschitzWith [Nontrivial V] {t : ℝ} (ht : 0 < t) (x : V) :
    LipschitzWith ⟨t, ht.le⟩
      (fun u : BoundedContinuousFunction V F => heatDuhamel t (fun _ => u) x) := by
  have hmeas (u : BoundedContinuousFunction V F) :=
    heatSup_timeSource_aestronglyMeasurable_of_continuousOn ht.le (fun _ => u)
      (u.continuous.comp continuous_snd).continuousOn x
  have hint (u : BoundedContinuousFunction V F) :=
    heatDuhamel_int ht (fun _ => u) (K := ‖u‖₊) (fun _ _ => le_rfl) x (hmeas u)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm, dist_eq_norm]
  change ‖heatDuhamel t (fun _ => u) x - heatDuhamel t (fun _ => v) x‖ ≤ t * ‖u - v‖
  have he : heatDuhamel t (fun _ => u) x - heatDuhamel t (fun _ => v) x =
      heatDuhamel t (fun _ => u - v) x := by
    unfold heatDuhamel
    rw [← intervalIntegral.integral_sub (hint u) (hint v)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ t by simp [ae_iff, measure_singleton]] with s hst hs
    rw [uIoc_of_le ht.le] at hs
    exact (supKernel_sub (heatKernel_int (sub_pos.mpr (lt_of_le_of_ne hs.2 hst))) u v x).symm
  rw [he]
  exact heatDuhamel_norm ht (fun _ => u - v) (K := ‖u - v‖₊) (fun _ _ => le_rfl) x (hmeas _)

private theorem eq_heatSup_sub_heatDuhamel_of_weak_laplacian [Nontrivial V]
    (u g : BoundedContinuousFunction V F) (hcu : HasCompactSupport (u : V → F))
    (hg : UniformContinuous (g : V → F))
    (hw : ∀ φ : V → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ y, Laplacian.laplacian φ y • u y) = ∫ y, φ y • g y)
    {t : ℝ} (ht : 0 < t) (x : V) :
    u x = heatSup t u x - heatDuhamel t (fun _ => g) x := by
  let φ (n : ℕ) : ContDiffBump (0 : V) :=
    ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  let v (n : ℕ) : V → F := (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u
  have hvc (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      u.continuous.locallyIntegrable
  have hv2 (n : ℕ) : ContDiff ℝ 2 (v n) :=
    (hvc n).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hcs (n : ℕ) : HasCompactSupport (v n) :=
    (φ n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcu
  let un (n : ℕ) : BoundedContinuousFunction V F :=
    (⟨⟨v n, (hv2 n).continuous⟩, hcs n⟩ : CompactlySupportedContinuousMap V F).toBoundedContinuousFunction
  have hgc (n : ℕ) : Continuous (Laplacian.laplacian (v n)) :=
    continuous_iff_continuousAt.mpr (fun _ => (hv2 n).contDiffAt.continuousAt_laplacian)
  have hcg (n : ℕ) : HasCompactSupport (Laplacian.laplacian (v n)) :=
    (hcs n).of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset _)
  let gn (n : ℕ) : BoundedContinuousFunction V F :=
    (⟨⟨Laplacian.laplacian (v n), hgc n⟩, hcg n⟩ :
      CompactlySupportedContinuousMap V F).toBoundedContinuousFunction
  have hge (n : ℕ) : (gn n : V → F) =
      (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g := by
    funext y
    exact laplacian_convolution_of_weak_laplacian u.continuous.locallyIntegrable hw
      (φ n).contDiff_normed (φ n).hasCompactSupport_normed y
  have hr : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hun : Tendsto un atTop (𝓝 u) :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
      (ContDiffBump.tendstoUniformly_normed_convolution hr (hcu.uniformContinuous_of_continuous u.continuous))
  have hgn : Tendsto gn atTop (𝓝 g) := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    simpa only [hge] using ContDiffBump.tendstoUniformly_normed_convolution hr hg
  have hid (n : ℕ) : un n x = heatSup t (un n) x - heatDuhamel t (fun _ => gn n) x :=
    eq_heatSup_sub_heatDuhamel_of_laplacian_eq (un n) (gn n) (hv2 n) (hcs n) (fun _ => rfl) ht x
  apply tendsto_nhds_unique
    ((BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hun).tendsto_at x)
  have htend := ((heatSup_lipschitzWith ht x).continuous.tendsto u |>.comp hun).sub
    ((heatDuhamel_const_lipschitzWith ht x).continuous.tendsto g |>.comp hgn)
  exact htend.congr (fun n => (hid n).symm)

theorem contDiff_two_of_holder_weak_laplacian
    {u g : V → F} (hu : Continuous u) (hcu : HasCompactSupport u)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B)
    (hw : ∀ φ : V → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ y, Laplacian.laplacian φ y • u y) = ∫ y, φ y • g y)
    {α K : ℝ≥0} (hα : 0 < α) (hg : HolderWith K α g) : ContDiff ℝ 2 u := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · let : Subsingleton V := hV
    have he : u = fun _ : V => u 0 := funext (fun x => congrArg u (Subsingleton.elim x 0))
    rw [he]
    exact contDiff_const
  · let : Nontrivial V := hV
    let ub : BoundedContinuousFunction V F :=
      (⟨⟨u, hu⟩, hcu⟩ : CompactlySupportedContinuousMap V F).toBoundedContinuousFunction
    let gb : BoundedContinuousFunction V F :=
      ⟨⟨g, hg.continuous hα⟩, ⟨2 * B, fun x y => by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hB x, hB y])⟩⟩
    have he : u = (fun x => heatSup 1 ub x) - heatDuhamel 1 (fun _ => gb) := by
      funext x
      exact eq_heatSup_sub_heatDuhamel_of_weak_laplacian ub gb hcu
        (hg.uniformContinuous hα) hw zero_lt_one x
    rw [he]
    exact (heatSup_contDiff_two zero_lt_one ub).sub
      (heatDuhamel_const_contDiff_two hα zero_lt_one gb hg)

theorem exists_holder_iteratedFDeriv_two_of_holder_weak_laplacian
    {u g : V → F} (hu : Continuous u) (hcu : HasCompactSupport u)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B)
    (hw : ∀ φ : V → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ y, Laplacian.laplacian φ y • u y) = ∫ y, φ y • g y)
    {α K : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (hg : HolderWith K α g) :
    ∃ C : ℝ≥0, ContDiff ℝ 2 u ∧ HolderWith C α (iteratedFDeriv ℝ 2 u) := by
  have hu2 := contDiff_two_of_holder_weak_laplacian hu hcu hB hw hα hg
  rcases subsingleton_or_nontrivial V with hV | hV
  · let : Subsingleton V := hV
    refine ⟨0, hu2, ?_⟩
    intro x y
    rw [Subsingleton.elim x y, edist_self]
    exact zero_le
  · let : Nontrivial V := hV
    let ub : BoundedContinuousFunction V F :=
      (⟨⟨u, hu⟩, hcu⟩ : CompactlySupportedContinuousMap V F).toBoundedContinuousFunction
    let gb : BoundedContinuousFunction V F :=
      ⟨⟨g, hg.continuous hα⟩, ⟨2 * B, fun x y => by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hB x, hB y])⟩⟩
    have he : u = (fun x => heatSup 1 ub x) - heatDuhamel 1 (fun _ => gb) := by
      funext x
      exact eq_heatSup_sub_heatDuhamel_of_weak_laplacian ub gb hcu
        (hg.uniformContinuous hα) hw zero_lt_one x
    have hheat := heatSup_iteratedFDeriv_two_holder hα1.le zero_lt_one ub
    have hduh := topSpatialJet_holderWith_restrict
      (heatDuhamel_const_schauder_estimate hα hα1 (S := 2) zero_lt_one (by norm_num)
        gb (B := ‖gb‖₊) le_rfl hg)
    have hduh' : HolderWith (heatDuhamelConstSchauderConst (V := V) α K ‖gb‖₊ 1) α
        (iteratedFDeriv ℝ 2 (heatDuhamel 1 (fun _ => gb))) := by
      intro x y
      exact hduh ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
    refine ⟨heatSupHessianHolderConst (V := V) 1 ub +
      heatDuhamelConstSchauderConst (V := V) α K ‖gb‖₊ 1, hu2, ?_⟩
    rw [he, iteratedFDeriv_sub (heatSup_contDiff_two zero_lt_one ub)
      (heatDuhamel_const_contDiff_two hα zero_lt_one gb hg)]
    exact holderWith_sub hheat hduh'


end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/WeakLaplacianRegularity.lean ======
