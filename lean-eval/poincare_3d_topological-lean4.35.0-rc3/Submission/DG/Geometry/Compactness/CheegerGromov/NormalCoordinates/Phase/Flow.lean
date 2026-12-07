-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/PhaseFlow/Existence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/Extension.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/Flow.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Operator.NNNorm
import Submission.DG.Analysis.ODE.PhaseFlow.Perturbation
import Submission.DG.Analysis.ODE.Flow.C1Regularity.FrechetDerivative
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Geometry.Connection.LeviCivita.Koszul.Metric
import Submission.DG.Geometry.Exponential.NormalBall.Metric
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Basic
import Submission.DG.Geometry.Comparison.NormalCoordinates.Smoothness
import Submission.DG.Geometry.Metric.Construction.BumpExtension
import Submission.DG.Geometry.Metric.Construction.Existence
import Submission.DG.Geometry.Metric.Pullback.Cross
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds
import Submission.DG.Geometry.Geodesic.Equation.MetricSpray

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/PhaseFlow/Existence.lean ======
section


noncomputable section

open Set Metric
open scoped NNReal

namespace DifferentialGeometry
namespace PhaseFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]


def phaseBox (P V : NNReal) : Set (E × E) :=
  {z | ‖z.1‖ ≤ (P : Real) ∧ ‖z.2‖ ≤ (V : Real)}


def phaseScale (P V : NNReal) : (E × E) →L[Real] (E × E) :=
  (((P : Real)⁻¹) • ContinuousLinearMap.fst Real E E).prod
    (((V : Real)⁻¹) • ContinuousLinearMap.snd Real E E)


def phaseUnscale (P V : NNReal) : (E × E) →L[Real] (E × E) :=
  ((P : Real) • ContinuousLinearMap.fst Real E E).prod
    ((V : Real) • ContinuousLinearMap.snd Real E E)

@[simp]
theorem phaseScale_apply (P V : NNReal) (z : E × E) :
    phaseScale P V z = ((P : Real)⁻¹ • z.1, (V : Real)⁻¹ • z.2) := by
  rfl

@[simp]
theorem phaseUnscale_apply (P V : NNReal) (z : E × E) :
    phaseUnscale P V z = ((P : Real) • z.1, (V : Real) • z.2) := by
  rfl

theorem unscale_scale {P V : NNReal} (hP : P ≠ 0) (hV : V ≠ 0)
    (z : E × E) : phaseUnscale P V (phaseScale P V z) = z := by
  ext <;> simp [phaseUnscale, phaseScale, hP, hV, smul_smul]

theorem scale_unscale {P V : NNReal} (hP : P ≠ 0) (hV : V ≠ 0)
    (z : E × E) : phaseScale P V (phaseUnscale P V z) = z := by
  ext <;> simp [phaseUnscale, phaseScale, hP, hV, smul_smul]


theorem unscale_maps_box (P V : NNReal) :
    MapsTo (phaseUnscale P V) (closedBall (0 : E × E) 1) (phaseBox P V) := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz
  have hz1 : ‖z.1‖ ≤ (1 : Real) := (norm_fst_le z).trans hz
  have hz2 : ‖z.2‖ ≤ (1 : Real) := (norm_snd_le z).trans hz
  constructor
  · rw [phaseUnscale_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg P.coe_nonneg]
    simpa using mul_le_mul_of_nonneg_left hz1 P.coe_nonneg
  · rw [phaseUnscale_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg V.coe_nonneg]
    simpa using mul_le_mul_of_nonneg_left hz2 V.coe_nonneg

theorem scale_maps_ball {P V b q : NNReal} (hP : 0 < P) (hV : 0 < V)
    (hqP : q ≤ b * P) (hqV : q ≤ b * V) :
    MapsTo (phaseScale (E := E) P V) (closedBall (0 : E × E) q)
      (closedBall (0 : E × E) b) := by
  intro z hz
  have hPr : (0 : Real) < P := by exact_mod_cast hP
  have hVr : (0 : Real) < V := by exact_mod_cast hV
  rw [mem_closedBall_zero_iff] at hz ⊢
  have hz1 : ‖z.1‖ ≤ (q : Real) := (norm_fst_le z).trans hz
  have hz2 : ‖z.2‖ ≤ (q : Real) := (norm_snd_le z).trans hz
  have hqPr : (q : Real) ≤ (b : Real) * (P : Real) := by exact_mod_cast hqP
  have hqVr : (q : Real) ≤ (b : Real) * (V : Real) := by exact_mod_cast hqV
  rw [Prod.norm_def]
  apply max_le
  · calc
      ‖(phaseScale P V z).1‖ = ‖z.1‖ / (P : Real) := by
        simp only [phaseScale_apply, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hPr]
        rw [div_eq_inv_mul, mul_comm]
      _ ≤ (q : Real) / (P : Real) :=
        div_le_div_of_nonneg_right hz1 hPr.le
      _ ≤ (b : Real) := (div_le_iff₀ hPr).2 (by
        simpa only [mul_comm] using hqPr)
  · calc
      ‖(phaseScale P V z).2‖ = ‖z.2‖ / (V : Real) := by
        simp only [phaseScale_apply, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hVr]
        rw [div_eq_inv_mul, mul_comm]
      _ ≤ (q : Real) / (V : Real) :=
        div_le_div_of_nonneg_right hz2 hVr.le
      _ ≤ (b : Real) := (div_le_iff₀ hVr).2 (by
        simpa only [mul_comm] using hqVr)


def scaledPhase (P V : NNReal) (a : E × E → E) (z : E × E) : E × E :=
  phaseScale P V (phaseField a (phaseUnscale P V z))

theorem scaledPhase_lip {P V κ : NNReal} {a : E × E → E}
    (ha : LipschitzOnWith κ a (phaseBox P V)) :
    LipschitzOnWith
      (‖phaseScale (E := E) P V‖₊ *
        (max 1 κ * ‖phaseUnscale (E := E) P V‖₊))
      (scaledPhase P V a) (closedBall (0 : E × E) 1) := by
  have hu : LipschitzOnWith ‖phaseUnscale (E := E) P V‖₊ (phaseUnscale P V)
      (closedBall (0 : E × E) 1) :=
    (phaseUnscale (E := E) P V).lipschitzWith.lipschitzOnWith
  have hm := (phaseField_lip (E := E) ha).comp hu
    (unscale_maps_box (E := E) P V)
  have hs := (phaseScale (E := E) P V).lipschitzWith.comp_lipschitzOnWith hm
  let hscaled : LipschitzOnWith
      (‖phaseScale (E := E) P V‖₊ *
        (max 1 κ * ‖phaseUnscale (E := E) P V‖₊))
      (scaledPhase P V a) (closedBall (0 : E × E) 1) := by
    change LipschitzOnWith
      (‖phaseScale (E := E) P V‖₊ *
        (max 1 κ * ‖phaseUnscale (E := E) P V‖₊))
      (fun x => phaseScale P V (phaseField a (phaseUnscale P V x)))
      (closedBall (0 : E × E) 1)
    exact hs
  exact hscaled

theorem scaledPhase_norm {P V A L : NNReal} {a : E × E → E}
    (hP : 0 < P) (hV : 0 < V)
    (ha : ∀ z ∈ phaseBox P V, ‖a z‖ ≤ (A : Real))
    (hVP : V ≤ L * P) (hAV : A ≤ L * V)
    {z : E × E} (hz : z ∈ closedBall (0 : E × E) 1) :
    ‖scaledPhase P V a z‖ ≤ (L : Real) := by
  have hPr : (0 : Real) < P := by exact_mod_cast hP
  have hVr : (0 : Real) < V := by exact_mod_cast hV
  have hzNorm : ‖z‖ ≤ (1 : Real) := by
    simpa only [mem_closedBall_zero_iff] using hz
  have hz2 : ‖z.2‖ ≤ (1 : Real) := (norm_snd_le z).trans hzNorm
  have hw : phaseUnscale P V z ∈ phaseBox P V :=
    unscale_maps_box P V hz
  rw [Prod.norm_def]
  apply max_le
  · have hratio : (V : Real) / (P : Real) ≤ (L : Real) := by
      rw [div_le_iff₀ hPr]
      exact_mod_cast hVP
    calc
      ‖(scaledPhase P V a z).1‖ =
          ((V : Real) / (P : Real)) * ‖z.2‖ := by
        simp only [scaledPhase, phaseScale_apply, phaseUnscale_apply, phaseField,
          norm_smul, Real.norm_eq_abs, smul_smul]
        rw [abs_of_pos (mul_pos (inv_pos.mpr hPr) hVr), div_eq_inv_mul]
      _ ≤ ((V : Real) / (P : Real)) * 1 := by
        gcongr
      _ ≤ (L : Real) := by simpa using hratio
  · have hratio : (A : Real) / (V : Real) ≤ (L : Real) := by
      rw [div_le_iff₀ hVr]
      exact_mod_cast hAV
    calc
      ‖(scaledPhase P V a z).2‖ =
          ‖a (phaseUnscale P V z)‖ / (V : Real) := by
        simp only [scaledPhase, phaseScale_apply, phaseField, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos hVr]
        rw [div_eq_inv_mul, mul_comm]
      _ ≤ (A : Real) / (V : Real) := by
        exact div_le_div_of_nonneg_right (ha _ hw) hVr.le
      _ ≤ (L : Real) := hratio

theorem unscale_scaled {P V : NNReal} (hP : P ≠ 0) (hV : V ≠ 0)
    (a : E × E → E) (z : E × E) :
    phaseUnscale P V (scaledPhase P V a z) =
      phaseField a (phaseUnscale P V z) := by
  exact unscale_scale hP hV _

private theorem exists_picard_mem
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]
    {f : Real → F → F} {tmin tmax : Real} {t₀ : Icc tmin tmax}
    {x₀ : F} {a r L K : NNReal}
    (hf : IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ Φ : F → Real → F, ∀ x ∈ closedBall x₀ r,
      Φ x t₀ = x ∧
      (∀ t ∈ Icc tmin tmax,
        HasDerivWithinAt (Φ x) (f t (Φ x t)) (Icc tmin tmax) t) ∧
      ∀ t ∈ Icc tmin tmax, Φ x t ∈ closedBall x₀ a := by
  classical
  have hex (x : F) (hx : x ∈ closedBall x₀ r) :=
    ODE.FunSpace.exists_isFixedPt_next hf hx
  choose α hα using hex
  let Φ : F → Real → F := fun x ↦
    if hx : x ∈ closedBall x₀ r then (α x hx).compProj else 0
  refine ⟨Φ, ?_⟩
  intro x hx
  have hinit : Φ x t₀ = x := by
    simp only [Φ, dite_eq_left hx]
    rw [ODE.FunSpace.compProj_val, ← hα x hx, ODE.FunSpace.next_apply₀]
  refine ⟨hinit, ?_, ?_⟩
  · intro t ht
    simp only [Φ, dite_eq_left hx]
    apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      ((α x hx).continuous_compProj.continuousOn)
      (fun _ _ ↦ (α x hx).compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα x hx]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  · intro t ht
    simp only [Φ, dite_eq_left hx]
    exact (α x hx).compProj_mem_closedBall hf.mul_max_le

private theorem exists_fenced_Icc [CompleteSpace E]
    {P V A L b κ : NNReal} {a : E × E → E}
    {tmin tmax : Real} (hzero : (0 : Real) ∈ Icc tmin tmax)
    (hP : 0 < P) (hV : 0 < V)
    (haLip : LipschitzOnWith κ a (phaseBox P V))
    (haNorm : ∀ z ∈ phaseBox P V, ‖a z‖ ≤ (A : Real))
    (hVP : V ≤ L * P) (hAV : A ≤ L * V)
    (hLb : (L : Real) * max (tmax - 0) (0 - tmin) ≤ 1 - (b : Real)) :
    ∃ Φ : (E × E) → Real → E × E,
      ∀ z, phaseScale P V z ∈ closedBall (0 : E × E) b →
        Φ z 0 = z ∧
        ContinuousOn (Φ z) (Icc tmin tmax) ∧
        (∀ t ∈ Icc tmin tmax,
          HasDerivWithinAt (Φ z) (phaseField a (Φ z t)) (Icc tmin tmax) t) ∧
        ∀ t ∈ Icc tmin tmax, Φ z t ∈ phaseBox P V := by
  let t₀ : Icc tmin tmax := ⟨0, hzero⟩
  let K : NNReal := ‖phaseScale (E := E) P V‖₊ *
    (max 1 κ * ‖phaseUnscale (E := E) P V‖₊)
  have hpl : IsPicardLindelof
      (fun _ : Real ↦ scaledPhase P V a) t₀ (0 : E × E) 1 b L K := by
    refine
      { lipschitzOnWith := ?_,
        continuousOn := ?_,
        norm_le := ?_,
        mul_max_le := ?_ }
    · intro _ _
      let hLip : LipschitzOnWith K (scaledPhase P V a)
          (closedBall (0 : E × E) (1 : Real)) := scaledPhase_lip (E := E) haLip
      exact hLip
    · intro _ _
      exact continuousOn_const
    · intro _ _ z hz
      exact scaledPhase_norm hP hV haNorm hVP hAV hz
    · exact hLb
  obtain ⟨Ψ, hΨ⟩ := exists_picard_mem hpl
  let Φ : (E × E) → Real → E × E := fun z t ↦
    phaseUnscale P V (Ψ (phaseScale P V z) t)
  refine ⟨Φ, ?_⟩
  intro z hz
  obtain ⟨hΨ0, hΨd, hΨmem⟩ := hΨ (phaseScale P V z) hz
  have hP0 : P ≠ 0 := hP.ne'
  have hV0 : V ≠ 0 := hV.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [Φ]
    rw [show Ψ (phaseScale P V z) 0 = phaseScale P V z by
      simpa only [t₀] using hΨ0]
    exact unscale_scale hP0 hV0 z
  · exact (phaseUnscale P V).continuous.comp_continuousOn
      (HasDerivWithinAt.continuousOn hΨd)
  · intro t ht
    have hraw := (phaseUnscale P V).hasFDerivAt.comp_hasDerivWithinAt t
      (hΨd t ht)
    change HasDerivWithinAt
      (fun s => phaseUnscale P V (Ψ (phaseScale P V z) s))
      (phaseUnscale P V (scaledPhase P V a (Ψ (phaseScale P V z) t)))
      (Icc tmin tmax) t at hraw
    rw [unscale_scaled hP0 hV0] at hraw
    change HasDerivWithinAt (Φ z) (phaseField a (Φ z t)) (Icc tmin tmax) t
    exact hraw
  · intro t ht
    exact unscale_maps_box P V (hΨmem t ht)

theorem exists_fenced [CompleteSpace E]
    {P V A L b κ : NNReal} {a : E × E → E}
    (hP : 0 < P) (hV : 0 < V)
    (haLip : LipschitzOnWith κ a (phaseBox P V))
    (haNorm : ∀ z ∈ phaseBox P V, ‖a z‖ ≤ (A : Real))
    (hVP : V ≤ L * P) (hAV : A ≤ L * V)
    (hLb : (L : Real) ≤ 1 - (b : Real)) :
    ∃ Φ : (E × E) → Real → E × E,
      ∀ z, phaseScale P V z ∈ closedBall (0 : E × E) b →
        Φ z 0 = z ∧
        ContinuousOn (Φ z) (Icc 0 1) ∧
        (∀ t ∈ Ico 0 1,
          HasDerivWithinAt (Φ z) (phaseField a (Φ z t)) (Ici t) t) ∧
        ∀ t ∈ Icc 0 1, Φ z t ∈ phaseBox P V := by
  obtain ⟨Φ, hΦ⟩ := exists_fenced_Icc (E := E) (tmin := 0) (tmax := 1)
    (by norm_num) hP hV haLip haNorm hVP hAV (by simpa using hLb)
  refine ⟨Φ, ?_⟩
  intro z hz
  obtain ⟨hΦ0, hΦcont, hΦderiv, hΦmem⟩ := hΦ z hz
  refine ⟨hΦ0, hΦcont, ?_, hΦmem⟩
  intro t ht
  exact Analysis.ODE.Flow.hasDerivWithinAt_Ici_of_Icc
    (hΦderiv t ⟨ht.1, ht.2.le⟩) ht

theorem exists_fenced_on [CompleteSpace E]
    {P V A L b κ : NNReal} {T : Real} {a : E × E → E}
    (hT : 0 ≤ T) (hP : 0 < P) (hV : 0 < V)
    (haLip : LipschitzOnWith κ a (phaseBox P V))
    (haNorm : ∀ z ∈ phaseBox P V, ‖a z‖ ≤ (A : Real))
    (hVP : V ≤ L * P) (hAV : A ≤ L * V)
    (hLb : (L : Real) * T ≤ 1 - (b : Real)) :
    ∃ Φ : (E × E) → Real → E × E,
      ∀ z, phaseScale P V z ∈ closedBall (0 : E × E) b →
        Φ z 0 = z ∧
        ContinuousOn (Φ z) (Icc (-T) T) ∧
        (∀ t ∈ Icc (-T) T,
          HasDerivWithinAt (Φ z) (phaseField a (Φ z t)) (Icc (-T) T) t) ∧
        (∀ t ∈ Ioo (-T) T,
          HasDerivAt (Φ z) (phaseField a (Φ z t)) t) ∧
        ∀ t ∈ Icc (-T) T, Φ z t ∈ phaseBox P V := by
  obtain ⟨Φ, hΦ⟩ := exists_fenced_Icc (E := E) (tmin := -T) (tmax := T)
    (by constructor <;> linarith) hP hV haLip haNorm hVP hAV (by
      simpa only [sub_zero, zero_sub, neg_neg, max_self] using hLb)
  refine ⟨Φ, ?_⟩
  intro z hz
  obtain ⟨hΦ0, hΦcont, hΦderiv, hΦmem⟩ := hΦ z hz
  refine ⟨hΦ0, hΦcont, hΦderiv, ?_, hΦmem⟩
  intro t ht
  exact (hΦderiv t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

theorem exists_fenced_sym [CompleteSpace E]
    {P V A L b κ : NNReal} {a : E × E → E}
    (hP : 0 < P) (hV : 0 < V)
    (haLip : LipschitzOnWith κ a (phaseBox P V))
    (haNorm : ∀ z ∈ phaseBox P V, ‖a z‖ ≤ (A : Real))
    (hVP : V ≤ L * P) (hAV : A ≤ L * V)
    (hLb : (L : Real) ≤ 1 - (b : Real)) :
    ∃ Φ : (E × E) → Real → E × E,
      ∀ z, phaseScale P V z ∈ closedBall (0 : E × E) b →
        Φ z 0 = z ∧
        ContinuousOn (Φ z) (Icc (-1) 1) ∧
        (∀ t ∈ Icc (-1) 1,
          HasDerivWithinAt (Φ z) (phaseField a (Φ z t)) (Icc (-1) 1) t) ∧
        (∀ t ∈ Ioo (-1) 1,
          HasDerivAt (Φ z) (phaseField a (Φ z t)) t) ∧
        ∀ t ∈ Icc (-1) 1, Φ z t ∈ phaseBox P V := by
  obtain ⟨Φ, hΦ⟩ := exists_fenced_Icc (E := E) (tmin := -1) (tmax := 1)
    (by norm_num) hP hV haLip haNorm hVP hAV (by simpa using hLb)
  refine ⟨Φ, ?_⟩
  intro z hz
  obtain ⟨hΦ0, hΦcont, hΦderiv, hΦmem⟩ := hΦ z hz
  refine ⟨hΦ0, hΦcont, hΦderiv, ?_, hΦmem⟩
  intro t ht
  exact (hΦderiv t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

end PhaseFlow
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/PhaseFlow/Existence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/Extension.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

private local instance modelCovectorAddCommGroup : AddCommGroup (E →L[Real] Real) :=
  ContinuousLinearMap.addCommGroup

private local instance modelBilinearAddCommGroup :
    AddCommGroup (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.addCommGroup

def normalBall (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Opens E := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact ⟨Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric x), Metric.isOpen_ball⟩

noncomputable def normalExpPD
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    PartialDiffeomorph 𝓘(Real, E) I E Y.M (∞ : WithTop ℕ∞) := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let Φ := expMapDiffeo (I := I) Y.metric x
  let U : Opens E := normalBall (I := I) Y x
  have hU : (U : Set E) ⊆ Φ.source := by
    intro v hv
    exact mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x
      (by simpa [U, normalBall, Metric.mem_ball, dist_zero_right] using hv)
  have himage : (Φ : E → Y.M) '' (U : Set E) =
      (fun v : E ↦
        (expMap (I := I) Y.metric x (show TangentSpace I x from v) : Y.M)) ''
        (U : Set E) := by
    apply image_congr
    intro v hv
    exact expMapDiffeo_apply_eq (I := I) Y.metric x (hU hv)
  exact
    { toPartialEquiv :=
        { toFun := Φ
          invFun := normalChartAt (I := I) Y.metric x
          source := U
          target := (Φ : E → Y.M) '' (U : Set E)
          map_source' := by
            intro v hv
            exact ⟨v, hv, rfl⟩
          map_target' := by
            rintro q ⟨v, hv, rfl⟩
            have hleft : normalChartAt (I := I) Y.metric x ((Φ : E → Y.M) v) = v :=
              Φ.left_inv' (hU hv)
            rw [hleft]
            exact hv
          left_inv' := by
            intro v hv
            exact Φ.left_inv' (hU hv)
          right_inv' := by
            rintro q ⟨v, hv, rfl⟩
            have hleft : normalChartAt (I := I) Y.metric x ((Φ : E → Y.M) v) = v :=
              Φ.left_inv' (hU hv)
            rw [hleft] }
      open_source := U.2
      open_target := image_opens_isOpen Φ hU
      contMDiffOn_toFun := by
        have h := exp_map_diffeo_cont_mdiff_on_exp_ball (I := I) Y x
        have hfun :
            (Φ : E → Y.M) = fun w : E ↦ expMapDiffeo (I := I) Y.metric x w := by
          funext w
          rfl
        have hset : (U : Set E) = Metric.ball 0 (expMapC2Radius (I := I) Y.metric x) :=
          rfl
        rw [hfun, hset]
        exact h
      contMDiffOn_invFun := by
        have hsm := normal_chart_at_cont_mdiff_on_infty (I := I) Y.metric x
        have hsm' : ContMDiffOn I 𝓘(Real, E) ∞
            (normalChartAt (I := I) Y.metric x) ((Φ : E → Y.M) '' (U : Set E)) := by
          rw [himage]
          have hset : (U : Set E) =
              Metric.ball 0 (expMapC2Radius (I := I) Y.metric x) := rfl
          rw [hset]
          exact hsm
        exact hsm' }

omit [NeZero (Module.finrank ℝ E)] in
@[simp]
theorem normalExpPD_source
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (normalExpPD (I := I) Y x).source = normalBall (I := I) Y x := by
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private theorem normalBall_sub
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (normalBall (I := I) Y x : Set E) ⊆
      (normalExpPD (I := I) Y x).source := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [normalExpPD_source]

def normalImage
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Opens Y.M := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact ⟨(normalExpPD (I := I) Y x : E → Y.M) ''
      (normalBall (I := I) Y x : Set E),
    image_opens_isOpen (normalExpPD (I := I) Y x)
      (normalBall_sub (I := I) Y x)⟩

noncomputable def normalBallDiffeo
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Diffeomorph 𝓘(Real, E) I (normalBall (I := I) Y x)
      (normalImage (I := I) Y x)
      (∞ : WithTop ℕ∞) := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  unfold normalImage
  exact PartialDiffeomorph.toOpensDiffeo (normalExpPD (I := I) Y x)
    (normalBall_sub (I := I) Y x)

omit [NeZero (Module.finrank ℝ E)] in
private theorem normalBallSigma
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    SigmaCompactSpace (normalBall (I := I) Y x) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : LocallyCompactSpace (normalBall (I := I) Y x) :=
    (normalBall (I := I) Y x).2.locallyCompactSpace
  infer_instance

omit [NeZero (Module.finrank ℝ E)] in
private theorem normalImageSigma
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    SigmaCompactSpace (normalImage (I := I) Y x) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : SigmaCompactSpace (normalBall (I := I) Y x) :=
    normalBallSigma (I := I) Y x
  apply isSigmaCompact_univ_iff.mp
  have hrange : Set.range (normalBallDiffeo (I := I) Y x :
      normalBall (I := I) Y x → normalImage (I := I) Y x) = Set.univ :=
    Set.range_eq_univ.mpr (normalBallDiffeo (I := I) Y x).surjective
  rw [← hrange]
  exact isSigmaCompact_range (normalBallDiffeo (I := I) Y x).continuous

omit [NeZero (Module.finrank ℝ E)] in
private theorem ballDiffeo_apply
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : normalBall (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ((normalBallDiffeo (I := I) Y x z : normalImage (I := I) Y x) : Y.M) =
      expMapDiffeo (I := I) Y.metric x (z : E) := by
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private theorem ballDiffeo_mfd
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : normalBall (I := I) Y x) (v : E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    mfderiv 𝓘(Real, E) I
        (normalBallDiffeo (I := I) Y x :
          normalBall (I := I) Y x → normalImage (I := I) Y x) z
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm v) =
      mfderiv 𝓘(Real, E) I
        (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (z : E)
        ((tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(Real, E)) (z : E)).symm v) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  have h := PartialDiffeomorph.mfderiv_toOpensDiffeo
    (normalExpPD (I := I) Y x) (normalBall_sub (I := I) Y x) z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm v)
  rw [show (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) =
    (expMapDiffeo (I := I) Y.metric x : E → Y.M) by rfl]
  exact h

noncomputable def normalMetric
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    SmoothRiemannianMetric 𝓘(Real, E) (normalBall (I := I) Y x) := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  letI : T2Space Y.M := Y.t2
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  letI : SigmaCompactSpace (normalBall (I := I) Y x) :=
    normalBallSigma (I := I) Y x
  letI : SigmaCompactSpace (normalImage (I := I) Y x) :=
    normalImageSigma (I := I) Y x
  exact Diffeomorph.pullbackMetricCross
    (Y.metric.restrictOpen (I := I) (normalImage (I := I) Y x))
    (normalBallDiffeo (I := I) Y x)

omit [NeZero (Module.finrank ℝ E)] in
theorem normalMetric_inner
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : normalBall (I := I) Y x) (v w : E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (normalMetric (I := I) Y x).inner z
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm v)
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm w) =
      normalCoordMetric (I := I) Y x z v w := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : SigmaCompactSpace (normalBall (I := I) Y x) :=
    normalBallSigma (I := I) Y x
  let : SigmaCompactSpace (normalImage (I := I) Y x) :=
    normalImageSigma (I := I) Y x
  rw [normalMetric, Diffeomorph.pullbackMetricCross_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  rw [ballDiffeo_apply, ballDiffeo_mfd, ballDiffeo_mfd]
  exact (normal_coord_metric_apply (I := I) Y x (z : E) v w).symm

noncomputable def normalCut
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ContDiffBump (0 : E) := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let R := expMapC2Radius (I := I) Y.metric x
  have hR : 0 < R := expMapC2Radius_pos (I := I) Y.metric x
  exact ⟨R / 4, R / 2, by positivity, by linarith⟩

omit [NeZero (Module.finrank Real E)] in
theorem normalCut_smooth
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ContMDiff 𝓘(Real, E) 𝓘(Real, Real) ∞ (normalCut (I := I) Y x : E → Real) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact (normalCut (I := I) Y x).contDiff.contMDiff

omit [NeZero (Module.finrank Real E)] in
theorem normalCut_range
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) (z : E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (normalCut (I := I) Y x : E → Real) z ∈ Set.Icc (0 : Real) 1 := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact ⟨(normalCut (I := I) Y x).nonneg, (normalCut (I := I) Y x).le_one⟩

omit [NeZero (Module.finrank Real E)] in
theorem normalCut_support
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    tsupport (normalCut (I := I) Y x : E → Real) ⊆
      (normalBall (I := I) Y x : Set E) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [(normalCut (I := I) Y x).tsupport_eq]
  change Metric.closedBall (0 : E) (expMapC2Radius (I := I) Y.metric x / 2) ⊆
    Metric.ball 0 (expMapC2Radius (I := I) Y.metric x)
  exact Metric.closedBall_subset_ball (by
    have hR := expMapC2Radius_pos (I := I) Y.metric x
    linarith)

omit [NeZero (Module.finrank Real E)] in
theorem normalCut_one
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ∀ {z : E}, z ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) Y.metric x / 4) →
      (normalCut (I := I) Y x : E → Real) z = 1 := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz
  apply (normalCut (I := I) Y x).one_of_mem_closedBall
  exact Metric.ball_subset_closedBall hz

omit [NeZero (Module.finrank Real E)] in
theorem normalInner_sub
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric x / 4) ⊆
      (normalBall (I := I) Y x : Set E) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  change Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric x / 4) ⊆
    Metric.ball 0 (expMapC2Radius (I := I) Y.metric x)
  exact Metric.ball_subset_ball (by
    have hR := expMapC2Radius_pos (I := I) Y.metric x
    linarith)

private noncomputable def modelFlatMetric
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    SmoothRiemannianMetric 𝓘(Real, E) E := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  let B : E →L[Real] E →L[Real] Real := normalCoordMetric (I := I) Y x 0
  let Bt (y : E) :
      TangentSpace 𝓘(Real, E) y →L[Real] TangentSpace 𝓘(Real, E) y →L[Real] Real :=
    let e := (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) y).toContinuousLinearMap
    (((B.comp e).flip.comp e).flip)
  have hBt (y : E) (v w : TangentSpace 𝓘(Real, E) y) :
      Bt y v w =
        B (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) y v)
          (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) y w) := rfl
  have hBsymm : ∀ v w : E, B v w = B w v := by
    intro v w
    dsimp only [B]
    rw [normal_coord_metric_zero (I := I)]
    exact Y.metric.symm x v w
  have hBpos : ∀ v : E, v ≠ 0 → 0 < B v v := by
    intro v hv
    dsimp only [B]
    rw [normal_coord_metric_zero (I := I)]
    exact Y.metric.pos x v hv
  exact
    { inner := Bt
      symm := by
        intro y v w
        rw [hBt, hBt, hBsymm]
      pos := by
        intro y v hv
        rw [hBt]
        apply hBpos
        intro heq
        apply hv
        apply (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) y).injective
        simpa using heq
      isVonNBounded := fun y ↦
        DifferentialGeometry.Geometry.posDef_isVonNBounded
          (Bt y) (by
            intro v hv
            rw [hBt]
            apply hBpos
            intro heq
            apply hv
            apply (tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(Real, E)) y).injective
            simpa using heq)
      contMDiff := by
        intro y
        rw [contMDiffAt_section]
        refine (contMDiffAt_const (x := y) (c := B)).congr_of_eventuallyEq ?_
        filter_upwards [
          (trivializationAt E (TangentSpace (modelWithCornersSelf Real E)) y).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt E
              (TangentSpace (modelWithCornersSelf Real E)) y)] with q hq
        ext v w
        rw [DifferentialGeometry.BilinearForm.trivializationAt_apply
          (I := _) y hq (Bt q) v w]
        rw [TangentBundle.symmL_model_space]
        rw [hBt]
        change B v w = B v w
        rfl }

noncomputable def normalTotal
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    SmoothRiemannianMetric 𝓘(Real, E) E := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  letI : T2Space Y.M := Y.t2
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  letI : SigmaCompactSpace (normalBall (I := I) Y x) :=
    normalBallSigma (I := I) Y x
  exact (modelFlatMetric (I := I) Y x).bumpExtendOpen
    (normalBall (I := I) Y x) (normalMetric (I := I) Y x)
    (normalCut (I := I) Y x : E → Real)
    (normalCut_smooth (I := I) Y x) (normalCut_range (I := I) Y x)
    (normalCut_support (I := I) Y x)

omit [NeZero (Module.finrank ℝ E)] in
theorem normalTotal_inner
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ∀ (z : E), z ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) Y.metric x / 4) → ∀ v w : E,
      (normalTotal (I := I) Y x).inner z
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm v)
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm w) =
        normalCoordMetric (I := I) Y x z v w := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : SigmaCompactSpace (normalBall (I := I) Y x) :=
    normalBallSigma (I := I) Y x
  let : SigmaCompactSpace (normalImage (I := I) Y x) :=
    normalImageSigma (I := I) Y x
  intro z hz v w
  have hsub := normalInner_sub (I := I) Y x
  let zU : normalBall (I := I) Y x := ⟨z, hsub hz⟩
  have hv : (show TangentSpace 𝓘(Real, E) zU from
      (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm v) =
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) zU).symm v := by
    apply (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) zU).injective
    simp only [      tangentSpaceModelContinuousLinearEquiv_symm_apply]
  have hw : (show TangentSpace 𝓘(Real, E) zU from
      (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm w) =
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) zU).symm w := by
    apply (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) zU).injective
    simp only [      tangentSpaceModelContinuousLinearEquiv_symm_apply]
  calc
    (normalTotal (I := I) Y x).inner z
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm v)
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm w) =
        (normalMetric (I := I) Y x).inner zU
          (show TangentSpace 𝓘(Real, E) zU from
            (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm v)
          (show TangentSpace 𝓘(Real, E) zU from
            (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm w) := by
      simpa only [normalTotal] using
        bumpExtendOpen_eq_gU_on (I := 𝓘(Real, E))
          (modelFlatMetric (I := I) Y x) (normalBall (I := I) Y x)
          (normalMetric (I := I) Y x) (normalCut (I := I) Y x : E → Real)
          (normalCut_smooth (I := I) Y x) (normalCut_range (I := I) Y x)
          (normalCut_support (I := I) Y x)
          (Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric x / 4))
          (fun q hq ↦ normalCut_one (I := I) Y x hq) hsub z hz
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm v)
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm w)
    _ = (normalMetric (I := I) Y x).inner zU
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) zU).symm v)
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) zU).symm w) := by
      rw [hv, hw]
    _ = normalCoordMetric (I := I) Y x z v w :=
      normalMetric_inner (I := I) Y x zU v w

omit [NeZero (Module.finrank ℝ E)] in
theorem normalTotal_eq
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ∀ (z : E), z ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) Y.metric x / 4) →
      tangentBilinearFormToModel z ((normalTotal (I := I) Y x).inner z) =
        normalCoordMetric (I := I) Y x z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [tangentBilinearFormToModel_apply]
  exact normalTotal_inner (I := I) Y x z hz v w

omit [NeZero (Module.finrank ℝ E)] in
theorem normal_cov_eq
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ∀ (z : E), z ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) Y.metric x / 4) →
    ∀ (hco : IsCoercive (normalCoordMetric (I := I) Y x z)) (v w : E),
    tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z
        ((DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric
          (I := 𝓘(Real, E)) (normalTotal (I := I) Y x)
          (constantModelVectorField w) z)
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm v)) =
      MetricKoszul.koszulVec hco
        (fderiv Real (normalCoordMetric (I := I) Y x) z) v w := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz hco v w
  have hsub := normalInner_sub (I := I) Y x
  have hB : (fun y : E ↦
      tangentBilinearFormToModel y ((normalTotal (I := I) Y x).inner y)) =ᶠ[nhds z]
        normalCoordMetric (I := I) Y x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact normalTotal_eq (I := I) Y x y hy
  have hdiff : DifferentiableAt Real (normalCoordMetric (I := I) Y x) z := by
    exact ((normal_coord_metric_cont_diff_on_exp_ball (I := I) Y x).contDiffAt
      (Metric.isOpen_ball.mem_nhds (hsub hz))).differentiableAt (by simp)
  exact DifferentialGeometry.Geometry.Connection.const_cov_eq_nhds
    (normalTotal (I := I) Y x) (normalCoordMetric (I := I) Y x)
    hB hdiff hco v w

omit [NeZero (Module.finrank ℝ E)] in
theorem normal_cov_eq_fderiv
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ∀ (z : E), z ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) Y.metric x / 4) →
    ∀ (hco : IsCoercive (normalCoordMetric (I := I) Y x z))
      (V : E → E)
      (_hV : MDifferentiableAt 𝓘(Real, E)
        (𝓘(Real, E).prod 𝓘(Real, E))
        (fun y : E ↦
          (⟨y, (tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(Real, E)) y).symm (V y)⟩ :
              TangentBundle 𝓘(Real, E) E)) z)
      (v : E),
    tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z
        ((DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric
          (I := 𝓘(Real, E)) (normalTotal (I := I) Y x)
          (fun y : E ↦
            (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) y).symm (V y)) z)
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z).symm v)) =
      fderiv Real V z v +
        MetricKoszul.koszulVec hco
          (fderiv Real (normalCoordMetric (I := I) Y x) z) v (V z) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz hco V _hV v
  have hsub := normalInner_sub (I := I) Y x
  have hB : (fun y : E ↦
      tangentBilinearFormToModel y ((normalTotal (I := I) Y x).inner y)) =ᶠ[nhds z]
        normalCoordMetric (I := I) Y x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact normalTotal_eq (I := I) Y x y hy
  have hdiff : DifferentiableAt Real (normalCoordMetric (I := I) Y x) z := by
    exact ((normal_coord_metric_cont_diff_on_exp_ball (I := I) Y x).contDiffAt
      (Metric.isOpen_ball.mem_nhds (hsub hz))).differentiableAt (by simp)
  exact DifferentialGeometry.Geometry.Connection.cov_eq_fderiv_add
    (normalTotal (I := I) Y x) (normalCoordMetric (I := I) Y x)
    hB hdiff hco V _hV v

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/Extension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/Flow.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set
open scoped Manifold ContDiff NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E]
variable {H : Type uH} [TopologicalSpace H]

section RawNormalPhase

variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

noncomputable def normalAccel
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : E × E) : E := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  letI : T2Space Y.M := Y.t2
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact -tangentSpaceModelContinuousLinearEquiv
    (I := modelWithCornersSelf Real E) z.1
    ((DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric
      (I := modelWithCornersSelf Real E) (normalTotal (I := I) Y x)
      (constantModelVectorField z.2) z.1)
      ((tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z.1).symm z.2))

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem normalAccel_zero
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    normalAccel (I := I) Y x (0 : E × E) = 0 := by
  unfold normalAccel
  change -tangentSpaceModelContinuousLinearEquiv
    (I := modelWithCornersSelf Real E) (0 : E)
    ((DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric
      (I := modelWithCornersSelf Real E) (normalTotal (I := I) Y x)
      (constantModelVectorField (0 : E)) (0 : E))
      ((tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) (0 : E)).symm (0 : E))) = 0
  rw [DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_apply]
  have hz :
      DifferentialGeometry.Geometry.Connection.leviCivitaConnectionAt (I := 𝓘(Real, E))
        (normalTotal (I := I) Y x) (constantModelVectorField (0 : E))
        (0 : E)
        ((tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersSelf Real E) (0 : E)).symm (0 : E)) = 0 :=
    ContinuousLinearMap.map_zero _
  rw [hz, map_zero, neg_zero]

def normalPhaseBox (r : Real) (R : ℝ≥0) : Set (E × E) :=
  {z | z.1 ∈ Metric.ball (0 : E) r ∧ ‖z.2‖ ≤ (R : Real)}

def normalPhaseK
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X) (R : ℝ≥0) : ℝ≥0 where
  val := (6 * (h.metricC 1) ^ 2 + 3 * h.metricC 2) * (R : Real) ^ 2 +
    6 * h.metricC 1 * (R : Real)
  property := by
    have hA : 0 ≤ 6 * (h.metricC 1) ^ 2 + 3 * h.metricC 2 :=
      add_nonneg
        (mul_nonneg (by norm_num) (sq_nonneg (h.metricC 1)))
        (mul_nonneg (by norm_num) (h.metricC_nonneg 2))
    exact add_nonneg
      (mul_nonneg hA (sq_nonneg (R : Real)))
      (mul_nonneg (mul_nonneg (by norm_num) (h.metricC_nonneg 1)) R.coe_nonneg)

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPhaseK_mono
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    {R S : ℝ≥0} (hRS : R ≤ S) : normalPhaseK h R ≤ normalPhaseK h S := by
  apply NNReal.coe_le_coe.mp
  have hRS' : (R : ℝ) ≤ (S : ℝ) := by exact_mod_cast hRS
  have hsq : (R : ℝ) ^ 2 ≤ (S : ℝ) ^ 2 := by
    nlinarith [R.coe_nonneg, S.coe_nonneg]
  have hA : 0 ≤ 6 * (h.metricC 1) ^ 2 + 3 * h.metricC 2 :=
    add_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg (h.metricC 1)))
      (mul_nonneg (by norm_num) (h.metricC_nonneg 2))
  have hB : 0 ≤ 6 * h.metricC 1 :=
    mul_nonneg (by norm_num) (h.metricC_nonneg 1)
  exact add_le_add
    (mul_le_mul_of_nonneg_left hsq hA)
    (mul_le_mul_of_nonneg_left hRS' hB)

omit [NeZero (Module.finrank ℝ E)] in
theorem normalAccel_eq
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ∀ (z : E × E), z.1 ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) Y.metric x / 4) →
    ∀ hco : IsCoercive (normalCoordMetric (I := I) Y x z.1),
      normalAccel (I := I) Y x z =
        -MetricKoszul.koszulVec hco
          (fderiv Real (normalCoordMetric (I := I) Y x) z.1) z.2 z.2 := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz hco
  unfold normalAccel
  rw [normal_cov_eq (I := I) Y x z.1 hz hco z.2 z.2]

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPhase_eq_spray
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ∀ (z : E × E),
      z.1 ∈ Metric.ball (0 : E)
        (expMapC2Radius (I := I) Y.metric x / 4) →
      ∀ _hco : IsCoercive (normalCoordMetric (I := I) Y x z.1),
        PhaseFlow.phaseField (normalAccel (I := I) Y x) z =
          MetricKoszul.metricSpray (normalCoordMetric (I := I) Y x) z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz hco
  rw [MetricKoszul.metricSpray_eq _ _ hco]
  change (z.2, normalAccel (I := I) Y x z) = _
  rw [normalAccel_eq (I := I) Y x z hz hco]

omit [NeZero (Module.finrank ℝ E)] in
theorem normalAccel_norm
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    (k : Nat) (x : (X.obj k).M) {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (h.radius k x))
    (hrQuarter :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric x / 4))
    (R : ℝ≥0) (z : E × E) (hz : z ∈ normalPhaseBox r R) :
    ‖normalAccel (I := I) (X.obj k) x z‖ ≤
      3 * h.metricC 1 * (R : Real) ^ 2 := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
  rw [normalAccel_eq (I := I) (X.obj k) x z (hrQuarter hz.1)
    ((h.metric_equiv k x).coercive (hrMetric hz.1)), norm_neg]
  calc
    ‖MetricKoszul.koszulVec ((h.metric_equiv k x).coercive (hrMetric hz.1))
        (fderiv Real (normalCoordMetric (I := I) (X.obj k) x) z.1) z.2 z.2‖ ≤
        3 * h.metricC 1 * ‖z.2‖ * ‖z.2‖ :=
      h.koszul_vec_norm_le k x (hrMetric hz.1) z.2 z.2
    _ ≤ 3 * h.metricC 1 * (R : Real) * (R : Real) := by
      have hC : 0 ≤ 3 * h.metricC 1 :=
        mul_nonneg (by norm_num) (h.metricC_nonneg 1)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_self_le_mul_self (norm_nonneg z.2) hz.2) hC
    _ = 3 * h.metricC 1 * (R : Real) ^ 2 := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem normalAccel_lip
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    (k : Nat) (x : (X.obj k).M) {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (h.radius k x))
    (hrQuarter :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric x / 4))
    (R : ℝ≥0) :
    LipschitzOnWith (normalPhaseK h R)
      (normalAccel (I := I) (X.obj k) x) (normalPhaseBox r R) := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
  have hquarter : Metric.ball (0 : E)
      (expMapC2Radius (I := I) (X.obj k).metric x / 4) ⊆
      Metric.ball (0 : E) (expMapC2Radius (I := I) (X.obj k).metric x) := by
    change Metric.ball (0 : E)
      (expMapC2Radius (I := I) (X.obj k).metric x / 4) ⊆
        (normalBall (I := I) (X.obj k) x : Set E)
    exact normalInner_sub (I := I) (X.obj k) x
  have hrExp : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (expMapC2Radius (I := I) (X.obj k).metric x) :=
    hrQuarter.trans hquarter
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz y hy
  have hraw := h.koszul_accel_lip_on k x hrMetric hrExp R.coe_nonneg
    hz.1 hy.1 hz.2 hy.2
  rw [normalAccel_eq (I := I) (X.obj k) x z (hrQuarter hz.1)
      ((h.metric_equiv k x).coercive (hrMetric hz.1)),
    normalAccel_eq (I := I) (X.obj k) x y (hrQuarter hy.1)
      ((h.metric_equiv k x).coercive (hrMetric hy.1))]
  simp only [dist_eq_norm, neg_sub_neg]
  rw [norm_sub_rev]
  change _ ≤
    ((6 * h.metricC 1 ^ 2 + 3 * h.metricC 2) * (R : Real) ^ 2 +
      6 * h.metricC 1 * (R : Real)) * ‖z - y‖
  exact hraw

omit [NeZero (Module.finrank ℝ E)] in
theorem normalDiag_approx
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    (k : Nat) (x : (X.obj k).M) {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (h.radius k x))
    (hrQuarter :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric x / 4))
    (R : ℝ≥0) {u : Set (E × E)} {Φ : (E × E) → Real → E × E}
    (hinit : ∀ z ∈ u, Φ z 0 = z)
    (hcont : ∀ z ∈ u, ContinuousOn (Φ z) (Icc 0 1))
    (hderiv : ∀ z ∈ u, ∀ t ∈ Ico 0 1,
      HasDerivWithinAt (Φ z)
        (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t)) (Ici t) t)
    (hmem : ∀ z ∈ u, ∀ t ∈ Ico 0 1, Φ z t ∈ normalPhaseBox r R) :
    ApproximatesLinearOn (fun z ↦ (z.1, (Φ z 1).1))
      PhaseFlow.freeDiag u (PhaseFlow.phaseErr (normalPhaseK h R)) := by
  exact PhaseFlow.phase_diag_approx
    (normalAccel_lip (I := I) h k x hrMetric hrQuarter R)
    hinit hcont hderiv hmem

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_normalFlow
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    (k : Nat) (x : (X.obj k).M) {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (h.radius k x))
    (hrQuarter :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric x / 4))
    (q : NNReal) (hq : 0 < q)
    (hqPos : 4 * (q : Real) < r)
    (hqAcc : 3 * h.metricC 1 * (2 * (q : Real)) ^ 2 ≤ (q : Real)) :
    ∃ Φ : (E × E) → Real → E × E,
      (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        ContinuousOn (Φ z) (Icc 0 1)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Ico 0 1,
        HasDerivWithinAt (Φ z)
          (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t))
          (Ici t) t) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc 0 1,
        Φ z t ∈ normalPhaseBox r (2 * q)) ∧
      ApproximatesLinearOn (fun z ↦ (z.1, (Φ z 1).1)) PhaseFlow.freeDiag
        (Metric.closedBall (0 : E × E) q)
        (PhaseFlow.phaseErr (normalPhaseK h (2 * q))) := by
  let P : NNReal := 4 * q
  let V : NNReal := 2 * q
  let half : NNReal := 1 / 2
  let A : NNReal :=
    ⟨3 * h.metricC 1 * (V : Real) ^ 2,
      mul_nonneg (mul_nonneg (by norm_num) (h.metricC_nonneg 1)) (sq_nonneg _)⟩
  have hP : 0 < P := by
    dsimp only [P]
    positivity
  have hV : 0 < V := by
    dsimp only [V]
    positivity
  have hbox : PhaseFlow.phaseBox (E := E) P V ⊆ normalPhaseBox r V := by
    intro z hz
    refine ⟨?_, hz.2⟩
    rw [mem_ball_zero_iff]
    apply hz.1.trans_lt
    change 4 * (q : Real) < r
    exact hqPos
  have haLip : LipschitzOnWith (normalPhaseK h V)
      (normalAccel (I := I) (X.obj k) x) (PhaseFlow.phaseBox P V) :=
    (normalAccel_lip (I := I) h k x hrMetric hrQuarter V).mono hbox
  have haNorm : ∀ z ∈ PhaseFlow.phaseBox (E := E) P V,
      ‖normalAccel (I := I) (X.obj k) x z‖ ≤ (A : Real) := by
    intro z hz
    change ‖normalAccel (I := I) (X.obj k) x z‖ ≤
      3 * h.metricC 1 * (V : Real) ^ 2
    exact normalAccel_norm (I := I) h k x hrMetric hrQuarter V z (hbox hz)
  have hVP : V ≤ half * P := by
    rw [← NNReal.coe_le_coe]
    change (2 : Real) * (q : Real) ≤ (1 / 2 : Real) * (4 * (q : Real))
    nlinarith
  have hAV : A ≤ half * V := by
    rw [← NNReal.coe_le_coe]
    change 3 * h.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (1 / 2 : Real) * (2 * (q : Real))
    simpa using hqAcc
  have hhalf : (half : Real) ≤ 1 - (half : Real) := by
    norm_num [half]
  obtain ⟨Φ, hΦ⟩ := PhaseFlow.exists_fenced (E := E) hP hV haLip haNorm hVP hAV hhalf
  have hqP : q ≤ half * P := by
    rw [← NNReal.coe_le_coe]
    change (q : Real) ≤ (1 / 2 : Real) * (4 * (q : Real))
    nlinarith [q.coe_nonneg]
  have hqV : q ≤ half * V := by
    rw [← NNReal.coe_le_coe]
    change (q : Real) ≤ (1 / 2 : Real) * (2 * (q : Real))
    nlinarith
  have hscale := PhaseFlow.scale_maps_ball (E := E) hP hV hqP hqV
  have hspec : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      Φ z 0 = z ∧
      ContinuousOn (Φ z) (Icc 0 1) ∧
      (∀ t ∈ Ico 0 1,
        HasDerivWithinAt (Φ z)
          (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t))
          (Ici t) t) ∧
      ∀ t ∈ Icc 0 1, Φ z t ∈ normalPhaseBox r V := by
    intro z hz
    have hs := hΦ z (hscale hz)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, fun t ht ↦ hbox (hs.2.2.2 t ht)⟩
  have hinit : ∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z :=
    fun z hz ↦ (hspec z hz).1
  have hcont : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ContinuousOn (Φ z) (Icc 0 1) := fun z hz ↦ (hspec z hz).2.1
  have hderiv : ∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Ico 0 1,
      HasDerivWithinAt (Φ z)
        (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t))
        (Ici t) t := fun z hz ↦ (hspec z hz).2.2.1
  have hmem : ∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc 0 1,
      Φ z t ∈ normalPhaseBox r V := fun z hz ↦ (hspec z hz).2.2.2
  have happ := normalDiag_approx (I := I) h k x hrMetric hrQuarter V
    hinit hcont hderiv (fun z hz t ht ↦ hmem z hz t ⟨ht.1, ht.2.le⟩)
  simpa only [V] using ⟨Φ, hinit, hcont, hderiv, hmem, happ⟩

end RawNormalPhase

section ControlledChartPhase

variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

section ChartPhase

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable [T2Space (TangentBundle I M)]

def chartPhaseK (g : SmoothRiemannianMetric I M) {p : M}
    {c : NormalBallChart (I := I) p} (b : c.MetricBounds g)
    (R : ℝ≥0) : ℝ≥0 where
  val := (6 * (b.C 1) ^ 2 + 3 * b.C 2) * (R : Real) ^ 2 +
    6 * b.C 1 * (R : Real)
  property := by
    have hA : 0 ≤ 6 * (b.C 1) ^ 2 + 3 * b.C 2 :=
      add_nonneg
        (mul_nonneg (by norm_num) (sq_nonneg (b.C 1)))
        (mul_nonneg (by norm_num) (b.C_nonneg 2))
    exact add_nonneg
      (mul_nonneg hA (sq_nonneg (R : Real)))
      (mul_nonneg (mul_nonneg (by norm_num) (b.C_nonneg 1)) R.coe_nonneg)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [T2Space (TangentBundle I M)] in
theorem chartPhaseK_mono (g : SmoothRiemannianMetric I M) {p : M}
    {c : NormalBallChart (I := I) p} (b : c.MetricBounds g)
    {R S : ℝ≥0} (hRS : R ≤ S) :
    chartPhaseK g b R ≤ chartPhaseK g b S := by
  apply NNReal.coe_le_coe.mp
  have hRS' : (R : ℝ) ≤ (S : ℝ) := by exact_mod_cast hRS
  have hsq : (R : ℝ) ^ 2 ≤ (S : ℝ) ^ 2 := by
    nlinarith [R.coe_nonneg, S.coe_nonneg]
  have hA : 0 ≤ 6 * (b.C 1) ^ 2 + 3 * b.C 2 :=
    add_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg (b.C 1)))
      (mul_nonneg (by norm_num) (b.C_nonneg 2))
  have hB : 0 ≤ 6 * b.C 1 :=
    mul_nonneg (by norm_num) (b.C_nonneg 1)
  exact add_le_add
    (mul_le_mul_of_nonneg_left hsq hA)
    (mul_le_mul_of_nonneg_left hRS' hB)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartAccel_norm (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) (b : c.MetricBounds g)
    {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) b.radius)
    (hrQuarter : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (c.radius / 4))
    (R : ℝ≥0) (z : E × E) (hz : z ∈ normalPhaseBox r R) :
    ‖c.accel g z‖ ≤ 3 * b.C 1 * (R : Real) ^ 2 := by
  rw [c.accel_eq g z (hrQuarter hz.1)
    (b.equiv.coercive g (hrMetric hz.1)), norm_neg]
  calc
    ‖MetricKoszul.koszulVec
        (b.equiv.coercive g (hrMetric hz.1))
        (fderiv Real (c.metric g) z.1) z.2 z.2‖ ≤
        3 * b.C 1 * ‖z.2‖ * ‖z.2‖ :=
      b.koszul_vec_norm_le g (hrMetric hz.1) z.2 z.2
    _ ≤ 3 * b.C 1 * (R : Real) * (R : Real) := by
      have hC : 0 ≤ 3 * b.C 1 :=
        mul_nonneg (by norm_num) (b.C_nonneg 1)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_self_le_mul_self (norm_nonneg z.2) hz.2) hC
    _ = 3 * b.C 1 * (R : Real) ^ 2 := by ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartAccel_lip (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) (b : c.MetricBounds g)
    {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) b.radius)
    (hrQuarter : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (c.radius / 4))
    (R : ℝ≥0) :
    LipschitzOnWith (chartPhaseK g b R)
      (c.accel g) (normalPhaseBox r R) := by
  have hinner : Metric.ball (0 : E) (c.radius / 4) ⊆
      Metric.ball (0 : E) c.radius := by
    have hlt : c.radius / 4 < c.radius := by
      nlinarith [c.radius_pos]
    exact Metric.ball_subset_ball hlt.le
  have hrChart : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) c.radius :=
    hrQuarter.trans hinner
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz y hy
  have hraw := b.koszul_accel_lip_on g hrMetric hrChart R.coe_nonneg
    hz.1 hy.1 hz.2 hy.2
  rw [c.accel_eq g z (hrQuarter hz.1)
      (b.equiv.coercive g (hrMetric hz.1)),
    c.accel_eq g y (hrQuarter hy.1)
      (b.equiv.coercive g (hrMetric hy.1))]
  simp only [dist_eq_norm, neg_sub_neg]
  rw [norm_sub_rev]
  change _ ≤
    ((6 * b.C 1 ^ 2 + 3 * b.C 2) * (R : Real) ^ 2 +
      6 * b.C 1 * (R : Real)) * ‖z - y‖
  exact hraw

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartDiag_approx (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) (b : c.MetricBounds g)
    {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) b.radius)
    (hrQuarter : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (c.radius / 4))
    (R : ℝ≥0) {u : Set (E × E)} {Φ : (E × E) → Real → E × E}
    (hinit : ∀ z ∈ u, Φ z 0 = z)
    (hcont : ∀ z ∈ u, ContinuousOn (Φ z) (Icc 0 1))
    (hderiv : ∀ z ∈ u, ∀ t ∈ Ico 0 1,
      HasDerivWithinAt (Φ z)
        (PhaseFlow.phaseField (c.accel g) (Φ z t)) (Ici t) t)
    (hmem : ∀ z ∈ u, ∀ t ∈ Ico 0 1, Φ z t ∈ normalPhaseBox r R) :
    ApproximatesLinearOn (fun z ↦ (z.1, (Φ z 1).1))
      PhaseFlow.freeDiag u (PhaseFlow.phaseErr (chartPhaseK g b R)) := by
  exact PhaseFlow.phase_diag_approx
    (chartAccel_lip g c b hrMetric hrQuarter R)
    hinit hcont hderiv hmem

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem exists_chartFlow (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) (b : c.MetricBounds g)
    {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) b.radius)
    (hrQuarter : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (c.radius / 4))
    (q : NNReal) (hq : 0 < q)
    (hqPos : 4 * (q : Real) < r)
    (hqAcc : 3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤ (q : Real)) :
    ∃ Φ : (E × E) → Real → E × E,
      (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        ContinuousOn (Φ z) (Icc 0 1)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Ico 0 1,
        HasDerivWithinAt (Φ z)
          (PhaseFlow.phaseField (c.accel g) (Φ z t))
          (Ici t) t) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc 0 1,
        Φ z t ∈ normalPhaseBox r (2 * q)) ∧
      ApproximatesLinearOn (fun z ↦ (z.1, (Φ z 1).1))
        PhaseFlow.freeDiag (Metric.closedBall (0 : E × E) q)
        (PhaseFlow.phaseErr (chartPhaseK g b (2 * q))) := by
  let P : NNReal := 4 * q
  let V : NNReal := 2 * q
  let half : NNReal := 1 / 2
  let A : NNReal :=
    ⟨3 * b.C 1 * (V : Real) ^ 2,
      mul_nonneg (mul_nonneg (by norm_num) (b.C_nonneg 1)) (sq_nonneg _)⟩
  have hP : 0 < P := by
    dsimp only [P]
    positivity
  have hV : 0 < V := by
    dsimp only [V]
    positivity
  have hbox : PhaseFlow.phaseBox (E := E) P V ⊆
      normalPhaseBox r V := by
    intro z hz
    refine ⟨?_, hz.2⟩
    rw [mem_ball_zero_iff]
    apply hz.1.trans_lt
    change 4 * (q : Real) < r
    exact hqPos
  have haLip : LipschitzOnWith (chartPhaseK g b V)
      (c.accel g) (PhaseFlow.phaseBox P V) :=
    (chartAccel_lip g c b hrMetric hrQuarter V).mono hbox
  have haNorm : ∀ z ∈ PhaseFlow.phaseBox (E := E) P V,
      ‖c.accel g z‖ ≤ (A : Real) := by
    intro z hz
    change ‖c.accel g z‖ ≤ 3 * b.C 1 * (V : Real) ^ 2
    exact chartAccel_norm g c b hrMetric hrQuarter V z (hbox hz)
  have hVP : V ≤ half * P := by
    rw [← NNReal.coe_le_coe]
    change (2 : Real) * (q : Real) ≤
      (1 / 2 : Real) * (4 * (q : Real))
    nlinarith
  have hAV : A ≤ half * V := by
    rw [← NNReal.coe_le_coe]
    change 3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤
      (1 / 2 : Real) * (2 * (q : Real))
    simpa using hqAcc
  have hhalf : (half : Real) ≤ 1 - (half : Real) := by
    norm_num [half]
  obtain ⟨Φ, hΦ⟩ :=
    PhaseFlow.exists_fenced (E := E) hP hV haLip haNorm hVP hAV hhalf
  have hqP : q ≤ half * P := by
    rw [← NNReal.coe_le_coe]
    change (q : Real) ≤ (1 / 2 : Real) * (4 * (q : Real))
    nlinarith [q.coe_nonneg]
  have hqV : q ≤ half * V := by
    rw [← NNReal.coe_le_coe]
    change (q : Real) ≤ (1 / 2 : Real) * (2 * (q : Real))
    nlinarith
  have hscale := PhaseFlow.scale_maps_ball (E := E) hP hV hqP hqV
  have hspec : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      Φ z 0 = z ∧
      ContinuousOn (Φ z) (Icc 0 1) ∧
      (∀ t ∈ Ico 0 1,
        HasDerivWithinAt (Φ z)
          (PhaseFlow.phaseField (c.accel g) (Φ z t))
          (Ici t) t) ∧
      ∀ t ∈ Icc 0 1, Φ z t ∈ normalPhaseBox r V := by
    intro z hz
    have hs := hΦ z (hscale hz)
    exact ⟨hs.1, hs.2.1, hs.2.2.1,
      fun t ht ↦ hbox (hs.2.2.2 t ht)⟩
  have hinit : ∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z :=
    fun z hz ↦ (hspec z hz).1
  have hcont : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ContinuousOn (Φ z) (Icc 0 1) :=
    fun z hz ↦ (hspec z hz).2.1
  have hderiv : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ∀ t ∈ Ico 0 1,
      HasDerivWithinAt (Φ z)
        (PhaseFlow.phaseField (c.accel g) (Φ z t))
        (Ici t) t :=
    fun z hz ↦ (hspec z hz).2.2.1
  have hmem : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ∀ t ∈ Icc 0 1, Φ z t ∈ normalPhaseBox r V :=
    fun z hz ↦ (hspec z hz).2.2.2
  have happ := chartDiag_approx g c b hrMetric hrQuarter V
    hinit hcont hderiv
      (fun z hz t ht ↦ hmem z hz t ⟨ht.1, ht.2.le⟩)
  simpa only [V] using ⟨Φ, hinit, hcont, hderiv, hmem, happ⟩

end ChartPhase

end ControlledChartPhase

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/Flow.lean ======
