-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/Pullback/Cartan/Cancellation.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/VariationalEquation/VariationalFlow.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Submission.DG.Geometry.Metric.LieDerivative.Cartan
import Submission.DG.Geometry.Metric.DeTurck.VectorField
import Submission.DG.Bundle.VectorField.Pushforward
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Submission.DG.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.ManifoldIntegralFlow

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/Pullback/Cartan/Cancellation.lean ======
section

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow
namespace Pullback

open Bundle
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.PDE.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem neg_lieDerivMetric_eq_neg_killing_sum
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (y : M) (p q : TangentSpace I y) :
    -lieDerivMetric (I := I) g X y p q =
      (-g.inner y ((LeviCivita (I := I) g)
          (X : ∀ x : M, TangentSpace I x) y p) q)
      + (-g.inner y p ((LeviCivita (I := I) g)
          (X : ∀ x : M, TangentSpace I x) y q)) := by
  rw [cartan_formula_for_lie_deriv_metric (I := I) g X y p q]
  ring

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lie_deriv_metric_neg_eq_pushforward_variation_sum
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (y : M) (p q : TangentSpace I y)
    (A' B' : ℝ)
    (h_A_value : A' = -g.inner y ((LeviCivita (I := I) g)
        (X : ∀ x : M, TangentSpace I x) y p) q)
    (h_B_value : B' = -g.inner y p ((LeviCivita (I := I) g)
        (X : ∀ x : M, TangentSpace I x) y q)) :
    A' + B' = -lieDerivMetric (I := I) g X y p q := by
  rw [h_A_value, h_B_value]
  rw [neg_lieDerivMetric_eq_neg_killing_sum (I := I) g X y p q]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem pushforward_pairing_deriv_eq_neg_lieDerivMetric_of_sum
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (y : M) (p q : TangentSpace I y)
    (A' B' Lpush : ℝ)
    (h_sum : Lpush = A' + B')
    (h_AB : A' + B' = -lieDerivMetric (I := I) g X y p q) :
    Lpush = -lieDerivMetric (I := I) g X y p q := by
  rw [h_sum, h_AB]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem cartan_cancellation_value_identity
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (y : M) (p q : TangentSpace I y)
    (A' B' Lpush : ℝ)
    (h_A_value : A' = -g.inner y ((LeviCivita (I := I) g)
        (X : ∀ x : M, TangentSpace I x) y p) q)
    (h_B_value : B' = -g.inner y p ((LeviCivita (I := I) g)
        (X : ∀ x : M, TangentSpace I x) y q))
    (h_sum : Lpush = A' + B') :
    Lpush = -lieDerivMetric (I := I) g X y p q :=
  pushforward_pairing_deriv_eq_neg_lieDerivMetric_of_sum (I := I) g X y p q A' B' Lpush h_sum
    (lie_deriv_metric_neg_eq_pushforward_variation_sum (I := I) g X y p q
      A' B' h_A_value h_B_value)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem hasDerivAt_pushforward_pairing_eq_neg_lieDerivMetric
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M)
    (v w : TangentSpace I x)
    (Lpush A' B' : ℝ)
    (h_A : HasDerivAt
      (fun s : ℝ => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam t : M → M) x w))
      A' t)
    (h_B : HasDerivAt
      (fun s : ℝ => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      B' t)
    (h_A_value : A' = -g.inner (Φ_fam t x)
      ((LeviCivita (I := I) g) (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v))
      (mfderiv I I (Φ_fam t : M → M) x w))
    (h_B_value : B' = -g.inner (Φ_fam t x)
      (mfderiv I I (Φ_fam t : M → M) x v)
      ((LeviCivita (I := I) g) (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x w)))
    (h_total : HasDerivAt
      (fun s : ℝ => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      Lpush t)
    (h_sum : Lpush = A' + B') :
    HasDerivAt
      (fun s : ℝ => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (-lieDerivMetric (I := I) g X (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (mfderiv I I (Φ_fam t : M → M) x w)) t := by
  let _ := h_A; let _ := h_B
  have hL : Lpush = -lieDerivMetric (I := I) g X (Φ_fam t x)
      (mfderiv I I (Φ_fam t : M → M) x v)
      (mfderiv I I (Φ_fam t : M → M) x w) :=
    cartan_cancellation_value_identity (I := I) g X (Φ_fam t x)
      (mfderiv I I (Φ_fam t : M → M) x v)
      (mfderiv I I (Φ_fam t : M → M) x w)
      A' B' Lpush h_A_value h_B_value h_sum
  convert h_total using 1
  exact hL.symm

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurck_pullback_cartan_cancellation
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (g_bg : SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M)
    (v w : TangentSpace I x)
    (A' B' Lpush : ℝ)
    (h_A_value : A' = -(g_DT t).inner (Φ_fam t x)
      ((LeviCivita (I := I) (g_DT t))
        (deTurckVF (I := I) (g_DT t) g_bg :
            ∀ x : M, TangentSpace I x) (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v))
      (mfderiv I I (Φ_fam t : M → M) x w))
    (h_B_value : B' = -(g_DT t).inner (Φ_fam t x)
      (mfderiv I I (Φ_fam t : M → M) x v)
      ((LeviCivita (I := I) (g_DT t))
        (deTurckVF (I := I) (g_DT t) g_bg :
            ∀ x : M, TangentSpace I x) (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x w)))
    (h_sum : Lpush = A' + B') :
    Lpush = -lieDerivMetric (I := I) (g_DT t)
      (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
      (mfderiv I I (Φ_fam t : M → M) x v)
      (mfderiv I I (Φ_fam t : M → M) x w) :=
  cartan_cancellation_value_identity (I := I) (g_DT t)
    (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
    (mfderiv I I (Φ_fam t : M → M) x v)
    (mfderiv I I (Φ_fam t : M → M) x w)
    A' B' Lpush h_A_value h_B_value h_sum

end Pullback
end RicciFlow
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/Pullback/Cartan/Cancellation.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/VariationalEquation/VariationalFlow.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace ODE

open Bundle Set
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow.Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem variational_flow_inner_slot1_derivative
    (g : SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x) (V' : E)
    (hu : HasDerivAt (fun s : ℝ => (mfderiv I I (Φ_fam s : M → M) x v : E)) V' t) :
    HasDerivAt
      (fun s => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam t : M → M) x w))
      (g.inner (Φ_fam t x) V' (mfderiv I I (Φ_fam t : M → M) x w)) t := by
  set y := Φ_fam t x
  set c : E := mfderiv I I (Φ_fam t : M → M) x w with hc
  set L : E →L[ℝ] ℝ := (g.inner y).flip c with hL
  have hcomp : HasDerivAt (fun s => L (mfderiv I I (Φ_fam s : M → M) x v : E)) (L V') t :=
    L.hasFDerivAt.comp_hasDerivAt t hu
  have hfun : (fun s => L (mfderiv I I (Φ_fam s : M → M) x v : E))
      = (fun s => g.inner y (mfderiv I I (Φ_fam s : M → M) x v) c) := by
    funext s; rw [hL]; rfl
  rw [hfun] at hcomp
  have hval : L V' = g.inner y V' c := by rw [hL]; rfl
  rw [hval] at hcomp
  exact hcomp

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem variational_flow_inner_slot2_derivative
    (g : SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x) (W' : E)
    (hw : HasDerivAt (fun s : ℝ => (mfderiv I I (Φ_fam s : M → M) x w : E)) W' t) :
    HasDerivAt
      (fun s => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (g.inner (Φ_fam t x) (mfderiv I I (Φ_fam t : M → M) x v) W') t := by
  set y := Φ_fam t x
  set c : E := mfderiv I I (Φ_fam t : M → M) x v with hc
  set L : E →L[ℝ] ℝ := g.inner y c with hL
  have hcomp : HasDerivAt (fun s => L (mfderiv I I (Φ_fam s : M → M) x w : E)) (L W') t :=
    L.hasFDerivAt.comp_hasDerivAt t hw
  have hfun : (fun s => L (mfderiv I I (Φ_fam s : M → M) x w : E))
      = (fun s => g.inner y c (mfderiv I I (Φ_fam s : M → M) x w)) := rfl
  rw [hfun] at hcomp
  exact hcomp

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem variational_flow_inner_total_derivative
    (g : SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x) (V' W' : E)
    (hu : HasDerivAt (fun s : ℝ => (mfderiv I I (Φ_fam s : M → M) x v : E)) V' t)
    (hw : HasDerivAt (fun s : ℝ => (mfderiv I I (Φ_fam s : M → M) x w : E)) W' t) :
    HasDerivAt
      (fun s => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (g.inner (Φ_fam t x) V' (mfderiv I I (Φ_fam t : M → M) x w)
        + g.inner (Φ_fam t x) (mfderiv I I (Φ_fam t : M → M) x v) W') t := by
  set y := Φ_fam t x
  set B : E →L[ℝ] E →L[ℝ] ℝ := g.inner y with hB
  set u : ℝ → E := fun s => (mfderiv I I (Φ_fam s : M → M) x v : E) with hudef
  set ww : ℝ → E := fun s => (mfderiv I I (Φ_fam s : M → M) x w : E) with hwdef
  have hprod := ContinuousLinearMap.hasDerivWithinAt_of_bilinear (B := B)
    (u := u) (v := ww) (s := Set.univ) (x := t)
    hu.hasDerivWithinAt hw.hasDerivWithinAt
  rw [hasDerivWithinAt_univ] at hprod
  rw [add_comm]
  exact hprod

def RawVariationalIdentity
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x) : Prop :=
  HasDerivAt (fun s : ℝ => (mfderiv I I (Φ_fam s : M → M) x v : E))
    (-(LeviCivita (I := I) g) (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
      (mfderiv I I (Φ_fam t : M → M) x v)) t

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem hasDerivAt_metric_inner_of_rawVariationalIdentity
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (hv_raw : RawVariationalIdentity (I := I) g X Φ_fam t x v)
    (hw_raw : RawVariationalIdentity (I := I) g X Φ_fam t x w) :
    HasDerivAt
      (fun s : ℝ => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (-lieDerivMetric (I := I) g X (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (mfderiv I I (Φ_fam t : M → M) x w)) t := by
  set y := Φ_fam t x with hy
  set dΦv : E := mfderiv I I (Φ_fam t : M → M) x v with hdΦv
  set dΦw : E := mfderiv I I (Φ_fam t : M → M) x w with hdΦw
  set Vraw : E := -(LeviCivita (I := I) g) (X : ∀ x : M, TangentSpace I x) y dΦv with hVraw
  set Wraw : E := -(LeviCivita (I := I) g) (X : ∀ x : M, TangentSpace I x) y dΦw with hWraw
  have h_A := variational_flow_inner_slot1_derivative (I := I) g Φ_fam t x v w Vraw hv_raw
  have h_B := variational_flow_inner_slot2_derivative (I := I) g Φ_fam t x v w Wraw hw_raw
  have h_total := variational_flow_inner_total_derivative (I := I) g Φ_fam t x v w
    Vraw Wraw hv_raw hw_raw
  have h_A_value : g.inner y Vraw dΦw
      = -g.inner y ((LeviCivita (I := I) g)
          (X : ∀ x : M, TangentSpace I x) y dΦv) dΦw := by
    rw [hVraw, map_neg, neg_apply]
  have h_B_value : g.inner y dΦv Wraw
      = -g.inner y dΦv ((LeviCivita (I := I) g)
          (X : ∀ x : M, TangentSpace I x) y dΦw) := by
    rw [hWraw, map_neg]
  exact hasDerivAt_pushforward_pairing_eq_neg_lieDerivMetric (I := I) g X Φ_fam t x v w
    (g.inner y Vraw dΦw + g.inner y dΦv Wraw)
    (g.inner y Vraw dΦw) (g.inner y dΦv Wraw)
    h_A h_B h_A_value h_B_value h_total rfl

end ODE
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/VariationalEquation/VariationalFlow.lean ======
