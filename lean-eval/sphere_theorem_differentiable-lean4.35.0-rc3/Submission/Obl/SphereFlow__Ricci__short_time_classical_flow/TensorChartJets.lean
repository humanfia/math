import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorJets
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.FrameRegularity
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorEncoding

/-! Coordinate jets of the actual spanning-frame tensor decoder. -/

open Bundle Set
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace SystemGeometry.SmoothSpanningFrame

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open ScalarJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {κ : Type} [Fintype κ] {ι ν : Type*} {d : ℕ}
  (F : SmoothSpanningFrame (I := I) (M := M) κ)
  (e : E ≃L[ℝ] Sys.Rn d) (x₀ : M) (basis : ι → E)

noncomputable def chartCoefficients (z : Sys.Rn d) (a : κ) (i : ι) : ℝ :=
  F.coefficients ((euclideanChart (I := I) e x₀).symm z)
    (frameMap I x₀ ((euclideanChart (I := I) e x₀).symm z) (basis i)) a

lemma chartCoefficients_contDiffOn (a : κ) (i : ι) :
    ContDiffOn ℝ ∞ (fun z => F.chartCoefficients e x₀ basis z a i)
      (euclideanChart (I := I) e x₀).target :=
  F.coefficients_euclideanChart_contDiffOn e x₀ (basis i) a

lemma chartCoefficients_D_contDiffOn (v : Sys.Rn d) (a : κ) (i : ι) :
    ContDiffOn ℝ ∞ (D v (fun z => F.chartCoefficients e x₀ basis z a i))
      (euclideanChart (I := I) e x₀).target :=
  smooth_D (euclideanChart (I := I) e x₀).open_target
    (F.chartCoefficients_contDiffOn e x₀ basis a i) v

lemma chartCoefficients_DD_contDiffOn (v w : Sys.Rn d) (a : κ) (i : ι) :
    ContDiffOn ℝ ∞ (D w (D v (fun z => F.chartCoefficients e x₀ basis z a i)))
      (euclideanChart (I := I) e x₀).target :=
  smooth_D (euclideanChart (I := I) e x₀).open_target
    (F.chartCoefficients_D_contDiffOn e x₀ basis v a i) w

noncomputable def decodeInChart (V : Sys.Rn d → κ → κ → ℝ) (i j : ι) (z : Sys.Rn d) : ℝ :=
  F.decode ((euclideanChart (I := I) e x₀).symm z) (V z)
    (frameMap I x₀ ((euclideanChart (I := I) e x₀).symm z) (basis i))
    (frameMap I x₀ ((euclideanChart (I := I) e x₀).symm z) (basis j))

lemma decodeInChart_eq (V : Sys.Rn d → κ → κ → ℝ) (i j : ι) (z : Sys.Rn d) :
    F.decodeInChart e x₀ basis V i j z =
      TensorJet.decode0 (F.chartCoefficients e x₀ basis z) (V z) i j := by
  unfold decodeInChart TensorJet.decode0 chartCoefficients
  rw [decode_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma decodeInChart_fun_eq (V : Sys.Rn d → κ → κ → ℝ) (i j : ι) :
    F.decodeInChart e x₀ basis V i j =
      fun z => TensorJet.decode0 (F.chartCoefficients e x₀ basis z) (V z) i j :=
  funext (F.decodeInChart_eq e x₀ basis V i j)

variable (V : Sys.Rn d → κ → κ → ℝ)
  (hV : ∀ a b, ContDiffOn ℝ ∞ (fun z => V z a b) (euclideanChart (I := I) e x₀).target)
  (dir : ν → Sys.Rn d)

include hV in
lemma decodeInChart_contDiffOn (i j : ι) :
    ContDiffOn ℝ ∞ (F.decodeInChart e x₀ basis V i j)
      (euclideanChart (I := I) e x₀).target := by
  rw [decodeInChart_fun_eq]
  exact TensorJet.decode0_smooth (F.chartCoefficients e x₀ basis) V
    (F.chartCoefficients_contDiffOn e x₀ basis) hV i j

include hV

lemma decodeInChart_first (r : ν) (i j : ι) :
    EqOn (D (dir r) (F.decodeInChart e x₀ basis V i j))
      (fun z => TensorJet.decode1 (F.chartCoefficients e x₀ basis z)
        (fun s a k => D (dir s) (fun y => F.chartCoefficients e x₀ basis y a k) z)
        (V z) (fun s a b => D (dir s) (fun y => V y a b) z) r i j)
      (euclideanChart (I := I) e x₀).target := by
  rw [decodeInChart_fun_eq]
  exact TensorJet.decode0_first
    (euclideanChart (I := I) e x₀).open_target (F.chartCoefficients e x₀ basis) V
    (F.chartCoefficients_contDiffOn e x₀ basis) hV dir r i j

lemma decodeInChart_second (r s : ν) (i j : ι) :
    EqOn (D (dir r) (D (dir s) (F.decodeInChart e x₀ basis V i j)))
      (fun z =>
        TensorJet.decode0 (F.chartCoefficients e x₀ basis z)
          (fun a b => D (dir r) (D (dir s) (fun y => V y a b)) z) i j +
        TensorJet.decode2Lower (F.chartCoefficients e x₀ basis z)
          (fun q a k => D (dir q) (fun y => F.chartCoefficients e x₀ basis y a k) z)
          (fun q q' a k => D (dir q) (D (dir q')
            (fun y => F.chartCoefficients e x₀ basis y a k)) z)
          (V z) (fun q a b => D (dir q) (fun y => V y a b) z) r s i j)
      (euclideanChart (I := I) e x₀).target := by
  rw [decodeInChart_fun_eq]
  exact TensorJet.decode0_second
    (euclideanChart (I := I) e x₀).open_target (F.chartCoefficients e x₀ basis) V
    (F.chartCoefficients_contDiffOn e x₀ basis) hV dir r s i j

end SystemGeometry.SmoothSpanningFrame
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
