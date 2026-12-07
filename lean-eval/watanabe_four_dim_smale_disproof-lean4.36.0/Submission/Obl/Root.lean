import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.UnitaryGroup
import Submission.Helpers
import Submission.Lib.DiffeomorphismLoops
import Submission.Obl.Disk__essentialCompactlySupportedLoop
import Submission.Obl.Root.Stereographic
import Submission.Obl.Root.NormalizeDeformation
import Submission.Obl.Sphere__straightenContraction

open scoped Manifold ContDiff
open Metric (sphere)

namespace Submission

open Lib.DiffeomorphismLoops

theorem watanabe_four_dim_smale_disproof :
    ¬ (∀ {n : ℕ} [NeZero n]
        (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
        [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]
        [CompactSpace X]
        (F F' : X × sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 →
                sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
        ContMDiff ((𝓡∂ n).prod (𝓡 4)) (𝓡 4) ∞ F →
        ContMDiff ((𝓡∂ n).prod (𝓡 4)) (𝓡 4) ∞ F' →
        (∀ x p, F  (x, F' (x, p)) = p) →
        (∀ x p, F' (x, F  (x, p)) = p) →
        ∀ (ψ_bdry : (𝓡∂ n).boundary X → Matrix.orthogonalGroup (Fin 5) ℝ),
        Continuous ψ_bdry →
        (∀ (b : (𝓡∂ n).boundary X)
           (p : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
              (F ((b : X), p) : EuclideanSpace ℝ (Fin 5)) =
                Matrix.UnitaryGroup.toLinearEquiv (ψ_bdry b)
                  (p : EuclideanSpace ℝ (Fin 5))) →
        ∃ (ψ : X → Matrix.orthogonalGroup (Fin 5) ℝ)
          (H H' : X × unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 →
                  sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
          Continuous ψ ∧
          (∀ b : (𝓡∂ n).boundary X, ψ (b : X) = ψ_bdry b) ∧
          ContMDiff ((𝓡∂ n).prod ((𝓡∂ 1).prod (𝓡 4))) (𝓡 4) ∞ H ∧
          ContMDiff ((𝓡∂ n).prod ((𝓡∂ 1).prod (𝓡 4))) (𝓡 4) ∞ H' ∧
          (∀ x t p, H  (x, t, H' (x, t, p)) = p) ∧
          (∀ x t p, H' (x, t, H  (x, t, p)) = p) ∧
          (∀ x p, H (x, 0, p) = F (x, p)) ∧
          (∀ x (p : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
              (H (x, 1, p) : EuclideanSpace ℝ (Fin 5)) =
              Matrix.UnitaryGroup.toLinearEquiv (ψ x)
                (p : EuclideanSpace ℝ (Fin 5))) ∧
          (∀ (b : (𝓡∂ n).boundary X)
             (t : unitInterval)
             (p : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
              H ((b : X), t, p) = F ((b : X), p))) := by
  intro deform
  obtain ⟨f, hcompact, hessential⟩ := Disk.essentialCompactlySupportedLoop
  let a := Obl.Root.pole
  obtain ⟨g, hchart, hnear⟩ := Obl.Root.extendStereographicLoop a f hcompact

  have hboundary (b : (𝓡∂ 1).boundary unitInterval) : g.perm b.val = Equiv.refl Sphere := by
    obtain ⟨x, hx⟩ := b
    rw [boundary_Icc] at hx
    rcases (show x = 0 ∨ x = 1 from hx) with rfl | rfl
    · exact g.at_zero
    · exact g.at_one
  have haction (b : (𝓡∂ 1).boundary unitInterval) (p : Sphere) :
      (g.perm b.val p : EuclideanSpace ℝ (Fin 5)) =
        Matrix.UnitaryGroup.toLinearEquiv (1 : Matrix.orthogonalGroup (Fin 5) ℝ)
          (p : EuclideanSpace ℝ (Fin 5)) := by
    rw [hboundary b]
    change p.val = (Matrix.UnitaryGroup.toLin' 1) p.val
    rw [Matrix.UnitaryGroup.toLin'_one]
    rfl

  obtain ⟨ψ, H, H', _, _, hH, hH', hright, hleft, hstart, hend, hfixed⟩ :=
    deform (n := 1) unitInterval
      (fun z ↦ g.perm z.1 z.2) (fun z ↦ (g.perm z.1).symm z.2) g.smooth g.smooth_inv
      (fun x p ↦ (g.perm x).apply_symm_apply p) (fun x p ↦ (g.perm x).symm_apply_apply p)
      (fun _ ↦ 1) continuous_const haction

  let square : Deformation g := {
    perm := fun b ↦ {
      toFun := fun p ↦ H (b.1, b.2, p)
      invFun := fun p ↦ H' (b.1, b.2, p)
      left_inv := hleft b.1 b.2
      right_inv := hright b.1 b.2
    }
    smooth := hH
    smooth_inv := hH'
    initial := fun x ↦ Equiv.ext (hstart x)
    left := fun t ↦ Equiv.ext fun p ↦
      (hfixed ⟨0, Icc_isBoundaryPoint_bot⟩ t p).trans (Equiv.congr_fun g.at_zero p)
    right := fun t ↦ Equiv.ext fun p ↦
      (hfixed ⟨1, Icc_isBoundaryPoint_top⟩ t p).trans (Equiv.congr_fun g.at_one p)
  }

  obtain ⟨k, hk, hjet⟩ := Obl.Root.normalizeOrthogonalEndpoint a g hnear square
    (fun x ↦ ⟨ψ x, hend x⟩)
  obtain ⟨h, hh, hcap⟩ := Sphere.straightenContraction a g hnear k hk hjet
  exact hessential (Obl.Root.restrictStereographicContraction a f g hchart h hh hcap)

end Submission
