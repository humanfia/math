import Submission.Obl.Surgery__cutTorusClutchingPeriod.ClutchingLoop

/- Adapted from this LOT tree, o020, x0089 at f23bbde, TorusChart.lean. -/

/-!
# Changing coordinates on a surgery torus

Write the disk bundle over the two-torus as a square with transitions
`a(t)` and `b(s)`. Isotopies from the identity to the two monodromies
at the corner allow us to concentrate the transition on the edge `s = 1`.
All changes of coordinates act on the same copy of the disk.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod

open Submission.Lib.TetrahedronIntegral
open Submission.Obl.Disk__smoothRepresentative
open Set Function
open scoped ContDiff Manifold

noncomputable section

abbrev DiskDiffeomorphism := E ≃ₘ[ℝ] E

/-- A smooth family of fiber coordinates on the disk in the ambient chart. -/
structure DiskCoordinates (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  map : P → DiskDiffeomorphism
  smooth : ContDiff ℝ ∞ (fun z : P × E ↦ map z.1 z.2)

namespace DiskCoordinates

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def reparam (a : DiskCoordinates P) (f : Q → P) (hf : ContDiff ℝ ∞ f) : DiskCoordinates Q :=
  ⟨a.map ∘ f, a.smooth.comp ((hf.comp contDiff_fst).prodMk contDiff_snd)⟩

def trans (a b : DiskCoordinates P) : DiskCoordinates P :=
  ⟨fun p ↦ (a.map p).trans (b.map p), b.smooth.comp (contDiff_fst.prodMk a.smooth)⟩

def symm [CompleteSpace P] (a : DiskCoordinates P) : DiskCoordinates P :=
  ⟨fun p ↦ (a.map p).symm, smooth_inverse_evaluation a.map a.smooth⟩

/-- The smooth spatial derivative, as an invertible operator on four-space. -/
def d (a : DiskDiffeomorphism) (x : E) : E ≃L[ℝ] E :=
  a.mfderivToContinuousLinearEquiv (by simp) x

theorem d_coe (a : DiskDiffeomorphism) (x : E) :
    (d a x : E →L[ℝ] E) = fderiv ℝ a x := by
  exact mfderiv_eq_fderiv

theorem d_trans (a b : DiskDiffeomorphism) (x : E) :
    d (a.trans b) x = (d a x).trans (d b (a x)) := by
  apply ContinuousLinearEquiv.coe_injective
  change (d (a.trans b) x : E →L[ℝ] E) = (d b (a x) : E →L[ℝ] E).comp (d a x : E →L[ℝ] E)
  simp only [d_coe]
  exact fderiv_comp x (b.contMDiff.contDiff.differentiable (by simp) _)
    (a.contMDiff.contDiff.differentiable (by simp) _)

theorem smooth_d (a : DiskCoordinates P) :
    ContDiff ℝ ∞ (fun z : P × E ↦ (d (a.map z.1) z.2 : E →L[ℝ] E)) := by
  simp_rw [d_coe]
  apply ContDiff.fderiv (m := ∞) (f := fun (z : P × E) y ↦ a.map z.1 y) _ contDiff_snd (by simp)
  exact a.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)

def FixedOutside (a : DiskDiffeomorphism) (r : ℝ) : Prop := ∀ x : E, r < ‖x‖ → a x = x

theorem FixedOutside.symm {a : DiskDiffeomorphism} {r : ℝ} (ha : FixedOutside a r) :
    FixedOutside a.symm r := by
  intro x hx
  apply a.injective
  simpa using (ha x hx).symm

theorem FixedOutside.trans {a b : DiskDiffeomorphism} {r : ℝ}
    (ha : FixedOutside a r) (hb : FixedOutside b r) : FixedOutside (a.trans b) r := by
  intro x hx
  change b (a x) = x
  rw [ha x hx, hb x hx]

theorem FixedOutside.derivative {a : DiskDiffeomorphism} {r : ℝ} (ha : FixedOutside a r)
    (x : E) (hx : r < ‖x‖) : d a x = ContinuousLinearEquiv.refl ℝ E := by
  apply ContinuousLinearEquiv.coe_injective
  rw [d_coe]
  have heq : (a : E → E) =ᶠ[nhds x] id :=
    ((isOpen_lt continuous_const continuous_norm).eventually_mem hx).mono ha
  rw [heq.fderiv_eq, fderiv_id]
  rfl

end DiskCoordinates

open DiskCoordinates

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod
