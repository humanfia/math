-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.NonlinearStackModels
import Submission.Lib.HS304CylindricalGeometry.BarycentricHomeomorph

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Set Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace RelativeStacks

/-- Changing the base of a selected continuous stack preserves its actual
topology and all its vertical coordinates. -/
def baseHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
    (e : X ≃ₜ Y) (r : Fin (k + 2) → C(Y, ℝ)) (J : Set (Fin (k + 1))) :
    closedSubstack (fun i => (r i).comp ⟨e, e.continuous⟩) J ≃ₜ closedSubstack r J where
  toFun z := ⟨(e z.val.1, z.val.2), by
    obtain ⟨i, hi⟩ := mem_iUnion.mp z.property
    exact mem_iUnion.mpr ⟨i, hi⟩⟩
  invFun z := ⟨(e.symm z.val.1, z.val.2), by
    obtain ⟨i, hi⟩ := mem_iUnion.mp z.property
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change r i.val.castSucc (e (e.symm z.val.1)) ≤ z.val.2 ∧
      z.val.2 ≤ r i.val.succ (e (e.symm z.val.1))
    change r i.val.castSucc z.val.1 ≤ z.val.2 ∧ z.val.2 ≤ r i.val.succ z.val.1 at hi
    simpa only [Homeomorph.apply_symm_apply] using hi⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun :=
    ((e.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((e.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- A common barycentric refinement triangulates any selected union of
continuous weakly ordered bands whose adjacent collision loci are subcomplexes.
The subdivision is simultaneous for all gaps, so no compatibility premise is
needed between independently chosen band triangulations. -/
theorem coefficient_model_of_subcomplex_collisions {n k : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n))
    (r : Fin (k + 2) → C(realization K, ℝ))
    (hr : ∀ w, Monotone (fun j => r j w))
    (D : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n))
    (hzero : ∀ j w, r j.castSucc w = r j.succ w ↔ w.val ∈ realization (D j))
    (J : Set (Fin (k + 1))) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)),
      Nonempty (closedSubstack r J ≃ₜ realization L) := by
  let K' := BarycentricFaces.numberedComplex K
  let e := BarycentricFaces.numberedHomeomorph K
  let r' : Fin (k + 2) → C(realization K', ℝ) :=
    fun i => (r i).comp ⟨e.symm, e.symm.continuous⟩
  let A := fun j => BarycentricFaces.activeLabels (D j)
  have hr' : ∀ w, Monotone (fun j => r' j w) := fun w => hr (e.symm w)
  have hz' : ∀ (j : Fin (k + 1)) (w : realization K'),
      r' j.castSucc w = r' j.succ w ↔ ∀ i ∈ A j, w.val.weights i = 0 := by
    intro j w
    change r j.castSucc (e.symm w) = r j.succ (e.symm w) ↔ _
    rw [hzero j (e.symm w)]
    have hh : (e.symm w).val ∈ realization (D j) ↔ StaircaseBand.height (A j) w.val = 0 := by
      have h := BarycentricFaces.numberedHomeomorph_zero_height K (D j) (e.symm w)
      change (e.symm w).val ∈ realization (D j) ↔
        StaircaseBand.height (A j) (e (e.symm w)).val = 0 at h
      simpa only [Homeomorph.apply_symm_apply] using h
    rw [hh]
    exact Finset.sum_eq_zero_iff_of_nonneg (fun i _ => w.val.weights_nonneg i)
  obtain ⟨m, L, ⟨g⟩⟩ := coefficient_model_closedSubstack_of_full_collisions K' r' hr' A hz' J
  exact ⟨m, L, ⟨(baseHomeomorph e.symm r J).symm.trans g⟩⟩

end RelativeStacks

end

end Submission.Lib.HS304CylindricalGeometry
