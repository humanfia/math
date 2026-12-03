-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.BarycentricHomeomorph
import Submission.Lib.HS304CylindricalGeometry.ClosedBands

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace RelativeBands

/-- Reparametrization of the base preserves the literal closed-band topology. -/
def baseHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (l u : C(Y, ℝ)) :
    closedBand (l.comp ⟨e, e.continuous⟩) (u.comp ⟨e, e.continuous⟩) ≃ₜ
      closedBand l u where
  toFun z := ⟨(e z.val.1, z.val.2), z.property⟩
  invFun z := ⟨(e.symm z.val.1, z.val.2), by
    change l (e (e.symm z.val.1)) ≤ z.val.2 ∧ z.val.2 ≤ u (e (e.symm z.val.1))
    constructor
    · simpa only [Homeomorph.apply_symm_apply] using z.property.1
    · simpa only [Homeomorph.apply_symm_apply] using z.property.2⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun :=
    ((e.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((e.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- Every continuous closed band over a finite polyhedron whose endpoint
collision locus is a subcomplex has an actual finite coefficient model. -/
theorem coefficient_model_of_subcomplex_collisions {n : ℕ}
    (K D : PreAbstractSimplicialComplex (Fin n)) (l u : C(realization K, ℝ))
    (hlu : ∀ x, l x ≤ u x)
    (hzero : ∀ x : realization K, l x = u x ↔ x.val ∈ realization D) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)),
      Nonempty (closedBand l u ≃ₜ realization L) := by
  classical
  have : T2Space (StdSimplex ℝ (Fin n)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).t2Space
  let e := BarycentricFaces.numberedHomeomorph K
  let A := BarycentricFaces.activeLabels D
  let K' := BarycentricFaces.numberedComplex K
  let l' : C(realization K', ℝ) := 0
  let u' : C(realization K', ℝ) :=
    ⟨fun y => StaircaseBand.height A y.val,
      (StaircaseBand.continuous_height A).comp continuous_subtype_val⟩
  let ec : C(realization K, realization K') := ⟨e, e.continuous⟩
  have hn : ∀ x : realization K, (l'.comp ec) x ≤ (u'.comp ec) x := by
    intro x
    change 0 ≤ ∑ i ∈ A, (e x).val.weights i
    exact Finset.sum_nonneg (fun i _ => (e x).val.weights_nonneg i)
  have hz : ∀ x : realization K, l x = u x ↔ (l'.comp ec) x = (u'.comp ec) x := by
    intro x
    change l x = u x ↔ 0 = StaircaseBand.height A (e x).val
    rw [hzero x, BarycentricFaces.numberedHomeomorph_zero_height K D x]
    exact eq_comm
  let h₁ := closedBandHomeomorph l u (l'.comp ec) (u'.comp ec) hlu hn hz
  let h₂ := baseHomeomorph e l' u'
  obtain ⟨m, L, ⟨h₃⟩⟩ := StaircaseBand.exists_band_coefficient_model K' A
  exact ⟨m, L, ⟨h₁.trans (h₂.trans h₃)⟩⟩

end RelativeBands

end

end Submission.Lib.HS304CylindricalGeometry
