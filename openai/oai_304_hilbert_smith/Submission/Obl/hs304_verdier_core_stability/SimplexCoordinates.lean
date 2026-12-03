module

public import Mathlib
import all Submission.Obl.hs304_polyhedral_higher_extension.KGeometry
public import Submission.Obl.hs304_simply_connected_cw_comparison.SimplexCube

public section

set_option autoImplicit false

namespace Submission.Obl.hs304_verdier_core_stability

open Set
open Submission.Obl.hs304_polyhedral_higher_extension

noncomputable section

/-- The accepted affine face coordinates identify a geometric simplex with its standard barycentric simplex. -/
private theorem face_homeomorph_stdSimplex {N k : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)} (f : KFace K k) :
    Nonempty (convexHull ℝ (f.s : Set (Fin N → ℝ)) ≃ₜ Convexity.StdSimplex ℝ (Fin (k + 1))) := by
  let A := {v : Fin (k + 1) → ℝ // (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}
  let es : Convexity.StdSimplex ℝ (Fin (k + 1)) ≃ₜ A :=
    Submission.Obl.hs304_simply_connected_cw_comparison.simplexCoordinatesHomeomorph k
  letI : CompactSpace A := es.compactSpace
  let p : A → convexHull ℝ (f.s : Set (Fin N → ℝ)) :=
    fun t => ⟨f.pt t, f.pt_mem_convexHull t⟩
  have hbij : Function.Bijective p := by
    constructor
    · intro x y h
      exact f.pt_injective (congrArg Subtype.val h)
    · intro x
      obtain ⟨t, ht⟩ := f.mem_range_pt x.property
      exact ⟨t, Subtype.ext ht⟩
  let h : A ≃ₜ convexHull ℝ (f.s : Set (Fin N → ℝ)) :=
    (f.continuous_pt.subtype_mk _).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective p hbij)
  exact ⟨h.symm.trans es.symm⟩

/-- Every face of a geometric complex has a finite-dimensional standard barycentric simplex model. -/
theorem simplex_exists_stdSimplex {N : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (s : Finset (Fin N → ℝ)) (hs : s ∈ K.faces) :
    ∃ n : ℕ, Nonempty (convexHull ℝ (s : Set (Fin N → ℝ)) ≃ₜ
      Convexity.StdSimplex ℝ (Fin (n + 1))) := by
  let f : KFace K (s.card - 1) :=
    ⟨s, hs, (Nat.sub_add_cancel (Finset.card_pos.mpr (K.nonempty_of_mem_faces hs))).symm⟩
  exact ⟨s.card - 1, face_homeomorph_stdSimplex f⟩

end

end Submission.Obl.hs304_verdier_core_stability
