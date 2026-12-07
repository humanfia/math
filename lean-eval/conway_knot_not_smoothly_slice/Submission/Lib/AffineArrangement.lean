-- Adapted from: here:o041
import Submission.Lib.AffineArrangement.Cover

/-! A finite geometric simplicial complex for the bounded cells of an
affine hyperplane arrangement in three-dimensional Euclidean space. -/

namespace Submission.Lib.AffineArrangement

open Set Geometry LeanEval.KnotTheory

/-- Include both orientations of each input halfspace. -/
noncomputable def ofForms (P : Finset (R3 →ᵃ[ℝ] ℝ)) : Arrangement := by
  classical
  exact {
    forms := P ∪ P.image Neg.neg
    neg_mem := by
      intro φ hφ
      rcases Finset.mem_union.mp hφ with h | h
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp h
        simpa using Finset.mem_union_left (P.image Neg.neg) hψ }

theorem mem_ofForms {P : Finset (R3 →ᵃ[ℝ] ℝ)} {φ} (hφ : φ ∈ P) :
    φ ∈ (ofForms P).forms := by
  classical
  exact Finset.mem_union_left _ hφ

/-- All chains lying in a closed cell with basepoint in `V`. -/
noncomputable def complex (T : Arrangement) (V : Set R3) : SimplicialComplex ℝ R3 where
  faces := {s | s.Nonempty ∧ IsChn T s ∧ ∃ x ∈ V, (s : Set R3) ⊆ Dc T x}
  isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t hts hne =>
    ⟨hne, hs.2.1.mono hts, by
      obtain ⟨x, hx, hsub⟩ := hs.2.2
      exact ⟨x, hx, (Finset.coe_subset.mpr hts).trans hsub⟩⟩⟩
  indep := fun hs => chain_affineIndependent hs.2.1
  inter_subset_convexHull := fun hs ht => by
    classical
    rw [chain_hull_inter hs.2.1 ht.2.1, Finset.coe_inter]

variable {T : Arrangement} {V : Set R3}

theorem faces_finite (T : Arrangement) (V : Set R3) : (complex T V).faces.Finite :=
  (finite_finsets_subset finite_B).subset (fun _ hs => hs.2.1.1)

/-- Each simplex respects every closed halfspace containing its supporting cell. -/
theorem hull_subset_cell_of_face {s : Finset R3} (hs : s ∈ (complex T V).faces) :
    ∃ x ∈ V, convexHull ℝ (s : Set R3) ⊆ Dc T x := by
  obtain ⟨x, hx, hsc⟩ := hs.2.2
  exact ⟨x, hx, convexHull_min hsc (Dc_convex x)⟩

/-- The triangulation covers each selected bounded closed cell, including its boundary. -/
theorem cell_subset_space {x : R3} (hx : x ∈ V) (hb : Bornology.IsBounded (Dc T x)) :
    Dc T x ⊆ (complex T V).space := by
  intro y hy
  have hsub := Dc_subset_of_mem_Dc hy
  obtain ⟨s, hs, hsy, hys⟩ := cover T y (hb.subset hsub)
  exact SimplicialComplex.mem_space_iff.mpr
    ⟨s, ⟨convexHull_nonempty_iff.mp ⟨y, hys⟩, hs, x, hx, hsy.trans hsub⟩, hys⟩

theorem mem_space_iff (hb : ∀ x ∈ V, Bornology.IsBounded (Dc T x)) {y : R3} :
    y ∈ (complex T V).space ↔ ∃ x ∈ V, y ∈ Dc T x := by
  constructor
  · intro hy
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.mp hy
    obtain ⟨x, hx, hsub⟩ := hull_subset_cell_of_face hs
    exact ⟨x, hx, hsub hys⟩
  · rintro ⟨x, hx, hxy⟩
    exact cell_subset_space hx (hb x hx) hxy

/-- A bounded region closed under passage to its cells is exactly the carrier. -/
theorem space_eq_of_cells (hb : Bornology.IsBounded V) (hV : ∀ x ∈ V, Dc T x ⊆ V) :
    (complex T V).space = V := by
  ext y
  rw [mem_space_iff (fun x hx => hb.subset (hV x hx))]
  exact ⟨fun ⟨x, hx, hy⟩ => hV x hx hy, fun hy => ⟨y, hy, self_mem_Dc _⟩⟩

end Submission.Lib.AffineArrangement
