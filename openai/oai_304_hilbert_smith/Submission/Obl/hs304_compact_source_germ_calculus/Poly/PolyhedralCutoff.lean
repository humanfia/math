-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/PolyhedralCutoff.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly.Cutoff

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι κ : Type*}

/-- A compact convex source cut by finitely many closed linear halfspaces. -/
def closedCell (s : Set E) (a : ι → κ → E →L[ℝ] ℝ) (c : ι → κ → ℝ) (i : ι) : Set E :=
  s ∩ ⋂ k, {x | a i k x ≤ c i k}

/-- The corresponding relatively open region in the source. -/
def openCell (s : Set E) (a : ι → κ → E →L[ℝ] ℝ) (c : ι → κ → ℝ) (i : ι) : Set E :=
  s ∩ ⋂ k, {x | a i k x < c i k}

/-- A choice of one failed strict inequality in every open region cuts a
closed convex cell out of the boundary of their union. -/
def boundaryCell (s : Set E) (a : ι → κ → E →L[ℝ] ℝ) (c : ι → κ → ℝ)
    (i : ι) (w : ι → κ) : Set E :=
  closedCell s a c i ∩ ⋂ j, {x | c j (w j) ≤ a j (w j) x}

/-- The boundary portion is a union of the explicit closed convex cells.
This identity also covers empty index types. -/
theorem closed_diff_open_eq_boundary_cells (s : Set E)
    (a : ι → κ → E →L[ℝ] ℝ) (c : ι → κ → ℝ) :
    (⋃ i, closedCell s a c i) \ (⋃ i, openCell s a c i) =
      ⋃ i, ⋃ w : ι → κ, boundaryCell s a c i w := by
  classical
  ext x
  simp only [mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨⟨i, hi⟩, ho⟩
    have hx : x ∈ s := hi.1
    have hfail : ∀ j : ι, ∃ k : κ, c j k ≤ a j k x := by
      intro j
      have hn : ¬ ∀ k : κ, a j k x < c j k := by
        intro hj
        exact ho ⟨j, hx, mem_iInter.mpr hj⟩
      push Not at hn
      exact hn
    choose w hw using hfail
    exact ⟨i, w, hi, mem_iInter.mpr hw⟩
  · rintro ⟨i, w, hi, hw⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    rintro ⟨j, hj⟩
    have hge : c j (w j) ≤ a j (w j) x := mem_iInter.mp hw j
    have hlt : a j (w j) x < c j (w j) := mem_iInter.mp hj.2 (w j)
    exact not_lt_of_ge hge hlt

/-- The union of strict cells is open in the actual source subspace. -/
theorem open_union_relative [Finite κ] (s : Set E)
    (a : ι → κ → E →L[ℝ] ℝ) (c : ι → κ → ℝ) :
    IsOpen ((Subtype.val : s → E) ⁻¹' ⋃ i, openCell s a c i) := by
  have heq : (Subtype.val : s → E) ⁻¹' (⋃ i, openCell s a c i) =
      ⋃ i, {x : s | ∀ k, a i k x.val < c i k} := by
    ext x
    simp only [mem_preimage, mem_iUnion, openCell, mem_inter_iff, x.property,
      true_and, mem_iInter, mem_ofPred_eq]
  rw [heq]
  apply isOpen_iUnion
  intro i
  have hi : {x : s | ∀ k, a i k x.val < c i k} =
      ⋂ k, {x : s | a i k x.val < c i k} := by ext x; simp
  rw [hi]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt ((a i k).continuous.comp continuous_subtype_val) continuous_const

/-- The closed-cell union itself has its evident finite compact convex cover. -/
theorem finite_convex_closed_cover [Fintype ι] (s : Set E)
    (hc : Convex ℝ s) (hk : IsCompact s)
    (a : ι → κ → E →L[ℝ] ℝ) (c : ι → κ → ℝ) :
    ∃ F : Finset (Set E), (∀ t ∈ F, Convex ℝ t ∧ IsCompact t) ∧
      (⋃ t ∈ F, t) = ⋃ i, closedCell s a c i := by
  classical
  refine ⟨Finset.univ.image (closedCell s a c), ?_, ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨hc.inter (convex_iInter fun k =>
      (convex_Iic (c i k)).linear_preimage (a i k).toLinearMap),
      hk.inter_right (isClosed_iInter fun k =>
        isClosed_le (a i k).continuous continuous_const)⟩
  · ext x
    simp

/-- The boundary portion has a finite cover by compact convex sets.
Thus closed-cover sheaf triangles can treat the cutoff without
constructing a subdivision of the source. -/
theorem finite_convex_boundary_cover [Fintype ι] [Fintype κ] (s : Set E)
    (hc : Convex ℝ s) (hk : IsCompact s)
    (a : ι → κ → E →L[ℝ] ℝ) (c : ι → κ → ℝ) :
    ∃ F : Finset (Set E),
      (∀ t ∈ F, Convex ℝ t ∧ IsCompact t) ∧
      (⋃ t ∈ F, t) = (⋃ i, closedCell s a c i) \ (⋃ i, openCell s a c i) := by
  classical
  let F := Finset.univ.image (fun p : ι × (ι → κ) => boundaryCell s a c p.1 p.2)
  refine ⟨F, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨i, w⟩, _, rfl⟩ := Finset.mem_image.mp ht
    constructor
    · exact (hc.inter (convex_iInter fun k =>
        (convex_Iic (c i k)).linear_preimage (a i k).toLinearMap)).inter
        (convex_iInter fun j =>
          (convex_Ici (c j (w j))).linear_preimage (a j (w j)).toLinearMap)
    · exact (hk.inter_right (isClosed_iInter fun k =>
        isClosed_le (a i k).continuous continuous_const)).inter_right
        (isClosed_iInter fun j =>
          isClosed_le continuous_const (a j (w j)).continuous)
  · rw [closed_diff_open_eq_boundary_cells]
    ext x
    simp only [F, mem_iUnion, exists_prop, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨⟨i, w⟩, rfl⟩, hx⟩
      exact ⟨i, w, hx⟩
    · rintro ⟨i, w, hx⟩
      exact ⟨_, ⟨(i, w), rfl⟩, hx⟩

end Submission.Obl.hs304_compact_source_germ_calculus.Poly.Cutoff
