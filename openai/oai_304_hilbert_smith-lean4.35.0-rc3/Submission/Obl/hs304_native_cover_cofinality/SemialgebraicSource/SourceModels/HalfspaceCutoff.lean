-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/HalfspaceCutoff.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/HalfspaceCutoff.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/HalfspaceCutoff.lean.
-- Original attribution comments, where present, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.BoxCutoff
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.FiniteHalfspaces

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open Set Metric

noncomputable section

/-- A finite closed cover by compact finite-halfspace cells. -/
def FiniteCompactHalfspaceCover {n : ℕ} (C : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Finset (Set (Fin n → ℝ)),
    (∀ T ∈ A, IsCompact T ∧ HasFiniteHalfspaces T) ∧ (⋃ T ∈ A, T) = C

theorem finiteCompactHalfspaceCover_isCompact {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : FiniteCompactHalfspaceCover C) : IsCompact C := by
  obtain ⟨A, hA, rfl⟩ := hC
  exact A.isCompact_biUnion fun T hT => (hA T hT).1

namespace Cutoff

/-- Finite-source cutoffs retain actual finite-halfspace covers of both
closed pieces. These are the stronger covers needed for literal
semialgebraic graph parametrizations. -/
theorem exists_finite_polyhedron_halfspace_cutoff {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite)
    (F V : Set (Fin n → ℝ)) (hF : IsCompact F) (hFK : F ⊆ K.space)
    (hV : IsOpen V) (hFV : F ⊆ V) :
    ∃ U C : Set (Fin n → ℝ),
      IsOpen ((Subtype.val : ↥K.space → Fin n → ℝ) ⁻¹' U) ∧
      F ⊆ U ∧ U ⊆ C ∧ C ⊆ V ∧ IsCompact C ∧ C ⊆ K.space ∧
      FiniteCompactHalfspaceCover C ∧ FiniteCompactHalfspaceCover (C \ U) := by
  classical
  obtain ⟨r, hr, s, hs, hclosed⟩ := finite_ball_cutoff F V hF hV hFV
  let ι := ↥s
  let κ := Fin n × Bool
  let Φ := ↥hK.toFinset
  let b : ι → Fin n → ℝ := fun i => i.val.val
  let ρ : ι → ℝ := fun i => r i.val
  let a : ι → κ → (Fin n → ℝ) →L[ℝ] ℝ := fun _ => boxFunctional n
  let c : ι → κ → ℝ := fun i => boxBound (b i) (ρ i)
  let U := ⋃ i, openCell K.space a c i
  let C := ⋃ i, closedCell K.space a c i
  let H : Φ → Set (Fin n → ℝ) := fun σ => convexHull ℝ (σ.val : Set (Fin n → ℝ))
  have hface : ∀ σ : Φ, σ.val ∈ K.faces := fun σ => hK.mem_toFinset.mp σ.property
  have hHcompact : ∀ σ : Φ, IsCompact (H σ) := fun σ =>
    σ.val.finite_toSet.isCompact_convexHull ℝ
  have hHpoly : ∀ σ : Φ, HasFiniteHalfspaces (H σ) := fun σ =>
    simplex_hasFiniteHalfspaces σ.val (K.indep (hface σ))
  have hcellCompact : ∀ (σ : Φ) (i : ι), IsCompact (closedCell (H σ) a c i) := by
    intro σ i
    exact (hHcompact σ).inter_right (isClosed_iInter fun k =>
      isClosed_le (a i k).continuous continuous_const)
  let cells : Φ × ι → Set (Fin n → ℝ) := fun p => closedCell (H p.1) a c p.2
  have hCcover : FiniteCompactHalfspaceCover C := by
    refine ⟨Finset.univ.image cells, ?_, ?_⟩
    · intro T hT
      obtain ⟨⟨σ, i⟩, _, rfl⟩ := Finset.mem_image.mp hT
      exact ⟨hcellCompact σ i, hasFiniteHalfspaces_closedCell (H σ) (hHpoly σ) a c i⟩
    · ext x
      simp only [C, Set.mem_iUnion]
      constructor
      · rintro ⟨T, hT, hx⟩
        obtain ⟨⟨σ, i⟩, _, rfl⟩ := Finset.mem_image.mp hT
        exact ⟨i, K.convexHull_subset_space (hface σ) hx.1, hx.2⟩
      · rintro ⟨i, hi⟩
        obtain ⟨σ, hσ, hxσ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hi.1
        let σ' : Φ := ⟨σ, hK.mem_toFinset.mpr hσ⟩
        exact ⟨cells (σ', i), Finset.mem_image.mpr ⟨(σ', i), Finset.mem_univ _, rfl⟩, hxσ, hi.2⟩
  let boundaries : Φ × ι × (ι → κ) → Set (Fin n → ℝ) :=
    fun p => boundaryCell (H p.1) a c p.2.1 p.2.2
  have hBcover : FiniteCompactHalfspaceCover (C \ U) := by
    refine ⟨Finset.univ.image boundaries, ?_, ?_⟩
    · intro T hT
      obtain ⟨⟨σ, i, w⟩, _, rfl⟩ := Finset.mem_image.mp hT
      exact ⟨(hcellCompact σ i).inter_right (isClosed_iInter fun j =>
          isClosed_le continuous_const (a j (w j)).continuous),
        hasFiniteHalfspaces_boundaryCell (H σ) (hHpoly σ) a c i w⟩
    · have hboundary : C \ U = ⋃ i, ⋃ w : ι → κ, boundaryCell K.space a c i w :=
        closed_diff_open_eq_boundary_cells K.space a c
      rw [hboundary]
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨T, hT, hx⟩
        obtain ⟨⟨σ, i, w⟩, _, rfl⟩ := Finset.mem_image.mp hT
        exact ⟨i, w, ⟨K.convexHull_subset_space (hface σ) hx.1.1, hx.1.2⟩, hx.2⟩
      · rintro ⟨i, w, hi⟩
        obtain ⟨σ, hσ, hxσ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hi.1.1
        let σ' : Φ := ⟨σ, hK.mem_toFinset.mpr hσ⟩
        exact ⟨boundaries (σ', i, w),
          Finset.mem_image.mpr ⟨(σ', i, w), Finset.mem_univ _, rfl⟩, ⟨hxσ, hi.1.2⟩, hi.2⟩
  have hFU : F ⊆ U := by
    intro x hx
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
    let i : ι := ⟨y, hys⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [openCell_box_eq K.space b ρ i (hr y)]
    exact ⟨hFK hx, hxy⟩
  have hUC : U ⊆ C := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨i, hi.1, Set.mem_iInter.mpr ?_⟩
    intro k
    change a i k x ≤ c i k
    exact (show a i k x < c i k from Set.mem_iInter.mp hi.2 k).le
  have hCV : C ⊆ V := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [closedCell_box_eq K.space b ρ i (hr i.val).le] at hi
    exact hclosed i.val i.property hi.2
  have hCK : C ⊆ K.space := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact hi.1
  exact ⟨U, C, open_union_relative K.space a c, hFU, hUC, hCV,
    finiteCompactHalfspaceCover_isCompact hCcover, hCK, hCcover, hBcover⟩

end Cutoff

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
