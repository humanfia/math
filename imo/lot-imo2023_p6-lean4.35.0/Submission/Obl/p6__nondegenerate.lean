import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p6.nondegenerate`

The three triangles `AA₁A₂`, `BB₁B₂`, `CC₁C₂` are nondegenerate.

The proof is the symmetry argument of the parent proof (s001, PROOF.md §7.2): if `A₂` lay on
`line(A,A₁)`, reflection in the perpendicular bisector of `BC` would fix `A, A₁, A₂`, swap `B`
and `C`, and map `C₁` to a point of both `line(C,B₁)` and the perpendicular bisector of `AC`;
those two lines meet only in `B₁`, so `|A₁B₁| = |A₁C₁|`, against scaleneness.  Cyclically for the
other two vertices.
-/

namespace Submission.Obl.p6__nondegenerate

/-- The one-vertex symmetry argument: if `A` and `A₁` are equidistant from `B` and `C`, if `C₁`
is equidistant from `A` and `B`, if `B₁` is equidistant from `A` and `C`, and if the intersection
`A₂` of `line(B,C₁)` and `line(C,B₁)` lies on `line(A,A₁)`, then `A₁B₁ = A₁C₁`. -/
lemma vertex_step {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (A B C A₁ B₁ C₁ A₂ : P)
    (hA : dist B A = dist A C) (hA₁ : dist B A₁ = dist A₁ C) (hC₁ : dist A C₁ = dist C₁ B)
    (hB₁ : dist C B₁ = dist B₁ A) (hBC : B ≠ C) (hAC : A ≠ C)
    (hA₂1 : A₂ ∈ affineSpan ℝ ({B, C₁} : Set P))
    (hA₂2 : A₂ ∈ affineSpan ℝ ({C, B₁} : Set P))
    (hA₂3 : A₂ ∈ affineSpan ℝ ({A, A₁} : Set P)) :
    dist A₁ B₁ = dist A₁ C₁ := by
  -- perpendicular bisector memberships
  have hA_pb : A ∈ AffineSubspace.perpBisector B C := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    simpa [dist_comm] using hA
  have hA₁_pb : A₁ ∈ AffineSubspace.perpBisector B C := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    simpa [dist_comm] using hA₁
  have hC₁_pb : C₁ ∈ AffineSubspace.perpBisector A B := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    simpa [dist_comm] using hC₁
  have hB₁_pb : B₁ ∈ AffineSubspace.perpBisector A C := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    simpa [dist_comm] using hB₁.symm
  -- the reflection in the perpendicular bisector of `BC`
  set σ : P ≃ᵃⁱ[ℝ] P := EuclideanGeometry.reflection (AffineSubspace.perpBisector B C) with hσ
  have hfix : ∀ p ∈ AffineSubspace.perpBisector B C, σ p = p := by
    intro p hp
    rw [hσ]
    exact (EuclideanGeometry.reflection_eq_self_iff p).mpr hp
  have hσA : σ A = A := hfix A hA_pb
  have hσA₁ : σ A₁ = A₁ := hfix A₁ hA₁_pb
  have hσB : σ B = C := by
    rw [hσ]
    exact EuclideanGeometry.reflection_perpBisector_left B C
  have hσC : σ C = B := by
    rw [hσ]
    exact EuclideanGeometry.reflection_perpBisector_right C B
  have hA₂s : A₂ ∈ AffineSubspace.perpBisector B C := by
    have hsub : ({A, A₁} : Set P) ⊆ AffineSubspace.perpBisector B C := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      exacts [hA_pb, hA₁_pb]
    exact affineSpan_le.mpr hsub hA₂3
  have hσA₂ : σ A₂ = A₂ := hfix A₂ hA₂s
  -- `A₂` is not `C`, since `σ` fixes `A₂` and swaps `B` and `C`
  have hA₂neC : A₂ ≠ C := by
    intro h
    have h1 : σ A₂ = σ C := congrArg σ h
    rw [hσA₂, hσC] at h1
    exact hBC (h1.symm.trans h)
  -- the reflection maps `C₁` into the perpendicular bisector of `AC`
  have hσC₁_perp : σ C₁ ∈ AffineSubspace.perpBisector A C := by
    have hmaps : Set.MapsTo σ (AffineSubspace.perpBisector A B)
        (AffineSubspace.perpBisector (σ A) (σ B)) :=
      σ.isometry.mapsTo_perpBisector A B
    have h := hmaps hC₁_pb
    rwa [hσA, hσB] at h
  -- `A₂` lies on `line(C, σ C₁)`
  have hA₂_mem1 : A₂ ∈ affineSpan ℝ ({C, σ C₁} : Set P) := by
    have hmap : (affineSpan ℝ ({B, C₁} : Set P)).map (σ : P →ᵃ[ℝ] P) =
        affineSpan ℝ (σ '' ({B, C₁} : Set P)) :=
      AffineSubspace.map_span (f := (σ : P →ᵃ[ℝ] P)) ({B, C₁} : Set P)
    have hmem : σ A₂ ∈ (affineSpan ℝ ({B, C₁} : Set P)).map (σ : P →ᵃ[ℝ] P) :=
      AffineSubspace.mem_map_of_mem (f := (σ : P →ᵃ[ℝ] P)) hA₂1
    rw [hσA₂, hmap] at hmem
    have himg : σ '' ({B, C₁} : Set P) = ({C, σ C₁} : Set P) := by
      ext x
      simp [hσB]
    rwa [himg] at hmem
  -- hence `σ C₁` lies on `line(C, B₁)`
  have hσC₁_line : σ C₁ ∈ affineSpan ℝ ({C, B₁} : Set P) := by
    have h1 : affineSpan ℝ ({A₂, C} : Set P) = affineSpan ℝ ({C, σ C₁} : Set P) :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hA₂_mem1
        (left_mem_affineSpan_pair ℝ C (σ C₁)) hA₂neC
    have h2 : affineSpan ℝ ({A₂, C} : Set P) = affineSpan ℝ ({C, B₁} : Set P) :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hA₂2
        (left_mem_affineSpan_pair ℝ C B₁) hA₂neC
    have hline : affineSpan ℝ ({C, σ C₁} : Set P) = affineSpan ℝ ({C, B₁} : Set P) :=
      h1.symm.trans h2
    rw [← hline]
    exact right_mem_affineSpan_pair ℝ C (σ C₁)
  -- `σ C₁ = B₁`
  have hσC₁_eq_B₁ : σ C₁ = B₁ := by
    by_contra hne
    have hline2 : affineSpan ℝ ({σ C₁, B₁} : Set P) = affineSpan ℝ ({C, B₁} : Set P) :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hσC₁_line
        (right_mem_affineSpan_pair ℝ C B₁) hne
    have hC_in : C ∈ AffineSubspace.perpBisector A C := by
      have h1 : C ∈ affineSpan ℝ ({C, B₁} : Set P) :=
        left_mem_affineSpan_pair ℝ C B₁
      rw [← hline2] at h1
      exact affineSpan_pair_le_of_mem_of_mem hσC₁_perp hB₁_pb h1
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq] at hC_in
    have hzero : dist C A = 0 := by simpa using hC_in
    exact hAC (dist_eq_zero.mp hzero).symm
  calc dist A₁ B₁ = dist A₁ (σ C₁) := by rw [hσC₁_eq_B₁]
    _ = dist (σ A₁) (σ C₁) := by rw [hσA₁]
    _ = dist A₁ C₁ := σ.dist_map A₁ C₁

end Submission.Obl.p6__nondegenerate

open Submission.Obl.p6__nondegenerate in
theorem Submission.p6.nondegenerate : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C A₁ B₁ C₁ A₂ B₂ C₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (equilateral_ABC : (⟨![A, B, C], affineIndependent_ABC⟩ : Affine.Triangle ℝ P).Equilateral) (A₁_mem_interior_ABC : A₁ ∈ (⟨![A, B, C], affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (B₁_mem_interior_ABC : B₁ ∈ (⟨![A, B, C], affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (C₁_mem_interior_ABC : C₁ ∈ (⟨![A, B, C], affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (BA₁_eq_A₁C : dist B A₁ = dist A₁ C) (CB₁_eq_B₁A : dist C B₁ = dist B₁ A) (AC₁_eq_C₁B : dist A C₁ = dist C₁ B) (angle_BA₁C_add_angle_CB₁A_add_angle_AC₁B : EuclideanGeometry.angle B A₁ C + EuclideanGeometry.angle C B₁ A + EuclideanGeometry.angle A C₁ B = 8 / 3 * Real.pi) (A₂_mem_inf_BC₁_CB₁ : A₂ ∈ affineSpan ℝ ({B, C₁} : Set P) ⊓ affineSpan ℝ ({C, B₁} : Set P)) (B₂_mem_inf_CA₁_AC₁ : B₂ ∈ affineSpan ℝ ({C, A₁} : Set P) ⊓ affineSpan ℝ ({A, C₁} : Set P)) (C₂_mem_inf_AB₁_BA₁ : C₂ ∈ affineSpan ℝ ({A, B₁} : Set P) ⊓ affineSpan ℝ ({B, A₁} : Set P)) (affineIndependent_A₁B₁C₁ : AffineIndependent ℝ ![A₁, B₁, C₁]) (scalene_A₁B₁C₁ : (⟨![A₁, B₁, C₁], affineIndependent_A₁B₁C₁⟩ : Affine.Triangle ℝ P).Scalene), AffineIndependent ℝ ![A, A₁, A₂] ∧ AffineIndependent ℝ ![B, B₁, B₂] ∧ AffineIndependent ℝ ![C, C₁, C₂] := by
  intro V P hV hIP hP hTors hFact A B C A₁ B₁ C₁ A₂ B₂ C₂ hAIABC hEquil hA₁int hB₁int hC₁int hBA₁ hCB₁ hAC₁ hangle hA₂ hB₂ hC₂ hAIB₁C₁ hScalene
  -- the vertices of `ABC` are pairwise distinct
  have hAB : A ≠ B := by
    intro h
    exact (by decide : (0 : Fin 3) ≠ 1) (hAIABC.injective (by simpa using h))
  have hAC : A ≠ C := by
    intro h
    exact (by decide : (0 : Fin 3) ≠ 2) (hAIABC.injective (by simpa using h))
  have hBC : B ≠ C := by
    intro h
    exact (by decide : (1 : Fin 3) ≠ 2) (hAIABC.injective (by simpa using h))
  -- equidistances of the vertices of `ABC` (equilateral)
  have hBA : dist B A = dist A C := by
    have := hEquil.dist_eq (i₁ := 0) (i₂ := 1) (i₃ := 0) (i₄ := 2) (by decide) (by decide)
    simpa [dist_comm] using this
  have hCB : dist C B = dist B A := by
    have := hEquil.dist_eq (i₁ := 1) (i₂ := 2) (i₃ := 1) (i₄ := 0) (by decide) (by decide)
    simpa [dist_comm] using this
  have hAC' : dist A C = dist C B := by
    have := hEquil.dist_eq (i₁ := 0) (i₂ := 2) (i₃ := 1) (i₄ := 2) (by decide) (by decide)
    simpa [dist_comm] using this
  -- an interior point is not a vertex
  have hA_notin : A ∉ (⟨![A, B, C], hAIABC⟩ : Affine.Triangle ℝ P).interior := by
    simpa using (Affine.Simplex.point_notMem_interior (⟨![A, B, C], hAIABC⟩ : Affine.Triangle ℝ P) 0)
  have hB_notin : B ∉ (⟨![A, B, C], hAIABC⟩ : Affine.Triangle ℝ P).interior := by
    simpa using (Affine.Simplex.point_notMem_interior (⟨![A, B, C], hAIABC⟩ : Affine.Triangle ℝ P) 1)
  have hC_notin : C ∉ (⟨![A, B, C], hAIABC⟩ : Affine.Triangle ℝ P).interior := by
    simpa using (Affine.Simplex.point_notMem_interior (⟨![A, B, C], hAIABC⟩ : Affine.Triangle ℝ P) 2)
  have hAA₁ : A ≠ A₁ := fun h => hA_notin (h ▸ hA₁int)
  have hBB₁ : B ≠ B₁ := fun h => hB_notin (h ▸ hB₁int)
  have hCC₁ : C ≠ C₁ := fun h => hC_notin (h ▸ hC₁int)
  -- scaleneness gives the three inequalities
  have hAne : dist A₁ B₁ ≠ dist A₁ C₁ := by
    have := hScalene.dist_ne (i₁ := 0) (i₂ := 1) (i₃ := 0) (i₄ := 2) (by decide) (by decide) (by decide) (by decide)
    simpa using this
  have hBne : dist B₁ C₁ ≠ dist B₁ A₁ := by
    have := hScalene.dist_ne (i₁ := 1) (i₂ := 2) (i₃ := 1) (i₄ := 0) (by decide) (by decide) (by decide) (by decide)
    simpa [dist_comm] using this
  have hCne : dist C₁ A₁ ≠ dist C₁ B₁ := by
    have := hScalene.dist_ne (i₁ := 2) (i₂ := 0) (i₃ := 2) (i₄ := 1) (by decide) (by decide) (by decide) (by decide)
    simpa [dist_comm] using this
  refine ⟨?_, ?_, ?_⟩
  · rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    have hmem : A₂ ∈ affineSpan ℝ ({A, A₁} : Set P) :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAA₁
    exact hAne (vertex_step A B C A₁ B₁ C₁ A₂ hBA hBA₁ hAC₁ hCB₁ hBC hAC hA₂.1 hA₂.2 hmem)
  · rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    have hmem : B₂ ∈ affineSpan ℝ ({B, B₁} : Set P) :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hBB₁
    exact hBne (vertex_step B C A B₁ C₁ A₁ B₂ hCB hCB₁ hBA₁ hAC₁ hAC.symm hAB.symm hB₂.1 hB₂.2 hmem)
  · rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    have hmem : C₂ ∈ affineSpan ℝ ({C, C₁} : Set P) :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hCC₁
    exact hCne (vertex_step C A B C₁ A₁ B₁ C₂ hAC' hAC₁ hCB₁ hBA₁ hAB hBC.symm hC₂.1 hC₂.2 hmem)
