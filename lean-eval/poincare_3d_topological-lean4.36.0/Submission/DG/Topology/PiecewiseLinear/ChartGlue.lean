-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/RelativeGluing.lean, DifferentialGeometry/Topology/PiecewiseLinear/ChartGlue.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.RelativeSubdivision
import Submission.DG.Topology.PiecewiseLinear.SubdivisionTransport
import Submission.DG.Topology.PiecewiseLinear.ChartPiece

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/RelativeGluing.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Neighborhood

variable [DecidableEq E] [DecidableEq F]

theorem glueHeight_eq_one_of_mem_glued₁ {B A : Geometry.SimplicialComplex ℝ E}
    (hdis : Disjoint B.space A.space) (ψ : E → F) {z : E × F × ℝ}
    (hz : z ∈ (glued₁ B A ψ).space) : glueHeight E F z = 1 := by
  obtain ⟨s, ⟨t, ht, rfl⟩, hz⟩ := (glued₁ B A ψ).mem_space_iff.mp hz
  have hvert : ∀ v ∈ t.image (glueEmbed₁ A ψ), glueHeight E F v = 1 := by
    rintro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hxA : {x} ∉ A.faces := fun hh => Set.disjoint_left.mp hdis
      (B.convexHull_subset_space ht (subset_convexHull ℝ _ hx))
      (A.convexHull_subset_space hh (subset_convexHull ℝ _ (by simp)))
    simp only [glueEmbed₁, glueHeight, LinearMap.comp_apply, LinearMap.snd_apply, ite_eq_right hxA]
  obtain ⟨w, _, hw, rfl⟩ := mem_convexHull_iff_exists_weights.mp hz
  rw [map_sum]
  calc
    _ = ∑ v ∈ t.image (glueEmbed₁ A ψ), w v := Finset.sum_congr rfl fun v hv => by
      rw [map_smul, hvert v hv, smul_eq_mul, mul_one]
    _ = 1 := hw

theorem regularNeighborhoodIn_gluedComplex_subset
    (K₁ A₁ B : Geometry.SimplicialComplex ℝ E) (K₂ A₂ : Geometry.SimplicialComplex ℝ F)
    {ψ : E → F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    (hdis : Disjoint B.space A₁.space) :
    (regularNeighborhoodIn (gluedComplex K₁ K₂ h hA₂ hfull) (glued₁ B A₁ ψ).space).space ⊆
      (glued₁ K₁ A₁ ψ).space ∩ (glueFst E F) ⁻¹' (regularNeighborhoodIn K₁ B.space).space := by
  intro z hz
  obtain ⟨s, ⟨_, t, ht, hst, y, hyt, hyB⟩, hzs⟩ :=
    (regularNeighborhoodIn (gluedComplex K₁ K₂ h hA₂ hfull) (glued₁ B A₁ ψ).space).mem_space_iff.mp
        hz
  have hzt := convexHull_mono (Finset.coe_subset.mpr hst) hzs
  rcases ht with ht | ht
  · have hzG := (glued₁ K₁ A₁ ψ).convexHull_subset_space ht hzt
    refine ⟨hzG, ?_⟩
    obtain ⟨u, hu, rfl⟩ := ht
    have hpre (x : E × F × ℝ)
        (hx : x ∈ convexHull ℝ ((u.image (glueEmbed₁ A₁ ψ) : Finset (E × F × ℝ)) : Set (E × F × ℝ)))
            :
        glueFst E F x ∈ convexHull ℝ (u : Set E) := by
      rw [← image_convexHull_simplicialMap K₁ _ hu (glueEmbed₁_injective A₁ ψ).injOn] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rwa [glueFst_simplicialMap K₁ A₁ ψ (K₁.convexHull_subset_space hu ha)]
    exact (regularNeighborhoodIn K₁ B.space).convexHull_subset_space
      ⟨hu, u, hu, Finset.Subset.refl u, glueFst E F y, hpre y hyt,
        glueFst_mem_of_mem_glued₁ B A₁ ψ hyB⟩ (hpre z hzt)
  · have hnonpos := glueHeight_nonpos_of_mem_glued₂ K₂ A₂ ψ'
      ((glued₂ K₂ A₂ ψ').convexHull_subset_space ht hyt)
    rw [glueHeight_eq_one_of_mem_glued₁ hdis ψ hyB] at hnonpos
    exact (not_le_of_gt zero_lt_one hnonpos).elim

end Neighborhood

theorem PLPieceIn.exists_glue_with_regularNeighborhood {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [DecidableEq E] [DecidableEq F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X]
    {Y₁ Y₂ : Set X} (T₁ : PLPieceIn E n X Y₁) (T₂ : PLPieceIn F n X Y₂)
    {A₁ : Geometry.SimplicialComplex ℝ E} {A₂ : Geometry.SimplicialComplex ℝ F}
    {ψ : E → F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₁ : A₁.faces ⊆ T₁.complex.faces) (hA₂ : A₂.faces ⊆ T₂.complex.faces)
    (hcompat : ∀ x ∈ A₁.space, T₂.map (simplicialMap A₁ ψ x) = T₁.map x)
    (hoverlap : Y₁ ∩ Y₂ = T₁.map '' A₁.space)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T₁.complex.faces)
    (hdis : Disjoint B.space A₁.space) :
    ∃ T : PLPieceIn (E × F × ℝ) n X (Y₁ ∪ Y₂),
      ∃ B' : Geometry.SimplicialComplex ℝ (E × F × ℝ),
        ∃ φ : E → E × F × ℝ, ∃ φ' : E × F × ℝ → E,
          B'.faces ⊆ T.complex.faces ∧ IsGlueIso B B' φ φ' ∧
            (∀ x ∈ B.space, T.map (simplicialMap B φ x) = T₁.map x) ∧
              T.map '' (regularNeighborhoodIn T.complex B'.space).space ⊆
                T₁.map '' (regularNeighborhoodIn T₁.complex B.space).space := by
  classical
  have := T₁.finite_faces.to_subtype
  have := (T₁.finite_faces.subset hA₁).to_subtype
  obtain ⟨R, hR, hfinR, hBR, hA₁R, hfull⟩ :=
    exists_isSubdivision_extension_of_disjoint hB hA₁ hdis (IsSubdivision.refl A₁)
  let T₁' := T₁.subdivide R hR hfinR
  obtain ⟨T, hTcomplex, hTmap⟩ := T₁'.exists_glue_of_full T₂ h hA₁R hA₂ hfull hcompat hoverlap
  let φ := glueEmbed₁ A₁ ψ
  have hπ : ∀ s ∈ B.faces, ∀ v ∈ s, glueFst E F (φ v) = v := fun _ _ _ _ => rfl
  let B' := embedComplex B φ (glueFst E F) hπ
  obtain ⟨φ', hiso⟩ := exists_isGlueIso_simplicialImage B φ
    (fun _ hs => affineIndependent_image_of_leftInverse B φ (glueFst E F) hπ hs)
    (injOn_simplicialMap_of_leftInverse B φ (glueFst E F) hπ)
  refine ⟨T, B', φ, φ', ?_, hiso, ?_, ?_⟩
  · intro s hs
    rw [hTcomplex]
    obtain ⟨t, ht, rfl⟩ := hs
    exact Or.inl ⟨t, hBR ht, rfl⟩
  · intro x hx
    have hxR := space_mono_of_faces_subset hBR hx
    have heq : simplicialMap B φ x = simplicialMap R φ x := by
      obtain ⟨s, hs, hxs⟩ := B.mem_space_iff.mp hx
      rw [simplicialMap_eq_of_mem B φ hs hxs, simplicialMap_eq_of_mem R φ (hBR hs) hxs]
    rw [hTmap, heq]
    change gluedMap R A₁ ψ T₁.map T₂.map (simplicialMap R (glueEmbed₁ A₁ ψ) x) = T₁.map x
    rw [gluedMap_of_mem _ _ _ _ _ (simplicialMap_mem_glued₁ R A₁ ψ hxR),
      glueFst_simplicialMap R A₁ ψ hxR]
  · rintro y ⟨z, hz, rfl⟩
    rw [hTcomplex] at hz
    have hbound := regularNeighborhoodIn_gluedComplex_subset R A₁ B T₂.complex A₂ h hA₂ hfull hdis
        hz
    refine ⟨glueFst E F z, regularNeighborhoodIn_space_subset_of_isSubdivision hR B.space hbound.2,
        ?_⟩
    rw [hTmap]
    exact (gluedMap_of_mem R A₁ ψ T₁.map T₂.map hbound.1).symm

theorem PLPieceIn.exists_glue_preserving_subcomplex {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [DecidableEq E] [DecidableEq F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X]
    {Y₁ Y₂ : Set X} (T₁ : PLPieceIn E n X Y₁) (T₂ : PLPieceIn F n X Y₂)
    {A₁ : Geometry.SimplicialComplex ℝ E} {A₂ : Geometry.SimplicialComplex ℝ F}
    {ψ : E → F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₁ : A₁.faces ⊆ T₁.complex.faces) (hA₂ : A₂.faces ⊆ T₂.complex.faces)
    (hcompat : ∀ x ∈ A₁.space, T₂.map (simplicialMap A₁ ψ x) = T₁.map x)
    (hoverlap : Y₁ ∩ Y₂ = T₁.map '' A₁.space)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T₁.complex.faces)
    (hdis : Disjoint B.space A₁.space) :
    ∃ T : PLPieceIn (E × F × ℝ) n X (Y₁ ∪ Y₂),
      ∃ B' : Geometry.SimplicialComplex ℝ (E × F × ℝ),
        ∃ φ : E → E × F × ℝ, ∃ φ' : E × F × ℝ → E,
          B'.faces ⊆ T.complex.faces ∧ IsGlueIso B B' φ φ' ∧
            ∀ x ∈ B.space, T.map (simplicialMap B φ x) = T₁.map x := by
  obtain ⟨T, B', φ, φ', hB', hiso, hmap, -⟩ :=
    T₁.exists_glue_with_regularNeighborhood T₂ h hA₁ hA₂ hcompat hoverlap B hB hdis
  exact ⟨T, B', φ, φ', hB', hiso, hmap⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/RelativeGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ChartGlue.lean ======
section


open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {X : Type u}
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

theorem PLPieceIn.image_inter_preimage {Y : Set X} (T : PLPieceIn E n X Y) (V : Set X) :
    T.map '' (T.complex.space ∩ T.map ⁻¹' V) = Y ∩ V := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hxV⟩, rfl⟩
    exact ⟨T.bijOn.mapsTo hx, hxV⟩
  · rintro y ⟨hy, hyV⟩
    obtain ⟨x, hx, rfl⟩ := T.bijOn.surjOn hy
    exact ⟨x, ⟨hx, hyV⟩, rfl⟩

theorem PLPieceIn.isPolyhedron_inter_preimage_chart [FiniteDimensional ℝ E] [T2Space X]
    {Y : Set X} (T : PLPieceIn E n X Y) (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) :
    IsPolyhedron (T.complex.space ∩ T.map ⁻¹' (e.symm '' C)) := by
  have hfin := T.finite_faces.to_subtype
  have himg : e.symm '' C = e.source ∩ e ⁻¹' C := e.symm_image_eq_source_inter_preimage hCe
  have heq : T.complex.space ∩ T.map ⁻¹' e.source ∩ (e ∘ T.map) ⁻¹' C =
      T.complex.space ∩ T.map ⁻¹' (e.symm '' C) := by
    rw [himg]
    ext x
    simp only [mem_inter_iff, mem_preimage, Function.comp_apply]
    tauto
  have hclosed : IsClosed (e.symm '' C) :=
    (hC.isPolyhedron.isCompact.image_of_continuousOn (e.continuousOn_symm.mono hCe)).isClosed
  have hcomp : IsCompact (T.complex.space ∩ T.map ⁻¹' (e.symm '' C)) :=
    (PiecewiseLinear.isPolyhedron_space T.complex).isCompact.of_isClosed_subset
      (T.continuousOn.preimage_isClosed_of_isClosed
        (PiecewiseLinear.isPolyhedron_space T.complex).isClosed hclosed) inter_subset_left
  rw [← heq] at hcomp ⊢
  exact isPolyhedron_inter_preimage_of_isCompact (T.isPiecewiseAffineOn_chart e he) hC hcomp

open Classical in
theorem PLPieceIn.exists_glue_chart_with_regularNeighborhood [FiniteDimensional ℝ E] [DecidableEq E]
    [T2Space X]
    [HasGroupoid X (plGroupoid n)] {Y : Set X} (T : PLPieceIn E n X Y)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T.complex.faces)
    (hdis : Disjoint (regularNeighborhoodIn T.complex B.space).space
      (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))) :
    ∃ T' : PLPieceIn (E × EuclideanSpace ℝ (Fin n) × ℝ) n X (Y ∪ e.symm '' C),
      ∃ B' : Geometry.SimplicialComplex ℝ (E × EuclideanSpace ℝ (Fin n) × ℝ),
        ∃ φ : E → E × EuclideanSpace ℝ (Fin n) × ℝ,
          ∃ φ' : E × EuclideanSpace ℝ (Fin n) × ℝ → E,
            B'.faces ⊆ T'.complex.faces ∧ IsGlueIso B B' φ φ' ∧
              (∀ x ∈ B.space, T'.map (simplicialMap B φ x) = T.map x) ∧
                T'.map '' (regularNeighborhoodIn T'.complex B'.space).space ⊆
                  T.map '' (regularNeighborhoodIn T.complex B.space).space := by
  have hfinK := T.finite_faces.to_subtype
  have himg : e.symm '' C = e.source ∩ e ⁻¹' C := e.symm_image_eq_source_inter_preimage hCe
  have hApoly := T.isPolyhedron_inter_preimage_chart e he hC hCe
  obtain ⟨K₁, hK₁, hfin₁, hBK₁, hA₁space⟩ :=
    exists_isSubdivision_restrict_space_preserving_subcomplex T.complex B hB hApoly
      inter_subset_left hdis
  have hBQ : Disjoint B.space (T.complex.space ∩ T.map ⁻¹' (e.symm '' C)) :=
    hdis.mono_left fun x hx => mem_of_mem_nhdsWithin (space_mono_of_faces_subset hB hx)
      (regularNeighborhoodIn_mem_nhdsWithin T.complex B.space hx)
  have hfinK₁ := hfin₁.to_subtype
  have hfinA₁ :=
    (restrict_faces_finite K₁ (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))).to_subtype
  have hplA : IsPiecewiseAffineOn (e ∘ T.map)
      (PiecewiseLinear.restrict K₁ (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))).space := by
    rw [hA₁space]
    refine (T.isPiecewiseAffineOn_chart e he).mono_of_isPolyhedron hApoly ?_
    rintro x ⟨hx, hxV⟩
    rw [mem_preimage, himg] at hxV
    exact ⟨hx, hxV.1⟩
  obtain ⟨A₂, hA₂, hfinA₂, hAff⟩ := hplA.exists_isSubdivision_affineOn_faces _
  have hfinA₂' := hfinA₂.to_subtype
  have hA₂space : A₂.space = T.complex.space ∩ T.map ⁻¹' (e.symm '' C) :=
    hA₂.space_eq.trans hA₁space
  have hBA₁ : Disjoint B.space
      (PiecewiseLinear.restrict K₁ (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))).space :=
    hA₁space.symm ▸ hBQ
  obtain ⟨K₂, hK₂, hfinK₂, hBK₂, hA₂K₂, -⟩ :=
    exists_isSubdivision_extension_of_disjoint hBK₁ (restrict_faces_subset K₁ _) hBA₁ hA₂
  have hfinK₂' := hfinK₂.to_subtype
  have hinjA : InjOn (e ∘ T.map) A₂.space := by
    rw [hA₂space]
    refine e.injOn.comp (T.bijOn.injOn.mono inter_subset_left) ?_
    rintro x ⟨hx, hxV⟩
    rw [mem_preimage, himg] at hxV
    exact hxV.1
  have hsimpA : EqOn (simplicialMap A₂ (e ∘ T.map)) (e ∘ T.map) A₂.space :=
    simplicialMap_eq_of_forall_affineOn A₂ _ hAff
  have hinjB : InjOn (simplicialMap A₂ (e ∘ T.map)) A₂.space := fun x hx y hy hxy =>
    hinjA hx hy (by rw [← hsimpA hx, ← hsimpA hy]; exact hxy)
  have hindB : ∀ s ∈ A₂.faces,
      AffineIndependent ℝ ((↑) : {u // u ∈ s.image (e ∘ T.map)} → EuclideanSpace ℝ (Fin n)) :=
    fun s hs => by
      obtain ⟨Af, hAf⟩ := hAff s hs
      have himgs : s.image (e ∘ T.map) = s.image Af :=
        Finset.image_congr fun v hv => hAf (subset_convexHull ℝ _ hv)
      rw [himgs]
      refine affineIndependent_image_of_injOn_convexHull Af (A₂.indep hs) fun x hx y hy hxy =>
        hinjA (A₂.convexHull_subset_space hs hx) (A₂.convexHull_subset_space hs hy) ?_
      rw [hAf hx, hAf hy]
      exact hxy
  obtain ⟨φ', hφ'⟩ := exists_isGlueIso_simplicialImage A₂ (e ∘ T.map) hindB hinjB
  have hfinB := (simplicialImage_faces_finite A₂ (e ∘ T.map) hindB hinjB).to_subtype
  have hBspace : (simplicialImage A₂ (e ∘ T.map) hindB hinjB).space =
      e '' (T.map '' (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))) := by
    rw [simplicialImage_space, hsimpA.image_eq, hA₂space, image_comp]
  have hBC : (simplicialImage A₂ (e ∘ T.map) hindB hinjB).space ⊆
      (chartPiece e he hC hCe).complex.space := by
    rw [hBspace, chartPiece_space, T.image_inter_preimage, himg]
    rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
    exact hy.2
  have hfinKc := (chartPiece e he hC hCe).finite_faces.to_subtype
  obtain ⟨Kc₁, hKc₁, hfinc₁, hB₂⟩ := exists_isSubdivision_restrict_isSubdivision
    (chartPiece e he hC hCe).complex (simplicialImage A₂ (e ∘ T.map) hindB hinjB) hBC
  have hfinKc₁ := hfinc₁.to_subtype
  have hfinB₂ :=
    (restrict_faces_finite Kc₁ (simplicialImage A₂ (e ∘ T.map) hindB hinjB).space).to_subtype
  obtain ⟨A₃, hA₃, hfinA₃, hiso⟩ := hφ'.exists_isSubdivision _ hB₂
  have hfinA₃' := hfinA₃.to_subtype
  have hBA₂ : Disjoint B.space A₂.space := hA₂space.symm ▸ hBQ
  obtain ⟨K₃, hK₃, hfinK₃, hBK₃, hA₃K₃, -⟩ :=
    exists_isSubdivision_extension_of_disjoint hBK₂ hA₂K₂ hBA₂ hA₃
  have hcompat : ∀ x ∈ A₃.space,
      ((chartPiece e he hC hCe).subdivide Kc₁ hKc₁ hfinc₁).map
        (simplicialMap A₃ (simplicialMap A₂ (e ∘ T.map)) x) =
      (T.subdivide _ (hK₃.trans (hK₂.trans hK₁)) hfinK₃).map x := by
    intro x hx
    change e.symm (simplicialMap A₃ (simplicialMap A₂ (e ∘ T.map)) x) = T.map x
    have hxA₂ : x ∈ A₂.space := hA₃.space_eq ▸ hx
    have haff₃ : ∀ s ∈ A₃.faces, ∃ Af : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        EqOn (simplicialMap A₂ (e ∘ T.map)) Af (convexHull ℝ (s : Set E)) := fun s hs => by
      obtain ⟨s', hs', hss'⟩ := hA₃.exists_face_subset hs
      obtain ⟨Af, hAf⟩ := exists_affineMap_eqOn_simplicialMap A₂ (e ∘ T.map) hs'
      exact ⟨Af, hAf.mono hss'⟩
    rw [simplicialMap_eq_of_forall_affineOn A₃ _ haff₃ hx, hsimpA hxA₂]
    have hxV : T.map x ∈ e.symm '' C :=
      (hA₂space ▸ hxA₂ : x ∈ T.complex.space ∩ T.map ⁻¹' (e.symm '' C)).2
    rw [himg] at hxV
    exact e.left_inv hxV.1
  have hoverlap : Y ∩ e.symm '' C =
      (T.subdivide _ (hK₃.trans (hK₂.trans hK₁)) hfinK₃).map '' A₃.space := by
    change Y ∩ e.symm '' C = T.map '' A₃.space
    rw [hA₃.space_eq, hA₂space, T.image_inter_preimage]
  obtain ⟨T', B', φ, φ', hB', hiso', hmap, hneigh⟩ :=
    (T.subdivide K₃ (hK₃.trans (hK₂.trans hK₁)) hfinK₃).exists_glue_with_regularNeighborhood
    ((chartPiece e he hC hCe).subdivide Kc₁ hKc₁ hfinc₁) hiso hA₃K₃
    (restrict_faces_subset Kc₁ _) hcompat hoverlap B hBK₃ (hA₃.space_eq.symm ▸ hBA₂)
  exact ⟨T', B', φ, φ', hB', hiso', hmap, hneigh.trans
    (image_mono (regularNeighborhoodIn_space_subset_of_isSubdivision
      (hK₃.trans (hK₂.trans hK₁)) B.space))⟩

open Classical in
theorem PLPieceIn.exists_glue_chart_preserving_subcomplex [FiniteDimensional ℝ E] [T2Space X]
    [HasGroupoid X (plGroupoid n)] {Y : Set X} (T : PLPieceIn E n X Y)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T.complex.faces)
    (hdis : Disjoint (regularNeighborhoodIn T.complex B.space).space
      (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))) :
    ∃ T' : PLPieceIn (E × EuclideanSpace ℝ (Fin n) × ℝ) n X (Y ∪ e.symm '' C),
      ∃ B' : Geometry.SimplicialComplex ℝ (E × EuclideanSpace ℝ (Fin n) × ℝ),
        ∃ φ : E → E × EuclideanSpace ℝ (Fin n) × ℝ,
          ∃ φ' : E × EuclideanSpace ℝ (Fin n) × ℝ → E,
            B'.faces ⊆ T'.complex.faces ∧ IsGlueIso B B' φ φ' ∧
              ∀ x ∈ B.space, T'.map (simplicialMap B φ x) = T.map x := by
  obtain ⟨T', B', φ, φ', hB', hiso, hmap, -⟩ :=
    T.exists_glue_chart_with_regularNeighborhood e he hC hCe B hB hdis
  exact ⟨T', B', φ, φ', hB', hiso, hmap⟩

theorem PLPieceIn.exists_glue_chart [FiniteDimensional ℝ E] [T2Space X]
    [HasGroupoid X (plGroupoid n)] {Y : Set X} (T : PLPieceIn E n X Y)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) :
    Nonempty (PLPieceIn (E × EuclideanSpace ℝ (Fin n) × ℝ) n X (Y ∪ e.symm '' C)) := by
  classical
  have hdis : Disjoint (regularNeighborhoodIn T.complex
      (⊥ : Geometry.SimplicialComplex ℝ E).space).space
      (T.complex.space ∩ T.map ⁻¹' (e.symm '' C)) := by
    rw [Set.disjoint_left]
    intro x hx _
    obtain ⟨s, ⟨_, t, _, _, y, _, hy⟩, _⟩ :=
      (regularNeighborhoodIn T.complex
        (⊥ : Geometry.SimplicialComplex ℝ E).space).mem_space_iff.mp hx
    simp only [space_bot, Set.mem_empty_iff_false] at hy
  obtain ⟨T', -⟩ := T.exists_glue_chart_preserving_subcomplex e he hC hCe ⊥
    (fun _ hs => hs.elim) hdis
  exact ⟨T'⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ChartGlue.lean ======
