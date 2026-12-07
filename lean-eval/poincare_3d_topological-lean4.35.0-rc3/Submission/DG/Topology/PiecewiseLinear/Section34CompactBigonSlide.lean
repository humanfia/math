-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonExterior.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonModelUpdate.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonSupport.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonBall.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonCarrier.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonSlide.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Homeomorph.Lemmas
import Submission.DG.Topology.PiecewiseLinear.Section34FaceBallVocabulary
import Submission.DG.Topology.PiecewiseLinear.Section34CompactVocabulary
import Submission.DG.Topology.PiecewiseLinear.LocallyFiniteSupportedModification
import Submission.DG.Topology.PiecewiseLinear.CurveCrossingGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.FirstHomologyCarrying
import Submission.DG.Topology.PiecewiseLinear.CrossingTraceArcNeighborhood
import Submission.DG.Topology.PiecewiseLinear.BigonBoundaryCrossing
import Submission.DG.Topology.PiecewiseLinear.LoopTheoremDiskArcSide
import Submission.DG.Topology.PiecewiseLinear.Section34CompactTargetCells
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskComplement
import Submission.DG.Topology.PiecewiseLinear.PlanarBigonNeighborhood
import Submission.DG.Topology.PiecewiseLinear.Section34CompactGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskPlaneChart
import Submission.DG.Topology.PiecewiseLinear.ChartBigonRemoval

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceTransport.lean ======
section


open Set Topology

theorem Homeomorph.image_connectedComponentIn_family {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (Ψ : X ≃ₜ Y) (S : Set X) :
    (fun A : Set X => Ψ '' A) '' ((fun x => connectedComponentIn S x) '' S) =
      (fun y => connectedComponentIn (Ψ '' S) y) '' (Ψ '' S) := by
  rw [image_image, image_image]
  apply image_congr
  intro x hx
  exact Ψ.image_connectedComponentIn hx

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}

open Classical in
theorem section34TraceComponents_update_image
    (tgtV : Section34VertexIndex 𝒦 𝒦' → Set M₂)
    (fblBd : Section34SimplexIndex 𝒦 3 → Set M₂) (s : Section34SimplexIndex 𝒦 3)
    (Ψ : M₂ ≃ₜ M₂) (hSf : Ψ '' frontier (⋃ w, tgtV w) = frontier (⋃ w, tgtV w)) :
    section34TraceComponents tgtV (Function.update fblBd s (Ψ '' fblBd s)) s =
      (fun A : Set M₂ => Ψ '' A) '' section34TraceComponents tgtV fblBd s := by
  have htrace : Ψ '' fblBd s ∩ frontier (⋃ w, tgtV w) =
      Ψ '' (fblBd s ∩ frontier (⋃ w, tgtV w)) := by
    rw [image_inter Ψ.injective, hSf]
  simp only [section34TraceComponents, Function.update_self, htrace]
  exact (Ψ.image_connectedComponentIn_family _).symm

open Classical in
theorem section34TraceCount_update_image
    (tgtV : Section34VertexIndex 𝒦 𝒦' → Set M₂)
    (fblBd : Section34SimplexIndex 𝒦 3 → Set M₂) (s : Section34SimplexIndex 𝒦 3)
    (Ψ : M₂ ≃ₜ M₂) (hSf : Ψ '' frontier (⋃ w, tgtV w) = frontier (⋃ w, tgtV w)) :
    section34TraceCount tgtV (Function.update fblBd s (Ψ '' fblBd s)) s =
      section34TraceCount tgtV fblBd s := by
  rw [section34TraceCount, section34TraceComponents_update_image tgtV fblBd s Ψ hSf]
  exact ncard_image_of_injective _ Ψ.injective.image_injective

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonExterior.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K K' : Geometry.SimplicialComplex ℝ E3} {h : E3 → E3}

private theorem not_isBounded_image_homeomorph (Ψ : E3 ≃ₜ E3) {S : Set E3}
    (hS : ¬ Bornology.IsBounded S) : ¬ Bornology.IsBounded (Ψ '' S) := by
  intro hb
  apply hS
  apply (hb.isCompact_closure.image Ψ.symm.continuous).isBounded.subset
  intro x hx
  exact ⟨Ψ x, subset_closure (mem_image_of_mem Ψ hx), Ψ.symm_apply_apply x⟩

open Classical in
theorem Section34CompactExterior.update_image_of_supported
    {tgtV : Section34CompactVertexIndex K K' → Set E3}
    {fbl : Section34CompactSimplexIndex K 3 → Set E3}
    (hext : Section34CompactExterior K K' h tgtV fbl)
    (hmarkers : ∀ z : Section34CompactVertexIndex K K', h '' (z.1 : Set E3) ⊆ tgtV z)
    {s : Section34CompactSimplexIndex K 3} {w v : Section34CompactVertexIndex K K'}
    (hwi : Section34Incident w.1 s.1) (hvi : Section34Incident v.1 s.1)
    (Ψ : E3 ≃ₜ E3) {O : Set E3} (hfix : EqOn Ψ id Oᶜ)
    (hV : Ψ '' (⋃ z, tgtV z) = ⋃ z, tgtV z)
    (hOV : O ∩ (⋃ z, tgtV z) = O ∩ (tgtV w ∪ tgtV v))
    (hOf : Disjoint O (⋃ s' ≠ s, fbl s')) :
    Section34CompactExterior K K' h tgtV (Function.update fbl s (Ψ '' fbl s)) := by
  let fbl' := Function.update fbl s (Ψ '' fbl s)
  have hO : Ψ '' O = O := image_eq_of_homeomorph_eqOn_compl_of_subset Ψ hfix Subset.rfl
  have hΨO : ∀ x, Ψ x ∈ O ↔ x ∈ O := by
    intro x
    conv_lhs => rw [← hO]
    exact Ψ.injective.mem_set_image
  have hΨV : ∀ x, Ψ x ∈ ⋃ z, tgtV z ↔ x ∈ ⋃ z, tgtV z := by
    intro x
    conv_lhs => rw [← hV]
    exact Ψ.injective.mem_set_image
  have hother : ∀ s', s' ≠ s → Ψ '' fbl s' = fbl s' := by
    intro s' hs'
    apply Set.EqOn.image_eq_self
    intro x hx
    exact hfix (fun hxO => disjoint_left.mp hOf hxO (mem_iUnion₂.mpr ⟨s', hs', hx⟩))
  have hface : ∀ s', Ψ '' fbl s' = fbl' s' := by
    intro s'
    by_cases hs' : s' = s
    · subst s'
      simp [fbl']
    · simp [fbl', hs', hother s' hs']
  have hverts : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      Ψ '' (⋃ (a : Section34CompactPatchIndex K K') (_ : a.1.1 = t), tgtV a.1.2) =
        ⋃ (a : Section34CompactPatchIndex K K') (_ : a.1.1 = t), tgtV a.1.2 := by
    intro t hst
    let Vt := ⋃ (a : Section34CompactPatchIndex K K') (_ : a.1.1 = t), tgtV a.1.2
    have hpair : tgtV w ∪ tgtV v ⊆ Vt := by
      refine union_subset ?_ ?_
      · exact subset_iUnion₂
          (s := fun (a : Section34CompactPatchIndex K K') (_ : a.1.1 = t) => tgtV a.1.2)
          ⟨⟨t, w⟩, hwi.trans (convexHull_min hst (convex_convexHull ℝ _))⟩ rfl
      · exact subset_iUnion₂
          (s := fun (a : Section34CompactPatchIndex K K') (_ : a.1.1 = t) => tgtV a.1.2)
          ⟨⟨t, v⟩, hvi.trans (convexHull_min hst (convex_convexHull ℝ _))⟩ rfl
    have hsub : Vt ⊆ ⋃ z, tgtV z := by
      rintro x hx
      obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨a.1.2, hxa⟩
    have hlocal : ∀ x ∈ O, x ∈ Vt ↔ x ∈ ⋃ z, tgtV z := by
      intro x hx
      exact ⟨fun hxV => hsub hxV, fun hxV =>
        hpair ((Set.ext_iff.mp hOV x).mp ⟨hx, hxV⟩).2⟩
    change Ψ '' Vt = Vt
    ext x
    rw [Ψ.image_eq_preimage_symm]
    change Ψ.symm x ∈ Vt ↔ x ∈ Vt
    by_cases hxO : x ∈ O
    · have hxiO : Ψ.symm x ∈ O := (hΨO _).mp (by simpa)
      rw [hlocal _ hxiO, hlocal _ hxO]
      exact (hΨV (Ψ.symm x)).symm.trans (by simp)
    · have hxi : Ψ.symm x = x := by
        apply Ψ.injective
        rw [Ψ.apply_symm_apply, hfix hxO]
        rfl
      rw [hxi]
  have hobs : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      Ψ '' section34CompactTetraObstacle tgtV fbl t =
        section34CompactTetraObstacle tgtV fbl' t := by
    intro t hst
    simp only [section34CompactTetraObstacle, image_union, image_iUnion, hverts t hst, hface]
  have hunchanged : ∀ t : Section34CompactSimplexIndex K 4, ¬ Section34Incident s.1 t.1 →
      section34CompactTetraObstacle tgtV fbl' t = section34CompactTetraObstacle tgtV fbl t := by
    intro t hst
    unfold section34CompactTetraObstacle
    congr 1
    apply iUnion₂_congr
    intro s' hs'
    have hne : s' ≠ s := fun he => hst (he ▸ hs')
    simp [fbl', hne]
  intro t z hzt y hy
  have hunbounded := hext t z hzt y hy
  by_cases hst : Section34Incident s.1 t.1
  · have hyobs : y ∈ (section34CompactTetraObstacle tgtV fbl t)ᶜ := by
      by_contra hyobs
      rw [connectedComponentIn_eq_empty hyobs] at hunbounded
      exact hunbounded Bornology.isBounded_empty
    have hyO : y ∉ O := by
      intro hyO
      have hypair := ((Set.ext_iff.mp hOV y).mp
        ⟨hyO, mem_iUnion.mpr ⟨z, hmarkers z hy⟩⟩).2
      apply hyobs
      apply Or.inl
      rcases hypair with hyw | hyv
      · exact mem_iUnion₂.mpr ⟨⟨⟨t, w⟩,
          hwi.trans (convexHull_min hst (convex_convexHull ℝ _))⟩, rfl, hyw⟩
      · exact mem_iUnion₂.mpr ⟨⟨⟨t, v⟩,
          hvi.trans (convexHull_min hst (convex_convexHull ℝ _))⟩, rfl, hyv⟩
    have hcomp := Ψ.image_connectedComponentIn hyobs
    rw [Ψ.image_compl, hobs t hst, hfix hyO, id_eq] at hcomp
    change ¬ Bornology.IsBounded (connectedComponentIn
      (section34CompactTetraObstacle tgtV fbl' t)ᶜ y)
    rw [← hcomp]
    exact not_isBounded_image_homeomorph Ψ hunbounded
  · change ¬ Bornology.IsBounded (connectedComponentIn
      (section34CompactTetraObstacle tgtV fbl' t)ᶜ y)
    rw [hunchanged t hst]
    exact hunbounded

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonExterior.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonModelUpdate.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K K' : Geometry.SimplicialComplex ℝ E3} {h : E3 → E3}
  {H : Finset E3 → Set E3}

theorem exists_compactBigonSlide_of_model_move
    {tgtV : Section34CompactVertexIndex K K' → Set E3}
    {tgtEBd : Section34CompactEdgeIndex K K' → Set E3}
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl fblBd)
    (hmarkers : ∀ z : Section34CompactVertexIndex K K', h '' (z.1 : Set E3) ⊆ tgtV z)
    (s : Section34CompactSimplexIndex K 3) {w v : Section34CompactVertexIndex K K'}
    (hwi : Section34Incident w.1 s.1) (hvi : Section34Incident v.1 s.1)
    {O : Set E3} (hOV : O ∩ (⋃ z, tgtV z) = O ∩ (tgtV w ∪ tgtV v))
    (hOT : O ∩ section34CompactFaceTorus tgtV s = O ∩ (tgtV w ∪ tgtV v))
    (hOH : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      O ⊆ interior (H t.1))
    (hOf : Disjoint O (⋃ s' ≠ s, fbl s'))
    (hOrim : Disjoint O (h '' section34CompactSimplexRim s.1))
    (hforeign : ∀ z : Section34CompactVertexIndex K K', ¬ Section34Incident z.1 s.1 →
      Disjoint O (tgtV z))
    (Φ : E3 ≃ₜ E3) (hΦ : IsPLHomeomorphOn Φ univ univ)
    {L : Set E3} (hL : IsCompact L) (hLO : L ⊆ O) (hfix : EqOn Φ id Lᶜ)
    (hΦT : ∀ z, Φ z ∈ section34CompactFaceTorus tgtV s ↔
      z ∈ section34CompactFaceTorus tgtV s)
    (G : E3 × unitInterval → E3) (hG : Continuous G)
    (hG0 : ∀ z, G (z, 0) = z) (hG1 : ∀ z, G (z, 1) = Φ z)
    (hGT : ∀ z t, z ∈ section34CompactFaceTorus tgtV s →
      G (z, t) ∈ section34CompactFaceTorus tgtV s)
    (hdelete : (Φ '' fblBd s) ∩ (⋃ e, tgtEBd e) = ((fblBd s) ∩ (⋃ e, tgtEBd e)) \ L)
    (hdrop : ((Φ '' fblBd s) ∩ (⋃ e, tgtEBd e)).ncard + 2 =
      ((fblBd s) ∩ (⋃ e, tgtEBd e)).ncard) :
    ∃ fbl' fblBd' : Section34CompactSimplexIndex K 3 → Set E3,
      Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34CompactTraceCount tgtV fblBd' s = section34CompactTraceCount tgtV fblBd s ∧
      section34CompactCrossingCount tgtEBd fblBd' s + 2 =
        section34CompactCrossingCount tgtEBd fblBd s := by
  classical
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11⟩ := id hinv
  have hfixO : EqOn Φ id Oᶜ := hfix.mono (compl_subset_compl.mpr hLO)
  have hmem : ∀ x ∈ Lᶜ, x ∈ Φ '' fbl s ↔ x ∈ fbl s := by
    intro x hx
    exact ⟨fun ⟨z, hz, hzx⟩ => Φ.injective (hzx.trans (hfix hx).symm) ▸ hz,
      fun hxF => ⟨x, hxF, hfix hx⟩⟩
  have hmemBd : ∀ x ∈ Lᶜ, x ∈ Φ '' fblBd s ↔ x ∈ fblBd s := by
    intro x hx
    exact ⟨fun ⟨z, hz, hzx⟩ => Φ.injective (hzx.trans (hfix hx).symm) ▸ hz,
      fun hxF => ⟨x, hxF, hfix hx⟩⟩
  have hT : Φ '' section34CompactFaceTorus tgtV s = section34CompactFaceTorus tgtV s := by
    ext x
    rw [Φ.image_eq_preimage_symm]
    simpa only [mem_preimage, Φ.apply_symm_apply] using (hΦT (Φ.symm x)).symm
  have hO : Φ '' O = O := image_eq_of_homeomorph_eqOn_compl_of_subset Φ hfixO Subset.rfl
  have hΦO : ∀ x, Φ x ∈ O ↔ x ∈ O := by
    intro x
    conv_lhs => rw [← hO]
    exact Φ.injective.mem_set_image
  have hlocal : ∀ x ∈ O, x ∈ (⋃ z, tgtV z) ↔ x ∈ section34CompactFaceTorus tgtV s := by
    intro x hx
    have heq := Set.ext_iff.mp (hOV.trans hOT.symm) x
    exact ⟨fun hxV => (heq.mp ⟨hx, hxV⟩).2, fun hxT => (heq.mpr ⟨hx, hxT⟩).2⟩
  have hΦV : ∀ x, Φ x ∈ (⋃ z, tgtV z) ↔ x ∈ (⋃ z, tgtV z) := by
    intro x
    by_cases hxO : x ∈ O
    · rw [hlocal _ ((hΦO x).mpr hxO), hlocal _ hxO, hΦT]
    · rw [hfixO hxO]
      rfl
  have hV : Φ '' (⋃ z, tgtV z) = ⋃ z, tgtV z := by
    ext x
    rw [Φ.image_eq_preimage_symm]
    simpa only [mem_preimage, Φ.apply_symm_apply] using (hΦV (Φ.symm x)).symm
  have hSf : Φ '' frontier (⋃ z, tgtV z) = frontier (⋃ z, tgtV z) := by
    rw [Φ.image_frontier, hV]
  have hcell : IsPLCellOn 3 (Φ '' fbl s) (Φ '' fblBd s) := by
    apply (hf1 s).image
    apply isPLHomeomorphInto_of_isPLHomeomorphOn_of_subset
      (P := fbl s) (N := univ) _ (hf1 s).isPolyhedron (subset_univ _)
    simpa only [image_univ, Φ.surjective.range_eq] using hΦ
  have h5 : ∀ y ∈ (Φ '' fblBd s) ∩ frontier (⋃ z, tgtV z),
      HasPLCrossingAt (Φ '' fblBd s) (frontier (⋃ z, tgtV z)) y := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxSf⟩
    have hxSf' : x ∈ frontier (⋃ z, tgtV z) := by
      obtain ⟨z, hz, hzx⟩ := hSf.symm ▸ hxSf
      exact Φ.injective hzx ▸ hz
    have hc := (hf5 s x ⟨hx, hxSf'⟩).image_openPartialHomeomorph
      Φ.toOpenPartialHomeomorph hΦ.isPiecewiseAffineOn (mem_univ _)
    change HasPLCrossingAt (Φ '' (univ ∩ fblBd s))
      (Φ '' (univ ∩ frontier (⋃ z, tgtV z))) (Φ x) at hc
    simpa only [univ_inter, hSf] using hc
  have h6 : ∀ e : Section34CompactEdgeIndex K K', ∀ y ∈ (Φ '' fblBd s) ∩ tgtEBd e,
      HasPLSurfaceCurveCrossingAt (frontier (⋃ z, tgtV z))
        ((Φ '' fblBd s) ∩ frontier (⋃ z, tgtV z)) (tgtEBd e) y := by
    intro e y hy
    have hyL : y ∈ Lᶜ := (hdelete ▸
      (show y ∈ (Φ '' fblBd s) ∩ ⋃ e, tgtEBd e from
        ⟨hy.1, mem_iUnion.mpr ⟨e, hy.2⟩⟩)).2
    have hc : HasPLCurveCrossingOnAt (frontier (⋃ z, tgtV z))
        (fblBd s ∩ frontier (⋃ z, tgtV z)) (tgtEBd e) y :=
      hf6 s e y ⟨(hmemBd y hyL).mp hy.1, hy.2⟩
    change HasPLCurveCrossingOnAt _ _ _ _
    refine hc.congr (Filter.Eventually.of_forall (fun _ => Iff.rfl)) ?_
      (Filter.Eventually.of_forall (fun _ => Iff.rfl))
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hyL] with x hx
    exact and_congr (hmemBd x hx).symm Iff.rfl
  have h7 : CarriesIntegralFirstHomologyOnto
      ((Φ '' fblBd s) ∩ frontier (section34CompactFaceTorus tgtV s))
      (section34CompactFaceTorus tgtV s) := by
    have hcarry : CarriesFirstHomologyOnto
        (fblBd s ∩ frontier (section34CompactFaceTorus tgtV s))
        (section34CompactFaceTorus tgtV s) := hf7 s
    let J := fblBd s ∩ frontier (section34CompactFaceTorus tgtV s)
    have himage : Φ '' J ⊆ section34CompactFaceTorus tgtV s := by
      rintro _ ⟨x, hx, rfl⟩
      rw [← hG1 x]
      exact hGT x 1 (hcarry.1 hx)
    let g : C(J, Φ '' J) :=
      ⟨fun x => ⟨Φ x, x, x.2, rfl⟩,
        (Φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hc : CarriesFirstHomologyOnto (Φ '' J) (section34CompactFaceTorus tgtV s) := by
      apply hcarry.of_homotopic himage g
      refine ⟨{ toFun := fun q => ⟨G (q.2.1, q.1), hGT q.2.1 q.1 (hcarry.1 q.2.2)⟩
                continuous_toFun := ?_
                map_zero_left := fun x => Subtype.ext (hG0 x)
                map_one_left := fun x => Subtype.ext (hG1 x) }⟩
      exact (hG.comp ((continuous_subtype_val.comp continuous_snd).prodMk
        continuous_fst)).subtype_mk _
    change CarriesFirstHomologyOnto _ _
    simpa only [J, image_inter Φ.injective, Φ.image_frontier, hT] using hc
  have h8 : ((Φ '' fblBd s) ∩ ⋃ e, tgtEBd e).Finite := by
    rw [hdelete]
    exact (hf8 s).subset sdiff_subset
  have htrace : (Φ '' fblBd s) ∩ frontier (⋃ z, tgtV z) =
      Φ '' (fblBd s ∩ frontier (⋃ z, tgtV z)) := by rw [image_inter Φ.injective, hSf]
  have h9 : ((fun y => connectedComponentIn
      ((Φ '' fblBd s) ∩ frontier (⋃ z, tgtV z)) y) ''
        ((Φ '' fblBd s) ∩ frontier (⋃ z, tgtV z))).Finite := by
    rw [htrace, ← Φ.image_connectedComponentIn_family]
    exact (hf9 s).image _
  have hinter : ∀ s', s' ≠ s → (Φ '' fbl s) ∩ fbl s' = fbl s ∩ fbl s' := by
    intro s' hs'
    ext x
    have hxL : x ∈ fbl s' → x ∈ Lᶜ := fun hx hxL =>
      disjoint_left.mp hOf (hLO hxL) (mem_iUnion₂.mpr ⟨s', hs', hx⟩)
    exact ⟨fun hx => ⟨(hmem x (hxL hx.2)).mp hx.1, hx.2⟩,
      fun hx => ⟨(hmem x (hxL hx.2)).mpr hx.1, hx.2⟩⟩
  refine ⟨Function.update fbl s (Φ '' fbl s), Function.update fblBd s (Φ '' fblBd s),
    ?_, ?_, ?_, ?_⟩
  · refine ⟨fun s' => ?_, fun s' => ?_, fun s' z hz => ?_, fun s₁ s₂ hne => ?_,
      fun s' => ?_, fun s' e => ?_, fun s' => ?_, fun s' => ?_, fun s' => ?_,
      fun s' t hst => ?_, hf11.update_image_of_supported hmarkers hwi hvi Φ hfixO hV hOV hOf⟩
    · rcases eq_or_ne s' s with rfl | hs
      · simpa only [Function.update_self] using hcell
      · simpa only [Function.update_of_ne hs] using hf1 s'
    · rcases eq_or_ne s' s with rfl | hs
      · rw [Function.update_self, ← Φ.image_interior]
        intro x hx
        exact ⟨x, hf2 s' hx, hfixO (fun hxO => disjoint_left.mp hOrim hxO hx)⟩
      · simpa only [Function.update_of_ne hs] using hf2 s'
    · rcases eq_or_ne s' s with rfl | hs
      · rw [Function.update_self]
        refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        have hxL : x ∈ Lᶜ := fun hxL => disjoint_left.mp (hforeign z hz) (hLO hxL) hx.2
        exact notMem_empty x ((hf3 s' z hz) ▸ ⟨(hmem x hxL).mp hx.1, hx.2⟩)
      · simpa only [Function.update_of_ne hs] using hf3 s' z hz
    · rcases eq_or_ne s₁ s with rfl | hs₁
      · have hs₂ : s₂ ≠ s₁ := Ne.symm hne
        rw [Function.update_self, Function.update_of_ne hs₂, hinter s₂ hs₂]
        exact hf4 s₁ s₂ hne
      · rcases eq_or_ne s₂ s with rfl | hs₂
        · rw [Function.update_of_ne hs₁, Function.update_self, inter_comm,
            hinter s₁ hs₁, inter_comm]
          exact hf4 s₁ s₂ hne
        · simpa only [Function.update_of_ne hs₁, Function.update_of_ne hs₂] using hf4 s₁ s₂ hne
    · rcases eq_or_ne s' s with rfl | hs
      · simpa only [Function.update_self] using h5
      · simpa only [Function.update_of_ne hs] using hf5 s'
    · rcases eq_or_ne s' s with rfl | hs
      · simpa only [Function.update_self] using h6 e
      · simpa only [Function.update_of_ne hs] using hf6 s' e
    · rcases eq_or_ne s' s with rfl | hs
      · simpa only [Function.update_self] using h7
      · simpa only [Function.update_of_ne hs] using hf7 s'
    · rcases eq_or_ne s' s with rfl | hs
      · simpa only [Function.update_self] using h8
      · simpa only [Function.update_of_ne hs] using hf8 s'
    · rcases eq_or_ne s' s with rfl | hs
      · simpa only [section34CompactTraceComponents, Function.update_self] using h9
      · simpa only [section34CompactTraceComponents, Function.update_of_ne hs] using hf9 s'
    · rcases eq_or_ne s' s with rfl | hs
      · rw [Function.update_self,
          ← image_eq_of_homeomorph_eqOn_compl_of_subset Φ hfixO (hOH t hst)]
        exact image_mono (hf10 s' t hst)
      · simpa only [Function.update_of_ne hs] using hf10 s' t hst
  · intro s' hs'
    simp only [Function.update_of_ne hs', and_self]
  · simp only [section34CompactTraceCount, section34CompactTraceComponents, Function.update_self]
    rw [htrace, ← Φ.image_connectedComponentIn_family]
    exact ncard_image_of_injective _ Φ.injective.image_injective
  · simpa only [section34CompactCrossingCount, Function.update_self] using hdrop

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonModelUpdate.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonTrace.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {H : Finset E3 → Set E3}

theorem compactBigon_inter_faceBall_boundary
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    {s : Section34CompactSimplexIndex K 3} {e : Section34CompactEdgeIndex K K'}
    {B B' Bb Dj Jd : Set E3} (hB : IsPLCellOn 1 B Bb) (hBf : B ⊆ fblBd s)
    (hB' : IsPLCellOn 1 B' Bb) (hB'e : B' ⊆ section34CompactSplitDiskImage srcBd f₁ e)
    (hBB' : B ∩ B' = Bb) (hD : IsPLCellOn 2 Dj Jd)
    (hDS : Dj ⊆ frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
    (hJ : Jd = B ∪ B') (hclean : Disjoint (Dj \ Jd) (fblBd s)) :
    Dj ∩ fblBd s = B := by
  obtain ⟨-, -, -, -, -, hcross, -⟩ := id hinv
  obtain ⟨q, hq, hqJ⟩ := hD.exists_isPLHomeomorphOn_stdSimplex
  obtain ⟨r, hr, hrBb⟩ := hB'.exists_isPLHomeomorphOn_stdSimplex
  have hrbd : r '' stdSimplexBoundary 1 = B' ∩ Bb := by
    rw [inter_eq_right.mpr hB'.boundary_subset, hrBb]
  obtain ⟨γ, hγ, hends⟩ := exists_isPLHomeomorphOn_Icc_of_stdSimplex_one hr hrbd
  rw [inter_eq_right.mpr hB'.boundary_subset] at hends
  let S := frontier (⋃ w, section34CompactVertexBallImage src f₁ w)
  have hpair : (fblBd s ∩ S) ∩ B' ⊆ Bb := by
    rw [← hends]
    refine inter_subset_endpoints_of_disk_boundary_crossing hq (S := S)
      (B := section34CompactSplitDiskImage srcBd f₁ e) (F := B)
      hDS hγ hB'e hB.isCompact.isClosed ?_ ?_ ?_ ?_
    · exact hBB'.trans hends.symm
    · rw [← hqJ, hJ]
    · rw [← hqJ]
      exact hclean.mono_right inter_subset_left
    · intro x hx
      exact hcross s e x ⟨hx.1.1, hB'e hx.2⟩
  apply subset_antisymm
  · rintro x ⟨hxD, hxBd⟩
    have hxJ : x ∈ Jd := by
      by_contra hxJ
      exact disjoint_left.mp hclean ⟨hxD, hxJ⟩ hxBd
    rw [hJ] at hxJ
    exact hxJ.elim id (fun hxB' => hB.boundary_subset (hpair ⟨⟨hxBd, hDS hxD⟩, hxB'⟩))
  · exact fun x hx => ⟨hD.boundary_subset (hJ.symm ▸ Or.inl hx), hBf hx⟩

theorem compactBigon_inter_splitDisk_boundary
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {w : Section34CompactVertexIndex K K'} {e : Section34CompactEdgeIndex K K'}
    {B B' Bb Dj Jd : Set E3}
    (hBsplit : B ∩ (⋃ e', section34CompactSplitDiskImage src f₁ e') = Bb)
    (hB' : IsPLCellOn 1 B' Bb) (hB'e : B' ⊆ section34CompactSplitDiskImage srcBd f₁ e)
    (hD : IsPLCellOn 2 Dj Jd)
    (hDS : Dj ⊆ section34CompactVertexBallImage srcBd f₁ w ∩
      frontier (⋃ w', section34CompactVertexBallImage src f₁ w')) (hJ : Jd = B ∪ B') :
    Dj ∩ section34CompactSplitDiskImage srcBd f₁ e = B' := by
  obtain ⟨-, -, -, -, -, -, -, hbd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hends, -⟩ := id hcut
  obtain ⟨-, hf₁, -⟩ := id hgraph
  have hW := hcut.isPLCellOn_vertexBallImage hf₁ w
  have hE := hcut.isPLCellOn_splitDiskImage hf₁ e
  have hDw : Dj ⊆ section34CompactVertexBallImage src f₁ w :=
    fun x hx => hW.boundary_subset (hDS hx).1
  obtain ⟨p, hp, hpb⟩ := hD.exists_isPLHomeomorphOn_stdSimplex
  have hDsurface : Dj ⊆ frontier (section34CompactVertexBallImage src f₁ w) := by
    rw [← hW.boundary_eq_frontier]
    exact fun x hx => (hDS hx).1
  have hDinter : Dj ∩ section34CompactSplitDiskImage src f₁ e ⊆ Jd := by
    intro x hx
    have hwe := hcut.subset_of_mem_splitDiskImage hf₁ hx.2 (hDw hx.1)
    obtain ⟨a, b, -, heab, hEab⟩ := hends e
    have hEwsrc : src (.splitDisk e) ⊆ src (.vertexBall w) := by
      rcases eq_or_eq_of_section34CompactVertexIndex_subset e heab hwe with rfl | rfl
      · rw [hEab]
        exact inter_subset_left
      · rw [hEab]
        exact inter_subset_right
    have hEw : section34CompactSplitDiskImage src f₁ e ⊆
        section34CompactVertexBallImage srcBd f₁ w := by
      refine image_mono fun y hy => ?_
      rw [hbd (.vertexBall w)]
      exact mem_iUnion₂.mpr ⟨.splitDisk e, ⟨hEwsrc, by simp⟩, hy⟩
    obtain ⟨q, hq, hqb⟩ := hE.exists_isPLHomeomorphOn_stdSimplex
    have hcore : section34CompactSplitDiskImage src f₁ e \ q '' stdSimplexBoundary 2 ⊆
        frontier (section34CompactVertexBallImage src f₁ w) \ Dj := by
      rw [← hqb, ← hW.boundary_eq_frontier]
      intro y hy
      exact ⟨hEw hy.1, fun hyD => (hDS hyD).2.2
        (hcut.splitDiskImage_sdiff_subset_interior hf₁ e hy)⟩
    have hEcl : section34CompactSplitDiskImage src f₁ e ⊆
        closure (frontier (section34CompactVertexBallImage src f₁ w) \ Dj) := by
      rw [← hq.closure_sdiff_image_stdSimplexBoundary]
      exact closure_mono hcore
    have hboundary := hW.isPLBall_three.isPLSphere_frontier
    rw [hpb, ← hboundary.inter_closure_sdiff_eq_image_stdSimplexBoundary hp hDsurface]
    exact ⟨hx.1, hEcl hx.2⟩
  apply subset_antisymm
  · rintro x ⟨hxD, hxe⟩
    have hxJ := hDinter ⟨hxD, hE.boundary_subset hxe⟩
    rw [hJ] at hxJ
    exact hxJ.elim (fun hxB => hB'.boundary_subset
      (hBsplit ▸ ⟨hxB, mem_iUnion.mpr ⟨e, hE.boundary_subset hxe⟩⟩)) id
  · exact fun x hx => ⟨hD.boundary_subset (hJ.symm ▸ Or.inr hx), hB'e hx⟩

theorem exists_compactBigonTraceArc (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (s : Section34CompactSimplexIndex K 3) {B Bb Dj O : Set E3}
    (hB : IsPLCellOn 1 B Bb) (hDB : Dj ∩ fblBd s = B)
    (hDS : Dj ⊆ frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
    (hO : IsOpen O) (hDO : Dj ⊆ O) :
    ∃ (A : Set E3) (q : (Fin 2 → ℝ) → E3) (W : Set E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A ∧
      A ⊆ (fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) ∩ O ∧
      Dj ∩ A = B ∧ Disjoint Dj (q '' stdSimplexBoundary 1) ∧
      IsOpen W ∧ Dj ⊆ W ∧ W ⊆ O ∧
      W ∩ (fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) = W ∩ A := by
  obtain ⟨-, -, hK'fin, -⟩ := id hcut
  let _ := finite_section34CompactGraphIndex hK'fin (section34CompactGraphSkeleton K) 1
  obtain ⟨-, hf₁, -⟩ := id hgraph
  obtain ⟨hfcell, -, -, -, hcross, -⟩ := id hinv
  let X := ⋃ w, section34CompactVertexBallImage src f₁ w
  have hX : IsPolyhedron X := IsPolyhedron.iUnion fun w =>
    (hcut.isPLCellOn_vertexBallImage hf₁ w).isPLBall_three.isPolyhedron
  have hreg : X ⊆ closure (interior X) := by
    intro x hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    have hW := (hcut.isPLCellOn_vertexBallImage hf₁ w).isPLBall_three
    have hcl : x ∈ closure (interior (section34CompactVertexBallImage src f₁ w)) := by
      rw [hW.closure_interior_of_finrank (by simp)]
      exact hw
    exact closure_mono (interior_mono (subset_iUnion _ w)) hcl
  have hF : IsPLSphere 2 (fblBd s) := by
    rw [(hfcell s).boundary_eq_frontier]
    exact (hfcell s).isPLBall_three.isPLSphere_frontier
  obtain ⟨b, hb, -⟩ := hB.exists_isPLHomeomorphOn_stdSimplex
  have hDF : Dj ∩ (fblBd s ∩ frontier X) = B := by
    rw [← hDB]
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, hDS hx.1⟩⟩
  exact hF.exists_arc_neighborhood_of_crossing_trace hX hreg (hcross s) ⟨b, hb⟩ hDF hO hDO

theorem exists_compactBigonSplittingArc
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {e : Section34CompactEdgeIndex K K'} {B' Bb Dj O : Set E3}
    (hB' : IsPLCellOn 1 B' Bb)
    (hDB' : Dj ∩ section34CompactSplitDiskImage srcBd f₁ e = B')
    (hO : IsOpen O) (hDO : Dj ⊆ O) :
    ∃ (A : Set E3) (q : (Fin 2 → ℝ) → E3) (W : Set E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A ∧
      A ⊆ section34CompactSplitDiskImage srcBd f₁ e ∩ O ∧
      Dj ∩ A = B' ∧ Disjoint Dj (q '' stdSimplexBoundary 1) ∧
      IsOpen W ∧ Dj ⊆ W ∧ W ⊆ O ∧
      W ∩ section34CompactSplitDiskImage srcBd f₁ e = W ∩ A := by
  obtain ⟨-, hf₁, -⟩ := id hgraph
  have hcircle := (hcut.isPLCellOn_splitDiskImage hf₁ e).isPLSphere_one_of_two
  obtain ⟨b, hb, -⟩ := hB'.exists_isPLHomeomorphOn_stdSimplex
  have hDF : Dj ∩ (⋃ _ : Unit, section34CompactSplitDiskImage srcBd f₁ e) = B' := by
    rwa [iUnion_const]
  obtain ⟨A, q, W, hq, hA, hDA, hends, hW, hDW, hWO, hWA⟩ :=
    exists_arc_neighborhood_of_finite_circle_union
      (fun _ : Unit => section34CompactSplitDiskImage srcBd f₁ e) (fun _ => hcircle)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim) ⟨b, hb⟩ hDF hO hDO
  simp only [iUnion_const] at hA hWA
  exact ⟨A, q, W, hq, hA, hDA, hends, hW, hDW, hWO, hWA⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {C V : Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {H : Finset E3 → Set E3}

theorem exists_compactBigonCrosscutNeighborhood
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (s : Section34CompactSimplexIndex K 3) {e : Section34CompactEdgeIndex K K'}
    {B B' Bb Dj Jd : Set E3} (hB : IsPLCellOn 1 B Bb) (hB' : IsPLCellOn 1 B' Bb)
    (hD : IsPLCellOn 2 Dj Jd) (hDB : Dj ∩ fblBd s = B)
    (hDB' : Dj ∩ section34CompactSplitDiskImage srcBd f₁ e = B') (hBB' : B ∩ B' = Bb)
    (hDS : Dj ⊆ frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
    (k : OpenPartialHomeomorph E3 (Plane × ℝ))
    (hk : IsPiecewiseAffineOn k k.source) (hki : IsPiecewiseAffineOn k.symm k.target)
    (hDk : Dj ⊆ k.source)
    (hS : ∀ x ∈ k.source,
      x ∈ frontier (⋃ w, section34CompactVertexBallImage src f₁ w) ↔ (k x).2 = 0)
    (hEs : ∀ x ∈ section34CompactSplitDiskImage srcBd f₁ e ∩ k.source,
      x ∈ frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
    {N : Set Plane} (hN : IsOpen N) (hDN : (fun x => (k x).1) '' Dj ⊆ N) :
    ∃ (Q A C : Set Plane) (α β : ℝ → Plane) (p q : Plane),
      IsPLBall 2 Q ∧ (fun x => (k x).1) '' Dj ⊆ interior Q ∧ Q ⊆ N ∧
      IsPLHomeomorphOn α (Icc 0 1) (A ∩ Q) ∧
      IsPLHomeomorphOn β (Icc 0 1) (C ∩ Q) ∧
      Schoenflies.IsCrosscut (frontier Q) (A ∩ Q) (α 0) (α 1) ∧
      Schoenflies.IsCrosscut (frontier Q) (C ∩ Q) (β 0) (β 1) ∧
      p ≠ q ∧ (A ∩ Q) ∩ (C ∩ Q) = {p, q} ∧
      p ∈ interior Q ∧ q ∈ interior Q ∧
      HasPLCurveCrossingOnAt univ (A ∩ Q) (C ∩ Q) p ∧
      HasPLCurveCrossingOnAt univ (A ∩ Q) (C ∩ Q) q ∧
      (fun x => (k x).1) '' Bb = {p, q} ∧
      ∀ z ∈ Q, (z, (0 : ℝ)) ∈ k.target ∧
        (k.symm (z, 0) ∈ fblBd s ∩
          frontier (⋃ w, section34CompactVertexBallImage src f₁ w) ↔ z ∈ A) ∧
        (k.symm (z, 0) ∈ section34CompactSplitDiskImage srcBd f₁ e ↔ z ∈ C) := by
  classical
  obtain ⟨-, -, -, -, -, hcross, -, hfinite, -⟩ := id hinv
  let S := frontier (⋃ w, section34CompactVertexBallImage src f₁ w)
  let T := fblBd s ∩ S
  let E := section34CompactSplitDiskImage srcBd f₁ e
  let f : E3 → Plane := fun x => (k x).1
  have hBD : B ⊆ Dj := fun x hx => (hDB.symm ▸ hx).1
  have hB'D : B' ⊆ Dj := fun x hx => (hDB'.symm ▸ hx).1
  have hBbD : Bb ⊆ Dj := hB.boundary_subset.trans hBD
  obtain ⟨d, hd, -⟩ := hD.exists_isPLHomeomorphOn_stdSimplex
  have hDball : IsPLBall 2 Dj := ⟨d, hd⟩
  obtain ⟨b, hb, hbb⟩ := hB.exists_isPLHomeomorphOn_stdSimplex
  obtain ⟨b', hb', -⟩ := hB'.exists_isPLHomeomorphOn_stdSimplex
  have hbb' : b '' stdSimplexBoundary 1 = B ∩ Bb := by
    rw [inter_eq_right.mpr hB.boundary_subset]
    exact hbb.symm
  obtain ⟨γ, hγ, hγb⟩ := exists_isPLHomeomorphOn_Icc_of_stdSimplex_one hb hbb'
  rw [inter_eq_right.mpr hB.boundary_subset] at hγb
  have hγne : γ 0 ≠ γ 1 := fun h => zero_ne_one
    (hγ.bijOn.injOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)
  obtain ⟨A₀, r, O₁, hr, hA₀, hDA₀, hrends, hO₁, hDO₁, hO₁k, hO₁T⟩ :=
    exists_compactBigonTraceArc hcut hgraph hinv s hB hDB hDS k.open_source hDk
  obtain ⟨C₀, t, O₂, ht, hC₀, hDC₀, htends, hO₂, hDO₂, hO₂k, hO₂E⟩ :=
    exists_compactBigonSplittingArc hcut hgraph hB' hDB' k.open_source hDk
  have hDz : ∀ x ∈ Dj, (k x).2 = 0 := fun x hx => (hS x (hDk hx)).mp (hDS hx)
  have hAz : ∀ x ∈ A₀, (k x).2 = 0 :=
    fun x hx => (hS x (hA₀ hx).2).mp (hA₀ hx).1.2
  have hCz : ∀ x ∈ C₀, (k x).2 = 0 :=
    fun x hx => (hS x (hC₀ hx).2).mp (hEs x (hC₀ hx))
  let Z := {x : E3 | x ∈ k.source ∧ (k x).2 = 0}
  have hinj : InjOn f Z := fun x hx y hy hxy =>
    k.injOn hx.1 hy.1 (Prod.ext hxy (hx.2.trans hy.2.symm))
  have hDZ : Dj ⊆ Z := fun x hx => ⟨hDk hx, hDz x hx⟩
  have hAZ : A₀ ⊆ Z := fun x hx => ⟨(hA₀ hx).2, hAz x hx⟩
  have hCZ : C₀ ⊆ Z := fun x hx => ⟨(hC₀ hx).2, hCz x hx⟩
  have hfD := isPLHomeomorphOn_fst_openPartialHomeomorph k hk hDball.isPolyhedron hDk hDz
  have hAball : IsPLBall 1 A₀ := ⟨r, hr⟩
  have hCball : IsPLBall 1 C₀ := ⟨t, ht⟩
  have hfA := isPLHomeomorphOn_fst_openPartialHomeomorph k hk hAball.isPolyhedron
    (fun _ hx => (hA₀ hx).2) hAz
  have hfC := isPLHomeomorphOn_fst_openPartialHomeomorph k hk hCball.isPolyhedron
    (fun _ hx => (hC₀ hx).2) hCz
  have hDA : IsPLBall 1 ((f '' Dj) ∩ (f '' A₀)) := by
    rw [← hinj.image_inter hDZ hAZ, hDA₀]
    have hBball : IsPLBall 1 B := ⟨b, hb⟩
    exact hBball.of_isPLHomeomorphOn
      (isPLHomeomorphOn_fst_openPartialHomeomorph k hk hBball.isPolyhedron
        (hBD.trans hDk) (fun x hx => hDz x (hBD hx)))
  have hDC : IsPLBall 1 ((f '' Dj) ∩ (f '' C₀)) := by
    rw [← hinj.image_inter hDZ hCZ, hDC₀]
    have hBball : IsPLBall 1 B' := ⟨b', hb'⟩
    exact hBball.of_isPLHomeomorphOn
      (isPLHomeomorphOn_fst_openPartialHomeomorph k hk hBball.isPolyhedron
        (hB'D.trans hDk) (fun x hx => hDz x (hB'D hx)))
  have hends (R : Set E3) (u : (Fin 2 → ℝ) → E3)
      (hu : IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) R) (hRZ : R ⊆ Z)
      (he : Disjoint Dj (u '' stdSimplexBoundary 1)) :
      Disjoint (f '' Dj) ((f ∘ u) '' stdSimplexBoundary 1) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : u y = x := hinj (hRZ (hu.bijOn.mapsTo hy.1)) (hDZ hx) hyx
    exact disjoint_left.mp he hx ⟨y, hy, hxy⟩
  have hpair₀ : Dj ∩ (A₀ ∩ C₀) = Bb := by
    rw [← hBB', ← hDA₀, ← hDC₀]
    ext x
    simp only [mem_inter_iff]
    tauto
  have hpair : (f '' Dj) ∩ ((f '' A₀) ∩ (f '' C₀)) = {f (γ 0), f (γ 1)} := by
    rw [← hinj.image_inter hAZ hCZ, ← hinj.image_inter hDZ
      (inter_subset_left.trans hAZ), hpair₀, ← hγb, image_pair]
  have hfinite₀ : (A₀ ∩ C₀).Finite := (hfinite s).subset fun x hx =>
    ⟨(hA₀ hx.1).1.1, mem_iUnion.mpr ⟨e, (hC₀ hx.2).1⟩⟩
  have hfinite' : ((f '' A₀) ∩ (f '' C₀)).Finite := by
    rw [← hinj.image_inter hAZ hCZ]
    exact hfinite₀.image f
  have hcross' (x : E3) (hx : x ∈ Bb) :
      HasPLCurveCrossingOnAt univ (f '' A₀) (f '' C₀) (f x) := by
    have hxD := hBbD hx
    have hxB := hB.boundary_subset hx
    have hxB' := hB'.boundary_subset hx
    have hcr : HasPLCurveCrossingOnAt S T E x :=
      hcross s e x ⟨(hDB.symm ▸ hxB).2, (hDB'.symm ▸ hxB').2⟩
    have hcr' : HasPLCurveCrossingOnAt S A₀ C₀ x := by
      refine hcr.congr (Filter.Eventually.of_forall fun _ => Iff.rfl) ?_ ?_
      · filter_upwards [hO₁.mem_nhds (hDO₁ hxD)] with z hz
        exact ⟨fun h => (hO₁T ▸ ⟨hz, h⟩ : z ∈ O₁ ∩ A₀).2,
          fun h => (hO₁T.symm ▸ ⟨hz, h⟩ : z ∈ O₁ ∩ T).2⟩
      · filter_upwards [hO₂.mem_nhds (hDO₂ hxD)] with z hz
        exact ⟨fun h => (hO₂E ▸ ⟨hz, h⟩ : z ∈ O₂ ∩ C₀).2,
          fun h => (hO₂E.symm ▸ ⟨hz, h⟩ : z ∈ O₂ ∩ E).2⟩
    exact hcr'.fst_openPartialHomeomorph (by simp) k hki (hDk hxD) (hDz x hxD)
      hS (fun _ hz => (hA₀ hz).2) (fun _ hz => (hC₀ hz).2) hAz hCz
  have hγ0 : γ 0 ∈ Bb := hγb.subset (Or.inl rfl)
  have hγ1 : γ 1 ∈ Bb := hγb.subset (Or.inr rfl)
  have hpq : f (γ 0) ≠ f (γ 1) := fun hpq => hγne
    (hinj (hDZ (hBbD hγ0)) (hDZ (hBbD hγ1)) hpq)
  let W := N ∩ (fun z : Plane => (z, (0 : ℝ))) ⁻¹' (k '' (O₁ ∩ O₂))
  have hW : IsOpen W := hN.inter
    ((k.isOpen_image_of_subset_source (hO₁.inter hO₂)
      (inter_subset_left.trans hO₁k)).preimage (continuous_id.prodMk continuous_const))
  have hDW : f '' Dj ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hDN ⟨x, hx, rfl⟩, x, ⟨hDO₁ hx, hDO₂ hx⟩, Prod.ext rfl (hDz x hx)⟩
  obtain ⟨Q, α, β, hQ, hDQ, hQW, hα, hβ, hαc, hβc, hAC, hp, hq, hcp, hcq⟩ :=
    (hDball.of_isPLHomeomorphOn hfD).exists_isPLBall_neighborhood_with_two_crossings
      hW hDW (hr.trans hfA) (ht.trans hfC) hDA hDC
      (hends A₀ r hr hAZ hrends) (hends C₀ t ht hCZ htends)
      hfinite' hpair (hcross' _ hγ0) (hcross' _ hγ1)
  refine ⟨Q, f '' A₀, f '' C₀, α, β, f (γ 0), f (γ 1), hQ, hDQ,
    hQW.trans inter_subset_left, hα, hβ, hαc, hβc, hpq, hAC, hp, hq, hcp, hcq, ?_, ?_⟩
  · rw [← hγb, image_pair]
  · intro z hz
    obtain ⟨x, hxO, hxz⟩ := (hQW hz).2
    change k x = (z, (0 : ℝ)) at hxz
    have hxk := hO₁k hxO.1
    have hzt : (z, (0 : ℝ)) ∈ k.target := hxz ▸ k.map_source hxk
    have hzix : k.symm (z, 0) = x := by rw [← hxz, k.left_inv hxk]
    have hmem (R : Set E3) (hRZ : R ⊆ Z) : x ∈ R ↔ z ∈ f '' R := by
      constructor
      · intro hxR
        exact ⟨x, hxR, congrArg Prod.fst hxz⟩
      · rintro ⟨y, hy, hyz⟩
        have hyx : y = x := k.injOn (hRZ hy).1 hxk
          ((Prod.ext hyz (hRZ hy).2).trans hxz.symm)
        exact hyx ▸ hy
    refine ⟨hzt, ?_, ?_⟩
    · rw [hzix, ← hmem A₀ hAZ]
      exact ⟨fun hx => (hO₁T ▸ ⟨hxO.1, hx⟩ : x ∈ O₁ ∩ A₀).2,
        fun hx => (hO₁T.symm ▸ ⟨hxO.1, hx⟩ : x ∈ O₁ ∩ T).2⟩
    · rw [hzix, ← hmem C₀ hCZ]
      exact ⟨fun hx => (hO₂E ▸ ⟨hxO.2, hx⟩ : x ∈ O₂ ∩ C₀).2,
        fun hx => (hO₂E.symm ▸ ⟨hxO.2, hx⟩ : x ∈ O₂ ∩ E).2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonSupport.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K K' : Geometry.SimplicialComplex ℝ E3} {h : E3 → E3}
  {H : Finset E3 → Set E3} {tgtV : Section34CompactVertexIndex K K' → Set E3}
  {tgtEBd : Section34CompactEdgeIndex K K' → Set E3}
  {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem section34CompactBigon_disjoint_other_faceBall
    (hinv : Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl fblBd)
    {s s' : Section34CompactSimplexIndex K 3} (hss' : s ≠ s')
    {e : Section34CompactEdgeIndex K K'} {B B' Bb Dj Jd : Set E3}
    (hB : IsPLCellOn 1 B Bb) (hBf : B ⊆ fblBd s)
    (hB' : IsPLCellOn 1 B' Bb) (hB'e : B' ⊆ tgtEBd e) (hBB' : B ∩ B' = Bb)
    (hD : IsPLCellOn 2 Dj Jd) (hDS : Dj ⊆ frontier (⋃ w, tgtV w))
    (hJ : Jd = B ∪ B') (hclean : Disjoint (Dj \ Jd) (fblBd s')) :
    Disjoint Dj (fbl s') := by
  obtain ⟨hfcell, -, -, hsep, -, hcross, -, -, -, -, -⟩ := hinv
  have hBD : B ⊆ Dj := fun x hx => hD.boundary_subset (hJ.symm ▸ Or.inl hx)
  have hB'D : B' ⊆ Dj := fun x hx => hD.boundary_subset (hJ.symm ▸ Or.inr hx)
  have hBavoid : Disjoint B (fbl s') := by
    refine disjoint_left.mpr fun x hxB hxf => ?_
    exact (hDS (hBD hxB)).2
      (hsep s s' hss' ⟨(hfcell s).boundary_subset (hBf hxB), hxf⟩)
  obtain ⟨q, hq, hqJ⟩ := hD.exists_isPLHomeomorphOn_stdSimplex
  obtain ⟨r, hr, hrBb⟩ := hB'.exists_isPLHomeomorphOn_stdSimplex
  have hrbd : r '' stdSimplexBoundary 1 = B' ∩ Bb := by
    rw [inter_eq_right.mpr hB'.boundary_subset, hrBb]
  obtain ⟨γ, hγ, hends⟩ := exists_isPLHomeomorphOn_Icc_of_stdSimplex_one hr hrbd
  rw [inter_eq_right.mpr hB'.boundary_subset] at hends
  let S := frontier (⋃ w, tgtV w)
  let A := fblBd s' ∩ S
  have hpair : A ∩ B' ⊆ Bb := by
    rw [← hends]
    apply inter_subset_endpoints_of_disk_boundary_crossing hq hDS hγ hB'e hB.isCompact.isClosed
    · exact hBB'.trans hends.symm
    · exact hqJ.symm.trans hJ
    · rw [← hqJ]
      exact hclean.mono_right inter_subset_left
    · exact fun x hx => hcross s' e x ⟨hx.1.1, hB'e hx.2⟩
  have hB'avoid : Disjoint B' (fblBd s') := by
    refine disjoint_left.mpr fun x hxB' hxBd => ?_
    have hxBb := hpair ⟨⟨hxBd, hDS (hB'D hxB')⟩, hxB'⟩
    exact disjoint_left.mp hBavoid (hB.boundary_subset hxBb)
      ((hfcell s').boundary_subset hxBd)
  have hDavoid : Disjoint Dj (fblBd s') := by
    refine disjoint_left.mpr fun x hxD hxBd => ?_
    by_cases hxJ : x ∈ Jd
    · rw [hJ] at hxJ
      rcases hxJ with hxB | hxB'
      · exact disjoint_left.mp hBavoid hxB ((hfcell s').boundary_subset hxBd)
      · exact disjoint_left.mp hB'avoid hxB' hxBd
    · exact disjoint_left.mp hclean ⟨hxD, hxJ⟩ hxBd
  have hfr : Disjoint Dj (frontier (fbl s')ᶜ) := by
    rw [frontier_compl, ← (hfcell s').boundary_eq_frontier]
    exact hDavoid
  obtain ⟨x, hxB⟩ := hB.nonempty
  have hsub : Dj ⊆ (fbl s')ᶜ := IsPreconnected.subset_of_disjoint_frontier
    hD.isConnected.isPreconnected
    ⟨x, hBD hxB, fun hxf => disjoint_left.mp hBavoid hxB hxf⟩ hfr
  exact disjoint_left.mpr fun x hxD hxf => hsub hxD hxf

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonSupport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonBall.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3}

theorem exists_section34CompactBigonBall
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd) (s : Section34CompactSimplexIndex K 3)
    (hop : Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd s) :
    ∃ (w v : Section34CompactVertexIndex K K') (e : Section34CompactEdgeIndex K K')
      (B B' Bb Dj Jd : Set E3),
      IsPLCellOn 1 B Bb ∧ B ⊆ fblBd s ∧ B ⊆ section34CompactVertexBallImage srcBd f₁ w ∧
      Bb ⊆ section34CompactSplitDiskImage srcBd f₁ e ∧
      B ∩ (⋃ e', section34CompactSplitDiskImage src f₁ e') = Bb ∧
      IsPLCellOn 1 B' Bb ∧ B' ⊆ section34CompactSplitDiskImage srcBd f₁ e ∧ B ∩ B' = Bb ∧
      IsPLCellOn 2 Dj Jd ∧ Dj ⊆ section34CompactVertexBallImage srcBd f₁ w ∩
        frontier (⋃ z, section34CompactVertexBallImage src f₁ z) ∧ Jd = B ∪ B' ∧
      (∀ s', Disjoint (Dj \ Jd) (fblBd s')) ∧ w ≠ v ∧
      (e.1 : Set E3) = (w.1 : Set E3) ∪ (v.1 : Set E3) ∧
      Section34Incident w.1 s.1 ∧ Section34Incident v.1 s.1 ∧ Section34Incident e.1 s.1 ∧
      section34CompactSplitDiskImage src f₁ e =
        section34CompactVertexBallImage src f₁ w ∩ section34CompactVertexBallImage src f₁ v ∧
      IsPLBall 3 (section34CompactVertexBallImage src f₁ w ∪
        section34CompactVertexBallImage src f₁ v) ∧ IsPLBall 2 Dj ∧
      Dj ⊆ frontier (section34CompactVertexBallImage src f₁ w ∪
        section34CompactVertexBallImage src f₁ v) ∧
      section34CompactSplitDiskImage srcBd f₁ e ⊆
        frontier (section34CompactVertexBallImage src f₁ w ∪
          section34CompactVertexBallImage src f₁ v) := by
  obtain ⟨-, hf₁, -, -, -, -, -, -, -, -, -⟩ := hgraph
  obtain ⟨hfcell, -, hfavoid, -, -, -, -, -, -, -, -⟩ := hinv
  obtain ⟨w, e, B, B', Bb, Dj, Jd, hB, hBf, hBw, hBbe, hBsplit, hB', hB'e,
    hBB', hD, hDS, hJ, hclean⟩ := hop
  obtain ⟨b, hb, hbb⟩ := hB.exists_isPLHomeomorphOn_stdSimplex
  have hBb : Bb.Nonempty := by
    rw [hbb]
    exact (nonempty_stdSimplexBoundary_of_pos (by decide : 0 < 1)).image b
  obtain ⟨x, hx⟩ := hBb
  have hxF := (hfcell s).boundary_subset (hBf (hB.boundary_subset hx))
  have hxw := (hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_subset
    (hBw (hB.boundary_subset hx))
  have hxe := (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset (hBbe hx)
  have hwe := hcut.subset_of_mem_splitDiskImage hf₁ hxe hxw
  obtain ⟨a, d, had, head, hEad⟩ := hcut.splitDiskImage_eq_inter hf₁ e
  have hp : ∃ v : Section34CompactVertexIndex K K', w ≠ v ∧
      (e.1 : Set E3) = (w.1 : Set E3) ∪ (v.1 : Set E3) ∧
      section34CompactSplitDiskImage src f₁ e =
        section34CompactVertexBallImage src f₁ w ∩ section34CompactVertexBallImage src f₁ v := by
    rcases eq_or_eq_of_section34CompactVertexIndex_subset e head hwe with rfl | rfl
    · exact ⟨d, had, head, hEad⟩
    · exact ⟨a, had.symm, head.trans (union_comm _ _), hEad.trans (inter_comm _ _)⟩
  obtain ⟨v, hwv, hewv, hinter⟩ := hp
  have hinc : ∀ z : Section34CompactVertexIndex K K',
      x ∈ section34CompactVertexBallImage src f₁ z → Section34Incident z.1 s.1 := by
    intro z hxz
    by_contra hz
    exact notMem_empty x ((hfavoid s z hz) ▸ ⟨hxF, hxz⟩)
  have hwi := hinc w hxw
  have hvi := hinc v (hinter ▸ hxe).2
  have hei : Section34Incident e.1 s.1 := by
    change (e.1 : Set E3) ⊆ convexHull ℝ (s.1 : Set E3)
    rw [hewv]
    exact union_subset hwi hvi
  have hEbd : ∀ z : Section34CompactVertexIndex K K',
      section34CompactSplitDiskImage src f₁ e ⊆ section34CompactVertexBallImage src f₁ z →
      section34CompactSplitDiskImage src f₁ e ⊆
        frontier (section34CompactVertexBallImage src f₁ z) := by
    intro z hz
    have hsrc : src (.splitDisk e) ⊆ src (.vertexBall z) := by
      intro y hy
      obtain ⟨y', hy', heq⟩ := hz (mem_image_of_mem f₁ hy)
      exact hf₁.bijOn.injOn (subset_iUnion (fun a => src (.vertexBall a)) z hy')
        (hcut.splitDisk_subset_cutNeighborhood e hy) heq ▸ hy'
    rw [← (hcut.isPLCellOn_vertexBallImage hf₁ z).boundary_eq_frontier]
    refine image_mono fun y hy => ?_
    rw [hcut.2.2.2.2.2.2.2.1 (.vertexBall z)]
    exact mem_iUnion₂.mpr ⟨.splitDisk e, ⟨hsrc, by simp⟩, hy⟩
  have hEw := hEbd w (by rw [hinter]; exact inter_subset_left)
  have hEv := hEbd v (by rw [hinter]; exact inter_subset_right)
  have hW := (hcut.isPLCellOn_vertexBallImage hf₁ w).isPLBall_three
  have hV := (hcut.isPLCellOn_vertexBallImage hf₁ v).isPLBall_three
  obtain ⟨q, hq, -⟩ :=
    (hcut.isPLCellOn_splitDiskImage hf₁ e).exists_isPLHomeomorphOn_stdSimplex
  have hY : IsPLBall 3 (section34CompactVertexBallImage src f₁ w ∪
      section34CompactVertexBallImage src f₁ v) :=
    isPLBall_union_of_inter_isPLBall_two hW hV (hinter ▸ ⟨q, hq⟩)
      (hinter ▸ hEw) (hinter ▸ hEv)
  obtain ⟨r, hr, -⟩ := hD.exists_isPLHomeomorphOn_stdSimplex
  have hDF : Dj ⊆ frontier (section34CompactVertexBallImage src f₁ w ∪
      section34CompactVertexBallImage src f₁ v) := by
    intro y hy
    refine ⟨subset_closure (Or.inl
      ((hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_subset (hDS hy).1)), ?_⟩
    exact fun hi => (hDS hy).2.2 (interior_mono
      (union_subset (subset_iUnion _ w) (subset_iUnion _ v)) hi)
  exact ⟨w, v, e, B, B', Bb, Dj, Jd, hB, hBf, hBw, hBbe, hBsplit, hB', hB'e,
    hBB', hD, hDS, hJ, hclean, hwv, hewv, hwi, hvi, hei, hinter, hY, ⟨r, hr⟩, hDF,
    boundary_subset_frontier_union_of_inter_eq hW hV
      (hcut.isPLCellOn_splitDiskImage hf₁ e) hinter.symm hEw⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonBall.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonCarrier.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3}

theorem exists_section34CompactBigonCarrier
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {s : Section34CompactSimplexIndex K 3} {w v : Section34CompactVertexIndex K K'}
    {e : Section34CompactEdgeIndex K K'} {B B' Bb Dj Jd : Set E3}
    (hewv : (e.1 : Set E3) = (w.1 : Set E3) ∪ (v.1 : Set E3))
    (hwi : Section34Incident w.1 s.1) (hvi : Section34Incident v.1 s.1)
    (hD : IsPLCellOn 2 Dj Jd)
    (hDS : Dj ⊆ section34CompactVertexBallImage srcBd f₁ w ∩
      frontier (⋃ z, section34CompactVertexBallImage src f₁ z))
    (hJ : Jd = B ∪ B') (hBbe : Bb ⊆ section34CompactSplitDiskImage srcBd f₁ e)
    (hBsplit : B ∩ (⋃ e', section34CompactSplitDiskImage src f₁ e') = Bb)
    (hB'e : B' ⊆ section34CompactSplitDiskImage srcBd f₁ e) :
    ∃ O : Set E3, IsOpen O ∧ Dj ⊆ O ∧
      O ∩ (⋃ z, section34CompactVertexBallImage src f₁ z) =
        O ∩ (section34CompactVertexBallImage src f₁ w ∪
          section34CompactVertexBallImage src f₁ v) ∧
      (∀ e', e' ≠ e → Disjoint O (section34CompactSplitDiskImage src f₁ e')) ∧
      (∀ z : Section34CompactVertexIndex K K', ¬ Section34Incident z.1 s.1 →
        Disjoint O (section34CompactVertexBallImage src f₁ z)) := by
  classical
  obtain ⟨-, -, hK'fin, -, -, -, -, hbd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hends, -⟩ := id hcut
  obtain ⟨-, hf₁, -, -, -, -, -, -, -, -, -⟩ := hgraph
  have hVcell := hcut.isPLCellOn_vertexBallImage hf₁
  have hEcell := hcut.isPLCellOn_splitDiskImage hf₁
  have hDw : Dj ⊆ section34CompactVertexBallImage src f₁ w :=
    fun x hx => (hVcell w).boundary_subset (hDS hx).1
  have hW := (hVcell w).isPLBall_three
  obtain ⟨p, hp, hpb⟩ := hD.exists_isPLHomeomorphOn_stdSimplex
  have hDsurface : Dj ⊆ frontier (section34CompactVertexBallImage src f₁ w) := by
    rw [← (hVcell w).boundary_eq_frontier]
    exact fun x hx => (hDS hx).1
  have hDinter : ∀ e', Dj ∩ section34CompactSplitDiskImage src f₁ e' ⊆ Jd := by
    intro e' x hx
    have hwe := hcut.subset_of_mem_splitDiskImage hf₁ hx.2 (hDw hx.1)
    obtain ⟨a, b, -, heab, hEab⟩ := hends e'
    have hEwsrc : src (.splitDisk e') ⊆ src (.vertexBall w) := by
      rcases eq_or_eq_of_section34CompactVertexIndex_subset e' heab hwe with rfl | rfl
      · rw [hEab]
        exact inter_subset_left
      · rw [hEab]
        exact inter_subset_right
    have hEw : section34CompactSplitDiskImage src f₁ e' ⊆
        frontier (section34CompactVertexBallImage src f₁ w) := by
      rw [← (hVcell w).boundary_eq_frontier]
      refine image_mono fun y hy => ?_
      rw [hbd (.vertexBall w)]
      exact mem_iUnion₂.mpr ⟨.splitDisk e', ⟨hEwsrc, by simp⟩, hy⟩
    obtain ⟨q, hq, hqb⟩ := (hEcell e').exists_isPLHomeomorphOn_stdSimplex
    have hcore : section34CompactSplitDiskImage src f₁ e' \ q '' stdSimplexBoundary 2 ⊆
        frontier (section34CompactVertexBallImage src f₁ w) \ Dj := by
      rintro y ⟨hy, hyb⟩
      refine ⟨hEw hy, fun hyD => ?_⟩
      exact (hDS hyD).2.2 (hcut.splitDiskImage_sdiff_subset_interior hf₁ e'
        ⟨hy, fun h => hyb (hqb ▸ h)⟩)
    have hEcl : section34CompactSplitDiskImage src f₁ e' ⊆
        closure (frontier (section34CompactVertexBallImage src f₁ w) \ Dj) := by
      rw [← hq.closure_sdiff_image_stdSimplexBoundary]
      exact closure_mono hcore
    rw [hpb, ← hW.isPLSphere_frontier.inter_closure_sdiff_eq_image_stdSimplexBoundary
      hp hDsurface]
    exact ⟨hx.1, hEcl hx.2⟩
  have hDavoid : ∀ e', e' ≠ e → Disjoint Dj (section34CompactSplitDiskImage src f₁ e') := by
    intro e' he
    refine disjoint_left.mpr fun x hxD hxe' => ?_
    have hxJ := hDinter e' ⟨hxD, hxe'⟩
    have hxe : x ∈ section34CompactSplitDiskImage src f₁ e := by
      apply (hEcell e).boundary_subset
      rw [hJ] at hxJ
      rcases hxJ with hxB | hxB'
      · exact hBbe (hBsplit ▸ ⟨hxB, mem_iUnion.mpr ⟨e', hxe'⟩⟩)
      · exact hB'e hxB'
    exact disjoint_left.mp (hcut.disjoint_splitDiskImage hf₁ he) hxe' hxe
  have hDvertices : ∀ z, z ≠ w → z ≠ v → Disjoint Dj
      (section34CompactVertexBallImage src f₁ z) := by
    intro z hzw hzv
    refine disjoint_left.mpr fun x hxD hxz => ?_
    obtain ⟨e', hxe'⟩ :=
      hcut.exists_mem_splitDiskImage_of_ne hf₁ (Ne.symm hzw) (hDw hxD) hxz
    have he : e' = e := by
      by_contra he
      exact disjoint_left.mp (hDavoid e' he) hxD hxe'
    subst e'
    rcases eq_or_eq_of_section34CompactVertexIndex_subset e hewv
      (hcut.subset_of_mem_splitDiskImage hf₁ hxe' hxz) with hzw' | hzv'
    · exact hzw hzw'
    · exact hzv hzv'
  let _ : Finite (Section34CompactVertexIndex K K') :=
    finite_section34CompactGraphIndex hK'fin _ 1
  let _ : Finite (Section34CompactEdgeIndex K K') :=
    finite_section34CompactGraphIndex hK'fin _ 2
  let A := ⋃ z ∈ {z : Section34CompactVertexIndex K K' | z ≠ w ∧ z ≠ v},
    section34CompactVertexBallImage src f₁ z
  let E := ⋃ e' ∈ {e' : Section34CompactEdgeIndex K K' | e' ≠ e},
    section34CompactSplitDiskImage src f₁ e'
  have hAc : IsClosed A := (Set.toFinite _).isClosed_biUnion fun z _ =>
    (hVcell z).isCompact.isClosed
  have hEc : IsClosed E := (Set.toFinite _).isClosed_biUnion fun e' _ =>
    (hEcell e').isCompact.isClosed
  let O := (A ∪ E)ᶜ
  have hDO : Dj ⊆ O := by
    intro x hx
    rintro (hxA | hxE)
    · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hxA
      exact disjoint_left.mp (hDvertices z hz.1 hz.2) hx hxz
    · obtain ⟨e', he', hxe'⟩ := mem_iUnion₂.mp hxE
      exact disjoint_left.mp (hDavoid e' he') hx hxe'
  have hOvertices : ∀ x ∈ O, ∀ z, x ∈ section34CompactVertexBallImage src f₁ z →
      z = w ∨ z = v := by
    intro x hx z hxz
    by_contra hz
    exact hx (Or.inl (mem_iUnion₂.mpr ⟨z, ⟨fun h => hz (Or.inl h),
      fun h => hz (Or.inr h)⟩, hxz⟩))
  refine ⟨O, (hAc.union hEc).isOpen_compl, hDO, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro x ⟨hxO, hxV⟩
      obtain ⟨z, hxz⟩ := mem_iUnion.mp hxV
      refine ⟨hxO, ?_⟩
      rcases hOvertices x hxO z hxz with rfl | rfl
      · exact Or.inl hxz
      · exact Or.inr hxz
    · exact inter_subset_inter_right O
        (union_subset (subset_iUnion _ w) (subset_iUnion _ v))
  · intro e' he'
    exact disjoint_left.mpr fun x hxO hxe' => hxO
      (Or.inr (mem_iUnion₂.mpr ⟨e', he', hxe'⟩))
  · intro z hz
    refine disjoint_left.mpr fun x hxO hxz => ?_
    rcases hOvertices x hxO z hxz with rfl | rfl
    · exact hz hwi
    · exact hz hvi

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonCarrier.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonChart.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3}

theorem exists_section34CompactBigonChart
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd) (s : Section34CompactSimplexIndex K 3)
    (hop : Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd s) :
    ∃ (w v : Section34CompactVertexIndex K K') (e : Section34CompactEdgeIndex K K')
      (B B' Bb Dj Jd O : Set E3) (k : OpenPartialHomeomorph E3 (Plane × ℝ)),
      IsPLCellOn 1 B Bb ∧ B ⊆ fblBd s ∧ B ⊆ section34CompactVertexBallImage srcBd f₁ w ∧
      Bb ⊆ section34CompactSplitDiskImage srcBd f₁ e ∧
      B ∩ (⋃ e', section34CompactSplitDiskImage src f₁ e') = Bb ∧
      IsPLCellOn 1 B' Bb ∧ B' ⊆ section34CompactSplitDiskImage srcBd f₁ e ∧ B ∩ B' = Bb ∧
      IsPLCellOn 2 Dj Jd ∧ Dj ⊆ section34CompactVertexBallImage srcBd f₁ w ∩
        frontier (⋃ z, section34CompactVertexBallImage src f₁ z) ∧ Jd = B ∪ B' ∧
      (∀ s', Disjoint (Dj \ Jd) (fblBd s')) ∧ w ≠ v ∧
      (e.1 : Set E3) = (w.1 : Set E3) ∪ (v.1 : Set E3) ∧
      Section34Incident w.1 s.1 ∧ Section34Incident v.1 s.1 ∧ Section34Incident e.1 s.1 ∧
      section34CompactSplitDiskImage src f₁ e =
        section34CompactVertexBallImage src f₁ w ∩ section34CompactVertexBallImage src f₁ v ∧
      IsPLBall 3 (section34CompactVertexBallImage src f₁ w ∪
        section34CompactVertexBallImage src f₁ v) ∧ IsPLBall 2 Dj ∧
      Dj ⊆ frontier (section34CompactVertexBallImage src f₁ w ∪
        section34CompactVertexBallImage src f₁ v) ∧
      section34CompactSplitDiskImage srcBd f₁ e ⊆
        frontier (section34CompactVertexBallImage src f₁ w ∪
          section34CompactVertexBallImage src f₁ v) ∧
      IsOpen O ∧ Dj ⊆ O ∧
      O ∩ (⋃ z, section34CompactVertexBallImage src f₁ z) =
        O ∩ (section34CompactVertexBallImage src f₁ w ∪
          section34CompactVertexBallImage src f₁ v) ∧
      O ∩ section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s =
        O ∩ (section34CompactVertexBallImage src f₁ w ∪
          section34CompactVertexBallImage src f₁ v) ∧
      Disjoint O (⋃ s' ≠ s, fbl s') ∧ Disjoint O (h '' section34CompactSimplexRim s.1) ∧
      (∀ e', e' ≠ e → Disjoint O (section34CompactSplitDiskImage src f₁ e')) ∧
      (∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
        O ⊆ interior (H t.1)) ∧
      (∀ z : Section34CompactVertexIndex K K', ¬ Section34Incident z.1 s.1 →
        Disjoint O (section34CompactVertexBallImage src f₁ z)) ∧
      Dj ⊆ k.source ∧ k.source ⊆ O ∧
      IsPiecewiseAffineOn k k.source ∧ IsPiecewiseAffineOn k.symm k.target ∧
      (∀ x ∈ k.source, x ∈ frontier (⋃ z, section34CompactVertexBallImage src f₁ z) ↔
        (k x).2 = 0) ∧
      (∀ x ∈ k.source, x ∈ ⋃ z, section34CompactVertexBallImage src f₁ z ↔ 0 ≤ (k x).2) ∧
      (∀ x ∈ k.source, x ∈ section34CompactFaceTorus
        (section34CompactVertexBallImage src f₁) s ↔ 0 ≤ (k x).2) ∧
      (∀ x ∈ k.source, x ∈ section34CompactSplitDiskImage srcBd f₁ e → (k x).2 = 0) := by
  classical
  obtain ⟨w, v, e, B, B', Bb, Dj, Jd, hB, hBf, hBw, hBbe, hBsplit, hB', hB'e,
    hBB', hD, hDS, hJ, hclean, hwv, hewv, hwi, hvi, hei, hinter, hY, hDball, hDF,
    hEfront⟩ := exists_section34CompactBigonBall hcut hgraph hinv s hop
  obtain ⟨-, hKfin, -⟩ := id hcut
  obtain ⟨-, hf₁, -, -, -, -, -, -, htorus, hVH, -⟩ := id hgraph
  obtain ⟨hfcell, -, -, -, -, -, -, -, -, -, -⟩ := id hinv
  have hDw : Dj ⊆ section34CompactVertexBallImage src f₁ w :=
    fun x hx => (hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_subset (hDS hx).1
  have hDSg : Dj ⊆ frontier (⋃ z, section34CompactVertexBallImage src f₁ z) :=
    fun x hx => (hDS hx).2
  obtain ⟨O₀, hO₀, hDO₀, hO₀V, hO₀E, hO₀foreign⟩ :=
    exists_section34CompactBigonCarrier hcut hgraph hewv hwi hvi
      hD hDS hJ hBbe hBsplit hB'e
  have havoid : ∀ s', s' ≠ s → Disjoint Dj (fbl s') := by
    intro s' hs'
    exact section34CompactBigon_disjoint_other_faceBall hinv (Ne.symm hs') hB hBf hB'
      hB'e hBB' hD hDSg hJ (hclean s')
  let _ : Finite (Section34CompactSimplexIndex K 3) := finite_section34CompactSimplexIndex hKfin 3
  let _ : Finite (Section34CompactSimplexIndex K 4) := finite_section34CompactSimplexIndex hKfin 4
  let F := ⋃ s' ∈ {s' : Section34CompactSimplexIndex K 3 | s' ≠ s}, fbl s'
  have hFc : IsClosed F := (Set.toFinite _).isClosed_biUnion fun s' _ =>
    (hfcell s').isCompact.isClosed
  obtain ⟨S₁, S₂, hS₁, -, -, hS₁T, -, -, hspine⟩ := htorus s
  have hS₁c : IsCompact S₁ := by
    obtain ⟨φ⟩ := hS₁
    have : CompactSpace S₁ := φ.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hR : h '' section34CompactSimplexRim s.1 ⊆ S₁ := by
    obtain ⟨φ, p, -, hR⟩ := hspine
    rw [hR]
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hTunion : section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s ⊆
      ⋃ z, section34CompactVertexBallImage src f₁ z := by
    intro x hx
    obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨a.1.2, hxa⟩
  let P := ⋂ t ∈ {t : Section34CompactSimplexIndex K 4 | Section34Incident s.1 t.1},
    interior (H t.1)
  have hP : IsOpen P := (Set.toFinite _).isOpen_biInter fun _ _ => isOpen_interior
  have hDP : Dj ⊆ P := by
    intro x hx
    refine mem_iInter₂.mpr fun t ht => ?_
    exact hVH w t.1 t.2.1 (hwi.trans (convexHull_min ht (convex_convexHull ℝ _)))
      (Or.inr (hDw hx))
  let O := O₀ ∩ ((F ∪ S₁)ᶜ ∩ P)
  have hO : IsOpen O := hO₀.inter ((hFc.union hS₁c.isClosed).isOpen_compl.inter hP)
  have hDO : Dj ⊆ O := by
    intro x hx
    refine ⟨hDO₀ hx, ?_, hDP hx⟩
    rintro (hxF | hxS₁)
    · obtain ⟨s', hs', hxs'⟩ := mem_iUnion₂.mp hxF
      exact disjoint_left.mp (havoid s' hs') hx hxs'
    · exact (hDSg hx).2 (interior_mono hTunion (hS₁T hxS₁))
  have hOV : O ∩ (⋃ z, section34CompactVertexBallImage src f₁ z) =
      O ∩ (section34CompactVertexBallImage src f₁ w ∪
        section34CompactVertexBallImage src f₁ v) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, ((Set.ext_iff.mp hO₀V x).mp ⟨hx.1.1, hx.2⟩).2⟩,
      fun hx => ⟨hx.1, ((Set.ext_iff.mp hO₀V x).mpr ⟨hx.1.1, hx.2⟩).2⟩⟩
  have hpairT : section34CompactVertexBallImage src f₁ w ∪
      section34CompactVertexBallImage src f₁ v ⊆
        section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s := by
    intro x hx
    rcases hx with hxw | hxv
    · exact mem_iUnion₂.mpr ⟨⟨⟨s, w⟩, hwi⟩, rfl, hxw⟩
    · exact mem_iUnion₂.mpr ⟨⟨⟨s, v⟩, hvi⟩, rfl, hxv⟩
  have hOT : O ∩ section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s =
      O ∩ (section34CompactVertexBallImage src f₁ w ∪
        section34CompactVertexBallImage src f₁ v) := by
    ext x
    exact ⟨fun hx => (Set.ext_iff.mp hOV x).mp ⟨hx.1, hTunion hx.2⟩,
      fun hx => ⟨hx.1, hpairT hx.2⟩⟩
  obtain ⟨k, hDk, hkO, hk, hki, hkS, hkY⟩ :=
    hY.exists_openPartialHomeomorph_boundary_disk_plane hDball hDF hO hDO
  let Y := section34CompactVertexBallImage src f₁ w ∪ section34CompactVertexBallImage src f₁ v
  have hlocalfront : frontier (⋃ z, section34CompactVertexBallImage src f₁ z) ∩ O =
      frontier Y ∩ O := by
    have heq : (⋃ z, section34CompactVertexBallImage src f₁ z) ∩ O = Y ∩ O :=
      (inter_comm _ _).trans (hOV.trans (inter_comm _ _))
    calc
      _ = frontier ((⋃ z, section34CompactVertexBallImage src f₁ z) ∩ O) ∩ O :=
        (frontier_inter_open_inter hO).symm
      _ = frontier (Y ∩ O) ∩ O := by rw [heq]
      _ = _ := frontier_inter_open_inter hO
  refine ⟨w, v, e, B, B', Bb, Dj, Jd, O, k, hB, hBf, hBw, hBbe, hBsplit, hB', hB'e,
    hBB', hD, hDS, hJ, hclean, hwv, hewv, hwi, hvi, hei, hinter, hY, hDball, hDF,
    hEfront, hO, hDO, hOV, hOT, ?_, ?_, ?_, ?_, ?_, hDk, hkO, hk, hki, ?_, ?_, ?_, ?_⟩
  · exact disjoint_left.mpr fun _ hxO hxF => hxO.2.1 (Or.inl hxF)
  · exact disjoint_left.mpr fun _ hxO hxR => hxO.2.1 (Or.inr (hR hxR))
  · exact fun e' he' => (hO₀E e' he').mono_left inter_subset_left
  · exact fun t ht _ hx => mem_iInter₂.mp hx.2.2 t ht
  · exact fun z hz => (hO₀foreign z hz).mono_left inter_subset_left
  · intro x hx
    rw [← hkS x hx]
    exact ⟨fun h => ((Set.ext_iff.mp hlocalfront x).mp ⟨h, hkO hx⟩).1,
      fun h => ((Set.ext_iff.mp hlocalfront x).mpr ⟨h, hkO hx⟩).1⟩
  · intro x hx
    rw [← hkY x hx]
    exact ⟨fun h => ((Set.ext_iff.mp hOV x).mp ⟨hkO hx, h⟩).2,
      fun h => ((Set.ext_iff.mp hOV x).mpr ⟨hkO hx, h⟩).2⟩
  · intro x hx
    rw [← hkY x hx]
    exact ⟨fun h => ((Set.ext_iff.mp hOT x).mp ⟨hkO hx, h⟩).2,
      fun h => ((Set.ext_iff.mp hOT x).mpr ⟨hkO hx, h⟩).2⟩
  · exact fun x hx he => (hkS x hx).mp (hEfront he)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonSlide.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {C V : Set (EuclideanSpace ℝ (Fin 3))}
  {h f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
  {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {src srcBd : Section34CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))}
  {H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {env : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}

theorem exists_compactBigonSlide (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hcar : Section34CompactCarrierControl K h ε H)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (s : Section34CompactSimplexIndex K 3)
    (hop : Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd s) :
    ∃ fbl' fblBd' : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)),
      Section34CompactFaceBallInvariants K K' h H (section34CompactVertexBallImage src f₁)
        (section34CompactSplitDiskImage srcBd f₁) fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34CompactTraceCount (section34CompactVertexBallImage src f₁) fblBd' s =
        section34CompactTraceCount (section34CompactVertexBallImage src f₁) fblBd s ∧
      section34CompactCrossingCount (section34CompactSplitDiskImage srcBd f₁) fblBd' s + 2 =
        section34CompactCrossingCount (section34CompactSplitDiskImage srcBd f₁) fblBd s := by
  let _ := hcar
  classical
  obtain ⟨w, v, e, B, B', Bb, Dj, Jd, O, k, hB, hBf, hBw, hBbe, hBsplit,
    hB', hB'e, hBB', hD, hDS, hJ, hclean, hwv, hewv, hwi, hvi, hei, hinter, hY,
    hDball, hDF, hEfront, hO, hDO, hOV, hOT, hOf, hOrim, hOE, hOH, hforeign,
    hDk, hkO, hk, hki, hSf, hVu, hT, hEz⟩ :=
    exists_section34CompactBigonChart hcut hgraph hinv s hop
  obtain ⟨-, -, -, -, -, -, -, hfinite, -⟩ := id hinv
  obtain ⟨-, hf₁, -, -, hmarkers, -⟩ := id hgraph
  have hDSg : Dj ⊆ frontier (⋃ z, section34CompactVertexBallImage src f₁ z) :=
    fun x hx => (hDS hx).2
  have hDB := compactBigon_inter_faceBall_boundary hinv hB hBf hB' hB'e hBB' hD
    hDSg hJ (hclean s)
  have hDB' := compactBigon_inter_splitDisk_boundary hcut hgraph
    hBsplit hB' hB'e hD hDS hJ
  have hEs : ∀ x ∈ section34CompactSplitDiskImage srcBd f₁ e ∩ k.source,
      x ∈ frontier (⋃ z, section34CompactVertexBallImage src f₁ z) :=
    fun x hx => (hSf x hx.2).mpr (hEz x hx.2 hx.1)
  obtain ⟨Q, A, C, α, β, p, q, hQ, hDQ, -, hα, hβ, hαc, hβc,
    hpq, hAC, hp, hq, hcp, hcq, hBb, hlocal⟩ :=
    exists_compactBigonCrosscutNeighborhood hcut hgraph hinv s hB hB' hD
      hDB hDB' hBB' hDSg k hk hki hDk hSf hEs isOpen_univ (subset_univ _)
  let S := frontier (⋃ z, section34CompactVertexBallImage src f₁ z)
  let T := section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s
  let E := ⋃ e', section34CompactSplitDiskImage srcBd f₁ e'
  have hQtarget : Q ×ˢ {(0 : ℝ)} ⊆ k.target := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    rcases ht with rfl
    exact (hlocal z hz).1
  have hEmem : ∀ x ∈ k.source,
      x ∈ E ↔ x ∈ section34CompactSplitDiskImage srcBd f₁ e := by
    intro x hx
    constructor
    · intro hxE
      obtain ⟨e', hxe'⟩ := mem_iUnion.mp hxE
      have he' : e' = e := by
        by_contra hne
        exact disjoint_left.mp (hOE e' hne) (hkO hx)
          ((hcut.isPLCellOn_splitDiskImage hf₁ e').boundary_subset hxe')
      exact he' ▸ hxe'
    · exact fun hxe => mem_iUnion.mpr ⟨e, hxe⟩
  have hPmodel : ∀ z ∈ Q, k.symm (z, 0) ∈ fblBd s ↔ z ∈ A := by
    intro z hz
    have hzt := (hlocal z hz).1
    have hsz : k.symm (z, 0) ∈ S :=
      (hSf _ (k.map_target hzt)).mpr (by rw [k.right_inv hzt])
    exact (show k.symm (z, 0) ∈ fblBd s ↔ k.symm (z, 0) ∈ fblBd s ∩ S from
      ⟨fun hx => ⟨hx, hsz⟩, fun hx => hx.1⟩).trans (hlocal z hz).2.1
  have hEmodel : ∀ z ∈ Q, k.symm (z, 0) ∈ E ↔ z ∈ C := by
    intro z hz
    exact (hEmem _ (k.map_target (hlocal z hz).1)).trans (hlocal z hz).2.2
  have hEflat : ∀ z ∈ k.target, k.symm z ∈ E → z.2 = 0 := by
    intro z hz hzE
    have hflat := hEz _ (k.map_target hz) ((hEmem _ (k.map_target hz)).mp hzE)
    rwa [k.right_inv hz] at hflat
  obtain ⟨L, Φ, hL, hLk, hΦ, hfix, -, hΦT, hdelete, hdrop,
    G, hG, hG0, hG1, -, -, hGT⟩ :=
    exists_chart_bigon_removal k hk hki hQ hQtarget hαc hβc hAC hpq hp hq hcp hcq
      (S := S) (Y := T) hSf hT hPmodel hEmodel hEflat (hfinite s)
  exact exists_compactBigonSlide_of_model_move hinv
    (fun z => (hmarkers z).trans interior_subset) s hwi hvi hOV hOT
    hOH hOf hOrim hforeign Φ hΦ hL (hLk.trans hkO) hfix hΦT
    G hG hG0 hG1 hGT hdelete hdrop

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBigonSlide.lean ======
