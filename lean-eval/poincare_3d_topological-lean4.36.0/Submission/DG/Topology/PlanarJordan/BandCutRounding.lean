-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/DisjointUnion.lean, DifferentialGeometry/Topology/PlanarJordan/BandCut.lean, DifferentialGeometry/Topology/PlanarJordan/BandCutCorners.lean, DifferentialGeometry/Topology/Manifold/EmbeddedHypersurface/LocalDefining.lean, DifferentialGeometry/Topology/PlanarJordan/BandCutRounding.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Homeomorph.Lemmas
import Submission.DG.External.Schoenflies.JordanClosed
import Submission.DG.Topology.PlanarJordan.LocalSides
import Submission.DG.Topology.PlanarJordan.BandCollar
import Submission.DG.Topology.PlanarJordan.Regions
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Submission.DG.Topology.Manifold.RegularLevel.Coordinates
import Submission.DG.Topology.Manifold.ModelWithCorners
import Submission.DG.Topology.Manifold.LocalDiffeomorphImmersion
import Submission.DG.Topology.Manifold.SmoothEmbeddingComposition
import Submission.DG.External.Schoenflies.GeneralCrosscut
import Submission.DG.Topology.Manifold.AddCircle
import Submission.DG.Topology.PlanarJordan.RegularCurve
import Submission.DG.Topology.Manifold.SectorRoundingFrontier
import Submission.DG.Topology.Manifold.AmbientCornerRounding

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/DisjointUnion.lean ======
section


open Set
open scoped ContDiff

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω}

noncomputable def disjointUnion (e f : PartialDiffeomorph I J M N n)
    (hs : Disjoint e.source f.source) (ht : Disjoint e.target f.target) :
    PartialDiffeomorph I J M N n := by
  classical
  refine { e.toOpenPartialHomeomorph.disjointUnion f.toOpenPartialHomeomorph hs ht with
    contMDiffOn_toFun := ?_, contMDiffOn_invFun := ?_ }
  · apply ContMDiffOn.union_of_isOpen ?_ ?_ e.open_source f.open_source
    · exact e.contMDiffOn.congr (fun x hx => ite_eq_left hx)
    · exact f.contMDiffOn.congr (fun x hx =>
        ite_eq_right (fun he => disjoint_left.mp hs he hx))
  · apply ContMDiffOn.union_of_isOpen ?_ ?_ e.open_target f.open_target
    · exact e.symm.contMDiffOn.congr (fun x hx => ite_eq_left hx)
    · exact f.symm.contMDiffOn.congr (fun x hx =>
        ite_eq_right (fun he => disjoint_left.mp ht he hx))

@[simp] theorem disjointUnion_source (e f : PartialDiffeomorph I J M N n)
    (hs : Disjoint e.source f.source) (ht : Disjoint e.target f.target) :
    (e.disjointUnion f hs ht).source = e.source ∪ f.source := rfl

@[simp] theorem disjointUnion_target (e f : PartialDiffeomorph I J M N n)
    (hs : Disjoint e.source f.source) (ht : Disjoint e.target f.target) :
    (e.disjointUnion f hs ht).target = e.target ∪ f.target := rfl

theorem disjointUnion_apply_of_mem_left (e f : PartialDiffeomorph I J M N n)
    (hs : Disjoint e.source f.source) (ht : Disjoint e.target f.target)
    {x : M} (hx : x ∈ e.source) : e.disjointUnion f hs ht x = e x := by
  classical
  exact ite_eq_left hx

theorem disjointUnion_apply_of_mem_right (e f : PartialDiffeomorph I J M N n)
    (hs : Disjoint e.source f.source) (ht : Disjoint e.target f.target)
    {x : M} (hx : x ∈ f.source) : e.disjointUnion f hs ht x = f x := by
  classical
  exact ite_eq_right (fun he => disjoint_left.mp hs he hx)

theorem disjointUnion_symm_apply_of_mem_left (e f : PartialDiffeomorph I J M N n)
    (hs : Disjoint e.source f.source) (ht : Disjoint e.target f.target)
    {x : N} (hx : x ∈ e.target) : (e.disjointUnion f hs ht).symm x = e.symm x := by
  classical
  exact ite_eq_left hx

theorem disjointUnion_symm_apply_of_mem_right (e f : PartialDiffeomorph I J M N n)
    (hs : Disjoint e.source f.source) (ht : Disjoint e.target f.target)
    {x : N} (hx : x ∈ f.target) : (e.disjointUnion f hs ht).symm x = f.symm x := by
  classical
  exact ite_eq_right (fun he => disjoint_left.mp ht he hx)

end PartialDiffeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/DisjointUnion.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/BandCut.lean ======
section


open Set Bornology

namespace DifferentialGeometry.Topology.PlanarJordan

private theorem exists_component_cover_sdiff_homeomorph_segment
    (F : Schoenflies.Plane ≃ₜ Schoenflies.Plane)
    {a b : Schoenflies.Plane} (hab : a ≠ b) {D : Set Schoenflies.Plane}
    (hD : IsOpen D) (hconn : IsPreconnected D)
    (ha : F a ∉ D) (hb : F b ∉ D)
    (hseg : F '' (segment ℝ a b \ {a, b}) ⊆ D) :
    ∃ x ∈ D \ F '' segment ℝ a b, ∃ y ∈ D \ F '' segment ℝ a b,
      ∀ z ∈ D \ F '' segment ℝ a b,
        z ∈ connectedComponentIn (D \ F '' segment ℝ a b) x ∨
          z ∈ connectedComponentIn (D \ F '' segment ℝ a b) y := by
  let U := F ⁻¹' D
  have hU : IsOpen U := hD.preimage F.continuous
  have hUconn : IsPreconnected U := F.isPreconnected_preimage.mpr hconn
  have hsegU : segment ℝ a b \ {a, b} ⊆ U := fun z hz => hseg ⟨z, hz, rfl⟩
  obtain ⟨x, hx, y, hy, hcover⟩ :=
    Schoenflies.segment_crosscut_at_most_two hab hU hUconn ha hb hsegU
  have himage : F '' (U \ segment ℝ a b) = D \ F '' segment ℝ a b := by
    rw [image_sdiff F.injective, F.image_preimage]
  have hcomp {z : Schoenflies.Plane} (hz : z ∈ U \ segment ℝ a b) :
      F '' connectedComponentIn (U \ segment ℝ a b) z =
        connectedComponentIn (D \ F '' segment ℝ a b) (F z) := by
    rw [F.image_connectedComponentIn hz, himage]
  refine ⟨F x, himage ▸ mem_image_of_mem F hx, F y, himage ▸ mem_image_of_mem F hy, ?_⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := himage.symm ▸ hz
  rcases hcover w hw with hm | hm
  · exact Or.inl (hcomp hx ▸ mem_image_of_mem F hm)
  · exact Or.inr (hcomp hy ▸ mem_image_of_mem F hm)

private theorem exterior_inter_nonempty {C D : Set Schoenflies.Plane}
    (hC : Schoenflies.IsSeparating C) (hD : Schoenflies.IsSeparating D) :
    (Schoenflies.outside C ∩ Schoenflies.outside D).Nonempty := by
  by_contra h
  have hdisj : Disjoint (Schoenflies.outside C) (Schoenflies.outside D) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
  have hsub : Schoenflies.outside C ⊆ Schoenflies.inside D ∪ D := by
    intro z hz
    by_cases hzD : z ∈ D
    · exact Or.inr hzD
    · have hz' : z ∈ Schoenflies.inside D ∪ Schoenflies.outside D := by
        rw [Schoenflies.inside_union_outside]
        exact hzD
      exact Or.inl (hz'.resolve_right (fun ho => Set.disjoint_left.mp hdisj hz ho))
  exact hC.not_isBounded_outside
    ((hD.isBounded_inside.union hD.isJordanCurve.isCompact.isBounded).subset hsub)

private theorem isArcBetween_image_homeomorph_segment
    (F : Schoenflies.Plane ≃ₜ Schoenflies.Plane)
    {a b : Schoenflies.Plane} (hab : a ≠ b) :
    Schoenflies.IsArcBetween (F '' segment ℝ a b) (F a) (F b) := by
  obtain ⟨f, hfc, hfi, himage, hleft, hright⟩ := Schoenflies.isArcBetween_segment hab
  refine ⟨F ∘ f, F.continuous.comp_continuousOn hfc,
    fun x hx y hy hxy => hfi hx hy (F.injective hxy), ?_, congrArg F hleft, congrArg F hright⟩
  rw [image_comp, himage]

theorem exists_cut_regions_of_homeomorph_segment
    {C : Set Schoenflies.Plane} (hC : Schoenflies.IsJordanCurve C)
    (F : Schoenflies.Plane ≃ₜ Schoenflies.Plane)
    {a b : Schoenflies.Plane} (hab : a ≠ b) (ha : F a ∈ C) (hb : F b ∈ C)
    (havoid : F '' (segment ℝ a b \ {a, b}) ⊆ Cᶜ) :
    ∃ A₀ A₁ : Set Schoenflies.Plane, Schoenflies.IsCutPair C (F a) (F b) A₀ A₁ ∧
      Schoenflies.IsJordanCurve (A₀ ∪ F '' segment ℝ a b) ∧
      Schoenflies.IsJordanCurve (A₁ ∪ F '' segment ℝ a b) ∧
      ∃ Ω V₀ V₁ : Set Schoenflies.Plane,
        F '' (segment ℝ a b \ {a, b}) ⊆ Ω ∧
        Ω \ F '' segment ℝ a b = V₀ ∪ V₁ ∧ Disjoint V₀ V₁ ∧
        V₀.Nonempty ∧ V₁.Nonempty ∧
        (∀ z ∈ V₀, connectedComponentIn (Ω \ F '' segment ℝ a b) z = V₀) ∧
        (∀ z ∈ V₁, connectedComponentIn (Ω \ F '' segment ℝ a b) z = V₁) ∧
        closure V₀ ∩ C = A₀ ∧ closure V₁ ∩ C = A₁ ∧
        ((Ω = Schoenflies.inside C ∧
          V₀ = Schoenflies.inside (A₀ ∪ F '' segment ℝ a b) ∧
          V₁ = Schoenflies.inside (A₁ ∪ F '' segment ℝ a b)) ∨
         (Ω = Schoenflies.outside C ∧
          V₀ = Schoenflies.outside (A₀ ∪ F '' segment ℝ a b) ∧
          V₁ = Schoenflies.inside (A₁ ∪ F '' segment ℝ a b) ∧
          Schoenflies.inside C ⊆ Schoenflies.inside (A₀ ∪ F '' segment ℝ a b)) ∨
         (Ω = Schoenflies.outside C ∧
          V₀ = Schoenflies.inside (A₀ ∪ F '' segment ℝ a b) ∧
          V₁ = Schoenflies.outside (A₁ ∪ F '' segment ℝ a b) ∧
          Schoenflies.inside C ⊆ Schoenflies.inside (A₁ ∪ F '' segment ℝ a b))) := by
  let P := F '' segment ℝ a b
  have hP := isArcBetween_image_homeomorph_segment F hab
  have hPdiff : F '' (segment ℝ a b \ {a, b}) = P \ {F a, F b} := by
    rw [image_sdiff F.injective, image_pair]
  have hmeet : P ∩ C = {F a, F b} := by
    apply Subset.antisymm
    · intro z hz
      by_contra hn
      exact havoid (hPdiff.symm ▸ ⟨hz.1, hn⟩) hz.2
    · exact pair_subset ⟨hP.left_mem, ha⟩ ⟨hP.right_mem, hb⟩
  obtain ⟨A₀, A₁, hcut⟩ := Schoenflies.exists_isCutPair hC ha hb (F.injective.ne hab)
  have hJ (A : Set Schoenflies.Plane) (hA : Schoenflies.IsArcBetween A (F a) (F b)) (hAC : A ⊆ C) :
      Schoenflies.IsJordanCurve (A ∪ P) := by
    apply Schoenflies.isJordanCurve_union hA hP
    intro z hzA hzP
    have hm : z ∈ ({F a, F b} : Set Schoenflies.Plane) := hmeet ▸ ⟨hzP, hAC hzA⟩
    exact hm
  have hJ₀ := hJ A₀ hcut.fst hcut.fst_subset
  have hJ₁ := hJ A₁ hcut.snd hcut.snd_subset
  have hCsep := Schoenflies.jordan_curve_theorem hC
  have hJ₀sep := Schoenflies.jordan_curve_theorem hJ₀
  have hJ₁sep := Schoenflies.jordan_curve_theorem hJ₁
  obtain ⟨hconn, hne⟩ := hP.preconnected_diff
  have hdisj : Disjoint (P \ {F a, F b}) C :=
    disjoint_left.mpr (fun z hz hzC => havoid (hPdiff.symm ▸ hz) hzC)
  obtain ⟨Ω, Ω', hΩ, hPΩ⟩ := hCsep.exists_isRegionPair_subset hconn hne hdisj
  have hfar (A : Set Schoenflies.Plane) (hAC : A ⊆ C) : Disjoint Ω' (A ∪ P) := by
    apply disjoint_left.mpr
    intro z hz hzAP
    rcases hzAP with hzA | hzP
    · exact hΩ.right.subset_compl hz (hAC hzA)
    · by_cases hpq : z ∈ ({F a, F b} : Set Schoenflies.Plane)
      · exact hΩ.right.subset_compl hz ((pair_subset ha hb) hpq)
      · exact disjoint_left.mp hΩ.disjoint (hPΩ ⟨hzP, hpq⟩) hz
  obtain ⟨W₀, V₀, hWV₀, hfar₀⟩ := hJ₀sep.exists_isRegionPair_subset
    (hΩ.right.isConnected hCsep).isPreconnected (hΩ.right.isConnected hCsep).nonempty
    (hfar A₀ hcut.fst_subset)
  obtain ⟨W₁, V₁, hWV₁, hfar₁⟩ := hJ₁sep.exists_isRegionPair_subset
    (hΩ.right.isConnected hCsep).isPreconnected (hΩ.right.isConnected hCsep).nonempty
    (hfar A₁ hcut.snd_subset)
  obtain ⟨⟨hV₀sub, hV₀comp⟩, ⟨hV₁sub, hV₁comp⟩, hVne, hclosure₀, hclosure₁⟩ :=
    Schoenflies.crosscut_cells hCsep hJ₀sep hJ₁sep hcut.fst_subset hcut.snd_subset
      (hmeet ▸ pair_subset hcut.fst.left_mem hcut.fst.right_mem)
      (hmeet ▸ pair_subset hcut.snd.left_mem hcut.snd.right_mem) hcut.ne hΩ hWV₀ hfar₀ hWV₁ hfar₁
  have hnonempty₀ := (hWV₀.right.isConnected hJ₀sep).nonempty
  have hnonempty₁ := (hWV₁.right.isConnected hJ₁sep).nonempty
  obtain ⟨v₀, hv₀⟩ := hnonempty₀
  obtain ⟨v₁, hv₁⟩ := hnonempty₁
  have hvcomp : connectedComponentIn (Ω \ P) v₀ ≠ connectedComponentIn (Ω \ P) v₁ := by
    rw [hV₀comp v₀ hv₀, hV₁comp v₁ hv₁]
    exact hVne
  have haΩ : F a ∉ Ω := fun hz => hΩ.left.subset_compl hz ha
  have hbΩ : F b ∉ Ω := fun hz => hΩ.left.subset_compl hz hb
  obtain ⟨x, _, y, _, hcover⟩ := exists_component_cover_sdiff_homeomorph_segment F hab
    (hΩ.left.isOpen hCsep) (hΩ.left.isConnected hCsep).isPreconnected haΩ hbΩ (hPdiff ▸ hPΩ)
  have hcover' :=
    Schoenflies.covered_by_two_components_of_ne hcover (hV₀sub hv₀) (hV₁sub hv₁) hvcomp
  have hcovereq : Ω \ P = V₀ ∪ V₁ := by
    apply Subset.antisymm
    · intro z hz
      have hm := hcover' z hz
      rwa [hV₀comp v₀ hv₀, hV₁comp v₁ hv₁] at hm
    · exact union_subset hV₀sub hV₁sub
  have hVdisj : Disjoint V₀ V₁ := by
    apply disjoint_left.mpr
    intro z hz₀ hz₁
    exact hVne ((hV₀comp z hz₀).symm.trans (hV₁comp z hz₁))
  refine ⟨A₀, A₁, hcut, hJ₀, hJ₁, Ω, V₀, V₁, hPdiff ▸ hPΩ, hcovereq,
    hVdisj, ⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, hV₀comp, hV₁comp, hclosure₀, hclosure₁, ?_⟩
  rcases hΩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hV₀ : V₀ = Schoenflies.inside (A₀ ∪ P) := by
      rcases hWV₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hCsep.not_isBounded_outside (hJ₀sep.isBounded_inside.subset hfar₀)).elim
      · rfl
    have hV₁ : V₁ = Schoenflies.inside (A₁ ∪ P) := by
      rcases hWV₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hCsep.not_isBounded_outside (hJ₁sep.isBounded_inside.subset hfar₁)).elim
      · rfl
    exact Or.inl ⟨rfl, hV₀, hV₁⟩
  · rcases hWV₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hWV₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨z, hz₀, hz₁⟩ := exterior_inter_nonempty hJ₀sep hJ₁sep
      exact (disjoint_left.mp hVdisj hz₀ hz₁).elim
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hfar₀⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, hfar₁⟩)
    · have hbounded : IsBounded ((Schoenflies.inside (A₀ ∪ P) ∪ Schoenflies.inside (A₁ ∪ P)) ∪ P) :=
        (hJ₀sep.isBounded_inside.union hJ₁sep.isBounded_inside).union hP.isArc.isCompact.isBounded
      apply (hCsep.not_isBounded_outside (hbounded.subset ?_)).elim
      intro z hz
      by_cases hzP : z ∈ P
      · exact Or.inr hzP
      · exact Or.inl (hcovereq ▸ ⟨hz, hzP⟩)


theorem exists_cut_regions_of_band
    {C : Set Schoenflies.Plane} (hC : Schoenflies.IsJordanCurve C)
    (B : (ℝ × ℝ) ≃ₜ Schoenflies.Plane)
    (ha : B (-1, 0) ∈ C) (hb : B (1, 0) ∈ C)
    (havoid : B '' (Ioo (-1 : ℝ) 1 ×ˢ {0}) ⊆ Cᶜ) :
    ∃ A₀ A₁ : Set Schoenflies.Plane, Schoenflies.IsCutPair C (B (-1, 0)) (B (1, 0)) A₀ A₁ ∧
      Schoenflies.IsJordanCurve (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
      Schoenflies.IsJordanCurve (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
      ∃ Ω V₀ V₁ : Set Schoenflies.Plane,
        B '' (Ioo (-1 : ℝ) 1 ×ˢ {0}) ⊆ Ω ∧
        Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}) = V₀ ∪ V₁ ∧ Disjoint V₀ V₁ ∧
        V₀.Nonempty ∧ V₁.Nonempty ∧
        (∀ z ∈ V₀, connectedComponentIn (Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) z = V₀) ∧
        (∀ z ∈ V₁, connectedComponentIn (Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) z = V₁) ∧
        closure V₀ ∩ C = A₀ ∧ closure V₁ ∩ C = A₁ ∧
        (∀ r : ℝ, 0 < r → r < 1 → ∃ ε : ℝ, 0 < ε ∧
          B '' (Ioo (-r) r ×ˢ Ioo 0 ε) ⊆ V₀ ∧
          B '' (Ioo (-r) r ×ˢ Ioo (-ε) 0) ⊆ V₁) ∧
        ((Ω = Schoenflies.inside C ∧
          V₀ = Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
          V₁ = Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ∨
         (Ω = Schoenflies.outside C ∧
          V₀ = Schoenflies.outside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
          V₁ = Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
          Schoenflies.inside C ⊆ Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ∨
         (Ω = Schoenflies.outside C ∧
          V₀ = Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
          V₁ = Schoenflies.outside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
          Schoenflies.inside C ⊆ Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})))) := by
  let L : Schoenflies.Plane ≃L[ℝ] (ℝ × ℝ) :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.trans Complex.equivRealProdCLM
  have hLi (z : ℝ × ℝ) : L.symm z = Schoenflies.Plane.mk z.1 z.2 := by
    ext i
    fin_cases i <;> simp [L]
  have hL (x y : ℝ) : L (Schoenflies.Plane.mk x y) = (x, y) := by
    rw [← hLi (x, y), L.apply_symm_apply]
  let a := Schoenflies.Plane.mk (-1) 0
  let b := Schoenflies.Plane.mk 1 0
  have hab : a ≠ b := by
    intro heq
    have hh := congrArg (fun z => z 0) heq
    norm_num [a, b] at hh
  let F := L.toHomeomorph.trans B
  have hFa : F a = B (-1, 0) := by change B (L a) = _; rw [hL]
  have hFb : F b = B (1, 0) := by change B (L b) = _; rw [hL]
  have hseg : L '' segment ℝ a b = Icc (-1 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by
    rw [show L '' segment ℝ a b = segment ℝ (L a) (L b) from
      image_segment ℝ L.toLinearEquiv.toLinearMap.toAffineMap a b, hL, hL, segment_eq_image]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul,
        mul_zero, add_zero, mem_prod, mem_Icc, mem_singleton_iff]
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩
    · rintro ⟨hz, hz0⟩
      refine ⟨(z.1 + 1) / 2, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
      apply Prod.ext
      · change (1 - (z.1 + 1) / 2) * (-1) + (z.1 + 1) / 2 * 1 = z.1
        ring
      · change (1 - (z.1 + 1) / 2) * 0 + (z.1 + 1) / 2 * 0 = z.2
        simpa using (mem_singleton_iff.mp hz0).symm
  have himage : F '' segment ℝ a b = B '' (Icc (-1 : ℝ) 1 ×ˢ {0}) := by
    change (B ∘ L) '' segment ℝ a b = _
    rw [image_comp, hseg]
  have hopen : F '' (segment ℝ a b \ {a, b}) = B '' (Ioo (-1 : ℝ) 1 ×ˢ {0}) := by
    have hdiff : (Icc (-1 : ℝ) 1 ×ˢ ({0} : Set ℝ)) \ {(-1, 0), (1, 0)} =
        Ioo (-1 : ℝ) 1 ×ˢ {0} := by
      ext z
      constructor
      · rintro ⟨⟨hz, hz0⟩, hne⟩
        refine ⟨⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, hz0⟩
        · intro heq
          exact hne (Or.inl (Prod.ext heq.symm hz0))
        · intro heq
          exact hne (Or.inr (Prod.ext heq hz0))
      · rintro ⟨hz, hz0⟩
        refine ⟨⟨⟨hz.1.le, hz.2.le⟩, hz0⟩, ?_⟩
        rintro (heq | heq)
        · exact hz.1.ne' (congrArg Prod.fst heq)
        · exact hz.2.ne (congrArg Prod.fst heq)
    rw [image_sdiff F.injective, image_pair, hFa, hFb, himage,
      ← image_pair, ← image_sdiff B.injective, hdiff]
  have hh := exists_cut_regions_of_homeomorph_segment hC F hab
    (hFa.symm ▸ ha) (hFb.symm ▸ hb) (hopen.symm ▸ havoid)
  rw [hFa, hFb, himage, hopen] at hh
  obtain ⟨A₀, A₁, hcut, hJ₀, hJ₁, Ω, V₀, V₁, hPΩ, hcover, hdisj,
    hn₀, hn₁, hcomp₀, hcomp₁, hcl₀, hcl₁, hcases⟩ := hh
  have hCsep := Schoenflies.jordan_curve_theorem hC
  have hJ₀sep := Schoenflies.jordan_curve_theorem hJ₀
  have hΩ : Schoenflies.IsRegionOf C Ω := by
    rcases hcases with hc | hc | hc
    · exact Or.inl hc.1
    · exact Or.inr hc.1
    · exact Or.inr hc.1
  have hV₀ : Schoenflies.IsRegionOf (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) V₀ := by
    rcases hcases with hc | hc | hc
    · exact Or.inl hc.2.1
    · exact Or.inr hc.2.1
    · exact Or.inl hc.2.1
  obtain ⟨W, hWV⟩ : ∃ W, Schoenflies.IsRegionPair (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) V₀ W := by
    rcases hV₀ with hV₀ | hV₀
    · exact ⟨_, Or.inl ⟨hV₀, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨hV₀, rfl⟩⟩
  have hstrip (r : ℝ) (hr : 0 < r) (hr1 : r < 1) : ∃ ε : ℝ, 0 < ε ∧
      ((B '' (Ioo (-r) r ×ˢ Ioo 0 ε) ⊆ V₀ ∧ B '' (Ioo (-r) r ×ˢ Ioo (-ε) 0) ⊆ V₁) ∨
       (B '' (Ioo (-r) r ×ˢ Ioo 0 ε) ⊆ V₁ ∧ B '' (Ioo (-r) r ×ˢ Ioo (-ε) 0) ⊆ V₀)) := by
    have hcompact : IsCompact (Icc (-r) r ×ˢ ({0} : Set ℝ)) :=
      isCompact_Icc.prod isCompact_singleton
    have hsub : Icc (-r) r ×ˢ ({0} : Set ℝ) ⊆ B ⁻¹' Ω := by
      intro z hz
      exact hPΩ ⟨z, ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩, rfl⟩
    obtain ⟨ε, hε, hεsub⟩ := hcompact.exists_thickening_subset_open
      ((hΩ.isOpen hCsep).preimage B.continuous) hsub
    have htube : B '' (Ioo (-r) r ×ˢ Ioo (-ε) ε) ⊆ Ω := by
      rintro _ ⟨z, hz, rfl⟩
      apply hεsub
      apply Metric.mem_thickening_iff.mpr
      refine ⟨(z.1, 0), ⟨⟨hz.1.1.le, hz.1.2.le⟩, rfl⟩, ?_⟩
      simpa only [Prod.dist_eq, dist_self, dist_zero_right, Real.norm_eq_abs,
        max_eq_right (abs_nonneg z.2)]
        using abs_lt.mpr hz.2
    have hcurve : ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-ε) ε,
        B z ∈ A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}) ↔ z.2 = 0 := by
      intro z hz
      constructor
      · rintro (hA | ⟨w, hw, heq⟩)
        · exact (hΩ.subset_compl (htube ⟨z, hz, rfl⟩) (hcut.fst_subset hA)).elim
        · have hzw := B.injective heq
          exact hzw ▸ hw.2
      · intro hz0
        exact Or.inr ⟨z, ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz0⟩, rfl⟩
    have hother {S : Set (ℝ × ℝ)}
        (hS : S ⊆ Ioo (-r) r ×ˢ Ioo (-ε) ε)
        (hne : ∀ z ∈ S, z.2 ≠ 0) (hW : B '' S ⊆ W) : B '' S ⊆ V₁ := by
      rintro _ ⟨z, hz, rfl⟩
      have hP : B z ∉ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}) := by
        rintro ⟨w, hw, heq⟩
        exact hne z hz (B.injective heq ▸ hw.2)
      have hm : B z ∈ V₀ ∪ V₁ := hcover ▸ ⟨htube ⟨z, hS hz, rfl⟩, hP⟩
      exact hm.resolve_left (fun hv => disjoint_left.mp hWV.disjoint hv (hW ⟨z, hz, rfl⟩))
    have hpossub : Ioo (-r) r ×ˢ Ioo (0 : ℝ) ε ⊆ Ioo (-r) r ×ˢ Ioo (-ε) ε :=
      fun z hz => ⟨hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
    have hnegsub : Ioo (-r) r ×ˢ Ioo (-ε) (0 : ℝ) ⊆ Ioo (-r) r ×ˢ Ioo (-ε) ε :=
      fun z hz => ⟨hz.1, ⟨hz.2.1, by linarith [hz.2.2]⟩⟩
    obtain hs | hs := flowBox_halves_in_opposite_regions
      (hWV.left.isOpen hJ₀sep) (hWV.right.isOpen hJ₀sep) hWV.disjoint hWV.union_eq
      (hWV.left.frontier_eq hJ₀sep) (hWV.right.frontier_eq hJ₀sep)
      B.toOpenPartialHomeomorph (by linarith) hε (by simp) hcurve
    · exact ⟨ε, hε, Or.inl ⟨hs.1, hother hnegsub (fun z hz => hz.2.2.ne) hs.2⟩⟩
    · exact ⟨ε, hε, Or.inr ⟨hother hpossub (fun z hz => hz.2.1.ne') hs.1, hs.2⟩⟩
  obtain ⟨ε₀, hε₀, hs₀⟩ := hstrip (1 / 2) (by norm_num) (by norm_num)
  have horient (U V : Set Schoenflies.Plane) (hUV : Disjoint U V)
      (hseed : B '' (Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioo 0 ε₀) ⊆ U)
      (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε)
      (hwrong : B '' (Ioo (-r) r ×ˢ Ioo 0 ε) ⊆ V) : False := by
    let z : ℝ × ℝ := (0, min ε₀ ε / 2)
    have hy : 0 < z.2 := half_pos (lt_min hε₀ hε)
    have hy₀ : z.2 < ε₀ := by dsimp [z]; have := min_le_left ε₀ ε; linarith
    have hyε : z.2 < ε := by dsimp [z]; have := min_le_right ε₀ ε; linarith
    exact disjoint_left.mp hUV (hseed ⟨z, ⟨⟨by norm_num [z], by norm_num [z]⟩, hy, hy₀⟩, rfl⟩)
      (hwrong ⟨z, ⟨⟨by dsimp [z]; linarith, hr⟩, hy, hyε⟩, rfl⟩)
  rcases hs₀ with hs₀ | hs₀
  · refine ⟨A₀, A₁, hcut, hJ₀, hJ₁, Ω, V₀, V₁, hPΩ, hcover, hdisj,
      hn₀, hn₁, hcomp₀, hcomp₁, hcl₀, hcl₁, ?_, hcases⟩
    intro r hr hr1
    obtain ⟨ε, hε, hs⟩ := hstrip r hr hr1
    rcases hs with hs | hs
    · exact ⟨ε, hε, hs⟩
    · exact (horient V₀ V₁ hdisj hs₀.1 r ε hr hε hs.1).elim
  · refine ⟨A₁, A₀, hcut.symm, hJ₁, hJ₀, Ω, V₁, V₀, hPΩ,
      hcover.trans (union_comm _ _), hdisj.symm, hn₁, hn₀, hcomp₁, hcomp₀, hcl₁, hcl₀, ?_, ?_⟩
    · intro r hr hr1
      obtain ⟨ε, hε, hs⟩ := hstrip r hr hr1
      rcases hs with hs | hs
      · exact (horient V₁ V₀ hdisj.symm hs₀.1 r ε hr hε hs.1).elim
      · exact ⟨ε, hε, hs⟩
    · rcases hcases with hc | hc | hc
      · exact Or.inl ⟨hc.1, hc.2.2, hc.2.1⟩
      · exact Or.inr (Or.inr ⟨hc.1, hc.2.2.1, hc.2.1, hc.2.2.2⟩)
      · exact Or.inr (Or.inl ⟨hc.1, hc.2.2.1, hc.2.1, hc.2.2.2⟩)


theorem exists_cut_regions_of_attached_band
    {C : Set Schoenflies.Plane} (hC : Schoenflies.IsJordanCurve C)
    (B : (ℝ × ℝ) ≃ₜ Schoenflies.Plane)
    {h : ℝ} (hh : 0 < h)
    (hedges : ∀ a ∈ ({-1, 1} : Set ℝ), (fun u => B (a, u)) '' Ioo (-h) h ⊆ C)
    (havoid : B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) h) ⊆ Cᶜ) :
    ∃ A₀ A₁ : Set Schoenflies.Plane, Schoenflies.IsCutPair C (B (-1, 0)) (B (1, 0)) A₀ A₁ ∧
      Schoenflies.IsJordanCurve (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
      Schoenflies.IsJordanCurve (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
      ∃ Ω V₀ V₁ : Set Schoenflies.Plane,
        B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) h) ⊆ Ω ∧
        Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}) = V₀ ∪ V₁ ∧ Disjoint V₀ V₁ ∧
        V₀.Nonempty ∧ V₁.Nonempty ∧
        (∀ z ∈ V₀, connectedComponentIn (Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) z = V₀) ∧
        (∀ z ∈ V₁, connectedComponentIn (Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) z = V₁) ∧
        closure V₀ ∩ C = A₀ ∧ closure V₁ ∩ C = A₁ ∧
        B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo 0 h) ⊆ V₀ ∧
        B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) 0) ⊆ V₁ ∧
        (∀ a ∈ ({-1, 1} : Set ℝ),
          (fun u => B (a, u)) '' Ioo 0 h ⊆ A₀ ∧
          (fun u => B (a, u)) '' Ioo (-h) 0 ⊆ A₁) ∧
        ((Ω = Schoenflies.inside C ∧
          V₀ = Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
          V₁ = Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ∨
         (Ω = Schoenflies.outside C ∧
          V₀ = Schoenflies.outside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
          V₁ = Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
          Schoenflies.inside C ⊆ Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ∨
         (Ω = Schoenflies.outside C ∧
          V₀ = Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
          V₁ = Schoenflies.outside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
          Schoenflies.inside C ⊆ Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})))) := by
  have hzero : (0 : ℝ) ∈ Ioo (-h) h := ⟨neg_neg_of_pos hh, hh⟩
  have ha : B (-1, 0) ∈ C := hedges (-1) (by simp) ⟨0, hzero, rfl⟩
  have hb : B (1, 0) ∈ C := hedges 1 (by simp) ⟨0, hzero, rfl⟩
  have hcore : B '' (Ioo (-1 : ℝ) 1 ×ˢ {0}) ⊆ Cᶜ := by
    apply Subset.trans _ havoid
    exact image_mono (prod_mono Subset.rfl (singleton_subset_iff.mpr hzero))
  obtain ⟨A₀, A₁, hcut, hJ₀, hJ₁, Ω, V₀, V₁, hPΩ, hcover, hdisj,
    hn₀, hn₁, hcomp₀, hcomp₁, hcl₀, hcl₁, hsigned, hcases⟩ :=
      exists_cut_regions_of_band hC B ha hb hcore
  have hΩ : Schoenflies.IsRegionOf C Ω := by
    rcases hcases with hc | hc | hc
    · exact Or.inl hc.1
    · exact Or.inr hc.1
    · exact Or.inr hc.1
  have hSconn : IsPreconnected (B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) h)) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image B B.continuous.continuousOn
  have hzeroΩ : B (0, 0) ∈ Ω := hPΩ ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, rfl⟩, rfl⟩
  have hSΩ : B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) h) ⊆ Ω := by
    rw [← hΩ.connectedComponentIn_eq (Schoenflies.jordan_curve_theorem hC) hzeroΩ]
    exact hSconn.subset_connectedComponentIn
      ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, hzero⟩, rfl⟩ havoid
  obtain ⟨ε, hε, hpos, hneg⟩ := hsigned (1 / 2) (by norm_num) (by norm_num)
  let u := min h ε / 2
  have hu : 0 < u := half_pos (lt_min hh hε)
  have huh : u < h := by dsimp [u]; have := min_le_left h ε; linarith
  have huε : u < ε := by dsimp [u]; have := min_le_right h ε; linarith
  have hposseed : B (0, u) ∈ V₀ := hpos ⟨(0, u), ⟨⟨by norm_num, by norm_num⟩, hu, huε⟩, rfl⟩
  have hnegseed : B (0, -u) ∈ V₁ := hneg ⟨(0, -u),
    ⟨⟨by norm_num, by norm_num⟩, by linarith, neg_neg_of_pos hu⟩, rfl⟩
  have hhalf (J : Set ℝ) (hJ : IsPreconnected J) (hJh : J ⊆ Ioo (-h) h) (hJ0 : 0 ∉ J)
      (v : ℝ) (hv : v ∈ J) (V : Set Schoenflies.Plane)
      (hcomp : connectedComponentIn (Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) (B (0, v)) = V) :
      B '' (Ioo (-1 : ℝ) 1 ×ˢ J) ⊆ V := by
    rw [← hcomp]
    apply ((isPreconnected_Ioo.prod hJ).image B
      B.continuous.continuousOn).subset_connectedComponentIn
      ⟨(0, v), ⟨⟨by norm_num, by norm_num⟩, hv⟩, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hSΩ ⟨z, ⟨hz.1, hJh hz.2⟩, rfl⟩, ?_⟩
    rintro ⟨w, hw, heq⟩
    have hzero' : z.2 = 0 := B.injective heq ▸ hw.2
    exact hJ0 (hzero' ▸ hz.2)
  have hupper : B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo 0 h) ⊆ V₀ := by
    apply hhalf _ isPreconnected_Ioo
      (fun v hv => ⟨by linarith [hv.1], hv.2⟩) (by simp) u ⟨hu, huh⟩ V₀ (hcomp₀ _ hposseed)
  have hlower : B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) 0) ⊆ V₁ := by
    apply hhalf _ isPreconnected_Ioo
      (fun v hv => ⟨hv.1, by linarith [hv.2]⟩) (by simp) (-u) ⟨by linarith, neg_neg_of_pos hu⟩ V₁
      (hcomp₁ _ hnegseed)
  refine ⟨A₀, A₁, hcut, hJ₀, hJ₁, Ω, V₀, V₁, hSΩ, hcover, hdisj,
    hn₀, hn₁, hcomp₀, hcomp₁, hcl₀, hcl₁, hupper, hlower, ?_, hcases⟩
  have hedgearc (J : Set ℝ) (hJh : J ⊆ Ioo (-h) h) (V A : Set Schoenflies.Plane)
      (hsub : B '' (Ioo (-1 : ℝ) 1 ×ˢ J) ⊆ V) (hcl : closure V ∩ C = A)
      (a : ℝ) (ha : a ∈ ({-1, 1} : Set ℝ)) : (fun u => B (a, u)) '' J ⊆ A := by
    rintro _ ⟨v, hv, rfl⟩
    rw [← hcl]
    refine ⟨closure_mono hsub ?_, hedges a ha ⟨v, hJh hv, rfl⟩⟩
    rw [← B.image_closure, closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    refine ⟨(a, v), ⟨?_, subset_closure hv⟩, rfl⟩
    rcases mem_insert_iff.mp ha with rfl | ha
    · norm_num
    · obtain rfl := mem_singleton_iff.mp ha
      norm_num
  intro a ha
  exact ⟨hedgearc (Ioo 0 h) (fun v hv => ⟨by linarith [hv.1], hv.2⟩) V₀ A₀ hupper hcl₀ a ha,
    hedgearc (Ioo (-h) 0) (fun v hv => ⟨hv.1, by linarith [hv.2]⟩) V₁ A₁ hlower hcl₁ a ha⟩

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/BandCut.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/BandCutCorners.lean ======
section


open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.PlanarJordan

private theorem region_mem_iff_of_inside_mem_iff
    {C Ω : Set Schoenflies.Plane} (hΩ : Schoenflies.IsRegionOf C Ω)
    {x y : Schoenflies.Plane} (hx : x ∈ Ω) (hy : y ∉ C) :
    (y ∈ Ω ↔ (y ∈ Schoenflies.inside C ↔ x ∈ Schoenflies.inside C)) := by
  rcases hΩ with rfl | rfl
  · simp only [hx, iff_true]
  · have hxnot : x ∉ Schoenflies.inside C := fun h =>
      disjoint_left.mp Schoenflies.disjoint_inside_outside h hx
    simp only [hxnot, iff_false]
    constructor
    · exact fun hy' hi => disjoint_left.mp Schoenflies.disjoint_inside_outside hi hy'
    · intro hi
      have hc : y ∈ Schoenflies.inside C ∪ Schoenflies.outside C := by
        rw [Schoenflies.inside_union_outside]
        exact hy
      exact hc.resolve_left hi

theorem exists_band_region_collars
    {γ : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (hγ : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane) {h k : ℝ} (hk : 0 < k) (hkh : k < h)
    (hedges : ∀ a ∈ ({-1, 1} : Set ℝ), (fun u => B (a, u)) '' Ioo (-h) h ⊆ range γ)
    {Ω : Set Schoenflies.Plane} (hΩ : Schoenflies.IsRegionOf (range γ) Ω)
    (hband : B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) h) ⊆ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ a ∈ ({-1, 1} : Set ℝ),
      ∀ z ∈ Ioo (a - ε) (a + ε) ×ˢ Ioo (-k) k,
        B z ∈ Ω ↔ a * z.1 < 1 := by
  obtain ⟨ε, hε, hεlt, hc₀, hc₁, hs⟩ := exists_band_attaching_collars hγ B hk hkh
    (hedges (-1) (by simp)) (hedges 1 (by simp)) (fun z hz => hΩ.subset_compl (hband ⟨z, hz, rfl⟩))
  let p : ℝ × ℝ := (-1 + ε / 2, 0)
  have hpR : p ∈ Ioo (-1 - ε) (-1 + ε) ×ˢ Ioo (-k) k := by
    exact ⟨⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩, neg_neg_of_pos hk, hk⟩
  have hpΩ : B p ∈ Ω := hband ⟨p, ⟨⟨by dsimp [p]; linarith,
    by dsimp [p]; linarith⟩, by dsimp [p]; linarith, by dsimp [p]; linarith⟩, rfl⟩
  have hpt : -1 < p.1 := by dsimp [p]; linarith
  refine ⟨ε, hε, hεlt, ?_⟩
  intro a ha z hz
  have hza : B z ∈ range γ ↔ z.1 = a := by
    rcases mem_insert_iff.mp ha with rfl | ha
    · exact hc₀ z hz
    · obtain rfl := mem_singleton_iff.mp ha
      exact hc₁ z hz
  by_cases hzc : B z ∈ range γ
  · have hnΩ : B z ∉ Ω := fun h => hΩ.subset_compl h hzc
    have heq := hza.mp hzc
    rcases mem_insert_iff.mp ha with rfl | ha
    · simp [hnΩ, heq]
    · obtain rfl := mem_singleton_iff.mp ha
      simp [hnΩ, heq]
  rw [region_mem_iff_of_inside_mem_iff hΩ hpΩ hzc]
  rcases hs with hs | hs
  · have hpI : B p ∈ Schoenflies.inside (range γ) := (hs.1 p hpR).mpr hpt
    simp only [hpI, iff_true]
    rcases mem_insert_iff.mp ha with rfl | ha
    · rw [hs.1 z hz]
      simp only [neg_one_mul]
      constructor <;> intro hx <;> linarith
    · obtain rfl := mem_singleton_iff.mp ha
      simpa using hs.2 z hz
  · have hpI : B p ∉ Schoenflies.inside (range γ) := fun hp =>
      (not_lt_of_ge hpt.le) ((hs.1 p hpR).mp hp)
    simp only [hpI, iff_false]
    have hne : z.1 ≠ a := fun he => hzc (hza.mpr he)
    rcases mem_insert_iff.mp ha with rfl | ha
    · rw [hs.1 z hz]
      simp only [not_lt, neg_one_mul]
      constructor <;> intro hx <;> rcases hne.lt_or_gt with hlt | hgt <;> linarith
    · obtain rfl := mem_singleton_iff.mp ha
      rw [hs.2 z hz]
      simp only [not_lt, one_mul]
      exact ⟨fun hx => lt_of_le_of_ne hx hne, fun hx => hx.le⟩

private theorem mem_cut_regions_iff
    (B : (ℝ × ℝ) ≃ₜ Schoenflies.Plane) {h k ε a : ℝ} (ha : a ∈ ({-1, 1} : Set ℝ))
    (hε : ε < 1) (hkh : k < h)
    {Ω V₀ V₁ : Set Schoenflies.Plane}
    (hcover : Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}) = V₀ ∪ V₁)
    (hdisj : Disjoint V₀ V₁)
    (hupper : B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo 0 h) ⊆ V₀)
    (hlower : B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) 0) ⊆ V₁)
    (hΩ : ∀ z ∈ Ioo (a - ε) (a + ε) ×ˢ Ioo (-k) k, B z ∈ Ω ↔ a * z.1 < 1) :
    ∀ z ∈ Ioo (a - ε) (a + ε) ×ˢ Ioo (-k) k,
      (B z ∈ V₀ ↔ a * z.1 < 1 ∧ 0 < z.2) ∧
      (B z ∈ V₁ ↔ a * z.1 < 1 ∧ z.2 < 0) := by
  intro z hz
  have hmid : a * z.1 < 1 → z.1 ∈ Ioo (-1 : ℝ) 1 := by
    intro hx
    rcases mem_insert_iff.mp ha with rfl | ha
    · simp only [neg_one_mul] at hx
      exact ⟨by linarith, by linarith [hz.1.2]⟩
    · obtain rfl := mem_singleton_iff.mp ha
      simp only [one_mul] at hx
      exact ⟨by linarith [hz.1.1], hx⟩
  have hdata (i : Set Schoenflies.Plane) (hi : i ⊆ V₀ ∪ V₁) (hzi : B z ∈ i) :
      a * z.1 < 1 ∧ z.2 ≠ 0 := by
    have hm : B z ∈ Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}) := hcover.symm ▸ hi hzi
    have hax := (hΩ z hz).mp hm.1
    refine ⟨hax, ?_⟩
    intro heq
    exact hm.2 ⟨z, ⟨⟨(hmid hax).1.le, (hmid hax).2.le⟩, heq⟩, rfl⟩
  constructor
  · constructor
    · intro hzi
      obtain ⟨hax, hy⟩ := hdata V₀ subset_union_left hzi
      refine ⟨hax, ?_⟩
      rcases hy.lt_or_gt with hn | hp
      · exact (disjoint_left.mp hdisj hzi (hlower ⟨z,
          ⟨hmid hax, by linarith [hz.2.1], hn⟩, rfl⟩)).elim
      · exact hp
    · rintro ⟨hax, hy⟩
      exact hupper ⟨z, ⟨hmid hax, hy, by linarith [hz.2.2]⟩, rfl⟩
  · constructor
    · intro hzi
      obtain ⟨hax, hy⟩ := hdata V₁ subset_union_right hzi
      refine ⟨hax, ?_⟩
      rcases hy.lt_or_gt with hn | hp
      · exact hn
      · exact (disjoint_left.mp hdisj (hupper ⟨z,
          ⟨hmid hax, hp, by linarith [hz.2.2]⟩, rfl⟩) hzi).elim
    · rintro ⟨hax, hy⟩
      exact hlower ⟨z, ⟨hmid hax, by linarith [hz.2.1], hy⟩, rfl⟩

private theorem cut_quadrant_closure {a b : ℝ}
    (ha : a ∈ ({-1, 1} : Set ℝ)) (hb : b ∈ ({-1, 1} : Set ℝ)) :
    closure {z : ℝ × ℝ | a * z.1 < 1 ∧ 0 < b * z.2} =
      {z : ℝ × ℝ | a * z.1 ≤ 1 ∧ 0 ≤ b * z.2} ∧
    interior {z : ℝ × ℝ | a * z.1 ≤ 1 ∧ 0 ≤ b * z.2} =
      {z : ℝ × ℝ | a * z.1 < 1 ∧ 0 < b * z.2} := by
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [neg_one_mul, one_mul, neg_pos, neg_nonneg]
  · have hlt (x : ℝ) : -x < 1 ↔ -1 < x := by constructor <;> intro h <;> linarith
    have hle (x : ℝ) : -x ≤ 1 ↔ -1 ≤ x := by constructor <;> intro h <;> linarith
    simp only [hlt, hle]
    change closure (Ioi (-1 : ℝ) ×ˢ Iio (0 : ℝ)) = Ici (-1) ×ˢ Iic 0 ∧
      interior (Ici (-1 : ℝ) ×ˢ Iic (0 : ℝ)) = Ioi (-1) ×ˢ Iio 0
    simp only [closure_prod_eq, interior_prod_eq, closure_Ioi, closure_Iio, interior_Ici, interior_Iic, and_self]
  · have hlt (x : ℝ) : -x < 1 ↔ -1 < x := by constructor <;> intro h <;> linarith
    have hle (x : ℝ) : -x ≤ 1 ↔ -1 ≤ x := by constructor <;> intro h <;> linarith
    simp only [hlt, hle]
    change closure (Ioi (-1 : ℝ) ×ˢ Ioi (0 : ℝ)) = Ici (-1) ×ˢ Ici 0 ∧
      interior (Ici (-1 : ℝ) ×ˢ Ici (0 : ℝ)) = Ioi (-1) ×ˢ Ioi 0
    simp only [closure_prod_eq, interior_prod_eq, closure_Ioi, interior_Ici, and_self]
  · change closure (Iio (1 : ℝ) ×ˢ Iio (0 : ℝ)) = Iic 1 ×ˢ Iic 0 ∧
      interior (Iic (1 : ℝ) ×ˢ Iic (0 : ℝ)) = Iio 1 ×ˢ Iio 0
    simp only [closure_prod_eq, interior_prod_eq, closure_Iio, interior_Iic, and_self]
  · change closure (Iio (1 : ℝ) ×ˢ Ioi (0 : ℝ)) = Iic 1 ×ˢ Ici 0 ∧
      interior (Iic (1 : ℝ) ×ˢ Ici (0 : ℝ)) = Iio 1 ×ˢ Ioi 0
    simp only [closure_prod_eq, interior_prod_eq, closure_Ioi, closure_Iio, interior_Ici, interior_Iic, and_self]

private theorem corner_closure_equations
    (B : (ℝ × ℝ) ≃ₜ Schoenflies.Plane) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {V : Set Schoenflies.Plane} {a b : ℝ}
    (ha : a ∈ ({-1, 1} : Set ℝ)) (hb : b ∈ ({-1, 1} : Set ℝ))
    (hV : ∀ z ∈ U, B z ∈ V ↔ a * z.1 < 1 ∧ 0 < b * z.2) :
    ∀ z ∈ U,
      (B z ∈ closure V ↔ a * z.1 ≤ 1 ∧ 0 ≤ b * z.2) ∧
      (B z ∈ (closure V)ᶜ ↔ 1 < a * z.1 ∨ b * z.2 < 0) ∧
      (B z ∈ closure ((closure V)ᶜ) ↔ 1 ≤ a * z.1 ∨ b * z.2 ≤ 0) := by
  let e := B.toOpenPartialHomeomorph.restrOpen U hU
  have he : e.source = U := by simp [e]
  have hI : e.IsImage {z : ℝ × ℝ | a * z.1 < 1 ∧ 0 < b * z.2} V := by
    intro z hz
    exact hV z (he ▸ hz)
  obtain ⟨hcl, hint⟩ := cut_quadrant_closure ha hb
  have hJ := hI.closure
  rw [hcl] at hJ
  have hK := hJ.compl.closure
  rw [closure_compl, hint] at hK
  intro z hz
  have hze : z ∈ e.source := he.symm ▸ hz
  refine ⟨hJ hze, ?_, ?_⟩
  · change ¬(B z ∈ closure V) ↔ _
    simpa only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] using
      (show B z ∈ (closure V)ᶜ ↔ z ∈ {z : ℝ × ℝ | a * z.1 ≤ 1 ∧ 0 ≤ b * z.2}ᶜ from hJ.compl hze)
  · simpa only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_lt] using
      (show B z ∈ closure ((closure V)ᶜ) ↔ z ∈ {z : ℝ × ℝ | a * z.1 < 1 ∧ 0 < b * z.2}ᶜ from hK hze)

theorem exists_cut_region_corner_charts
    {γ : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (hγ : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane) {h : ℝ} (hh : 0 < h)
    (hedges : ∀ a ∈ ({-1, 1} : Set ℝ), (fun u => B (a, u)) '' Ioo (-h) h ⊆ range γ)
    {Ω V₀ V₁ : Set Schoenflies.Plane} (hΩ : Schoenflies.IsRegionOf (range γ) Ω)
    (hband : B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) h) ⊆ Ω)
    (hcover : Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}) = V₀ ∪ V₁)
    (hdisj : Disjoint V₀ V₁)
    (hupper : B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo 0 h) ⊆ V₀)
    (hlower : B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) 0) ⊆ V₁) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ k : ℝ, 0 < k ∧ k < h ∧
      ∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - ε) (a + ε) ×ˢ Ioo (-k) k,
        (B z ∈ V₀ ↔ a * z.1 < 1 ∧ 0 < z.2) ∧
        (B z ∈ closure V₀ ↔ a * z.1 ≤ 1 ∧ 0 ≤ z.2) ∧
        (B z ∈ (closure V₀)ᶜ ↔ 1 < a * z.1 ∨ z.2 < 0) ∧
        (B z ∈ closure ((closure V₀)ᶜ) ↔ 1 ≤ a * z.1 ∨ z.2 ≤ 0) ∧
        (B z ∈ V₁ ↔ a * z.1 < 1 ∧ z.2 < 0) ∧
        (B z ∈ closure V₁ ↔ a * z.1 ≤ 1 ∧ z.2 ≤ 0) ∧
        (B z ∈ (closure V₁)ᶜ ↔ 1 < a * z.1 ∨ 0 < z.2) ∧
        (B z ∈ closure ((closure V₁)ᶜ) ↔ 1 ≤ a * z.1 ∨ 0 ≤ z.2) := by
  let k := h / 2
  have hk : 0 < k := half_pos hh
  have hkh : k < h := half_lt_self hh
  obtain ⟨ε, hε, hεlt, hcollar⟩ := exists_band_region_collars hγ B hk hkh hedges hΩ hband
  refine ⟨ε, hε, hεlt, k, hk, hkh, ?_⟩
  intro a ha
  have hm := mem_cut_regions_iff B.toHomeomorph ha hεlt hkh hcover hdisj hupper hlower (hcollar a ha)
  have hc₀ := corner_closure_equations B.toHomeomorph (isOpen_Ioo.prod isOpen_Ioo) ha
    (show (1 : ℝ) ∈ ({-1, 1} : Set ℝ) by simp) (fun z hz => by simpa using (hm z hz).1)
  have hc₁ := corner_closure_equations B.toHomeomorph (isOpen_Ioo.prod isOpen_Ioo) ha
    (show (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) by simp) (fun z hz => by simpa using (hm z hz).2)
  intro z hz
  refine ⟨(hm z hz).1, ?_, ?_, ?_, (hm z hz).2, ?_, ?_, ?_⟩
  · simpa using (hc₀ z hz).1
  · simpa using (hc₀ z hz).2.1
  · simpa using (hc₀ z hz).2.2
  · simpa using (hc₁ z hz).1
  · simpa using (hc₁ z hz).2.1
  · simpa using (hc₁ z hz).2.2

theorem exists_cut_regions_with_corner_charts_of_attached_band
    {γ : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (hγ : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    {h : ℝ} (hh : 0 < h)
    (hedges : ∀ a ∈ ({-1, 1} : Set ℝ), (fun u => B (a, u)) '' Ioo (-h) h ⊆ range γ)
    (havoid : B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) h) ⊆ (range γ)ᶜ) :
    ∃ A₀ A₁ : Set Schoenflies.Plane, Schoenflies.IsCutPair (range γ) (B (-1, 0)) (B (1, 0)) A₀ A₁ ∧
      Schoenflies.IsJordanCurve (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
      Schoenflies.IsJordanCurve (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
      ∃ Ω V₀ V₁ : Set Schoenflies.Plane,
        B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) h) ⊆ Ω ∧
        Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}) = V₀ ∪ V₁ ∧ Disjoint V₀ V₁ ∧
        V₀.Nonempty ∧ V₁.Nonempty ∧
        (∀ z ∈ V₀, connectedComponentIn (Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) z = V₀) ∧
        (∀ z ∈ V₁, connectedComponentIn (Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) z = V₁) ∧
        closure V₀ ∩ range γ = A₀ ∧ closure V₁ ∩ range γ = A₁ ∧
        B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo 0 h) ⊆ V₀ ∧
        B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) 0) ⊆ V₁ ∧
        (∀ a ∈ ({-1, 1} : Set ℝ),
          (fun u => B (a, u)) '' Ioo 0 h ⊆ A₀ ∧
          (fun u => B (a, u)) '' Ioo (-h) 0 ⊆ A₁) ∧
        ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ k : ℝ, 0 < k ∧ k < h ∧
          (((Ω = Schoenflies.inside (range γ) ∧
              V₀ = Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
              V₁ = Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ∧
            ∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - ε) (a + ε) ×ˢ Ioo (-k) k,
              (B z ∈ Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ↔
                a * z.1 < 1 ∧ 0 < z.2) ∧
              (B z ∈ closure (Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ↔
                a * z.1 ≤ 1 ∧ 0 ≤ z.2) ∧
              (B z ∈ Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ↔
                a * z.1 < 1 ∧ z.2 < 0) ∧
              (B z ∈ closure (Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ↔
                a * z.1 ≤ 1 ∧ z.2 ≤ 0)) ∨
          (((Ω = Schoenflies.outside (range γ) ∧
              V₀ = Schoenflies.outside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
              V₁ = Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
              Schoenflies.inside (range γ) ⊆
                Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})))) ∧
            ∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - ε) (a + ε) ×ˢ Ioo (-k) k,
              (B z ∈ Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ↔
                1 < a * z.1 ∨ z.2 < 0) ∧
              (B z ∈ closure (Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ↔
                1 ≤ a * z.1 ∨ z.2 ≤ 0) ∧
              (B z ∈ Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ↔
                a * z.1 < 1 ∧ z.2 < 0) ∧
              (B z ∈ closure (Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ↔
                a * z.1 ≤ 1 ∧ z.2 ≤ 0)) ∨
          (((Ω = Schoenflies.outside (range γ) ∧
              V₀ = Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
              V₁ = Schoenflies.outside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
              Schoenflies.inside (range γ) ⊆
                Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})))) ∧
            ∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - ε) (a + ε) ×ˢ Ioo (-k) k,
              (B z ∈ Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ↔
                a * z.1 < 1 ∧ 0 < z.2) ∧
              (B z ∈ closure (Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ↔
                a * z.1 ≤ 1 ∧ 0 ≤ z.2) ∧
              (B z ∈ Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ↔
                1 < a * z.1 ∨ 0 < z.2) ∧
              (B z ∈ closure (Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ↔
                1 ≤ a * z.1 ∨ 0 ≤ z.2))) := by
  have hC := isJordanCurve_range_of_isEmbedding_addCircle one_ne_zero hγ.isEmbedding
  obtain ⟨A₀, A₁, hcut, hJ₀, hJ₁, Ω, V₀, V₁, hband, hcover, hdisj,
    hn₀, hn₁, hcomp₀, hcomp₁, hcl₀, hcl₁, hupper, hlower, hedgearcs, hcases⟩ :=
      exists_cut_regions_of_attached_band hC B.toHomeomorph hh hedges havoid
  have hΩ : Schoenflies.IsRegionOf (range γ) Ω := by
    rcases hcases with hc | hc | hc
    · exact Or.inl hc.1
    · exact Or.inr hc.1
    · exact Or.inr hc.1
  obtain ⟨ε, hε, hεlt, k, hk, hkh, hcorners⟩ := exists_cut_region_corner_charts hγ B hh hedges
    hΩ hband hcover hdisj hupper hlower
  refine ⟨A₀, A₁, hcut, hJ₀, hJ₁, Ω, V₀, V₁, hband, hcover, hdisj,
    hn₀, hn₁, hcomp₀, hcomp₁, hcl₀, hcl₁, hupper, hlower, hedgearcs, ε, hε, hεlt, k, hk, hkh, ?_⟩
  rcases hcases with hc | hc | hc
  · refine Or.inl ⟨hc, ?_⟩
    intro a ha z hz
    obtain ⟨h₀, hc₀, _, _, h₁, hc₁, _, _⟩ := hcorners a ha z hz
    exact ⟨hc.2.1 ▸ h₀, hc.2.1 ▸ hc₀, hc.2.2 ▸ h₁, hc.2.2 ▸ hc₁⟩
  · refine Or.inr (Or.inl ⟨hc, ?_⟩)
    have heq := (Schoenflies.jordan_curve_theorem hJ₀).inside_eq_compl_closure_outside
    rw [← hc.2.1] at heq
    intro a ha z hz
    obtain ⟨_, _, hr₀, hrc₀, h₁, hc₁, _, _⟩ := hcorners a ha z hz
    exact ⟨heq.symm ▸ hr₀, heq.symm ▸ hrc₀, hc.2.2.1 ▸ h₁, hc.2.2.1 ▸ hc₁⟩
  · refine Or.inr (Or.inr ⟨hc, ?_⟩)
    have heq := (Schoenflies.jordan_curve_theorem hJ₁).inside_eq_compl_closure_outside
    rw [← hc.2.2.1] at heq
    intro a ha z hz
    obtain ⟨h₀, hc₀, _, _, _, _, hr₁, hrc₁⟩ := hcorners a ha z hz
    exact ⟨hc.2.1 ▸ h₀, hc.2.1 ▸ hc₀, heq.symm ▸ hr₁, heq.symm ▸ hrc₁⟩

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/BandCutCorners.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/EmbeddedHypersurface/LocalDefining.lean ======
section


open Set DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff Topology
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.EmbeddedHypersurface

variable {m : ℕ} {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace M] [ChartedSpace G M]
  (I : ModelWithCorners ℝ (MorseModel m) H)
  (J : ModelWithCorners ℝ (MorseModel (m + 1)) G)

theorem isImmersionAtOfComplement_real {e : S → M} {x : S}
    (he : Manifold.IsImmersionAt I J ∞ e x) :
    Manifold.IsImmersionAtOfComplement ℝ I J ∞ e x := by
  let F := he.complement
  let L : (MorseModel m × F) ≃L[ℝ] MorseModel (m + 1) := he.equiv
  let : FiniteDimensional ℝ F := FiniteDimensional.of_injective
    (L.toLinearMap.comp (LinearMap.inr ℝ (MorseModel m) F))
    (L.injective.comp LinearMap.inr_injective)
  have hdim := L.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at hdim
  have hF : Module.finrank ℝ F = Module.finrank ℝ ℝ := by
    simpa [MorseModel] using Nat.add_left_cancel
      (show m + Module.finrank ℝ F = m + 1 by simpa [MorseModel] using hdim)
  exact he.isImmersionAtOfComplement_complement.trans_F
    (LinearEquiv.ofFinrankEq F ℝ hF).toContinuousLinearEquiv

def extendedChartOfMemMaximalAtlas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Type*} [TopologicalSpace K] {N : Type*} [TopologicalSpace N]
    [ChartedSpace K N] (L : ModelWithCorners ℝ E K) [L.Boundaryless]
    (c : OpenPartialHomeomorph N K) (hc : c ∈ IsManifold.maximalAtlas L ∞ N) :
    PartialDiffeomorph L 𝓘(ℝ, E) N E ∞ where
  toPartialEquiv := c.extend L
  open_source := c.isOpen_extend_source
  open_target := c.isOpen_extend_target
  contMDiffOn_toFun := by
    simpa only [OpenPartialHomeomorph.extend_source] using c.contMDiffOn_extend hc
  contMDiffOn_invFun := by
    change ContMDiffOn 𝓘(ℝ, E) L ∞ (c.extend L).symm (c.extend L).target
    rw [OpenPartialHomeomorph.extend_target']
    exact contMDiffOn_extend_symm hc

variable [I.Boundaryless] [J.Boundaryless]

theorem exists_local_definingFunction {e : S → M}
    (he : Manifold.IsSmoothEmbedding I J ∞ e) (x : S) :
    ∃ U : Set M, IsOpen U ∧ e x ∈ U ∧
      ∃ f : M → ℝ, ContMDiffOn J 𝓘(ℝ, ℝ) ∞ f U ∧
        (∀ y ∈ U, f y = 0 ↔ y ∈ range e) ∧
        ∀ y ∈ U, mfderiv J 𝓘(ℝ, ℝ) f y ≠ 0 := by
  let h := isImmersionAtOfComplement_real I J (he.isImmersion.isImmersionAt x)
  let d := extendedChartOfMemMaximalAtlas I h.domChart h.domChart_mem_maximalAtlas
  let c := extendedChartOfMemMaximalAtlas J h.codChart h.codChart_mem_maximalAtlas
  let Φ := c.trans h.equiv.symm.toDiffeomorph.toPartialDiffeomorph
  have hsource : Φ.source = h.codChart.source := by
    change (c.source ∩ c ⁻¹' univ) = h.codChart.source
    rw [preimage_univ, inter_univ]
    exact h.codChart.extend_source
  have hdsource : d.source = h.domChart.source := h.domChart.extend_source
  have hΦ (s : S) (hs : s ∈ d.source) : Φ (e s) = (d s, 0) := by
    have hh := h.writtenInCharts (d.map_source hs)
    change (h.codChart.extend J) (e (d.symm (d s))) = h.equiv (d s, 0) at hh
    erw [d.left_inv hs] at hh
    change h.equiv.symm ((h.codChart.extend J) (e s)) = (d s, 0)
    rw [hh, h.equiv.symm_apply_apply]
  obtain ⟨A, hA, hApre⟩ := he.isEmbedding.isInducing.isOpen_iff.mp h.domChart.open_source
  let U := Φ.source ∩ A ∩ Φ ⁻¹' (Prod.fst ⁻¹' d.target)
  have hU : IsOpen U := by
    have ho := (continuousOn_open_iff Φ.open_source).mp Φ.contMDiffOn.continuousOn
      (Prod.fst ⁻¹' d.target) (continuous_fst.isOpen_preimage _ d.open_target)
    convert ho.inter hA using 1
    ext y
    change ((y ∈ Φ.source ∧ y ∈ A) ∧ (Φ y).1 ∈ d.target) ↔
      ((y ∈ Φ.source ∧ (Φ y).1 ∈ d.target) ∧ y ∈ A)
    tauto
  have hxD : x ∈ d.source := by rw [hdsource]; exact h.mem_domChart_source
  have hxΦ : e x ∈ Φ.source := by rw [hsource]; exact h.mem_codChart_source
  have hxA : e x ∈ A := by
    change x ∈ e ⁻¹' A
    rw [hApre]
    exact h.mem_domChart_source
  have hxU : e x ∈ U := ⟨⟨hxΦ, hxA⟩, by
    change (Φ (e x)).1 ∈ d.target
    rw [hΦ x hxD]
    exact d.map_source hxD⟩
  let f : M → ℝ := fun y => (Φ y).2
  have hf : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ f Φ.source :=
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : MorseModel m × ℝ → ℝ)).contMDiff.comp_contMDiffOn
      Φ.contMDiffOn
  refine ⟨U, hU, hxU, f, hf.mono (fun _ hy => hy.1.1), ?_, ?_⟩
  · intro y hy
    constructor
    · intro hz
      let s := d.symm (Φ y).1
      have hs : s ∈ d.source := d.map_target hy.2
      have hse : e s ∈ Φ.source := by
        rw [hsource]
        exact h.source_subset_preimage_source (hdsource ▸ hs)
      refine ⟨s, Φ.toPartialEquiv.injOn hse hy.1.1 ?_⟩
      rw [hΦ s hs]
      apply Prod.ext
      · exact d.right_inv hy.2
      · exact hz.symm
    · rintro ⟨s, rfl⟩
      have hs : s ∈ d.source := by
        rw [hdsource, ← hApre]
        exact hy.1.2
      exact congrArg Prod.snd (hΦ s hs)
  · intro y hy hz
    have hxy : Φ y ∈ Φ.target := Φ.map_source hy.1.1
    have hEq : f ∘ Φ.symm =ᶠ[𝓝 (Φ y)] Prod.snd :=
      Filter.eventuallyEq_of_mem (Φ.open_target.mem_nhds hxy) (fun z hz =>
        congrArg Prod.snd (Φ.right_inv hz))
    have hd := mfderiv_comp (Φ y)
      (show MDifferentiableAt J 𝓘(ℝ, ℝ) f (Φ.symm (Φ y)) from by
        erw [Φ.left_inv hy.1.1]
        exact (hf.contMDiffAt (Φ.open_source.mem_nhds hy.1.1)).mdifferentiableAt (by simp))
      (Φ.symm.mdifferentiableAt (by simp) hxy)
    erw [Φ.left_inv hy.1.1, hz, ContinuousLinearMap.zero_comp,
      hEq.mfderiv_eq, mfderiv_eq_fderiv, hasFDerivAt_snd.fderiv] at hd
    have hh := congrArg (fun L : (MorseModel m × ℝ) →L[ℝ] ℝ => L (0, 1)) hd
    change (1 : ℝ) = 0 at hh
    norm_num at hh

end DifferentialGeometry.Manifold.EmbeddedHypersurface
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/EmbeddedHypersurface/LocalDefining.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/BandCutRounding.lean ======
section


open Set Metric
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.PlanarJordan

noncomputable section

local instance instChartedSpaceFinTwo : ChartedSpace PUnit.{1} (Fin 2) := ChartedSpace.ofDiscreteTopology

private def cornerCoordinates (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) where
  toFun z := (1 - a * z.1, b * z.2)
  invFun z := (a * (1 - z.1), b * z.2)
  left_inv := by
    intro z
    ext <;> dsimp
    · calc
        a * (1 - (1 - a * z.1)) = a ^ 2 * z.1 := by ring
        _ = z.1 := by rw [ha, one_mul]
    · calc
        b * (b * z.2) = b ^ 2 * z.2 := by ring
        _ = z.2 := by rw [hb, one_mul]
  right_inv := by
    intro z
    ext <;> dsimp
    · calc
        1 - a * (a * (1 - z.1)) = 1 - a ^ 2 * (1 - z.1) := by ring
        _ = z.1 := by rw [ha]; ring
    · calc
        b * (b * z.2) = b ^ 2 * z.2 := by ring
        _ = z.2 := by rw [hb, one_mul]
  contMDiff_toFun := (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (1 - a * z.1, b * z.2))).contMDiff
  contMDiff_invFun := (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (a * (1 - z.1), b * z.2))).contMDiff

private def taggedCornerChart (D : Schoenflies.Plane ≃ₘ[ℝ] (ℝ × ℝ))
    (i : Fin 2) (U : Set (ℝ × ℝ)) (hU : IsOpen U) :
    PartialDiffeomorph 𝓘(ℝ, Schoenflies.Plane) (𝓘(ℝ, PUnit.{1}).prod 𝓘(ℝ, ℝ × ℝ))
      Schoenflies.Plane (Fin 2 × (ℝ × ℝ)) ∞ where
  toFun x := (i, D x)
  invFun x := D.symm x.2
  source := D ⁻¹' U
  target := {i} ×ˢ U
  map_source' := fun _ hx => ⟨rfl, hx⟩
  map_target' := by intro p hp; simpa using hp.2
  left_inv' := fun _ _ => D.symm_apply_apply _
  right_inv' := by
    rintro ⟨j, z⟩ ⟨hj, hz⟩
    change (i, D (D.symm z)) = (j, z)
    rw [D.apply_symm_apply]
    exact Prod.ext hj.symm rfl
  open_source := hU.preimage D.continuous
  open_target := (isOpen_discrete ({i} : Set (Fin 2))).prod hU
  contMDiffOn_toFun := (contMDiff_const.prodMk D.contMDiff).contMDiffOn
  contMDiffOn_invFun := (D.symm.contMDiff.comp contMDiff_snd).contMDiffOn

theorem exists_band_corner_chart
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane) {b r k : ℝ}
    (hb : b ^ 2 = 1) (hr : 0 < r) (hrlt : r < 1) (hk : 0 < k) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, Schoenflies.Plane) (𝓘(ℝ, PUnit.{1}).prod 𝓘(ℝ, ℝ × ℝ))
        Schoenflies.Plane (Fin 2 × (ℝ × ℝ)) ∞,
      e.source = B '' ((Ioo (-1 - r) (-1 + r) ∪ Ioo (1 - r) (1 + r)) ×ˢ Ioo (-k) k) ∧
      e.target = univ ×ˢ (Ioo (-r) r ×ˢ Ioo (-k) k) ∧
      (∀ z ∈ Ioo (-r) r ×ˢ Ioo (-k) k, e.symm (0, z) = B (-1 * (1 - z.1), b * z.2)) ∧
      (∀ z ∈ Ioo (-r) r ×ˢ Ioo (-k) k, e.symm (1, z) = B (1 - z.1, b * z.2)) ∧
      e.symm '' (univ ×ˢ {(0 : ℝ × ℝ)}) = {B (-1, 0), B (1, 0)} := by
  let D₀ := B.symm.trans (cornerCoordinates (-1) b (by norm_num) hb)
  let D₁ := B.symm.trans (cornerCoordinates 1 b (by norm_num) hb)
  let U : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-k) k
  let e₀ := taggedCornerChart D₀ 0 U (isOpen_Ioo.prod isOpen_Ioo)
  let e₁ := taggedCornerChart D₁ 1 U (isOpen_Ioo.prod isOpen_Ioo)
  have hs : Disjoint e₀.source e₁.source := by
    rw [disjoint_left]
    intro p hp₀ hp₁
    change D₀ p ∈ U at hp₀
    change D₁ p ∈ U at hp₁
    have h₀ := hp₀.1.2
    have h₁ := hp₁.1.2
    change 1 - -1 * (B.symm p).1 < r at h₀
    change 1 - 1 * (B.symm p).1 < r at h₁
    linarith
  have ht : Disjoint e₀.target e₁.target := by
    rw [disjoint_left]
    intro p hp₀ hp₁
    have h₀ : p.1 = 0 := hp₀.1
    have h₁ : p.1 = 1 := hp₁.1
    exact (by decide : (0 : Fin 2) ≠ 1) (h₀.symm.trans h₁)
  let e := e₀.disjointUnion e₁ hs ht
  have hEi₀ (z : ℝ × ℝ) (hz : z ∈ U) : e.symm (0, z) = B (-1 * (1 - z.1), b * z.2) :=
    e₀.disjointUnion_symm_apply_of_mem_left e₁ hs ht ⟨rfl, hz⟩
  have hEi₁ (z : ℝ × ℝ) (hz : z ∈ U) : e.symm (1, z) = B (1 - z.1, b * z.2) := by
    have h := e₀.disjointUnion_symm_apply_of_mem_right e₁ hs ht (x := (1, z)) ⟨rfl, hz⟩
    change e.symm (1, z) = B (1 * (1 - z.1), b * z.2) at h
    simpa only [one_mul] using h
  have hby (y : ℝ) : b * y ∈ Ioo (-k) k ↔ y ∈ Ioo (-k) k := by
    rcases sq_eq_one_iff.mp hb with rfl | rfl
    · simp
    · simp only [neg_one_mul, mem_Ioo]
      constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith
  have hS₀ (p : Schoenflies.Plane) : p ∈ e₀.source ↔
      (B.symm p).1 ∈ Ioo (-1 - r) (-1 + r) ∧ (B.symm p).2 ∈ Ioo (-k) k := by
    change ((1 - -1 * (B.symm p).1) ∈ Ioo (-r) r ∧ b * (B.symm p).2 ∈ Ioo (-k) k) ↔ _
    rw [hby]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy⟩
  have hS₁ (p : Schoenflies.Plane) : p ∈ e₁.source ↔
      (B.symm p).1 ∈ Ioo (1 - r) (1 + r) ∧ (B.symm p).2 ∈ Ioo (-k) k := by
    change ((1 - 1 * (B.symm p).1) ∈ Ioo (-r) r ∧ b * (B.symm p).2 ∈ Ioo (-k) k) ↔ _
    rw [hby]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, hy⟩
  refine ⟨e, ?_, ?_, hEi₀, hEi₁, ?_⟩
  · ext p
    change (p ∈ e₀.source ∨ p ∈ e₁.source) ↔ _
    rw [hS₀, hS₁]
    constructor
    · rintro (hp | hp)
      · exact ⟨B.symm p, ⟨Or.inl hp.1, hp.2⟩, B.apply_symm_apply p⟩
      · exact ⟨B.symm p, ⟨Or.inr hp.1, hp.2⟩, B.apply_symm_apply p⟩
    · rintro ⟨z, ⟨hz, hy⟩, rfl⟩
      rw [B.symm_apply_apply]
      exact hz.elim (fun hx => Or.inl ⟨hx, hy⟩) (fun hx => Or.inr ⟨hx, hy⟩)
  · ext ⟨i, z⟩
    change ((i, z) ∈ ({0} ×ˢ U) ∪ ({1} ×ˢ U)) ↔ (i, z) ∈ univ ×ˢ U
    fin_cases i <;> simp
  · have hzero : (0 : ℝ × ℝ) ∈ U := ⟨⟨neg_neg_of_pos hr, hr⟩, neg_neg_of_pos hk, hk⟩
    ext p
    constructor
    · rintro ⟨⟨i, z⟩, ⟨_, hz⟩, rfl⟩
      obtain rfl := mem_singleton_iff.mp hz
      fin_cases i
      · change e.symm (0, 0) ∈ {B (-1, 0), B (1, 0)}
        rw [hEi₀ 0 hzero]
        simp
      · change e.symm (1, 0) ∈ {B (-1, 0), B (1, 0)}
        rw [hEi₁ 0 hzero]
        simp
    · intro hp
      rcases mem_insert_iff.mp hp with rfl | hp
      · refine ⟨(0, 0), ⟨mem_univ _, rfl⟩, ?_⟩
        simpa using hEi₀ 0 hzero
      · obtain rfl := mem_singleton_iff.mp hp
        refine ⟨(1, 0), ⟨mem_univ _, rfl⟩, ?_⟩
        simpa using hEi₁ 0 hzero

theorem exists_homeomorph_smoothing_band_corners
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane) {b r k : ℝ}
    (hb : b ^ 2 = 1) (hr : 0 < r) (hrlt : r < 1) (hk : 0 < k) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, Schoenflies.Plane) (𝓘(ℝ, PUnit.{1}).prod 𝓘(ℝ, ℝ × ℝ))
        Schoenflies.Plane (Fin 2 × (ℝ × ℝ)) ∞,
      e.source = B '' ((Ioo (-1 - r) (-1 + r) ∪ Ioo (1 - r) (1 + r)) ×ˢ Ioo (-k) k) ∧
      e.target = univ ×ˢ (Ioo (-r) r ×ˢ Ioo (-k) k) ∧
      (∀ z ∈ Ioo (-r) r ×ˢ Ioo (-k) k, e.symm (0, z) = B (-1 * (1 - z.1), b * z.2)) ∧
      (∀ z ∈ Ioo (-r) r ×ˢ Ioo (-k) k, e.symm (1, z) = B (1 - z.1, b * z.2)) ∧
      e.symm '' (univ ×ˢ {(0 : ℝ × ℝ)}) = {B (-1, 0), B (1, 0)} ∧
      ∃ δ : ℝ, ∃ hδ : 0 < δ, δ < min r k ∧ ∃ H : Schoenflies.Plane ≃ₜ Schoenflies.Plane,
        (∀ x ∈ e.source, H x = e.symm ((e x).1, Homeomorph.smoothAbsCorner hδ (e x).2)) ∧
        (∀ x ∈ e.source, H.symm x =
          e.symm ((e x).1, (Homeomorph.smoothAbsCorner hδ).symm (e x).2)) ∧
        IsCompact (e.symm '' (univ ×ˢ closedBall (0 : ℝ × ℝ) δ)) ∧
        e.symm '' (univ ×ˢ closedBall (0 : ℝ × ℝ) δ) ⊆ e.source ∧
        EqOn H id (e.symm '' (univ ×ˢ closedBall (0 : ℝ × ℝ) δ))ᶜ ∧
        EqOn H.symm id (e.symm '' (univ ×ˢ closedBall (0 : ℝ × ℝ) δ))ᶜ ∧
        (∀ x ∉ ({B (-1, 0), B (1, 0)} : Set Schoenflies.Plane),
          IsLocalDiffeomorphAt 𝓘(ℝ, Schoenflies.Plane) 𝓘(ℝ, Schoenflies.Plane) ∞ H x ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, Schoenflies.Plane) 𝓘(ℝ, Schoenflies.Plane) ∞ H.symm (H x)) ∧
        (∀ A : Set Schoenflies.Plane,
          (∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - r) (a + r) ×ˢ Ioo (-k) k,
            B z ∈ A ↔ a * z.1 ≤ 1 ∧ 0 ≤ b * z.2) →
          H '' A = e.toOpenPartialHomeomorph.smoothAbsQuadrantSet A δ) ∧
        (∀ A : Set Schoenflies.Plane,
          (∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - r) (a + r) ×ˢ Ioo (-k) k,
            B z ∈ A ↔ 1 ≤ a * z.1 ∨ b * z.2 ≤ 0) →
          H '' A = (A \ e.source) ∪ e.symm ''
            (e.target ∩ {p | p.2.1 + p.2.2 ≤ Real.smoothAbs δ (p.2.1 - p.2.2)})) := by
  obtain ⟨e, hsource, htarget, hleft, hright, hzero⟩ := exists_band_corner_chart B hb hr hrlt hk
  let δ := min r k / 2
  have hδ : 0 < δ := half_pos (lt_min hr hk)
  have hδlt : δ < min r k := half_lt_self (lt_min hr hk)
  have hstrip : (univ : Set (Fin 2)) ×ˢ closedBall (0 : ℝ × ℝ) δ ⊆ e.target := by
    rw [htarget]
    rintro ⟨i, x, y⟩ ⟨_, hz⟩
    have hh : max |x| |y| ≤ δ := by
      simp only [mem_closedBall, Prod.dist_eq, Real.dist_eq] at hz
      change max |x - 0| |y - 0| ≤ δ at hz
      simpa only [sub_zero] using hz
    have hx := (le_max_left |x| |y|).trans hh
    have hy := (le_max_right |x| |y|).trans hh
    have hdr := hδlt.trans_le (min_le_left r k)
    have hdk := hδlt.trans_le (min_le_right r k)
    exact ⟨mem_univ _, ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩,
      by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
  obtain ⟨H, hH, hHi, hK, hKs, hfix, hfixi, hquad, hreflex, hd⟩ :=
    e.exists_homeomorph_smoothAbs_corner hδ hstrip
  have hby (y : ℝ) : b * y ∈ Ioo (-k) k ↔ y ∈ Ioo (-k) k := by
    rcases sq_eq_one_iff.mp hb with rfl | rfl
    · simp
    · simp only [neg_one_mul, mem_Ioo]
      constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith
  have hbmul (y : ℝ) : b * (b * y) = y := by
    calc
      b * (b * y) = b ^ 2 * y := by ring
      _ = y := by rw [hb, one_mul]
  have hzleft (z : ℝ × ℝ) (hz : z ∈ Ioo (-r) r ×ˢ Ioo (-k) k) :
      (-1 * (1 - z.1), b * z.2) ∈ Ioo (-1 - r) (-1 + r) ×ˢ Ioo (-k) k :=
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, (hby z.2).mpr hz.2⟩
  have hzright (z : ℝ × ℝ) (hz : z ∈ Ioo (-r) r ×ˢ Ioo (-k) k) :
      (1 - z.1, b * z.2) ∈ Ioo (1 - r) (1 + r) ×ˢ Ioo (-k) k :=
    ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, (hby z.2).mpr hz.2⟩
  refine ⟨e, hsource, htarget, hleft, hright, hzero, δ, hδ, hδlt, H,
    hH, hHi, hK, hKs, hfix, hfixi, ?_, ?_, ?_⟩
  · intro x hx
    apply hd x
    rwa [hzero]
  · intro A hA
    apply hquad A
    rintro ⟨i, z⟩ hp
    have hz : z ∈ Ioo (-r) r ×ˢ Ioo (-k) k := (htarget ▸ hp).2
    fin_cases i
    · change e.symm (0, z) ∈ A ↔ _
      rw [hleft z hz, hA (-1) (by simp) _ (hzleft z hz)]
      simp only [neg_one_mul, neg_neg, hbmul]
      constructor <;> rintro ⟨h₀, h₁⟩ <;> exact ⟨by linarith, h₁⟩
    · change e.symm (1, z) ∈ A ↔ _
      rw [hright z hz, hA 1 (by simp) _ (hzright z hz)]
      simp only [one_mul, hbmul]
      constructor <;> rintro ⟨h₀, h₁⟩ <;> exact ⟨by linarith, h₁⟩
  · intro A hA
    apply hreflex A
    rintro ⟨i, z⟩ hp
    have hz : z ∈ Ioo (-r) r ×ˢ Ioo (-k) k := (htarget ▸ hp).2
    fin_cases i
    · change e.symm (0, z) ∈ A ↔ _
      rw [hleft z hz, hA (-1) (by simp) _ (hzleft z hz)]
      simp only [neg_one_mul, neg_neg, hbmul]
      exact or_congr (by constructor <;> intro h <;> linarith) Iff.rfl
    · change e.symm (1, z) ∈ A ↔ _
      rw [hright z hz, hA 1 (by simp) _ (hzright z hz)]
      simp only [one_mul, hbmul]
      exact or_congr (by constructor <;> intro h <;> linarith) Iff.rfl

private theorem smoothAbs_profile_fderiv_ne_zero (δ : ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ => Real.smoothAbs δ (z.1 - z.2) - (z.1 + z.2)) q ≠ 0 := by
  let f : (ℝ × ℝ) → ℝ := fun z => Real.smoothAbs δ (z.1 - z.2) - (z.1 + z.2)
  have hf : ContDiff ℝ ∞ f :=
    ((Real.smoothAbs.contDiff δ).comp (contDiff_fst.sub contDiff_snd)).sub
      (contDiff_fst.add contDiff_snd)
  have hc : HasDerivAt (fun t : ℝ => (q.1 + t, q.2 + t)) (1, 1) 0 :=
    ((hasDerivAt_id 0).const_add q.1).prodMk ((hasDerivAt_id 0).const_add q.2)
  have heq : (fun t : ℝ => f (q.1 + t, q.2 + t)) =
      fun t => f q - 2 * t := by
    funext t
    dsimp [f]
    rw [show q.1 + t - (q.2 + t) = q.1 - q.2 by ring]
    ring
  have hd := (hf.differentiable (by simp) (q.1 + 0, q.2 + 0)).hasFDerivAt.comp_hasDerivAt 0 hc
  have hd' : HasDerivAt (fun t : ℝ => f q - 2 * t) (-2) 0 := by
    simpa only [zero_sub, mul_one, id_eq, Pi.sub_apply] using!
      (hasDerivAt_const 0 (f q)).sub ((hasDerivAt_id 0).const_mul 2)
  have hd'' : fderiv ℝ f q (1, 1) = -2 := by
    have hp : (q.1 + (0 : ℝ), q.2 + (0 : ℝ)) = q := by simp
    simp only [Function.comp_def] at hd
    rw [heq] at hd
    simpa only [hp] using hd.unique hd'
  intro hz
  change fderiv ℝ f q = 0 at hz
  rw [hz, zero_apply] at hd''
  norm_num at hd''

private theorem exists_regular_defining_function_of_corner_frontier
    (e : PartialDiffeomorph 𝓘(ℝ, Schoenflies.Plane) (𝓘(ℝ, PUnit.{1}).prod 𝓘(ℝ, ℝ × ℝ))
      Schoenflies.Plane (Fin 2 × (ℝ × ℝ)) ∞)
    {δ : ℝ} {C : Set Schoenflies.Plane}
    (hfront : e.toOpenPartialHomeomorph.IsImage C
      {p | Real.smoothAbs δ (p.2.1 - p.2.2) = p.2.1 + p.2.2})
    {p : Schoenflies.Plane} (hp : p ∈ e.source) :
    ∃ U : Set Schoenflies.Plane, IsOpen U ∧ p ∈ U ∧
      ∃ f : Schoenflies.Plane → ℝ, ContDiffOn ℝ ∞ f U ∧
        (∀ x ∈ U, x ∈ C ↔ f x = 0) ∧ fderiv ℝ f p ≠ 0 := by
  let f : Schoenflies.Plane → ℝ := fun x =>
    Real.smoothAbs δ ((e x).2.1 - (e x).2.2) - ((e x).2.1 + (e x).2.2)
  have he : ContDiffOn ℝ ∞ (fun x => (e x).2) e.source :=
    contMDiffOn_iff_contDiffOn.mp (contMDiff_snd.comp_contMDiffOn e.contMDiffOn)
  have hf : ContDiffOn ℝ ∞ f e.source :=
    ((Real.smoothAbs.contDiff δ).comp_contDiffOn (he.fst.sub he.snd)).sub (he.fst.add he.snd)
  refine ⟨e.source, e.open_source, hp, f, hf, ?_, ?_⟩
  · intro x hx
    exact (hfront hx).symm.trans sub_eq_zero.symm
  · let z := (e p).2
    let i := (e p).1
    let k : (ℝ × ℝ) → Schoenflies.Plane := fun y => e.symm (i, y)
    have hk : ContDiffAt ℝ ∞ k z := contMDiffAt_iff_contDiffAt.mp
      ((e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))).comp z
        (contMDiffAt_const.prodMk contMDiffAt_id))
    have hkp : k z = p := e.left_inv hp
    have hnb : ∀ᶠ y in 𝓝 z, (i, y) ∈ e.target :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds (e.map_source hp))
    let g : (ℝ × ℝ) → ℝ := fun y => Real.smoothAbs δ (y.1 - y.2) - (y.1 + y.2)
    have hfg : (f ∘ k) =ᶠ[𝓝 z] g := hnb.mono fun y hy => by
      dsimp only [Function.comp_apply, f, k, g]
      have hei : e (e.symm (i, y)) = (i, y) := e.right_inv hy
      simp only [hei]
    have hfp := (hf.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)
    intro hz
    apply smoothAbs_profile_fderiv_ne_zero δ z
    change fderiv ℝ g z = 0
    rw [← hfg.fderiv_eq, fderiv_comp z (hkp.symm ▸ hfp) (hk.differentiableAt (by simp)), hkp, hz]
    exact ContinuousLinearMap.zero_comp _

private theorem isJordanCurve_image_homeomorph {J : Set Schoenflies.Plane}
    (hJ : Schoenflies.IsJordanCurve J) (H : Schoenflies.Plane ≃ₜ Schoenflies.Plane) :
    Schoenflies.IsJordanCurve (H '' J) := by
  obtain ⟨f, hf, rfl⟩ := hJ
  refine ⟨H ∘ f, ⟨H.continuous.comp_continuousOn hf.continuousOn, ?_, ?_⟩, ?_⟩
  · simp only [Function.comp_apply, hf.closes]
  · exact H.injective.injOn.comp hf.injOn (mapsTo_univ _ _)
  · rw [image_comp]

theorem exists_circle_embedding_of_corner_rounding
    {δ : ℝ}
    (e : PartialDiffeomorph 𝓘(ℝ, Schoenflies.Plane) (𝓘(ℝ, PUnit.{1}).prod 𝓘(ℝ, ℝ × ℝ))
      Schoenflies.Plane (Fin 2 × (ℝ × ℝ)) ∞)
    {J : Set Schoenflies.Plane} (hJ : Schoenflies.IsJordanCurve J)
    (hreg : ∀ p ∈ J, p ∉ e.source →
      ∃ U : Set Schoenflies.Plane, ∃ f : Schoenflies.Plane → ℝ,
        IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
        (∀ x ∈ U, x ∈ J ↔ f x = 0) ∧ fderiv ℝ f p ≠ 0)
    (H : Schoenflies.Plane ≃ₜ Schoenflies.Plane)
    {K : Set Schoenflies.Plane} (hK : IsClosed K) (hKs : K ⊆ e.source)
    (hfix : EqOn H.symm id Kᶜ)
    (himage : e.toOpenPartialHomeomorph.IsImage (H '' closure (Schoenflies.inside J))
        {p | Real.smoothAbs δ (p.2.1 - p.2.2) ≤ p.2.1 + p.2.2} ∨
      e.toOpenPartialHomeomorph.IsImage (H '' closure (Schoenflies.inside J))
        {p | p.2.1 + p.2.2 ≤ Real.smoothAbs δ (p.2.1 - p.2.2)}) :
    ∃ γ : AddCircle (1 : ℝ) → Schoenflies.Plane,
      _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ ∧
        range γ = H '' J := by
  have hfront : e.toOpenPartialHomeomorph.IsImage (H '' J)
      {p | Real.smoothAbs δ (p.2.1 - p.2.2) = p.2.1 + p.2.2} := by
    rcases himage with hi | hi
    · have hh := hi.frontier
      rw [Real.smoothAbs.frontier_quadrant, ← H.image_frontier,
        (Schoenflies.jordan_curve_theorem hJ).frontier_closure_inside] at hh
      exact hh
    · have hh := hi.frontier
      rw [Real.smoothAbs.frontier_complementary_quadrant, ← H.image_frontier,
        (Schoenflies.jordan_curve_theorem hJ).frontier_closure_inside] at hh
      exact hh
  apply exists_circle_embedding_of_local_regular_defining_functions (isJordanCurve_image_homeomorph hJ H)
  intro p hp
  by_cases hps : p ∈ e.source
  · obtain ⟨U, hU, hpU, f, hf, hz, hr⟩ :=
      exists_regular_defining_function_of_corner_frontier e hfront hps
    exact ⟨U, f, hU, hpU, hf, hz, hr⟩
  · have hpK : p ∈ Kᶜ := fun h => hps (hKs h)
    have hHp : H.symm p = p := hfix hpK
    have hpJ : p ∈ J := by
      have hh : H.symm p ∈ J := mem_image_equiv.mp hp
      rwa [hHp] at hh
    obtain ⟨U, f, hU, hpU, hf, hz, hr⟩ := hreg p hpJ hps
    refine ⟨U ∩ Kᶜ, f, hU.inter hK.isOpen_compl, ⟨hpU, hpK⟩,
      hf.mono inter_subset_left, ?_, hr⟩
    intro x hx
    have hHx : H.symm x = x := hfix hx.2
    have hm : x ∈ H '' J ↔ H.symm x ∈ J := mem_image_equiv
    rw [hm, hHx]
    exact hz x hx.1

private theorem exists_smooth_rounding_of_band_corner_curve
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane) {b r k : ℝ}
    (hb : b ^ 2 = 1) (hr : 0 < r) (hrlt : r < 1) (hk : 0 < k)
    {J : Set Schoenflies.Plane} (hJ : Schoenflies.IsJordanCurve J)
    (hreg : ∀ p ∈ J, p ∉ ({B (-1, 0), B (1, 0)} : Set Schoenflies.Plane) →
      ∃ U : Set Schoenflies.Plane, ∃ f : Schoenflies.Plane → ℝ,
        IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
        (∀ x ∈ U, x ∈ J ↔ f x = 0) ∧ fderiv ℝ f p ≠ 0)
    (hprofile :
      (∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - r) (a + r) ×ˢ Ioo (-k) k,
        B z ∈ closure (Schoenflies.inside J) ↔ a * z.1 ≤ 1 ∧ 0 ≤ b * z.2) ∨
      (∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - r) (a + r) ×ˢ Ioo (-k) k,
        B z ∈ closure (Schoenflies.inside J) ↔ 1 ≤ a * z.1 ∨ b * z.2 ≤ 0)) :
    ∃ H : Schoenflies.Plane ≃ₜ Schoenflies.Plane, ∃ K : Set Schoenflies.Plane,
      IsCompact K ∧
      K ⊆ B '' ((Ioo (-1 - r) (-1 + r) ∪ Ioo (1 - r) (1 + r)) ×ˢ Ioo (-k) k) ∧
      EqOn H id Kᶜ ∧ EqOn H.symm id Kᶜ ∧
      ∃ e : PartialDiffeomorph 𝓘(ℝ, Schoenflies.Plane) (𝓘(ℝ, PUnit.{1}).prod 𝓘(ℝ, ℝ × ℝ))
          Schoenflies.Plane (Fin 2 × (ℝ × ℝ)) ∞,
        e.source = B '' ((Ioo (-1 - r) (-1 + r) ∪ Ioo (1 - r) (1 + r)) ×ˢ Ioo (-k) k) ∧
        e.target = univ ×ˢ (Ioo (-r) r ×ˢ Ioo (-k) k) ∧
        (∀ z ∈ Ioo (-r) r ×ˢ Ioo (-k) k, e.symm (0, z) = B (-1 * (1 - z.1), b * z.2)) ∧
        (∀ z ∈ Ioo (-r) r ×ˢ Ioo (-k) k, e.symm (1, z) = B (1 - z.1, b * z.2)) ∧
        e.symm '' (univ ×ˢ {(0 : ℝ × ℝ)}) = {B (-1, 0), B (1, 0)} ∧
        ∃ δ : ℝ, ∃ hδ : 0 < δ, δ < min r k ∧
          K = e.symm '' (univ ×ˢ closedBall (0 : ℝ × ℝ) δ) ∧
          (∀ x ∈ e.source, H x = e.symm ((e x).1, Homeomorph.smoothAbsCorner hδ (e x).2)) ∧
          (∀ x ∈ e.source, H.symm x =
            e.symm ((e x).1, (Homeomorph.smoothAbsCorner hδ).symm (e x).2)) ∧
          (∀ x ∉ ({B (-1, 0), B (1, 0)} : Set Schoenflies.Plane),
            IsLocalDiffeomorphAt 𝓘(ℝ, Schoenflies.Plane) 𝓘(ℝ, Schoenflies.Plane) ∞ H x ∧
            IsLocalDiffeomorphAt 𝓘(ℝ, Schoenflies.Plane) 𝓘(ℝ, Schoenflies.Plane) ∞ H.symm (H x)) ∧
      ∃ γ : AddCircle (1 : ℝ) → Schoenflies.Plane,
        _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ ∧
          range γ = H '' J := by
  obtain ⟨e, hsource, htarget, hleft, hright, hzero, δ, hδ, hδlt, H,
    hH, hHi, hK, hKs, hfix, hfixi, hloc, hquad, hreflex⟩ :=
      exists_homeomorph_smoothing_band_corners B hb hr hrlt hk
  have hpoints : ({B (-1, 0), B (1, 0)} : Set Schoenflies.Plane) ⊆ e.source := by
    rw [← hzero]
    rintro _ ⟨⟨i, z⟩, ⟨_, hz⟩, rfl⟩
    have hz0 : z = 0 := hz
    apply e.map_target
    rw [htarget, hz0]
    exact ⟨mem_univ _, ⟨neg_neg_of_pos hr, hr⟩, neg_neg_of_pos hk, hk⟩
  have himage : e.toOpenPartialHomeomorph.IsImage (H '' closure (Schoenflies.inside J))
        {p | Real.smoothAbs δ (p.2.1 - p.2.2) ≤ p.2.1 + p.2.2} ∨
      e.toOpenPartialHomeomorph.IsImage (H '' closure (Schoenflies.inside J))
        {p | p.2.1 + p.2.2 ≤ Real.smoothAbs δ (p.2.1 - p.2.2)} := by
    rcases hprofile with hprofile | hprofile
    · left
      rw [hquad _ hprofile]
      intro x hx
      exact (e.toOpenPartialHomeomorph.mem_smoothAbsQuadrantSet_iff _ _ hx).symm
    · right
      rw [hreflex _ hprofile]
      intro x hx
      constructor
      · intro hq
        exact Or.inr ⟨e x, ⟨e.map_source hx, hq⟩, e.left_inv hx⟩
      · rintro (⟨_, hn⟩ | ⟨q, hq, hqx⟩)
        · exact (hn hx).elim
        · have he : e x = q := by
            rw [← hqx]
            exact e.right_inv hq.1
          change (e x) ∈ ({p | p.2.1 + p.2.2 ≤ Real.smoothAbs δ (p.2.1 - p.2.2)} :
            Set (Fin 2 × (ℝ × ℝ)))
          rw [he]
          exact hq.2
  obtain ⟨γ, hγ, hrange⟩ := exists_circle_embedding_of_corner_rounding e hJ
    (fun p hp hps => hreg p hp (fun h => hps (hpoints h))) H hK.isClosed hKs hfixi himage
  exact ⟨H, _, hK, hsource ▸ hKs, hfix, hfixi, e, hsource, htarget, hleft, hright, hzero,
    δ, hδ, hδlt, rfl, hH, hHi, hloc, γ, hγ, hrange⟩

end

end DifferentialGeometry.Topology.PlanarJordan

section

open Manifold Schoenflies
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Topology.PlanarJordan

private theorem exists_local_defining_function_circle
    {γ : AddCircle (1 : ℝ) → Plane}
    (hγ : IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ γ)
    {p : Plane} (hp : p ∈ range γ) :
    ∃ U : Set Plane, ∃ f : Plane → ℝ,
      IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      (∀ x ∈ U, x ∈ range γ ↔ f x = 0) ∧ fderiv ℝ f p ≠ 0 := by
  let L : ℝ ≃L[ℝ] MorseModel 1 := ContinuousLinearEquiv.ofFinrankEq (by simp [MorseModel])
  let I := (𝓘(ℝ, ℝ)).transContinuousLinearEquiv L
  let J := (𝓘(ℝ, Plane)).transContinuousLinearEquiv (EuclideanSpace.equiv (Fin 2) ℝ)
  let D₁ : AddCircle (1 : ℝ) ≃ₘ⟮𝓘(ℝ, ℝ), I⟯ AddCircle (1 : ℝ) :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv 𝓘(ℝ, ℝ) _ L
  let D₂ : Plane ≃ₘ⟮𝓘(ℝ, Plane), J⟯ Plane :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv 𝓘(ℝ, Plane) _
      (EuclideanSpace.equiv (Fin 2) ℝ)
  have hD₁ := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
    D₁.symm.isLocalDiffeomorph D₁.symm.injective
  have hD₂ := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
    D₂.isLocalDiffeomorph D₂.injective
  have hγ' : IsSmoothEmbedding I J ∞ γ := hD₂.comp (hγ.comp hD₁ (by simp)) (by simp)
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨U, hU, htU, f, hf, hz, hr⟩ :=
    DifferentialGeometry.Manifold.EmbeddedHypersurface.exists_local_definingFunction I J hγ' t
  have hf' : ContDiffOn ℝ ∞ f U := by
    have h : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ f U := by simpa [J] using hf
    exact h.contDiffOn
  refine ⟨U, f, hU, htU, hf', fun x hx => (hz x hx).symm, ?_⟩
  intro hdf
  have hmd : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) f (γ t) :=
    (hf'.contDiffAt (hU.mem_nhds htU)).contMDiffAt.mdifferentiableAt (by simp)
  have hd := mfderiv_comp (γ t) hmd (D₂.symm.contMDiff.mdifferentiableAt (by simp))
  change mfderiv J 𝓘(ℝ, ℝ) f (γ t) = _ at hd
  have hfzero : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) f (D₂.symm (γ t)) = 0 := by
    change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) f (γ t) = 0
    rwa [mfderiv_eq_fderiv]
  apply hr (γ t) htU
  rw [hd, hfzero, ContinuousLinearMap.zero_comp]
  rfl

theorem exists_local_defining_function_cut_loop_away_endpoints
    {γ : AddCircle (1 : ℝ) → Plane}
    (hγ : IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ γ)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane) {a b : ℝ}
    {A₀ A₁ : Set Plane}
    (hcut : IsCutPair (range γ) (B (a, 0)) (B (b, 0)) A₀ A₁)
    (havoid : B '' (Ioo a b ×ˢ {(0 : ℝ)}) ⊆ (range γ)ᶜ)
    {p : Plane} (hp : p ∈ A₀ ∪ B '' (Icc a b ×ˢ {(0 : ℝ)}))
    (hpends : p ∉ ({B (a, 0), B (b, 0)} : Set Plane)) :
    ∃ U : Set Plane, ∃ f : Plane → ℝ,
      IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      (∀ x ∈ U, x ∈ A₀ ∪ B '' (Icc a b ×ˢ {(0 : ℝ)}) ↔ f x = 0) ∧
      fderiv ℝ f p ≠ 0 := by
  let P := B '' (Icc a b ×ˢ {(0 : ℝ)})
  have hPclosed : IsClosed P := ((isCompact_Icc.prod isCompact_singleton).image B.continuous).isClosed
  have hmiddle {x : Plane} (hx : x ∈ P)
      (hne : x ∉ ({B (a, 0), B (b, 0)} : Set Plane)) :
      x ∈ B '' (Ioo a b ×ˢ {(0 : ℝ)}) := by
    obtain ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩ := hx
    have hu0 : u = 0 := hu
    subst u
    have hta : t ≠ a := by
      intro h
      apply hne
      simp only [h, mem_insert_iff, mem_singleton_iff, true_or]
    have htb : t ≠ b := by
      intro h
      apply hne
      simp only [h, mem_insert_iff, mem_singleton_iff, or_true]
    exact ⟨(t, 0), ⟨⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩, rfl⟩, rfl⟩
  rcases hp with hpA | hpP
  · have hpC := hcut.fst_subset hpA
    have hpnotP : p ∉ P := fun hpP => havoid (hmiddle hpP hpends) hpC
    have hpnotA₁ : p ∉ A₁ := fun hpA₁ => hpends (hcut.inter_eq ▸ ⟨hpA, hpA₁⟩)
    obtain ⟨V, f, hV, hpV, hf, hzero, hr⟩ := exists_local_defining_function_circle hγ hpC
    let U := V ∩ A₁ᶜ ∩ Pᶜ
    refine ⟨U, f, (hV.inter hcut.snd.isArc.isClosed.isOpen_compl).inter hPclosed.isOpen_compl,
      ⟨⟨hpV, hpnotA₁⟩, hpnotP⟩, hf.mono (fun _ hx => hx.1.1), ?_, hr⟩
    intro x hx
    rw [← hzero x hx.1.1]
    constructor
    · intro h
      rcases h with hxA | hxP
      · exact hcut.fst_subset hxA
      · exact (hx.2 hxP).elim
    · intro hxC
      have hxunion : x ∈ A₀ ∪ A₁ := hcut.union_eq.symm ▸ hxC
      exact Or.inl (hxunion.resolve_right hx.1.2)
  · obtain ⟨z, hz, hpz⟩ := hmiddle hpP hpends
    have hpC : p ∉ range γ := havoid ⟨z, hz, hpz⟩
    let f : Plane → ℝ := fun x => (B.symm x).2
    let U : Set Plane := (B.symm ⁻¹' (Ioo a b ×ˢ univ)) ∩ (range γ)ᶜ
    have hCclosed : IsClosed (range γ) := isCompact_range hγ.contMDiff.continuous |>.isClosed
    have hU : IsOpen U :=
      ((isOpen_Ioo.prod isOpen_univ).preimage B.symm.continuous).inter hCclosed.isOpen_compl
    have hpU : p ∈ U := by
      refine ⟨?_, hpC⟩
      change B.symm p ∈ Ioo a b ×ˢ univ
      rw [← hpz, B.symm_apply_apply]
      exact ⟨hz.1, mem_univ _⟩
    have hf : ContDiff ℝ ∞ f := contDiff_snd.comp B.symm.contMDiff.contDiff
    refine ⟨U, f, hU, hpU, hf.contDiffOn, ?_, ?_⟩
    · intro x hx
      constructor
      · rintro (hxA | ⟨w, hw, rfl⟩)
        · exact (hx.2 (hcut.fst_subset hxA)).elim
        · change (B.symm (B w)).2 = 0
          rw [B.symm_apply_apply]
          exact hw.2
      · intro hfx
        refine Or.inr ⟨B.symm x, ⟨⟨hx.1.1.1.le, hx.1.1.2.le⟩, hfx⟩, B.apply_symm_apply x⟩
    · intro hdf
      have hfun : f ∘ B = Prod.snd := by
        funext w
        exact congrArg Prod.snd (B.symm_apply_apply w)
      have hd := fderiv_comp z (hf.differentiable (by simp) (B z))
        (B.contMDiff.contDiff.differentiable (by simp) z)
      rw [hfun, hpz, hdf, ContinuousLinearMap.zero_comp] at hd
      have hdv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hd
      rw [hasFDerivAt_snd.fderiv] at hdv
      norm_num at hdv

end DifferentialGeometry.Topology.PlanarJordan

end

namespace DifferentialGeometry.Topology.PlanarJordan

attribute [local instance] instChartedSpaceFinTwo

private theorem exists_smooth_rounding_of_band_cut
    {γ : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (hγ : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane) {b r k : ℝ}
    (hb : b ^ 2 = 1) (hr : 0 < r) (hrlt : r < 1) (hk : 0 < k)
    {A₀ A₁ : Set Schoenflies.Plane}
    (hcut : Schoenflies.IsCutPair (range γ) (B (-1, 0)) (B (1, 0)) A₀ A₁)
    (havoid : B '' (Ioo (-1 : ℝ) 1 ×ˢ {(0 : ℝ)}) ⊆ (range γ)ᶜ)
    (hJ : Schoenflies.IsJordanCurve (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {(0 : ℝ)})))
    (hprofile :
      (∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - r) (a + r) ×ˢ Ioo (-k) k,
        B z ∈ closure (Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {(0 : ℝ)}))) ↔
          a * z.1 ≤ 1 ∧ 0 ≤ b * z.2) ∨
      (∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - r) (a + r) ×ˢ Ioo (-k) k,
        B z ∈ closure (Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {(0 : ℝ)}))) ↔
          1 ≤ a * z.1 ∨ b * z.2 ≤ 0)) :
    ∃ H : Schoenflies.Plane ≃ₜ Schoenflies.Plane, ∃ K : Set Schoenflies.Plane,
      IsCompact K ∧
      K ⊆ B '' ((Ioo (-1 - r) (-1 + r) ∪ Ioo (1 - r) (1 + r)) ×ˢ Ioo (-k) k) ∧
      EqOn H id Kᶜ ∧ EqOn H.symm id Kᶜ ∧
      ∃ e : PartialDiffeomorph 𝓘(ℝ, Schoenflies.Plane) (𝓘(ℝ, PUnit.{1}).prod 𝓘(ℝ, ℝ × ℝ))
          Schoenflies.Plane (Fin 2 × (ℝ × ℝ)) ∞,
        e.source = B '' ((Ioo (-1 - r) (-1 + r) ∪ Ioo (1 - r) (1 + r)) ×ˢ Ioo (-k) k) ∧
        e.target = univ ×ˢ (Ioo (-r) r ×ˢ Ioo (-k) k) ∧
        (∀ z ∈ Ioo (-r) r ×ˢ Ioo (-k) k, e.symm (0, z) = B (-1 * (1 - z.1), b * z.2)) ∧
        (∀ z ∈ Ioo (-r) r ×ˢ Ioo (-k) k, e.symm (1, z) = B (1 - z.1, b * z.2)) ∧
        e.symm '' (univ ×ˢ {(0 : ℝ × ℝ)}) = {B (-1, 0), B (1, 0)} ∧
        ∃ δ : ℝ, ∃ hδ : 0 < δ, δ < min r k ∧
          K = e.symm '' (univ ×ˢ closedBall (0 : ℝ × ℝ) δ) ∧
          (∀ x ∈ e.source, H x = e.symm ((e x).1, Homeomorph.smoothAbsCorner hδ (e x).2)) ∧
          (∀ x ∈ e.source, H.symm x =
            e.symm ((e x).1, (Homeomorph.smoothAbsCorner hδ).symm (e x).2)) ∧
          (∀ x ∉ ({B (-1, 0), B (1, 0)} : Set Schoenflies.Plane),
            IsLocalDiffeomorphAt 𝓘(ℝ, Schoenflies.Plane) 𝓘(ℝ, Schoenflies.Plane) ∞ H x ∧
            IsLocalDiffeomorphAt 𝓘(ℝ, Schoenflies.Plane) 𝓘(ℝ, Schoenflies.Plane) ∞ H.symm (H x)) ∧
      ∃ η : AddCircle (1 : ℝ) → Schoenflies.Plane,
        _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ η ∧
          range η = H '' (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {(0 : ℝ)})) := by
  exact exists_smooth_rounding_of_band_corner_curve B hb hr hrlt hk hJ
    (fun _ hp hends => exists_local_defining_function_cut_loop_away_endpoints hγ B hcut havoid hp hends)
    hprofile

theorem exists_smooth_roundings_of_attached_band_cuts
    {γ : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (hγ : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane) {h : ℝ} (hh : 0 < h)
    (hedges : ∀ a ∈ ({-1, 1} : Set ℝ), (fun u => B (a, u)) '' Ioo (-h) h ⊆ range γ)
    (havoid : B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) h) ⊆ (range γ)ᶜ) :
    ∃ A₀ A₁ : Set Schoenflies.Plane,
      Schoenflies.IsCutPair (range γ) (B (-1, 0)) (B (1, 0)) A₀ A₁ ∧
      Schoenflies.IsJordanCurve (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
      Schoenflies.IsJordanCurve (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
      ∃ Ω V₀ V₁ : Set Schoenflies.Plane,
        B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) h) ⊆ Ω ∧
        Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}) = V₀ ∪ V₁ ∧ Disjoint V₀ V₁ ∧
        V₀.Nonempty ∧ V₁.Nonempty ∧
        (∀ z ∈ V₀, connectedComponentIn (Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) z = V₀) ∧
        (∀ z ∈ V₁, connectedComponentIn (Ω \ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) z = V₁) ∧
        closure V₀ ∩ range γ = A₀ ∧ closure V₁ ∩ range γ = A₁ ∧
        B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo 0 h) ⊆ V₀ ∧
        B '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-h) 0) ⊆ V₁ ∧
        (∀ a ∈ ({-1, 1} : Set ℝ),
          (fun u => B (a, u)) '' Ioo 0 h ⊆ A₀ ∧
          (fun u => B (a, u)) '' Ioo (-h) 0 ⊆ A₁) ∧
        ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ k : ℝ, 0 < k ∧ k < h ∧
          ((((Ω = Schoenflies.inside (range γ) ∧
              V₀ = Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
              V₁ = Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ∧
            ∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - r) (a + r) ×ˢ Ioo (-k) k,
              (B z ∈ Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ↔
                a * z.1 < 1 ∧ 0 < z.2) ∧
              (B z ∈ closure (Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ↔
                a * z.1 ≤ 1 ∧ 0 ≤ z.2) ∧
              (B z ∈ Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ↔
                a * z.1 < 1 ∧ z.2 < 0) ∧
              (B z ∈ closure (Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ↔
                a * z.1 ≤ 1 ∧ z.2 ≤ 0)) ∨
          (((Ω = Schoenflies.outside (range γ) ∧
              V₀ = Schoenflies.outside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
              V₁ = Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
              Schoenflies.inside (range γ) ⊆
                Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})))) ∧
            ∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - r) (a + r) ×ˢ Ioo (-k) k,
              (B z ∈ Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ↔
                1 < a * z.1 ∨ z.2 < 0) ∧
              (B z ∈ closure (Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ↔
                1 ≤ a * z.1 ∨ z.2 ≤ 0) ∧
              (B z ∈ Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ↔
                a * z.1 < 1 ∧ z.2 < 0) ∧
              (B z ∈ closure (Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ↔
                a * z.1 ≤ 1 ∧ z.2 ≤ 0)) ∨
          (((Ω = Schoenflies.outside (range γ) ∧
              V₀ = Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
              V₁ = Schoenflies.outside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
              Schoenflies.inside (range γ) ⊆
                Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})))) ∧
            ∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - r) (a + r) ×ˢ Ioo (-k) k,
              (B z ∈ Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ↔
                a * z.1 < 1 ∧ 0 < z.2) ∧
              (B z ∈ closure (Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ↔
                a * z.1 ≤ 1 ∧ 0 ≤ z.2) ∧
              (B z ∈ Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ↔
                1 < a * z.1 ∨ 0 < z.2) ∧
              (B z ∈ closure (Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0}))) ↔
                1 ≤ a * z.1 ∨ 0 ≤ z.2)))) ∧
          ∃ H₀ H₁ : Schoenflies.Plane ≃ₜ Schoenflies.Plane,
            ∃ K₀ K₁ : Set Schoenflies.Plane,
              IsCompact K₀ ∧ IsCompact K₁ ∧
              K₀ ⊆ B '' ((Ioo (-1 - r) (-1 + r) ∪ Ioo (1 - r) (1 + r)) ×ˢ Ioo (-k) k) ∧
              K₁ ⊆ B '' ((Ioo (-1 - r) (-1 + r) ∪ Ioo (1 - r) (1 + r)) ×ˢ Ioo (-k) k) ∧
              EqOn H₀ id K₀ᶜ ∧ EqOn H₀.symm id K₀ᶜ ∧
              EqOn H₁ id K₁ᶜ ∧ EqOn H₁.symm id K₁ᶜ ∧
              ∃ e₀ e₁ : PartialDiffeomorph 𝓘(ℝ, Schoenflies.Plane)
                  (𝓘(ℝ, PUnit.{1}).prod 𝓘(ℝ, ℝ × ℝ)) Schoenflies.Plane (Fin 2 × (ℝ × ℝ)) ∞,
                e₀.source = B '' ((Ioo (-1 - r) (-1 + r) ∪ Ioo (1 - r) (1 + r)) ×ˢ Ioo (-k) k) ∧
                e₁.source = B '' ((Ioo (-1 - r) (-1 + r) ∪ Ioo (1 - r) (1 + r)) ×ˢ Ioo (-k) k) ∧
                e₀.target = univ ×ˢ (Ioo (-r) r ×ˢ Ioo (-k) k) ∧
                e₁.target = univ ×ˢ (Ioo (-r) r ×ˢ Ioo (-k) k) ∧
                (∀ z ∈ Ioo (-r) r ×ˢ Ioo (-k) k, e₀.symm (0, z) = B (-1 * (1 - z.1), z.2)) ∧
                (∀ z ∈ Ioo (-r) r ×ˢ Ioo (-k) k, e₀.symm (1, z) = B (1 - z.1, z.2)) ∧
                (∀ z ∈ Ioo (-r) r ×ˢ Ioo (-k) k, e₁.symm (0, z) = B (-1 * (1 - z.1), -z.2)) ∧
                (∀ z ∈ Ioo (-r) r ×ˢ Ioo (-k) k, e₁.symm (1, z) = B (1 - z.1, -z.2)) ∧
                e₀.symm '' (univ ×ˢ {(0 : ℝ × ℝ)}) = {B (-1, 0), B (1, 0)} ∧
                e₁.symm '' (univ ×ˢ {(0 : ℝ × ℝ)}) = {B (-1, 0), B (1, 0)} ∧
                ∃ δ₀ : ℝ, ∃ hδ₀ : 0 < δ₀, δ₀ < min r k ∧
                ∃ δ₁ : ℝ, ∃ hδ₁ : 0 < δ₁, δ₁ < min r k ∧
                  K₀ = e₀.symm '' (univ ×ˢ closedBall (0 : ℝ × ℝ) δ₀) ∧
                  K₁ = e₁.symm '' (univ ×ˢ closedBall (0 : ℝ × ℝ) δ₁) ∧
                  (∀ x ∈ e₀.source, H₀ x = e₀.symm ((e₀ x).1, Homeomorph.smoothAbsCorner hδ₀ (e₀ x).2)) ∧
                  (∀ x ∈ e₀.source, H₀.symm x =
                    e₀.symm ((e₀ x).1, (Homeomorph.smoothAbsCorner hδ₀).symm (e₀ x).2)) ∧
                  (∀ x ∈ e₁.source, H₁ x = e₁.symm ((e₁ x).1, Homeomorph.smoothAbsCorner hδ₁ (e₁ x).2)) ∧
                  (∀ x ∈ e₁.source, H₁.symm x =
                    e₁.symm ((e₁ x).1, (Homeomorph.smoothAbsCorner hδ₁).symm (e₁ x).2)) ∧
                  (∀ x ∉ ({B (-1, 0), B (1, 0)} : Set Schoenflies.Plane),
                    IsLocalDiffeomorphAt 𝓘(ℝ, Schoenflies.Plane) 𝓘(ℝ, Schoenflies.Plane) ∞ H₀ x ∧
                    IsLocalDiffeomorphAt 𝓘(ℝ, Schoenflies.Plane) 𝓘(ℝ, Schoenflies.Plane) ∞ H₀.symm (H₀ x)) ∧
                  (∀ x ∉ ({B (-1, 0), B (1, 0)} : Set Schoenflies.Plane),
                    IsLocalDiffeomorphAt 𝓘(ℝ, Schoenflies.Plane) 𝓘(ℝ, Schoenflies.Plane) ∞ H₁ x ∧
                    IsLocalDiffeomorphAt 𝓘(ℝ, Schoenflies.Plane) 𝓘(ℝ, Schoenflies.Plane) ∞ H₁.symm (H₁ x)) ∧
              ∃ η₀ η₁ : AddCircle (1 : ℝ) → Schoenflies.Plane,
                _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ η₀ ∧
                _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ η₁ ∧
                range η₀ = H₀ '' (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) ∧
                range η₁ = H₁ '' (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {0})) := by
  obtain ⟨A₀, A₁, hcut, hJ₀, hJ₁, Ω, V₀, V₁, hband, hcover, hdisj,
    hn₀, hn₁, hcomp₀, hcomp₁, hcl₀, hcl₁, hupper, hlower, hedgearcs,
    r, hr, hrlt, k, hk, hkh, hcases⟩ :=
      exists_cut_regions_with_corner_charts_of_attached_band hγ B hh hedges havoid
  have hcore : B '' (Ioo (-1 : ℝ) 1 ×ˢ {(0 : ℝ)}) ⊆ (range γ)ᶜ := by
    apply Subset.trans (image_mono (prod_mono Subset.rfl ?_)) havoid
    intro y hy
    have hy0 : y = 0 := hy
    rw [hy0]
    exact ⟨neg_neg_of_pos hh, hh⟩
  have hprofile₀ :
      (∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - r) (a + r) ×ˢ Ioo (-k) k,
        B z ∈ closure (Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {(0 : ℝ)}))) ↔
          a * z.1 ≤ 1 ∧ 0 ≤ (1 : ℝ) * z.2) ∨
      (∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - r) (a + r) ×ˢ Ioo (-k) k,
        B z ∈ closure (Schoenflies.inside (A₀ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {(0 : ℝ)}))) ↔
          1 ≤ a * z.1 ∨ (1 : ℝ) * z.2 ≤ 0) := by
    rcases hcases with hc | hc | hc
    · exact Or.inl (fun a ha z hz => by simpa only [one_mul] using (hc.2 a ha z hz).2.1)
    · exact Or.inr (fun a ha z hz => by simpa only [one_mul] using (hc.2 a ha z hz).2.1)
    · exact Or.inl (fun a ha z hz => by simpa only [one_mul] using (hc.2 a ha z hz).2.1)
  have hprofile₁ :
      (∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - r) (a + r) ×ˢ Ioo (-k) k,
        B z ∈ closure (Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {(0 : ℝ)}))) ↔
          a * z.1 ≤ 1 ∧ 0 ≤ (-1 : ℝ) * z.2) ∨
      (∀ a ∈ ({-1, 1} : Set ℝ), ∀ z ∈ Ioo (a - r) (a + r) ×ˢ Ioo (-k) k,
        B z ∈ closure (Schoenflies.inside (A₁ ∪ B '' (Icc (-1 : ℝ) 1 ×ˢ {(0 : ℝ)}))) ↔
          1 ≤ a * z.1 ∨ (-1 : ℝ) * z.2 ≤ 0) := by
    rcases hcases with hc | hc | hc
    · exact Or.inl (fun a ha z hz => by
        simpa only [neg_one_mul, neg_nonneg] using (hc.2 a ha z hz).2.2.2)
    · exact Or.inl (fun a ha z hz => by
        simpa only [neg_one_mul, neg_nonneg] using (hc.2 a ha z hz).2.2.2)
    · exact Or.inr (fun a ha z hz => by
        simpa only [neg_one_mul, neg_nonpos] using (hc.2 a ha z hz).2.2.2)
  obtain ⟨H₀, K₀, hK₀, hK₀s, hfix₀, hfixi₀, e₀, hs₀, ht₀, hl₀, hr₀, hz₀,
    δ₀, hδ₀, hδ₀lt, hK₀eq, hH₀, hHi₀, hloc₀, η₀, hη₀, hη₀range⟩ :=
    exists_smooth_rounding_of_band_cut hγ B (by norm_num : (1 : ℝ) ^ 2 = 1)
      hr hrlt hk hcut hcore hJ₀ hprofile₀
  obtain ⟨H₁, K₁, hK₁, hK₁s, hfix₁, hfixi₁, e₁, hs₁, ht₁, hl₁, hr₁, hz₁,
    δ₁, hδ₁, hδ₁lt, hK₁eq, hH₁, hHi₁, hloc₁, η₁, hη₁, hη₁range⟩ :=
    exists_smooth_rounding_of_band_cut hγ B (by norm_num : (-1 : ℝ) ^ 2 = 1)
      hr hrlt hk hcut.symm hcore hJ₁ hprofile₁
  refine ⟨A₀, A₁, hcut, hJ₀, hJ₁, Ω, V₀, V₁, hband, hcover, hdisj,
    hn₀, hn₁, hcomp₀, hcomp₁, hcl₀, hcl₁, hupper, hlower, hedgearcs,
    r, hr, hrlt, k, hk, hkh, hcases, H₀, H₁, K₀, K₁, hK₀, hK₁, hK₀s, hK₁s,
    hfix₀, hfixi₀, hfix₁, hfixi₁, e₀, e₁, hs₀, hs₁, ht₀, ht₁,
    by simpa only [one_mul] using hl₀, by simpa only [one_mul] using hr₀,
    by simpa only [neg_one_mul] using hl₁, by simpa only [neg_one_mul] using hr₁, hz₀, hz₁,
    δ₀, hδ₀, hδ₀lt, δ₁, hδ₁, hδ₁lt, hK₀eq, hK₁eq, hH₀, hHi₀, hH₁, hHi₁, hloc₀, hloc₁,
    η₀, η₁, hη₀, hη₁, hη₀range, hη₁range⟩

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/BandCutRounding.lean ======
