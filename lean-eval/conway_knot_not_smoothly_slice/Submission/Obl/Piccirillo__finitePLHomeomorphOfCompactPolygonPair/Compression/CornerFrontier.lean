-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerFrontier.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FoldCorner

/-! The transverse two-face rim is exactly the frontier, with ambient
half-space charts and intrinsic plane charts, including its crease. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerModel

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (HasHalfSpaceCharts)
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_cyclic_region_annulus.exists_subspace_chart_of_partialHomeomorph, obligation o162, Submission/Obl/hs_surface_cyclic_region_annulus/SubspaceLocalCharts.lean:8-46, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same-tree o108 branch x0279, commit 3606401, SubspaceLocalCharts.lean.
--   where it stands there: namespace Submission.Obl.hs_surface_cyclic_region_annulus | open Set Topology
/-- Matching two subsets in a partial chart gives a partial chart between
their subspaces. Neither subset has to be open in the ambient space. -/
theorem exists_subspace_chart_of_partialHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (S : Set X) (T : Set Y)
    (hmem : ∀ y ∈ e.source, y ∈ S ↔ e y ∈ T)
    (x : S) (hx : x.val ∈ e.source) :
    ∃ f : OpenPartialHomeomorph S T, x ∈ f.source := by
  classical
  let V : Set S := (Subtype.val : S → X) ⁻¹' e.source
  have hV : IsOpen V := e.open_source.preimage continuous_subtype_val
  let : Nonempty V := ⟨⟨x, hx⟩⟩
  let g : V → T := fun z => ⟨e z.val.val, (hmem z.val.val z.property).mp z.val.property⟩
  let i : V → e.source := fun z => ⟨z.val.val, z.property⟩
  have hi : IsEmbedding i :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict e.source _
  have hgi : IsEmbedding g := (e.isEmbedding_restrict.comp hi).codRestrict T _
  have hrange : range g = (Subtype.val : T → Y) ⁻¹' e.target := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact e.map_source z.property
    · intro hy
      have hzS : e.symm y.val ∈ S := (hmem _ (e.map_target hy)).mpr (by
        rw [e.right_inv hy]
        exact y.property)
      exact ⟨⟨⟨e.symm y.val, hzS⟩, e.map_target hy⟩, Subtype.ext (e.right_inv hy)⟩
  have hgo : IsOpenEmbedding g :=
    ⟨hgi, hrange ▸ e.open_target.preimage continuous_subtype_val⟩
  let l := hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : V → S)
  let k := hgo.toOpenPartialHomeomorph g
  refine ⟨l.symm.trans k, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  constructor
  · change x ∈ l.target
    simp only [l, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨⟨x, hx⟩, rfl⟩
  · change l.symm x ∈ k.source
    exact mem_univ _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.nonempty_chartedSpace_of_charts, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/SubspaceCharts.lean:82-93, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, SubspaceCharts.lean.
--   where it stands there: namespace Submission.Obl.hs_surface_filling_graph_extension
/-- Pointwise choices of charts define a charted-space structure. -/
theorem nonempty_chartedSpace_of_charts
    {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X H, x ∈ e.source) :
    Nonempty (ChartedSpace H X) := by
  classical
  choose e he using h
  exact ⟨{
    atlas := Set.range e
    chartAt := e
    mem_chart_source := he
    chart_mem_atlas := fun x => Set.mem_range_self x }⟩

def planeOfFace : face ≃ₜ Plane where
  toFun z := z.val.2
  invFun u := ⟨(0,u),rfl⟩
  left_inv z := Subtype.ext (Prod.ext z.property.symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

theorem corner_frontier_data {Y : Type} [TopologicalSpace Y] (p : Y → R3) (hp : IsLocalHomeomorph p)
    {ρ : R3 → ℝ} (sρ : ContDiff ℝ ∞ ρ) (rρ : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (σ : ℝ) (unit : σ = 1 ∨ σ = -1) (Ψ : RegularCutoff p ρ) :
    frontier (cornerRegion p ρ σ Ψ.height) = cornerRim p ρ σ Ψ.height ∧
      interior (cornerRim p ρ σ Ψ.height) = ∅ ∧
      HasHalfSpaceCharts (cornerRegion p ρ σ Ψ.height) ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (cornerRim p ρ σ Ψ.height)) := by
  let R := cornerRegion p ρ σ Ψ.height
  let B := cornerRim p ρ σ Ψ.height
  have cs : Continuous (fun z => σ*ρ (p z)) := continuous_const.mul (sρ.continuous.comp hp.continuous)
  have closed : IsClosed R := (isClosed_le Ψ.height.continuous continuous_const).inter (isClosed_le cs continuous_const)
  have inRim : frontier R ⊆ B := by
    intro y hy
    have inR : y ∈ R := closed.closure_eq ▸ hy.1
    refine ⟨inR,?_⟩
    by_contra! hr
    have s0 : σ ≠ 0 := by rcases unit with h|h <;> rw [h] <;> norm_num
    have neg : σ*ρ (p y) < 0 := lt_of_le_of_ne inR.2 (mul_ne_zero s0 hr.2)
    have op := (isOpen_lt Ψ.height.continuous continuous_const : IsOpen {z : Y | Ψ.height z < 0}).inter (isOpen_lt cs continuous_const :
      IsOpen {z : Y | σ * ρ (p z) < 0})
    have sub : {z : Y | Ψ.height z < 0} ∩ {z : Y | σ * ρ (p z) < 0} ⊆ R := fun _ hz => ⟨hz.1.le,hz.2.le⟩
    exact hy.2 (interior_maximal sub op ⟨lt_of_le_of_ne inR.1 hr.1,neg⟩)
  have charts := local_fold p hp sρ rρ σ unit Ψ
  have eq : frontier R = B := by
    refine Subset.antisymm inRim (fun y hy => ?_)
    obtain ⟨e,ye,hR,hB⟩ := charts y hy
    exact (hR.frontier ye).mp (frontier_half ▸ (hB ye).mpr hy)
  refine ⟨eq,(congrArg interior eq.symm).trans (interior_frontier closed),?_,?_⟩
  · let k : Space ≃L[ℝ] R3 := ContinuousLinearEquiv.ofFinrankEq (by simp [Space,Plane,R3,Module.finrank_prod])
    let L : R3 →L[ℝ] ℝ := -(ContinuousLinearMap.fst ℝ ℝ Plane).comp k.symm.toContinuousLinearMap
    have LK (u : Space) : L (k u) = -u.1 := by change -((k.symm (k u)).1) = _; rw [k.symm_apply_apply]
    have nonzero : L ≠ 0 := by
      intro h
      have := LK (1,0)
      rw [h] at this
      norm_num at this
    intro y hy
    obtain ⟨e,ye,hR,hB⟩ := charts y (inRim hy)
    let b := e.trans k.toHomeomorph.toOpenPartialHomeomorph
    refine ⟨b,L,0,nonzero,⟨ye,trivial⟩,fun z hz => ?_⟩
    have lb : L (b z) = -(e z).1 := LK _
    rw [lb,neg_nonneg,neg_eq_zero,eq]
    exact ⟨(hR hz.1).symm,(hB hz.1).symm⟩
  · let k : Plane ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp [Plane,Module.finrank_prod])
    apply nonempty_chartedSpace_of_charts
    intro z
    obtain ⟨e,ze,_,hB⟩ := charts z.val z.property
    obtain ⟨a,za⟩ := exists_subspace_chart_of_partialHomeomorph e B face (fun _ hx => (hB hx).symm) z ze
    exact ⟨a.trans (planeOfFace.trans k.toHomeomorph).toOpenPartialHomeomorph,⟨za,trivial⟩⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerModel
