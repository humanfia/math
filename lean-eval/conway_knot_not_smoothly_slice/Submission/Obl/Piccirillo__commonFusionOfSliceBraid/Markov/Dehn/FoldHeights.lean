import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.AffineWall
import Submission.Lib.LiftedPolyhedra

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Topology Filter Function LeanEval.KnotTheory
open Lib.LiftedPolyhedra

/-- At a transverse corner both defining half-spaces increase along some
common direction. Their minimum gives an ambient coordinate for the corner. -/
theorem fold_two_heights (L : R3 →L[ℝ] ℝ) (n : R3 →ᵃ[ℝ] ℝ) (c : ℝ) (v : R3)
    (dv : L v = 1) (tan : n.linear v = 0) (nz : n.linear ≠ 0) :
    ∃ (g : R3 ≃ₜ R3) (a : R3 →ᵃ[ℝ] ℝ), a.linear ≠ 0 ∧
      ∀ x, 0 ≤ a (g x) ↔ c ≤ L x ∧ 0 ≤ n x := by
  classical
  obtain ⟨u,hu⟩ := LinearMap.surjective nz 1
  let d := u+(1-L u) • v
  have ld : L d = 1 := by simp [d,dv]
  have nd : n.linear d = 1 := by simp [d,tan,hu]
  let m := L.toLinearMap.toAffineMap - AffineMap.const ℝ R3 c
  let A : Fin 2 → R3 →ᵃ[ℝ] ℝ := ![m,n]
  have slope (i : Fin 2) (_ : i ∈ (Finset.univ : Finset (Fin 2))) : (A i).linear d = 1 := by
    fin_cases i
    · change L d - 0 = 1
      simpa using ld
    · exact nd
  obtain ⟨g,a,_,_,ad,read⟩ := flatten_minimum Finset.univ Finset.univ_nonempty A d slope
  refine ⟨g,a,fun eq => by simp [eq] at ad,fun x => ?_⟩
  rw [read,Finset.le_inf'_iff]
  constructor
  · intro h
    exact ⟨sub_nonneg.mp (h 0 (Finset.mem_univ _)),h 1 (Finset.mem_univ _)⟩
  · rintro ⟨hl,hn⟩ i _
    fin_cases i
    · exact sub_nonneg.mpr hl
    · exact hn

/-- A side read by one nonconstant affine height on a neighborhood has
the correct frontier there. Restrict the actual partial chart to that neighborhood. -/
theorem half_chart_of_eventual {Y : Type*} [TopologicalSpace Y] {C : Set Y} {y : Y}
    (e : OpenPartialHomeomorph Y R3) (src : y ∈ e.source) (a : R3 →ᵃ[ℝ] ℝ) (nz : a.linear ≠ 0)
    (model : ∀ᶠ z in 𝓝 y, z ∈ C ↔ 0 ≤ a (e z)) :
    ∃ (d : OpenPartialHomeomorph Y R3) (L : R3 →L[ℝ] ℝ) (c : ℝ), L ≠ 0 ∧ y ∈ d.source ∧
      ∀ z ∈ d.source, (z ∈ C ↔ c ≤ L (d z)) ∧ (z ∈ frontier C ↔ L (d z) = c) := by
  obtain ⟨W,read,op,wy⟩ := eventually_nhds_iff.mp model
  let d := e.restrOpen W op
  let L := a.linear.toContinuousLinearMap
  let c := -a 0
  have ne : L ≠ 0 := fun eq => nz (LinearMap.ext (fun x => DFunLike.congr_fun eq x))
  have val (x : R3) : a x = L x+a 0 := by simpa [L] using a.map_vadd (0:R3) x
  have m (z : Y) (hz : z ∈ d.source) : z ∈ C ↔ c ≤ L (d z) := by
    rw [read z hz.2,val]
    change 0 ≤ L (e z)+a 0 ↔ -a 0 ≤ L (e z)
    constructor <;> intro hh <;> linarith
  let f (z : d.source) := d z.val
  have hf : IsOpenEmbedding f := d.open_target.isOpenEmbedding_subtypeVal.comp d.toHomeomorphSourceTarget.isOpenEmbedding
  have eq : (Subtype.val : d.source → Y) ⁻¹' C = (L ∘ f) ⁻¹' Ici c := Set.ext (fun z => m z.val z.property)
  have of' := (L.isOpenMap (LinearMap.surjective nz)).comp hf.isOpenMap
  have cf := L.continuous.comp hf.continuous
  have fr : (Subtype.val : d.source → Y) ⁻¹' frontier C = (L ∘ f) ⁻¹' frontier (Ici c) := by
    rw [d.open_source.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val,
      of'.preimage_frontier_eq_frontier_preimage cf,eq]
  rw [frontier_Ici] at fr
  refine ⟨d,L,c,ne,⟨src,wy⟩,fun z hz => ⟨m z hz,?_⟩⟩
  exact Set.ext_iff.mp fr ⟨z,hz⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
