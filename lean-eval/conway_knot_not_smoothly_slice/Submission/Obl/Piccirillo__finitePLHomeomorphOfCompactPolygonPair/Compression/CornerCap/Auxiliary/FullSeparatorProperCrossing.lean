-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/FullSeparatorProperCrossing.lean.
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Characters
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.BuildZ
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfacePrimeOuterAction

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.FullSeparatorProperCrossing
section

open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ
open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_full_separator_proper_crossing.isConnected_inter_of_simplyConnected_open_cover, obligation o148, Submission/Obl/hs_full_separator_proper_crossing/OpenCoverIntersection.lean:26-130, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o082/x0221, commit 17b52df,
--     Submission/Obl/hs_invariant_surface_model/OpenCoverIntersection.lean.
--     Adapted from this tree's root branch x0001, 3e09e4f3ccb1,
--     Submission/Obl/Root/OpenCoverIntersection.lean. Accepted o004 helpers are imported.
--   where it stands there: namespace Submission.Obl.hs_full_separator_proper_crossing | open Submission.Obl.hs_build_Z | open Set
set_option backward.isDefEq.respectTransparency false in
theorem isConnected_inter_of_simplyConnected_open_cover
    {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {U V : Set X} (hUo : IsOpen U) (hVo : IsOpen V)
    (hUc : IsConnected U) (hVc : IsConnected V) (hUV : U ∪ V = univ) :
    IsConnected (U ∩ V) := by
  classical
  have hSne : (U ∩ V).Nonempty := by
    have h := isPreconnected_univ U V hUo hVo (by rw [hUV])
      (by simpa using hUc.nonempty) (by simpa using hVc.nonempty)
    simpa only [univ_inter] using h
  let S := U ∩ V
  let : LocallyConnectedSpace S := (hUo.inter hVo).locallyConnectedSpace
  have hall : ∀ x y : S, y ∈ connectedComponent x := by
    intro x y
    by_contra hxy
    let q : C(S, ℝ) := ⟨LocallyConstant.charFn ℝ (isClopen_connectedComponent (x := x)),
      (LocallyConstant.charFn ℝ (isClopen_connectedComponent (x := x))).continuous⟩
    have hqx : q x = 1 := by
      exact (LocallyConstant.charFn_eq_one ℝ x (isClopen_connectedComponent (x := x))).2 mem_connectedComponent
    have hqy : q y = 0 := by
      exact (LocallyConstant.charFn_eq_zero ℝ y (isClopen_connectedComponent (x := x))).2 hxy
    have hqbinary (z : S) : q z = 0 ∨ q z = 1 := by
      by_cases hz : z ∈ connectedComponent x
      · exact Or.inr ((LocallyConstant.charFn_eq_one ℝ z (isClopen_connectedComponent (x := x))).2 hz)
      · exact Or.inl ((LocallyConstant.charFn_eq_zero ℝ z (isClopen_connectedComponent (x := x))).2 hz)
    have hPU := (hUo.isConnected_iff_isPathConnected.mp hUc).joinedIn
      x.val x.property.1 y.val y.property.1
    have hQV := (hVo.isConnected_iff_isPathConnected.mp hVc).joinedIn
      x.val x.property.2 y.val y.property.2
    let γ := hPU.somePath
    let η := hQV.somePath
    let P := range γ
    let Q := range η
    have hPc : IsCompact P := isCompact_range γ.continuous
    have hQc : IsCompact Q := isCompact_range η.continuous
    have hPconn : IsPreconnected P := isPreconnected_range γ.continuous
    have hQconn : IsPreconnected Q := isPreconnected_range η.continuous
    have hPU' : P ⊆ U := by
      rintro _ ⟨t, rfl⟩
      exact hPU.somePath_mem t
    have hQV' : Q ⊆ V := by
      rintro _ ⟨t, rfl⟩
      exact hQV.somePath_mem t
    have hxP : x.val ∈ P := ⟨0, γ.source⟩
    have hyP : y.val ∈ P := ⟨1, γ.target⟩
    have hxQ : x.val ∈ Q := ⟨0, η.source⟩
    have hyQ : y.val ∈ Q := ⟨1, η.target⟩
    have hVcU : Vᶜ ⊆ U := by
      intro z hz
      have h : z ∈ U ∪ V := by rw [hUV]; trivial
      exact h.resolve_right hz
    obtain ⟨W, hWo, hVcW, hclWU⟩ :=
      normal_exists_closure_subset hVo.isClosed_compl hUo hVcU
    let A := closure W ∪ P
    let B := Wᶜ ∪ Q
    have hAc : IsClosed A := isClosed_closure.union hPc.isClosed
    have hBc : IsClosed B := hWo.isClosed_compl.union hQc.isClosed
    have hAU : A ⊆ U := union_subset hclWU hPU'
    have hBV : B ⊆ V := union_subset (by
      intro z hz
      by_contra hzV
      exact hz (hVcW hzV)) hQV'
    have hAB : A ∪ B = univ := by
      apply eq_univ_of_forall
      intro z
      by_cases hz : z ∈ W
      · exact Or.inl (Or.inl (subset_closure hz))
      · exact Or.inr (Or.inl hz)
    have hHS : A ∩ B ⊆ S := fun z hz => ⟨hAU hz.1, hBV hz.2⟩
    let j : C(↥(A ∩ B), S) := ⟨Set.inclusion hHS, continuous_inclusion hHS⟩
    obtain ⟨g, hg⟩ := (q.comp j).exists_restrict_eq (hAc.inter hBc)
    have hgeq (z : X) (hz : z ∈ A ∩ B) : g z = q ⟨z, hHS hz⟩ :=
      congrArg (fun h : C(↥(A ∩ B), ℝ) => h ⟨z, hz⟩) hg
    have hgx : g x.val = 1 := (hgeq x.val ⟨Or.inr hxP, Or.inr hxQ⟩).trans hqx
    have hgy : g y.val = 0 := (hgeq y.val ⟨Or.inr hyP, Or.inr hyQ⟩).trans hqy
    let r : X → ℝ := fun z => (2 * Real.pi) * g z
    have hrc : Continuous r := continuous_const.mul g.continuous
    have hcompat : ∀ z ∈ A ∩ B, Circle.exp (r z) = 1 := by
      intro z hz
      have h := hqbinary ⟨z, hHS hz⟩
      rw [← hgeq z hz] at h
      rcases h with h | h <;> simp [r, h]
    obtain ⟨f, hfc, hfA, hfB⟩ := exists_circle_map_of_compatible_lift hAc hBc hrc.continuousOn hcompat
    have hf : Continuous f := continuousOn_univ.mp (hAB ▸ hfc)
    obtain ⟨G, hG⟩ := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfacePrimeOuterAction.exists_log_of_simplyConnected
      (⟨f, hf⟩ : C(X, Circle))
    change ∀ z, Circle.exp (G z) = f z at hG
    have heP : ∀ z ∈ P, Circle.exp (G z) = Circle.exp 0 := by
      intro z hz
      rw [hG, hfA z (Or.inr hz), Circle.exp_zero]
    have heQ : ∀ z ∈ Q, Circle.exp (G z) = Circle.exp (r z) := by
      intro z hz
      rw [hG, hfB z (Or.inr hz)]
    obtain ⟨n, hn⟩ := Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.lift_sub_eq_const hPconn
      G.continuous.continuousOn continuousOn_const heP
    obtain ⟨m, hm⟩ := Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.lift_sub_eq_const hQconn
      G.continuous.continuousOn hrc.continuousOn heQ
    have hnx := hn x.val hxP
    have hny := hn y.val hyP
    have hmx := hm x.val hxQ
    have hmy := hm y.val hyQ
    simp only [r, hgx, hgy, mul_one, mul_zero, sub_zero] at hnx hny hmx hmy
    linarith [Real.pi_pos]
  have hpre : PreconnectedSpace S := preconnectedSpace_iff_connectedComponent.mpr
    (fun x => eq_univ_of_forall (fun y => hall x y))
  exact ⟨hSne, isPreconnected_iff_preconnectedSpace.mpr hpre⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.FullSeparatorProperCrossing
