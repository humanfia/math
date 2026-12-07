-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CapRegion.lean.
import Submission.Lib.PolyhedralPairs

/-! Recovering a compact solid in its bottom layers from its surface. -/

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set Filter Metric LeanEval.KnotTheory
open scoped Topology

/-- Every horizontal line through a compact set has extreme points on the
ambient frontier, even when the horizontal section has empty interior. -/
theorem horizontal_frontier_segment {P : Set R3} (hP : IsCompact P) {x : R3} (hx : x ∈ P) :
    ∃ p ∈ frontier P, ∃ q ∈ frontier P, p 2 = x 2 ∧ q 2 = x 2 ∧ x ∈ segment ℝ p q := by
  let e : R3 := EuclideanSpace.single 0 1
  let o := x - (x 0) • e
  let l := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight e).toAffineMap + AffineMap.const ℝ ℝ o
  have hl (t : ℝ) : l t = t • e + o := rfl
  have he0 (t : ℝ) : l t 0 = t := by simp [hl,o,e,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
  have he1 (t : ℝ) : l t 1 = x 1 := by simp [hl,o,e,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
  have he2 (t : ℝ) : l t 2 = x 2 := by simp [hl,o,e,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
  have hlx : l (x 0) = x := by rw [hl]; dsimp [o]; abel
  let C := {y : R3 | y 1 = x 1} ∩ {y : R3 | y 2 = x 2}
  have hcl : IsClosed C := (isClosed_eq (EuclideanSpace.proj (1 : Fin 3)).continuous continuous_const).inter
    (isClosed_eq (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const)
  let I := (EuclideanSpace.proj (0 : Fin 3)) '' (P ∩ C)
  have hI : IsCompact I := (hP.inter_right hcl).image (EuclideanSpace.proj 0).continuous
  have hm (t : ℝ) : t ∈ I ↔ l t ∈ P := by
    constructor
    · rintro ⟨y,⟨hy,hyc⟩,he⟩
      have he' : y 0 = t := he
      have eql : l t = y := by
        ext i
        fin_cases i
        · exact (he0 t).trans he'.symm
        · exact (he1 t).trans hyc.1.symm
        · exact (he2 t).trans hyc.2.symm
      exact eql ▸ hy
    · intro hyp
      exact ⟨l t,⟨hyp,he1 _,he2 _⟩,he0 _⟩
  have hxi := (hm (x 0)).mpr (by rwa [hlx])
  obtain ⟨a,ha,hmin⟩ := hI.exists_isMinOn ⟨_,hxi⟩ continuous_id.continuousOn
  obtain ⟨b,hb,hmax⟩ := hI.exists_isMaxOn ⟨_,hxi⟩ continuous_id.continuousOn
  have near {t : ℝ} (h : l t ∈ interior P) : ∀ᶠ s in 𝓝 t, s ∈ I :=
    mem_of_superset (l.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp h)) (fun s hs => (hm s).mpr hs)
  have hab : x 0 ∈ Icc a b := ⟨hmin hxi,hmax hxi⟩
  refine ⟨l a, ⟨subset_closure ((hm _).mp ha), fun h => ?_⟩,
    l b, ⟨subset_closure ((hm _).mp hb), fun h => ?_⟩, he2 _, he2 _, ?_⟩
  · obtain ⟨s,hs,hsI⟩ := (near h).exists_lt
    exact hs.not_ge (hmin hsI)
  · obtain ⟨s,hs,hsI⟩ := (near h).exists_gt
    exact hs.not_ge (hmax hsI)
  · rw [← image_segment, segment_eq_Icc (hab.1.trans hab.2)]
    exact ⟨x 0, hab, hlx⟩

/-- If the frontier of a compact regular solid is contained in the frontier
of a convex body below a given level, then the two solids coincide there
as soon as the first solid has an interior point below that level. -/
theorem equal_lower_region {P D : Set R3} (hp : IsCompact P) (hv : Convex ℝ D)
    (hd : closure (interior D) = D) (b : ℝ)
    (hfront : ∀ x ∈ frontier P, x 2 < b → x ∈ frontier D)
    (hne : ∃ x ∈ interior P, x 2 < b) :
    ∀ x : R3, x 2 < b → (x ∈ P ↔ x ∈ D) := by
  let W := {x : R3 | x 2 < b}
  have ho : IsOpen W := isOpen_lt (EuclideanSpace.proj 2).continuous continuous_const
  have hcD : IsClosed D := hd ▸ isClosed_closure
  have hsub : W ∩ P ⊆ D := by
    intro x hx
    obtain ⟨p,hp',q,hq',hpz,hqz,hs⟩ := horizontal_frontier_segment hp hx.2
    exact hv.segment_subset (hcD.frontier_subset (hfront p hp' (hpz ▸ hx.1)))
      (hcD.frontier_subset (hfront q hq' (hqz ▸ hx.1))) hs
  have hs : W ∩ interior D ⊆ interior P ∪ Pᶜ := by
    intro x hx
    by_cases h : x ∈ P
    · exact Or.inl (by by_contra hn; exact (hfront x ⟨subset_closure h,hn⟩ hx.1).2 hx.2)
    · exact Or.inr h
  have hconv : Convex ℝ W := convex_halfSpace_lt (EuclideanSpace.proj (2 : Fin 3)).toLinearMap.isLinear b
  have hside := (hconv.inter hv.interior).isPreconnected.subset_or_subset isOpen_interior
    hp.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hs
  obtain ⟨z,hzi,hzw⟩ := hne
  have hzd : z ∈ interior D := interior_maximal
    (fun x (hx : x ∈ W ∩ interior P) => hsub ⟨hx.1,interior_subset hx.2⟩)
    (ho.inter isOpen_interior) ⟨hzw,hzi⟩
  have hlow := hside.resolve_right (fun hn => hn ⟨hzw,hzd⟩ (interior_subset hzi))
  intro x hx
  refine ⟨fun h => hsub ⟨hx,h⟩,fun h => ?_⟩
  exact closure_minimal (hlow.trans interior_subset) hp.isClosed (ho.inter_closure ⟨hx,hd.symm ▸ h⟩)

/-- At a unique minimum, small sublevel sets of a compact set fit inside any
prescribed neighborhood of the minimizer. -/
theorem low_section_in_nhds {P : Set R3} (hc : IsCompact P) {p : R3}
    (hmin : ∀ x ∈ P, x ≠ p → p 2 < x 2) {V : Set R3} (hV : V ∈ 𝓝 p) :
    ∃ t : ℝ, p 2 < t ∧ ∀ x ∈ P, x 2 < t → x ∈ V := by
  obtain ⟨U,hUV,hU,hpU⟩ := _root_.mem_nhds_iff.mp hV
  rcases (P \ U).eq_empty_or_nonempty with h | h
  · exact ⟨p 2 + 1, by linarith,fun x hx _ => hUV (by by_contra hn; exact h.subset ⟨hx,hn⟩)⟩
  obtain ⟨z,hz,hl⟩ := (hc.diff hU).exists_isMinOn h (EuclideanSpace.proj (2 : Fin 3)).continuous.continuousOn
  refine ⟨z 2,hmin z hz.1 (fun e => hz.2 (e ▸ hpU)),fun x hx hxz => hUV ?_⟩
  exact by by_contra hn; exact hxz.not_ge (hl (show x ∈ P \ U from ⟨hx,hn⟩))

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
