import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.LipschitzSelection
import Submission.Lib.MarkedSuperlevels.Extension
import Submission.Lib.SmoothTetrahedra

open Set Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.SmoothTetrahedra Submission.Lib.MarkedSuperlevels
open scoped NNReal ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

private theorem compact_inverse_branch (g : R3 ≃ₜ R3) {H U : Set R3}
    (hc : IsCompact H) (ho : IsOpen U) (sub : H ⊆ U) (u : R3 → R3)
    (he : EqOn g u H) (su : ContDiffOn ℝ ∞ u U) (reg : ∀ x ∈ U, Injective (fderiv ℝ u x)) :
    ∃ (w : R3 → R3) (k : ℝ≥0), LipschitzWith k w ∧ ∀ x ∈ H, w (g x) = x := by
  obtain ⟨F,sF,_,_,eF⟩ := compact_germ_extension hc ho sub su
  have eqF : EqOn F g H := fun x hx => (eF x hx).eq_of_nhds.trans (he hx).symm
  have hi : InjOn F H := fun x hx y hy h => g.injective ((eqF hx).symm.trans (h.trans (eqF hy)))
  have hr (x) (hx : x ∈ H) : Injective (fderiv ℝ F x) := by
    rw [(eF x hx).fderiv_eq]
    exact reg x (sub hx)
  obtain ⟨G,sG,invG⟩ := compact_left_inverse sF hc hi hr
  obtain ⟨w,sw,cw,_,ew⟩ := compact_germ_extension (hc.image g.continuous) isOpen_univ
    (subset_univ _) sG.contDiffOn
  obtain ⟨k,hk⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cw sw (by simp)
  exact ⟨w,k,hk,fun x hx => (ew _ (mem_image_of_mem _ hx)).eq_of_nhds.trans ((eqF hx) ▸ invG hx)⟩

/-- A compactly supported homeomorphism with regular smooth formulas on
finitely many closed tetrahedra has a globally Lipschitz inverse. The images
of its faces need not be flat or convex. -/
theorem lipschitz_inverse_of_regular_cover (g : R3 ≃ₜ R3) {D : Set R3}
    (hfix : EqOn g id Dᶜ) (cover : RegularCoverOn g D) :
    ∃ k : ℝ≥0, LipschitzWith k g.symm := by
  classical
  obtain ⟨T,hT,ht⟩ := cover
  have branch (t : T) : ∃ (w : R3 → R3) (k : ℝ≥0),
      LipschitzWith k w ∧ ∀ x ∈ solid t.val, w (g x) = x := by
    obtain ⟨_,u,U,ho,hU,he,su,hr⟩ := ht t.val t.2
    exact compact_inverse_branch g ((finite_range _).isCompact_convexHull ℝ) ho hU u he su hr
  choose w k lip eqw using branch
  let f : Option T → R3 → R3 := fun i => i.elim id w
  let K := max 1 (Finset.univ.sup k)
  refine ⟨K,lipschitz_selection g.symm g.symm.continuous f K (fun i => ?_) (fun y => ?_)⟩
  · cases i with
    | none => exact LipschitzWith.id.weaken (le_max_left ..)
    | some t => exact (lip t).weaken ((Finset.le_sup (Finset.mem_univ t)).trans (le_max_right ..))
  · by_cases hy : g.symm y ∈ D
    · obtain ⟨t,ht,hm⟩ := mem_iUnion₂.mp (hT.symm ▸ hy)
      refine ⟨some ⟨t,ht⟩,?_⟩
      change g.symm y = w ⟨t,ht⟩ y
      simpa only [g.apply_symm_apply] using (eqw ⟨t,ht⟩ _ hm).symm
    · exact ⟨none,((hfix hy).symm.trans (g.apply_symm_apply y))⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
