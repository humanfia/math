-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SmoothRelative.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.SmoothGerms
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Relative

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology ContDiff

theorem isOpen_PLAt (h : R3 → R3) : IsOpen {x | PLAt h x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨F, hF⟩
  filter_upwards [eventually_eventually_nhds.mpr hF] with y hy using ⟨F, hy⟩

/-- A single smooth open chart may cover just those marked points whose germ
is not yet piecewise affine. -/
def SmoothOffPL (h : R3 ≃ₜ R3) (S : Set R3) : Prop :=
  ∃ O : Set R3, IsOpen O ∧ ContDiffOn ℝ ∞ h O ∧ ContDiffOn ℝ ∞ h.symm (h '' O) ∧
    ∀ x ∈ S, PLAt h x ∨ x ∈ O

/-- Restrict a smooth-germ replacement to a prescribed open region,
preserving all marked germs in its complement. -/
theorem approximate_smooth_off_PL (h : R3 ≃ₜ R3) {S U : Set R3} (hc : IsCompact S)
    (ho : IsOpen U) (outside : ∀ x ∈ S, x ∉ U → PLAt h x)
    (reg : SmoothOffPL h S) {δ : ℝ} (hd : 0 < δ) :
    ∃ (p : R3 ≃ₜ R3) (D : Set R3), IsCompact D ∧ D ⊆ U ∧ EqOn p h Dᶜ ∧
      (∀ x, dist (p x) (h x) < δ) ∧ ∀ x ∈ S, PLAt p x := by
  obtain ⟨O, hO, sm, si, part⟩ := reg
  let K := S \ {x | PLAt h x}
  have hK : IsCompact K := hc.diff (isOpen_PLAt h)
  have hin : K ⊆ O ∩ U := by
    intro x hx
    exact ⟨(part x hx.1).resolve_left hx.2, by_contra fun hn => hx.2 (outside x hx.1 hn)⟩
  obtain ⟨p,D,hD,sD,eq,small,onK,old⟩ := replace_smooth_germs h hK (hO.inter ho) hin
    (sm.mono inter_subset_left) (si.mono (image_mono inter_subset_left)) hd
  refine ⟨p,D,hD,sD.trans inter_subset_right,eq,small,fun x hx => ?_⟩
  by_cases hpl : PLAt h x
  · exact old x hpl
  · exact onK x ⟨hx,hpl⟩

/-- The stated tube approximation in the case that all missing affine germs
along the axis belong to the smooth locus of the chart and its inverse. -/
theorem approximation_of_smooth_off_PL (a b : R3) (h : R3 ≃ₜ R3) {r s ε : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε)
    (caps : FormulasOn h (ball a (2*r) ∪ ball b (2*r))) (reg : SmoothOffPL h (segment ℝ a b)) :
    ∃ p : R3 → R3, ContinuousOn p (cthickening s (segment ℝ a b)) ∧
      InjOn p (cthickening s (segment ℝ a b)) ∧
      EqOn p h (cthickening s (segment ℝ a b) ∩ (ball a r ∪ ball b r)) ∧
      (∀ x ∈ cthickening s (segment ℝ a b), dist (h.symm (p x)) x < ε) ∧
      ∃ w, 0 < w ∧ w ≤ s ∧ FormulasOn p (cthickening w (segment ℝ a b)) := by
  have hc : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ,hδ,tol⟩ := inverse_error_threshold h hc.cthickening hε (K := cthickening s (segment ℝ a b))
  let C := closedBall a r ∪ closedBall b r
  have hC : IsClosed C := isClosed_closedBall.union isClosed_closedBall
  have inc : C ⊆ ball a (2*r) ∪ ball b (2*r) :=
    union_subset_union (closedBall_subset_ball (by linarith)) (closedBall_subset_ball (by linarith))
  have cpl : ∀ x ∈ segment ℝ a b, x ∉ Cᶜ → PLAt h x := by
    obtain ⟨F,hF⟩ := caps
    intro x _ hx
    exact ⟨F, mem_of_superset ((isOpen_ball.union isOpen_ball).mem_nhds (inc (not_not.mp hx)))
      (fun y hy => hF y hy)⟩
  obtain ⟨p,D,_,sD,eq,small,pl⟩ := approximate_smooth_off_PL h hc hC.isOpen_compl cpl reg hδ
  exact ⟨p,p.continuous.continuousOn,p.injective.injOn,
    fun x hx => eq (fun hy => sD hy ((union_subset_union ball_subset_closedBall ball_subset_closedBall) hx.2)),
    fun x hx => tol x hx _ (small x), formulas_on_thickening hc pl hs⟩

/-- A two-ended topological straightening need only make its remaining
non-PL germs smooth. No uniform approximation is needed in this input. -/
def PreparesSmoothDiameters : Prop :=
  ∀ (γ : ℝ →ᵃ[ℝ] R3), Isometry γ → ∀ l r : ℝ, l < r → ∀ h : R3 ≃ₜ R3,
    PLAt h (γ l) → PLAt h (γ r) →
    ∃ u : R3 ≃ₜ R3, SupportedIn u (diameterBall γ l r) ∧
      SmoothOffPL (u.trans h) (γ '' Icc l r)

theorem straightens_of_smooth_preparation (prep : PreparesSmoothDiameters) : StraightensDiameters := by
  intro γ speed l r hlt h hl hr
  obtain ⟨u,su,reg⟩ := prep γ speed l r hlt h hl hr
  have ep (t : ℝ) (ht : t = l ∨ t = r) : PLAt (u.trans h) (γ t) := by
    have hpl : PLAt h (γ t) := ht.elim (fun hi => hi ▸ hl) (fun hi => hi ▸ hr)
    apply hpl.congr
    refine (su.eq_near ?_).fun_comp h
    rw [point_mem_diameterBall speed]
    rcases ht with rfl | rfl
    · exact fun hh => lt_irrefl _ hh.1
    · exact fun hh => lt_irrefl _ hh.2
  have outside : ∀ x ∈ γ '' Icc l r, x ∉ diameterBall γ l r → PLAt (u.trans h) x := by
    rintro _ ⟨t, ht, rfl⟩ hn
    apply ep t
    rw [point_mem_diameterBall speed] at hn
    exact or_iff_not_imp_left.mpr (fun hne => le_antisymm ht.2
      (le_of_not_gt fun h => hn ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), h⟩))
  obtain ⟨p,D,hD,sD,eq,_,ppl⟩ := approximate_smooth_off_PL (u.trans h)
    (isCompact_Icc.image speed.continuous) isOpen_ball outside reg zero_lt_one
  obtain ⟨L,hL,sL,fix⟩ := su
  refine ⟨p.trans h.symm, ⟨L ∪ D,hL.union hD,union_subset sL sD,?_⟩, fun t ht => ?_⟩
  · intro x hx
    change h.symm (p x) = x
    rw [eq (fun h => hx (Or.inr h)), Homeomorph.trans_apply, h.symm_apply_apply, fix (fun h => hx (Or.inl h))]
    rfl
  · apply (ppl (γ t) (mem_image_of_mem γ ht)).congr
    exact Eventually.of_forall fun x => h.apply_symm_apply (p x)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
