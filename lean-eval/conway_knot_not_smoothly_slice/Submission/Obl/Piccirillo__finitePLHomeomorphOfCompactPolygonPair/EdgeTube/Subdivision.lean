-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/Subdivision.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Neighborhoods
import Submission.Lib.GermLocalization

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric LeanEval.KnotTheory Filter
open scoped Topology

/-- A source adjustment which is the identity outside a compact subset of U. -/
def SupportedIn (u : R3 ≃ₜ R3) (U : Set R3) : Prop :=
  ∃ K : Set R3, IsCompact K ∧ K ⊆ U ∧ EqOn u id Kᶜ

theorem SupportedIn.eq_off {u : R3 ≃ₜ R3} {U : Set R3} (h : SupportedIn u U)
    {x : R3} (hx : x ∉ U) : u x = x := by
  obtain ⟨K, _, hK, hfix⟩ := h
  exact hfix (fun h => hx (hK h))

theorem SupportedIn.eq_near {u : R3 ≃ₜ R3} {U : Set R3} (h : SupportedIn u U)
    {x : R3} (hx : x ∉ U) : ⇑u =ᶠ[𝓝 x] id := by
  obtain ⟨K, hc, hK, hfix⟩ := h
  exact Filter.mem_of_superset (hc.isClosed.isOpen_compl.mem_nhds (fun h => hx (hK h))) hfix

theorem SupportedIn.mapsTo {u : R3 ≃ₜ R3} {U : Set R3} (h : SupportedIn u U) :
    MapsTo u U U := by
  intro x hx
  by_contra hn
  exact hn ((u.injective (h.eq_off hn)).symm ▸ hx)

theorem SupportedIn.mono {u : R3 ≃ₜ R3} {U V : Set R3} (h : SupportedIn u U)
    (sub : U ⊆ V) : SupportedIn u V := by
  obtain ⟨K, hc, hK, hfix⟩ := h
  exact ⟨K, hc, hK.trans sub, hfix⟩

theorem SupportedIn.trans {u v : R3 ≃ₜ R3} {U : Set R3} (hu : SupportedIn u U)
    (hv : SupportedIn v U) : SupportedIn (u.trans v) U := by
  obtain ⟨K, hc, hK, hfix⟩ := hu
  obtain ⟨L, hd, hL, heq⟩ := hv
  refine ⟨K ∪ L, hc.union hd, union_subset hK hL, fun x hx => ?_⟩
  change v (u x) = x
  rw [hfix (fun hk => hx (Or.inl hk))]
  exact heq (fun hl => hx (Or.inr hl))

theorem SupportedIn.dist_lt {u : R3 ≃ₜ R3} {c : R3} {r : ℝ} (hr : 0 < r)
    (h : SupportedIn u (ball c r)) (x : R3) : dist (u x) x < 2*r := by
  by_cases hx : x ∈ ball c r
  · exact (dist_triangle_right _ _ c).trans_lt
      (by linarith [mem_ball.mp (h.mapsTo hx), mem_ball.mp hx])
  · rw [h.eq_off hx, dist_self]
    positivity

private theorem translation_germ (x d : R3) :
    ∃ (u : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ EqOn u id Kᶜ ∧
      ∀ᶠ y in 𝓝 x, u y = d + y := by
  let t := Homeomorph.addLeft d
  obtain ⟨u, K, hK, hfix, hmove⟩ := Submission.Lib.TorusMotion.localize_bounded_displacement t
    (closedBall x 1) (isCompact_closedBall _ _) (C := ‖d‖) (by intro y; simp [t])
  exact ⟨u, K, hK, hfix, Filter.mem_of_superset (closedBall_mem_nhds _ zero_lt_one) hmove⟩

/-- Copy a known PL germ to a prescribed point. Both its old image and its
domain point are fixed, and the source modification fits in any ball at the point. -/
theorem install_germ (h : R3 ≃ₜ R3) {a : R3} (ha : PLAt h a) (x : R3) {r : ℝ}
    (hr : 0 < r) : ∃ u : R3 ≃ₜ R3, SupportedIn u (ball x r) ∧ u x = x ∧ PLAt (u.trans h) x := by
  classical
  let d := a - x
  let e := h x - h a
  obtain ⟨s, S, hS, hs, hs₁⟩ := translation_germ x d
  obtain ⟨t, T, hT, ht, ht₁⟩ := translation_germ (h a) e
  let u := s.trans (h.trans (t.trans h.symm))
  have hsx : s x = a := (mem_of_mem_nhds hs₁ : s x = d + x).trans (sub_add_cancel _ _)
  have hta : t (h a) = h x := (mem_of_mem_nhds ht₁ : t (h a) = e + h a).trans (sub_add_cancel _ _)
  have ux : u x = x := by simp [u, hsx, hta]
  have hfix : EqOn u id (S ∪ h ⁻¹' T)ᶜ := by
    intro y hy
    change h.symm (t (h (s y))) = y
    rw [hs (fun h => hy (Or.inl h)), id_eq, ht (fun h => hy (Or.inr h)), id_eq,
      h.symm_apply_apply]
  have hcU : IsCompact (S ∪ h ⁻¹' T) := hS.union (h.isCompact_preimage.mpr hT)
  have nbd : ball x r ∩ u ⁻¹' ball x r ∈ 𝓝 x :=
    inter_mem (ball_mem_nhds x hr) (u.continuous.continuousAt.preimage_mem_nhds
      (by rw [ux]; exact ball_mem_nhds x hr))
  obtain ⟨ρ, hρ, hin⟩ := Metric.mem_nhds_iff.mp nbd
  let K := closedBall x (ρ / 2)
  have hsub : K ⊆ ball x r ∩ u ⁻¹' ball x r := (closedBall_subset_ball (half_lt_self hρ)).trans hin
  obtain ⟨v, L, hL, hball, hv, hvu⟩ := Submission.Lib.GermLocalization.restrict_support_to_ball
    u hcU hfix (isCompact_closedBall x (ρ / 2)) x hr
    (union_subset (fun y hy => (hsub hy).1) (image_subset_iff.mpr (fun y hy => (hsub hy).2)))
  have hvn : ⇑v =ᶠ[𝓝 x] ⇑u := mem_of_superset (closedBall_mem_nhds x (half_pos hρ)) hvu
  refine ⟨v, ⟨L, hL, hball, hv⟩, hvn.eq_of_nhds.trans ux, ?_⟩
  obtain ⟨F, hF⟩ := ha
  let translate (v : R3) := (AffineEquiv.constVAdd ℝ R3 v).toAffineMap
  let formula (A : R3 →ᵃ[ℝ] R3) := (translate e).comp (A.comp (translate d))
  have ts : Tendsto s (𝓝 x) (𝓝 a) := hsx ▸ s.continuous.continuousAt
  refine ⟨F.image formula, ?_⟩
  filter_upwards [hvn, hs₁, ts hF, (h.continuous.continuousAt.tendsto.comp ts) ht₁] with
    y hy hsy hfy hty
  obtain ⟨A, hA, hAy⟩ := hfy
  refine ⟨formula A, Finset.mem_image_of_mem _ hA, ?_⟩
  change h (v y) = e + A (d + y)
  rw [hy]
  change h (h.symm (t (h (s y)))) = _
  change t (h (s y)) = e + h (s y) at hty
  rw [h.apply_symm_apply, hty, hAy, hsy]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
