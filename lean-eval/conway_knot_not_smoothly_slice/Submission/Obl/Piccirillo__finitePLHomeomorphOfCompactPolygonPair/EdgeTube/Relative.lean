-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/Relative.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Diameters

open Set Metric LeanEval.KnotTheory Filter
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

private theorem unit_speed_axis (a b : R3) {d : ℝ} (hd : 0 < d) (he : dist a b = d) :
    ∃ γ : ℝ →ᵃ[ℝ] R3, Isometry γ ∧ γ 0 = a ∧ γ d = b := by
  let scale : ℝ →ᵃ[ℝ] ℝ := AffineMap.homothety (0 : ℝ) d⁻¹
  let γ := (AffineMap.lineMap a b).comp scale
  have eval (t : ℝ) : γ t = AffineMap.lineMap a b (t/d) := by
    simp [γ, scale, AffineMap.homothety_apply, smul_eq_mul, div_eq_inv_mul]
  refine ⟨γ, Isometry.of_dist_eq (fun t u => ?_), by simp [eval], by simp [eval, hd.ne']⟩
  rw [eval, eval, dist_lineMap_lineMap, he, Real.dist_eq, ← sub_div,
    abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne', Real.dist_eq]

/-- A controlled correction of the central diameter extends across both
original caps without changing the displacement bound. -/
theorem controlled_caps_of_central_diameter
    (a b : R3) (h : R3 ≃ₜ R3) {r ε : ℝ} (hr : 0 < r)
    (hab : 4*r < dist a b)
    (hcaps : FormulasOn h (ball a (2*r) ∪ ball b (2*r)))
    (central : ∀ γ : ℝ →ᵃ[ℝ] R3, Isometry γ → γ 0 = a → γ (dist a b) = b →
      r < dist a b-r → PLAt h (γ r) → PLAt h (γ (dist a b-r)) →
      ∃ u : R3 ≃ₜ R3, SupportedIn u (diameterBall γ r (dist a b-r)) ∧
        (∀ t ∈ Icc r (dist a b-r), PLAt (u.trans h) (γ t)) ∧ ∀ x, dist (u x) x < ε) :
    ∃ u : R3 ≃ₜ R3, EqOn u id (ball a r ∪ ball b r) ∧
      (∀ x, dist (u x) x < ε) ∧ ∀ x ∈ segment ℝ a b, PLAt (u.trans h) x := by
  let d := dist a b
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨γ, speed, ha, hb⟩ := unit_speed_axis a b hd rfl
  have hgap : r < d-r := by dsimp [d]; linarith
  obtain ⟨F, hF⟩ := hcaps
  have hpl (x : R3) (hx : x ∈ ball a (2*r) ∪ ball b (2*r)) : PLAt h x :=
    ⟨F, mem_of_superset ((isOpen_ball.union isOpen_ball).mem_nhds hx) (fun _ hy => hF _ hy)⟩
  have leftDist (t : ℝ) (ht : 0 ≤ t) : dist (γ t) a = t := by
    rw [← ha, speed.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht]
  have rightDist (t : ℝ) (ht : t ≤ d) : dist (γ t) b = d-t := by
    rw [← hb, speed.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht), neg_sub]
  have hleft (t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ r) : PLAt h (γ t) :=
    hpl _ (Or.inl (mem_ball.mpr ((leftDist t h0).trans_lt (by linarith))))
  have hright (t : ℝ) (ht : d-r ≤ t) (hd' : t ≤ d) : PLAt h (γ t) :=
    hpl _ (Or.inr (mem_ball.mpr ((rightDist t hd').trans_lt (by linarith))))
  obtain ⟨u,hu,haxis,hmove⟩ := central γ speed ha hb hgap (hleft r hr.le le_rfl)
    (hright (d-r) le_rfl (by linarith))
  let c := (r + (d-r))/2
  let R := ((d-r)-r)/2
  have hA : Disjoint (ball a r) (diameterBall γ r (d-r)) := by
    apply ball_disjoint_ball
    change r + R ≤ dist a (γ c)
    rw [dist_comm, leftDist c (by dsimp [c]; linarith)]
    dsimp [R,c]; linarith
  have hB : Disjoint (ball b r) (diameterBall γ r (d-r)) := by
    apply ball_disjoint_ball
    change r + R ≤ dist b (γ c)
    rw [dist_comm, rightDist c (by dsimp [c]; linarith)]
    dsimp [R,c]; linarith
  refine ⟨u, fun x hx => hu.eq_off (Set.disjoint_left.mp (hA.union_left hB) hx),hmove,?_⟩
  intro x hx
  rw [← ha, ← hb, ← image_segment, segment_eq_Icc hd.le] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  by_cases hmid : t ∈ Icc r (d-r)
  · exact haxis t hmid
  · have hout : γ t ∉ diameterBall γ r (d-r) :=
      fun hy => hmid (Ioo_subset_Icc_self ((point_mem_diameterBall speed ..).mp hy))
    have hg : PLAt h (γ t) := by
      rcases lt_or_ge t r with h | h
      · exact hleft t ht.1 h.le
      · exact hright t (le_of_not_ge fun hh => hmid ⟨h, hh⟩) ht.2
    exact hg.congr ((hu.eq_near hout).fun_comp h)

/-- A qualitative change supported inside an open diameter ball suffices for
arbitrarily fine ambient approximation relative to the original caps.
The modified homeomorphism works on all of three-space. -/
theorem controlled_relative_to_caps (straight : StraightensDiameters)
    (a b : R3) (h : R3 ≃ₜ R3) {r ε : ℝ} (hr : 0 < r)
    (hab : 4*r < dist a b) (hε : 0 < ε)
    (hcaps : FormulasOn h (ball a (2*r) ∪ ball b (2*r))) :
    ∃ u : R3 ≃ₜ R3, EqOn u id (ball a r ∪ ball b r) ∧
      (∀ x, dist (u x) x < ε) ∧ ∀ x ∈ segment ℝ a b, PLAt (u.trans h) x := by
  apply controlled_caps_of_central_diameter a b h hr hab hcaps
  intro γ speed _ _ hgap hleft hright
  let d := dist a b
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1/2:ℝ)^n < (ε/2) / ((d-r)-r) :=
    exists_pow_lt_of_lt_one (div_pos (half_pos hε) (sub_pos.mpr hgap)) (by norm_num)
  obtain ⟨u, hu, haxis, hmove⟩ := subdivide_diameter straight γ speed n r (d-r) hgap
    h hleft hright (ε/2) (half_pos hε)
  refine ⟨u,hu,haxis,fun x => ?_⟩
  linarith [hmove x,(lt_div_iff₀ (sub_pos.mpr hgap)).mp hn]

/-- Restrict the ambient change to the requested fixed closed tube. -/
theorem approximation_of_controlled_change
    (a b : R3) (h : R3 ≃ₜ R3) (r s ε : ℝ) (hs : 0 < s)
    (change : ∃ u : R3 ≃ₜ R3, EqOn u id (ball a r ∪ ball b r) ∧
      (∀ x, dist (u x) x < ε) ∧ ∀ x ∈ segment ℝ a b, PLAt (u.trans h) x) :
    ∃ p : R3 → R3, ContinuousOn p (cthickening s (segment ℝ a b)) ∧
      InjOn p (cthickening s (segment ℝ a b)) ∧
      EqOn p h (cthickening s (segment ℝ a b) ∩ (ball a r ∪ ball b r)) ∧
      (∀ x ∈ cthickening s (segment ℝ a b), dist (h.symm (p x)) x < ε) ∧
      ∃ w, 0 < w ∧ w ≤ s ∧ FormulasOn p (cthickening w (segment ℝ a b)) := by
  obtain ⟨u,he,hd,hpl⟩ := change
  have hc : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  refine ⟨u.trans h, (u.trans h).continuous.continuousOn, (u.trans h).injective.injOn,
    fun x hx => congrArg h (he hx.2), fun x _ => ?_,
    formulas_on_thickening hc hpl hs⟩
  simpa only [Homeomorph.trans_apply, h.symm_apply_apply] using hd x

/-- Qualitative relative straightening on diameter balls suffices for the fixed tube. -/
theorem approximation_of_diameter_straightening (straight : StraightensDiameters)
    (a b : R3) (h : R3 ≃ₜ R3) (r s ε : ℝ) (hr : 0 < r) (hab : 4*r < dist a b)
    (hs : 0 < s) (hε : 0 < ε) (caps : FormulasOn h (ball a (2*r) ∪ ball b (2*r))) :
    ∃ p : R3 → R3, ContinuousOn p (cthickening s (segment ℝ a b)) ∧
      InjOn p (cthickening s (segment ℝ a b)) ∧
      EqOn p h (cthickening s (segment ℝ a b) ∩ (ball a r ∪ ball b r)) ∧
      (∀ x ∈ cthickening s (segment ℝ a b), dist (h.symm (p x)) x < ε) ∧
      ∃ w, 0 < w ∧ w ≤ s ∧ FormulasOn p (cthickening w (segment ℝ a b)) := by
  exact approximation_of_controlled_change a b h r s ε hs
    (controlled_relative_to_caps straight a b h hr hab hε caps)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
