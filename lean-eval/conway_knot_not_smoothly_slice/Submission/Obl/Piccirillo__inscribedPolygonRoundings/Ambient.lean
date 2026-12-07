import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Secants

open Function Set Metric Filter
open LeanEval.KnotTheory
open scoped Topology NNReal unitInterval ContDiff

namespace Submission.Obl.Piccirillo__inscribedPolygonRoundings

noncomputable section

/-- Add a small Lipschitz displacement to the identity. The inverse depends continuously
on both variables by the a posteriori distance bound for a contraction. -/
theorem ambient_displacement (v : R3 → R3) (hv : LipschitzWith (1/2 : ℝ≥0) v) :
    ∃ Φ : TopAmbientIsotopy, ∀ t : unitInterval, ∀ x : R3,
      Φ.H t x = x + (t : ℝ) • v x := by
  let w (t : ℝ) := max 0 (min t 1)
  have hw : Continuous w := continuous_const.max (continuous_id.min continuous_const)
  have hw₀ (t : ℝ) : 0 ≤ w t := le_max_left ..
  have hw₁ (t : ℝ) : w t ≤ 1 := max_le zero_le_one (min_le_right ..)
  let G (p : ℝ × R3) (x : R3) := p.2 - w p.1 • v x
  have hG (p : ℝ × R3) : ContractingWith (1/2 : ℝ≥0) (G p) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    dsimp [G]
    rw [dist_sub_left, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (hw₀ _)]
    exact (mul_le_of_le_one_left dist_nonneg (hw₁ _)).trans (hv.dist_le_mul x y)
  let inv (p : ℝ × R3) := (hG p).fixedPoint (G p)
  have fix (p : ℝ × R3) : G p (inv p) = inv p := (hG p).fixedPoint_isFixedPt
  have ci : Continuous inv := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hc : Continuous (fun z : ℝ × R3 => dist (inv p) (G z (inv p)) / (1 - (1/2:ℝ))) := by
      dsimp [G]
      fun_prop
    have hz : dist (inv p) (G p (inv p)) / (1 - (1/2:ℝ)) = 0 := by simp [fix]
    apply squeeze_zero (fun _ => dist_nonneg) _ (hz ▸ hc.continuousAt.tendsto)
    intro z
    rw [dist_comm (inv z)]
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      (hG z).dist_fixedPoint_le (inv p)
  let Φ : TopAmbientIsotopy := {
    H := fun t x => x + w t • v x
    Hinv := fun t y => inv (t,y)
    continuous := continuous_snd.add ((hw.comp continuous_fst).smul (hv.continuous.comp continuous_snd))
    continuous_inv := ci
    inv_left := by
      intro t x
      apply ((hG (t,x + w t • v x)).fixedPoint_unique ?_).symm
      change x + w t • v x - w t • v x = x
      abel
    inv_right := by
      intro t y
      have he := fix (t,y)
      change y - w t • v (inv (t,y)) = inv (t,y) at he
      exact (sub_eq_iff_eq_add.mp he).symm
    start := by funext x; simp [w] }
  refine ⟨Φ,fun t x => ?_⟩
  change x + max 0 (min (t:ℝ) 1) • v x = _
  rw [min_eq_left t.2.2, max_eq_right t.2.1]

/-- One tolerance works for all periodic displacements and all interpolation times. -/
theorem stability_radius (J : Knot) :
    ∃ k : ℝ≥0, 0 < k ∧ (∀ s, (k:ℝ) < ‖deriv J.curve s‖) ∧
      ∀ (e : ℝ → R3), Periodic e period → LipschitzWith k e →
        ∃ Φ : TopAmbientIsotopy, ∀ t : unitInterval, ∀ s : ℝ,
          Φ.H t (J.curve s) = J.curve s + (t : ℝ) • e s := by
  obtain ⟨b,hb,hspeed,hchord⟩ := chord_bound J
  let L := lipschitzExtensionConstant R3
  let k : ℝ≥0 := ⟨b / (2*((L:ℝ)+1)), by positivity⟩
  let c : ℝ≥0 := ⟨(k:ℝ)/b, div_nonneg k.2 hb.le⟩
  have hden : 0 < 2*((L:ℝ)+1) := by positivity
  have hk : 0 < k := div_pos hb hden
  have hkb : (k:ℝ) < b := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith [mul_nonneg hb.le L.2]
  have hsmall : L*c ≤ (1/2 : ℝ≥0) := by
    change (L:ℝ)*(b/(2*((L:ℝ)+1))/b) ≤ ((1/2 : ℝ≥0) : ℝ)
    push_cast
    field_simp
    nlinarith [L.2]
  refine ⟨k,hk,fun s => hkb.trans_le (hspeed s),?_⟩
  intro e hper hl
  have he := hchord e k hper hl
  let u (x : R3) := e (invFun J.curve x)
  have hu (s : ℝ) : u (J.curve s) = e s := by
    have hx := invFun_eq (mem_range_self s : J.curve s ∈ range J.curve)
    have hle := he (invFun J.curve (J.curve s)) s
    rw [hx,dist_self,mul_zero] at hle
    exact dist_le_zero.mp hle
  have hlip : LipschitzOnWith c u (range J.curve) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    rw [hu,hu]
    exact he s t
  obtain ⟨v,hv,huv⟩ := hlip.extend_finite_dimension
  obtain ⟨Φ,hΦ⟩ := ambient_displacement v (hv.weaken hsmall)
  exact ⟨Φ,fun t s => by rw [hΦ, ← huv (mem_range_self s),hu]⟩

/-- A smooth periodic endpoint within the tolerance is joined by linear interpolation.
The velocity never vanishes and injectivity follows from the ambient extension. -/
theorem smoothMotion_of_displacement (J : Knot) (k : ℝ≥0)
    (hspeed : ∀ s, (k:ℝ) < ‖deriv J.curve s‖)
    (g : ℝ → R3) (hg : ContDiff ℝ ∞ g) (hp : Periodic g period)
    (he : LipschitzWith k (g - J.curve)) (Φ : TopAmbientIsotopy)
    (hΦ : ∀ t : unitInterval, ∀ s : ℝ,
      Φ.H t (J.curve s) = J.curve s + (t : ℝ) • (g - J.curve) s) :
    Submission.Lib.KnotMotion.SmoothMotion (range J.curve) (range g) := by
  let e := g - J.curve
  have hse : ContDiff ℝ ∞ e := hg.sub J.smooth
  let F (t : unitInterval) (s : ℝ) := J.curve s + (t:ℝ) • e s
  have hd t s : deriv (F t) s = deriv J.curve s + (t:ℝ) • deriv e s := by
    apply HasDerivAt.deriv
    exact ((J.smooth.differentiable (by simp) s).hasDerivAt).add
      (((hse.differentiable (by simp) s).hasDerivAt).const_smul (t:ℝ))
  let A (t : unitInterval) : Knot := {
    curve := F t
    smooth := J.smooth.add ((contDiff_const (c := (t:ℝ))).smul hse)
    periodic := fun s => by simp [F,e,hp s,J.periodic s]
    injOn := by
      intro u hu v hv heq
      rw [show F t u = _ from (hΦ t u).symm, show F t v = _ from (hΦ t v).symm] at heq
      exact J.injOn hu hv (LeftInverse.injective (Φ.inv_left (t:ℝ)) heq)
    immersion := by
      intro s hzero
      rw [hd,add_eq_zero_iff_eq_neg] at hzero
      have hnorm : ‖deriv J.curve s‖ ≤ k := calc
        _ = (t:ℝ) * ‖deriv e s‖ := by
          conv_lhs => rw [hzero]
          rw [norm_neg,norm_smul, Real.norm_eq_abs,abs_of_nonneg t.2.1]
        _ ≤ ‖deriv e s‖ := mul_le_of_le_one_left (norm_nonneg _) t.2.2
        _ ≤ k := norm_deriv_le_of_lipschitz he
      exact (hspeed s).not_ge hnorm }
  have hj' := (contDiff_infty_iff_deriv.mp J.smooth).2.continuous
  have he' := (contDiff_infty_iff_deriv.mp hse).2.continuous
  refine ⟨A,?_,?_,?_,?_⟩
  · change Continuous (fun p : unitInterval × ℝ => J.curve p.2 + (p.1:ℝ) • e p.2)
    exact (J.smooth.continuous.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul (hse.continuous.comp continuous_snd))
  · change Continuous (fun p : unitInterval × ℝ => deriv (F p.1) p.2)
    simp only [hd]
    fun_prop
  · change range (F 0) = _
    simp [F]
  · change range (F 1) = _
    simp [F,e]

end
end Submission.Obl.Piccirillo__inscribedPolygonRoundings
