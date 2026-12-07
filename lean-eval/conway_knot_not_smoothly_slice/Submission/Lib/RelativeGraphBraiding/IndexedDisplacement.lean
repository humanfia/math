-- Adapted from: here:o004
import Mathlib
import Submission.Lib.PolygonRounding.RoundFamily

namespace Submission.Lib.RelativeGraphBraiding

open LeanEval.KnotTheory Set Function Filter Metric
open scoped Topology NNReal unitInterval

noncomputable section

-- The ambient displacement lemma is adapted from this tree's accepted o013,
-- Submission/Obl/Piccirillo__inscribedPolygonRoundings/Ambient.lean.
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
    exact (hG z).dist_fixedPoint_le (inv p)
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

/-- Displacements satisfying a secant estimate on an indexed subset extend to
an ambient isotopy realizing their entire linear interpolation. -/
theorem motion_of_displacement_bound {A : Type*} (f e : A → R3) (c : ℝ≥0)
    (hsmall : lipschitzExtensionConstant R3 * c ≤ 1/2)
    (h : ∀ a b, dist (e a) (e b) ≤ (c : ℝ) * dist (f a) (f b)) :
    ∃ Φ : TopAmbientIsotopy, ∀ t : unitInterval, ∀ a, Φ.H t (f a) = f a + (t : ℝ) • e a := by
  classical
  cases isEmpty_or_nonempty A with
  | inl hA => exact ⟨Submission.Lib.PolygonRounding.identityIsotopy, fun _ a => isEmptyElim a⟩
  | inr hA =>
    let u (x : R3) := e (invFun f x)
    have hu (a : A) : u (f a) = e a := by
      have he := h (invFun f (f a)) a
      have hx := invFun_eq (mem_range_self a : f a ∈ range f)
      exact dist_le_zero.mp (he.trans_eq (by rw [hx, dist_self, mul_zero]))
    have hlip : LipschitzOnWith c u (range f) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      simpa only [hu] using h a b
    obtain ⟨v,hv,huv⟩ := hlip.extend_finite_dimension
    obtain ⟨Φ,hΦ⟩ := ambient_displacement v (hv.weaken hsmall)
    refine ⟨Φ,fun t a => ?_⟩
    rw [hΦ, ← huv (mem_range_self a), hu]

end
end Submission.Lib.RelativeGraphBraiding
