import Submission.Obl.Piccirillo__projectVertexStep.PolygonParameter
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Rounding

open LeanEval.KnotTheory Function Set Metric Filter MeasureTheory ContinuousLinearMap
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology ContDiff Convolution

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- A single linear projection bounds every increasing secant on a parameter interval. -/
def ProjectedSecants (f : ℝ → R3) (L : R3 →L[ℝ] ℝ) (m : ℝ) (U : Set ℝ) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, u ≤ v → m * (v - u) ≤ L (f v - f u)

theorem ProjectedSecants.mono {f : ℝ → R3} {L m} {U V : Set ℝ}
    (h : ProjectedSecants f L m V) (hUV : U ⊆ V) : ProjectedSecants f L m U :=
  fun u hu v hv hle => h u (hUV hu) v (hUV hv) hle

/-- Compactness of one period gives one radius at which every arc is a graph
in a suitable direction. The choice of direction may vary with the arc. -/
theorem uniform_projected_arcs {f : ℝ → R3} (hf : RegularParameter f) :
    ∃ δ > 0, ∀ x : ℝ, ∃ (L : R3 →L[ℝ] ℝ) (m : ℝ), 0 < m ∧
      ProjectedSecants f L m (ball x δ) := by
  choose L r m C hr hm _ hs using hf.bounds
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric (s := Icc 0 period)
    (c := fun x : ℝ => ball x (r x)) isCompact_Icc (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (hr x)⟩)
  refine ⟨δ, hδ, fun x => ?_⟩
  let a := toIcoMod period_pos 0 x
  have ha : a ∈ Icc 0 period := Ico_subset_Icc_self (toIcoMod_mem_Ico' period_pos x)
  obtain ⟨z, hz⟩ := hcover a ha
  refine ⟨L z, m z, hm z, fun u hu v hv huv => ?_⟩
  let k := toIcoDiv period_pos 0 x
  have hball {y : ℝ} (hy : y ∈ ball x δ) : y - k • period ∈ ball a δ := by
    change dist (y - k • period) (x - k • period) < δ
    simpa only [dist_sub_right] using mem_ball.mp hy
  have h := (hs z _ (hz (hball hu)) _ (hz (hball hv)) (sub_le_sub_right huv _)).1
  simpa only [hf.per.sub_zsmul_eq, sub_sub_sub_cancel_right] using h

/-- A normalized convolution averages the projected secants of translates.
The estimate on the original interval survives on the smaller interval. -/
theorem rounded_secants {f : ℝ → R3} (hf : Continuous f) (φ : ContDiffBump (0 : ℝ))
    {L : R3 →L[ℝ] ℝ} {m x r a : ℝ} (hs : ProjectedSecants f L m (ball x r))
    (hroom : a + φ.rOut ≤ r) : ProjectedSecants (roundedCurve f φ) L m (ball x a) := by
  intro u hu v hv huv
  let w := φ.normed volume
  have hi (s : ℝ) : Integrable (fun y => w y • f (s-y)) :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) φ.continuous_normed.locallyIntegrable hf s
  have hvec : roundedCurve f φ v - roundedCurve f φ u =
      ∫ y, (w y • f (v-y) - w y • f (u-y)) := (integral_sub (hi v) (hi u)).symm
  have hineq (y : ℝ) : w y * (m * (v-u)) ≤ L (w y • f (v-y) - w y • f (u-y)) := by
    rw [← smul_sub, map_smul, smul_eq_mul]
    by_cases hy : w y = 0
    · simp [hy]
    have hy' : y ∈ ball (0:ℝ) φ.rOut := φ.support_normed_eq (μ := volume) ▸ hy
    have hshift {z : ℝ} (hz : z ∈ ball x a) : z - y ∈ ball x r := by
      apply mem_ball.mpr
      calc
        dist (z-y) x ≤ dist (z-y) z + dist z x := dist_triangle .. 
        _ = dist y 0 + dist z x := by simp [Real.dist_eq]
        _ < φ.rOut + a := add_lt_add (mem_ball.mp hy') (mem_ball.mp hz)
        _ ≤ r := (add_comm ..).trans_le hroom
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed (μ := volume) y)
    simpa only [sub_sub_sub_cancel_right] using hs _ (hshift hu) _ (hshift hv) (sub_le_sub_right huv y)
  have hij : Integrable (fun y => w y • f (v-y) - w y • f (u-y)) := (hi v).sub (hi u)
  rw [hvec, ← L.integral_comp_comm hij]
  have hiw := integrable_of_integral_eq_one (φ.integral_normed (μ := volume))
  have h := integral_mono (hiw.mul_const _) (L.integrable_comp hij) hineq
  simpa only [w, integral_mul_const, φ.integral_normed, one_mul] using h

theorem ProjectedSecants.interpolate {f g : ℝ → R3} {L m U}
    (hf : ProjectedSecants f L m U) (hg : ProjectedSecants g L m U) (t : unitInterval) :
    ProjectedSecants (fun s => (1 - (t:ℝ)) • f s + (t:ℝ) • g s) L m U := by
  intro u hu v hv huv
  have he : (1-(t:ℝ)) • f v + (t:ℝ) • g v - ((1-(t:ℝ)) • f u + (t:ℝ) • g u) =
      (1-(t:ℝ)) • (f v-f u) + (t:ℝ) • (g v-g u) := by module
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hf _ hu _ hv huv) (sub_nonneg.mpr t.2.2),
    mul_le_mul_of_nonneg_left (hg _ hu _ hv huv) t.2.1]

theorem ProjectedSecants.injOn {f : ℝ → R3} {L m U}
    (hf : ProjectedSecants f L m U) (hm : 0 < m) : InjOn f U := by
  intro a ha b hb he
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha he.symm (le_of_not_ge hab)).symm
  have h := hf a ha b hb hab
  rw [he, sub_self, map_zero] at h
  nlinarith

theorem ProjectedSecants.deriv_ne {f : ℝ → R3} {L m x r}
    (hf : ProjectedSecants f L m (ball x r)) (hm : 0 < m) (hr : 0 < r)
    (hd : DifferentiableAt ℝ f x) : deriv f x ≠ 0 := by
  let q (s : ℝ) := L (f s) - m * s
  have hmono : MonotoneOn q (ball x r) := by
    intro u hu v hv huv
    have h := hf u hu v hv huv
    rw [map_sub] at h
    dsimp [q]
    linarith
  have hq : HasDerivAt q (L (deriv f x) - m) x := by
    have hL : HasDerivAt (fun s => L (f s)) (L (deriv f x)) x :=
      L.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt
    have hM : HasDerivAt (fun s : ℝ => m * s) m x := by
      simpa using (hasDerivAt_id x).const_mul m
    exact hL.fun_sub hM
  have hnonneg := hmono.derivWithin_nonneg (x := x)
  rw [derivWithin_of_mem_nhds (ball_mem_nhds x hr), hq.deriv] at hnonneg
  intro hz
  simp only [hz, map_zero] at hnonneg
  linarith

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
