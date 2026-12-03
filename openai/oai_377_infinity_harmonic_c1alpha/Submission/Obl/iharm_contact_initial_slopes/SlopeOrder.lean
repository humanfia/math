import Submission.Obl.iharm_contact_initial_slopes.ForwardConvexity
import Submission.Obl.iharm_contact_initial_slopes.BackwardAnalysis

open Set Filter
open scoped Topology

namespace Submission.Obl.iharm_contact_initial_slopes

open Submission.Seed.IHarm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Lemma 4.4: small backward slopes are bounded above, in the limit, by every
fixed positive forward slope. -/
theorem backward_slopes_eventually_le {f : E × ℝ → ℝ} {a : ℝ}
    (hsub : IsDirSubsolution stDir {z : E × ℝ | a < z.2} f)
    (hc : ContinuousOn f {z : E × ℝ | a < z.2}) (hf : SubquadGrowth f (Ioi a))
    (z : E × ℝ) (hz : a < z.2) {h : ℝ} (hh : 0 < h)
    {b : ℝ} (hb : (Penv h f z - f z) / h < b) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (f z - Menv r f z) / r < b := by
  classical
  let y : ℝ → E := fun r => if hr : 0 < r ∧ r < z.2 - a then
    (Menv_attained hf hc hr.1 z (by change a < z.2 - r; linarith [hr.2])).choose else z.1
  have hy (r : ℝ) (hr : 0 < r) (ha : r < z.2 - a) :
      Menv r f z = f (y r, z.2 - r) + ‖y r - z.1‖ ^ 2 / (2 * r) := by
    dsimp [y]
    rw [dif_pos ⟨hr, ha⟩]
    exact (Menv_attained hf hc hr z (by change a < z.2 - r; linarith)).choose_spec
  have hwlimit := backward_optimizers_tendsto hf z hz hy
  have hP : ContinuousAt (fun w : E × ℝ => Penv h f w) z :=
    (Penv_continuousAt_pos hf hc isOpen_Ioi hh z (by change a < z.2 + h; linarith)).comp
      (f := fun w : E × ℝ => (h, w)) (by fun_prop)
  have hfc : ContinuousAt f z := hc.continuousAt
    (isOpen_lt continuous_const continuous_snd |>.mem_nhds hz)
  have hS : Tendsto (fun r : ℝ =>
      (Penv h f (y r, z.2 - r) - f (y r, z.2 - r)) / h)
      (𝓝[>] 0) (𝓝 ((Penv h f z - f z) / h)) :=
    ((hP.sub hfc).div_const h).tendsto.comp hwlimit
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ r < z.2 - a ∧ r < h := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : 0 < z.2 - a)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh)] with r hr ha hh'
    exact ⟨hr, ha, hh'⟩
  filter_upwards [hevent, hS.eventually (Iio_mem_nhds hb)] with r hr hsb
  have htime : a < z.2 - r := by linarith [hr.2.1]
  have hcomp := le_Penv hf hr.1 (y r, z.2 - r)
    (by change a < z.2 - r + r; linarith) z.1
  have hcost : ‖z.1 - y r‖ ^ 2 = ‖y r - z.1‖ ^ 2 := by rw [norm_sub_rev]
  simp only [Prod.fst, Prod.snd, sub_add_cancel] at hcomp
  rw [hcost] at hcomp
  have hfirst : (f z - Menv r f z) / r ≤
      (Penv r f (y r, z.2 - r) - f (y r, z.2 - r)) / r := by
    apply div_le_div_of_nonneg_right ?_ hr.1.le
    rw [hy r hr.1 hr.2.1]
    rw [← Prod.eta z] at hcomp
    linarith
  have hmono := forwardSlopeMono f a hsub hc hf (y r, z.2 - r) htime r h hr.1 hr.2.2.le
  exact lt_of_le_of_lt (hfirst.trans hmono) hsb

theorem backwardLowerForwardLower : BackwardLowerForwardLower E := by
  intro f a hsub hc hf z hz A ε hε hlow h hh
  by_contra! hbad
  obtain ⟨b, hb, hbA⟩ := exists_between hbad
  have hu := backward_slopes_eventually_le hsub hc hf z hz hh hb
  have hl : ∀ᶠ r : ℝ in 𝓝[>] 0, A ≤ (f z - Menv r f z) / r := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with r hr hrε
    exact hlow r hr hrε
  obtain ⟨r, hr⟩ := (hu.and hl).exists
  linarith [hr.1, hr.2]

end Submission.Obl.iharm_contact_initial_slopes
