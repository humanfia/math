import Submission.Obl.iharm_barycentric_regular.EnvelopeComparison
import Submission.Obl.iharm_barycentric_regular.LogGrowth

/-!
Written on o011 branch x0029 for this child of Proposition 5.4.
 Fixed-length convergence of barycentric envelopes. -/

open scoped BigOperators Topology
open Set Filter

namespace Submission.Obl.iharm_barycentric_regular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma dualValue_tendsto_of_locallyUniform {g : ℕ → E → ℝ} {f : E → ℝ}
    (hg : ∀ n, Continuous (g n)) (hf : Continuous f)
    (hlim : TendstoLocallyUniformly g f atTop)
    {a b B X : ℝ} (hb : 0 < b)
    (hgu : ∀ n y, g n y ≤ a - b * ‖y‖ ^ 2) (hfu : ∀ y, f y ≤ a - b * ‖y‖ ^ 2)
    (hgl : ∀ n y, ‖y‖ ≤ X + 1 → B ≤ g n y) (hfl : ∀ y, ‖y‖ ≤ X + 1 → B ≤ f y)
    {x : E} (hx : ‖x‖ ≤ X) :
    Tendsto (fun n => dualValue (g n) x) atTop (𝓝 (dualValue f x)) := by
  obtain ⟨R, hR, hcompare⟩ := dualValue_compact_comparison (E := E) a b B X hb
  have hunif : TendstoUniformlyOn g f atTop (Metric.closedBall (0 : E) R) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).1
      hlim.tendstoLocallyUniformlyOn
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hevent := (Metric.tendstoUniformlyOn_iff.1 hunif) (ε / 2) (by positivity)
  filter_upwards [hevent] with n hn
  have he : |dualValue (g n) x - dualValue f x| ≤ ε / 2 :=
    hcompare (g n) f (hg n) hf (hgu n) hfu (hgl n) hfl x hx (ε / 2) (by
      intro y hy
      have h := hn y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
      simpa only [Real.dist_eq, abs_sub_comm] using h.le)
  simpa only [Real.dist_eq] using he.trans_lt (by linarith : ε / 2 < ε)


lemma barycentricEnvelope_tendsto_of_log_growth {G : ℝ} (hG : 0 ≤ G)
    {u : ℕ → E × ℝ → ℝ} {f : E × ℝ → ℝ}
    (hu : ∀ n, Continuous (u n)) (hf : Continuous f)
    (hlim : TendstoLocallyUniformly u f atTop)
    (hbox : ∀ n, ∀ K : ℝ, 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K →
      |u n (y, t)| ≤ G * K * (1 + Real.log K) ^ 2)
    {s : ℝ} (hs : 0 < s) (z : E × ℝ) :
    Tendsto (fun n => barycentricEnvelope s (fun y => u n (y, z.2)) z.1) atTop
      (𝓝 (barycentricEnvelope s (fun y => f (y, z.2)) z.1)) := by
  have hboxf : ∀ K : ℝ, 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K →
      |f (y, t)| ≤ G * K * (1 + Real.log K) ^ 2 := by
    intro K hK y t hy ht
    have hp := (hlim.tendstoLocallyUniformlyOn :
      TendstoLocallyUniformlyOn u f atTop Set.univ).tendsto_at (Set.mem_univ (y, t))
    exact le_of_tendsto' hp.abs (fun n => hbox n K hK y t hy ht)
  let ε := 1 / (4 * s)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨A, hA, hbound⟩ := log_box_growth_uniform_quadratic_bound (E := E) hG
    (by positivity : 0 < |z.2| + 1) hε
  let X := ‖z.1‖
  let B := -A - 3 * ε * (X + 1) ^ 2
  let g : ℕ → E → ℝ := fun n y => u n (y, z.2) - ‖y‖ ^ 2 / (2 * s)
  let v : E → ℝ := fun y => f (y, z.2) - ‖y‖ ^ 2 / (2 * s)
  have hcoeff : ∀ y : E, ‖y‖ ^ 2 / (2 * s) = 2 * ε * ‖y‖ ^ 2 := by
    intro y
    dsimp [ε]
    field_simp <;> ring
  have bounds : ∀ F : E × ℝ → ℝ,
      (∀ y, |F (y, z.2)| ≤ A + ε * ‖y‖ ^ 2) →
      (∀ y, F (y, z.2) - ‖y‖ ^ 2 / (2 * s) ≤ A - ε * ‖y‖ ^ 2) ∧
      (∀ y, ‖y‖ ≤ X + 1 → B ≤ F (y, z.2) - ‖y‖ ^ 2 / (2 * s)) := by
    intro F hF
    constructor
    · intro y
      rw [hcoeff]
      have hh := (le_abs_self _).trans (hF y)
      linarith
    · intro y hy
      rw [hcoeff]
      have hlo := neg_le_of_abs_le (hF y)
      have hy2 : ‖y‖ ^ 2 ≤ (X + 1) ^ 2 := by dsimp [X] at *; nlinarith [norm_nonneg y, norm_nonneg z.1]
      have hmul := mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ 3 * ε)
      dsimp [B]
      linarith
  have ubounds : ∀ n, (∀ y, g n y ≤ A - ε * ‖y‖ ^ 2) ∧
      (∀ y, ‖y‖ ≤ X + 1 → B ≤ g n y) := by
    intro n
    exact bounds (u n) (fun y => hbound (u n) (hbox n) y z.2 (by linarith))
  have fbounds : (∀ y, v y ≤ A - ε * ‖y‖ ^ 2) ∧
      (∀ y, ‖y‖ ≤ X + 1 → B ≤ v y) :=
    bounds f (fun y => hbound f hboxf y z.2 (by linarith))
  have hslice := hlim.comp (fun y : E => (y, z.2)) (continuous_id.prodMk continuous_const)
  have hgv : TendstoLocallyUniformly g v atTop := by
    rw [Metric.tendstoLocallyUniformly_iff] at hslice ⊢
    intro δ hδ x
    obtain ⟨U, hU, hUnif⟩ := hslice δ hδ x
    refine ⟨U, hU, hUnif.mono ?_⟩
    intro n hn y hy
    simpa only [g, v, Function.comp_apply, Real.dist_eq, sub_sub_sub_cancel_right] using hn y hy
  have hdual := dualValue_tendsto_of_locallyUniform
    (g := g) (f := v) (fun n => by dsimp [g]; fun_prop) (by dsimp [v]; fun_prop)
    hgv hε (fun n => (ubounds n).1) fbounds.1 (fun n => (ubounds n).2) fbounds.2 (le_refl ‖z.1‖)
  have huEq : ∀ n, barycentricEnvelope s (fun y => u n (y, z.2)) z.1 =
      dualValue (g n) z.1 + ‖z.1‖ ^ 2 / (2 * s) := by
    intro n
    exact barycentricEnvelope_eq_dualValue ((hu n).comp (continuous_id.prodMk continuous_const))
      ⟨A, ε, hε, (ubounds n).1⟩ z.1
  have hfEq : barycentricEnvelope s (fun y => f (y, z.2)) z.1 =
      dualValue v z.1 + ‖z.1‖ ^ 2 / (2 * s) :=
    barycentricEnvelope_eq_dualValue (hf.comp (continuous_id.prodMk continuous_const))
      ⟨A, ε, hε, fbounds.1⟩ z.1
  simp_rw [huEq]
  rw [hfEq]
  exact hdual.add_const _

end Submission.Obl.iharm_barycentric_regular
