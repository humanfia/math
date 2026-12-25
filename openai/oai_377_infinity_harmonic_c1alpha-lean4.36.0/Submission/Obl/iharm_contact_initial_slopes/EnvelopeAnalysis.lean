import Submission.Obl.iharm_contact_initial_slopes.Defs
import Submission.Obl.iharm_contact_initial_slopes.CompactSup

open Set Filter
open scoped Topology

namespace Submission.Obl.iharm_contact_initial_slopes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def forwardObjective (f : E × ℝ → ℝ) (r : ℝ) (z : E × ℝ) (u : E) : ℝ :=
  f (z.1 + u, z.2 + r) - ‖u‖ ^ 2 / (2 * r)

theorem Penv_eq_objective (f : E × ℝ → ℝ) (r : ℝ) (z : E × ℝ) :
    Penv r f z = sSup (range (forwardObjective f r z)) := by
  unfold Penv
  congr 1
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y - z.1, by simp [forwardObjective]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨z.1 + u, by simp [forwardObjective]⟩

/-- All forward optimizers in a bounded parameter range lie in one fixed ball of
displacements, uniformly even when the positive length tends to zero. -/
theorem SubquadGrowth.forward_compact {f : E × ℝ → ℝ} {S : Set ℝ}
    (hf : SubquadGrowth f S) (X T L : ℝ) (hL : 0 < L) :
    ∃ R : ℝ, 0 < R ∧ ∀ (r : ℝ) (z : E × ℝ),
      0 < r → r ≤ L → ‖z.1‖ ≤ X → |z.2 + r| ≤ T → z.2 + r ∈ S →
      ∀ u : E, R ≤ ‖u‖ → forwardObjective f r z u < forwardObjective f r z 0 := by
  obtain ⟨A, hA⟩ := hf (1 / (8 * L)) (by positivity) T
  obtain ⟨R, hR, hRbound⟩ := quadratic_upper_compact (E := E)
    (A := |A| + X ^ 2 / (4 * L)) (B := -|A| - X ^ 2 / (8 * L))
    (c := 1 / (4 * L)) (by positivity)
  refine ⟨R, hR, ?_⟩
  intro r z hr hrL hX hT hS u hu
  apply hRbound (forwardObjective f r z) ?_ ?_ u hu
  · intro w
    have hval := (le_abs_self (f (z.1 + w, z.2 + r))).trans
      (hA (z.1 + w) (z.2 + r) hS hT)
    have hnorm : ‖z.1 + w‖ ^ 2 ≤ 2 * X ^ 2 + 2 * ‖w‖ ^ 2 := by
      have ht : ‖z.1 + w‖ ≤ X + ‖w‖ := by linarith [norm_add_le z.1 w]
      have hX0 : 0 ≤ X := (norm_nonneg _).trans hX
      nlinarith [sq_nonneg (X - ‖w‖), sq_le_sq₀ (norm_nonneg (z.1 + w))
        (by positivity : 0 ≤ X + ‖w‖) |>.2 ht]
    have hscaled := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 1 / (8 * L))
    have hcost : ‖w‖ ^ 2 / (2 * L) ≤ ‖w‖ ^ 2 / (2 * r) := by
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hAa : A ≤ |A| := le_abs_self A
    dsimp [forwardObjective]
    have halg : 1 / (8 * L) * (2 * X ^ 2 + 2 * ‖w‖ ^ 2) - ‖w‖ ^ 2 / (2 * L) =
        X ^ 2 / (4 * L) - 1 / (4 * L) * ‖w‖ ^ 2 := by field_simp; ring
    linarith
  · have hbase := (abs_le.mp (hA z.1 (z.2 + r) hS hT)).1
    have hsq := pow_le_pow_left₀ (norm_nonneg z.1) hX 2
    have hscaled : ‖z.1‖ ^ 2 / (8 * L) ≤ X ^ 2 / (8 * L) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    have hbase' : -(A + ‖z.1‖ ^ 2 / (8 * L)) ≤ f (z.1, z.2 + r) := by
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hbase
    have hAa : A ≤ |A| := le_abs_self A
    simpa [forwardObjective, div_eq_mul_inv, mul_comm] using
      (show -|A| - X ^ 2 / (8 * L) ≤ f (z.1, z.2 + r) by linarith)

theorem Penv_attained {f : E × ℝ → ℝ} {S : Set ℝ} (hf : SubquadGrowth f S)
    (hc : ContinuousOn f {z : E × ℝ | z.2 ∈ S}) {r : ℝ} (hr : 0 < r)
    (z : E × ℝ) (hS : z.2 + r ∈ S) :
    ∃ y : E, Penv r f z = f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r) := (by
  obtain ⟨R, hR, hbound⟩ := hf.forward_compact ‖z.1‖ |z.2 + r| r hr
  have hF : Continuous (forwardObjective f r z) := by
    have hval : Continuous (fun u : E => f (z.1 + u, z.2 + r)) :=
      hc.comp_continuous (f := fun u : E => (z.1 + u, z.2 + r))
        (by fun_prop) (by intro u; exact hS)
    have hcost : Continuous (fun u : E => ‖u‖ ^ 2 / (2 * r)) :=
      (continuous_norm.pow 2).div_const (2 * r)
    exact hval.sub hcost
  obtain ⟨u, hu, humax⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    ⟨0, by simpa using hR.le⟩ hF.continuousOn
  have hall : ∀ w : E, forwardObjective f r z w ≤ forwardObjective f r z u := by
    intro w
    by_cases hw : w ∈ Metric.closedBall (0 : E) R
    · exact humax hw
    · have hn : R ≤ ‖w‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hw
        exact hw.le
      exact (hbound r z hr le_rfl le_rfl le_rfl hS w hn).le.trans
        (humax (by simpa using hR.le))
  refine ⟨z.1 + u, ?_⟩
  rw [Penv_eq_objective]
  have hgreat : IsGreatest (range (forwardObjective f r z)) (forwardObjective f r z u) :=
    ⟨mem_range_self _, by rintro _ ⟨w, rfl⟩; exact hall w⟩
  simpa [forwardObjective] using hgreat.csSup_eq
  )

theorem SubquadGrowth.forward_compact_formula {f : E × ℝ → ℝ} {S : Set ℝ}
    (hf : SubquadGrowth f S) (hc : ContinuousOn f {z : E × ℝ | z.2 ∈ S})
    (X T L : ℝ) (hL : 0 < L) :
    ∃ R : ℝ, 0 < R ∧ ∀ (r : ℝ) (z : E × ℝ),
      0 < r → r ≤ L → ‖z.1‖ ≤ X → |z.2 + r| ≤ T → z.2 + r ∈ S →
      Penv r f z = sSup (forwardObjective f r z '' Metric.closedBall (0 : E) R) := by
  obtain ⟨R, hR, hbound⟩ := hf.forward_compact X T L hL
  refine ⟨R, hR, ?_⟩
  intro r z hr hrL hX hT hS
  obtain ⟨y, hy⟩ := Penv_attained hf hc hr z hS
  let u := y - z.1
  have huval : forwardObjective f r z u = Penv r f z := by
    simpa [forwardObjective, u] using hy.symm
  have hbase : forwardObjective f r z 0 ≤ Penv r f z := by
    simpa [forwardObjective] using self_le_Penv hf hr z hS
  have huloc : u ∈ Metric.closedBall (0 : E) R := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra! hn
    have hlt := hbound r z hr hrL hX hT hS u hn.le
    rw [huval] at hlt
    exact (not_lt_of_ge hbase) hlt
  have hgreat : IsGreatest (forwardObjective f r z '' Metric.closedBall (0 : E) R)
      (Penv r f z) := by
    refine ⟨⟨u, huloc, huval⟩, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    simpa [forwardObjective] using le_Penv hf hr z hS (z.1 + w)
  exact hgreat.csSup_eq.symm

/-- Joint continuity of positive-length forward envelopes on a bounded parameter set. -/
theorem Penv_continuousOn_bounded {f : E × ℝ → ℝ} {S : Set ℝ}
    (hf : SubquadGrowth f S) (hc : ContinuousOn f {z : E × ℝ | z.2 ∈ S})
    {U : Set (ℝ × (E × ℝ))} {X T L : ℝ} (hL : 0 < L)
    (hU : ∀ p ∈ U, 0 < p.1 ∧ p.1 ≤ L ∧ ‖p.2.1‖ ≤ X ∧
      |p.2.2 + p.1| ≤ T ∧ p.2.2 + p.1 ∈ S) :
    ContinuousOn (fun p => Penv p.1 f p.2) U := (by
  obtain ⟨R, hR, hformula⟩ := hf.forward_compact_formula hc X T L hL
  let D := U ×ˢ Metric.closedBall (0 : E) R
  have hval : ContinuousOn (fun q : (ℝ × (E × ℝ)) × E =>
      f (q.1.2.1 + q.2, q.1.2.2 + q.1.1)) D := by
    apply hc.comp (f := fun q : (ℝ × (E × ℝ)) × E =>
      (q.1.2.1 + q.2, q.1.2.2 + q.1.1)) (by fun_prop)
    intro q hq
    exact (hU q.1 hq.1).2.2.2.2
  have hnum : Continuous (fun q : (ℝ × (E × ℝ)) × E => ‖q.2‖ ^ 2) :=
    continuous_snd.norm.pow 2
  have hden : Continuous (fun q : (ℝ × (E × ℝ)) × E => 2 * q.1.1) :=
    continuous_const.mul continuous_fst.fst
  have hcost : ContinuousOn (fun q : (ℝ × (E × ℝ)) × E =>
      ‖q.2‖ ^ 2 / (2 * q.1.1)) D := by
    refine hnum.continuousOn.div hden.continuousOn ?_
    intro q hq
    exact mul_ne_zero two_ne_zero (hU q.1 hq.1).1.ne'
  have hF : ContinuousOn
      (Function.uncurry (fun p : ℝ × (E × ℝ) => forwardObjective f p.1 p.2))
      (U ×ˢ Metric.closedBall (0 : E) R) := hval.sub hcost
  have hsup := continuousOn_compact_sup (isCompact_closedBall (0 : E) R) hF
  apply hsup.congr
  intro p hp
  obtain ⟨hpos, hlen, hX, hT, hS⟩ := hU p hp
  exact hformula p.1 p.2 hpos hlen hX hT hS
  )

theorem Penv_continuousAt_pos {f : E × ℝ → ℝ} {S : Set ℝ}
    (hf : SubquadGrowth f S) (hc : ContinuousOn f {z : E × ℝ | z.2 ∈ S})
    (hS : IsOpen S) {r : ℝ} (hr : 0 < r) (z : E × ℝ) (hz : z.2 + r ∈ S) :
    ContinuousAt (fun p : ℝ × (E × ℝ) => Penv p.1 f p.2) (r, z) := by
  let X := ‖z.1‖ + 1
  let T := |z.2 + r| + 1
  let U : Set (ℝ × (E × ℝ)) := {p | 0 < p.1 ∧ p.1 < 2 * r ∧
    ‖p.2.1‖ < X ∧ |p.2.2 + p.1| < T ∧ p.2.2 + p.1 ∈ S}
  have hUopen : IsOpen U := by
    have hpos : IsOpen {p : ℝ × (E × ℝ) | 0 < p.1} :=
      isOpen_lt continuous_const continuous_fst
    have hlen : IsOpen {p : ℝ × (E × ℝ) | p.1 < 2 * r} :=
      isOpen_lt continuous_fst continuous_const
    have hspace : IsOpen {p : ℝ × (E × ℝ) | ‖p.2.1‖ < X} :=
      isOpen_lt (by fun_prop) continuous_const
    have htime : IsOpen {p : ℝ × (E × ℝ) | |p.2.2 + p.1| < T} :=
      isOpen_lt (by fun_prop) continuous_const
    have hallowed : IsOpen {p : ℝ × (E × ℝ) | p.2.2 + p.1 ∈ S} :=
      hS.preimage (by fun_prop)
    exact hpos.inter (hlen.inter (hspace.inter (htime.inter hallowed)))
  have hmem : (r, z) ∈ U := by dsimp [U, X, T]; exact ⟨hr, by linarith, by linarith,
    by linarith, hz⟩
  apply (Penv_continuousOn_bounded hf hc (U := U) (X := X) (T := T)
    (by positivity : 0 < 2 * r) ?_).continuousAt
    (hUopen.mem_nhds hmem)
  intro p hp
  exact ⟨hp.1, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.1.le, hp.2.2.2.2⟩

theorem SubquadGrowth.forward_optimizer_distance_bound {f : E × ℝ → ℝ} {S : Set ℝ}
    (hf : SubquadGrowth f S) (z : E × ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ L → z.2 + r ∈ S →
      ∀ u : E, forwardObjective f r z 0 ≤ forwardObjective f r z u →
        ‖u‖ ^ 2 ≤ C * r := by
  obtain ⟨R, hR, hloc⟩ := hf.forward_compact ‖z.1‖ (|z.2| + L) L hL
  obtain ⟨A, hA⟩ := hf 1 zero_lt_one (|z.2| + L)
  let B := |A| + (‖z.1‖ + R) ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨4 * B, by positivity, ?_⟩
  intro r hr hrL hS u hcomp
  have hT : |z.2 + r| ≤ |z.2| + L := by
    have hh := abs_add_le z.2 r
    rw [abs_of_pos hr] at hh
    linarith
  have hu : ‖u‖ ≤ R := by
    by_contra! hn
    exact (not_lt_of_ge hcomp) (hloc r z hr hrL le_rfl hT hS u hn.le)
  have hxu : ‖z.1 + u‖ ≤ ‖z.1‖ + R := (norm_add_le _ _).trans (by linarith)
  have hxs : ‖z.1‖ ^ 2 ≤ (‖z.1‖ + R) ^ 2 := by nlinarith [norm_nonneg z.1]
  have hxus := pow_le_pow_left₀ (norm_nonneg (z.1 + u)) hxu 2
  have hb0 : -B ≤ f (z.1, z.2 + r) := by
    have h := (abs_le.mp (hA z.1 (z.2 + r) hS hT)).1
    have ha := le_abs_self A
    dsimp [B]
    linarith
  have hbu : f (z.1 + u, z.2 + r) ≤ B := by
    have h := (abs_le.mp (hA (z.1 + u) (z.2 + r) hS hT)).2
    have ha := le_abs_self A
    dsimp [B]
    linarith
  have hcost : ‖u‖ ^ 2 / (2 * r) ≤ 2 * B := by
    have hcomp' : f (z.1, z.2 + r) ≤
        f (z.1 + u, z.2 + r) - ‖u‖ ^ 2 / (2 * r) := by
      simpa [forwardObjective] using hcomp
    linarith
  have hm := (div_le_iff₀ (by positivity : 0 < 2 * r)).mp hcost
  nlinarith

theorem Penv_tendsto_zero {f : E × ℝ → ℝ} {a : ℝ}
    (hf : SubquadGrowth f (Ioi a)) (hc : ContinuousOn f {z : E × ℝ | a < z.2})
    (z : E × ℝ) (hz : a < z.2) :
    Tendsto (fun r : ℝ => Penv r f z) (𝓝[>] 0) (𝓝 (f z)) := by
  classical
  let y : ℝ → E := fun r => if hr : 0 < r then
    (Penv_attained hf hc hr z (by change a < z.2 + r; linarith)).choose else z.1
  have hy (r : ℝ) (hr : 0 < r) : Penv r f z =
      f (y r, z.2 + r) - ‖y r - z.1‖ ^ 2 / (2 * r) := by
    dsimp [y]
    rw [dif_pos hr]
    exact (Penv_attained hf hc hr z (by change a < z.2 + r; linarith)).choose_spec
  have hcomp (r : ℝ) (hr : 0 < r) :
      forwardObjective f r z 0 ≤ forwardObjective f r z (y r - z.1) := by
    have hlow := self_le_Penv hf hr z (by change a < z.2 + r; linarith)
    simpa [forwardObjective, hy r hr] using hlow
  obtain ⟨C, hC, hdist⟩ := hf.forward_optimizer_distance_bound z zero_lt_one
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr h1
    exact ⟨hr, h1.le⟩
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsq : Tendsto (fun r => ‖y r - z.1‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (g := fun r : ℝ => C * r)
      (Eventually.of_forall (fun r => sq_nonneg _)) ?_
      (by simpa using tendsto_const_nhds.mul hid)
    filter_upwards [hevent] with r hr
    exact hdist r hr.1 hr.2 (by change a < z.2 + r; linarith) _ (hcomp r hr.1)
  have hnorm : Tendsto (fun r => ‖y r - z.1‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hyconv : Tendsto y (𝓝[>] 0) (𝓝 z.1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have htconv : Tendsto (fun r : ℝ => z.2 + r) (𝓝[>] 0) (𝓝 z.2) := by
    simpa using tendsto_const_nhds.add hid
  have hfc : ContinuousAt f z := hc.continuousAt
    (isOpen_lt continuous_const continuous_snd |>.mem_nhds hz)
  have hlow : Tendsto (fun r : ℝ => f (z.1, z.2 + r)) (𝓝[>] 0) (𝓝 (f z)) :=
    hfc.tendsto.comp (tendsto_const_nhds.prodMk_nhds htconv)
  have hhigh : Tendsto (fun r : ℝ => f (y r, z.2 + r)) (𝓝[>] 0) (𝓝 (f z)) :=
    hfc.tendsto.comp (hyconv.prodMk_nhds htconv)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · filter_upwards [hevent] with r hr
    exact self_le_Penv hf hr.1 z (by change a < z.2 + r; linarith)
  · filter_upwards [hevent] with r hr
    rw [hy r hr.1]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (by linarith [hr.1]))

end Submission.Obl.iharm_contact_initial_slopes
