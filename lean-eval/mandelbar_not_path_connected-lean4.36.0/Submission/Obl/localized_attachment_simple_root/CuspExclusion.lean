import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_simple_root.CentralFixedCount
import Submission.Obl.localized_attachment_simple_root.CriticalDiskRays
import Submission.Obl.localized_attachment_simple_root.CuspTwoCycle
import Submission.Obl.attachment_periodic_access_height.AccumulationParabolic
import Submission.Obl.attachment_periodic_access_height.Landing
/-! **Cusps are not attachment points.**

Let `c ∈ Mandelbar` be a localized parameter whose characteristic rays `371/1023` and `404/1023`
land together at a neutral `f_c^5`-fixed point `z` with `(f_c^10)'' z = 0` (an ordinary cusp).
Then every Mandelbar parameter near `c` has common characteristic landing.

Proof. Neutrality localizes `‖f_c^5 0‖ ≤ 1/20`, so `f_c^10` has exactly four fixed points in the
critical disk `ball 0 (21/200)` (`central_fixed_count`), three of them absorbed by the cusp `z`.
A limit of fixed points of nearby parameters which is not `z` is therefore the unique simple fixed
point other than `z`, and it is fixed by `f_c^5`; a local Rouché count there makes nearby fixed
points unique, hence fixed by `f^5`. Fixed points near `z` which are not `f^5`-fixed form genuine
two-cycles, which attract (`localized_cusp_two_cycle_attracting`). The two characteristic rays
of a nearby parameter stay in the critical disk and land at a non-attracting fixed point of
`f^10` and at its `f^5`-image; so their landing points coincide. -/

open Complex Function Polynomial Metric Filter Topology Set
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.localized_attachment_simple_root

/-- A localized neutral fifth-return point forces a small critical fifth iterate. -/
theorem neutral_central_bounds {c z : ℂ} (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z) (hd1 : deriv ((Tantibar c)^[10]) z = 1) :
    ‖c - cW‖ ≤ 19 / 2000 ∧ ‖(Tantibar c)^[5] 0‖ ≤ 1 / 20 := by
  have hcL : ‖c - cW‖ ≤ 19 / 2000 :=
    Submission.Obl.simple_parabolic_five_component_gate.param_localize hc hz hfix
  have hg0 : ‖(Tantibar c)^[5] 0‖ ≤ 2 / 25 :=
    Submission.Obl.simple_parabolic_five_component_gate.g0_small hc hz hfix
  refine ⟨hcL, ?_⟩
  have hM := criticalModuli_coarse hcL hg0
  -- the neutral product `32 ‖z‖ ∏ ‖f^j z‖ = 1`
  have hn := Submission.Obl.simple_parabolic_five_component_gate.Param.norm_deriv_ten_eq hfix
  rw [hd1, norm_one] at hn
  have hprod : 32 * (‖z‖ * Submission.Obl.simple_parabolic_five_component_gate.Param.Nprod c z) = 1 := by
    have h0 : 0 ≤ 32 * (‖z‖ * Submission.Obl.simple_parabolic_five_component_gate.Param.Nprod c z) :=
      by have := Submission.Obl.simple_parabolic_five_component_gate.Param.Nprod_nonneg c z; positivity
    nlinarith [sq_nonneg (32 * (‖z‖ * Submission.Obl.simple_parabolic_five_component_gate.Param.Nprod c z) - 1)]
  obtain ⟨l1, l2, l3, l4⟩ := central_iterate_lower (d2 := 33 / 10000) (d3 := 429 / 100000)
    (d4 := 131 / 10000) hz hM (by norm_num) (by norm_num) (by norm_num)
  have hN : (11806 / 10000 - (1 / 27) ^ 2) * (6017 / 10000 - 33 / 10000) *
      (14870 / 10000 - 429 / 100000) * (10462 / 10000 - 131 / 10000) ≤
      Submission.Obl.simple_parabolic_five_component_gate.Param.Nprod c z := by
    unfold Submission.Obl.simple_parabolic_five_component_gate.Param.Nprod
    have p1 : (0 : ℝ) ≤ 11806 / 10000 - (1 / 27) ^ 2 := by norm_num
    have p2 : (0 : ℝ) ≤ 6017 / 10000 - 33 / 10000 := by norm_num
    have p3 : (0 : ℝ) ≤ 14870 / 10000 - 429 / 100000 := by norm_num
    have p4 : (0 : ℝ) ≤ 10462 / 10000 - 131 / 10000 := by norm_num
    have m12 := mul_le_mul l1 l2 p2 (norm_nonneg _)
    have m123 := mul_le_mul m12 l3 p3 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact mul_le_mul m123 l4 p4
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  have hzb : ‖z‖ ≤ 723 / 25000 := by
    by_contra hcon
    push Not at hcon
    have h1 : 32 * ((723 / 25000) * ((11806 / 10000 - (1 / 27) ^ 2) * (6017 / 10000 - 33 / 10000) *
        (14870 / 10000 - 429 / 100000) * (10462 / 10000 - 131 / 10000))) ≤
        32 * (‖z‖ * Submission.Obl.simple_parabolic_five_component_gate.Param.Nprod c z) := by
      gcongr
    norm_num at h1
    linarith
  have hup := (central_return_bounds (d2 := 33 / 10000) (d3 := 429 / 100000) (d4 := 131 / 10000)
    hz hM (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2
  rw [hfix] at hup
  have hz2 : ‖z‖ ^ 2 ≤ (723 / 25000) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzb 2
  have htri := norm_le_norm_add_norm_sub' ((Tantibar c)^[5] 0) z
  rw [norm_sub_rev] at htri
  have hM' : ((2 * (11997 / 10000) + (1 / 27) ^ 2) * (2 * (6479 / 10000) + 33 / 10000) *
      (2 * (15239 / 10000) + 429 / 100000) * (2 * (11357 / 10000) + 131 / 10000) : ℝ) ≤ 22 := by
    norm_num
  have : ‖z‖ ^ 2 * ((2 * (11997 / 10000) + (1 / 27) ^ 2) * (2 * (6479 / 10000) + 33 / 10000) *
      (2 * (15239 / 10000) + 429 / 100000) * (2 * (11357 / 10000) + 131 / 10000)) ≤
      (723 / 25000) ^ 2 * 22 :=
    mul_le_mul hz2 hM' (by norm_num) (by norm_num)
  nlinarith

/-- At an ordinary cusp the tenth return has a triple fixed point. -/
theorem cusp_fixed_order {c z : ℂ} (hfix : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1) (hd2 : deriv (deriv ((Tantibar c)^[10])) z = 0)
    (hd3 : deriv (deriv (deriv ((Tantibar c)^[10]))) z ≠ 0) :
    analyticOrderNatAt (fun p => (Tantibar c)^[10] p - p) z = 3 := by
  have hF := differentiable_ten_central c
  have hFz : (Tantibar c)^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hfix, hfix]
  have hD1 : deriv (fun p => (Tantibar c)^[10] p - p) = fun p => deriv ((Tantibar c)^[10]) p - 1 := by
    funext p
    exact ((hF p).hasDerivAt.sub (hasDerivAt_id' p)).deriv
  have hD2 : deriv (deriv (fun p => (Tantibar c)^[10] p - p)) =
      deriv (deriv ((Tantibar c)^[10])) := by
    rw [hD1]
    funext p
    exact deriv_sub_const (1 : ℂ)
  have han : AnalyticAt ℂ (fun p => (Tantibar c)^[10] p - p) z :=
    (hF.sub differentiable_id).analyticAt z
  have h3 : analyticOrderAt (fun p => (Tantibar c)^[10] p - p) z = (3 : ℕ) := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han]
    refine ⟨fun k hk => ?_, ?_⟩
    · interval_cases k
      · rw [iteratedDeriv_zero]
        show (Tantibar c)^[10] z - z = 0
        rw [hFz, sub_self]
      · rw [iteratedDeriv_one, hD1]
        show deriv ((Tantibar c)^[10]) z - 1 = 0
        rw [hd1, sub_self]
      · rw [iteratedDeriv_succ, iteratedDeriv_one, hD2, hd2]
    · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hD2]
      exact hd3
  unfold analyticOrderNatAt
  rw [h3]
  rfl

/-- Three distinct zeros contribute their orders to the zero count. -/
theorem add3_le_ballCount {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) {x y w : ℂ}
    (hx : x ∈ ball c R) (hy : y ∈ ball c R) (hw : w ∈ ball c R)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    analyticOrderNatAt f x + analyticOrderNatAt f y + analyticOrderNatAt f w ≤
      ∑ᶠ z ∈ ball c R, analyticOrderNatAt f z := by
  classical
  set F : ℂ → ℕ := fun z => ∑ᶠ (_ : z ∈ ball c R), analyticOrderNatAt f z with hFdef
  have hFv : ∀ v ∈ ball c R, F v = analyticOrderNatAt f v := by
    intro v hv
    simp only [F]
    rw [finsum_eq_if, if_pos hv]
  have hfin : (Function.support F).Finite := by
    refine (ballCount_support_finite hf).subset ?_
    intro z hz
    simp only [F, Function.mem_support, ne_eq] at hz
    rw [finsum_eq_if] at hz
    by_cases hzb : z ∈ ball c R
    · rw [if_pos hzb] at hz
      exact ⟨hzb, hz⟩
    · rw [if_neg hzb] at hz
      exact absurd rfl hz
  have hsupp : Function.support F ⊆ ((hfin.toFinset ∪ {x, y, w} : Finset ℂ) : Set ℂ) := by
    intro z hz
    simp [hz]
  show analyticOrderNatAt f x + analyticOrderNatAt f y + analyticOrderNatAt f w ≤ ∑ᶠ z, F z
  rw [finsum_eq_sum_of_support_subset F hsupp]
  have h3 : ∑ z ∈ ({x, y, w} : Finset ℂ), F z = F x + F y + F w := by
    rw [Finset.sum_insert (by simp [hxy, hxw]), Finset.sum_pair hyw]
    ring
  calc analyticOrderNatAt f x + analyticOrderNatAt f y + analyticOrderNatAt f w
      = ∑ z ∈ ({x, y, w} : Finset ℂ), F z := by rw [h3, hFv x hx, hFv y hy, hFv w hw]
    _ ≤ ∑ z ∈ hfin.toFinset ∪ {x, y, w}, F z :=
        Finset.sum_le_sum_of_subset Finset.subset_union_right

lemma one_le_analyticOrderNatAt {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (h0 : f x = 0)
    (htop : analyticOrderAt f x ≠ ⊤) : 1 ≤ analyticOrderNatAt f x := by
  have h1 : analyticOrderAt f x ≠ 0 := hf.analyticOrderAt_ne_zero.2 h0
  rw [Nat.one_le_iff_ne_zero]
  simp [analyticOrderNatAt, ENat.toNat_eq_zero, h1, htop]

/-- From a frequent property at `c` extract a sequence converging to `c`. -/
lemma exists_seq_of_frequently {P : ℂ → Prop} {c : ℂ} (h : ∃ᶠ a in 𝓝 c, P a) :
    ∃ u : ℕ → ℂ, Tendsto u atTop (𝓝 c) ∧ ∀ n, P (u n) := by
  have hn : ∀ n : ℕ, ∃ a, P a ∧ a ∈ ball c (1 / ((n : ℝ) + 1)) := fun n =>
    (h.and_eventually (ball_mem_nhds c (by positivity))).exists
  choose u hP hu using hn
  refine ⟨u, ?_, hP⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => (mem_ball.mp (hu n)).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Two rays exchanged by the fifth return stay in the critical disk for parameters near `c`. -/
theorem central_ray_pair_tail_confined {c z : ℂ} (k : ℤ) (hcM : c ∈ Mandelbar)
    (hb : ∀ w : ℂ, ‖w‖ = 21 / 200 → 21 / 200 < ‖(Tantibar c)^[5] w‖)
    (hl₁ : Tendsto (ray (bchart c) k) atBot (𝓝 z))
    (hl₂ : Tendsto (ray (bchart c) (-32 * k)) atBot (𝓝 z)) (hzr : ‖z‖ < 21 / 200) :
    ∃ S : ℝ, ∀ᶠ a in 𝓝 c, a ∈ Mandelbar → ∀ s ≤ S,
      ‖ray (bchart a) k s‖ < 21 / 200 ∧ ‖ray (bchart a) (-32 * k) s‖ < 21 / 200 := by
  have hb' : ∀ w : ℂ, dist w 0 = 21 / 200 → 21 / 200 < dist ((Tantibar c)^[5] w) 0 := by
    intro w hw
    rw [dist_zero_right] at hw ⊢
    exact hb w hw
  have hback (a : ℂ) (ha : a ∈ Mandelbar) (s : ℝ) :
      (Tantibar a)^[5] (ray (bchart a) (-32 * k) s) = ray (bchart a) k (s + 1 / 2) := by
    rw [iterate_five_ray ha, show -32 * (-32 * k) = k + 1023 * k by ring,
      ray_index_add_multiple]
  obtain ⟨S, hS⟩ := exchanged_curves_tail_stable (E := Mandelbar)
    (γ := fun a => ray (bchart a) k) (δ := fun a => ray (bchart a) (-32 * k))
    Submission.Obl.transit_gate_root_pair.continuous_five
    (fun a ha => (bchart_bottcher ha).continuous_ray k)
    (fun a ha => (bchart_bottcher ha).continuous_ray (-32 * k))
    (canonical_ray_joint_continuousAt hcM k) (canonical_ray_joint_continuousAt hcM (-32 * k))
    (fun a ha => iterate_five_ray ha k) hback
    hb' hl₁ hl₂ (by rwa [dist_zero_right])
  refine ⟨S, ?_⟩
  filter_upwards [hS] with a ha haM s hs
  obtain ⟨h1, h2⟩ := ha haM s hs
  rw [dist_zero_right] at h1 h2
  exact ⟨h1, h2⟩

lemma ten_five_comm (a x : ℂ) :
    (Tantibar a)^[10] ((Tantibar a)^[5] x) = (Tantibar a)^[5] ((Tantibar a)^[10] x) := by
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]

lemma five_five (a x : ℂ) : (Tantibar a)^[5] ((Tantibar a)^[5] x) = (Tantibar a)^[10] x := by
  rw [← Function.iterate_add_apply]

/-- Local persistence of a simple fixed point of the tenth return: nearby parameters have at most
one fixed point near it. -/
theorem simple_fixed_point_isolated {c x₀ : ℂ}
    (hord : analyticOrderNatAt (fun p => (Tantibar c)^[10] p - p) x₀ = 1)
    (htop : analyticOrderAt (fun p => (Tantibar c)^[10] p - p) x₀ ≠ ⊤) :
    ∃ η > 0, ∀ᶠ a in 𝓝 c, ∀ x y : ℂ, x ∈ ball x₀ η → y ∈ ball x₀ η →
      (Tantibar a)^[10] x = x → (Tantibar a)^[10] y = y → x = y := by
  have hF : ∀ b : ℂ, Differentiable ℂ (fun p => (Tantibar b)^[10] p - p) := fun b =>
    (differentiable_ten_central b).sub differentiable_id
  have han : AnalyticAt ℂ (fun p => (Tantibar c)^[10] p - p) x₀ := (hF c).analyticAt x₀
  have hiso : ∀ᶠ p in 𝓝[≠] x₀, (Tantibar c)^[10] p - p ≠ 0 := by
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (analyticOrderAt_eq_top.mpr h) htop
    · exact h
  obtain ⟨η₀, hη₀, hη₀'⟩ := Metric.mem_nhdsWithin_iff.mp hiso
  set η := η₀ / 2 with hη
  have hηpos : 0 < η := by positivity
  refine ⟨η, hηpos, ?_⟩
  have hne : ∀ p, p ∈ closedBall x₀ η → p ≠ x₀ → (Tantibar c)^[10] p - p ≠ 0 := by
    intro p hp hpx
    apply hη₀' ⟨_, hpx⟩
    rw [mem_closedBall] at hp
    rw [mem_ball]
    linarith
  have hsph : ∀ p ∈ sphere x₀ η, (Tantibar c)^[10] p - p ≠ 0 := by
    intro p hp
    apply hne p (sphere_subset_closedBall hp)
    intro h
    rw [h, mem_sphere, dist_self] at hp
    linarith
  -- uniform closeness of the tenth returns on the sphere
  have hcont : Continuous (fun v : ℂ × ℂ =>
      ‖(Tantibar c)^[10] v.2 - (Tantibar v.1)^[10] v.2‖ - ‖(Tantibar c)^[10] v.2 - v.2‖) := by
    have h10 := continuous_iterate_tantibar 10
    have hc10 : Continuous (fun v : ℂ × ℂ => (Tantibar c)^[10] v.2) :=
      (differentiable_ten_central c).continuous.comp continuous_snd
    exact ((hc10.sub h10).norm).sub ((hc10.sub continuous_snd).norm)
  have hclose : ∀ᶠ a in 𝓝 c, ∀ p ∈ sphere x₀ η,
      ‖(Tantibar c)^[10] p - (Tantibar a)^[10] p‖ < ‖(Tantibar c)^[10] p - p‖ := by
    apply (isCompact_sphere x₀ η).eventually_forall_of_forall_eventually
    intro p hp
    have h0 : (fun v : ℂ × ℂ =>
        ‖(Tantibar c)^[10] v.2 - (Tantibar v.1)^[10] v.2‖ - ‖(Tantibar c)^[10] v.2 - v.2‖) (c, p) < 0 := by
      simp only [sub_self, norm_zero, zero_sub, neg_lt_zero]
      exact norm_pos_iff.mpr (hsph p hp)
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h0)] with v hv
    linarith
  have hcount_c : (∑ᶠ z ∈ ball x₀ η, analyticOrderNatAt (fun p => (Tantibar c)^[10] p - p) z) = 1 := by
    rw [ballCount_eq_single (fun z _ => (hF c).analyticAt z) (mem_ball_self hηpos)
      (fun z hz hzx => hne z (ball_subset_closedBall hz) hzx), hord]
  filter_upwards [hclose] with a ha x y hx hy hxF hyF
  have hFa : AnalyticOnNhd ℂ (fun p => (Tantibar a)^[10] p - p) (closedBall x₀ η) :=
    fun z _ => (hF a).analyticAt z
  have hR := Submission.Seed.TauCeti.rouche hηpos (fun z _ => (hF c).analyticAt z) hFa
    fun p hp => by
      show ‖((Tantibar c)^[10] p - p) - ((Tantibar a)^[10] p - p)‖ < ‖(Tantibar c)^[10] p - p‖
      rw [sub_sub_sub_cancel_right]
      exact ha p hp
  have hsphA : ∀ p ∈ sphere x₀ η, (Tantibar a)^[10] p - p ≠ 0 := by
    intro p hp h0
    have := ha p hp
    rw [sub_eq_zero.mp h0] at this
    exact lt_irrefl _ this
  by_contra hxy
  have hle := add_le_ballCount hFa hx hy hxy
  rw [← hR, hcount_c] at hle
  have h1 := one_le_analyticOrderNatAt (hFa x (ball_subset_closedBall hx))
    (by simp only [hxF, sub_self])
    (analyticOrderAt_ne_top_of_sphere hηpos.le hFa hsphA (ball_subset_closedBall hx))
  have h2 := one_le_analyticOrderNatAt (hFa y (ball_subset_closedBall hy))
    (by simp only [hyF, sub_self])
    (analyticOrderAt_ne_top_of_sphere hηpos.le hFa hsphA (ball_subset_closedBall hy))
  omega

/-- Near a localized cusp, every fixed point of the tenth return in the critical disk whose
fifth-return image also lies in the disk is fixed by the fifth return or is close to the cusp. -/
theorem cusp_central_fixed_points {c z : ℂ} (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z) (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ a in 𝓝 c, ∀ x : ℂ, ‖x‖ < 21 / 200 → ‖(Tantibar a)^[5] x‖ < 21 / 200 →
      (Tantibar a)^[10] x = x → (Tantibar a)^[5] x ≠ x →
      dist x z < ρ ∧ dist ((Tantibar a)^[5] x) z < ρ := by
  obtain ⟨hcL, hg⟩ := neutral_central_bounds hc hz hfix hd1
  have hM : FineModuli c := criticalModuli_fine hcL hg
  have hcount := central_fixed_count hcL hg
  have hd3 := localized_neutral_third_derivative_ne_zero hc hz hfix
    (norm_jet_five_eq_one_of_neutral hfix hd1)
  have hz3 := cusp_fixed_order hfix hd1 hd2 hd3
  have hr0 : (0 : ℝ) < 21 / 200 := by norm_num
  have hzr : z ∈ ball (0 : ℂ) (21 / 200) := by
    rw [mem_ball_zero_iff]
    linarith [show (1 : ℝ) / 27 < 21 / 200 by norm_num]
  have hFc : AnalyticOnNhd ℂ (fun p => (Tantibar c)^[10] p - p) (closedBall 0 (21 / 200)) :=
    fun p _ => ((differentiable_ten_central c).sub differentiable_id).analyticAt p
  have hFz : (Tantibar c)^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hfix, hfix]
  have hsph : ∀ p ∈ sphere (0 : ℂ) (21 / 200), (Tantibar c)^[10] p - p ≠ 0 := by
    intro p hp h0
    have hp' : ‖p‖ = 21 / 200 := by simpa using hp
    have := fine_ten_circle hM hg hp'
    rw [sub_eq_zero.mp h0, hp'] at this
    exact lt_irrefl _ this
  have htop : ∀ p ∈ closedBall (0 : ℂ) (21 / 200),
      analyticOrderAt (fun p => (Tantibar c)^[10] p - p) p ≠ ⊤ :=
    fun p hp => analyticOrderAt_ne_top_of_sphere hr0.le hFc hsph hp
  have hzero : ∀ p : ℂ, (Tantibar c)^[10] p = p → p ∈ ball (0 : ℂ) (21 / 200) →
      1 ≤ analyticOrderNatAt (fun p => (Tantibar c)^[10] p - p) p := fun p hp hpb =>
    one_le_analyticOrderNatAt (hFc p (ball_subset_closedBall hpb)) (by simp only [hp, sub_self])
      (htop p (ball_subset_closedBall hpb))
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨u, hu, hP⟩ := exists_seq_of_frequently hcon
  have hP' : ∀ n, ∃ x : ℂ, ‖x‖ < 21 / 200 ∧ ‖(Tantibar (u n))^[5] x‖ < 21 / 200 ∧
      (Tantibar (u n))^[10] x = x ∧ (Tantibar (u n))^[5] x ≠ x ∧
      (dist x z < ρ → ρ ≤ dist ((Tantibar (u n))^[5] x) z) := by
    intro n
    have := hP n
    push Not at this
    exact this
  choose x hx1 hx2 hx3 hx4 hx5 using hP'
  obtain ⟨xs, hxs, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) (21 / 200)).tendsto_subseq
    (x := x) fun n => mem_closedBall_zero_iff.mpr (hx1 n).le
  have hua : Tendsto (u ∘ φ) atTop (𝓝 c) := hu.comp hφ.tendsto_atTop
  have hpair : Tendsto (fun n => (u (φ n), x (φ n))) atTop (𝓝 (c, xs)) :=
    hua.prodMk_nhds hlim
  have hy0 := (Submission.Obl.transit_gate_root_pair.continuous_five.tendsto (c, xs)).comp hpair
  have hy : Tendsto (fun n => (Tantibar (u (φ n)))^[5] (x (φ n))) atTop
      (𝓝 ((Tantibar c)^[5] xs)) := by
    simpa only [Function.comp_def] using hy0
  have hF0 := ((continuous_iterate_tantibar 10).tendsto (c, xs)).comp hpair
  have hF10 : Tendsto (fun n => (Tantibar (u (φ n)))^[10] (x (φ n))) atTop
      (𝓝 ((Tantibar c)^[10] xs)) := by
    simpa only [Function.comp_def] using hF0
  have hxsF : (Tantibar c)^[10] xs = xs := by
    have h' : Tendsto (fun n => (Tantibar (u (φ n)))^[10] (x (φ n))) atTop (𝓝 xs) := by
      simpa only [hx3, Function.comp_def] using hlim
    exact tendsto_nhds_unique hF10 h'
  obtain ⟨ys, hys⟩ : ∃ ys, ys = (Tantibar c)^[5] xs := ⟨_, rfl⟩
  rw [← hys] at hy
  have hysx : (Tantibar c)^[5] ys = xs := by rw [hys, five_five, hxsF]
  have hxs_le : ‖xs‖ ≤ 21 / 200 := mem_closedBall_zero_iff.mp hxs
  have hys_le : ‖ys‖ ≤ 21 / 200 :=
    le_of_tendsto hy.norm (Eventually.of_forall fun n => (hx2 (φ n)).le)
  have hxs_lt : ‖xs‖ < 21 / 200 := by
    rcases lt_or_eq_of_le hxs_le with h | h
    · exact h
    · have := fine_barrier hM hg h
      rw [← hys] at this
      linarith
  have hys_lt : ‖ys‖ < 21 / 200 := by
    rcases lt_or_eq_of_le hys_le with h | h
    · exact h
    · have := fine_barrier hM hg h
      rw [hysx] at this
      linarith
  -- not both close to `z`
  have hfar : ¬ (dist xs z < ρ ∧ dist ys z < ρ) := by
    rintro ⟨h1, h2⟩
    have e1 : ∀ᶠ n in atTop, dist (x (φ n)) z < ρ :=
      (hlim.dist tendsto_const_nhds).eventually (gt_mem_nhds h1)
    have e2 : ∀ᶠ n in atTop, dist ((Tantibar (u (φ n)))^[5] (x (φ n))) z < ρ :=
      (hy.dist tendsto_const_nhds).eventually (gt_mem_nhds h2)
    obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
    linarith [hx5 (φ n) hn1]
  have hxsz : xs ≠ z := by
    intro h
    apply hfar
    have hyz : ys = z := by rw [hys, h, hfix]
    rw [h, hyz, dist_self]
    exact ⟨hρ, hρ⟩
  have hysz : ys ≠ z := by
    intro h
    apply hxsz
    rw [← hysx, h, hfix]
  have hysF : (Tantibar c)^[10] ys = ys := by rw [hys, ten_five_comm, hxsF]
  have hxsb : xs ∈ ball (0 : ℂ) (21 / 200) := mem_ball_zero_iff.mpr hxs_lt
  have hysb : ys ∈ ball (0 : ℂ) (21 / 200) := mem_ball_zero_iff.mpr hys_lt
  -- the count forces `ys = xs`, a simple fixed point
  have hyx : ys = xs := by
    by_contra hne
    have h3 := add3_le_ballCount hFc hzr hxsb hysb (Ne.symm hxsz) (Ne.symm hysz) (Ne.symm hne)
    rw [hcount, hz3] at h3
    have := hzero xs hxsF hxsb
    have := hzero ys hysF hysb
    omega
  have hord : analyticOrderNatAt (fun p => (Tantibar c)^[10] p - p) xs = 1 := by
    have h2 := add_le_ballCount hFc hzr hxsb (Ne.symm hxsz)
    rw [hcount, hz3] at h2
    have := hzero xs hxsF hxsb
    omega
  obtain ⟨η, hη, hiso⟩ := simple_fixed_point_isolated hord (htop xs (ball_subset_closedBall hxsb))
  have e0 : ∀ᶠ n in atTop, ∀ x y : ℂ, x ∈ ball xs η → y ∈ ball xs η →
      (Tantibar (u (φ n)))^[10] x = x → (Tantibar (u (φ n)))^[10] y = y → x = y :=
    hua.eventually hiso
  have e1 : ∀ᶠ n in atTop, x (φ n) ∈ ball xs η := hlim.eventually (ball_mem_nhds xs hη)
  have e2 : ∀ᶠ n in atTop, (Tantibar (u (φ n)))^[5] (x (φ n)) ∈ ball xs η := by
    have := hy.eventually (ball_mem_nhds ys hη)
    rwa [hyx] at this
  obtain ⟨n, hn0, hn1, hn2⟩ := (e0.and (e1.and e2)).exists
  have hyF : (Tantibar (u (φ n)))^[10] ((Tantibar (u (φ n)))^[5] (x (φ n))) =
      (Tantibar (u (φ n)))^[5] (x (φ n)) := by
    rw [ten_five_comm, hx3]
  exact hx4 (φ n) (hn0 _ _ hn2 hn1 hyF (hx3 (φ n)))

/-- **Cusps are not attachment points.** At a localized ordinary cusp where the two
characteristic rays land together, every nearby Mandelbar parameter has common characteristic
landing. -/
theorem cusp_common_landing_nearby {c z : ℂ} (k : ℤ) (hcM : c ∈ Mandelbar)
    (hc : ‖c - cW‖ ≤ 1 / 100)
    (hz : ‖z‖ ≤ 1 / 27) (hfix : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1) (hd2 : deriv (deriv ((Tantibar c)^[10])) z = 0)
    (hl₁ : Tendsto (ray (bchart c) k) atBot (𝓝 z))
    (hl₂ : Tendsto (ray (bchart c) (-32 * k)) atBot (𝓝 z)) :
    ∀ᶠ a in 𝓝 c, a ∈ Mandelbar → ∃ p : ℂ, Tendsto (ray (bchart a) k) atBot (𝓝 p) ∧
      Tendsto (ray (bchart a) (-32 * k)) atBot (𝓝 p) := by
  obtain ⟨hcL, hg⟩ := neutral_central_bounds hc hz hfix hd1
  have hM : FineModuli c := criticalModuli_fine hcL hg
  have hzr : ‖z‖ < 21 / 200 := by linarith [show (1 : ℝ) / 27 < 21 / 200 by norm_num]
  obtain ⟨ρ, hρ, hattr⟩ := localized_cusp_two_cycle_attracting hc hz hfix hd1 hd2
  obtain ⟨S, hS⟩ := central_ray_pair_tail_confined k hcM (fun w hw => fine_barrier hM hg hw)
    hl₁ hl₂ hzr
  have hbar : ∀ᶠ a in 𝓝 c, ∀ w : ℂ, dist w 0 = 21 / 200 →
      21 / 200 < dist ((Tantibar a)^[5] w) 0 :=
    sphere_expansion_stable Submission.Obl.transit_gate_root_pair.continuous_five c
      fun w hw => by
        rw [dist_zero_right] at hw ⊢
        exact fine_barrier hM hg hw
  filter_upwards [cusp_central_fixed_points hc hz hfix hd1 hd2 hρ, hS, hbar,
    ball_mem_nhds c hρ] with a hfp hSa hba haρ haM
  have hb := bchart_bottcher haM
  obtain ⟨x, hxF, hlx⟩ := hb.ray_lands k
  -- the second ray lands at the fifth-return image
  have hly : Tendsto (ray (bchart a) (-32 * k)) atBot (𝓝 ((Tantibar a)^[5] x)) := by
    have hc5 : Continuous ((Tantibar a)^[5]) := by
      have := Submission.Obl.transit_gate_root_pair.continuous_five.comp
        (Continuous.prodMk continuous_const continuous_id (f := fun _ : ℂ => a))
      simpa only [Function.comp_def, id_eq] using this
    have h1 : Tendsto (fun s => (Tantibar a)^[5] (ray (bchart a) k s)) atBot
        (𝓝 ((Tantibar a)^[5] x)) :=
      (hc5.tendsto x).comp hlx
    have h2 : (fun s => (Tantibar a)^[5] (ray (bchart a) k s)) =
        fun s => ray (bchart a) (-32 * k) (s + 1 / 2) := by
      funext s
      exact iterate_five_ray haM k s
    rw [h2] at h1
    have h3 := h1.comp (tendsto_atBot_add_const_right atBot (-(1 / 2 : ℝ)) tendsto_id)
    simpa [Function.comp_def] using h3
  -- both landing points lie in the closed critical disk
  have hxle : ‖x‖ ≤ 21 / 200 := by
    apply le_of_tendsto hlx.norm
    filter_upwards [Iic_mem_atBot S] with s hs
    exact ((hSa haM s hs).1).le
  have hyle : ‖(Tantibar a)^[5] x‖ ≤ 21 / 200 := by
    apply le_of_tendsto hly.norm
    filter_upwards [Iic_mem_atBot S] with s hs
    exact ((hSa haM s hs).2).le
  have hba' : ∀ w : ℂ, ‖w‖ = 21 / 200 → 21 / 200 < ‖(Tantibar a)^[5] w‖ := by
    intro w hw
    have := hba w (by rw [dist_zero_right]; exact hw)
    rwa [dist_zero_right] at this
  have hxlt : ‖x‖ < 21 / 200 := by
    rcases lt_or_eq_of_le hxle with h | h
    · exact h
    · linarith [hba' x h]
  have hylt : ‖(Tantibar a)^[5] x‖ < 21 / 200 := by
    rcases lt_or_eq_of_le hyle with h | h
    · exact h
    · have := hba' _ h
      rw [five_five, hxF] at this
      linarith
  by_cases hxy : (Tantibar a)^[5] x = x
  · exact ⟨x, hlx, by rwa [hxy] at hly⟩
  · exfalso
    obtain ⟨h1, h2⟩ := hfp x hxlt hylt hxF hxy
    have hatt := hattr a x ((Tantibar a)^[5] x) haρ h1 h2 (Ne.symm hxy) rfl
      (by rw [five_five, hxF])
    exact not_attracting_of_landing haM hlx hxF hatt

/-- **Attachment points are not cusps.** Let `L` contain every Mandelbar parameter with common
characteristic landing (e.g. `L = closure {a ∈ Mandelbar | rays 371, 404 land together}`). If the
characteristic rays of a localized `c ∈ Mandelbar` land together at a neutral fifth-return point
`z`, and `c` is approached by Mandelbar parameters outside `L`, then `z` is a simple parabolic point:
`(f_c^10)'' z ≠ 0`. -/
theorem neutral_simple_of_attachment {c z : ℂ} {L : Set ℂ} (k : ℤ)
    (hL : ∀ a ∈ Mandelbar, (∃ p : ℂ, Tendsto (ray (bchart a) k) atBot (𝓝 p) ∧
      Tendsto (ray (bchart a) (-32 * k)) atBot (𝓝 p)) → a ∈ L)
    (hcM : c ∈ Mandelbar) (hc : ‖c - cW‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 1 / 27)
    (hfix : (Tantibar c)^[5] z = z) (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hl₁ : Tendsto (ray (bchart c) k) atBot (𝓝 z))
    (hl₂ : Tendsto (ray (bchart c) (-32 * k)) atBot (𝓝 z))
    (hatt : c ∈ closure (Mandelbar \ L)) :
    deriv (deriv ((Tantibar c)^[10])) z ≠ 0 := by
  intro hd2
  have hev := cusp_common_landing_nearby k hcM hc hz hfix hd1 hd2 hl₁ hl₂
  rw [mem_closure_iff_frequently] at hatt
  obtain ⟨a, ha, haML⟩ := (hatt.and_eventually hev).exists
  exact ha.2 (hL a ha.1 (haML ha.1))

end Submission.Obl.localized_attachment_simple_root
