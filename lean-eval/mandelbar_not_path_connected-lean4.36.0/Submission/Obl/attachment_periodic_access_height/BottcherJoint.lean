import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.BottcherMap
import Submission.Obl.attachment_periodic_access_height.Vitali

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Joint continuity of the Böttcher coordinate in the parameter

The set `rdomSet = {(c, u) | u ∈ rdom c}` is open, and `(c, u) ↦ rpsi c u` is continuous on
it. Near a point `(c₀, u₀)` a stage of `c₀` is a connected neighbourhood of `0` and `u₀` with
compact closure in `rdom c` for all `c` near `c₀`; the maps `rpsi c` are bounded by `1` and
agree with the jointly continuous product formula near `0`, so the Vitali criterion applies.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.root_parabolic_basin_boettcher (reciprocalMap)

namespace Submission.Obl.attachment_periodic_access_height

/-- The joint domain of the reciprocal Böttcher coordinate. -/
def rdomSet : Set (ℂ × ℂ) := {p | p.2 ∈ rdom p.1}

lemma continuous_escR : Continuous escR := by
  unfold escR; exact (continuous_const.mul continuous_norm).add continuous_const

lemma continuous_greenConst : Continuous greenConst := by
  have h1 : Continuous fun c => Real.log (escR c) :=
    continuous_escR.log fun c => (escR_pos c).ne'
  have h2 : Continuous fun c => Real.log (2 * escR c ^ 2) :=
    (continuous_const.mul (continuous_escR.pow 2)).log fun c =>
      (mul_pos two_pos (pow_pos (escR_pos c) 2)).ne'
  have : greenConst = fun c => 1 + Real.log (escR c) + Real.log (2 * escR c ^ 2) := rfl
  rw [this]
  exact (continuous_const.add h1).add h2

lemma continuous_T0 : Continuous T0 := by
  have h1 : Continuous fun c => Real.log (escR c) :=
    continuous_escR.log fun c => (escR_pos c).ne'
  have : T0 = fun c => Real.log (escR c) + greenConst c + 2 := rfl
  rw [this]
  exact (h1.add continuous_greenConst).add continuous_const

lemma continuous_green_zero : Continuous fun c : ℂ => green c 0 := by
  have : (fun c : ℂ => green c 0) = (fun p : ℂ × ℂ => green p.1 p.2) ∘ (fun c => (c, 0)) := rfl
  rw [this]
  exact continuous_green.comp (continuous_id.prodMk continuous_const)

lemma continuous_tlev (n : ℕ) : Continuous fun c => tlev c n := by
  have : (fun c => tlev c n) = fun c => max (T0 c) (2 ^ n * green c 0 + 1) := rfl
  rw [this]
  exact continuous_T0.max ((continuous_const.mul continuous_green_zero).add continuous_const)

/-- The base stage is a disc inside the domain. -/
lemma ball_tlev_subset_rdom (c : ℂ) : ball (0 : ℂ) (Real.exp (-tlev c 0)) ⊆ rdom c :=
  stage_tlev_subset_rdom c 0

lemma isOpen_rdomSet : IsOpen rdomSet := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨c₀, u₀⟩ hp
  by_cases hu₀ : u₀ = 0
  · subst hu₀
    -- a uniform disc around `0`
    have hc1 : Continuous fun p : ℂ × ℂ => Real.exp (-tlev p.1 0) :=
      ((continuous_tlev 0).comp continuous_fst).neg.rexp
    have hc2 : Continuous fun p : ℂ × ℂ => ‖p.2‖ := continuous_snd.norm
    have hopen : IsOpen {p : ℂ × ℂ | ‖p.2‖ < Real.exp (-tlev p.1 0)} := isOpen_lt hc2 hc1
    refine Filter.mem_of_superset (hopen.mem_nhds ?_) fun p hp => ?_
    · show ‖(0 : ℂ)‖ < _; simp [Real.exp_pos]
    · exact ball_tlev_subset_rdom p.1 (mem_ball_zero_iff.mpr hp)
  · rcases hp with h | ⟨_, hg⟩
    · exact absurd h hu₀
    have hg1 : ContinuousAt (fun p : ℂ × ℂ => (p.1, p.2⁻¹)) (c₀, u₀) :=
      continuous_fst.continuousAt.prodMk (continuous_snd.continuousAt.inv₀ hu₀)
    have hg2 : ContinuousAt (fun p : ℂ × ℂ => green p.1 p.2⁻¹) (c₀, u₀) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => green p.1 p.2)
        (f := fun p : ℂ × ℂ => (p.1, p.2⁻¹)) continuous_green.continuousAt hg1
    have hg3 : ContinuousAt (fun p : ℂ × ℂ => green p.1 0) (c₀, u₀) :=
      ContinuousAt.comp (g := fun c : ℂ => green c 0) (f := fun p : ℂ × ℂ => p.1)
        continuous_green_zero.continuousAt continuous_fst.continuousAt
    have hcont : ContinuousAt (fun p : ℂ × ℂ => green p.1 p.2⁻¹ - green p.1 0) (c₀, u₀) :=
      hg2.sub hg3
    have hpos : 0 < green c₀ u₀⁻¹ - green c₀ 0 := by linarith
    have hev := hcont.eventually (lt_mem_nhds hpos)
    have hne : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, u₀), p.2 ≠ 0 :=
      continuous_snd.continuousAt.eventually (isOpen_ne.mem_nhds (show u₀ ∈ {y : ℂ | y ≠ 0} from hu₀))
    filter_upwards [hev, hne] with p h1 h2
    exact Or.inr ⟨h2, by linarith⟩

/-! ### A compact connected neighbourhood inside a stage -/

lemma exists_stage_mem {c₀ u₀ : ℂ} (hu₀ : u₀ ∈ rdom c₀) :
    ∃ n : ℕ, u₀ ∈ stage c₀ (tlev c₀ n + 1) n := by
  have hgood : ∀ n, StageGood c₀ (tlev c₀ n + 1) n := fun n =>
    stageGood_of_orbit n fun k hk =>
      (orbit_le_exp_tlev c₀ n k hk).trans (Real.exp_le_exp.mpr (by linarith))
  rcases hu₀ with rfl | ⟨hu0, hgt⟩
  · exact ⟨0, zero_mem_stage _ _ 0⟩
  have hg0 := green_nonneg c₀ 0
  have hpos : 0 < green c₀ u₀⁻¹ := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (max ((T0 c₀ + 3) / green c₀ u₀⁻¹) (4 / (green c₀ u₀⁻¹ - green c₀ 0)))
    (by norm_num : (1 : ℝ) < 2)
  have hn1 : T0 c₀ + 3 < 2 ^ n * green c₀ u₀⁻¹ := by
    have := (le_max_left _ _).trans_lt hn
    rwa [div_lt_iff₀ hpos] at this
  have hn2 : 4 < 2 ^ n * (green c₀ u₀⁻¹ - green c₀ 0) := by
    have := (le_max_right _ _).trans_lt hn
    rwa [div_lt_iff₀ (by linarith)] at this
  refine ⟨n, (mem_stage_iff (hgood n) hu0).mpr ⟨fun k hk h0 => ?_, ?_⟩⟩
  · have := green_iterate c₀ u₀⁻¹ (k + 1)
    rw [h0] at this
    have h2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  · set v := (Tantibar c₀)^[n] u₀⁻¹
    have hgv : green c₀ v = 2 ^ n * green c₀ u₀⁻¹ := green_iterate c₀ u₀⁻¹ n
    by_cases hv : escR c₀ ≤ ‖v‖
    · have habs := abs_green_sub_log_le hv
      rw [abs_le] at habs
      have hvpos : 0 < ‖v‖ := by linarith [escR_pos c₀]
      rw [← Real.exp_log hvpos]
      apply Real.exp_lt_exp.mpr
      unfold tlev
      have : max (T0 c₀) (2 ^ n * green c₀ 0 + 1) < Real.log ‖v‖ - 1 :=
        max_lt (by linarith [habs.2]) (by nlinarith [habs.2])
      linarith
    · push Not at hv
      have := green_le_of_norm_lt hv
      have hT0 : T0 c₀ = Real.log (escR c₀) + greenConst c₀ + 2 := rfl
      linarith

/-- The closure of the shifted stage stays in a compact subset of the domain. -/
def stageHull (c : ℂ) (t : ℝ) (n : ℕ) : Set ℂ :=
  {u | u = 0 ∨ (u ≠ 0 ∧ Real.exp t ≤ ‖(Tantibar c)^[n] u⁻¹‖)}

lemma stage_subset_stageHull {c : ℂ} {t : ℝ} {n : ℕ} (hg : StageGood c t n) :
    stage c t n ⊆ stageHull c t n := by
  intro u hu
  by_cases hu0 : u = 0
  · exact Or.inl hu0
  exact Or.inr ⟨hu0, ((mem_stage_iff hg hu0).mp hu).2.le⟩

lemma isClosed_stageHull (c : ℂ) (t : ℝ) (n : ℕ) : IsClosed (stageHull c t n) := by
  apply isClosed_of_closure_subset
  intro u hu
  by_cases hu0 : u = 0
  · exact Or.inl hu0
  refine Or.inr ⟨hu0, ?_⟩
  by_contra hlt
  push Not at hlt
  have hg : Continuous (fun w : ℂ => ‖(Tantibar c)^[n] w‖) :=
    ((continuous_iterate_tantibar n).comp (continuous_const.prodMk continuous_id)).norm
  have hcont : ContinuousAt (fun v : ℂ => ‖(Tantibar c)^[n] v⁻¹‖) u :=
    hg.continuousAt.comp (continuousAt_inv₀ hu0)
  have hev : ∀ᶠ v in 𝓝 u, ‖(Tantibar c)^[n] v⁻¹‖ < Real.exp t ∧ v ≠ 0 :=
    (hcont.eventually (gt_mem_nhds hlt)).and (isOpen_ne.mem_nhds hu0)
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff_nhds.mp hu _ hev
  rcases hv2 with h | ⟨_, h⟩
  · exact hv1.2 h
  · linarith [hv1.1]

lemma stageHull_bounded {c : ℂ} {t : ℝ} {n : ℕ} (ht : ‖(Tantibar c)^[n] 0‖ < Real.exp t) :
    Bornology.IsBounded (stageHull c t n) := by
  have hcont : Continuous (fun w : ℂ => ‖(Tantibar c)^[n] w‖) :=
    ((continuous_iterate_tantibar n).comp (continuous_const.prodMk continuous_id)).norm
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt.eventually (gt_mem_nhds ht) : ∀ᶠ w in 𝓝 (0 : ℂ),
      ‖(Tantibar c)^[n] w‖ < Real.exp t)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨δ⁻¹, fun u hu => ?_⟩
  rcases hu with rfl | ⟨hu0, hu⟩
  · simp [inv_nonneg.mpr hδ.le]
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  have : u⁻¹ ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_inv]
    exact (inv_lt_comm₀ (norm_pos_iff.mpr hu0) hδ).mpr hlt
  have := hball this
  simp only [mem_ofPred_eq] at this
  linarith

lemma stageHull_subset_rdom {c : ℂ} {n : ℕ} :
    stageHull c (tlev c n + 1) n ⊆ rdom c := by
  intro u hu
  rcases hu with rfl | ⟨hu0, hu⟩
  · exact Or.inl rfl
  have hesc : escR c ≤ ‖(Tantibar c)^[n] u⁻¹‖ :=
    (escR_le_exp_of_T0_le (by linarith [T0_le_tlev c n])).trans hu
  have h1 := log_norm_le_green_add_one hesc
  rw [green_iterate] at h1
  have hpos : 0 < ‖(Tantibar c)^[n] u⁻¹‖ := by linarith [escR_pos c]
  have h3 : tlev c n + 1 ≤ Real.log ‖(Tantibar c)^[n] u⁻¹‖ := by
    rw [Real.le_log_iff_exp_le hpos]; exact hu
  have h4 : 2 ^ n * green c 0 + 1 ≤ tlev c n := le_max_right _ _
  have h5 : 2 ^ n * green c 0 < 2 ^ n * green c u⁻¹ := by linarith
  exact Or.inr ⟨hu0, lt_of_mul_lt_mul_left h5 (by positivity)⟩

lemma norm_iterate_zero_lt {c : ℂ} (n : ℕ) :
    ‖(Tantibar c)^[n] 0‖ < Real.exp (tlev c n + 1) := by
  rcases n with _ | n
  · simp [Real.exp_pos]
  · have h := orbit_le_exp_tlev c (n + 1) n (by omega)
    have : (Tantibar c)^[n + 1] 0 = (Tantibar c)^[n] c := by
      rw [iterate_succ_apply]; simp [Tantibar]
    rw [this]
    exact h.trans_lt (Real.exp_lt_exp.mpr (by linarith))

/-! ### Joint continuity -/

/-- The reciprocal Böttcher coordinate is jointly continuous. -/
theorem continuousOn_rpsi : ContinuousOn (fun p : ℂ × ℂ => rpsi p.1 p.2) rdomSet := by
  rintro ⟨c₀, u₀⟩ hp
  apply ContinuousAt.continuousWithinAt
  have hu₀ : u₀ ∈ rdom c₀ := hp
  obtain ⟨n, hn⟩ := exists_stage_mem hu₀
  set t := tlev c₀ n + 1
  have hgood : StageGood c₀ t n := stageGood_of_orbit n fun k hk =>
    (orbit_le_exp_tlev c₀ n k hk).trans (Real.exp_le_exp.mpr (by linarith))
  have hT : T0 c₀ ≤ t := by linarith [T0_le_tlev c₀ n]
  set V := stage c₀ t n
  obtain ⟨hVo, hVs⟩ := stage_open_simplyConnected hgood (escR_le_exp_of_T0_le hT) n le_rfl
  have hVc : IsPreconnected V := hVs.isPathConnected.isConnected.isPreconnected
  have hV0 : (0 : ℂ) ∈ V := zero_mem_stage _ _ _
  -- uniform inclusion of a compact hull
  set K := stageHull c₀ t n
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded (isClosed_stageHull c₀ t n)
    (stageHull_bounded (norm_iterate_zero_lt n))
  have hKdom : K ⊆ rdom c₀ := stageHull_subset_rdom
  have hunif : ∀ᶠ c in 𝓝 c₀, K ⊆ rdom c := by
    have := hKc.eventually_forall_of_forall_eventually (x₀ := c₀)
      (P := fun c u => u ∈ rdom c) (fun u hu => isOpen_rdomSet.mem_nhds (hKdom hu))
    exact this.mono fun c hc u hu => hc u hu
  have hVK : V ⊆ K := stage_subset_stageHull hgood
  -- agreement with the product formula on a uniform disc
  set ρ := Real.exp (-t) / 2
  have hρ : 0 < ρ := by positivity
  have htl : tlev c₀ 0 ≤ t := by
    have : tlev c₀ 0 ≤ tlev c₀ n := by
      unfold tlev
      apply max_le_max le_rfl
      have : (2 : ℝ) ^ 0 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.zero_le n)
      nlinarith [green_nonneg c₀ 0]
    linarith
  have hρ0 : ρ < Real.exp (-tlev c₀ 0) := by
    have : Real.exp (-t) ≤ Real.exp (-tlev c₀ 0) := Real.exp_le_exp.mpr (by linarith)
    simp only [ρ]; linarith [Real.exp_pos (-t)]
  have hρc : ∀ᶠ c in 𝓝 c₀, ρ < Real.exp (-tlev c 0) :=
    ((continuous_tlev 0).neg.rexp.continuousAt (x := c₀)).eventually (lt_mem_nhds hρ0)
  have hagree : ∀ᶠ c in 𝓝 c₀, EqOn (rpsi c) (rbot c) (ball 0 ρ) := by
    filter_upwards [hρc] with c hc
    intro u hu
    have hsub : ball (0 : ℂ) ρ ⊆ ball 0 (Real.exp (-tlev c 0)) := ball_subset_ball hc.le
    have hB := (rbott_rkappa c).mono (hsub.trans (ball_tlev_subset_rdom c))
      isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self hρ)
    have hB' := (rbase (exp_neg_le_rrad_of_T0_le (T0_le_tlev c 0))).mono hsub isOpen_ball
      (convex_ball _ _).isPreconnected (mem_ball_self hρ)
    have := hB.eqOn hB' hu
    simp only [rpsi, rbot]
    rw [this]
  -- the disc lies in `V`
  have hstage_mono : ∀ k ≤ n, stage c₀ t 0 ⊆ stage c₀ t k := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact (ih (by omega)).trans (stage_mono_succ (fun j hj => hgood j (by omega))
        (escR_le_exp_of_T0_le hT))
  have hballV : ball (0 : ℂ) ρ ⊆ V := by
    refine (ball_subset_ball ?_).trans (hstage_mono n le_rfl)
    simp only [ρ]; linarith [Real.exp_pos (-t)]
  have hρrad : ρ ≤ rrad c₀ := by
    have := exp_neg_le_rrad_of_T0_le hT
    simp only [ρ]; linarith [Real.exp_pos (-t)]
  -- the Vitali criterion
  have hdiff₀ : DifferentiableOn ℂ (rpsi c₀) V :=
    (differentiableOn_rpsi c₀).mono (hVK.trans hKdom)
  have hF : ∀ᶠ c in 𝓝 c₀, DifferentiableOn ℂ (rpsi c) V ∧
      MapsTo (rpsi c) V (closedBall 0 1) := by
    filter_upwards [hunif] with c hc
    refine ⟨(differentiableOn_rpsi c).mono (hVK.trans hc), fun u hu => ?_⟩
    rw [mem_closedBall_zero_iff]
    by_cases hu0 : u = 0
    · subst hu0; simp [rpsi_zero]
    rw [norm_rpsi (hc (hVK hu)) hu0, Real.exp_le_one_iff, neg_nonpos]
    exact green_nonneg _ _
  have hnear : ∀ᶠ u in 𝓝 (0 : ℂ), Tendsto (fun c => rpsi c u) (𝓝 c₀) (𝓝 (rpsi c₀ u)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with u hu
    have hu' : (c₀, u) ∈ nearInf := by
      show ‖u‖ < rrad c₀
      exact (mem_ball_zero_iff.mp hu).trans_le hρrad
    have hpair : ContinuousAt (fun c : ℂ => (c, u)) c₀ :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hcont : Tendsto (fun c => rbot c u) (𝓝 c₀) (𝓝 (rbot c₀ u)) :=
      (ContinuousAt.comp (g := fun p : ℂ × ℂ => rbot p.1 p.2) (f := fun c : ℂ => (c, u))
        (continuousOn_rbot.continuousAt (isOpen_nearInf.mem_nhds hu')) hpair).tendsto
    have h0 : rpsi c₀ u = rbot c₀ u := hagree.self_of_nhds hu
    rw [h0]
    exact hcont.congr' (hagree.mono fun c hc => (hc hu).symm)
  have hloc := tendstoLocallyUniformlyOn_of_bounded hVo hVc hV0 hdiff₀ hF hnear
  -- conclude joint continuity at `(c₀, u₀)`
  have hloc' : TendstoLocallyUniformlyOn (fun q : ℂ × ℂ => rpsi q.1) (rpsi c₀)
      (𝓝 (c₀, u₀)) V := by
    intro U hU x hx
    obtain ⟨s, hs, hev⟩ := hloc U hU x hx
    exact ⟨s, hs, (continuous_fst.continuousAt (x := (c₀, u₀))).eventually hev⟩
  have hu₀V : u₀ ∈ V := hn
  have := hloc'.tendsto_comp (hdiff₀.continuousOn.continuousWithinAt hu₀V) hu₀V
    (g := fun q : ℂ × ℂ => q.2) (tendsto_nhdsWithin_iff.mpr ⟨continuous_snd.continuousAt,
      continuous_snd.continuousAt.eventually (hVo.mem_nhds hu₀V)⟩)
  exact this

end Submission.Obl.attachment_periodic_access_height
