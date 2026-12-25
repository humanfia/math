import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_propagation_joint_limit.Contacts
import Submission.Obl.iharm_propagation_joint_limit.Slopes
set_option linter.unusedVariables false

/-!
# `Submission.iharm_propagation_joint_limit`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_propagation_joint_limit`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_propagation_joint_limit/`
belong to this obligation.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Submission.Obl.iharm_propagation_joint_limit

theorem _root_.Submission.iharm_propagation_joint_limit : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Type) [TopologicalSpace Ω] [TopologicalSpace.MetrizableSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] (B K H CU : ℝ) (v W : E × ℝ → ℝ) (J Φ : ℝ → E × ℝ → ℝ) (r ε : ℕ → ℝ) (μ : ℕ → MeasureTheory.ProbabilityMeasure Ω) (e : Ω → E × ℝ) (η : Ω → Bool) (z : ℕ → Ω → E × ℝ) (p : ℕ → Ω → E), 2 ≤ B → 0 ≤ K → Continuous v → ContinuousOn W {z : E × ℝ | 0 < z.2} → (∀ z : E × ℝ, 0 < z.2 → W z ≤ v z) → (∀ j, 0 < r j) → Filter.Tendsto r Filter.atTop (nhds 0) → (∀ N, 0 < ε N) → Filter.Tendsto ε Filter.atTop (nhds 0) → Continuous e → Continuous η → (∀ j, Continuous (z j)) → (∀ j, Continuous (p j)) → (∀ ω, ‖(e ω).1‖ ≤ B ∧ 0 ≤ (e ω).2 ∧ (e ω).2 ≤ B) → (∀ j ω, ‖(z j ω).1‖ ≤ B ∧ r j ≤ (z j ω).2 ∧ (z j ω).2 ≤ B) → (∀ S : Set (E × ℝ), IsCompact S → (∀ z ∈ S, 0 < z.2) → TendstoUniformlyOn (fun ε z => 2 * ε * J ε z) (fun z => W z - v z) (nhdsWithin 0 (Set.Ioi 0)) S) → (∀ ε ℓ : ℝ, 0 < ε → ε ≤ ℓ → ∀ z : E × ℝ, 0 < z.2 → J ε z ≤ Φ ℓ z) → (∀ ℓ : ℝ, 0 < ℓ → Continuous (Φ ℓ)) → (∀ ℓ ℓ' : ℝ, 0 < ℓ → ℓ ≤ ℓ' → ∀ z : E × ℝ, Φ ℓ z ≤ Φ ℓ' z) → (∀ B : ℝ, 2 ≤ B → ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∀ z : E × ℝ, ‖z.1‖ ≤ B → |z.2| ≤ B → Φ ℓ z ≤ CU * (1 + Real.log B) ^ 4) → (∀ N, MeasureTheory.Integrable (fun ω => J (ε N) (e ω)) (μ N : MeasureTheory.Measure Ω) ∧ H ≤ ∫ ω, J (ε N) (e ω) ∂(μ N : MeasureTheory.Measure Ω) ∧ (∀ᵐ ω ∂(μ N : MeasureTheory.Measure Ω), 0 < (e ω).2 ∧ (η ω = true → (e ω).2 = r N))) → (∀ N j, j ≤ N → MeasureTheory.Integrable (fun ω => J (ε N) (z j ω)) (μ N : MeasureTheory.Measure Ω) ∧ H ≤ ∫ ω, J (ε N) (z j ω) ∂(μ N : MeasureTheory.Measure Ω) ∧ (∀ᵐ ω ∂(μ N : MeasureTheory.Measure Ω), η ω = true → (z j ω).2 = r j) ∧ (1 / 4 : ENNReal) ≤ (μ N : MeasureTheory.Measure Ω) {ω | η ω = true ∧ ‖(e ω).1 - (z j ω).1 - ((e ω).2 - r j) • p j ω‖ ≤ K * r j}) → ∃ ω : Ω, η ω = true ∧ (e ω).2 = 0 ∧ (∃ L : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → L ≤ Φ ℓ (e ω)) ∧ (∀ j, (z j ω).2 = r j ∧ W (z j ω) = v (z j ω)) ∧ ∃ᶠ j in Filter.atTop, ‖(e ω).1 - (z j ω).1 + r j • p j ω‖ ≤ K * r j := by
  classical
  intro E _ _ _ Ω _ _ _ _ _ B K H CU v W J Φ r ε μ e η z p
    hB hK hv hW hWv hrpos hr hεpos hε he hη hz hp heB hzB hconv hJΦ hΦcont hΦmono hΦupper
    hterminal hmarked
  let : MetricSpace Ω := TopologicalSpace.metrizableSpaceMetric Ω
  obtain ⟨ν, _, s, hs, hμ⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (μ n))
  have hweak : Tendsto (fun n => μ (s n)) atTop (𝓝 ν) := hμ
  have hεs : Tendsto (fun n => ε (s n)) atTop (𝓝 0) := hε.comp hs.tendsto_atTop
  have hrs : Tendsto (fun n => r (s n)) atTop (𝓝 0) := hr.comp hs.tendsto_atTop
  have hεwithin : Tendsto (fun n => ε (s n)) atTop (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hεs, Eventually.of_forall (fun n => hεpos (s n))⟩
  have hjs (j : ℕ) : ∀ᶠ n in atTop, j ≤ s n :=
    hs.tendsto_atTop.eventually (eventually_ge_atTop j)
  -- The terminal height on success vanishes in the weak limit.
  have htime : ∀ᵐ ω ∂(ν : Measure Ω), η ω = true → (e ω).2 = 0 := by
    let f : Ω → ℝ := fun ω => if η ω = true then (e ω).2 else 0
    have hf : Continuous f := continuous_success hη he.snd
    have hn := ae_zero_of_weak_upper hweak hf (a := fun n => r (s n))
      (fun ω => by dsimp [f]; split_ifs; exact (heB ω).2.1; rfl) hrs
    have hi : ∀ᶠ n in atTop, (∫ ω, f ω ∂(μ (s n) : Measure Ω)) ≤ r (s n) := by
      apply Eventually.of_forall
      intro n
      calc
        (∫ ω, f ω ∂(μ (s n) : Measure Ω)) ≤
            ∫ ω, r (s n) ∂(μ (s n) : Measure Ω) := by
          apply integral_mono_ae (continuous_integrable hf _) (integrable_const _)
          filter_upwards [(hterminal (s n)).2.2] with ω hω
          dsimp [f]
          split_ifs with hηω
          · exact (hω.2 hηω).le
          · exact (hrpos (s n)).le
        _ = r (s n) := by simp
    filter_upwards [hn hi] with ω hω hηω
    simpa [f, hηω] using hω
  -- The marked heights and contact equations hold simultaneously almost surely.
  have hlevels : ∀ᵐ ω ∂(ν : Measure Ω), ∀ j, η ω = true → (z j ω).2 = r j := by
    apply ae_all_iff.mpr
    intro j
    let f : Ω → ℝ := fun ω => if η ω = true then |(z j ω).2 - r j| else 0
    have hf : Continuous f := continuous_success hη (((hz j).snd.sub continuous_const).abs)
    have hn := ae_zero_of_weak_upper hweak hf (a := fun _ => (0 : ℝ))
      (fun ω => by dsimp [f]; split_ifs; exact abs_nonneg _; rfl) tendsto_const_nhds
    have hi : ∀ᶠ n in atTop, (∫ ω, f ω ∂(μ (s n) : Measure Ω)) ≤ 0 := by
      filter_upwards [hjs j] with n hn
      calc
        (∫ ω, f ω ∂(μ (s n) : Measure Ω)) ≤
            ∫ ω, (0 : ℝ) ∂(μ (s n) : Measure Ω) := by
          apply integral_mono_ae (continuous_integrable hf _) (integrable_const _)
          filter_upwards [(hmarked (s n) j hn).2.2.1] with ω hω
          dsimp [f]
          split_ifs with hηω
          · simp [hω hηω]
          · rfl
        _ = 0 := by simp
    filter_upwards [hn hi] with ω hω hηω
    simpa [f, hηω, abs_eq_zero, sub_eq_zero] using hω
  have hcontacts : ∀ᵐ ω ∂(ν : Measure Ω), ∀ j, W (z j ω) = v (z j ω) := by
    apply ae_all_iff.mpr
    intro j
    have hzpos : ∀ ω, 0 < (z j ω).2 := fun ω => lt_of_lt_of_le (hrpos j) (hzB j ω).2.1
    have hc : Continuous (fun ω => W (z j ω) - v (z j ω)) :=
      (hW.comp_continuous (hz j) hzpos).sub (hv.comp (hz j))
    apply ae_contact_of_moment hweak hc (fun ω => hWv _ (hzpos ω))
      (J := fun n ω => J (ε (s n)) (z j ω)) (ε := fun n => ε (s n)) (H := H)
      (fun n => hεpos (s n)) hεs
    · filter_upwards [hjs j] with n hn
      exact ⟨(hmarked (s n) j hn).1, (hmarked (s n) j hn).2.1⟩
    · intro δ hδ
      have hu := hconv (Set.range (z j)) (isCompact_range (hz j))
        (fun w hw => by obtain ⟨ω, rfl⟩ := hw; exact hzpos ω)
      filter_upwards [hεwithin.eventually ((Metric.tendstoUniformlyOn_iff.mp hu) δ hδ)] with n hn ω
      have hh := hn (z j ω) (mem_range_self ω)
      rw [Real.dist_eq] at hh
      have hh' := (abs_lt.mp hh).1
      linarith
  -- Each fixed terminal slope has limiting expectation at least H.
  have hslopeInt : ∀ ℓ : ℝ, 0 < ℓ →
      H ≤ ∫ ω, Φ ℓ (e ω) ∂(ν : Measure Ω) := by
    intro ℓ hℓ
    apply ge_of_tendsto (weak_integral hweak ((hΦcont ℓ hℓ).comp he))
    filter_upwards [hεs.eventually_le_const hℓ] with n hn
    refine (hterminal (s n)).2.1.trans ?_
    apply integral_mono_ae (hterminal (s n)).1
      (continuous_integrable ((hΦcont ℓ hℓ).comp he) _)
    filter_upwards [(hterminal (s n)).2.2] with ω hω
    exact hJΦ _ _ (hεpos (s n)) hn _ hω.1
  let q : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hqpos : ∀ n, 0 < q n := fun n => by dsimp [q]; positivity
  have hqone : ∀ n, q n ≤ 1 := fun n => by
    dsimp [q]
    apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hqanti : Antitone q := by
    intro n m hnm
    dsimp [q]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hqlim : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hslopes : ∀ᵐ ω ∂(ν : Measure Ω), ∃ L : ℝ, ∀ ℓ : ℝ,
      0 < ℓ → ℓ ≤ 1 → L ≤ Φ ℓ (e ω) := by
    have ha := ae_lower_bound_of_antitone ν (fun n ω => Φ (q n) (e ω))
      (CU * (1 + Real.log B) ^ 4) H
      (fun n => continuous_integrable ((hΦcont _ (hqpos n)).comp he) ν)
      (fun n => ((hΦcont _ (hqpos n)).comp he).measurable)
      (fun n m hnm ω => hΦmono _ _ (hqpos m) (hqanti hnm) _)
      (fun n ω => hΦupper B hB _ (hqpos n) (hqone n) _ (heB ω).1
        (by rw [abs_of_nonneg (heB ω).2.1]; exact (heB ω).2.2))
      (fun n => hslopeInt _ (hqpos n))
    filter_upwards [ha] with ω hω
    obtain ⟨L, hL⟩ := hω
    refine ⟨L, fun ℓ hℓ hℓone => ?_⟩
    obtain ⟨n, hn⟩ := (hqlim.eventually_le_const hℓ).exists
    exact (hL n).trans (hΦmono _ _ (hqpos n) hn _)
  -- Closed localization events retain mass at least 1/4.
  let F : ℕ → Set Ω := fun j => {ω | η ω = true ∧
    ‖(e ω).1 - (z j ω).1 - ((e ω).2 - r j) • p j ω‖ ≤ K * r j}
  have hFclosed : ∀ j, IsClosed (F j) := by
    intro j
    change IsClosed ({ω : Ω | η ω = true} ∩
      {ω : Ω | ‖(e ω).1 - (z j ω).1 - ((e ω).2 - r j) • p j ω‖ ≤ K * r j})
    exact IsClosed.inter (isClosed_singleton.preimage hη)
      (isClosed_le
        ((he.fst.sub (hz j).fst).sub ((he.snd.sub continuous_const).smul (hp j))).norm
        continuous_const)
  have hFmass : ∀ j, (1 / 4 : ℝ≥0∞) ≤ (ν : Measure Ω) (F j) := by
    intro j
    apply weak_closed_lower hweak (hFclosed j)
    filter_upwards [hjs j] with n hn
    exact (hmarked (s n) j hn).2.2.2
  have hlimsup : (ν : Measure Ω) {ω | ∃ᶠ j in atTop, ω ∈ F j} ≠ 0 :=
    limsup_mass_pos (fun j => (hFclosed j).measurableSet) (by norm_num) hFmass
  have hall : ∀ᵐ ω ∂(ν : Measure Ω),
      (η ω = true → (e ω).2 = 0) ∧
      (∃ L : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → L ≤ Φ ℓ (e ω)) ∧
      (∀ j, η ω = true → (z j ω).2 = r j) ∧
      (∀ j, W (z j ω) = v (z j ω)) := by
    filter_upwards [htime, hslopes, hlevels, hcontacts] with ω ht hsl hl hc
    exact ⟨ht, hsl, hl, hc⟩
  have hex : ∃ ω, (∃ᶠ j in atTop, ω ∈ F j) ∧
      (η ω = true → (e ω).2 = 0) ∧
      (∃ L : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → L ≤ Φ ℓ (e ω)) ∧
      (∀ j, η ω = true → (z j ω).2 = r j) ∧
      (∀ j, W (z j ω) = v (z j ω)) := by
    by_contra hn
    have hnull : ∀ᵐ ω ∂(ν : Measure Ω), ¬ (∃ᶠ j in atTop, ω ∈ F j) := by
      filter_upwards [hall] with ω hω hfreq
      exact hn ⟨ω, hfreq, hω⟩
    exact hlimsup (by simpa only [not_not] using ae_iff.mp hnull)
  obtain ⟨ω, hfreq, ht, hsl, hl, hc⟩ := hex
  obtain ⟨j, hj⟩ := hfreq.exists
  have hηω : η ω = true := hj.1
  have htω := ht hηω
  refine ⟨ω, hηω, htω, hsl, fun j => ⟨hl j hηω, hc j⟩, ?_⟩
  refine hfreq.mono ?_
  intro j hj
  simpa [F, htω] using hj.2


end Submission.Obl.iharm_propagation_joint_limit
