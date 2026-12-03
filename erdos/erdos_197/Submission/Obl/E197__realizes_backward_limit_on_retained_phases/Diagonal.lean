import Submission.Obl.E197__realizes_backward_limit_on_retained_phases.FixedScale

open Filter Set MeasureTheory TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction

namespace Submission.Obl.E197__realizes_backward_limit_on_retained_phases

open Submission.Lib.RankedDilation Submission.Lib.NormalizedDilation

private theorem strict_selection {p : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ j in atTop, p n j) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ n, p n (s n) := by
  choose b hb using fun n ↦ eventually_atTop.mp (h n)
  let s (n : ℕ) := n + ∑ i ∈ Finset.range (n + 1), b i
  refine ⟨s, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ hb n _ ?_⟩
  · simp only [s, Finset.sum_range_succ]
    omega
  · simp only [s, Finset.sum_range_succ]
    omega

private theorem dyadic_product {x : ℝ} (hx : ∃ l : ℕ, x = (2 : ℝ)^l) (k : ℕ)
    (h : 1 ≤ x * (2 : ℝ)⁻¹ ^ k) : ∃ l : ℕ, x * (2 : ℝ)⁻¹ ^ k = (2 : ℝ)^l := by
  obtain ⟨l, rfl⟩ := hx
  rw [inv_pow, ← div_eq_mul_inv] at h
  have hk : k ≤ l := (pow_le_pow_iff_right₀ (by norm_num : 1 < (2 : ℝ))).mp
    (by simpa using (le_div_iff₀ (by positivity)).mp h)
  exact ⟨l-k, by rw [inv_pow, pow_sub₀ _ (by norm_num) hk]⟩

/-- The diagonal uses one finite set of potentially divergent characters
at each stage, along with the mass and the normalized empirical probability. -/
theorem realizes_on_old_phases (e : Bool → ℕ → ℕ) (m : Model) (P : Law)
    (he : AvoidingPartition e) (hm : m.Full e) (ha : Accumulates m.law P) :
    ∃ (N : ℕ → ℝ) (s : ℕ → ℕ), StrictMono s ∧ (∀ j, ∃ k : ℕ, N j = (2 : ℝ)^k) ∧
      (⟨N, m.frequency ∘ s, m.group, m.shift, m.haar, P, m.ordinaryCoordinate⟩ : Model).Realizes e := by
  classical
  obtain ⟨Q, k, _, hQ, hk⟩ := ha
  obtain ⟨hpos, hdiv, hclosed, hshift, hmass, hsupport, hinv, hfreq, hord, hrates,
    hbase, hranks, _⟩ := hm.1
  have : IsProbabilityMeasure m.haar := ⟨hmass⟩
  have : MetrizableSpace Law := instMetrizableSpaceProbabilityMeasure _
  let : MetricSpace Law := metrizableSpaceMetric _
  let t (n : ℕ) := (2 : ℝ)⁻¹ ^ k n
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ht' (n : ℕ) : t n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let row (n j : ℕ) := empiricalFinite he (mul_pos (hpos j) (ht n)) (m.frequency j)
  let pair (μ : FiniteMeasure Entry) := (μ.mass, μ.normalize)
  have hrow (n : ℕ) : Tendsto (fun j ↦ pair (row n j)) atTop (𝓝 ((1 : NNReal), Q n)) := by
    have h := empirical_fixed_scale he hm.1 (ht n) (ht' n) (hk n)
    have hn := FiniteMeasure.tendsto_normalize_of_tendsto h (Q n).toFiniteMeasure_ne_zero
    simpa only [ProbabilityMeasure.mass_toFiniteMeasure, _root_.ProbabilityMeasure.toFiniteMeasure_normalize_eq_self]
      using h.mass.prodMk_nhds hn
  let Char := ℕ →₀ ℤ
  let : Encodable Char := Encodable.ofCountable _
  let chars (n : ℕ) := (Finset.range (n+1)).biUnion (fun l ↦ (Encodable.decode (α := Char) l).toFinset)
  have hmem (γ : Char) : ∀ᶠ n in atTop, γ ∈ chars n := by
    filter_upwards [eventually_ge_atTop (Encodable.encode γ)] with n hn
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), by simp⟩
  let good (n j : ℕ) := dist (pair (row n j)) (1, Q n) < 1/((n : ℝ)+1) ∧
    (n : ℝ)+1 ≤ m.scale j * t n ∧
    ∀ γ ∈ chars n, (∃ p ∈ m.group, characterValue γ p ≠ 0) →
      (n : ℝ) ≤ m.scale j * t n * ‖characterValue γ (m.frequency j)‖
  have hgood (n : ℕ) : ∀ᶠ j in atTop, good n j := by
    have hchars : ∀ᶠ j in atTop, ∀ γ ∈ chars n, (∃ p ∈ m.group, characterValue γ p ≠ 0) →
        (n : ℝ) ≤ m.scale j * t n * ‖characterValue γ (m.frequency j)‖ := by
      apply (eventually_all_finset _).mpr
      intro γ hγ
      by_cases h : ∃ p ∈ m.group, characterValue γ p ≠ 0
      · have hh := (((hrates γ).2 h).atTop_mul_const (ht n)).eventually_ge_atTop (n : ℝ)
        filter_upwards [hh] with j hj _
        simpa only [mul_right_comm] using hj
      · exact .of_forall fun _ h' ↦ (h h').elim
    exact ((Metric.tendsto_nhds.mp (hrow n) (1/((n : ℝ)+1)) (by positivity)).and
      ((hdiv.atTop_mul_const (ht n)).eventually_ge_atTop ((n : ℝ)+1))).and hchars |>.mono
        fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩
  obtain ⟨s, hs, hsel⟩ := strict_selection hgood
  let N (n : ℕ) := m.scale (s n) * t n
  have hf : Tendsto (fun n ↦ pair (row n (s n))) atTop (𝓝 ((1 : NNReal), P)) := by
    apply (tendsto_const_nhds.prodMk_nhds hQ).congr_dist
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    rw [dist_comm]
    exact (hsel n).1.le
  have hemlim : Tendsto (fun n ↦ row n (s n)) atTop (𝓝 P.toFiniteMeasure) := by
    apply (FiniteMeasure.tendsto_normalize_iff_tendsto P.toFiniteMeasure_ne_zero).mp
    simpa only [ProbabilityMeasure.mass_toFiniteMeasure, _root_.ProbabilityMeasure.toFiniteMeasure_normalize_eq_self]
      using And.intro hf.snd_nhds hf.fst_nhds
  have hnormal : P ∈ normalized m.haar := by
    apply (isClosed_normalized _).mem_of_tendsto hQ (.of_forall fun n ↦ ?_)
    let a : normalized m.haar := ⟨m.law, hbase, hranks⟩
    have h : (scaledLaw (ht n) a).val = Q n := ProbabilityMeasure.toMeasure_injective (hk n).symm
    exact h ▸ (scaledLaw (ht n) a).property
  refine ⟨N, s, hs, fun n ↦ dyadic_product (hm.2.2.1 (s n)) (k n)
    ((le_add_of_nonneg_left (Nat.cast_nonneg n)).trans (hsel n).2.1), ?_⟩
  refine ⟨fun n ↦ mul_pos (hpos _) (ht n), tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop,
    hclosed, hshift, hmass, hsupport, hinv, hfreq.comp hs.tendsto_atTop,
    fun n d ↦ hord (s n) d, fun γ ↦ ⟨?_, ?_⟩, hnormal.1, hnormal.2, fun f ↦ ?_⟩
  · exact .of_forall fun n ↦ (by linarith : (n : ℝ) ≤ n+1).trans (hsel n).2.1
  · intro hγ
    apply squeeze_zero (fun n ↦ mul_nonneg (mul_pos (hpos _) (ht n)).le (norm_nonneg _))
      _ (((hrates γ).1 hγ).comp hs.tendsto_atTop)
    intro n
    dsimp [N]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_of_le_one_right (hpos _).le (ht' _)
  · intro hγ
    apply tendsto_atTop_mono' _ _ tendsto_natCast_atTop_atTop
    filter_upwards [hmem γ] with n hn using (hsel n).2.2 γ hn hγ
  · have hh := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hemlim f
    exact hh.congr' (.of_forall fun n ↦ integral_empirical e (mul_pos (hpos _) (ht n)) (m.frequency (s n)) f)

end Submission.Obl.E197__realizes_backward_limit_on_retained_phases
