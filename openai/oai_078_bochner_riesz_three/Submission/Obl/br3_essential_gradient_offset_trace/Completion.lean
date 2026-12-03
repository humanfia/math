import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace Submission.Obl.br3_essential_gradient_offset_trace

/-- Summable successive integral distances give pointwise Cauchy sequences. -/
theorem ae_cauchySeq_of_summable_integral_dist
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : ℕ → X → ℝ}
    (hF : ∀ l, Integrable (fun x => F (l + 1) x - F l x) μ)
    (hsum : Summable (fun l => ∫ x, |F (l + 1) x - F l x| ∂μ)) :
    ∀ᵐ x ∂μ, CauchySeq (fun l => F l x) := by
  have heq (l : ℕ) :
      eLpNorm (fun x => F (l + 1) x - F l x) 1 μ =
        ENNReal.ofReal (∫ x, |F (l + 1) x - F l x| ∂μ) := by
    simpa [Real.norm_eq_abs] using MemLp.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (1 : ℝ≥0∞) ≠ 0) ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 (hF l))
  have htop : ∑' l, eLpNorm (fun x => F (l + 1) x - F l x) 1 μ ≠ ∞ := by
    simp_rw [heq]
    exact hsum.tsum_ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top
    (by rfl : (1 : ℝ≥0∞) ≤ 1) htop] with x hx
  apply cauchySeq_of_summable_dist
  simpa [Real.dist_eq, abs_sub_comm] using hx

/-- Select offsets approaching a closure point fast enough for countably
many local bounds at once. -/
theorem exists_fast_offsets {V : Type*} [NormedAddCommGroup V]
    {S : Set V} (hS : (0 : V) ∈ closure S)
    (r M : ℕ → ℝ) (hr : ∀ k, 0 < r k) :
    ∃ y : ℕ → V, (∀ l, y l ∈ S) ∧ Tendsto y atTop (𝓝 0) ∧
      ∀ l k, k ≤ l → ‖y l‖ < r k ∧ M k * ‖y l‖ < (1 / 2 : ℝ) ^ l := by
  haveI : NeBot (𝓝[S] (0 : V)) := mem_closure_iff_nhdsWithin_neBot.mp hS
  have hex (l : ℕ) : ∃ v ∈ S, ‖v‖ < (1 / 2 : ℝ) ^ l ∧
      ∀ k ≤ l, ‖v‖ < r k ∧ M k * ‖v‖ < (1 / 2 : ℝ) ^ l := by
    have hnorm : Tendsto (fun v : V => ‖v‖) (𝓝[S] 0) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_norm.tendsto (0 : V)).mono_left nhdsWithin_le_nhds
    have hall : ∀ᶠ v in 𝓝[S] (0 : V),
        ∀ k ∈ Finset.range (l + 1), ‖v‖ < r k ∧
          M k * ‖v‖ < (1 / 2 : ℝ) ^ l := by
      apply (eventually_all_finset _).mpr
      intro k hk
      apply (hnorm.eventually (gt_mem_nhds (hr k))).and
      have ht : Tendsto (fun v : V => M k * ‖v‖) (𝓝[S] 0) (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hnorm (a := M k)
      exact ht.eventually (gt_mem_nhds (by positivity))
    have hmem : ∀ᶠ v in 𝓝[S] (0 : V), v ∈ S := self_mem_nhdsWithin
    obtain ⟨v, hvS, hvsmall, hv⟩ :=
      (hmem.and
        ((hnorm.eventually (gt_mem_nhds
          (show (0 : ℝ) < (1 / 2 : ℝ) ^ l by positivity))).and hall)).exists
    exact ⟨v, hvS, hvsmall, fun k hk => hv k (Finset.mem_range.mpr (by omega))⟩
  choose y hyS hysmall hy using hex
  refine ⟨y, hyS, ?_, hy⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun l => norm_nonneg _) (fun l => (hysmall l).le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- A bounded family with local integral Lipschitz estimates has a single
measurable trace on a countable exhaustion. -/
theorem measurable_trace_of_local_integral_lipschitz
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    (μ : Measure X) (W : Set X) (hW : MeasurableSet W)
    (Q : ℕ → Set X) (hQm : ∀ k, MeasurableSet (Q k))
    (hQfin : ∀ k, μ (Q k) < ∞) (hQW : ∀ k, Q k ⊆ W)
    (hcover : ∀ x ∈ W, ∃ k, x ∈ Q k)
    (S : Set V) (hS : (0 : V) ∈ closure S)
    (F : V → X → ℝ) (hFm : ∀ η, Measurable (F η))
    (B d : ℝ) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hFb : ∀ η x, |F η x| ≤ B)
    (r M : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hM : ∀ k, 0 ≤ M k)
    (hcap : ∀ k η, η ∈ S → ‖η‖ < r k →
      ∀ x ∈ Q k, 0 ≤ F η x ∧ F η x ≤ d)
    (hlip : ∀ k η θ, η ∈ S → θ ∈ S → ‖η‖ < r k → ‖θ‖ < r k →
      (∫ x in Q k, |F η x - F θ x| ∂μ) ≤ M k * ‖η - θ‖) :
    ∃ A : X → ℝ, Measurable A ∧ (∀ x, 0 ≤ A x ∧ A x ≤ d) ∧
      ∀ k η, η ∈ S → ‖η‖ < r k →
        (∫ x in Q k, |F η x - A x| ∂μ) ≤ M k * ‖η‖ := by
  classical
  obtain ⟨y, hyS, hyzero, hy⟩ := exists_fast_offsets hS r M hr
  have hynorm : Tendsto (fun l => ‖y l‖) atTop (𝓝 (0 : ℝ)) := by
    simpa using hyzero.norm
  have hFint (k : ℕ) (η : V) : Integrable (F η) (μ.restrict (Q k)) := by
    haveI : IsFiniteMeasure (μ.restrict (Q k)) := ⟨by simpa using hQfin k⟩
    apply (integrable_const B).mono' (hFm η).aestronglyMeasurable
    exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hFb η x
  have hsum (k : ℕ) : Summable
      (fun l => ∫ x in Q k, |F (y (l + 1)) x - F (y l) x| ∂μ) := by
    rw [← summable_nat_add_iff k]
    have hgeo : Summable (fun l : ℕ => (1 / 2 : ℝ) ^ l) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hgeo' : Summable (fun l : ℕ =>
        (1 / 2 : ℝ) ^ (l + k) + (1 / 2 : ℝ) ^ (l + k + 1)) := by
      exact (hgeo.comp_injective (fun a b hab => Nat.add_right_cancel hab)).add
        (hgeo.comp_injective (fun a b hab => by omega))
    apply Summable.of_nonneg_of_le (fun l => integral_nonneg (fun x => abs_nonneg _))
      (fun l => ?_) hgeo'
    have h1 := hy (l + k) k (by omega)
    have h2 := hy (l + k + 1) k (by omega)
    calc
      _ ≤ M k * ‖y (l + k + 1) - y (l + k)‖ :=
        hlip k _ _ (hyS _) (hyS _) h2.1 h1.1
      _ ≤ M k * (‖y (l + k + 1)‖ + ‖y (l + k)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hM k)
      _ ≤ (1 / 2 : ℝ) ^ (l + k) + (1 / 2 : ℝ) ^ (l + k + 1) := by
        nlinarith [h1.2, h2.2]
  have hcauchy (k : ℕ) : ∀ᵐ x ∂μ.restrict (Q k), CauchySeq (fun l => F (y l) x) :=
    ae_cauchySeq_of_summable_integral_dist
      (fun l => (hFint k _).sub (hFint k _)) (hsum k)
  have hconv : ∀ᵐ x ∂μ.restrict W,
      ∃ a : ℝ, Tendsto (fun l => F (y l) x) atTop (𝓝 a) := by
    have hall : ∀ᵐ x ∂μ, ∀ k, x ∈ Q k → CauchySeq (fun l => F (y l) x) := by
      apply ae_all_iff.mpr
      intro k
      exact (ae_restrict_iff' (hQm k)).mp (hcauchy k)
    rw [ae_restrict_iff' hW]
    filter_upwards [hall] with x hx hxW
    obtain ⟨k, hk⟩ := hcover x hxW
    exact cauchySeq_tendsto_of_complete (hx k hk)
  obtain ⟨g, hgm, hgconv⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun l => (hFm (y l)).aestronglyMeasurable (μ := μ.restrict W)) hconv
  let A : X → ℝ := fun x => min d (max 0 (g x))
  have hAm : Measurable A := measurable_const.min (measurable_const.max hgm.measurable)
  have hAb (x : X) : 0 ≤ A x ∧ A x ≤ d :=
    ⟨le_min hd (le_max_left _ _), min_le_left _ _⟩
  have hAc : ∀ᵐ x ∂μ.restrict W,
      Tendsto (fun l => F (y l) x) atTop (𝓝 (A x)) := by
    rw [ae_restrict_iff' hW] at hgconv ⊢
    filter_upwards [hgconv] with x hx hxW
    obtain ⟨k, hk⟩ := hcover x hxW
    have hev : ∀ᶠ l in atTop, 0 ≤ F (y l) x ∧ F (y l) x ≤ d := by
      have hsmall : ∀ᶠ l in atTop, ‖y l‖ < r k := by
        exact hynorm.eventually (gt_mem_nhds (hr k))
      filter_upwards [hsmall] with l hl
      exact hcap k _ (hyS l) hl x hk
    have h0g : 0 ≤ g x := ge_of_tendsto (hx hxW) (hev.mono fun l hl => hl.1)
    have hgd : g x ≤ d := le_of_tendsto (hx hxW) (hev.mono fun l hl => hl.2)
    simpa [A, max_eq_right h0g, min_eq_right hgd] using hx hxW
  refine ⟨A, hAm, hAb, ?_⟩
  intro k η hη hηsmall
  haveI : IsFiniteMeasure (μ.restrict (Q k)) := ⟨by simpa using hQfin k⟩
  have hpoint : ∀ᵐ x ∂μ.restrict (Q k),
      Tendsto (fun l => F (y l) x) atTop (𝓝 (A x)) :=
    ae_restrict_of_ae_restrict_of_subset (hQW k) hAc
  have hleft : Tendsto (fun l => ∫ x in Q k, |F η x - F (y l) x| ∂μ)
      atTop (𝓝 (∫ x in Q k, |F η x - A x| ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 2 * B)
      (fun l => ((hFm η).sub (hFm (y l))).abs.aestronglyMeasurable)
      (integrable_const _)
    · intro l
      exact Eventually.of_forall fun x => by
        change ‖|F η x - F (y l) x|‖ ≤ 2 * B
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [hFb η x, hFb (y l) x])
    · filter_upwards [hpoint] with x hx
      exact (tendsto_const_nhds.sub hx).abs
  have hright : Tendsto (fun l => M k * ‖η - y l‖) atTop (𝓝 (M k * ‖η‖)) := by
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub hyzero).norm
  apply le_of_tendsto_of_tendsto hleft hright
  have hsmall : ∀ᶠ l in atTop, ‖y l‖ < r k := by
    exact hynorm.eventually (gt_mem_nhds (hr k))
  filter_upwards [hsmall] with l hl
  exact hlip k _ _ hη (hyS l) hηsmall hl

end Submission.Obl.br3_essential_gradient_offset_trace
