/-
# Original class entropy for rectangle chart profiles

Adapted from: here:o151

Own x0819 proofs from OriginalChartEntropy.lean (06b847b4), plus the
finite original-cell intersection below. This standalone package imports
ONLY accepted library modules, and no obligation module. Deterministic
label cancellations are written directly using the accepted generic
entropy_eq_of_maps identity.

A full actual window chain is charged against the ORIGINAL coarse
log-ratio class, with its actual line ambiguities explicit. The resulting
robust entropy excludes heavy ORIGINAL conditional chart atoms even when
individual parent masses are arbitrarily small. Finite intersections keep
the original parent denominator; later parent restoration is an explicit
separate step. The geometric gLab and rectangle instantiations are in the
owned o151 modules and are not imported into this general package.
-/
import Submission.Lib.BR3ChartChain

set_option autoImplicit false

namespace Submission.Lib.BR3RectangleProfiles.OriginalChartEntropy

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ChartChain
open scoped Classical

/- Own assembly by x0819. Both nontrivial probability inputs are IMPORTED
from accepted BR3ChartChain: the whole-chain transfer and the original-ratio
information bound. The coarse information is not replaced by its lower
R rate, and the reference law in the ratio never changes. -/

/-- A pointwise ORIGINAL coarse-information class pays its actual upper
cost once in a whole chart chain, on any dominated later law. -/
theorem chart_entropy_ge_of_original_ratio
    {Ω A G Z W : Type*} [Fintype Ω] [Fintype A] [Fintype G] [Fintype Z] [Fintype W]
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace G]
    [MeasurableSpace Z] [MeasurableSpace W]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass A]
    [MeasurableSingletonClass G] [MeasurableSingletonClass Z] [MeasurableSingletonClass W]
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * p ω)
    (pt : ℕ → Ω → A) (g : Ω → G) (z : Ω → Z) (w : ℕ → Ω → W)
    (J : ℕ) (decode : ℕ → A → A)
    (hdecode : ∀ i < J, ∀ ω, decode i (pt (i + 1) ω) = pt i ω)
    (root : A → A) (hroot : ∀ ω, pt 0 ω = root (pt J ω))
    (parent : G → A) (hparent : ∀ ω, pt 0 ω = parent (g ω))
    (L C : ℕ → ℝ) (I : ℝ)
    (hL : ∀ i < J, L i ≤ information (tableMeasure q) (w i) (pt (i + 1)) (pt i))
    (hC : ∀ i < J, conditional (tableMeasure q) (w i)
      (fun ω => (g ω, z ω, pt i ω)) ≤ C i)
    (hI : ∀ ω, 0 < q ω → originalObservationLogRatio p g (pt J) (pt 0) ω ≤ I) :
    (∑ i ∈ range J, L i) - I - Real.log K - (∑ i ∈ range J, C i) ≤
      conditional (tableMeasure q) z g := by
  haveI := tableMeasure_probability q hq hq1
  have hchain := chart_chain_entropy_transfer (tableMeasure q) pt g z w
    (fun _ => Measurable.of_discrete) Measurable.of_discrete Measurable.of_discrete
    (fun _ => Measurable.of_discrete) J decode hdecode
  have hzero : conditional (tableMeasure q) (pt 0) (fun ω => (g ω, z ω)) = 0 := by
    unfold conditional
    rw [entropy_swap (tableMeasure q)
      (Measurable.of_discrete : Measurable (pt 0))
      (Measurable.of_discrete : Measurable (fun ω => (g ω, z ω)))]
    have hh := entropy_eq_of_maps (tableMeasure q)
      (Measurable.of_discrete : Measurable (fun ω => ((g ω, z ω), pt 0 ω)))
      (Measurable.of_discrete : Measurable (fun ω => (g ω, z ω)))
      Prod.fst (fun v : G × Z => (v, parent v.1))
      (fun _ => rfl) (fun ω => Prod.ext rfl (hparent ω).symm)
    rw [hh]
    exact sub_self _
  have hparentpair : entropy (tableMeasure q) (fun ω => (g ω, pt 0 ω)) =
      entropy (tableMeasure q) g := by
    exact entropy_eq_of_maps (tableMeasure q)
      (Measurable.of_discrete : Measurable (fun ω => (g ω, pt 0 ω)))
      (Measurable.of_discrete : Measurable g)
      Prod.fst (fun v : G => (v, parent v))
      (fun _ => rfl) (fun ω => Prod.ext rfl (hparent ω).symm)
  have hrootpair : entropy (tableMeasure q) (fun ω => (pt J ω, pt 0 ω)) =
      entropy (tableMeasure q) (pt J) := by
    exact entropy_eq_of_maps (tableMeasure q)
      (Measurable.of_discrete : Measurable (fun ω => (pt J ω, pt 0 ω)))
      (Measurable.of_discrete : Measurable (pt J))
      Prod.fst (fun v : A => (v, root v))
      (fun _ => rfl) (fun ω => Prod.ext rfl (hroot ω).symm)
  have htriple : entropy (tableMeasure q) (fun ω => (g ω, pt J ω, pt 0 ω)) =
      entropy (tableMeasure q) (fun ω => (g ω, pt J ω)) := by
    exact entropy_eq_of_maps (tableMeasure q)
      (Measurable.of_discrete : Measurable (fun ω => (g ω, pt J ω, pt 0 ω)))
      (Measurable.of_discrete : Measurable (fun ω => (g ω, pt J ω)))
      (fun v : G × A × A => (v.1, v.2.1))
      (fun v : G × A => (v.1, v.2, root v.2))
      (fun _ => rfl) (fun ω => Prod.ext rfl (Prod.ext rfl (hroot ω).symm))
  have hcond : information (tableMeasure q) g (pt J) (pt 0) =
      mutualInformation (tableMeasure q) g (pt J) - entropy (tableMeasure q) (pt 0) := by
    unfold information mutualInformation
    rw [hparentpair, hrootpair, htriple]
    ring
  have hratio : (∑ ω, q ω * originalObservationLogRatio p g (pt J) (pt 0) ω) ≤ I := by
    calc
      _ ≤ ∑ ω, q ω * I := by
        apply sum_le_sum
        intro ω _
        by_cases hz : q ω = 0
        · simp only [hz, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left
            (hI ω (lt_of_le_of_ne (hq ω) (Ne.symm hz))) (hq ω)
      _ = I := by rw [← sum_mul, hq1, one_mul]
  have hupper := conditional_information_le_original_ratio_add_log_density
    p q hp hq hp1 hq1 hK hdom g (pt J) (pt 0)
  have hLs := sum_le_sum (s := range J) (fun i hi => hL i (mem_range.mp hi))
  have hCs := sum_le_sum (s := range J) (fun i hi => hC i (mem_range.mp hi))
  rw [hzero] at hchain
  linarith only [hchain, hcond, hupper, hratio, hLs, hCs]

/-- A robust whole-chain bound excludes heavy conditional chart atoms
in the ORIGINAL class measure `r`. The class can have arbitrarily small
individual parent masses; only its globally heavy event is normalized. -/
theorem heavy_class_mass_lt_of_original_ratio
    {Ω A G Z W : Type*} [Fintype Ω] [Fintype A] [Fintype G] [Fintype Z] [Fintype W]
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace G]
    [MeasurableSpace Z] [MeasurableSpace W]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass A]
    [MeasurableSingletonClass G] [MeasurableSingletonClass Z] [MeasurableSingletonClass W]
    (p r : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hr : ∀ ω, 0 ≤ r ω)
    (hp1 : ∑ ω, p ω = 1) (hrp : ∀ ω, r ω ≤ p ω)
    (pt : ℕ → Ω → A) (g : Ω → G) (z : Ω → Z) (w : ℕ → Ω → W)
    (J : ℕ) (decode : ℕ → A → A)
    (hdecode : ∀ i < J, ∀ ω, decode i (pt (i + 1) ω) = pt i ω)
    (root : A → A) (hroot : ∀ ω, pt 0 ω = root (pt J ω))
    (parent : G → A) (hparent : ∀ ω, pt 0 ω = parent (g ω))
    (L C : ℕ → ℝ) (I : ℝ) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hL : ∀ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) → (∑ ω, q ω) = 1 →
      (∀ ω, q ω ≤ (1 / τ) * r ω) →
      ∀ i < J, L i ≤ information (tableMeasure q) (w i) (pt (i + 1)) (pt i))
    (hC : ∀ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) → (∑ ω, q ω) = 1 →
      (∀ ω, q ω ≤ (1 / τ) * r ω) →
      ∀ i < J, conditional (tableMeasure q) (w i)
        (fun ω => (g ω, z ω, pt i ω)) ≤ C i)
    (hI : ∀ ω, 0 < r ω → originalObservationLogRatio p g (pt J) (pt 0) ω ≤ I)
    (hgap : -Real.log δ < (∑ i ∈ range J, L i) - I - Real.log (1 / τ) -
      (∑ i ∈ range J, C i)) :
    (∑ ω, if δ * fiberMass r g (g ω) ≤
      fiberMass r (fun v => (z v, g v)) (z ω, g ω) then r ω else 0) < τ := by
  have hrobust : ∀ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) → (∑ ω, q ω) = 1 →
      (∀ ω, q ω ≤ (1 / τ) * r ω) →
      (∑ i ∈ range J, L i) - I - Real.log (1 / τ) - (∑ i ∈ range J, C i) ≤
        conditional (tableMeasure q) z g := by
    intro q hq hq1 hdom
    have hdomp : ∀ ω, q ω ≤ (1 / τ) * p ω := fun ω =>
      (hdom ω).trans (mul_le_mul_of_nonneg_left (hrp ω) (one_div_pos.mpr hτ).le)
    apply chart_entropy_ge_of_original_ratio p q hp hq hp1 hq1 (one_div_pos.mpr hτ) hdomp
      pt g z w J decode hdecode root hroot parent hparent L C I
      (hL q hq hq1 hdom) (hC q hq hq1 hdom)
    intro ω hω
    apply hI ω
    have hpos := (hω.trans_le (hdom ω))
    exact (mul_pos_iff_of_pos_left (one_div_pos.mpr hτ)).mp hpos
  have hheavy := OriginalAtoms.heavy_mass_lt_of_robust_conditional_entropy r hr z g hτ hδ hgap hrobust
  simpa only [fiberMass, Submission.Lib.BR3Transport.fiberMass, Prod.mk.injEq] using hheavy

end Submission.Lib.BR3RectangleProfiles.OriginalChartEntropy

namespace Submission.Lib.BR3RectangleProfiles.OriginalCells

open Finset
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

/-- Intersect finitely many ORIGINAL conditional cell bounds on one old
atom set. No new parent marginal is substituted for the original one. -/
theorem exists_retained_original_cell_bounds
    {Ω G Z A : Type*} [Fintype Ω]
    (r : Ω → ℝ) (hr : ∀ ω, 0 ≤ r ω) (g : Ω → G) (z : A → Ω → Z)
    (B : Finset A) (δ τ : A → ℝ) (hδ : ∀ i ∈ B, 0 ≤ δ i)
    (hbad : ∀ i ∈ B,
      (∑ ω, if δ i * fiberMass r g (g ω) ≤
        fiberMass r (fun v => (z i v, g v)) (z i ω, g ω) then r ω else 0) ≤ τ i) :
    ∃ S : Finset Ω,
      (∑ ω, r ω) - (∑ i ∈ B, τ i) ≤ ∑ ω ∈ S, r ω ∧
      ∀ i ∈ B, ∀ b : G, ∀ v : Z,
        (∑ ω ∈ (S.filter (fun ω => g ω = b)).filter (fun ω => z i ω = v), r ω) ≤
          δ i * fiberMass r g b := by
  let bad (i : A) (ω : Ω) : Prop := δ i * fiberMass r g (g ω) ≤
    fiberMass r (fun v => (z i v, g v)) (z i ω, g ω)
  let good (ω : Ω) : Prop := ∀ i ∈ B, ¬ bad i ω
  let S : Finset Ω := univ.filter good
  have hpoint (ω : Ω) : r ω - (∑ i ∈ B, if bad i ω then r ω else 0) ≤
      if good ω then r ω else 0 := by
    by_cases hg : good ω
    · have hsum : (∑ i ∈ B, if bad i ω then r ω else 0) = 0 :=
        sum_eq_zero (fun i hi => if_neg (hg i hi))
      simp only [hsum, hg, ite_true, sub_zero, le_refl]
    · have hex : ∃ i ∈ B, bad i ω := by
        by_contra hn
        apply hg
        intro i hi hbi
        exact hn ⟨i, hi, hbi⟩
      obtain ⟨i, hi, hbi⟩ := hex
      have hs := single_le_sum (s := B) (f := fun j => if bad j ω then r ω else 0)
        (fun j _ => by split_ifs; exact hr ω; exact le_rfl) hi
      rw [if_pos hbi] at hs
      rw [if_neg hg]
      linarith only [hs]
  have hmass : (∑ ω, r ω) - (∑ i ∈ B, τ i) ≤ ∑ ω ∈ S, r ω := by
    have hs := sum_le_sum (s := (univ : Finset Ω)) (fun ω _ => hpoint ω)
    rw [sum_sub_distrib, sum_comm] at hs
    have hb : (∑ i ∈ B, ∑ ω, if bad i ω then r ω else 0) ≤ ∑ i ∈ B, τ i :=
      sum_le_sum (fun i hi => hbad i hi)
    have heq : (∑ ω, if good ω then r ω else 0) = ∑ ω ∈ S, r ω := by
      simp only [S, sum_filter]
    rw [heq] at hs
    linarith only [hs, hb]
  refine ⟨S, hmass, ?_⟩
  intro i hi b v
  by_cases hex : ∃ ω ∈ S, g ω = b ∧ z i ω = v
  · obtain ⟨ω, hω, hgb, hzv⟩ := hex
    have hgood : good ω := (mem_filter.mp hω).2
    have hbound : fiberMass r (fun x => (z i x, g x)) (v, b) ≤ δ i * fiberMass r g b := by
      have hh := le_of_lt (lt_of_not_ge (hgood i hi))
      simpa only [bad, hgb, hzv] using hh
    have hsub : (S.filter (fun x => g x = b)).filter (fun x => z i x = v) ⊆
        ((univ : Finset Ω).filter (fun x => g x = b)).filter (fun x => z i x = v) := by
      exact filter_subset_filter _ (filter_subset_filter _ (subset_univ S))
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hr x)).trans
    simpa only [sum_filter, mem_filter, mem_univ, true_and, fiberMass,
      Prod.mk.injEq, and_comm, ite_and] using hbound
  · have hempty : (S.filter (fun ω => g ω = b)).filter (fun ω => z i ω = v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      obtain ⟨⟨hωS, hωg⟩, hωz⟩ := mem_filter.mp hω |>.imp_left (fun h => mem_filter.mp h)
      exact hex ⟨ω, hωS, hωg, hωz⟩
    rw [hempty, sum_empty]
    have htotal : 0 ≤ fiberMass r g b := by
      unfold fiberMass
      exact sum_nonneg (fun ω _ => by split_ifs; exact hr ω; exact le_rfl)
    exact mul_nonneg (hδ i hi) htotal

end Submission.Lib.BR3RectangleProfiles.OriginalCells
