/-
# Whole-chain chart entropy and original conditional atoms

Adapted from: here:o088

Own code by x0331, from ChartChainEntropy.lean, OriginalRatioInformation.lean
and RobustObservationAtoms.lean on o088. The original-ratio upper bound was
also observed mathematically by x0826 on o209 at 00:17Z; no code from that
obligation is used here.

The full-chain inequality pays ONE spatial-parent ambiguity and one bounded
window-line ambiguity per subwindow, all under the SAME law. In the actual
tube chart, each subwindow terminal mesh is at least the chart transverse
resolution, so the same source strip bounds every line ambiguity. Thus the
inherited chart profile can use a FULL ordinary chain, not only one R-window.
The robust entropy lemma below excludes heavy ORIGINAL conditional atoms
without conditioning on a possibly tiny individual parent.
-/
import Submission.Lib.BR3RobustInformation
import Submission.Lib.BR3SampleSelection

set_option autoImplicit false

namespace Submission.Lib.BR3ChartChain

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3RobustInformation

/-- A FULL ordinary window chain transfers to one chart-point observation.
Only the first spatial-parent ambiguity is paid. Each line ambiguity is
conditioned on its own actual spatial parent, on the same probability law.
No total-window line tag or uniform row law is needed. -/
theorem chart_chain_entropy_transfer
    {Ω A G Z W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace Z] [MeasurableSpace W]
    [Fintype A] [Fintype G] [Fintype Z] [Fintype W]
    [MeasurableSingletonClass A] [MeasurableSingletonClass G]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass W]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pt : ℕ → Ω → A) (g : Ω → G) (z : Ω → Z) (w : ℕ → Ω → W)
    (hpt : ∀ i, Measurable (pt i)) (hg : Measurable g) (hz : Measurable z)
    (hw : ∀ i, Measurable (w i)) (J : ℕ)
    (decode : ℕ → A → A)
    (hdecode : ∀ i < J, ∀ ω, decode i (pt (i + 1) ω) = pt i ω) :
    entropy μ (pt 0) +
        (∑ i ∈ Finset.range J, information μ (w i) (pt (i + 1)) (pt i)) ≤
      conditional μ z g + mutualInformation μ g (pt J) +
        conditional μ (pt 0) (fun ω => (g ω, z ω)) +
        ∑ i ∈ Finset.range J, conditional μ (w i) (fun ω => (g ω, z ω, pt i ω)) := by
  let d := fun ω => (g ω, z ω)
  have hd : Measurable d := hg.prodMk hz
  have hstep (i : ℕ) (hi : i < J) :
      information μ d (pt (i + 1)) (pt i) =
        conditional μ d (pt i) - conditional μ d (pt (i + 1)) := by
    rw [information_eq_conditional]
    have hpair := conditional_comp_injective μ hd (hpt (i + 1))
      (fun v : A => (v, decode i v)) (by
        intro v v' h
        exact congrArg Prod.fst h)
    have heq : (fun ω => (pt (i + 1) ω, pt i ω)) =
        (fun v : A => (v, decode i v)) ∘ pt (i + 1) := by
      funext ω
      exact Prod.ext rfl (hdecode i hi ω).symm
    rw [heq, hpair]
  have htel : ∀ K, K ≤ J →
      (∑ i ∈ Finset.range K, information μ d (pt (i + 1)) (pt i)) =
        conditional μ d (pt 0) - conditional μ d (pt K) := by
    intro K hK
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih (by omega), hstep K (by omega)]
      ring
  have hcost (i : ℕ) :
      conditional μ (w i) (fun ω => (d ω, pt i ω)) =
        conditional μ (w i) (fun ω => (g ω, z ω, pt i ω)) := by
    have hh := conditional_comp_injective μ (hw i) (hd.prodMk (hpt i))
      (Equiv.prodAssoc G Z A) (Equiv.prodAssoc G Z A).injective
    simpa only [Function.comp_def, Equiv.prodAssoc_apply, d] using hh.symm
  have hcompare :
      (∑ i ∈ Finset.range J, information μ (w i) (pt (i + 1)) (pt i)) ≤
        (∑ i ∈ Finset.range J, information μ d (pt (i + 1)) (pt i)) +
          ∑ i ∈ Finset.range J, conditional μ (w i) (fun ω => (g ω, z ω, pt i ω)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hh := information_comparison μ (hpt (i + 1)) (hw i) hd (hpt i)
    rw [information_symm μ (hpt (i + 1)) (hw i) (hpt i),
      information_symm μ (hpt (i + 1)) hd (hpt i), hcost i] at hh
    linarith only [hh]
  rw [htel J le_rfl] at hcompare
  have hdrop := entropy_comp_le μ (hd.prodMk (hpt J))
    (fun v : (G × Z) × A => (v.1.1, v.2))
  change entropy μ (fun ω => (g ω, pt J ω)) ≤
    entropy μ (fun ω => (d ω, pt J ω)) at hdrop
  have hswap := entropy_swap μ (hpt 0) hd
  have hzg := entropy_swap μ hz hg
  unfold conditional at hcompare ⊢
  unfold mutualInformation
  dsimp only [d] at hcompare hdrop hswap
  linarith only [hcompare, hdrop, hswap, hzg]


/-- The conditional likelihood ratio of the ORIGINAL observations. Logs at
zero are harmless: every comparison uses only positive later-law atoms. -/
noncomputable def originalObservationLogRatio
    {Ω X Y C : Type*} [Fintype Ω] [DecidableEq X] [DecidableEq Y] [DecidableEq C]
    (p : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (c : Ω → C) (ω : Ω) : ℝ :=
  Real.log (fiberMass p (fun v => (x v, y v, c v)) (x ω, y ω, c ω)) +
    Real.log (fiberMass p c (c ω)) -
    Real.log (fiberMass p (fun v => (x v, c v)) (x ω, c ω)) -
    Real.log (fiberMass p (fun v => (y v, c v)) (y ω, c ω))

/-- The logarithmic ratio is integrated against the later law, while ALL
four reference marginals stay original. The mathematical observation was
also reported by x0826 on o209 at 00:17Z; this proof uses the accepted
original-product identity and relative-entropy data processing. -/
theorem conditional_information_le_original_ratio_add_log_density
    {Ω X Y C : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype C]
    [DecidableEq X] [DecidableEq Y] [DecidableEq C]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass C]
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpProb : ∑ ω, p ω = 1) (hqProb : ∑ ω, q ω = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * p ω)
    (x : Ω → X) (y : Ω → Y) (c : Ω → C) :
    information (tableMeasure q) x y c ≤
      (∑ ω, q ω * originalObservationLogRatio p x y c ω) + Real.log K := by
  have hs : ∀ ω, 0 < q ω → 0 < p ω := by
    intro ω hω
    nlinarith only [hdom ω, hω, hK]
  have hid := original_conditional_product_relative_entropy_identity p q hp hq hqProb hs x y c
  have hy := relativeEntropy_nonneg (fiberMass p (fun ω => (y ω, c ω)))
    (fiberMass q (fun ω => (y ω, c ω)))
    (fiberMass_nonneg p hp _) (fiberMass_nonneg q hq _)
    (by rw [fiberMass_sum, hpProb]) (by rw [fiberMass_sum, hqProb])
    (fiberMass_support p q hp hq hs _)
  have hc := relativeEntropy_data_processing (fiberMass p (fun ω => (x ω, c ω)))
    (fiberMass q (fun ω => (x ω, c ω)))
    (fiberMass_nonneg p hp _) (fiberMass_nonneg q hq _)
    (fiberMass_support p q hp hq hs _) Prod.snd
  have hpc : fiberMass (fiberMass p (fun ω => (x ω, c ω))) Prod.snd = fiberMass p c := by
    funext z
    exact fiberMass_comp p (fun ω => (x ω, c ω)) Prod.snd z
  have hqc : fiberMass (fiberMass q (fun ω => (x ω, c ω))) Prod.snd = fiberMass q c := by
    funext z
    exact fiberMass_comp q (fun ω => (x ω, c ω)) Prod.snd z
  rw [hpc, hqc] at hc
  have hproduct : information (tableMeasure q) x y c ≤
      relativeEntropy (conditionalProductReference p x y c)
        (fiberMass q (fun ω => (x ω, y ω, c ω))) := by
    linarith only [hid, hy, hc]
  have hsplit : relativeEntropy (conditionalProductReference p x y c)
      (fiberMass q (fun ω => (x ω, y ω, c ω))) =
      (∑ ω, q ω * originalObservationLogRatio p x y c ω) +
        relativeEntropy (fiberMass p (fun ω => (x ω, y ω, c ω)))
          (fiberMass q (fun ω => (x ω, y ω, c ω))) := by
    unfold relativeEntropy
    rw [fiber_sum_mul, fiber_sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hz : q ω = 0
    · simp only [hz, zero_mul, add_zero]
    have hpω := hs ω (lt_of_le_of_ne (hq ω) (Ne.symm hz))
    have hx := fiber_mass_pos p hp (fun v => (x v, c v)) ω hpω
    have hy := fiber_mass_pos p hp (fun v => (y v, c v)) ω hpω
    have hc := fiber_mass_pos p hp c ω hpω
    unfold conditionalProductReference originalObservationLogRatio
    rw [Real.log_div (mul_pos hx hy).ne' hc.ne', Real.log_mul hx.ne' hy.ne']
    ring
  have hKL := (relativeEntropy_data_processing p q hp hq hs
    (fun ω => (x ω, y ω, c ω))).trans
      (relativeEntropy_le_log_of_domination p q hp hq hqProb hK hdom)
  rw [hsplit] at hproduct
  linarith only [hproduct, hKL]


namespace OriginalAtoms

private theorem sum_pair_fibre_left
    {Ω X Y : Type*} [Fintype Ω] [DecidableEq X] [DecidableEq Y]
    (p : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (k : Y) :
    (∑ v ∈ Finset.univ.image x, Submission.Lib.BR3Transport.fiberMass p (fun ω => (x ω, y ω)) (v, k)) =
      Submission.Lib.BR3Transport.fiberMass p y k := by
  unfold Submission.Lib.BR3Transport.fiberMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  have hx : x ω ∈ Finset.univ.image x := Finset.mem_image_of_mem x (Finset.mem_univ ω)
  by_cases hy : y ω = k <;> simp [Prod.mk.injEq, hy, hx]

/-- Robust conditional entropy excludes heavy ORIGINAL conditional atoms.
The parent mass can be arbitrarily small; only the global heavy event is
conditioned on in the proof. The original weights need not sum to one. -/
theorem heavy_mass_lt_of_robust_conditional_entropy
    {Ω X Y : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [DecidableEq X] [DecidableEq Y]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (x : Ω → X) (y : Ω → Y)
    {τ δ A : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hgap : -Real.log δ < A)
    (hrobust : ∀ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) →
      (∑ ω, q ω) = 1 → (∀ ω, q ω ≤ (1 / τ) * p ω) →
        A ≤ conditional (tableMeasure q) x y) :
    (∑ ω, if δ * Submission.Lib.BR3Transport.fiberMass p y (y ω) ≤
      Submission.Lib.BR3Transport.fiberMass p (fun ω => (x ω, y ω)) (x ω, y ω) then p ω else 0) < τ := by
  classical
  let heavy := fun ω => δ * Submission.Lib.BR3Transport.fiberMass p y (y ω) ≤
    Submission.Lib.BR3Transport.fiberMass p (fun ω => (x ω, y ω)) (x ω, y ω)
  let M := ∑ ω, if heavy ω then p ω else 0
  by_contra hnot
  have hτM : τ ≤ M := le_of_not_gt hnot
  have hM : 0 < M := hτ.trans_le hτM
  let q := fun ω => (if heavy ω then p ω else 0) / M
  have hq : ∀ ω, 0 ≤ q ω := by
    intro ω
    apply div_nonneg _ hM.le
    split_ifs
    · exact hp ω
    · exact le_rfl
  have hqprob : (∑ ω, q ω) = 1 := by
    dsimp only [q]
    rw [← Finset.sum_div]
    exact div_self hM.ne'
  have hdom : ∀ ω, q ω ≤ (1 / τ) * p ω := by
    intro ω
    calc
      q ω ≤ p ω / M := by
        apply div_le_div_of_nonneg_right _ hM.le
        split_ifs
        · exact le_rfl
        · exact hp ω
      _ ≤ p ω / τ := div_le_div_of_nonneg_left (hp ω) hτ hτM
      _ = _ := by ring
  have hqpos (ω : Ω) (hω : 0 < q ω) : heavy ω ∧ 0 < p ω := by
    by_cases hh : heavy ω
    · exact ⟨hh, by simpa only [q, hh, ite_true, div_pos_iff_of_pos_right hM] using hω⟩
    · simp only [q, hh, ite_false, zero_div] at hω
      exact False.elim (lt_irrefl _ hω)
  have hcond := Submission.Lib.BR3SampleSelection.conditional_le_log_support
    q hq hqprob x y (one_div_pos.mpr hδ) (by
      intro k
      let S := Finset.univ.filter (fun v => 0 < q v ∧ y v = k)
      let U := S.image x
      by_cases hU : U.Nonempty
      · obtain ⟨v, hv⟩ := hU
        obtain ⟨ω, hω, _⟩ := Finset.mem_image.mp hv
        obtain ⟨hωpos, hωk⟩ := (Finset.mem_filter.mp hω).2
        have hF : 0 < Submission.Lib.BR3Transport.fiberMass p y k := by
          rw [← hωk]
          exact (hqpos ω hωpos).2.trans_le
            (Submission.Lib.BR3Transport.le_fiberMass p y hp ω)
        have hsub : U ⊆ Finset.univ.image x :=
          Finset.image_subset_image (Finset.filter_subset _ _)
        have hsmall : (∑ v ∈ U, Submission.Lib.BR3Transport.fiberMass p (fun z => (x z, y z)) (v, k)) ≤
            Submission.Lib.BR3Transport.fiberMass p y k := by
          calc
            _ ≤ ∑ v ∈ Finset.univ.image x,
                Submission.Lib.BR3Transport.fiberMass p (fun z => (x z, y z)) (v, k) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ =>
                Submission.Lib.BR3Transport.fiberMass_nonneg p _ hp _)
            _ = _ := sum_pair_fibre_left p x y k
        have hlarge : (U.card : ℝ) * (δ * Submission.Lib.BR3Transport.fiberMass p y k) ≤
            ∑ v ∈ U, Submission.Lib.BR3Transport.fiberMass p (fun z => (x z, y z)) (v, k) := by
          calc
            _ = ∑ _v ∈ U, δ * Submission.Lib.BR3Transport.fiberMass p y k := by simp
            _ ≤ _ := by
              apply Finset.sum_le_sum
              intro v hv
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
              obtain ⟨hzpos, hzk⟩ := (Finset.mem_filter.mp hz).2
              have hh := (hqpos z hzpos).1
              change δ * Submission.Lib.BR3Transport.fiberMass p y (y z) ≤
                Submission.Lib.BR3Transport.fiberMass p (fun z => (x z, y z)) (x z, y z) at hh
              simpa only [hzk] using hh
        have hprod : (U.card : ℝ) * δ ≤ 1 := by
          apply (mul_le_mul_iff_of_pos_right hF).mp
          simpa only [mul_assoc, one_mul] using hlarge.trans hsmall
        exact (le_div_iff₀ hδ).mpr hprod
      · have hzero : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
        change (U.card : ℝ) ≤ 1 / δ
        rw [hzero, Finset.card_empty, Nat.cast_zero]
        exact (one_div_pos.mpr hδ).le)
  rw [one_div, Real.log_inv] at hcond
  have hlower := hrobust q hq hqprob hdom
  linarith only [hlower, hcond, hgap]

end OriginalAtoms

end Submission.Lib.BR3ChartChain
