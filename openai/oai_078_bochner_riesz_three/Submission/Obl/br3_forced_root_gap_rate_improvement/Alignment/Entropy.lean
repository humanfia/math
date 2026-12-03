import Submission.Lib.BR3PacketCut.AlignmentEntropy
import Submission.Lib.BR3PacketAssembly.ResampledInformation
import Submission.Lib.BR3PacketFinite.CoarseLabels

/-!
# Entropy inputs of the alignment lemma from literal counts

The accepted `BR3PacketCut.alignment_gap_of_entropy_bounds` (paper Lemma 11.3, scalar
part) takes four entropy hypotheses.  Here they are derived, on an arbitrary finite table
law, from literal data:

* the atom `T` of each sample, its assigned cap `E = assign T` and its isotropic cell
  `M = cell T`;
* a count of the assigned labels occurring on the support;
* the misaligned-intersection count: for each pair (aperture, assigned cap), the
  number of atoms occurring with it;
* the list of cells occurring with each assigned cap;
* a coarsened aperture label `K`, with the list of its values occurring with each
  aperture, and the number of atoms whose cell occurs with each value of `K`;
* the two entropy lower bounds of the score comparison (paper (11.alignment-biased-entropy)).

The reverse information estimate resamples `K` given the cell (accepted
`resampledTable`), exactly as in the paper.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Alignment

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

section Counting

variable {Ω V W : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

/-- A list of at most `N` values containing the label on the positive support bounds
the conditional entropy by `log N`. -/
theorem conditional_le_log_of_support [Nonempty V] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (X : Ω → V) (Y : Ω → W) (list : W → Finset V) {N : ℕ}
    (hN : 0 < N) (hmem : ∀ ω, 0 < p ω → X ω ∈ list (Y ω))
    (hcard : ∀ y, (list y).card ≤ N) :
    conditional (tableMeasure p) X Y ≤ Real.log N := by
  have := tableMeasure_probability p hp hpsum
  apply conditional_le_log_of_ae_lists _ X Y list hN _ hcard
  filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp] with ω hω
  exact hmem ω hω

/-- The same for an unconditional entropy. -/
theorem entropy_le_log_of_support [Nonempty V] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (X : Ω → V) (s : Finset V) {N : ℕ} (hN : 0 < N)
    (hmem : ∀ ω, 0 < p ω → X ω ∈ s) (hcard : s.card ≤ N) :
    entropy (tableMeasure p) X ≤ Real.log N := by
  have := tableMeasure_probability p hp hpsum
  have h := conditional_le_log_of_support p hp hpsum X (fun _ => ()) (fun _ => s) hN
    hmem (fun _ => hcard)
  have hc : conditional (tableMeasure p) X (fun _ : Ω => ()) = entropy (tableMeasure p) X := by
    have hp := entropy_comp_injective (tableMeasure p) (Measurable.of_discrete : Measurable X)
      (fun x : V => (x, ())) (fun _ _ he => congrArg Prod.fst he)
    unfold conditional
    rw [entropy_const]
    simp only [Function.comp_def] at hp
    rw [hp, sub_zero]
  rw [hc] at h
  exact h

end Counting

section Functions

variable {Ω V W : Type*} [MeasurableSpace Ω]
  [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

/-- A label is a function of the atom: the pair has the entropy of the atom. -/
theorem entropy_pair_comp (μ : Measure Ω) {X : Ω → V} (hX : Measurable X) (f : V → W) :
    entropy μ (fun ω => (X ω, f (X ω))) = entropy μ X := by
  have h := entropy_comp_injective μ hX (fun x : V => (x, f x))
    (fun _ _ he => congrArg Prod.fst he)
  simpa only [Function.comp_def] using h

/-- Conditioning an atom on a function of itself. -/
theorem conditional_self_comp (μ : Measure Ω) {X : Ω → V} (hX : Measurable X) (f : V → W) :
    conditional μ X (fun ω => f (X ω)) = entropy μ X - entropy μ (fun ω => f (X ω)) := by
  unfold conditional
  rw [entropy_pair_comp μ hX f]

end Functions

section Resampling

variable {Ω X Y M K : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
  [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]

/-- Dropping the second conditioning label cannot decrease conditional entropy. -/
theorem conditional_drop_second (μ : Measure Ω) [IsProbabilityMeasure μ] {V W Z : Type*}
    [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {A : Ω → V} {B : Ω → W} {C : Ω → Z}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) :
    conditional μ A (fun ω => (B ω, C ω)) ≤ conditional μ A B := by
  have h := conditional_monotone μ hA hC hB
  have e1 : entropy μ (fun ω => (A ω, B ω, C ω)) = entropy μ (fun ω => (A ω, C ω, B ω)) := by
    have h := entropy_comp_injective μ (hA.prodMk (hC.prodMk hB))
      (fun p : V × Z × W => (p.1, p.2.2, p.2.1)) (by
        intro a b hab
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext hab.1 (Prod.ext hab.2.2 hab.2.1))
    simpa only [Function.comp_def] using h
  have e2 : entropy μ (fun ω => (B ω, C ω)) = entropy μ (fun ω => (C ω, B ω)) :=
    entropy_swap μ hB hC
  unfold conditional at h ⊢
  linarith

/-- **The reverse information estimate** (paper Lemma 11.3): resampling the coarsened
aperture `K` given the isotropic cell bounds the information that the aperture carries
about the atom beyond its cell by the two list costs, minus `H(T | D)`. -/
theorem information_le_of_resampled_coarsening (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (atom : Ω → X) (aperture : Ω → Y) (cell : X → M)
    (coarse : Ω → K) (listK : Y → Finset K) {nK : ℕ} (hnK : 0 < nK)
    (hlistK : ∀ ω, 0 < p ω → coarse ω ∈ listK (aperture ω))
    (hlistKcard : ∀ y, (listK y).card ≤ nK)
    (listU : K → Finset X) {nU : ℕ} (hnU : 0 < nU)
    (hlistU : ∀ ω ω', 0 < p ω → 0 < p ω' → cell (atom ω') = cell (atom ω) →
      atom ω ∈ listU (coarse ω'))
    (hlistUcard : ∀ k, (listU k).card ≤ nU) :
    information (tableMeasure p) atom aperture (fun ω => cell (atom ω)) ≤
      Real.log nU + Real.log nK - conditional (tableMeasure p) atom aperture := by
  classical
  set μ := tableMeasure p with hμ
  have hμprob : IsProbabilityMeasure μ := tableMeasure_probability p hp hpsum
  set Mv : Ω → M := fun ω => cell (atom ω) with hMv
  have mT : Measurable atom := Measurable.of_discrete
  have mD : Measurable aperture := Measurable.of_discrete
  have mM : Measurable Mv := Measurable.of_discrete
  have mK : Measurable coarse := Measurable.of_discrete
  -- (1) the information in entropies
  have e1 : entropy μ (fun ω => (atom ω, Mv ω)) = entropy μ atom :=
    entropy_pair_comp μ mT cell
  have e2 : entropy μ (fun ω => (atom ω, aperture ω, Mv ω)) =
      entropy μ (fun ω => (atom ω, aperture ω)) := by
    have h := entropy_comp_injective μ (mT.prodMk mD)
      (fun q : X × Y => (q.1, q.2, cell q.1)) (by
        intro a b hab
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext hab.1 hab.2.1)
    simpa only [Function.comp_def] using h
  have e3 : entropy μ (fun ω => (aperture ω, Mv ω)) = entropy μ (fun ω => (Mv ω, aperture ω)) :=
    entropy_swap μ mD mM
  have hinfo : information μ atom aperture Mv =
      entropy μ atom - entropy μ Mv + conditional μ Mv aperture -
        conditional μ atom aperture := by
    unfold information conditional
    rw [e1, e2, e3]
    ring
  -- (2) the cell given the aperture, through the coarsening
  have htri := Submission.Lib.BR3PacketFinite.Information.conditional_triangle μ mM mK mD
  have hdrop := conditional_drop_second μ mM mK mD
  have hKD : conditional μ coarse aperture ≤ Real.log nK :=
    conditional_le_log_of_support p hp hpsum coarse aperture listK hnK hlistK hlistKcard
  -- (3) the resampled coarsening
  set q := Submission.Lib.BR3PacketAssembly.resampledTable p Mv coarse with hq
  have hq0 : ∀ z, 0 ≤ q z := Submission.Lib.BR3PacketAssembly.resampledTable_nonneg p hp Mv coarse
  have hqsum : ∑ z, q z = 1 :=
    Submission.Lib.BR3PacketAssembly.resampledTable_sum p hp hpsum Mv coarse
  set ν := tableMeasure q with hν
  have hνprob : IsProbabilityMeasure ν := tableMeasure_probability q hq0 hqsum
  have mT' : Measurable (fun z : Ω × K => atom z.1) := Measurable.of_discrete
  have mM' : Measurable (fun z : Ω × K => Mv z.1) := Measurable.of_discrete
  have mU : Measurable (fun z : Ω × K => z.2) := Measurable.of_discrete
  -- old laws
  have hT' : entropy ν (fun z => atom z.1) = entropy μ atom :=
    Submission.Lib.BR3PacketAssembly.entropy_resampling_old p hp Mv coarse atom
  have hM' : entropy ν (fun z => Mv z.1) = entropy μ Mv :=
    Submission.Lib.BR3PacketAssembly.entropy_resampling_old p hp Mv coarse Mv
  -- joint law of the new label and the cell
  have hjoint := Submission.Lib.BR3PacketAssembly.resampling_joint_map_eq p hp Mv coarse
  have hUM : entropy ν (fun z => (z.2, Mv z.1)) = entropy μ (fun ω => (coarse ω, Mv ω)) := by
    unfold entropy
    rw [hjoint]
  have hU : entropy ν (fun z => z.2) = entropy μ coarse := by
    have h1 : ν.map (fun z : Ω × K => z.2) =
        (ν.map (fun z : Ω × K => (z.2, Mv z.1))).map Prod.fst := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    have h2 : μ.map coarse = (μ.map (fun ω => (coarse ω, Mv ω))).map Prod.fst := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    unfold entropy
    rw [h1, h2, hjoint]
  -- conditional independence of the new label from the atom, given the cell
  have hindep := Submission.Lib.BR3PacketAssembly.resampled_observation_information_zero
    p hp hpsum Mv coarse atom
  have e1' : entropy ν (fun z => (atom z.1, Mv z.1)) = entropy ν (fun z => atom z.1) :=
    entropy_pair_comp ν mT' cell
  have e2' : entropy ν (fun z => (atom z.1, z.2, Mv z.1)) =
      entropy ν (fun z => (atom z.1, z.2)) := by
    have h := entropy_comp_injective ν (mT'.prodMk mU)
      (fun q : X × K => (q.1, q.2, cell q.1)) (by
        intro a b hab
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext hab.1 hab.2.1)
    simpa only [Function.comp_def] using h
  have hindep' : entropy ν (fun z => atom z.1) + entropy ν (fun z => (z.2, Mv z.1)) -
      entropy ν (fun z => Mv z.1) - entropy ν (fun z => (atom z.1, z.2)) = 0 := by
    have h := hindep
    unfold information at h
    rw [e1', e2'] at h
    exact h
  -- the atom given the new label
  have hTU : entropy ν (fun z => (atom z.1, z.2)) - entropy ν (fun z => z.2) ≤ Real.log nU := by
    have h := conditional_le_log_of_support q hq0 hqsum (fun z => atom z.1) (fun z => z.2)
      listU hnU ?_ hlistUcard
    · unfold conditional at h
      exact h
    · intro z hz0
      have hz : 0 < Submission.Lib.BR3PacketAssembly.resampledTable p Mv coarse z := hz0
      unfold Submission.Lib.BR3PacketAssembly.resampledTable at hz
      obtain ⟨ω', hω', hcell, hk⟩ :=
        (Submission.Lib.BR3PacketCredit.resampledLaw_spec p Mv coarse hp).2.2.2.2 z.1 z.2 hz
      have hz1 : 0 < p z.1 := by
        have hrow := (Submission.Lib.BR3PacketCredit.resampledLaw_spec p Mv coarse hp).2.1 z.1
        rw [← hrow]
        exact lt_of_lt_of_le hz (Finset.single_le_sum
          (fun g _ => (Submission.Lib.BR3PacketCredit.resampledLaw_spec p Mv coarse hp).1 z.1 g)
          (Finset.mem_univ z.2))
      rw [← hk]
      exact hlistU z.1 ω' hz1 hω' hcell
  -- assembling the entropies
  have eKM : entropy μ (fun ω => (coarse ω, Mv ω)) = entropy μ (fun ω => (Mv ω, coarse ω)) :=
    entropy_swap μ mK mM
  have hMK : conditional μ Mv coarse =
      entropy ν (fun z => (z.2, Mv z.1)) - entropy ν (fun z => z.2) := by
    unfold conditional
    rw [hUM, hU, eKM]
  rw [hinfo]
  linarith

end Resampling

section Gap

variable {Ω X Y A M K : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
  [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M] [Nonempty M]
  [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]

/-- **Lemma 11.3 from literal counts.** On a finite law of samples carrying an atom
`T`, an endpoint aperture `D` and a coarsened aperture label `K`, with assigned cap
`E = assign T` and isotropic cell `M = cell T`, the aspect gap `e - j` is controlled by
`d₁ = log_ε (N_all/N)`, three times the local deficit `δ` and the displayed errors.
The inputs are: the two entropy lower bounds of the score comparison, the number of
assigned caps on the support, the misaligned-intersection count, the cell list of an
assigned cap, the coarse-label list of an aperture, and the atom count of the cells
occurring with a coarse label. -/
theorem alignment_gap_of_counts (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (atom : Ω → X) (aperture : Ω → Y) (assign : X → A) (cell : X → M) (coarse : Ω → K)
    {ℓ γ e j l h η g δ N Nall errT errTD errE errI errU : ℝ}
    (hℓ : 0 < ℓ) (hγ : γ < 1) (hshape : l ≤ e + h + η) (hN : 0 < N) (hNall : 0 < Nall)
    -- the two entropy bounds of the score comparison
    (hT : Real.log N / ℓ - δ - errT ≤ entropy (tableMeasure p) atom / ℓ)
    (hTD : g - (1 - γ) * e - 2 * δ - errTD ≤ conditional (tableMeasure p) atom aperture / ℓ)
    -- the assigned caps on the support
    (sE : Finset A) {nE : ℕ} (hnE : 0 < nE) (hsE : ∀ ω, 0 < p ω → assign (atom ω) ∈ sE)
    (hsEcard : sE.card ≤ nE)
    (hlogE : Real.log nE ≤ (Real.log Nall / ℓ - g + ((1 + γ) * j + (1 - γ) * l) + errE) * ℓ)
    -- misaligned intersections
    (listI : Y × A → Finset X) {nI : ℕ} (hnI : 0 < nI)
    (hlistI : ∀ ω, 0 < p ω → atom ω ∈ listI (aperture ω, assign (atom ω)))
    (hlistIcard : ∀ ya, (listI ya).card ≤ nI) (hlogI : Real.log nI ≤ (g - 2 * e + errI) * ℓ)
    -- the cells of an assigned cap
    (listEM : A → Finset M) {nEM : ℕ} (hnEM : 0 < nEM)
    (hlistEM : ∀ ω, 0 < p ω → cell (atom ω) ∈ listEM (assign (atom ω)))
    (hlistEMcard : ∀ a, (listEM a).card ≤ nEM)
    -- the coarsened aperture labels
    (listK : Y → Finset K) {nK : ℕ} (hnK : 0 < nK)
    (hlistK : ∀ ω, 0 < p ω → coarse ω ∈ listK (aperture ω))
    (hlistKcard : ∀ y, (listK y).card ≤ nK)
    -- the atoms of the cells occurring with a coarse label
    (listU : K → Finset X) {nU : ℕ} (hnU : 0 < nU)
    (hlistU : ∀ ω ω', 0 < p ω → 0 < p ω' → cell (atom ω') = cell (atom ω) →
      atom ω ∈ listU (coarse ω'))
    (hlistUcard : ∀ k, (listU k).card ≤ nU)
    (hlogU : Real.log nU ≤ (g - (1 - γ) * j + errU) * ℓ) :
    2 * γ * (e - j) ≤ Real.log (Nall / N) / ℓ + 3 * δ + (errT + errE) + errI +
      (errU + errTD + Real.log nK / ℓ) + Real.log nEM / ℓ + (1 - γ) * (h + η) := by
  classical
  set μ := tableMeasure p with hμ
  have hμprob : IsProbabilityMeasure μ := tableMeasure_probability p hp hpsum
  have mT : Measurable atom := Measurable.of_discrete
  have mD : Measurable aperture := Measurable.of_discrete
  have mE : Measurable (fun ω => assign (atom ω)) := Measurable.of_discrete
  have mM : Measurable (fun ω => cell (atom ω)) := Measurable.of_discrete
  -- (hfiber)
  have hEent : entropy μ (fun ω => assign (atom ω)) ≤ Real.log nE :=
    entropy_le_log_of_support p hp hpsum _ sE hnE hsE hsEcard
  have hTE : conditional μ atom (fun ω => assign (atom ω)) =
      entropy μ atom - entropy μ (fun ω => assign (atom ω)) := conditional_self_comp μ mT assign
  have hlogNN : Real.log (Nall / N) = Real.log Nall - Real.log N :=
    Real.log_div hNall.ne' hN.ne'
  have hfiber : g - ((1 + γ) * j + (1 - γ) * l) - Real.log (Nall / N) / ℓ - δ - (errT + errE) ≤
      conditional μ atom (fun ω => assign (atom ω)) / ℓ := by
    rw [hTE, sub_div, hlogNN, sub_div]
    have h1 : Real.log nE / ℓ ≤ Real.log Nall / ℓ - g + ((1 + γ) * j + (1 - γ) * l) + errE := by
      rw [div_le_iff₀ hℓ]; exact hlogE
    have h2 : entropy μ (fun ω => assign (atom ω)) / ℓ ≤ Real.log nE / ℓ :=
      div_le_div_of_nonneg_right hEent hℓ.le
    linarith
  -- (hintersection)
  have hint : conditional μ atom (fun ω => (aperture ω, assign (atom ω))) / ℓ ≤
      g - 2 * e + errI := by
    have h := conditional_le_log_of_support p hp hpsum atom
      (fun ω => (aperture ω, assign (atom ω))) listI hnI hlistI hlistIcard
    rw [div_le_iff₀ hℓ]
    linarith
  -- (hupper)
  have hupper : information μ atom aperture (fun ω => cell (atom ω)) / ℓ ≤
      (1 - γ) * (e - j) + 2 * δ + (errU + errTD + Real.log nK / ℓ) := by
    have h := information_le_of_resampled_coarsening p hp hpsum atom aperture cell coarse
      listK hnK hlistK hlistKcard listU hnU hlistU hlistUcard
    have hTD' : (g - (1 - γ) * e - 2 * δ - errTD) * ℓ ≤ conditional μ atom aperture :=
      (le_div_iff₀ hℓ).mp hTD
    have key : ((1 - γ) * (e - j) + 2 * δ + (errU + errTD + Real.log nK / ℓ)) * ℓ =
        (g - (1 - γ) * j + errU) * ℓ - (g - (1 - γ) * e - 2 * δ - errTD) * ℓ +
          Real.log nK := by
      field_simp
      ring
    rw [div_le_iff₀ hℓ, key]
    linarith
  -- (hlists)
  have hlists : (conditional μ (fun ω => cell (atom ω)) (fun ω => assign (atom ω)) +
      conditional μ (fun ω => assign (atom ω)) (fun ω => (atom ω, cell (atom ω)))) / ℓ ≤
      Real.log nEM / ℓ := by
    have h1 := conditional_le_log_of_support p hp hpsum (fun ω => cell (atom ω))
      (fun ω => assign (atom ω)) listEM hnEM hlistEM hlistEMcard
    have h2 := conditional_le_log_of_support p hp hpsum (fun ω => assign (atom ω))
      (fun ω => (atom ω, cell (atom ω))) (fun xm => {assign xm.1}) one_pos
      (fun ω _ => Finset.mem_singleton_self _) (fun _ => (Finset.card_singleton _).le)
    rw [Nat.cast_one, Real.log_one] at h2
    exact div_le_div_of_nonneg_right (by linarith) hℓ.le
  exact Submission.Lib.BR3PacketCut.alignment_gap_of_entropy_bounds μ atom aperture
    (fun ω => assign (atom ω)) (fun ω => cell (atom ω)) mT mD mE mM hℓ hγ hshape hfiber hint
    hupper hlists

end Gap

end Submission.Obl.br3_forced_root_gap_rate_improvement.Alignment
