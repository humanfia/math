/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MixedInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MixedInformation.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/MixedInformation.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Lib.BR3PacketFinite.InformationRepayment
import Submission.Lib.BR3PacketFinite.CoarseLabels

/-!
Finite information comparisons for the depth profile in Section 6 of the
supplied paper. All corners use the same probability law. In particular the
label refinement is not resampled between two data depths.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

section FiniteLabels

variable {Ω T Y D Z : Type*} [MeasurableSpace Ω]
  [MeasurableSpace T] [Fintype T] [MeasurableSingletonClass T]
  [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
  [MeasurableSpace D] [Fintype D] [MeasurableSingletonClass D]
  [MeasurableSpace Z] [Fintype Z] [MeasurableSingletonClass Z]

omit [Fintype Y] in
/-- Deterministic recovery on the actual law has zero conditional entropy.
No assertion is needed on null fibers. -/
theorem conditional_eq_zero_of_ae_recovery (μ : Measure Ω)
    (datum : Ω → Y) (base : Ω → Z) (hb : Measurable base)
    (recover : Z → Y) (hrec : datum =ᵐ[μ] fun ω => recover (base ω)) :
    conditional μ datum base = 0 := by
  rw [conditional_congr_ae μ hrec Filter.EventuallyEq.rfl]
  have h := entropy_comp_injective μ hb (fun z : Z => (recover z, z))
    (fun _ _ heq => congrArg Prod.snd heq)
  unfold conditional
  change entropy μ ((fun z : Z => (recover z, z)) ∘ base) - entropy μ base = 0
  rw [h, sub_self]

omit [Fintype Y] in
/-- Constancy on observation fibers supplies a deterministic recovery map,
including when the observation is coded by its actual finite image. -/
theorem conditional_eq_zero_of_factorsThrough [Nonempty Y] (μ : Measure Ω)
    (datum : Ω → Y) (base : Ω → Z) (hb : Measurable base)
    (hfactor : Function.FactorsThrough datum base) : conditional μ datum base = 0 := by
  obtain ⟨recover, hrec⟩ := Function.factorsThrough_iff datum |>.mp hfactor
  exact conditional_eq_zero_of_ae_recovery μ datum base hb recover
    (Filter.Eventually.of_forall fun ω => congrFun hrec ω)

/-- Replacing a finite observation costs the entropy needed to recover the
old observation from the new one. -/
theorem mutual_information_comparison (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (old : Ω → Y) (new : Ω → Z)
    (hp : Measurable particle) (ho : Measurable old) (hn : Measurable new) :
    mutualInformation μ particle old - mutualInformation μ particle new ≤
      conditional μ old new := by
  have h := conditional_comparison μ hp hn ho
  unfold conditional mutualInformation at *
  linarith

omit [Fintype T] [MeasurableSingletonClass T] [Fintype Y] [MeasurableSingletonClass Y]
  [Fintype Z] [MeasurableSingletonClass Z] in
/-- The increase of particle information after adjoining a datum is its
conditional information, with no determinism assumption. -/
theorem mutual_increment_eq_information (μ : Measure Ω)
    (particle : Ω → T) (datum : Ω → Y) (base : Ω → Z) :
    mutualInformation μ particle (fun ω => (datum ω, base ω)) -
        mutualInformation μ particle base =
      information μ particle datum base := by
  unfold mutualInformation information
  ring

/-- A data increment is its conditional entropy, less exactly the remaining
uncertainty of the datum given the particle and the existing observation. -/
theorem mutual_increment_eq_conditional_sub (μ : Measure Ω)
    (particle : Ω → T) (datum : Ω → Y) (base : Ω → Z)
    (hp : Measurable particle) (hd : Measurable datum) (hb : Measurable base) :
    mutualInformation μ particle (fun ω => (datum ω, base ω)) -
        mutualInformation μ particle base =
      conditional μ datum base - conditional μ datum (fun ω => (particle ω, base ω)) := by
  rw [mutual_increment_eq_information, information_symm μ hp hd hb,
    information_eq_conditional]

/-- The capacity bound for a datum also bounds its increase in particle
information. The lower bound retains every zero-probability label. -/
theorem mutual_increment_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (datum : Ω → Y) (base : Ω → Z)
    (hp : Measurable particle) (hd : Measurable datum) (hb : Measurable base) :
    0 ≤ mutualInformation μ particle (fun ω => (datum ω, base ω)) -
        mutualInformation μ particle base ∧
      mutualInformation μ particle (fun ω => (datum ω, base ω)) -
        mutualInformation μ particle base ≤ conditional μ datum base := by
  rw [mutual_increment_eq_information]
  refine ⟨information_nonneg μ hp hd hb, ?_⟩
  rw [information_symm μ hp hd hb, information_eq_conditional]
  exact sub_le_self _ (conditional_nonneg μ hd (hp.prodMk hb))

/-- When the datum is recovered from the particle and coarse observation
with entropy error eta, its information increment is within eta of its
conditional entropy. This permits bounded grid ambiguities. -/
theorem conditional_sub_error_le_mutual_increment (μ : Measure Ω)
    (particle : Ω → T) (datum : Ω → Y) (base : Ω → Z)
    (hp : Measurable particle) (hd : Measurable datum) (hb : Measurable base)
    {η : ℝ} (hdet : conditional μ datum (fun ω => (particle ω, base ω)) ≤ η) :
    conditional μ datum base - η ≤
      mutualInformation μ particle (fun ω => (datum ω, base ω)) -
        mutualInformation μ particle base := by
  rw [mutual_increment_eq_conditional_sub μ particle datum base hp hd hb]
  exact sub_le_sub_left hdet _

/-- Further conditioning cannot increase a particle-information increment
by more than the datum's uncertainty given the particle. -/
theorem information_increment_le_data_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (datum : Ω → Y) (extra : Ω → D) (base : Ω → Z)
    (hp : Measurable particle) (hd : Measurable datum)
    (he : Measurable extra) (hb : Measurable base) :
    information μ particle datum (fun ω => (extra ω, base ω)) -
        information μ particle datum base ≤
      conditional μ datum (fun ω => (particle ω, base ω)) := by
  have h := information_increment_le_dependence μ hp hd he hb
  have hcap : information μ extra datum (fun ω => (particle ω, base ω)) ≤
      conditional μ datum (fun ω => (particle ω, base ω)) := by
    rw [information_symm μ he hd (hp.prodMk hb), information_eq_conditional]
    exact sub_le_self _ (conditional_nonneg μ hd (he.prodMk (hp.prodMk hb)))
  exact h.trans hcap

/-- The finite mixed rectangle sign. The extra label may be either another
data refinement or a time/orientation refinement; all other coordinates
belong in base. An exact datum has zero right-hand side. -/
theorem mixed_mutual_information_le_data_error (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (particle : Ω → T) (datum : Ω → Y) (extra : Ω → D) (base : Ω → Z)
    (hp : Measurable particle) (hd : Measurable datum)
    (he : Measurable extra) (hb : Measurable base) :
    mutualInformation μ particle (fun ω => (datum ω, extra ω, base ω)) -
        mutualInformation μ particle (fun ω => (extra ω, base ω)) -
        mutualInformation μ particle (fun ω => (datum ω, base ω)) +
        mutualInformation μ particle base ≤
      conditional μ datum (fun ω => (particle ω, base ω)) := by
  have h := information_increment_le_data_error μ particle datum extra base hp hd he hb
  rw [← mutual_increment_eq_information μ particle datum (fun ω => (extra ω, base ω)),
    ← mutual_increment_eq_information μ particle datum base] at h
  linarith

/-- Bounded replacement errors at the four corners survive as their sum.
The comparisons are one-sided in exactly the directions needed by the
mixed rectangle inequality. -/
theorem mixed_profile_rectangle_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (datum : Ω → Y) (extra : Ω → D) (base : Ω → Z)
    (hp : Measurable particle) (hd : Measurable datum)
    (he : Measurable extra) (hb : Measurable base)
    {f00 f10 f01 f11 η e00 e10 e01 e11 : ℝ}
    (hdet : conditional μ datum (fun ω => (particle ω, base ω)) ≤ η)
    (h00 : f00 ≤ mutualInformation μ particle base + e00)
    (h10 : mutualInformation μ particle (fun ω => (datum ω, base ω)) ≤ f10 + e10)
    (h01 : mutualInformation μ particle (fun ω => (extra ω, base ω)) ≤ f01 + e01)
    (h11 : f11 ≤
      mutualInformation μ particle (fun ω => (datum ω, extra ω, base ω)) + e11) :
    f11 - f10 - f01 + f00 ≤ η + e00 + e10 + e01 + e11 := by
  have h := mixed_mutual_information_le_data_error μ particle datum extra base hp hd he hb
  linarith

/-- This observation form of the mixed sign consumes actual grid/frame
ambiguities at the four corners. The labels can have unrelated alphabets;
their cardinalities do not enter the bound. -/
theorem mixed_observation_rectangle_le
    {A00 A10 A01 A11 : Type*}
    [MeasurableSpace A00] [Fintype A00] [MeasurableSingletonClass A00]
    [MeasurableSpace A10] [Fintype A10] [MeasurableSingletonClass A10]
    [MeasurableSpace A01] [Fintype A01] [MeasurableSingletonClass A01]
    [MeasurableSpace A11] [Fintype A11] [MeasurableSingletonClass A11]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (datum : Ω → Y) (extra : Ω → D) (base : Ω → Z)
    (O00 : Ω → A00) (O10 : Ω → A10) (O01 : Ω → A01) (O11 : Ω → A11)
    (hp : Measurable particle) (hd : Measurable datum)
    (he : Measurable extra) (hb : Measurable base)
    (hO00 : Measurable O00) (hO10 : Measurable O10)
    (hO01 : Measurable O01) (hO11 : Measurable O11) :
    mutualInformation μ particle O11 - mutualInformation μ particle O10 -
        mutualInformation μ particle O01 + mutualInformation μ particle O00 ≤
      conditional μ datum (fun ω => (particle ω, base ω)) +
        conditional μ O00 base +
        conditional μ (fun ω => (datum ω, base ω)) O10 +
        conditional μ (fun ω => (extra ω, base ω)) O01 +
        conditional μ O11 (fun ω => (datum ω, extra ω, base ω)) := by
  apply mixed_profile_rectangle_le μ particle datum extra base hp hd he hb le_rfl
  · have h := mutual_information_comparison μ particle O00 base hp hO00 hb
    linarith
  · have h := mutual_information_comparison μ particle
      (fun ω => (datum ω, base ω)) O10 hp (hd.prodMk hb) hO10
    linarith
  · have h := mutual_information_comparison μ particle
      (fun ω => (extra ω, base ω)) O01 hp (he.prodMk hb) hO01
    linarith
  · have h := mutual_information_comparison μ particle O11
      (fun ω => (datum ω, extra ω, base ω)) hp hO11 (hd.prodMk (he.prodMk hb))
    linarith

end FiniteLabels

section ObservationLattice

variable {Ω T J A00 A10 A01 A11 : Type*}
  [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace T] [Fintype T] [MeasurableSingletonClass T]
  [MeasurableSpace J] [Fintype J] [MeasurableSingletonClass J]
  [MeasurableSpace A00] [Fintype A00] [MeasurableSingletonClass A00]
  [MeasurableSpace A10] [Fintype A10] [MeasurableSingletonClass A10]
  [MeasurableSpace A01] [Fintype A01] [MeasurableSingletonClass A01]
  [MeasurableSpace A11] [Fintype A11] [MeasurableSingletonClass A11]

/-- Submodularity for observations forming a refinement rectangle. The two
side observations determine the coarse corner, jointly determine the fine
corner, and one side is determined by the particle and coarse observation. This
is the exact data/data mixed sign for nested coordinate grids. -/
theorem mixed_information_le_of_factorsThrough (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (label : Ω → J)
    (q00 : Ω → A00) (q10 : Ω → A10) (q01 : Ω → A01) (q11 : Ω → A11)
    (h10 : Function.FactorsThrough q00 q10)
    (h01 : Function.FactorsThrough q00 q01)
    (h11 : Function.FactorsThrough q11 (fun ω => (q10 ω, q01 ω)))
    (hdet : Function.FactorsThrough q10 (fun ω => (particle ω, q00 ω, label ω))) :
    information μ particle q11 label - information μ particle q10 label -
      information μ particle q01 label + information μ particle q00 label ≤ 0 := by
  classical
  let ω₀ : Ω := Classical.choice inferInstance
  let : Nonempty J := ⟨label ω₀⟩
  let : Nonempty A00 := ⟨q00 ω₀⟩
  let : Nonempty A10 := ⟨q10 ω₀⟩
  let : Nonempty A01 := ⟨q01 ω₀⟩
  let : Nonempty A11 := ⟨q11 ω₀⟩
  let base := fun ω => (q00 ω, label ω)
  have hdet' : conditional μ q10 (fun ω => (particle ω, base ω)) = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    exact hdet h
  have h00 : conditional μ base base = 0 :=
    conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete (fun _ _ h => h)
  have h10' : conditional μ (fun ω => (q10 ω, base ω))
      (fun ω => (q10 ω, label ω)) = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    obtain ⟨hq, hl⟩ := Prod.mk.inj h
    exact Prod.ext hq (Prod.ext (h10 hq) hl)
  have h01' : conditional μ (fun ω => (q01 ω, base ω))
      (fun ω => (q01 ω, label ω)) = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    obtain ⟨hq, hl⟩ := Prod.mk.inj h
    exact Prod.ext hq (Prod.ext (h01 hq) hl)
  have h11' : conditional μ (fun ω => (q11 ω, label ω))
      (fun ω => (q10 ω, q01 ω, base ω)) = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    obtain ⟨h1, hrest⟩ := Prod.mk.inj h
    obtain ⟨h2, hbase⟩ := Prod.mk.inj hrest
    obtain ⟨_, hl⟩ := Prod.mk.inj hbase
    exact Prod.ext (h11 (Prod.ext h1 h2)) hl
  have h := mixed_observation_rectangle_le μ particle q10 q01 base
    base (fun ω => (q10 ω, label ω)) (fun ω => (q01 ω, label ω))
    (fun ω => (q11 ω, label ω))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  rw [hdet', h00, h10', h01', h11'] at h
  rw [← mutual_increment_eq_information μ particle q11 label,
    ← mutual_increment_eq_information μ particle q10 label,
    ← mutual_increment_eq_information μ particle q01 label,
    ← mutual_increment_eq_information μ particle q00 label]
  dsimp only [base] at h
  linarith

end ObservationLattice

section Refinement

variable {Ω T Y D Z : Type*}
  [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace T] [Fintype T] [MeasurableSingletonClass T]
  [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
  [MeasurableSpace D] [Fintype D] [MeasurableSingletonClass D]
  [MeasurableSpace Z] [Fintype Z] [MeasurableSingletonClass Z]

/-- Data processing when recovery uses both the new datum and the
conditioning label. This includes finite image recodings of nested grids. -/
theorem information_le_of_factorsThrough (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (old : Ω → Y) (new : Ω → D) (base : Ω → Z)
    (hrec : Function.FactorsThrough old (fun ω => (new ω, base ω))) :
    information μ particle old base ≤ information μ particle new base := by
  let : Nonempty Y := ⟨old (Classical.choice inferInstance)⟩
  have hzero := conditional_eq_zero_of_factorsThrough μ old
    (fun ω => (new ω, base ω)) Measurable.of_discrete hrec
  have h := information_comparison μ
    (Measurable.of_discrete : Measurable particle) (Measurable.of_discrete : Measurable old)
    (Measurable.of_discrete : Measurable new) (Measurable.of_discrete : Measurable base)
  rw [hzero] at h
  linarith

/-- When coarse is recovered from fine, adjoining fine to coarse accounts
for the full difference of their particle information. -/
theorem information_increment_of_coarsening (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (fine : Ω → Y) (coarse : Ω → D) (base : Ω → Z)
    (hrec : Function.FactorsThrough coarse fine) :
    information μ particle fine base - information μ particle coarse base =
      information μ particle fine (fun ω => (coarse ω, base ω)) := by
  have hleft : information μ particle (fun ω => (coarse ω, fine ω)) base ≤
      information μ particle fine base := by
    apply information_le_of_factorsThrough
    intro ω ω' h
    obtain ⟨hf, _⟩ := Prod.mk.inj h
    exact Prod.ext (hrec hf) hf
  have hright : information μ particle fine base ≤
      information μ particle (fun ω => (coarse ω, fine ω)) base := by
    apply information_le_of_factorsThrough
    intro ω ω' h
    exact congrArg (fun z : (D × Y) × Z => z.1.2) h
  have heq := le_antisymm hleft hright
  rw [information_chain μ (Measurable.of_discrete : Measurable particle)
    (Measurable.of_discrete : Measurable coarse) (Measurable.of_discrete : Measurable fine)
    (Measurable.of_discrete : Measurable base)] at heq
  linarith

/-- Refining a conditioning label cannot increase a conditional entropy.
The refinement may be given by constancy on fibers rather than a chosen
decoding function. -/
theorem conditional_antitone_of_factorsThrough (μ : Measure Ω) [IsProbabilityMeasure μ]
    (datum : Ω → Y) (old : Ω → D) (new : Ω → Z)
    (hrec : Function.FactorsThrough old new) :
    conditional μ datum new ≤ conditional μ datum old := by
  let : Nonempty D := ⟨old (Classical.choice inferInstance)⟩
  have hzero := conditional_eq_zero_of_factorsThrough μ old new Measurable.of_discrete hrec
  have h := conditional_comparison μ (Measurable.of_discrete : Measurable datum)
    (Measurable.of_discrete : Measurable new) (Measurable.of_discrete : Measurable old)
  rw [hzero] at h
  linarith

/-- A refinement of the labels can increase the information of a datum
only by the datum's residual uncertainty given the particle and old label. -/
theorem information_antitone_of_label_refinement (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (datum : Ω → Y) (old : Ω → D) (new : Ω → Z)
    (hrec : Function.FactorsThrough old new) :
    information μ particle datum new - information μ particle datum old ≤
      conditional μ datum (fun ω => (particle ω, old ω)) := by
  have hc := conditional_antitone_of_factorsThrough μ datum old new hrec
  have hn := conditional_nonneg μ (Measurable.of_discrete : Measurable datum)
    (Measurable.of_discrete : Measurable (fun ω => (particle ω, new ω)))
  rw [information_symm μ (Measurable.of_discrete : Measurable particle)
    (Measurable.of_discrete : Measurable datum) (Measurable.of_discrete : Measurable new),
    information_symm μ (Measurable.of_discrete : Measurable particle)
      (Measurable.of_discrete : Measurable datum) (Measurable.of_discrete : Measurable old),
    information_eq_conditional, information_eq_conditional]
  linarith

end Refinement

section ChangingFrames

variable {Ω T F0 C0 F1 C1 E0 E1 : Type*}
  [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace T] [Fintype T] [MeasurableSingletonClass T]
  [MeasurableSpace F0] [Fintype F0] [MeasurableSingletonClass F0]
  [MeasurableSpace C0] [Fintype C0] [MeasurableSingletonClass C0]
  [MeasurableSpace F1] [Fintype F1] [MeasurableSingletonClass F1]
  [MeasurableSpace C1] [Fintype C1] [MeasurableSingletonClass C1]
  [MeasurableSpace E0] [Fintype E0] [MeasurableSingletonClass E0]
  [MeasurableSpace E1] [Fintype E1] [MeasurableSingletonClass E1]

/-- The data/label mixed rectangle bound in the form needed for a frame
change. The old data may be replaced in the new label frame at bounded
ambiguity. Only the two indicated recovery directions are needed. -/
theorem data_label_mixed_information_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (fine0 : Ω → F0) (coarse0 : Ω → C0)
    (fine1 : Ω → F1) (coarse1 : Ω → C1) (label0 : Ω → E0) (label1 : Ω → E1)
    (hdata : Function.FactorsThrough coarse0 fine0)
    (hlabel : Function.FactorsThrough label0 label1) :
    information μ particle fine1 label1 - information μ particle coarse1 label1 -
        information μ particle fine0 label0 + information μ particle coarse0 label0 ≤
      conditional μ fine0 (fun ω => (particle ω, coarse0 ω, label0 ω)) +
        conditional μ fine1 (fun ω => (fine0 ω, label1 ω)) +
        conditional μ coarse0 (fun ω => (coarse1 ω, label1 ω)) := by
  have hbase : Function.FactorsThrough (fun ω => (coarse0 ω, label0 ω))
      (fun ω => (coarse0 ω, label1 ω)) := by
    intro ω ω' h
    obtain ⟨hc, hl⟩ := Prod.mk.inj h
    exact Prod.ext hc (hlabel hl)
  have hmix := information_antitone_of_label_refinement μ particle fine0
    (fun ω => (coarse0 ω, label0 ω)) (fun ω => (coarse0 ω, label1 ω)) hbase
  rw [← information_increment_of_coarsening μ particle fine0 coarse0 label1 hdata,
    ← information_increment_of_coarsening μ particle fine0 coarse0 label0 hdata] at hmix
  have hf := information_comparison μ (Measurable.of_discrete : Measurable particle)
    (Measurable.of_discrete : Measurable fine1) (Measurable.of_discrete : Measurable fine0)
    (Measurable.of_discrete : Measurable label1)
  have hc := information_comparison μ (Measurable.of_discrete : Measurable particle)
    (Measurable.of_discrete : Measurable coarse0) (Measurable.of_discrete : Measurable coarse1)
    (Measurable.of_discrete : Measurable label1)
  linarith

/-- For exact data the only errors in a data/label rectangle are the
bounded ambiguities from replacing the old frame by the new frame. -/
theorem data_label_mixed_information_le_frame_errors (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (particle : Ω → T) (fine0 : Ω → F0) (coarse0 : Ω → C0)
    (fine1 : Ω → F1) (coarse1 : Ω → C1) (label0 : Ω → E0) (label1 : Ω → E1)
    (hdata : Function.FactorsThrough coarse0 fine0)
    (hlabel : Function.FactorsThrough label0 label1)
    (hdet : Function.FactorsThrough fine0 (fun ω => (particle ω, label0 ω))) :
    information μ particle fine1 label1 - information μ particle coarse1 label1 -
        information μ particle fine0 label0 + information μ particle coarse0 label0 ≤
      conditional μ fine1 (fun ω => (fine0 ω, label1 ω)) +
        conditional μ coarse0 (fun ω => (coarse1 ω, label1 ω)) := by
  let : Nonempty F0 := ⟨fine0 (Classical.choice inferInstance)⟩
  have hzero : conditional μ fine0 (fun ω => (particle ω, coarse0 ω, label0 ω)) = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    obtain ⟨hp, hrest⟩ := Prod.mk.inj h
    obtain ⟨_, hl⟩ := Prod.mk.inj hrest
    exact hdet (Prod.ext hp hl)
  have h := data_label_mixed_information_le μ particle fine0 coarse0 fine1 coarse1
    label0 label1 hdata hlabel
  simpa only [hzero, zero_add] using h

end ChangingFrames

end Submission.Obl.br3_selected_profile_affine_block_laws
