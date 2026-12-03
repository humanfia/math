/-
Adapted from: here:o060

Own proofs developed by session x0568 in Direct/JointRefinement.lean
(commit52b339e), Direct/SaturationSelection.lean (commit281235d),
and Direct/FiniteLabelEntropy.lean (commit4967acf).
-/

import Submission.Lib.BR3Homogenization.FiniteObservations
import Submission.Lib.BR3RootSupremum.RootScoreJoin
import Submission.Lib.BR3PacketScore.LabelSplit
import Submission.Lib.BR3PacketScore.ListBound

/-!
# Joint refinement and finite saturation selection

Deterministic aperture refinements act on the original sample carrier,
retain the exact old joint site/aperture table and preserve every incoming
stochastic label. Near-saturated finite score splits have a near-saturated
part of substantial current probability. One finite alternative can be
kept at all precision thresholds.
-/

namespace Submission.Lib.BR3SampleSelection

open scoped BigOperators Classical
open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketScore

/-- A deterministic site/aperture refinement can be applied directly to
the original full sample carrier. Every old stochastic label stays on that
carrier, and the resulting physical joint table is exactly `refineTable`. -/
theorem observation_table_refine
    {Ω I D T : Type*} [Fintype Ω] [Fintype I] [Fintype D] [Fintype T]
    [DecidableEq T] (p : Ω → ℝ) (O : Ω → I) (ap : Ω → D) (tag : I → D → T)
    (i : I) (j : D × T) :
    Submission.Lib.BR3Homogenization.FiniteObservations.table p O
        (fun ω => (ap ω, tag (O ω) (ap ω))) i j =
      refineTable (Submission.Lib.BR3Homogenization.FiniteObservations.table p O ap) tag i j := by
  rcases j with ⟨d, t⟩
  unfold Submission.Lib.BR3Homogenization.FiniteObservations.table
    Submission.Lib.BR3PacketFinite.Information.fiberMass refineTable
  split_ifs with htag
  · apply Finset.sum_congr rfl
    intro ω _
    by_cases hO : O ω = i <;> by_cases hap : ap ω = d <;>
      simp [Prod.mk.injEq, hO, hap, htag]
  · apply Finset.sum_eq_zero
    intro ω _
    by_cases hO : O ω = i <;> by_cases hap : ap ω = d <;>
      simp [Prod.mk.injEq, hO, hap, htag]

/-- The parent aperture marginal of the actual encoded refinement is
the OLD JOINT site/aperture table, including zero entries. This follows
from the accepted finite time-fiber refinement theorem with time=id. -/
theorem encoded_refinement_parent_joint
    {I D T A : Type*} [Fintype D] [Fintype T] [Fintype A]
    [DecidableEq D] [DecidableEq T] (p : I → D → ℝ) (tag : I → D → T)
    (E : A ≃ D × T) (i : I) (j : D) :
    (∑ a, if (E a).1 = j then refineTable p tag i (E a) else 0) = p i j := by
  have hcode := Submission.Lib.BR3RootSupremum.fiberMass_comp_equiv E
    (refineTable p tag i) Prod.fst j
  have hrefine := fiberMass_refineTable p tag id i j
  change fiberMass (fun a => refineTable p tag i (E a)) (fun a => (E a).1) j = _
  rw [hcode]
  exact hrefine.trans (by simp [fiberMass])

/-- Finite re-encoding of a deterministic refined aperture still acts
on the same sample carrier and has the exact encoded physical joint law. -/
theorem observation_table_encoded_refine
    {Ω I D T A : Type*} [Fintype Ω] [Fintype I] [Fintype D] [Fintype T] [Fintype A]
    [DecidableEq T] (p : Ω → ℝ) (O : Ω → I) (ap : Ω → D) (tag : I → D → T)
    (E : A ≃ D × T) (i : I) (a : A) :
    Submission.Lib.BR3Homogenization.FiniteObservations.table p O
        (fun ω => E.symm (ap ω, tag (O ω) (ap ω))) i a =
      refineTable (Submission.Lib.BR3Homogenization.FiniteObservations.table p O ap) tag i (E a) := by
  rw [← observation_table_refine p O ap tag i (E a)]
  unfold Submission.Lib.BR3Homogenization.FiniteObservations.table
    Submission.Lib.BR3PacketFinite.Information.fiberMass
  apply Finset.sum_congr rfl
  intro ω _
  simp only [Prod.mk.injEq, Equiv.symm_apply_eq]

/-- A near-optimal finite average with a uniform upper bound has a
near-optimal summand of substantial CURRENT probability. The bound uses
the fixed alphabet size, not the size of the physical population. -/
theorem exists_large_near_optimal_part {J : Type*} [Fintype J]
    (q s : J → ℝ) (hq : ∀ j, 0 ≤ q j) (hprob : ∑ j, q j = 1)
    {R δ : ℝ} (hδ : 0 < δ)
    (hupper : ∀ j, 0 < q j → s j ≤ R + δ)
    (hlower : R - 2 * δ ≤ ∑ j, q j * s j) :
    ∃ j, 1 / (2 * (Fintype.card J : ℝ)) ≤ q j ∧ R - 8 * δ ≤ s j := by
  have : Nonempty J := by
    by_contra h
    have : IsEmpty J := not_nonempty_iff.mp h
    simp at hprob
  let good : J → Prop := fun j => R - 8 * δ ≤ s j
  let G := ∑ j, if good j then q j else 0
  have hterm : ∀ j, q j * s j ≤ q j * (R - 8 * δ) +
      9 * δ * (if good j then q j else 0) := by
    intro j
    rcases (hq j).eq_or_lt with hz | hpos
    · simp [← hz]
    · by_cases hg : good j
      · rw [ite_eq_left hg]
        have hu := hupper j hpos
        nlinarith
      · rw [ite_eq_right hg]
        have hs : s j ≤ R - 8 * δ := (not_le.mp hg).le
        nlinarith
  have havg : (∑ j, q j * s j) ≤ R - 8 * δ + 9 * δ * G := by
    calc
      _ ≤ ∑ j, (q j * (R - 8 * δ) + 9 * δ * (if good j then q j else 0)) :=
        Finset.sum_le_sum fun j _ => hterm j
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hprob]; ring
  have hG : (1 / 2 : ℝ) ≤ G := by nlinarith
  have hcard : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcut : 0 < 1 / (2 * (Fintype.card J : ℝ)) := by positivity
  by_contra h
  push Not at h
  have hsum : G < ∑ _ : J, 1 / (2 * (Fintype.card J : ℝ)) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro j _
    by_cases hg : good j
    · rw [ite_eq_left hg]
      exact lt_of_not_ge (fun hqj => not_lt_of_ge hg (h j hqj))
    · simpa [hg] using hcut
  have hc : (∑ _ : J, 1 / (2 * (Fintype.card J : ℝ))) = 1 / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  linarith

/-- One fixed member of a finite family has witnesses at every precision.
The predicate is monotone in the allowed precision threshold. -/
theorem exists_uniform_finite_alternative {J : Type*} [Fintype J]
    (P : J → ℝ → Prop)
    (hmono : ∀ j x y, 0 < x → x ≤ y → P j x → P j y)
    (h : ∀ x : ℝ, 0 < x → ∃ j, P j x) :
    ∃ j, ∀ x : ℝ, 0 < x → P j x := by
  classical
  obtain ⟨j₀, -⟩ := h 1 one_pos
  have : Nonempty J := ⟨j₀⟩
  by_contra hn
  push Not at hn
  choose x hx hnot using hn
  let x₀ := Finset.univ.inf' Finset.univ_nonempty x
  have hx₀ : 0 < x₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun j _ => hx j)
  obtain ⟨j, hj⟩ := h x₀ hx₀
  exact hnot j (hmono j x₀ (x j) hx₀ (Finset.inf'_le _ (Finset.mem_univ j)) hj)


/-- A finite packet-score split has an actual conditional part whose
score remains close to saturation and whose current probability is at
least the reciprocal of twice the tag alphabet size. -/
theorem exists_large_saturated_tag {O D J : Type*}
    [Fintype O] [Fintype D] [Fintype J] [DecidableEq J]
    (p : O → D → ℝ) (hp : ∀ o d, 0 ≤ p o d)
    (hprob : (∑ o, ∑ d, p o d) = 1) (tag : O → D → J)
    (m : O → ℝ) (w : D → ℝ) (ell : ℝ) {R δ : ℝ} (hδ : 0 < δ)
    (hsat : R - δ ≤ packetScoreNat p m w ell)
    (hcost : (3 / 2 : ℝ) * Real.log (Fintype.card J) ≤ δ)
    (hupper : ∀ j, 0 < tagMass p tag j →
      packetScoreNat (tagTable p tag j) m w ell ≤ R + δ) :
    ∃ j : J, 1 / (2 * (Fintype.card J : ℝ)) ≤ tagMass p tag j ∧
      R - 8 * δ ≤ packetScoreNat (tagTable p tag j) m w ell := by
  have hsplit := packetScoreNat_le_tag_split (B := tag) hp hprob m w ell
  have hent := tagEntropy_le_log_card (B := tag) hp hprob
  have havg : R - 2 * δ ≤
      ∑ j, tagMass p tag j * packetScoreNat (tagTable p tag j) m w ell := by
    linarith only [hsat, hsplit, hent, hcost]
  exact exists_large_near_optimal_part (tagMass p tag)
    (fun j => packetScoreNat (tagTable p tag j) m w ell)
    (tagMass_nonneg hp) ((sum_tagMass (p := p) (B := tag)).trans hprob) hδ hupper havg

open MeasureTheory Submission.Lib.BR3PacketFinite.Information

/-- Both labels may be injected from finite alphabets into arbitrary
discrete measurable types without changing conditional entropy. -/
theorem conditional_injective_recoding {Ω S T A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace A] [MeasurableSpace B]
    [Fintype S] [Fintype T] [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (μ : Measure Ω) (X : Ω → S) (Y : Ω → T) (hX : Measurable X) (hY : Measurable Y)
    (f : S → A) (g : T → B) (hf : Function.Injective f) (hg : Function.Injective g) :
    conditional μ (f ∘ X) (g ∘ Y) = conditional μ X Y := by
  have hpair := entropy_comp_injective μ (hX.prodMk hY)
    (fun q : S × T => (f q.1, g q.2)) (by
      intro a b he
      exact Prod.ext (hf (congrArg Prod.fst he)) (hg (congrArg Prod.snd he)))
  unfold conditional
  rw [entropy_comp_injective μ hY g hg]
  exact congrArg (fun x => x - entropy μ Y) hpair

/-- Literal conditional support counts bound entropy even when the
label alphabets are infinite, such as integer velocity bins or arbitrary
incoming keys. Only the sample carrier is finite. -/
theorem conditional_le_log_support {Ω S T : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    [DecidableEq S] [DecidableEq T]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (X : Ω → S) (Y : Ω → T) {C : ℝ} (_hC : 0 < C)
    (hcount : ∀ t, (((Finset.univ.filter fun ω => 0 < p ω ∧ Y ω = t).image X).card : ℝ) ≤ C) :
    conditional (tableMeasure p) X Y ≤ Real.log C := by
  let X' : Ω → Set.range X := Set.rangeFactorization X
  let Y' : Ω → Set.range Y := Set.rangeFactorization Y
  let list : Set.range Y → Finset (Set.range X) := fun y =>
    (Finset.univ.filter fun ω => 0 < p ω ∧ Y ω = y.1).image X'
  have hmem : ∀ ω, 0 < p ω → X' ω ∈ list (Y' ω) := by
    intro ω hω
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω, rfl⟩)
  have hcard : ∀ y, ((list y).card : ℝ) ≤ C := by
    intro y
    have he : (list y).image (fun x : Set.range X => x.1) =
        (Finset.univ.filter fun ω => 0 < p ω ∧ Y ω = y.1).image X := by
      change (((Finset.univ.filter fun ω => 0 < p ω ∧ Y ω = y.1).image X').image
        (fun x : Set.range X => x.1)) = _
      rw [Finset.image_image]
      rfl
    have hc := Finset.card_image_of_injective (list y) Subtype.val_injective
    rw [he] at hc
    rw [← hc]
    exact hcount y.1
  have hrec := conditional_injective_recoding (tableMeasure p) X' Y'
    Measurable.of_discrete Measurable.of_discrete
    (fun x : Set.range X => x.1) (fun y : Set.range Y => y.1)
    Subtype.val_injective Subtype.val_injective
  change conditional (tableMeasure p) X Y = conditional (tableMeasure p) X' Y' at hrec
  rw [hrec]
  calc
    _ ≤ ∑ ω, p ω * Real.log ((list (Y' ω)).card : ℝ) :=
      Submission.Lib.BR3PacketScore.conditional_le_mean_log_lists p hp hprob X' Y' list hmem
    _ ≤ ∑ ω, p ω * Real.log C := by
      apply Finset.sum_le_sum
      intro ω _
      rcases (hp ω).eq_or_lt with hz | hω
      · simp [← hz]
      have hpos : 0 < ((list (Y' ω)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem ω hω⟩)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hcard _)) (hp ω)
    _ = Real.log C := by rw [← Finset.sum_mul, hprob, one_mul]

end Submission.Lib.BR3SampleSelection
