/-
Adapted from: here:o063
Finite information and kernel comparisons for aperture coherence.
Written in this workspace; no angular geometry or saturated path is asserted.
-/

import Submission.Lib.BR3PacketFinite.CoarseLabels

namespace Submission.Lib.BR3ApertureCoherence

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

/-- If two observations retain the same time statistic, their conditional
information consists of that shared time entropy plus their residual
conditional information. Almost-everywhere recovery is sufficient. -/
theorem information_shared_statistic {Ω X Y Z C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace C]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype C]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass C]
    (μ : Measure Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (c : Ω → C)
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z)
    (cx : X → C) (cy : Y → C)
    (hcx : c =ᵐ[μ] fun ω => cx (x ω)) (hcy : c =ᵐ[μ] fun ω => cy (y ω)) :
    information μ x y z = conditional μ c z + information μ x y (fun ω => (c ω, z ω)) := by
  have hxc : entropy μ (fun ω => (x ω, c ω, z ω)) = entropy μ (fun ω => (x ω, z ω)) := by
    have heq : (fun ω => (x ω, c ω, z ω)) =ᵐ[μ] (fun ω => (x ω, cx (x ω), z ω)) := by
      filter_upwards [hcx] with ω hω
      rw [hω]
    rw [entropy_congr_ae μ heq]
    exact entropy_comp_injective μ (hx.prodMk hz)
      (fun p : X × Z => (p.1, cx p.1, p.2)) (by
        intro a b hab
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext hab.1 hab.2.2)
  have hyc : entropy μ (fun ω => (y ω, c ω, z ω)) = entropy μ (fun ω => (y ω, z ω)) := by
    have heq : (fun ω => (y ω, c ω, z ω)) =ᵐ[μ] (fun ω => (y ω, cy (y ω), z ω)) := by
      filter_upwards [hcy] with ω hω
      rw [hω]
    rw [entropy_congr_ae μ heq]
    exact entropy_comp_injective μ (hy.prodMk hz)
      (fun p : Y × Z => (p.1, cy p.1, p.2)) (by
        intro a b hab
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext hab.1 hab.2.2)
  have hxyc : entropy μ (fun ω => (x ω, y ω, c ω, z ω)) =
      entropy μ (fun ω => (x ω, y ω, z ω)) := by
    have heq : (fun ω => (x ω, y ω, c ω, z ω)) =ᵐ[μ]
        (fun ω => (x ω, y ω, cx (x ω), z ω)) := by
      filter_upwards [hcx] with ω hω
      rw [hω]
    rw [entropy_congr_ae μ heq]
    exact entropy_comp_injective μ (hx.prodMk (hy.prodMk hz))
      (fun p : X × Y × Z => (p.1, p.2.1, cx p.1, p.2.2)) (by
        intro a b hab
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext hab.1 (Prod.ext hab.2.1 hab.2.2.2))
  unfold information conditional
  rw [hxc, hyc, hxyc]
  ring

/-- Conditional replicas have exactly their shared time entropy as
information over the particle, once residual dependence vanishes. -/
theorem information_shared_statistic_of_zero {Ω X Y Z C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace C]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype C]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass C]
    (μ : Measure Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (c : Ω → C)
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z)
    (cx : X → C) (cy : Y → C)
    (hcx : c =ᵐ[μ] fun ω => cx (x ω)) (hcy : c =ᵐ[μ] fun ω => cy (y ω))
    (hindep : information μ x y (fun ω => (c ω, z ω)) = 0) :
    information μ x y z = conditional μ c z := by
  rw [information_shared_statistic μ x y z c hx hy hz cx cy hcx hcy, hindep, add_zero]


section PairComparison

variable {Ω P X Y D : Type*}
  [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace D]
  [Fintype P] [Fintype X] [Fintype Y] [Fintype D]
  [MeasurableSingletonClass P] [MeasurableSingletonClass X]
  [MeasurableSingletonClass Y] [MeasurableSingletonClass D]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem conditional_const_eq_entropy (x : Ω → X) (hx : Measurable x) :
    conditional μ x (fun _ => ()) = entropy μ x := by
  unfold conditional
  rw [entropy_const μ (), sub_zero]
  exact entropy_comp_injective μ hx (fun a : X => (a, ()))
    (fun a b hab => congrArg Prod.fst hab)

theorem information_const_eq_mutual (x : Ω → X) (y : Ω → Y)
    (hx : Measurable x) (hy : Measurable y) :
    information μ x y (fun _ => ()) = mutualInformation μ x y := by
  rw [information_eq_conditional, conditional_const_eq_entropy μ x hx]
  have hc := conditional_comp_injective μ hx hy (fun a : Y => (a, ()))
    (fun a b hab => congrArg Prod.fst hab)
  change conditional μ x (fun ω => (y ω, ())) = conditional μ x y at hc
  rw [hc]
  unfold conditional mutualInformation
  ring

omit [IsProbabilityMeasure μ] in
/-- Pair information on a single law, without any independence assumption. -/
theorem mutualInformation_pair_balance (p : Ω → P) (x : Ω → X) (y : Ω → Y)
    (hp : Measurable p) (hx : Measurable x) (hy : Measurable y) :
    mutualInformation μ p (fun ω => (x ω, y ω)) + mutualInformation μ x y =
      mutualInformation μ p x + mutualInformation μ p y + information μ x y p := by
  have hpx := entropy_swap μ hp hx
  have hpy := entropy_swap μ hp hy
  have htriple : entropy μ (fun ω => (p ω, x ω, y ω)) =
      entropy μ (fun ω => (x ω, y ω, p ω)) := by
    calc
      _ = entropy μ (fun ω => ((x ω, y ω), p ω)) := entropy_swap μ hp (hx.prodMk hy)
      _ = _ := entropy_assoc μ hx hy hp
  unfold mutualInformation information
  rw [hpx, hpy, htriple]
  ring

/-- An approximately common observation lower-bounds the information shared
by the two original observations, with the two recovery costs explicit. -/
theorem mutualInformation_common_lower (x : Ω → X) (y : Ω → Y) (d : Ω → D)
    (hx : Measurable x) (hy : Measurable y) (hd : Measurable d) :
    entropy μ d - conditional μ d x - conditional μ d y ≤ mutualInformation μ x y := by
  have hi := incoming_credit_information μ hx hy hd (measurable_const (a := ()))
  rw [conditional_const_eq_entropy μ d hd, information_const_eq_mutual μ x y hx hy] at hi
  have hdx := conditional_comp_injective μ hd hx (fun a : X => (a, ()))
    (fun a b hab => congrArg Prod.fst hab)
  have hdy := conditional_comp_injective μ hd hy (fun a : Y => (a, ()))
    (fun a b hab => congrArg Prod.fst hab)
  change conditional μ d (fun ω => (x ω, ())) = conditional μ d x at hdx
  change conditional μ d (fun ω => (y ω, ())) = conditional μ d y at hdy
  rw [hdx, hdy] at hi
  linarith only [hi]

/-- The information inequality used in the common/intersection aperture
comparison. The shared-time correction and all later conditioning costs
are retained in `δ`; no independence is hidden in the conclusion. -/
theorem pair_information_common_bound (p : Ω → P) (x : Ω → X) (y : Ω → Y) (d : Ω → D)
    (hp : Measurable p) (hx : Measurable x) (hy : Measurable y) (hd : Measurable d)
    {δ : ℝ} (hdep : information μ x y p ≤ conditional μ d p + δ) :
    mutualInformation μ p (fun ω => (x ω, y ω)) + mutualInformation μ p d ≤
      mutualInformation μ p x + mutualInformation μ p y +
        conditional μ d x + conditional μ d y + δ := by
  have hb := mutualInformation_pair_balance μ p x y hp hx hy
  have hc := mutualInformation_common_lower μ x y d hx hy hd
  have hpd : mutualInformation μ p d = entropy μ d - conditional μ d p := by
    unfold mutualInformation conditional
    rw [entropy_swap μ hp hd]
    ring
  linarith only [hb, hc, hpd, hdep]


/-- Recovering a statistic from another observation cannot increase its
entropy conditional on the particle. Recovery may hold almost everywhere. -/
theorem conditional_recover_le (x : Ω → X) (y : Ω → Y) (p : Ω → P)
    (hy : Measurable y) (hp : Measurable p) (f : Y → X)
    (hrec : x =ᵐ[μ] fun ω => f (y ω)) : conditional μ x p ≤ conditional μ y p := by
  have heq : (fun ω => (x ω, p ω)) =ᵐ[μ] (fun ω => (f (y ω), p ω)) := by
    filter_upwards [hrec] with ω hω
    rw [hω]
  unfold conditional
  rw [entropy_congr_ae μ heq]
  exact sub_le_sub_right (entropy_comp_le μ (hy.prodMk hp)
    (fun q : Y × P => (f q.1, q.2))) _

/-- Shared-time replicas give the common-label pair bound with their actual
residual conditional information as the error. -/
theorem pair_information_common_shared_time {C : Type*} [MeasurableSpace C]
    [Fintype C] [MeasurableSingletonClass C]
    (p : Ω → P) (x : Ω → X) (y : Ω → Y) (d : Ω → D) (c : Ω → C)
    (hp : Measurable p) (hx : Measurable x) (hy : Measurable y) (hd : Measurable d)
    (cx : X → C) (cy : Y → C) (cd : D → C)
    (hcx : c =ᵐ[μ] fun ω => cx (x ω))
    (hcy : c =ᵐ[μ] fun ω => cy (y ω))
    (hcd : c =ᵐ[μ] fun ω => cd (d ω))
    {δ : ℝ} (hres : information μ x y (fun ω => (c ω, p ω)) ≤ δ) :
    mutualInformation μ p (fun ω => (x ω, y ω)) + mutualInformation μ p d ≤
      mutualInformation μ p x + mutualInformation μ p y +
        conditional μ d x + conditional μ d y + δ := by
  apply pair_information_common_bound μ p x y d hp hx hy hd
  have htime := conditional_recover_le μ c d p hd hp cd hcd
  rw [information_shared_statistic μ x y p c hx hy hp cx cy hcx hcy]
  linarith only [htime, hres]

end PairComparison

end Submission.Lib.BR3ApertureCoherence
