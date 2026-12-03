/-
# Information bounds under dominated restrictions

Adapted from: here:o088

Own code by x0331, promoted from ConditionalProduct.lean,
DominatedConditionalProductKL.lean, DominatedEventInformation.lean and
RectangleEntropyTransfer.lean on o088.
The original_observation_event_mass identity is x0509's same-obligation
EventInformation.lean (commit09af234), also used in accepted BR3ABCTools.

The ORIGINAL conditional product remains fixed when the sample law changes.
A law q <= K p pays at most 2 log K beyond its own conditional information.
An original good event of reference mass <= theta and exceptional joint mass
<= epsilon therefore forces information >= (1-K epsilon)(-log theta)
-2 log K-log 2 under EVERY such q. No lower likelihood floor is required.
-/
import Submission.Lib.BR3PacketFinite.RelativeEntropy
import Submission.Lib.BR3ABCTools.EventMass

set_option autoImplicit false

namespace Submission.Lib.BR3RobustInformation

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ABCTools (event_neg_log_mass_le_relative_entropy)

section

variable {Ω X Y C : Type*} [Fintype Ω]

/-- The product of the original point and line marginals inside each coarse
cell. Zero-mass cells contribute zero by the usual division convention. -/
noncomputable def conditionalProductReference (q : Ω → ℝ)
    (x : Ω → X) (y : Ω → Y) (c : Ω → C) (z : X × Y × C) : ℝ :=
  fiberMass q (fun ω => (x ω, c ω)) (z.1, z.2.2) *
    fiberMass q (fun ω => (y ω, c ω)) (z.2.1, z.2.2) /
      fiberMass q c z.2.2

theorem conditionalProductReference_nonneg (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω)
    (x : Ω → X) (y : Ω → Y) (c : Ω → C) (z : X × Y × C) :
    0 ≤ conditionalProductReference q x y c z := by
  exact div_nonneg
    (mul_nonneg (fiberMass_nonneg q hq _ _) (fiberMass_nonneg q hq _ _))
    (fiberMass_nonneg q hq _ _)

theorem conditionalProductReference_pos (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω)
    (x : Ω → X) (y : Ω → Y) (c : Ω → C) (z : X × Y × C)
    (hz : 0 < fiberMass q (fun ω => (x ω, y ω, c ω)) z) :
    0 < conditionalProductReference q x y c z := by
  classical
  obtain ⟨ω, _, hω⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => by
    split_ifs
    · exact hq ω
    · exact le_rfl)).mp hz
  split_ifs at hω with heq
  · have hx := fiber_mass_pos q hq (fun v => (x v, c v)) ω hω
    have hy := fiber_mass_pos q hq (fun v => (y v, c v)) ω hω
    have hc := fiber_mass_pos q hq c ω hω
    obtain ⟨hxz, hyz, hcz⟩ := Prod.mk.inj heq |>.imp_right Prod.mk.inj
    dsimp only [conditionalProductReference]
    rw [← hxz, ← hyz, ← hcz]
    exact div_pos (mul_pos hx hy) hc
  · exact False.elim (lt_irrefl 0 hω)

variable [Fintype X] [Fintype Y] [Fintype C]

/-- Conditional productization preserves total original probability,
including zero-mass coarse cells. -/
theorem conditionalProductReference_sum (q : Ω → ℝ) (hprob : ∑ ω, q ω = 1)
    (x : Ω → X) (y : Ω → Y) (c : Ω → C) :
    (∑ z, conditionalProductReference q x y c z) = 1 := by
  classical
  have hleft (k : C) :
      (∑ a : X, fiberMass q (fun ω => (x ω, c ω)) (a, k)) = fiberMass q c k := by
    simp only [fiberMass, Prod.mk.injEq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hc : c ω = k <;> simp [hc]
  have hright (k : C) :
      (∑ b : Y, fiberMass q (fun ω => (y ω, c ω)) (b, k)) = fiberMass q c k := by
    simp only [fiberMass, Prod.mk.injEq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hc : c ω = k <;> simp [hc]
  simp only [conditionalProductReference, Fintype.sum_prod_type]
  calc
    _ = ∑ k : C, ∑ a : X, ∑ b : Y,
        fiberMass q (fun ω => (x ω, c ω)) (a, k) *
          fiberMass q (fun ω => (y ω, c ω)) (b, k) / fiberMass q c k := by
      rw [show (∑ a : X, ∑ b : Y, ∑ k : C,
        fiberMass q (fun ω => (x ω, c ω)) (a, k) *
          fiberMass q (fun ω => (y ω, c ω)) (b, k) / fiberMass q c k) =
          ∑ a : X, ∑ k : C, ∑ b : Y,
        fiberMass q (fun ω => (x ω, c ω)) (a, k) *
          fiberMass q (fun ω => (y ω, c ω)) (b, k) / fiberMass q c k from
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
      exact Finset.sum_comm
    _ = ∑ k : C, fiberMass q c k := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hleft, hright]
      by_cases hz : fiberMass q c k = 0
      · simp only [hz, mul_zero, div_zero]
      · field_simp
    _ = 1 := by rw [fiberMass_sum, hprob]

variable [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass X]
  [MeasurableSingletonClass Y] [MeasurableSingletonClass C]

/-- Conditional information is exactly the relative entropy from the
product reference on the observed point/line/coarse-cell alphabet. -/
theorem conditional_information_eq_relative_entropy (q : Ω → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hprob : ∑ ω, q ω = 1)
    (x : Ω → X) (y : Ω → Y) (c : Ω → C) :
    information (tableMeasure q) x y c =
      relativeEntropy (conditionalProductReference q x y c)
        (fiberMass q (fun ω => (x ω, y ω, c ω))) := by
  classical
  rw [information_table_eq_sum q hq hprob x y c]
  unfold relativeEntropy
  rw [fiber_sum_mul]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hzero : q ω = 0
  · simp only [hzero, zero_mul]
  have hpos : 0 < q ω := lt_of_le_of_ne (hq ω) (Ne.symm hzero)
  have hxyz := fiber_mass_pos q hq (fun v => (x v, y v, c v)) ω hpos
  have hx := fiber_mass_pos q hq (fun v => (x v, c v)) ω hpos
  have hy := fiber_mass_pos q hq (fun v => (y v, c v)) ω hpos
  have hc := fiber_mass_pos q hq c ω hpos
  dsimp only [conditionalProductReference]
  rw [Real.log_div (mul_pos hxyz hc).ne' (mul_pos hx hy).ne',
    Real.log_mul hxyz.ne' hc.ne',
    Real.log_div (mul_pos hx hy).ne' hc.ne']
  ring


end

/-- A later law is compared to the FULL ORIGINAL conditional product.
The two marginal changes are paid explicitly; the original parent change
is subtracted. No retained marginal replaces an original reference. -/
theorem original_conditional_product_relative_entropy_identity
    {Ω X Y C : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype C]
    [DecidableEq X] [DecidableEq Y] [DecidableEq C]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass C]
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hprob : ∑ ω, q ω = 1) (hsupport : ∀ ω, 0 < q ω → 0 < p ω)
    (x : Ω → X) (y : Ω → Y) (c : Ω → C) :
    relativeEntropy (conditionalProductReference p x y c)
        (fiberMass q (fun ω => (x ω, y ω, c ω))) =
      information (tableMeasure q) x y c +
        relativeEntropy (fiberMass p (fun ω => (x ω, c ω)))
          (fiberMass q (fun ω => (x ω, c ω))) +
        relativeEntropy (fiberMass p (fun ω => (y ω, c ω)))
          (fiberMass q (fun ω => (y ω, c ω))) -
        relativeEntropy (fiberMass p c) (fiberMass q c) := by
  classical
  rw [conditional_information_eq_relative_entropy q hq hprob x y c]
  unfold relativeEntropy
  rw [fiber_sum_mul, fiber_sum_mul, fiber_sum_mul, fiber_sum_mul, fiber_sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hzero : q ω = 0
  · simp only [hzero, zero_mul, add_zero, sub_zero]
  have hqω : 0 < q ω := lt_of_le_of_ne (hq ω) (Ne.symm hzero)
  have hpω := hsupport ω hqω
  have hpx := fiber_mass_pos p hp (fun v => (x v, c v)) ω hpω
  have hpy := fiber_mass_pos p hp (fun v => (y v, c v)) ω hpω
  have hpc := fiber_mass_pos p hp c ω hpω
  have hqx := fiber_mass_pos q hq (fun v => (x v, c v)) ω hqω
  have hqy := fiber_mass_pos q hq (fun v => (y v, c v)) ω hqω
  have hqc := fiber_mass_pos q hq c ω hqω
  simp only [conditionalProductReference]
  rw [Real.log_div (mul_pos hpx hpy).ne' hpc.ne', Real.log_mul hpx.ne' hpy.ne',
    Real.log_div (mul_pos hqx hqy).ne' hqc.ne', Real.log_mul hqx.ne' hqy.ne']
  ring

/-- A normalized later law dominated by K times the original law pays at
most TWO log K beyond its own conditional information when compared to the
ORIGINAL conditional product. This applies after a retained profile event. -/
theorem original_conditional_product_relative_entropy_le
    {Ω X Y C : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype C]
    [DecidableEq X] [DecidableEq Y] [DecidableEq C]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass C]
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpProb : ∑ ω, p ω = 1) (hqProb : ∑ ω, q ω = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * p ω)
    (x : Ω → X) (y : Ω → Y) (c : Ω → C) :
    relativeEntropy (conditionalProductReference p x y c)
        (fiberMass q (fun ω => (x ω, y ω, c ω))) ≤
      information (tableMeasure q) x y c + 2 * Real.log K := by
  have hs : ∀ ω, 0 < q ω → 0 < p ω := by
    intro ω hω
    have hh := hdom ω
    nlinarith only [hh, hω, hK]
  have hKL := relativeEntropy_le_log_of_domination p q hp hq hqProb hK hdom
  have hx := (relativeEntropy_data_processing p q hp hq hs (fun ω => (x ω, c ω))).trans hKL
  have hy := (relativeEntropy_data_processing p q hp hq hs (fun ω => (y ω, c ω))).trans hKL
  have hc := relativeEntropy_nonneg (fiberMass p c) (fiberMass q c)
    (fiberMass_nonneg p hp c) (fiberMass_nonneg q hq c)
    (by rw [fiberMass_sum, hpProb]) (by rw [fiberMass_sum, hqProb])
    (fiberMass_support p q hp hq hs c)
  rw [original_conditional_product_relative_entropy_identity p q hp hq hqProb hs x y c]
  linarith only [hx, hy, hc]


theorem original_observation_event_mass {Ω A : Type*} [Fintype Ω]
    (q : Ω → ℝ) (f : Ω → A) (E : Finset A) :
    (∑ a ∈ E, fiberMass q f a) = ∑ ω, if f ω ∈ E then q ω else 0 := by
  simpa only [fiberMass, Finset.sum_filter] using
    Finset.sum_fiberwise_eq_sum_filter Finset.univ E f q


/-- An event with small ORIGINAL conditional-product mass forces information
under every dominated later law. The original exceptional mass is multiplied
by the domination constant; changing both marginals costs only `2 log K`. -/
theorem conditional_information_lower_of_original_event
    {Ω X Y C : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype C]
    [DecidableEq X] [DecidableEq Y] [DecidableEq C]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass C]
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpProb : ∑ ω, p ω = 1) (hqProb : ∑ ω, q ω = 1)
    {K ε θ : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * p ω)
    (hsmall : K * ε < 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (x : Ω → X) (y : Ω → Y) (c : Ω → C) (E : Finset (X × Y × C))
    (hbad : (∑ ω, if (x ω, y ω, c ω) ∉ E then p ω else 0) ≤ ε)
    (href : (∑ z ∈ E, conditionalProductReference p x y c z) ≤ θ) :
    (1 - K * ε) * -Real.log θ - 2 * Real.log K - Real.log 2 ≤
      information (tableMeasure q) x y c := by
  let f : Ω → X × Y × C := fun ω => (x ω, y ω, c ω)
  have hs : ∀ ω, 0 < q ω → 0 < p ω := by
    intro ω hω
    have hh := hdom ω
    nlinarith only [hh, hω, hK]
  have hbadq : (∑ ω, if f ω ∉ E then q ω else 0) ≤ K * ε := by
    calc
      _ ≤ ∑ ω, K * (if f ω ∉ E then p ω else 0) := by
        apply Finset.sum_le_sum
        intro ω _
        by_cases hω : f ω ∉ E
        · simp only [hω, ite_true]
          exact hdom ω
        · simp only [hω, ite_false, mul_zero, le_refl]
      _ = K * (∑ ω, if f ω ∉ E then p ω else 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ K * ε := mul_le_mul_of_nonneg_left hbad hK.le
  have hsplit : (∑ ω, if f ω ∈ E then q ω else 0) +
      (∑ ω, if f ω ∉ E then q ω else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    convert hqProb using 1
    apply Finset.sum_congr rfl
    intro ω _
    split_ifs <;> simp_all only [add_zero, zero_add]
  have hret : 1 - K * ε ≤ ∑ z ∈ E, fiberMass q f z := by
    calc
      _ ≤ ∑ ω, if f ω ∈ E then q ω else 0 := by linarith only [hsplit, hbadq]
      _ = _ := by
        convert (original_observation_event_mass q f E).symm using 1 <;> congr 1
        funext ω
        by_cases hω : f ω ∈ E <;> simp only [hω, ite_true, ite_false]
  have hqE : 0 < ∑ z ∈ E, fiberMass q f z := lt_of_lt_of_le (by linarith only [hsmall]) hret
  have hsupport : ∀ z, 0 < fiberMass q f z →
      0 < conditionalProductReference p x y c z := by
    intro z hz
    exact conditionalProductReference_pos p hp x y c z
      (fiberMass_support p q hp hq hs f z hz)
  have hpE : 0 < ∑ z ∈ E, conditionalProductReference p x y c z := by
    obtain ⟨z, hz, hqz⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun z _ => fiberMass_nonneg q hq f z)).mp hqE
    exact (hsupport z hqz).trans_le (Finset.single_le_sum
      (fun z _ => conditionalProductReference_nonneg p hp x y c z) hz)
  have hcost := event_neg_log_mass_le_relative_entropy
    (conditionalProductReference p x y c) (fiberMass q f)
    (conditionalProductReference_nonneg p hp x y c) (fiberMass_nonneg q hq f)
    (conditionalProductReference_sum p hpProb x y c).le
    (by rw [fiberMass_sum, hqProb]) hsupport E
  have hKL := original_conditional_product_relative_entropy_le p q hp hq hpProb hqProb hK hdom x y c
  have hlog : 0 ≤ -Real.log θ := neg_nonneg.mpr (Real.log_nonpos hθ.le hθ1)
  have hbound : (1 - K * ε) * -Real.log θ ≤
      (∑ z ∈ E, fiberMass q f z) * -Real.log (∑ z ∈ E, conditionalProductReference p x y c z) :=
    (mul_le_mul_of_nonneg_right hret hlog).trans
      (mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hpE href)) hqE.le)
  dsimp only [f] at hcost hbound
  linarith only [hbound, hcost, hKL]

/-- A small exceptional mass for the ORIGINAL likelihood ratio supplies the
event used above. The event and all its reference marginals are fixed before
the dominated law is chosen. -/
theorem conditional_information_lower_of_original_likelihood
    {Ω X Y C : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype C]
    [DecidableEq X] [DecidableEq Y] [DecidableEq C]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass C]
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpProb : ∑ ω, p ω = 1) (hqProb : ∑ ω, q ω = 1)
    {K ε θ : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * p ω)
    (hsmall : K * ε < 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (x : Ω → X) (y : Ω → Y) (c : Ω → C)
    (hbad : (∑ ω, if θ * fiberMass p (fun v => (x v, y v, c v)) (x ω, y ω, c ω) <
        conditionalProductReference p x y c (x ω, y ω, c ω) then p ω else 0) ≤ ε) :
    (1 - K * ε) * -Real.log θ - 2 * Real.log K - Real.log 2 ≤
      information (tableMeasure q) x y c := by
  let f : Ω → X × Y × C := fun ω => (x ω, y ω, c ω)
  let E := Finset.univ.filter (fun z => conditionalProductReference p x y c z ≤ θ * fiberMass p f z)
  apply conditional_information_lower_of_original_event p q hp hq hpProb hqProb
    hK hdom hsmall hθ hθ1 x y c E
  · simpa only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hbad
  · calc
      _ ≤ ∑ z ∈ E, θ * fiberMass p f z := Finset.sum_le_sum
        (fun z hz => (Finset.mem_filter.mp hz).2)
      _ = θ * (∑ z ∈ E, fiberMass p f z) := (Finset.mul_sum _ _ _).symm
      _ ≤ θ * (∑ z, fiberMass p f z) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
          (fun z _ _ => fiberMass_nonneg p hp f z)) hθ.le
      _ = θ := by rw [fiberMass_sum, hpProb, mul_one]


/-- A window information lower bound forces chart-point entropy. The two
geometric losses are the ambiguity of the spatial parent inside a chart
cell, and that of the window line after the tube/chart/parent are known.
The coarse information is the ACTUAL information, on the same law. -/
theorem rectangle_chart_entropy_transfer
    {Ω A B G Z W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace G]
    [MeasurableSpace Z] [MeasurableSpace W]
    [Fintype A] [Fintype B] [Fintype G] [Fintype Z] [Fintype W]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] [MeasurableSingletonClass G]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass W]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω → A) (b : Ω → B) (g : Ω → G) (z : Ω → Z) (w : Ω → W)
    (ha : Measurable a) (hb : Measurable b) (hg : Measurable g)
    (hz : Measurable z) (hw : Measurable w)
    (decode : B → A) (hdecode : ∀ ω, decode (b ω) = a ω) :
    entropy μ a + information μ w b a ≤
      conditional μ z g + mutualInformation μ g b +
        conditional μ a (fun ω => (g ω, z ω)) +
        conditional μ w (fun ω => (g ω, z ω, a ω)) := by
  have hsub := entropy_submodular μ (hg.prodMk hz) hb (hw.prodMk ha)
  have hdrop := entropy_comp_le μ ((hg.prodMk hz).prodMk (hb.prodMk (hw.prodMk ha)))
    (fun v : (G × Z) × B × W × A => (v.1.1, v.2.1))
  have hfirst : entropy μ (fun ω => ((g ω, z ω), w ω, a ω)) =
      entropy μ (fun ω => (w ω, g ω, z ω, a ω)) := by
    apply entropy_eq_of_maps μ ((hg.prodMk hz).prodMk (hw.prodMk ha))
      (hw.prodMk (hg.prodMk (hz.prodMk ha)))
      (fun v : (G × Z) × W × A => (v.2.1, v.1.1, v.1.2, v.2.2))
      (fun v : W × G × Z × A => ((v.2.1, v.2.2.1), v.1, v.2.2.2)) <;> intro ω <;> rfl
  have hba : entropy μ (fun ω => (b ω, a ω)) = entropy μ b := by
    apply entropy_eq_of_maps μ (hb.prodMk ha) hb Prod.fst (fun v => (v, decode v))
    · intro ω; rfl
    · intro ω; exact Prod.ext rfl (hdecode ω)
  have hwba : entropy μ (fun ω => (w ω, b ω, a ω)) =
      entropy μ (fun ω => (w ω, b ω)) := by
    apply entropy_eq_of_maps μ (hw.prodMk (hb.prodMk ha)) (hw.prodMk hb)
      (fun v : W × B × A => (v.1, v.2.1))
      (fun v : W × B => (v.1, v.2, decode v.2))
    · intro ω; rfl
    · intro ω; exact Prod.ext rfl (Prod.ext rfl (hdecode ω))
  have hsecond : entropy μ (fun ω => (b ω, w ω, a ω)) =
      entropy μ (fun ω => (w ω, b ω)) := by
    rw [entropy_swap_front μ hb hw ha, hwba]
  have hcycle : entropy μ (fun ω => (a ω, g ω, z ω)) =
      entropy μ (fun ω => (g ω, z ω, a ω)) := by
    apply entropy_eq_of_maps μ (ha.prodMk (hg.prodMk hz)) (hg.prodMk (hz.prodMk ha))
      (fun v : A × G × Z => (v.2.1, v.2.2, v.1))
      (fun v : G × Z × A => (v.2.2, v.1, v.2.1)) <;> intro ω <;> rfl
  rw [hfirst, hsecond] at hsub
  change entropy μ (fun ω => (g ω, b ω)) ≤
    entropy μ (fun ω => ((g ω, z ω), b ω, w ω, a ω)) at hdrop
  unfold conditional mutualInformation information
  rw [hba, hwba, hcycle, entropy_swap μ hz hg]
  linarith only [hsub, hdrop]


end Submission.Lib.BR3RobustInformation
