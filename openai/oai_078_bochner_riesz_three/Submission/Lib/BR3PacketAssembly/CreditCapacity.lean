/-
Adapted from: here:o033
Finite packet assembly developed by session x0111.
-/

import Submission.Lib.BR3PacketAssembly.AlmostEverywhere
import Submission.Lib.BR3PacketCut.IntersectionEntropy
import Submission.Lib.BR3PacketFinite.Prediction
import Submission.Lib.BR3PacketCut.OutgoingLaw

/-!
The capacity bound in the finite backward chain follows from the actual
incoming probability credit and velocity-grid geometry, even after mixing
classes. No separate conditional-credit hypothesis on a class is needed.
-/

open MeasureTheory ProbabilityTheory
open Submission.Lib.BR3PacketFinite Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketAssembly

open scoped Classical

variable {Ω W P ι : Type*} [Fintype Ω] [Fintype W] [Fintype P] [Fintype ι]
  [Nonempty W]
  [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace P]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass W] [MeasurableSingletonClass P]

/-- A fine velocity grid of dimension `d` inside a coarse cell wider by
`e^(-h)` has credit capacity `d*h`, plus the displayed rounding and incoming
errors. The pointwise credit and geometry are needed only on positive atoms. -/
theorem pointwise_credit_le_grid_capacity
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (fine : Ω → W) (coarse : Ω → P) (index : W → ι → ℤ)
    (hinj : Function.Injective index)
    (coordinate : Ω → ι → ℝ) (reference : P → ι → ℝ)
    {e u h C k α : ℝ} (he : 0 < e) (he1 : e < 1) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hcredit : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (fine v, coarse v)) (fine ω, coarse ω) ≤
        e ^ (k - α) * fiberMass p coarse (coarse ω))
    (hbin : ∀ ω, 0 < p ω → ∀ j,
      index (fine ω) j = ⌊coordinate ω j / e ^ u⌋)
    (hgeometry : ∀ ω, 0 < p ω → ∀ j,
      |coordinate ω j - reference (coarse ω) j| ≤ C * e ^ (u - h)) :
    k ≤ (Fintype.card ι : ℝ) * h + α +
      (Fintype.card ι : ℝ) * Real.log (2 * C + 5) / Real.log (1 / e) := by
  have := tableMeasure_probability p hp hpsum
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  let N := Nat.ceil (C * e ^ (-h))
  let predict (q : P) (j : ι) : ℤ := ⌊reference q j / e ^ u⌋
  have hscale : 0 < e ^ u := Real.rpow_pos_of_pos he u
  have hpow : C * e ^ (u - h) = (C * e ^ (-h)) * e ^ u := by
    rw [mul_assoc, ← Real.rpow_add he]
    congr 2
    ring
  have hbound : C * e ^ (u - h) ≤ (N : ℝ) * e ^ u := by
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hscale.le
  have herror : ∀ᵐ ω ∂tableMeasure p, ∀ j,
      |index (fine ω) j - predict (coarse ω) j| ≤ ((N + 1 : ℕ) : ℤ) := by
    filter_upwards [Information.tableMeasure_ae_positive p hp] with ω hω
    intro j
    rw [hbin ω hω j]
    simpa only [predict, Nat.cast_add, Nat.cast_one] using
      scaled_floor_prediction_error hscale ((hgeometry ω hω j).trans hbound)
  have hupper := Submission.Lib.BR3PacketCut.Information.conditional_le_log_of_vector_prediction
    (tableMeasure p) fine coarse index hinj predict (N + 1) herror
  have hround := Submission.Lib.BR3PacketCut.Information.rounded_grid_log_bound he he1.le hh hC
  have hdimension : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hcost := mul_le_mul_of_nonneg_left hround hdimension
  have hlower := conditional_ge_credit p hp hpsum fine coarse he he1 hcredit
  have htotal : (k - α) * Real.log (1 / e) ≤
      (Fintype.card ι : ℝ) * (h * Real.log (1 / e) + Real.log (2 * C + 5)) :=
    ((le_div_iff₀ hell).mp hlower).trans (hupper.trans hcost)
  have hfinal : k - ((Fintype.card ι : ℝ) * h + α) ≤
      (Fintype.card ι : ℝ) * Real.log (2 * C + 5) / Real.log (1 / e) :=
    (le_div_iff₀ hell).mpr (by nlinarith [htotal])
  linarith

section ReturnedLaw

variable {J T : Type*} [Fintype J] [Fintype T]
  [DecidableEq J] [DecidableEq T] [DecidableEq P] [DecidableEq W]
  [MeasurableSpace J] [MeasurableSpace T]
  [MeasurableSingletonClass J] [MeasurableSingletonClass T]

/-- The actual uniform law on the doubly subdivided classes carries its
pointwise credit and has the geometric credit capacity. Both conclusions
hold after mixing over the genuine current class marginal. -/
theorem returned_uniform_law_and_grid_capacity
    {base : ℕ} (hbase : 1 < base)
    (pi : J → ℝ) (hpi : ∀ j, 0 ≤ pi j) (hprob : ∑ j, pi j = 1)
    (F : J → Finset T) (coarse : J → T → P) (fine : J → T → W)
    (a : J → ℕ) (b : ℕ)
    (hne : ∀ j, 0 < pi j →
      (Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass
        base (F j) (coarse j) (fine j) (a j) b).Nonempty)
    (index : W → ι → ℤ) (hinj : Function.Injective index)
    (coordinate : J → T → ι → ℝ) (reference : P → ι → ℝ)
    {e u h C : ℝ} (he : 0 < e) (he1 : e < 1) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hbin : ∀ j t, 0 < pi j →
      t ∈ Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass
        base (F j) (coarse j) (fine j) (a j) b →
      ∀ i, index (fine j t) i = ⌊coordinate j t i / e ^ u⌋)
    (hgeometry : ∀ j t, 0 < pi j →
      t ∈ Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass
        base (F j) (coarse j) (fine j) (a j) b →
      ∀ i, |coordinate j t i - reference (coarse j t) i| ≤ C * e ^ (u - h)) :
    let step := Real.log (base : ℝ) / Real.log (1 / e)
    ∃ mu : J → T → ℝ,
      (∀ j t, 0 ≤ mu j t) ∧ (∀ j, ∑ t, mu j t = pi j) ∧
      (∑ j, ∑ t, mu j t) = 1 ∧
      (∀ p w,
        (∑ j, ∑ t, if coarse j t = p ∧ fine j t = w then mu j t else 0) ≤
          e ^ ((b : ℝ) * step - step) *
            (∑ j, ∑ t, if coarse j t = p then mu j t else 0)) ∧
      (b : ℝ) * step ≤ (Fintype.card ι : ℝ) * h + step +
        (Fintype.card ι : ℝ) * Real.log (2 * C + 5) / Real.log (1 / e) := by
  classical
  let classes (j : J) := Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass
    base (F j) (coarse j) (fine j) (a j) b
  obtain ⟨mu, hdef, hnn, hrow, hsum, hraw⟩ :=
    Submission.Lib.BR3PacketCut.exists_returned_uniform_credit_law hbase pi hpi hprob
      F coarse fine a b hne
  let q : J × T → ℝ := fun x => mu x.1 x.2
  have hq : ∀ x, 0 ≤ q x := fun x => hnn x.1 x.2
  have hqsum : ∑ x, q x = 1 := by simpa [q, Fintype.sum_prod_type] using hsum
  have hsupp (x : J × T) (hx : 0 < q x) : 0 < pi x.1 ∧ x.2 ∈ classes x.1 := by
    have hd := hdef x.1 x.2
    change mu x.1 x.2 =
      Submission.Lib.BR3PacketCredit.uniformCandidateLaw pi id classes x.1 x.2 at hd
    change 0 < mu x.1 x.2 at hx
    rw [hd] at hx
    by_cases hm : x.2 ∈ classes x.1
    · have hc : (0 : ℝ) < (classes x.1).card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hm⟩)
      exact ⟨(div_pos_iff_of_pos_right hc).mp
        (by simpa [Submission.Lib.BR3PacketCredit.uniformCandidateLaw, hm] using hx), hm⟩
    · simp [Submission.Lib.BR3PacketCredit.uniformCandidateLaw, hm] at hx
  let step := Real.log (base : ℝ) / Real.log (1 / e)
  have hbaser : 0 < (base : ℝ) := by exact_mod_cast (by omega : 0 < base)
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hratio : (base : ℝ) / (base : ℝ) ^ b = e ^ ((b : ℝ) * step - step) := by
    apply Real.log_injOn_pos (div_pos hbaser (pow_pos hbaser b)) (Real.rpow_pos_of_pos he _)
    rw [Real.log_div hbaser.ne' (pow_pos hbaser b).ne', Real.log_pow, Real.log_rpow he]
    have hloge : Real.log e = -Real.log (1 / e) := by simp [one_div]
    rw [hloge]
    dsimp [step]
    field_simp [hell.ne']
    ring
  have hpoint : ∀ x, 0 < q x →
      fiberMass q (fun y => (fine y.1 y.2, coarse y.1 y.2))
        (fine x.1 x.2, coarse x.1 x.2) ≤
      e ^ ((b : ℝ) * step - step) *
        fiberMass q (fun y => coarse y.1 y.2) (coarse x.1 x.2) := by
    intro x _
    have hbnd := hraw (coarse x.1 x.2) (fine x.1 x.2)
    rw [hratio] at hbnd
    simpa only [fiberMass, Fintype.sum_prod_type, Prod.mk.injEq, q, and_comm] using hbnd
  have hcap := pointwise_credit_le_grid_capacity q hq hqsum
    (fun x => fine x.1 x.2) (fun x => coarse x.1 x.2) index hinj
    (fun x => coordinate x.1 x.2) reference he he1 hh hC hpoint
    (fun x hx => hbin x.1 x.2 (hsupp x hx).1 (hsupp x hx).2)
    (fun x hx => hgeometry x.1 x.2 (hsupp x hx).1 (hsupp x hx).2)
  refine ⟨mu, hnn, hrow, hsum, ?_, hcap⟩
  intro p w
  rw [← hratio]
  exact hraw p w

end ReturnedLaw

end Submission.Lib.BR3PacketAssembly
