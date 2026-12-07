import Submission.Lib.BR3PacketFinite.InformationRepayment
import Submission.Lib.BR3Packet.LogSum

/-!
Finite relative entropy and the cost of conditioning a conditional product.
All zero-probability summands are kept, with positivity required only on the
positive support of the compared law.
-/

open MeasureTheory ProbabilityTheory

namespace Submission.Lib.BR3PacketFinite.Information

open scoped BigOperators Classical

/-- The finite relative entropy of `q` with respect to `p` on their common
alphabet. Applications require the positive support of `q` to lie in that of `p`. -/
noncomputable def relativeEntropy {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  ∑ ω, q ω * (Real.log (q ω) - Real.log (p ω))

/-- Homogeneous log-sum, with no positive-mass requirement for the fiber. -/
theorem homogeneous_log_sum {Ω : Type*} (s : Finset Ω) (p q : Ω → ℝ)
    (hp : ∀ ω ∈ s, 0 ≤ p ω) (hq : ∀ ω ∈ s, 0 ≤ q ω)
    (hsupport : ∀ ω ∈ s, 0 < q ω → 0 < p ω) :
    (∑ ω ∈ s, q ω) * (Real.log (∑ ω ∈ s, q ω) - Real.log (∑ ω ∈ s, p ω)) ≤
      ∑ ω ∈ s, q ω * (Real.log (q ω) - Real.log (p ω)) := by
  let Q := ∑ ω ∈ s, q ω
  have hQ : 0 ≤ Q := Finset.sum_nonneg hq
  rcases hQ.eq_or_lt with hzero | hpos
  · have hz : ∀ ω ∈ s, q ω = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg hq).mp hzero.symm
    simp only [show (∑ ω ∈ s, q ω) = 0 from hzero.symm, zero_mul]
    exact Finset.sum_nonneg fun ω hω => by rw [hz ω hω, zero_mul]
  have hpsum : ∑ ω ∈ s, q ω / Q = 1 := by
    rw [← Finset.sum_div]
    exact div_self hpos.ne'
  have hP : 0 < ∑ ω ∈ s, p ω := by
    obtain ⟨ω, hω, hqω⟩ := (Finset.sum_pos_iff_of_nonneg hq).mp hpos
    exact (hsupport ω hω hqω).trans_le (Finset.single_le_sum hp hω)
  have hg := Submission.Lib.BR3Packet.finite_log_sum_le s (fun ω => q ω / Q) p
    (fun ω hω => div_nonneg (hq ω hω) hpos.le) hpsum hp
    (fun ω hω hqω => hsupport ω hω (((div_pos_iff.mp hqω).resolve_right
      (fun h => (not_lt_of_ge hpos.le h.2))).1)) hP
  have hg' := mul_le_mul_of_nonneg_left hg hpos.le
  have hid : Q * (∑ ω ∈ s, (q ω / Q) *
      (Real.log (p ω) - Real.log (q ω / Q))) =
      Q * Real.log Q - ∑ ω ∈ s, q ω * (Real.log (q ω) - Real.log (p ω)) := by
    rw [Finset.mul_sum]
    have hpoint (ω : Ω) (hω : ω ∈ s) :
        Q * ((q ω / Q) * (Real.log (p ω) - Real.log (q ω / Q))) =
          q ω * Real.log Q - q ω * (Real.log (q ω) - Real.log (p ω)) := by
      rcases (hq ω hω).eq_or_lt with hz | hqω
      · simp [← hz]
      · rw [Real.log_div hqω.ne' hpos.ne']
        field_simp
        ring
    rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hid] at hg'
  change Q * (Real.log Q - Real.log (∑ ω ∈ s, p ω)) ≤ _
  linarith

variable {Ω S T U : Type*} [Fintype Ω] [Fintype S] [Fintype T] [Fintype U]

theorem relativeEntropy_nonneg (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpsum : ∑ ω, p ω = 1) (hqsum : ∑ ω, q ω = 1)
    (hsupport : ∀ ω, 0 < q ω → 0 < p ω) :
    0 ≤ relativeEntropy p q := by
  have h := homogeneous_log_sum Finset.univ p q
    (fun ω _ => hp ω) (fun ω _ => hq ω) (fun ω _ => hsupport ω)
  simpa [relativeEntropy, hpsum, hqsum] using h

theorem relativeEntropy_le_log_of_domination (p q : Ω → ℝ)
    (_hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω) (hqsum : ∑ ω, q ω = 1)
    {L : ℝ} (hL : 0 < L) (hbound : ∀ ω, q ω ≤ L * p ω) :
    relativeEntropy p q ≤ Real.log L := by
  have hpoint (ω : Ω) :
      q ω * (Real.log (q ω) - Real.log (p ω)) ≤ q ω * Real.log L := by
    rcases (hq ω).eq_or_lt with hz | hpos
    · simp [← hz]
    · have hpω : 0 < p ω := by nlinarith [hbound ω]
      have hlog := Real.log_le_log hpos (hbound ω)
      rw [Real.log_mul hL.ne' hpω.ne'] at hlog
      exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
  have h := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hpoint ω
  simpa only [relativeEntropy, ← Finset.sum_mul, hqsum, one_mul] using h

omit [Fintype S] in
theorem fiberMass_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → S) (s : S) :
    0 ≤ fiberMass p X s := by
  unfold fiberMass
  exact Finset.sum_nonneg fun ω _ => by split_ifs; exact hp ω; exact le_rfl

theorem fiberMass_sum (p : Ω → ℝ) (X : Ω → S) :
    (∑ s, fiberMass p X s) = ∑ ω, p ω := by
  simpa using fiber_sum_mul p X (fun _ => (1 : ℝ))

omit [Fintype S] in
theorem fiberMass_support (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hsupport : ∀ ω, 0 < q ω → 0 < p ω) (X : Ω → S) (s : S)
    (hs : 0 < fiberMass q X s) : 0 < fiberMass p X s := by
  unfold fiberMass at hs
  obtain ⟨ω, _, hω⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun ω (_ : ω ∈ (Finset.univ : Finset Ω)) => by
      split_ifs
      · exact hq ω
      · exact le_rfl)).mp hs
  split_ifs at hω with hX
  · simpa only [hX] using fiber_mass_pos p hp X ω (hsupport ω hω)
  · exact (lt_irrefl 0 hω).elim

omit [Fintype T] in
theorem fiberMass_comp (p : Ω → ℝ) (X : Ω → S) (f : S → T) (t : T) :
    fiberMass (fiberMass p X) f t = fiberMass p (f ∘ X) t := by
  have h := fiber_sum_mul p X (fun s => if f s = t then (1 : ℝ) else 0)
  simpa only [fiberMass, mul_ite, mul_one, mul_zero, Function.comp_def] using h

/-- Grouping labels cannot increase finite relative entropy. -/
theorem relativeEntropy_data_processing (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hsupport : ∀ ω, 0 < q ω → 0 < p ω) (X : Ω → S) :
    relativeEntropy (fiberMass p X) (fiberMass q X) ≤ relativeEntropy p q := by
  have hf (s : S) := homogeneous_log_sum (Finset.univ.filter (fun ω => X ω = s)) p q
    (fun ω _ => hp ω) (fun ω _ => hq ω) (fun ω _ => hsupport ω)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun s _ => hf s
  simp only [Finset.sum_filter] at hsum
  change relativeEntropy (fiberMass p X) (fiberMass q X) ≤
    ∑ s, ∑ ω, if X ω = s then q ω * (Real.log (q ω) - Real.log (p ω)) else 0 at hsum
  rw [Finset.sum_comm] at hsum
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, relativeEntropy] using hsum

section ConditionalProduct

variable [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass S]
  [MeasurableSingletonClass T] [MeasurableSingletonClass U]

/-- The relative-entropy chain identity with a conditionally product reference
law. Factorization is only needed on the positive support of the new law. -/
theorem information_eq_relativeEntropies_of_factorization (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω) (hqsum : ∑ ω, q ω = 1)
    (hsupport : ∀ ω, 0 < q ω → 0 < p ω)
    (X : Ω → S) (Y : Ω → T) (Z : Ω → U)
    (hfactor : ∀ ω, 0 < q ω →
      fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω) * fiberMass p Z (Z ω) =
        fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) *
          fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω)) :
    information (tableMeasure q) X Y Z =
      relativeEntropy (fiberMass p (fun v => (X v, Y v, Z v)))
          (fiberMass q (fun v => (X v, Y v, Z v))) -
        relativeEntropy (fiberMass p (fun v => (X v, Z v)))
          (fiberMass q (fun v => (X v, Z v))) -
        relativeEntropy (fiberMass p (fun v => (Y v, Z v)))
          (fiberMass q (fun v => (Y v, Z v))) +
        relativeEntropy (fiberMass p Z) (fiberMass q Z) := by
  have hpoint (ω : Ω) :
      q ω * Real.log
        (fiberMass q (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω) * fiberMass q Z (Z ω) /
          (fiberMass q (fun v => (X v, Z v)) (X ω, Z ω) *
            fiberMass q (fun v => (Y v, Z v)) (Y ω, Z ω))) =
      q ω * ((Real.log (fiberMass q (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω)) -
          Real.log (fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω))) -
        (Real.log (fiberMass q (fun v => (X v, Z v)) (X ω, Z ω)) -
          Real.log (fiberMass p (fun v => (X v, Z v)) (X ω, Z ω))) -
        (Real.log (fiberMass q (fun v => (Y v, Z v)) (Y ω, Z ω)) -
          Real.log (fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω))) +
        (Real.log (fiberMass q Z (Z ω)) - Real.log (fiberMass p Z (Z ω)))) := by
    rcases (hq ω).eq_or_lt with hz | hpos
    · simp [← hz]
    · have hpω := hsupport ω hpos
      have hpxyz := fiber_mass_pos p hp (fun v => (X v, Y v, Z v)) ω hpω
      have hpxz := fiber_mass_pos p hp (fun v => (X v, Z v)) ω hpω
      have hpyz := fiber_mass_pos p hp (fun v => (Y v, Z v)) ω hpω
      have hpz := fiber_mass_pos p hp Z ω hpω
      have hqxyz := fiber_mass_pos q hq (fun v => (X v, Y v, Z v)) ω hpos
      have hqxz := fiber_mass_pos q hq (fun v => (X v, Z v)) ω hpos
      have hqyz := fiber_mass_pos q hq (fun v => (Y v, Z v)) ω hpos
      have hqz := fiber_mass_pos q hq Z ω hpos
      have hlog := congrArg Real.log (hfactor ω hpos)
      rw [Real.log_mul hpxyz.ne' hpz.ne', Real.log_mul hpxz.ne' hpyz.ne'] at hlog
      rw [Real.log_div (mul_pos hqxyz hqz).ne' (mul_pos hqxz hqyz).ne',
        Real.log_mul hqxyz.ne' hqz.ne', Real.log_mul hqxz.ne' hqyz.ne']
      congr 1
      linarith
  rw [information_table_eq_sum q hq hqsum X Y Z]
  unfold relativeEntropy
  rw [fiber_sum_mul, fiber_sum_mul, fiber_sum_mul, fiber_sum_mul]
  simp_rw [hpoint]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Conditional dependence under a new law is paid for by its relative
entropy from the original conditional product law. -/
theorem information_le_relativeEntropy_of_factorization (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpsum : ∑ ω, p ω = 1) (hqsum : ∑ ω, q ω = 1)
    (hsupport : ∀ ω, 0 < q ω → 0 < p ω)
    (X : Ω → S) (Y : Ω → T) (Z : Ω → U)
    (hfactor : ∀ ω, 0 < q ω →
      fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω) * fiberMass p Z (Z ω) =
        fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) *
          fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω)) :
    information (tableMeasure q) X Y Z ≤ relativeEntropy p q := by
  have hid := information_eq_relativeEntropies_of_factorization p q hp hq hqsum hsupport
    X Y Z hfactor
  have hyz := relativeEntropy_nonneg (fiberMass p (fun ω => (Y ω, Z ω)))
    (fiberMass q (fun ω => (Y ω, Z ω)))
    (fiberMass_nonneg p hp _) (fiberMass_nonneg q hq _)
    (by rw [fiberMass_sum, hpsum]) (by rw [fiberMass_sum, hqsum])
    (fiberMass_support p q hp hq hsupport _)
  have hz := relativeEntropy_data_processing (fiberMass p (fun ω => (X ω, Z ω)))
    (fiberMass q (fun ω => (X ω, Z ω)))
    (fiberMass_nonneg p hp _) (fiberMass_nonneg q hq _)
    (fiberMass_support p q hp hq hsupport _) Prod.snd
  have hpz : fiberMass (fiberMass p (fun ω => (X ω, Z ω))) Prod.snd = fiberMass p Z := by
    funext z
    exact fiberMass_comp p (fun ω => (X ω, Z ω)) Prod.snd z
  have hqz : fiberMass (fiberMass q (fun ω => (X ω, Z ω))) Prod.snd = fiberMass q Z := by
    funext z
    exact fiberMass_comp q (fun ω => (X ω, Z ω)) Prod.snd z
  rw [hpz, hqz] at hz
  have hxyz := relativeEntropy_data_processing p q hp hq hsupport
    (fun ω => (X ω, Y ω, Z ω))
  linarith

/-- A density increase by at most `L` costs at most `log L` in conditional
dependence, when the reference law is a conditional product. -/
theorem information_le_log_of_factorization_domination (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpsum : ∑ ω, p ω = 1) (hqsum : ∑ ω, q ω = 1)
    {L : ℝ} (hL : 0 < L) (hbound : ∀ ω, q ω ≤ L * p ω)
    (X : Ω → S) (Y : Ω → T) (Z : Ω → U)
    (hfactor : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω) * fiberMass p Z (Z ω) =
        fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) *
          fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω)) :
    information (tableMeasure q) X Y Z ≤ Real.log L := by
  have hsupport (ω : Ω) (hω : 0 < q ω) : 0 < p ω := by nlinarith [hbound ω]
  exact (information_le_relativeEntropy_of_factorization p q hp hq hpsum hqsum hsupport
    X Y Z (fun ω hω => hfactor ω (hsupport ω hω))).trans
      (relativeEntropy_le_log_of_domination p q hp hq hqsum hL hbound)

/-- Conditioning a conditional product law on an event of probability `a`
introduces at most `log (1/a)` conditional dependence. -/
theorem conditional_product_event_information (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (A : Ω → Prop) [DecidablePred A]
    {a : ℝ} (ha : 0 < a) (hmass : (∑ ω, if A ω then p ω else 0) = a)
    (X : Ω → S) (Y : Ω → T) (Z : Ω → U)
    (hfactor : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω) * fiberMass p Z (Z ω) =
        fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) *
          fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω)) :
    information (tableMeasure (fun ω => if A ω then p ω / a else 0)) X Y Z ≤
      Real.log (1 / a) := by
  let q : Ω → ℝ := fun ω => if A ω then p ω / a else 0
  have hq (ω : Ω) : 0 ≤ q ω := by
    dsimp [q]
    split_ifs
    · exact div_nonneg (hp ω) ha.le
    · exact le_rfl
  have hqsum : ∑ ω, q ω = 1 := by
    have heq : q = fun ω => (if A ω then p ω else 0) / a := by
      funext ω
      dsimp [q]
      split_ifs <;> simp
    rw [heq, ← Finset.sum_div, hmass, div_self ha.ne']
  apply information_le_log_of_factorization_domination p q hp hq hpsum hqsum
    (one_div_pos.mpr ha) ?_ X Y Z hfactor
  intro ω
  dsimp [q]
  split_ifs
  · exact le_of_eq (by ring)
  · exact mul_nonneg (one_div_pos.mpr ha).le (hp ω)

/-- The conditional-product event bound in the precise information-increment
form used for prediction of the aperture normal. -/
theorem conditional_product_event_information_increment
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (A : Ω → Prop) [DecidablePred A]
    {a : ℝ} (ha : 0 < a) (hmass : (∑ ω, if A ω then p ω else 0) = a)
    (X : Ω → S) (Y : Ω → T) (D : Ω → V) (Z : Ω → U)
    (hfactor : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (D v, Y v, X v, Z v)) (D ω, Y ω, X ω, Z ω) *
          fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) =
        fiberMass p (fun v => (D v, X v, Z v)) (D ω, X ω, Z ω) *
          fiberMass p (fun v => (Y v, X v, Z v)) (Y ω, X ω, Z ω)) :
    information (tableMeasure (fun ω => if A ω then p ω / a else 0)) X Y
        (fun ω => (D ω, Z ω)) -
      information (tableMeasure (fun ω => if A ω then p ω / a else 0)) X Y Z ≤
        Real.log (1 / a) := by
  let q : Ω → ℝ := fun ω => if A ω then p ω / a else 0
  have hq (ω : Ω) : 0 ≤ q ω := by
    dsimp [q]
    split_ifs
    · exact div_nonneg (hp ω) ha.le
    · exact le_rfl
  have hqsum : ∑ ω, q ω = 1 := by
    have heq : q = fun ω => (if A ω then p ω else 0) / a := by
      funext ω
      dsimp [q]
      split_ifs <;> simp
    rw [heq, ← Finset.sum_div, hmass, div_self ha.ne']
  have := tableMeasure_probability q hq hqsum
  exact (information_increment_le_dependence (tableMeasure q)
    (X := X) (Y := Y) (D := D) (Z := Z)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete).trans
    (conditional_product_event_information p hp hpsum A ha hmass
      D Y (fun ω => (X ω, Z ω)) hfactor)

end ConditionalProduct

end Submission.Lib.BR3PacketFinite.Information
