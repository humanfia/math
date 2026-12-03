-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/EntropyRestriction.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/EntropyRestriction.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.EntropyChain
import Submission.Lib.BR3ApertureCoherence.FiniteConditioning

/-!
Stability of ordinary window information under a small change of law.
Unlike exact uniform grid entropies, the window information need not
have uniform atoms. The error is proportional to the removed mass and
the logarithm of the finite alphabet, with two binary entropy costs.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Transport (massEntropy)

private theorem negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases ha.eq_or_lt with ha | ha
  · simp [← ha]
  rcases hb.eq_or_lt with hb | hb
  · simp [← hb]
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_log ha (le_add_of_nonneg_right hb.le)) ha.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_log hb (le_add_of_nonneg_left ha.le)) hb.le
  simp only [Real.negMulLog_eq_neg]
  nlinarith only [h₁, h₂]

section Finite

variable {Ω S : Type*} [Fintype Ω] [Fintype S]
  [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass S]

private theorem entropy_probability_nonneg (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (X : Ω → S) :
    0 ≤ entropy (tableMeasure p) X := by
  have := tableMeasure_probability p hp hp1
  have h := conditional_nonneg (tableMeasure p) (X := X) (Y := fun _ => ())
    Measurable.of_discrete measurable_const
  rwa [Submission.Lib.BR3ApertureCoherence.conditional_const_eq_entropy
    (tableMeasure p) X Measurable.of_discrete] at h

/-- A mixture retains the first component's entropy with its actual
mass. Forgetting the mixture flag costs at most `log 2`. -/
theorem entropy_two_law_bounds (p q v : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω) (hv : ∀ ω, 0 ≤ v ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1) (hv1 : ∑ ω, v ω = 1)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hrδ : r + δ = 1)
    (hmixture : ∀ ω, p ω = r * q ω + δ * v ω) (X : Ω → S) :
    r * entropy (tableMeasure q) X ≤ entropy (tableMeasure p) X ∧
    entropy (tableMeasure p) X ≤ r * entropy (tableMeasure q) X +
      δ * Real.log (Fintype.card S) + Real.log 2 := by
  have hmass (x : S) : fiberMass p X x = r * fiberMass q X x + δ * fiberMass v X x := by
    classical
    unfold fiberMass
    simp_rw [hmixture, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro ω _
    split_ifs <;> ring
  have hc : r * massEntropy (fiberMass q X) + δ * massEntropy (fiberMass v X) ≤
      massEntropy (fiberMass p X) := by
    unfold massEntropy
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [hmass]
    exact Real.concaveOn_negMulLog.2
      (fiberMass_nonneg q hq X x) (fiberMass_nonneg v hv X x) hr hδ hrδ
  have hu : massEntropy (fiberMass p X) ≤
      r * massEntropy (fiberMass q X) + δ * massEntropy (fiberMass v X) +
        Real.negMulLog r + Real.negMulLog δ := by
    have h := sum_le_sum (s := (univ : Finset S)) (fun x _ =>
      negMulLog_add_le (mul_nonneg hr (fiberMass_nonneg q hq X x))
        (mul_nonneg hδ (fiberMass_nonneg v hv X x)))
    simp_rw [← hmass, Real.negMulLog_mul] at h
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul,
      fiberMass_sum, hq1, hv1] at h
    change massEntropy (fiberMass p X) ≤ _ at h
    convert h using 1 <;> (simp only [massEntropy]; ring)
  have hb := Submission.Lib.BR3Transport.massEntropy_le
    (fun b : Bool => if b then r else δ) (by intro b; cases b <;> assumption)
  simp only [massEntropy, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
    hrδ, one_mul, Real.negMulLog_one,
    add_zero, Fintype.card_bool, Nat.cast_ofNat] at hb
  have he (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
      entropy (tableMeasure w) X = massEntropy (fiberMass w X) :=
    Submission.Lib.BR3ApertureCoherence.entropy_table_eq_massEntropy w hw hw1 X
  rw [← he p hp hp1, ← he q hq hq1, ← he v hv hv1] at hc hu
  have hv0 := entropy_probability_nonneg v hv hv1 X
  have hvb := Submission.Lib.BR3PacketFinite.Information.entropy_le_log_card
    (tableMeasure v) X
  constructor
  · nlinarith only [hc, hv0, hδ]
  · nlinarith only [hu, hb, hvb, hδ]

/-- Domination by `1/(1-δ)` is enough for the two-law bounds; the law
need not be the literal normalized restriction of an event. -/
theorem entropy_bounds_of_near_domination (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hdom : ∀ ω, (1 - δ) * q ω ≤ p ω) (X : Ω → S) :
    (1 - δ) * entropy (tableMeasure q) X ≤ entropy (tableMeasure p) X ∧
    entropy (tableMeasure p) X - δ * Real.log (Fintype.card S) - Real.log 2 ≤
      (1 - δ) * entropy (tableMeasure q) X := by
  let v : Ω → ℝ := fun ω => (p ω - (1 - δ) * q ω) / δ
  have hv : ∀ ω, 0 ≤ v ω := fun ω => div_nonneg (sub_nonneg.mpr (hdom ω)) hδ.le
  have hv1 : ∑ ω, v ω = 1 := by
    dsimp only [v]
    rw [← sum_div, sum_sub_distrib, ← mul_sum, hp1, hq1, mul_one]
    field_simp
    ring
  have he := entropy_two_law_bounds p q v hp hq hv hp1 hq1 hv1
    (sub_nonneg.mpr hδ1.le) hδ.le (by ring)
    (fun ω => by dsimp only [v]; field_simp; ring) X
  constructor <;> linarith only [he.1, he.2]

end Finite

section Information

variable {Ω S T U : Type*} [Fintype Ω] [Fintype S] [Fintype T] [Fintype U]
  [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass S]
  [MeasurableSingletonClass T] [MeasurableSingletonClass U]

/-- A small original edge-mass loss preserves each ordinary window
information lower bound with an explicit finite-alphabet error. -/
theorem information_ge_of_near_domination (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hdom : ∀ ω, (1 - δ) * q ω ≤ p ω)
    (A : Ω → S) (B : Ω → T) (C : Ω → U) :
    information (tableMeasure p) A B C -
        δ * (Real.log (Fintype.card (S × U)) + Real.log (Fintype.card (T × U))) -
        2 * Real.log 2 ≤ information (tableMeasure q) A B C := by
  have hAC := (entropy_bounds_of_near_domination p q hp hq hp1 hq1 hδ hδ1 hdom
    (fun ω => (A ω, C ω))).2
  have hBC := (entropy_bounds_of_near_domination p q hp hq hp1 hq1 hδ hδ1 hdom
    (fun ω => (B ω, C ω))).2
  have hC := (entropy_bounds_of_near_domination p q hp hq hp1 hq1 hδ hδ1 hdom C).1
  have hABC := (entropy_bounds_of_near_domination p q hp hq hp1 hq1 hδ hδ1 hdom
    (fun ω => (A ω, B ω, C ω))).1
  have hs : information (tableMeasure p) A B C -
      δ * (Real.log (Fintype.card (S × U)) + Real.log (Fintype.card (T × U))) -
      2 * Real.log 2 ≤ (1 - δ) * information (tableMeasure q) A B C := by
    unfold information
    linarith only [hAC, hBC, hC, hABC]
  have := tableMeasure_probability q hq hq1
  have hn := information_nonneg (tableMeasure q) (X := A) (Y := B) (Z := C)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  nlinarith only [hs, hn, hδ]

end Information

section OriginalSource

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

variable {ρ η s d : ℝ} {N n : ℕ} {P : Finset Plane} {m : ℕ}
  {T : Plane → Finset Plane} [Nonempty (IΩ P T)]

local instance restrictionPairMSC : MeasurableSingletonClass (IΩ P T × IΩ P T) :=
  Prod.instMeasurableSingletonClass

omit [Nonempty (IΩ P T)] in
/-- The sparse caps control every canonical label alphabet through the
original incidence count. -/
theorem Source.log_incidence_card_le (h : Source ρ η s d N n P m T)
    (hρ : 0 < ρ) :
    Real.log (Fintype.card (IΩ P T) : ℝ) ≤
      (d + s + 2 * η) * Real.log (1 / ρ) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr h.cfg.2.2.2.2.1
  have hP : (0 : ℝ) < P.card := Nat.cast_pos.mpr h.cfg.1.card_pos
  have hT : ∀ x ∈ P, (T x).card = m := fun x hx => (h.cfg.2.2.2.2.2 x hx).1
  have he : (Fintype.card (IΩ P T) : ℝ) = (P.card : ℝ) * m := by
    simp only [IΩ, Fintype.card_coe, card_incPairs hT, Nat.cast_mul]
  rw [he, Real.log_mul hP.ne' hm.ne']
  have hp := Real.log_le_log hP h.point_cap
  have ht := Real.log_le_log hm h.pencil_cap
  rw [Real.log_rpow hρ] at hp ht
  simp only [one_div, Real.log_inv]
  linarith only [hp, ht]

/-- An original window estimate passes to a retained law with an error
depending only on the removed mass and original sparsity exponents. -/
theorem Source.retained_information_ge (h : Source ρ η s d N n P m T)
    (hρ : 0 < ρ) (q : IΩ P T → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {δ B : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hdom : ∀ ω, (1 - δ) * q ω ≤ unif P m)
    (A X C : IΩ P T → IΩ P T)
    (hB : B ≤ information (incLaw P T m) A X C) :
    B - 4 * δ * (d + s + 2 * η) * Real.log (1 / ρ) - 2 * Real.log 2 ≤
      information (tableMeasure q) A X C := by
  have hm := h.cfg.2.2.2.2.1
  have hT : ∀ x ∈ P, (T x).card = m := fun x hx => (h.cfg.2.2.2.2.2 x hx).1
  have he := information_ge_of_near_domination
    (fun _ : IΩ P T => unif P m) q (fun _ => (unif_pos h.cfg.1 hm).le) hq
    (sum_unif h.cfg.1 hm hT) hq1 hδ hδ1 hdom A X C
  have hcard : (0 : ℝ) < Fintype.card (IΩ P T) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Fintype.card_prod, Nat.cast_mul, Real.log_mul hcard.ne' hcard.ne'] at he
  have hs := h.log_incidence_card_le hρ
  change B ≤ information (tableMeasure (fun _ : IΩ P T => unif P m)) A X C at hB
  nlinarith only [he, hs, hB, hδ]

end OriginalSource

end Submission.Obl.br3_ren_wang.Narrow
