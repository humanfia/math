/-
Adapted from: here:o033
-/

import Submission.Lib.BR3PacketFinite.InformationRepayment
import Submission.Lib.BR3PacketCredit.Resampling
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere

/-!
Connect the explicit resampling table in BR3PacketCredit to the genuine
conditional-information API in BR3PacketFinite. Both packages are accepted.
-/

open MeasureTheory ProbabilityTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketAssembly

open scoped Classical

variable {Ω P G S T U V : Type*}
  [Fintype Ω] [Fintype P] [Fintype G]

noncomputable def resampledTable (p : Ω → ℝ) (coarse : Ω → P) (old : Ω → G)
    (z : Ω × G) : ℝ :=
  Submission.Lib.BR3PacketCredit.resampledLaw p coarse old z.1 z.2

omit [Fintype P] in
theorem resampledTable_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (coarse : Ω → P) (old : Ω → G) (z : Ω × G) :
    0 ≤ resampledTable p coarse old z :=
  (Submission.Lib.BR3PacketCredit.resampledLaw_spec p coarse old hp).1 z.1 z.2

omit [Fintype P] in
theorem resampledTable_sum (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (coarse : Ω → P) (old : Ω → G) :
    ∑ z, resampledTable p coarse old z = 1 := by
  have hrow := (Submission.Lib.BR3PacketCredit.resampledLaw_spec p coarse old hp).2.1
  simpa only [resampledTable, Fintype.sum_prod_type, hrow] using hpsum

omit [Fintype P] in
theorem fiberMass_old_of_row_sums {B : Type*} (q : Ω × G → ℝ) (p : Ω → ℝ)
    (hrow : ∀ ω, (∑ g, q (ω, g)) = p ω) (H : Ω → B) (b : B) :
    fiberMass q (fun z => H z.1) b = fiberMass p H b := by
  simp only [fiberMass, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hb : H ω = b
  · simpa only [hb, ite_true] using hrow ω
  · simp only [hb, ite_false, Finset.sum_const_zero]

omit [Fintype P] in
theorem resampledTable_old_fiber {B : Type*} (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (coarse : Ω → P) (old : Ω → G) (H : Ω → B) (b : B) :
    fiberMass (resampledTable p coarse old) (fun z => H z.1) b = fiberMass p H b :=
  fiberMass_old_of_row_sums _ _
    (Submission.Lib.BR3PacketCredit.resampledLaw_spec p coarse old hp).2.1 H b

omit [Fintype P] in
theorem resampledTable_new_fiber (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (coarse : Ω → P) (old : Ω → G) (c : P) (g : G) :
    fiberMass (resampledTable p coarse old) (fun z => (z.2, coarse z.1)) (g, c) =
      Submission.Lib.BR3Transport.fiberMass p (fun ω => (coarse ω, old ω)) (c, g) := by
  have h := (Submission.Lib.BR3PacketCredit.resampledLaw_spec p coarse old hp).2.2.1 c g
  unfold fiberMass
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ ω, if coarse ω = c then resampledTable p coarse old (ω, g) else 0 := by
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hc : coarse ω = c <;> simp [Prod.mk.injEq, hc]
    _ = _ := h

theorem fiberMass_of_injective {B : Type*} (p : Ω → ℝ) (H : Ω → B)
    (hinj : Function.Injective H) (ω : Ω) : fiberMass p H (H ω) = p ω := by
  simp [fiberMass, hinj.eq_iff]

section Information

variable [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace G]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass P] [MeasurableSingletonClass G]

/-- The newly resampled aperture is conditionally independent of the entire
old sample, given the coarse label. -/
theorem resampledTable_information_zero (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (coarse : Ω → P) (old : Ω → G) :
    information (tableMeasure (resampledTable p coarse old)) Prod.fst Prod.snd
      (fun z => coarse z.1) = 0 := by
  apply information_eq_zero_of_fiber_factorization _ (resampledTable_nonneg p hp coarse old)
    (resampledTable_sum p hp hpsum coarse old)
  intro z _
  have hxyz : fiberMass (resampledTable p coarse old)
      (fun v => (v.1, v.2, coarse v.1)) (z.1, z.2, coarse z.1) =
        resampledTable p coarse old z := by
    exact fiberMass_of_injective _ (fun v : Ω × G => (v.1, v.2, coarse v.1))
      (fun a b h => Prod.ext (congrArg (fun p : Ω × G × P => p.1) h)
        (congrArg (fun p : Ω × G × P => p.2.1) h)) z
  have hxp : fiberMass (resampledTable p coarse old)
      (fun v => (v.1, coarse v.1)) (z.1, coarse z.1) = p z.1 := by
    rw [resampledTable_old_fiber p hp coarse old
      (fun ω => (ω, coarse ω)) (z.1, coarse z.1)]
    exact fiberMass_of_injective p (fun ω => (ω, coarse ω))
      (fun a b h => congrArg Prod.fst h) z.1
  rw [hxyz, hxp, resampledTable_old_fiber p hp coarse old coarse (coarse z.1),
    resampledTable_new_fiber p hp coarse old]
  exact (Submission.Lib.BR3PacketCredit.resampledLaw_spec p coarse old hp).2.2.2.1 z.1 z.2

variable [Fintype S] [Fintype T] [Fintype U] [Fintype V]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V]
  [MeasurableSingletonClass S] [MeasurableSingletonClass T]
  [MeasurableSingletonClass U] [MeasurableSingletonClass V]

/-- Equality of finite marginal masses gives equality of their actual
pushforward measures, on possibly different augmented sample spaces. -/
theorem tableMeasure_map_eq_of_fibers
    {Ω' : Type*} [Fintype Ω'] [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']
    (p : Ω → ℝ) (q : Ω' → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (X : Ω → S) (Y : Ω' → S) (hfiber : ∀ s, fiberMass p X s = fiberMass q Y s) :
    (tableMeasure p).map X = (tableMeasure q).map Y := by
  apply Measure.ext_of_singleton
  intro s
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton s),
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton s),
    tableMeasure_apply p hp, tableMeasure_apply q hq]
  exact congrArg ENNReal.ofReal (hfiber s)

omit [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P] in
/-- Every old observable has its entire law preserved by the explicit table. -/
theorem resampling_old_map_eq (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (coarse : Ω → P) (old : Ω → G) (X : Ω → S) :
    (tableMeasure (resampledTable p coarse old)).map (fun z => X z.1) =
      (tableMeasure p).map X := by
  exact tableMeasure_map_eq_of_fibers _ _ (resampledTable_nonneg p hp coarse old) hp _ _
    (resampledTable_old_fiber p hp coarse old X)

/-- Every old entropy, including stochastic incoming-credit labels, is
unchanged by the actual augmented law. -/
theorem entropy_resampling_old (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (coarse : Ω → P) (old : Ω → G) (X : Ω → S) :
    entropy (tableMeasure (resampledTable p coarse old)) (fun z => X z.1) =
      entropy (tableMeasure p) X := by
  unfold entropy
  rw [resampling_old_map_eq p hp coarse old X]

theorem conditional_resampling_old (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (coarse : Ω → P) (old : Ω → G) (X : Ω → S) (Z : Ω → T) :
    conditional (tableMeasure (resampledTable p coarse old)) (fun z => X z.1)
      (fun z => Z z.1) = conditional (tableMeasure p) X Z := by
  unfold conditional
  rw [entropy_resampling_old p hp coarse old (fun ω => (X ω, Z ω)),
    entropy_resampling_old p hp coarse old Z]

/-- The new aperture and coarse label have exactly the old joint law. -/
theorem resampling_joint_map_eq (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (coarse : Ω → P) (old : Ω → G) :
    (tableMeasure (resampledTable p coarse old)).map (fun z => (z.2, coarse z.1)) =
      (tableMeasure p).map (fun ω => (old ω, coarse ω)) := by
  apply tableMeasure_map_eq_of_fibers _ _ (resampledTable_nonneg p hp coarse old) hp
  rintro ⟨g, c⟩
  rw [resampledTable_new_fiber p hp coarse old c g]
  unfold fiberMass Submission.Lib.BR3Transport.fiberMass
  apply Finset.sum_congr rfl
  intro ω _
  simp only [Prod.mk.injEq, and_comm]

/-- The resampled and old coarse joint laws agree even when both are regarded
on the augmented sample space. -/
theorem resampling_self_joint_map_eq (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (coarse : Ω → P) (old : Ω → G) :
    (tableMeasure (resampledTable p coarse old)).map (fun z => (z.2, coarse z.1)) =
      (tableMeasure (resampledTable p coarse old)).map (fun z => (old z.1, coarse z.1)) :=
  (resampling_joint_map_eq p hp coarse old).trans
    (resampling_old_map_eq p hp coarse old (fun ω => (old ω, coarse ω))).symm

omit [Fintype Ω] [MeasurableSingletonClass Ω] in
/-- Deterministic processing of the first observation cannot increase its
conditional information. -/
theorem information_comp_left_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → U} {Z : Ω → V}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (f : S → T) :
    information μ (f ∘ X) Y Z ≤ information μ X Y Z := by
  have hfx : Measurable (f ∘ X) := Measurable.of_discrete.comp hX
  have hp := entropy_comp_injective μ (hX.prodMk hZ)
    (fun p : S × V => (f p.1, p.1, p.2)) (by
      intro a b h
      exact Prod.ext (congrArg (fun p : T × S × V => p.2.1) h)
        (congrArg (fun p : T × S × V => p.2.2) h))
  have hdet : conditional μ (f ∘ X) (fun ω => (X ω, Z ω)) = 0 := by
    unfold conditional
    change entropy μ ((fun p : S × V => (f p.1, p.1, p.2)) ∘
      (fun ω => (X ω, Z ω))) - entropy μ (fun ω => (X ω, Z ω)) = 0
    rw [hp, sub_self]
  have hcmp := information_comparison μ hY hfx hX hZ
  rw [hdet, information_symm μ hY hfx hZ, information_symm μ hY hX hZ] at hcmp
  linarith

/-- In particular the new aperture is independent of every old particle
observable given its coarse label. -/
theorem resampled_observation_information_zero (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (coarse : Ω → P) (old : Ω → G) (X : Ω → S) :
    information (tableMeasure (resampledTable p coarse old)) (fun z => X z.1) Prod.snd
      (fun z => coarse z.1) = 0 := by
  have := tableMeasure_probability (resampledTable p coarse old)
    (resampledTable_nonneg p hp coarse old) (resampledTable_sum p hp hpsum coarse old)
  have hle := information_comp_left_le (tableMeasure (resampledTable p coarse old))
    (X := Prod.fst) (Y := Prod.snd) (Z := fun z => coarse z.1)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete X
  have hnonneg := information_nonneg (tableMeasure (resampledTable p coarse old))
    (X := fun z => X z.1) (Y := Prod.snd) (Z := fun z => coarse z.1)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  rw [resampledTable_information_zero p hp hpsum coarse old] at hle
  exact le_antisymm hle hnonneg

/-- The faithful information comparison for the actual resampling table.
The new aperture may have impossible zero-mass labels; its time identity is
proved almost everywhere from the explicit support provenance. -/
theorem resampling_information_before_credit_on_support
    {JType : Type*} [Fintype JType] [MeasurableSpace JType] [MeasurableSingletonClass JType]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (X : Ω → S) (D : Ω → T) (Y : Ω → G) (C : Ω → U)
    (F : Ω → V) (J : Ω → JType)
    (cD : T → U) (cG : G → U) (cFJ : V × JType → U) (f : S × U × JType → V)
    (hCD : ∀ ω, 0 < p ω → C ω = cD (D ω))
    (hCY : ∀ ω, 0 < p ω → C ω = cG (Y ω))
    (hCFJ : ∀ ω, 0 < p ω → C ω = cFJ (F ω, J ω))
    (hF : ∀ ω, 0 < p ω → F ω = f (X ω, C ω, J ω)) :
    let μ := tableMeasure (resampledTable p (fun ω => (F ω, J ω)) Y)
    information μ (fun z => X z.1) (fun z => D z.1) (fun z => (F z.1, J z.1)) -
        conditional μ (fun z => Y z.1) (fun z => (D z.1, C z.1, J z.1)) ≤
      information μ (fun z => X z.1) (fun z => D z.1) (fun z => J z.1) -
        information μ (fun z => X z.1) Prod.snd (fun z => J z.1) := by
  letI : DecidableEq (V × JType) := Classical.typeDecidableEq _
  let coarse : Ω → V × JType := fun ω => (F ω, J ω)
  let q := resampledTable p coarse Y
  have hq : ∀ z, 0 ≤ q z := resampledTable_nonneg p hp coarse Y
  have := tableMeasure_probability q hq (resampledTable_sum p hp hpsum coarse Y)
  have hposold (z : Ω × G) (hz : 0 < q z) : 0 < p z.1 := by
    apply hz.trans_le
    calc
      q z ≤ ∑ g, q (z.1, g) :=
        Finset.single_le_sum (fun g _ => hq (z.1, g)) (Finset.mem_univ z.2)
      _ = p z.1 := (Submission.Lib.BR3PacketCredit.resampledLaw_spec p coarse Y hp).2.1 z.1
  have hCFJae : ∀ᵐ z ∂tableMeasure q, C z.1 = cFJ (coarse z.1) := by
    filter_upwards [Information.tableMeasure_ae_positive q hq] with z hz
    exact hCFJ z.1 (hposold z hz)
  apply Information.information_before_credit_ae (tableMeasure q)
    (fun z => X z.1) (fun z => D z.1) Prod.snd (fun z => Y z.1)
    (fun z => C z.1) (fun z => F z.1) (fun z => J z.1) cD cG f
  · filter_upwards [Information.tableMeasure_ae_positive q hq] with z hz
    exact hCD z.1 (hposold z hz)
  · filter_upwards [Information.tableMeasure_ae_positive q hq] with z hz
    obtain ⟨ω', hp', hcoarse, hY⟩ :=
      (Submission.Lib.BR3PacketCredit.resampledLaw_spec p coarse Y hp).2.2.2.2 z.1 z.2 hz
    calc
      C z.1 = cFJ (coarse z.1) := hCFJ z.1 (hposold z hz)
      _ = cFJ (coarse ω') := congrArg cFJ hcoarse.symm
      _ = C ω' := (hCFJ ω' hp').symm
      _ = cG (Y ω') := hCY ω' hp'
      _ = cG z.2 := congrArg cG hY
  · filter_upwards [Information.tableMeasure_ae_positive q hq] with z hz
    exact hF z.1 (hposold z hz)
  · let R : G × (V × JType) → V × G × U × JType :=
      fun z => (z.2.1, z.1, cFJ z.2, z.2.2)
    have hm := congrArg (fun m : Measure (G × (V × JType)) => m.map R)
      (resampling_self_joint_map_eq p hp coarse Y)
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete] at hm
    have hleft : (tableMeasure q).map (fun z => (F z.1, z.2, C z.1, J z.1)) =
        (tableMeasure q).map (R ∘ fun z => (z.2, coarse z.1)) := by
      apply Measure.map_congr
      filter_upwards [hCFJae] with z hz
      simp only [Function.comp_apply, R, coarse]
      rw [hz]
    have hright : (tableMeasure q).map (fun z => (F z.1, Y z.1, C z.1, J z.1)) =
        (tableMeasure q).map (R ∘ fun z => (Y z.1, coarse z.1)) := by
      apply Measure.map_congr
      filter_upwards [hCFJae] with z hz
      simp only [Function.comp_apply, R, coarse]
      rw [hz]
    exact hleft.trans (hm.trans hright.symm)
  · exact resampled_observation_information_zero p hp hpsum coarse Y X

/-- The pointwise version remains available when labels were defined on a
carrier containing only compatible samples. -/
theorem resampling_information_before_credit
    {JType : Type*} [Fintype JType] [MeasurableSpace JType] [MeasurableSingletonClass JType]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (X : Ω → S) (D : Ω → T) (Y : Ω → G) (C : Ω → U)
    (F : Ω → V) (J : Ω → JType)
    (cD : T → U) (cG : G → U) (cFJ : V × JType → U) (f : S × U × JType → V)
    (hCD : ∀ ω, C ω = cD (D ω)) (hCY : ∀ ω, C ω = cG (Y ω))
    (hCFJ : ∀ ω, C ω = cFJ (F ω, J ω))
    (hF : ∀ ω, F ω = f (X ω, C ω, J ω)) :
    let μ := tableMeasure (resampledTable p (fun ω => (F ω, J ω)) Y)
    information μ (fun z => X z.1) (fun z => D z.1) (fun z => (F z.1, J z.1)) -
        conditional μ (fun z => Y z.1) (fun z => (D z.1, C z.1, J z.1)) ≤
      information μ (fun z => X z.1) (fun z => D z.1) (fun z => J z.1) -
        information μ (fun z => X z.1) Prod.snd (fun z => J z.1) :=
  resampling_information_before_credit_on_support p hp hpsum X D Y C F J cD cG cFJ f
    (fun ω _ => hCD ω) (fun ω _ => hCY ω) (fun ω _ => hCFJ ω) (fun ω _ => hF ω)

end Information

end Submission.Lib.BR3PacketAssembly
