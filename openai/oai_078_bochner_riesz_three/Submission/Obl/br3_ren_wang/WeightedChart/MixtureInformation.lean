-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/MixtureInformation.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FiberMixture
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsEntropy
import Submission.Lib.BR3PacketFinite.RelativeEntropy
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Incidence

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (lab lab_eq_iff)
open scoped Classical

/-- The accepted finite-count entropy and the measure entropy agree on
normalized finite tables. -/
theorem entropy_table_eq_finite_ent
    {Ω X : Type*} [Fintype Ω] [Fintype X]
    [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass X]
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1) (x : Ω → X) :
    entropy (tableMeasure q) x = Obs.ent q x := by
  simpa only [Obs.ent, mul_neg, sum_neg_distrib, fiberMass,
    Submission.Lib.BR3Transport.fiberMass] using entropy_table_expectation q hq hq1 x

/-- Exact averaging of conditional information, obtained from the
IMPORTED finite entropy disintegration theorem. Zero fibers contribute zero. -/
theorem finite_conditional_information_disintegration
    {Ω X Y B : Type*} [Fintype Ω] [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (x : Ω → X) (y : Ω → Y) (z : Ω → B) :
    Obs.condMutInf q x y z = ∑ b ∈ univ.image z,
      Submission.Lib.BR3Transport.fiberMass q z b * Obs.mutInf (Obs.condLaw q z b) x y := by
  have hassoc : Obs.ent q (fun ω => (x ω, y ω, z ω)) =
      Obs.ent q (fun ω => ((x ω, y ω), z ω)) :=
    Obs.ent_congr q _ _ (by intro ω v; simp only [Prod.mk.injEq, and_assoc])
  unfold Obs.condMutInf
  rw [hassoc, Obs.ent_pair_eq_add_sum_condLaw hq x z,
    Obs.ent_pair_eq_add_sum_condLaw hq y z,
    Obs.ent_pair_eq_add_sum_condLaw hq (fun ω => (x ω, y ω)) z]
  simp only [Obs.mutInf, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

/-- Measure-theoretic information on a normalized table is the same
finite conditional-information expression used by disintegration. -/
theorem information_table_eq_finite_condMutInf
    {Ω X Y B : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype B]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace B]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass B]
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    (x : Ω → X) (y : Ω → Y) (z : Ω → B) :
    information (tableMeasure q) x y z = Obs.condMutInf q x y z := by
  simp only [information, Obs.condMutInf, entropy_table_eq_finite_ent q hq hq1]
  simp only [Obs.ent, Submission.Lib.BR3Transport.fiberMass, Prod.mk.injEq]
  ring

/-- The analogous bridge for the normalized law of one tube. -/
theorem mutualInformation_table_eq_finite_mutInf
    {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    (x : Ω → X) (y : Ω → Y) :
    mutualInformation (tableMeasure q) x y = Obs.mutInf q x y := by
  simp only [mutualInformation, Obs.mutInf, entropy_table_eq_finite_ent q hq hq1]
  simp only [Obs.ent, Submission.Lib.BR3Transport.fiberMass, Prod.mk.injEq]

/-- Exact information of a mixture assembled on the ORIGINAL atoms.
Its conditional laws are the independently regularized tube laws, with
their original retained tube probabilities. No tube probability floor
or new source marginal is introduced. -/
theorem fiber_mixture_information
    {Ω B X Y : Type*} [Fintype Ω] [Fintype B] [Fintype X] [Fintype Y]
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass B]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (R : Finset Ω) (hR : R.Nonempty) (z : Ω → B) (x : Ω → X) (y : Ω → Y)
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    (hsupport : ∀ ω, 0 < q ω → ω ∈ R) (qz : B → Ω → ℝ)
    (hqz : ∀ b ∈ R.image z, ∀ ω, 0 ≤ qz b ω)
    (hqz1 : ∀ b ∈ R.image z, ∑ ω, qz b ω = 1)
    (hmass : ∀ b ∈ R.image z, fiberMass q z b = fiberWeight R z b)
    (hpoint : ∀ b ∈ R.image z, ∀ ω,
      (if z ω = b then q ω else 0) = fiberWeight R z b * qz b ω) :
    information (tableMeasure q) x y z = ∑ b ∈ R.image z,
      fiberWeight R z b * mutualInformation (tableMeasure (qz b)) x y := by
  have hzero (b : B) (hb : b ∉ R.image z) :
      Submission.Lib.BR3Transport.fiberMass q z b = 0 := by
    unfold Submission.Lib.BR3Transport.fiberMass
    apply sum_eq_zero
    intro ω _
    by_cases he : z ω = b
    · rw [if_pos he]
      apply le_antisymm _ (hq ω)
      apply le_of_not_gt
      intro hpos
      exact hb (mem_image.mpr ⟨ω, hsupport ω hpos, he⟩)
    · rw [if_neg he]
  have hmass' (b : B) (hb : b ∈ R.image z) :
      Submission.Lib.BR3Transport.fiberMass q z b = fiberWeight R z b := by
    simpa only [fiberMass, Submission.Lib.BR3Transport.fiberMass] using hmass b hb
  have hcond (b : B) (hb : b ∈ R.image z) : Obs.condLaw q z b = qz b := by
    funext ω
    have hpos := fiberWeight_pos R hR z hb
    calc
      _ = (if z ω = b then q ω else 0) / fiberWeight R z b := by
        unfold Obs.condLaw
        rw [hmass' b hb]
        split_ifs <;> simp only [zero_div]
      _ = qz b ω := by
        rw [hpoint b hb ω]
        field_simp [hpos.ne']
  rw [information_table_eq_finite_condMutInf q hq hq1,
    finite_conditional_information_disintegration q hq x y z]
  have hsub : R.image z ⊆ univ.image z := image_subset_image (subset_univ R)
  rw [← sum_subset hsub (by
    intro b _ hb
    rw [hzero b hb, zero_mul])]
  apply sum_congr rfl
  intro b hb
  rw [hmass' b hb, hcond b hb,
    mutualInformation_table_eq_finite_mutInf (qz b) (hqz b hb) (hqz1 b hb)]

/-- Independent actual chart laws with a common information lower bound
assemble into ONE dominated original law with that conditional information.
The original retained tube weights are preserved exactly. -/
theorem assemble_fiber_information
    {Ω B X Y : Type*} [Fintype Ω] [Fintype B] [Fintype X] [Fintype Y]
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass B]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (R : Finset Ω) (hR : R.Nonempty) (z : Ω → B) (x : Ω → X) (y : Ω → Y)
    (qz : B → Ω → ℝ) {K L : ℝ} (hK : 0 ≤ K)
    (hqz : ∀ b ∈ R.image z, ∀ ω, 0 ≤ qz b ω)
    (hqz1 : ∀ b ∈ R.image z, ∑ ω, qz b ω = 1)
    (hdom : ∀ b ∈ R.image z, ∀ ω,
      qz b ω ≤ K * atomLaw (R.filter (fun v => z v = b)) ω)
    (hinfo : ∀ b ∈ R.image z, L ≤ mutualInformation (tableMeasure (qz b)) x y) :
    ∃ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
      (∀ ω, q ω ≤ K * atomLaw R ω) ∧ (∀ ω, 0 < q ω → ω ∈ R) ∧
      (∀ b ∈ R.image z, fiberMass q z b = fiberWeight R z b) ∧
      L ≤ information (tableMeasure q) x y z := by
  obtain ⟨q, hq, hq1, hqdom, hmass, hpoint⟩ :=
    assemble_dominated_fiber_laws R hR z qz hK hqz hqz1 hdom
  have hsupport (ω : Ω) (hpos : 0 < q ω) : ω ∈ R := by
    by_contra hn
    have hh := hqdom ω
    rw [atomLaw, if_neg hn, mul_zero] at hh
    exact (not_lt_of_ge hh) hpos
  refine ⟨q, hq, hq1, hqdom, hsupport, hmass, ?_⟩
  rw [fiber_mixture_information R hR z x y q hq hq1 hsupport qz hqz hqz1 hmass hpoint]
  calc
    L = ∑ b ∈ R.image z, fiberWeight R z b * L := by
      rw [← sum_mul, sum_fiberWeight R hR z, one_mul]
    _ ≤ _ := sum_le_sum (fun b hb =>
      mul_le_mul_of_nonneg_left (hinfo b hb) (fiberWeight_nonneg R z b))

/-- Appending the known tube key to each chart code does not change
conditional chart information. Thus the mixture bound has the literal
paired-label form used by the outer tube-step chain. -/
theorem paired_chart_information_eq
    {Ω B A C : Type*} [Fintype Ω] [Nonempty Ω] [Fintype B]
    [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass B]
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    (z : Ω → B) (pt : Ω → A) (ln : Ω → C) :
    information (tableMeasure q) (lab (fun ω => (z ω, pt ω)))
      (lab (fun ω => (z ω, ln ω))) z =
      information (tableMeasure q) (lab pt) (lab ln) z := by
  have hX : Obs.ent q (fun ω => (lab (fun v => (z v, pt v)) ω, z ω)) =
      Obs.ent q (fun ω => (lab pt ω, z ω)) :=
    Obs.ent_congr q _ _ (by
      intro ω v
      simp only [Prod.mk.injEq, lab_eq_iff]
      tauto)
  have hY : Obs.ent q (fun ω => (lab (fun v => (z v, ln v)) ω, z ω)) =
      Obs.ent q (fun ω => (lab ln ω, z ω)) :=
    Obs.ent_congr q _ _ (by
      intro ω v
      simp only [Prod.mk.injEq, lab_eq_iff]
      tauto)
  have hXY : Obs.ent q (fun ω => (lab (fun v => (z v, pt v)) ω,
        lab (fun v => (z v, ln v)) ω, z ω)) =
      Obs.ent q (fun ω => (lab pt ω, lab ln ω, z ω)) :=
    Obs.ent_congr q _ _ (by
      intro ω v
      simp only [Prod.mk.injEq, lab_eq_iff]
      tauto)
  rw [information_table_eq_finite_condMutInf q hq hq1,
    information_table_eq_finite_condMutInf q hq hq1]
  unfold Obs.condMutInf
  rw [hX, hY, hXY]

end Submission.Obl.br3_ren_wang.WeightedChart
