import Submission.Obl.br3_measurable_endpoint_sampling.Geometry
import Submission.Lib.BR3Packet.Endpoint

/-!
Selection of near-maximizing tests on a finite cover. This part needs only
boundedness and measurability of the output; continuity of the integral is
not needed.
-/

open MeasureTheory Set Metric Finset
open scoped ENNReal

namespace Submission.Obl.br3_measurable_endpoint_sampling

/-- A bounded nonnegative function on a nonempty set has a point controlling
all its values up to a factor two, including the identically zero case. -/
theorem exists_nearMax_norm {Q F : Type*} [SeminormedAddGroup F]
    {K : Set Q} (hK : K.Nonempty) (g : Q → F)
    (hbound : BddAbove ((fun q => ‖g q‖) '' K)) :
    ∃ p ∈ K, ∀ q ∈ K, ‖g q‖ ≤ 2 * ‖g p‖ := by
  let V : Set ℝ := (fun q => ‖g q‖) '' K
  have hV : V.Nonempty := hK.image _
  have hsup0 : 0 ≤ sSup V := by
    obtain ⟨p, hp⟩ := hK
    exact (norm_nonneg (g p)).trans (le_csSup hbound ⟨p, hp, rfl⟩)
  by_cases hpos : 0 < sSup V
  · obtain ⟨v, ⟨p, hp, rfl⟩, hv⟩ :=
      exists_lt_of_lt_csSup hV (show sSup V / 2 < sSup V by linarith)
    refine ⟨p, hp, fun q hq => ?_⟩
    have hqle : ‖g q‖ ≤ sSup V := le_csSup hbound ⟨q, hq, rfl⟩
    linarith
  · obtain ⟨p, hp⟩ := hK
    refine ⟨p, hp, fun q hq => ?_⟩
    have hqle : ‖g q‖ ≤ sSup V := le_csSup hbound ⟨q, hq, rfl⟩
    nlinarith [norm_nonneg (g p)]

/-- The cubic extended norm is precisely the cubic norm integral for a
measurable output. -/
theorem eLpNorm_three_pow {Q : Type*} [MeasurableSpace Q]
    {μ : Measure Q} {g : Q → ℂ} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 3 μ ^ (3 : ℕ) = ∫⁻ q, ‖g q‖ₑ ^ (3 : ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (3 : ℝ≥0∞) ≠ 0)
    (by norm_num : (3 : ℝ≥0∞) ≠ ⊤) hg]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- A finite cover converts pointwise cubic test bounds into the cubic
extended norm. This uses the accepted general endpoint integral estimate. -/
theorem eLpNorm_cube_le_samples {Q I : Type*} [MeasurableSpace Q]
    {μ : Measure Q} (s : Finset I) (box : I → Set Q) (g : Q → ℂ)
    (hg : AEStronglyMeasurable g μ)
    (hbox : ∀ i ∈ s, MeasurableSet (box i))
    (hcover : ∀ q, g q ≠ 0 → ∃ i ∈ s, q ∈ box i)
    (b : I → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i)
    (htest : ∀ i ∈ s, ∀ q ∈ box i, ‖g q‖ ≤ b i)
    {v : ℝ≥0∞} (hvol : ∀ i ∈ s, μ (box i) ≤ v) :
    eLpNorm g 3 μ ^ (3 : ℕ) ≤ v * ENNReal.ofReal (∑ i ∈ s, b i ^ 3) := by
  let mass : I → ℝ≥0∞ := fun i => ENNReal.ofReal (b i) ^ (2 : ℝ)
  have hmass (i : I) : mass i ^ ((3 : ℝ) / 2) = ENNReal.ofReal (b i) ^ (3 : ℕ) := by
    dsimp only [mass]
    rw [← ENNReal.rpow_mul]
    norm_num
  have htest' : ∀ i ∈ s, ∀ q ∈ box i,
      ‖g q‖ₑ ^ (3 : ℝ) ≤ mass i ^ ((3 : ℝ) / 2) := by
    intro i hi q hq
    rw [hmass]
    rw [← ENNReal.rpow_natCast]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (htest i hi q hq)
  rw [eLpNorm_three_pow hg]
  apply (Submission.Lib.BR3Packet.lintegral_cube_le_endpoint_sum s box mass g
    hbox hcover htest').trans
  calc
    _ ≤ ∑ i ∈ s, v * ENNReal.ofReal (b i) ^ (3 : ℕ) := by
      apply sum_le_sum
      intro i hi
      rw [hmass]
      exact mul_le_mul' (hvol i hi) le_rfl
    _ = _ := by
      rw [← mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i hi => pow_nonneg (hb i hi) 3)]
      congr 1
      apply sum_congr rfl
      intro i hi
      exact (ENNReal.ofReal_pow (hb i hi) 3).symm

/-- A bounded measurable output on a bounded strip has separated anchors
and nearby sample points whose cubic values control its cubic norm. -/
theorem finite_endpoint_samples (S : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : Output → ℂ) (hg : AEStronglyMeasurable g volume)
    (hbound : ∃ D : ℝ, ∀ q, ‖g q‖ ≤ D)
    (hsupp : ∀ q, g q ≠ 0 → q.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2‖ ≤ S) :
    ∃ (s : Finset Output) (P : Output → Output),
      (∀ a ∈ s, a.1 ∈ Icc (0 : ℝ) 1 ∧ ‖a.2‖ ≤ S) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        lam⁻¹ ≤ |a.1 - b.1| ∨ lam⁻¹ ≤ ‖a.2 - b.2‖) ∧
      (∀ a ∈ s, (P a).1 ∈ Icc (0 : ℝ) 1 ∧ ‖(P a).2‖ ≤ S ∧
        dist (P a) a ≤ lam⁻¹) ∧
      eLpNorm g 3 volume ^ (3 : ℕ) ≤
        ENNReal.ofReal (16 * Real.pi * lam ^ (-3 : ℝ)) *
          ENNReal.ofReal (∑ a ∈ s, ‖g (P a)‖ ^ 3) := by
  classical
  let K : Set Output := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Plane) S
  obtain ⟨s, hs, hsep, hcover⟩ := endpoint_cover S hlam
  have hselect (a : Output) : ∃ p : Output, a ∈ s →
      (p ∈ K ∧ dist p a ≤ lam⁻¹ ∧
        ∀ q ∈ closedBall a lam⁻¹, ‖g q‖ ≤ 2 * ‖g p‖) := by
    by_cases ha : a ∈ s
    · have haK : a ∈ K := by simpa [K] using hs a ha
      have hL : (K ∩ closedBall a lam⁻¹).Nonempty :=
        ⟨a, haK, mem_closedBall_self (inv_nonneg.mpr hlam.le)⟩
      obtain ⟨D, hD⟩ := hbound
      have hb : BddAbove ((fun q => ‖g q‖) '' (K ∩ closedBall a lam⁻¹)) := by
        refine ⟨D, ?_⟩
        rintro z ⟨q, hq, rfl⟩
        exact hD q
      obtain ⟨p, hp, hmax⟩ := exists_nearMax_norm hL g hb
      refine ⟨p, fun _ => ⟨hp.1, hp.2, ?_⟩⟩
      intro q hq
      by_cases hqK : q ∈ K
      · exact hmax q ⟨hqK, hq⟩
      · have hz : g q = 0 := by
          by_contra hne
          exact hqK (by simpa [K] using hsupp q hne)
        simp only [hz, norm_zero]
        positivity
    · exact ⟨a, fun ha' => False.elim (ha ha')⟩
  choose P hP using hselect
  refine ⟨s, P, hs, hsep, ?_, ?_⟩
  · intro a ha
    have h := hP a ha
    have hmem : (P a).1 ∈ Icc (0 : ℝ) 1 ∧ ‖(P a).2‖ ≤ S := by
      simpa [K] using h.1
    exact ⟨hmem.1, hmem.2, h.2.1⟩
  · have hsample := eLpNorm_cube_le_samples s (fun a => closedBall a lam⁻¹) g hg
      (fun _ _ => isClosed_closedBall.measurableSet)
      (fun q hq => hcover q (hsupp q hq).1 (hsupp q hq).2)
      (fun a => 2 * ‖g (P a)‖) (fun a ha => by positivity)
      (fun a ha q hq => (hP a ha).2.2 q hq)
      (v := ENNReal.ofReal (2 * Real.pi * lam ^ (-3 : ℝ)))
      (fun a ha => (volume_output_closedBall hlam a).le)
    have hsum : (∑ a ∈ s, (2 * ‖g (P a)‖) ^ 3) =
        8 * ∑ a ∈ s, ‖g (P a)‖ ^ 3 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      ring
    rw [hsum, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity :
        0 ≤ 2 * Real.pi * lam ^ (-3 : ℝ))] at hsample
    convert hsample using 1 <;> congr 2 <;> ring

end Submission.Obl.br3_measurable_endpoint_sampling
