module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.CountableCharacterGroup
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.PowerSums
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.SubgroupHaar
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.OperatorLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.WeightedGeometricSum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Order.ProjIcc

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/PhaseEquidistribution.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory
open Filter MeasureTheory Set
open intervalIntegral (scaledPowerSum tendsto_scaledPowerSum)
open scoped Topology

namespace Erdos197

@[expose]
noncomputable def phaseSample (scale : ℝ) (frequency : PhaseProduct) (entry : ℤ) :
    ℝ × PhaseProduct :=
  ((entry : ℝ) / scale, entry • frequency)

@[expose]
def phaseCharacterHom (character : ℕ →₀ ℤ) : PhaseProduct →+ AddCircle (1 : ℝ) where
  toFun := phaseCharacter character
  map_zero' := by simp [phaseCharacter, Finsupp.sum]
  map_add' left right := by
    simp only [phaseCharacter, Finsupp.sum, Pi.add_apply, smul_add, Finset.sum_add_distrib]

@[expose]
noncomputable def phaseMode (character : ℕ →₀ ℤ) (phase : PhaseProduct) : ℂ :=
  AddCircle.toCircle (phaseCharacter character phase)

theorem continuous_phaseMode (character : ℕ →₀ ℤ) : Continuous (phaseMode character) :=
  (continuous_subtype_val.comp AddCircle.continuous_toCircle).comp
    (continuous_phaseCharacter character)

theorem norm_phaseMode (character : ℕ →₀ ℤ) (phase : PhaseProduct) :
    ‖phaseMode character phase‖ = 1 := Circle.norm_coe _

theorem phaseMode_add (character : ℕ →₀ ℤ) (left right : PhaseProduct) :
    phaseMode character (left + right) = phaseMode character left * phaseMode character right := by
  change ((AddCircle.toCircle (phaseCharacterHom character (left + right))) : ℂ) = _
  rw [map_add, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

private theorem phaseMode_nsmul (character : ℕ →₀ ℤ) (phase : PhaseProduct) (entry : ℕ) :
    phaseMode character (entry • phase) = phaseMode character phase ^ entry := by
  change ((AddCircle.toCircle (phaseCharacterHom character (entry • phase))) : ℂ) = _
  rw [map_nsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
  rfl

theorem phaseMode_eq_one_iff (character : ℕ →₀ ℤ) (phase : PhaseProduct) :
    phaseMode character phase = 1 ↔ phaseCharacter character phase = 0 := by
  have hzero : (AddCircle.toCircle (0 : AddCircle (1 : ℝ)) : ℂ) = 1 := by simp
  rw [phaseMode, ← hzero]
  constructor
  · intro heq
    exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext heq)
  · intro heq
    rw [heq]

private def zeroRateGroup (scale : ℕ → ℝ) (frequency : ℕ → PhaseProduct) :
    AddSubgroup PhaseProduct :=
  ⨅ character : {character : ℕ →₀ ℤ //
      Tendsto (fun index ↦ scale index * ‖phaseCharacter character (frequency index)‖)
        atTop (𝓝 0)}, (phaseCharacterHom character).ker

private theorem mem_zeroRateGroup {scale : ℕ → ℝ} {frequency : ℕ → PhaseProduct}
    {phase : PhaseProduct} : phase ∈ zeroRateGroup scale frequency ↔
      ∀ character : ℕ →₀ ℤ,
        Tendsto (fun index ↦ scale index * ‖phaseCharacter character (frequency index)‖)
          atTop (𝓝 0) → phaseCharacter character phase = 0 := by
  simp only [zeroRateGroup, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, Subtype.forall]
  rfl

private theorem isClosed_zeroRateGroup (scale : ℕ → ℝ) (frequency : ℕ → PhaseProduct) :
    IsClosed (zeroRateGroup scale frequency : Set PhaseProduct) := by
  rw [zeroRateGroup, AddSubgroup.coe_iInf]
  exact isClosed_iInter fun character ↦ isClosed_singleton.preimage
    (continuous_phaseCharacter character)

private theorem shift_mem_zeroRateGroup {scale : ℕ → ℝ} {frequency : ℕ → PhaseProduct}
    (hdiverge : Tendsto scale atTop atTop) {shift : PhaseProduct}
    (hshift : Tendsto frequency atTop (𝓝 shift)) : shift ∈ zeroRateGroup scale frequency := by
  rw [mem_zeroRateGroup]
  intro character hrate
  have hone : ∀ᶠ index in atTop, 1 ≤ scale index := hdiverge.eventually_ge_atTop 1
  have hnorm : Tendsto (fun index ↦ ‖phaseCharacter character (frequency index)‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hone.mono fun index hindex ↦ by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hindex (norm_nonneg _)) hrate
  exact norm_eq_zero.mp (tendsto_nhds_unique
    (((continuous_phaseCharacter character).tendsto shift).comp hshift).norm hnorm)

private theorem eventually_uniform_phaseMode {scale : ℕ → ℝ} {frequency : ℕ → PhaseProduct}
    {character : ℕ →₀ ℤ}
    (hcharacter : character ∈ phaseRelations (zeroRateGroup scale frequency : Set PhaseProduct))
    (bound : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ index in atTop, ∀ entry : ℕ, (entry : ℝ) ≤ bound * scale index →
      ‖phaseMode character (entry • frequency index) - 1‖ < ε := by
  classical
  let bad := {phase : PhaseProduct | ε ≤ ‖phaseMode character phase - 1‖}
  let small := fun test : {test : (ℕ →₀ ℤ) × ℝ //
      Tendsto (fun index ↦ scale index * ‖phaseCharacter test.1 (frequency index)‖)
        atTop (𝓝 0) ∧ 0 < test.2} ↦
      {phase : PhaseProduct | ‖phaseCharacter test.1.1 phase‖ ≤ test.1.2}
  have hclosed : ∀ test, IsClosed (small test) := fun test ↦
    isClosed_le (continuous_phaseCharacter test.1.1).norm continuous_const
  have hbad : IsCompact bad :=
    IsClosed.isCompact
      (isClosed_le continuous_const ((continuous_phaseMode character).sub continuous_const).norm)
  have hdisjoint : Disjoint bad (⋂ test, small test) := by
    rw [Set.disjoint_left]
    intro phase hbadphase hsmall
    have hmem : phase ∈ zeroRateGroup scale frequency := by
      rw [mem_zeroRateGroup]
      intro test hrate
      by_contra hne
      have hpos : 0 < ‖phaseCharacter test phase‖ := norm_pos_iff.mpr hne
      have hle := mem_iInter.mp hsmall ⟨(test, ‖phaseCharacter test phase‖ / 2),
        hrate, half_pos hpos⟩
      change ‖phaseCharacter test phase‖ ≤ ‖phaseCharacter test phase‖ / 2 at hle
      linarith
    have heq := (phaseMode_eq_one_iff character phase).mpr (hcharacter phase hmem)
    exact hε.not_ge (by simpa [bad, heq] using hbadphase)
  obtain ⟨tests, htests⟩ := hbad.elim_finite_subfamily_closed small hclosed hdisjoint
  have hevent : ∀ᶠ index in atTop, ∀ test ∈ tests,
      bound * (scale index * ‖phaseCharacter test.1.1 (frequency index)‖) ≤ test.1.2 := by
    refine (Finset.eventually_all _).2 fun test _ ↦ ?_
    have ht := tendsto_const_nhds (x := bound) |>.mul test.2.1
    rw [mul_zero] at ht
    exact (ht.eventually_lt_const test.2.2).mono fun _ hlt ↦ hlt.le
  filter_upwards [hevent] with index hindex entry hentry
  apply lt_of_not_ge
  intro hmem
  apply Set.disjoint_left.mp htests hmem
  simp only [mem_iInter]
  intro test htest
  change ‖phaseCharacterHom test.1.1 (entry • frequency index)‖ ≤ test.1.2
  rw [map_nsmul]
  refine norm_nsmul_le.trans ?_
  calc
    (entry : ℝ) * ‖phaseCharacterHom test.1.1 (frequency index)‖ ≤
      (bound * scale index) * ‖phaseCharacterHom test.1.1 (frequency index)‖ :=
        mul_le_mul_of_nonneg_right hentry (norm_nonneg _)
    _ ≤ test.1.2 := by
      change (bound * scale index) * ‖phaseCharacter test.1.1 (frequency index)‖ ≤ _
      rw [mul_assoc]
      exact hindex test htest

private theorem floor_div_le {bound scale : ℝ} (hbound : 0 ≤ bound) (hscale : 0 < scale) :
    (⌊bound * scale⌋₊ : ℝ) / scale ≤ bound :=
  (div_le_iff₀ hscale).mpr (Nat.floor_le (by positivity))

private noncomputable def sampledMoment (scale bound : ℝ) (frequency : PhaseProduct)
    (degree : ℕ) (character : ℕ →₀ ℤ) : ℂ :=
  (∑ entry ∈ Finset.range ⌊bound * scale⌋₊,
    Complex.ofReal ((((entry + 1 : ℕ) : ℝ) / scale) ^ degree) *
      phaseMode character ((entry + 1) • frequency)) / (scale : ℂ)

private theorem norm_sampledMoment_le_of_divergent {scale bound : ℝ}
    (hscale : 0 < scale) (hbound : 0 ≤ bound) (frequency : PhaseProduct)
    (degree : ℕ) (character : ℕ →₀ ℤ) :
    (4 * (scale * ‖phaseCharacter character frequency‖)) *
      ‖sampledMoment scale bound frequency degree character‖ ≤ 2 * bound ^ degree := by
  let count := ⌊bound * scale⌋₊
  let ratio := phaseMode character frequency
  let weight := fun entry : ℕ ↦ ((min (entry + 1) count : ℕ) : ℝ) / scale
  let power := fun entry ↦ weight entry ^ degree
  have hweight_nonneg (entry : ℕ) : 0 ≤ weight entry := by dsimp [weight]; positivity
  have hpower_nonneg (entry : ℕ) : 0 ≤ power entry := pow_nonneg (hweight_nonneg entry) _
  have hpower_mono : Monotone power := by
    intro first last hfl
    exact pow_le_pow_left₀ (hweight_nonneg first) (div_le_div_of_nonneg_right
      (by exact_mod_cast min_le_min_right count (Nat.succ_le_succ hfl)) (by positivity)) _
  have hpower_le (entry : ℕ) : power entry ≤ bound ^ degree := by
    apply pow_le_pow_left₀ (hweight_nonneg entry) _ _
    dsimp only [weight]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right (entry + 1) count)
      hscale.le).trans (floor_div_le hbound hscale)
  let total := ∑ entry ∈ Finset.range count, (power entry : ℂ) * ratio ^ entry
  have hratio : ‖ratio‖ = 1 := norm_phaseMode _ _
  have hsum := norm_one_sub_mul_norm_sum_range_mul_pow_le
    (fun entry ↦ (power entry : ℂ)) hratio count
  change ‖1 - ratio‖ * ‖total‖ ≤ _ at hsum
  have hdiff (entry : ℕ) : 0 ≤ power (entry + 1) - power entry :=
    sub_nonneg.mpr (hpower_mono (Nat.le_succ _))
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hpower_nonneg _), abs_of_nonneg (hdiff _)] at hsum
  have hshifted := Finset.sum_range_succ' power count
  rw [Finset.sum_range_succ] at hshifted
  rw [Finset.sum_sub_distrib] at hsum
  have hsample : sampledMoment scale bound frequency degree character =
      total * ratio / (scale : ℂ) := by
    unfold sampledMoment total
    rw [Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro entry hentry
    rw [phaseMode_nsmul, pow_succ, mul_assoc]
    have hle : entry + 1 ≤ count := Nat.succ_le_of_lt (Finset.mem_range.mp hentry)
    change Complex.ofReal ((((entry + 1 : ℕ) : ℝ) / scale) ^ degree) *
      (ratio ^ entry * ratio) = _
    simp only [power, weight, min_eq_left hle]
  rw [hsample, norm_div, norm_mul, hratio, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hscale.le]
  calc
    4 * (scale * ‖phaseCharacter character frequency‖) * (‖total‖ / scale) =
        (4 * ‖phaseCharacter character frequency‖) * ‖total‖ := by field_simp
    _ ≤ ‖1 - ratio‖ * ‖total‖ :=
      mul_le_mul_of_nonneg_right (AddCircle.four_mul_norm_le_norm_one_sub_toCircle _)
        (norm_nonneg _)
    _ ≤ 2 * bound ^ degree := by linarith [hpower_le count]

private theorem tendsto_sampledMoment_zero {scale : ℕ → ℝ} (hscale : ∀ index, 0 < scale index)
    {bound : ℝ} (hbound : 0 ≤ bound) {frequency : ℕ → PhaseProduct} (degree : ℕ)
    {character : ℕ →₀ ℤ}
    (hrate : Tendsto (fun index ↦ scale index * ‖phaseCharacter character (frequency index)‖)
      atTop atTop) :
    Tendsto (fun index ↦ sampledMoment (scale index) bound (frequency index) degree character)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrate' : Tendsto (fun index ↦ 4 * (scale index *
      ‖phaseCharacter character (frequency index)‖)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) hrate
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 2 * bound ^ degree)).div_atTop hrate')
  filter_upwards [hrate'.eventually_gt_atTop 0] with index hindex
  exact (le_div_iff₀ hindex).mpr (by
    rw [mul_comm]
    exact norm_sampledMoment_le_of_divergent (hscale index) hbound (frequency index) degree
      character)

private theorem norm_sampledMoment_sub_le {scale bound : ℝ} (hscale : 0 < scale)
    (hbound : 0 ≤ bound) (frequency : PhaseProduct) (degree : ℕ) (character : ℕ →₀ ℤ)
    {error : ℝ} (herror : 0 ≤ error)
    (hmode : ∀ entry : ℕ, (entry : ℝ) ≤ bound * scale →
      ‖phaseMode character (entry • frequency) - 1‖ ≤ error) :
    ‖sampledMoment scale bound frequency degree character -
      (scaledPowerSum scale bound degree : ℂ)‖ ≤
      (bound * bound ^ degree) * error := by
  let count := ⌊bound * scale⌋₊
  let weight (entry : ℕ) : ℝ := (((entry + 1 : ℕ) : ℝ) / scale) ^ degree
  have hpos (entry : ℕ) : 0 ≤ weight entry := by dsimp [weight]; positivity
  have hterm (entry : ℕ) (hentry : entry ∈ Finset.range count) :
      ‖(weight entry : ℂ) * phaseMode character ((entry + 1) • frequency) -
        (weight entry : ℂ)‖ ≤ bound ^ degree * error := by
    have hcount : ((entry + 1 : ℕ) : ℝ) ≤ (count : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hentry)
    have he : ((entry + 1 : ℕ) : ℝ) ≤ bound * scale := hcount.trans (Nat.floor_le (by positivity))
    have hw : weight entry ≤ bound ^ degree :=
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hscale).mpr he) _
    have hfactor : (weight entry : ℂ) * (phaseMode character ((entry + 1) • frequency) - 1) =
        (weight entry : ℂ) * phaseMode character ((entry + 1) • frequency) -
          (weight entry : ℂ) := by
      rw [mul_sub, mul_one]
    rw [← hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos _)]
    exact mul_le_mul hw (hmode _ he) (norm_nonneg _) (by positivity)
  have hsum := (norm_sum_le (Finset.range count) (fun entry ↦
    (weight entry : ℂ) * phaseMode character ((entry + 1) • frequency) - (weight entry : ℂ))).trans
    (Finset.sum_le_sum hterm)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  unfold sampledMoment scaledPowerSum
  rw [Complex.ofReal_div, Complex.ofReal_sum, ← sub_div, ← Finset.sum_sub_distrib, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hscale.le]
  calc
    _ ≤ ((count : ℝ) / scale) * (bound ^ degree * error) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hsum hscale.le
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (floor_div_le hbound hscale) (by positivity)

private theorem tendsto_countMoment {scale : ℕ → ℝ} (hscale : ∀ index, 0 < scale index)
    {bound : ℝ} (hbound : 0 ≤ bound) {frequency : ℕ → PhaseProduct} {character : ℕ →₀ ℤ}
    (hcharacter : character ∈ phaseRelations (zeroRateGroup scale frequency : Set PhaseProduct))
    (degree : ℕ) :
    Tendsto (fun index ↦ sampledMoment (scale index) bound (frequency index) degree character -
      (scaledPowerSum (scale index) bound degree : ℂ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let error := ε / (bound * bound ^ degree + 1)
  have herror : 0 < error := by dsimp [error]; positivity
  filter_upwards [eventually_uniform_phaseMode hcharacter bound herror] with index hindex
  rw [dist_zero_right]
  calc
    _ ≤ (bound * bound ^ degree) * error := norm_sampledMoment_sub_le
      (hscale index) hbound _ _ _ herror.le (fun entry hentry ↦ (hindex entry hentry).le)
    _ < ε := by
      dsimp [error]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith

private theorem hasPhaseRates_zeroRateGroup {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    {frequency : ℕ → PhaseProduct} (hrates : HasPhaseRateDichotomy scale frequency) :
    HasPhaseRates scale frequency
      (phaseRelations (zeroRateGroup scale frequency : Set PhaseProduct)) := by
  intro character
  refine ⟨fun hmem ↦ ?_, fun hnot ↦ ?_⟩
  · rcases hrates character with hzero | hinf
    · exact hzero
    exfalso
    have hfirst := tendsto_sampledMoment_zero hscale zero_le_one 0 hinf
    have hcount := (tendsto_nat_floor_mul_div_atTop zero_le_one).comp hdiverge
    have hsecond := (tendsto_countMoment hscale zero_le_one hmem 0).add
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hcount)
    have hone : Tendsto (fun index ↦ sampledMoment (scale index) 1 (frequency index) 0 character)
        atTop (𝓝 1) := by
      simpa only [scaledPowerSum, pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        one_mul, mul_one, Function.comp_apply, sub_add_cancel, zero_add, Complex.ofReal_one]
        using hsecond
    exact zero_ne_one (tendsto_nhds_unique hfirst hone)
  · rcases hrates character with hzero | hinf
    · exact False.elim (hnot fun phase hphase ↦ (mem_zeroRateGroup.mp hphase) character hzero)
    · exact hinf

theorem integral_phaseMode_eq_zero_of_not_mem_phaseRelations (group : AddSubgroup PhaseProduct)
    (haar : Measure PhaseProduct)
    (htranslate : ∀ phase ∈ group, Measure.map (fun value ↦ phase + value) haar = haar)
    (character : ℕ →₀ ℤ) (hrel : character ∉ phaseRelations (group : Set PhaseProduct)) :
    (∫ phase, phaseMode character phase ∂haar) = 0 := by
  obtain ⟨phase, hphase, hnonzero⟩ := not_mem_phaseRelations_iff.mp hrel
  let mean := ∫ value, phaseMode character value ∂haar
  have heq : mean = phaseMode character phase * mean := by
    calc
      mean = ∫ value, phaseMode character value ∂(Measure.map (phase + ·) haar) := by
        rw [htranslate phase hphase]
      _ = ∫ value, phaseMode character (phase + value) ∂haar :=
        integral_map (by fun_prop) (continuous_phaseMode character).aestronglyMeasurable
      _ = phaseMode character phase * mean := by
        simp only [phaseMode_add, integral_const_mul, mean]
  have hproduct : (1 - phaseMode character phase) * mean = 0 := by
    rwa [sub_mul, one_mul, sub_eq_zero]
  exact (mul_eq_zero.mp hproduct).resolve_left (sub_ne_zero.mpr fun hone ↦
    hnonzero ((phaseMode_eq_one_iff character phase).mp hone.symm))

private theorem integral_phaseMode (group : AddSubgroup PhaseProduct)
    (haar : Measure PhaseProduct) (hmass : haar univ = 1)
    (hae : ∀ᵐ phase ∂haar, phase ∈ group)
    (htranslate : ∀ phase ∈ group, Measure.map (fun value ↦ phase + value) haar = haar)
    (character : ℕ →₀ ℤ) [Decidable (character ∈ phaseRelations (group : Set PhaseProduct))] :
    (∫ phase, phaseMode character phase ∂haar) =
      if character ∈ phaseRelations (group : Set PhaseProduct) then 1 else 0 := by
  split_ifs with hrel
  · calc
      (∫ phase, phaseMode character phase ∂haar) = ∫ _phase, (1 : ℂ) ∂haar :=
        integral_congr_ae (hae.mono fun phase hphase ↦
          (phaseMode_eq_one_iff character phase).mpr (hrel phase hphase))
      _ = 1 := by simp [measureReal_def, hmass]
  · exact integral_phaseMode_eq_zero_of_not_mem_phaseRelations group haar htranslate character hrel

private abbrev PhaseBand (bound : ℝ) := Icc (0 : ℝ) bound × PhaseProduct

private noncomputable def bandProjection {bound : ℝ} (hbound : 0 ≤ bound)
    (point : ℝ × PhaseProduct) : PhaseBand bound := (projIcc 0 bound hbound point.1, point.2)

private theorem continuous_bandProjection {bound : ℝ} (hbound : 0 ≤ bound) :
    Continuous (bandProjection hbound) :=
  (continuous_projIcc.comp continuous_fst).prodMk continuous_snd

private noncomputable def phaseBandMeasure (bound : ℝ) (haar : Measure PhaseProduct) :
    Measure (ℝ × PhaseProduct) := (volume.restrict (Ioc 0 bound)).prod haar

private theorem phaseBandMeasure_univ {bound : ℝ} (haar : Measure PhaseProduct)
    (hmass : haar univ = 1) : phaseBandMeasure bound haar univ = ENNReal.ofReal bound := by
  let : IsProbabilityMeasure haar := ⟨hmass⟩
  rw [phaseBandMeasure, ← univ_prod_univ, Measure.prod_prod, hmass, mul_one,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]

private theorem ae_mem_phaseBand {bound : ℝ} (haar : Measure PhaseProduct)
    (hmass : haar univ = 1) : ∀ᵐ point ∂phaseBandMeasure bound haar, point.1 ∈ Ioc 0 bound := by
  let : IsProbabilityMeasure haar := ⟨hmass⟩
  rw [phaseBandMeasure, Measure.restrict_prod_eq_prod_univ, ae_restrict_iff' (by measurability)]
  exact Eventually.of_forall fun _ hmem ↦ hmem.1

private noncomputable def bandMoment (bound : ℝ) (degree : ℕ) (character : ℕ →₀ ℤ) :
    C(PhaseBand bound, ℂ) where
  toFun point := (((point.1 : ℝ) ^ degree : ℝ) : ℂ) * phaseMode character point.2
  continuous_toFun := (Complex.continuous_ofReal.comp
    ((continuous_subtype_val.comp continuous_fst).pow _)).mul
      ((continuous_phaseMode character).comp continuous_snd)

private theorem bandMoment_zero (bound : ℝ) : bandMoment bound 0 0 = 1 := by
  ext point
  change (((point.1 : ℝ) ^ (0 : ℕ) : ℝ) : ℂ) * phaseMode 0 point.2 = 1
  simp [phaseMode, phaseCharacter]

private theorem bandMoment_mul (bound : ℝ) (first last : ℕ × (ℕ →₀ ℤ)) :
    bandMoment bound first.1 first.2 * bandMoment bound last.1 last.2 =
      bandMoment bound (first.1 + last.1) (first.2 + last.2) := by
  ext point
  have hc : phaseCharacter (first.2 + last.2) point.2 =
      phaseCharacter first.2 point.2 + phaseCharacter last.2 point.2 :=
    phaseCharacter_add _ _ point.2
  simp only [bandMoment, ContinuousMap.mul_apply, ContinuousMap.coe_mk, phaseMode, hc,
    pow_add, Complex.ofReal_mul, Complex.ofReal_pow, AddCircle.toCircle_add, Circle.coe_mul]
  ring

private theorem bandMoment_star (bound : ℝ) (degree : ℕ) (character : ℕ →₀ ℤ) :
    star (bandMoment bound degree character) = bandMoment bound degree (-character) := by
  ext point
  have hc : phaseCharacter (-character) point.2 = -phaseCharacter character point.2 :=
    phaseCharacter_neg _ point.2
  simp only [ContinuousMap.star_apply, bandMoment, ContinuousMap.coe_mk, star_mul',
    Complex.star_def, Complex.conj_ofReal, phaseMode, hc, AddCircle.toCircle_neg,
    Circle.coe_inv_eq_conj]

private noncomputable def bandMomentAlgebra (bound : ℝ) :
    StarSubalgebra ℂ C(PhaseBand bound, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range fun mode : ℕ × (ℕ →₀ ℤ) ↦
    bandMoment bound mode.1 mode.2)
  star_mem' := by
    change Algebra.adjoin ℂ _ ≤ star (Algebra.adjoin ℂ _)
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨degree, character⟩, rfl⟩
    change star (bandMoment bound degree character) ∈ Algebra.adjoin ℂ _
    rw [bandMoment_star]
    exact Algebra.subset_adjoin ⟨(degree, -character), rfl⟩

private theorem bandMoment_span (bound : ℝ) : (bandMomentAlgebra bound).toSubalgebra.toSubmodule =
    Submodule.span ℂ (range fun mode : ℕ × (ℕ →₀ ℤ) ↦ bandMoment bound mode.1 mode.2) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro value hvalue
  refine Submonoid.closure_induction (fun _ ↦ id) ⟨(0, 0), bandMoment_zero bound⟩ ?_ hvalue
  rintro _ _ _ _ ⟨first, rfl⟩ ⟨last, rfl⟩
  exact ⟨(first.1 + last.1, first.2 + last.2), (bandMoment_mul bound first last).symm⟩

private theorem bandMoment_separatesPoints (bound : ℝ) :
    (bandMomentAlgebra bound).SeparatesPoints := by
  intro first last hne
  have hmem (mode : ℕ × (ℕ →₀ ℤ)) : bandMoment bound mode.1 mode.2 ∈ bandMomentAlgebra bound :=
    Algebra.subset_adjoin ⟨mode, rfl⟩
  by_cases hreal : first.1 = last.1
  · have hphase : first.2 ≠ last.2 := fun heq ↦ hne (Prod.ext hreal heq)
    obtain ⟨coordinate, hcoord⟩ := Function.ne_iff.mp hphase
    refine ⟨_, ⟨_, hmem (0, Finsupp.single coordinate 1), rfl⟩, ?_⟩
    change bandMoment bound 0 (Finsupp.single coordinate 1) first ≠
      bandMoment bound 0 (Finsupp.single coordinate 1) last
    simpa only [bandMoment, ContinuousMap.coe_mk, pow_zero, Complex.ofReal_one, one_mul,
      phaseMode, phaseCharacter_single, one_zsmul] using fun heq ↦ hcoord
        (AddCircle.injective_toCircle one_ne_zero (Subtype.ext heq))
  · refine ⟨_, ⟨_, hmem (1, 0), rfl⟩, ?_⟩
    change bandMoment bound 1 0 first ≠ bandMoment bound 1 0 last
    simpa [bandMoment, phaseMode, phaseCharacter] using
      (fun heq ↦ hreal (Subtype.ext heq) : (first.1 : ℝ) ≠ (last.1 : ℝ))

private noncomputable def bandAverage {bound : ℝ} (hbound : 0 ≤ bound)
    (scale : ℝ) (frequency : PhaseProduct) (test : C(PhaseBand bound, ℂ)) : ℂ :=
  (∑ entry ∈ Finset.range ⌊bound * scale⌋₊,
    test (bandProjection hbound (phaseSample scale frequency (entry + 1 : ℕ)))) / (scale : ℂ)

private theorem bandProjection_sample_fst {bound scale : ℝ} (hbound : 0 ≤ bound)
    (hscale : 0 < scale) (frequency : PhaseProduct) {entry : ℕ}
    (hentry : entry ∈ Finset.range ⌊bound * scale⌋₊) :
    ((bandProjection hbound (phaseSample scale frequency (entry + 1 : ℕ))).1 : ℝ) =
      ((entry + 1 : ℕ) : ℝ) / scale := by
  have hle : ((entry + 1 : ℕ) : ℝ) ≤ (⌊bound * scale⌋₊ : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hentry)
  change ((projIcc 0 bound hbound ((((entry + 1 : ℕ) : ℤ) : ℝ) / scale)) : ℝ) = _
  rw [Int.cast_natCast, projIcc_of_mem]
  exact ⟨by positivity, (div_le_div_of_nonneg_right hle hscale.le).trans
    (floor_div_le hbound hscale)⟩

private theorem bandAverage_moment {bound scale : ℝ} (hbound : 0 ≤ bound) (hscale : 0 < scale)
    (frequency : PhaseProduct) (degree : ℕ) (character : ℕ →₀ ℤ) :
    bandAverage hbound scale frequency (bandMoment bound degree character) =
      sampledMoment scale bound frequency degree character := by
  unfold bandAverage sampledMoment
  congr 1
  refine Finset.sum_congr rfl fun entry hentry ↦ ?_
  simp only [bandMoment, ContinuousMap.coe_mk]
  rw [bandProjection_sample_fst hbound hscale _ hentry]
  simp only [bandProjection, phaseSample, natCast_zsmul]

private noncomputable def bandIntegral {bound : ℝ} (hbound : 0 ≤ bound)
    (haar : Measure PhaseProduct) (test : C(PhaseBand bound, ℂ)) : ℂ :=
  ∫ point, test (bandProjection hbound point) ∂phaseBandMeasure bound haar

private theorem bandIntegral_moment {bound : ℝ} (hbound : 0 ≤ bound)
    (haar : Measure PhaseProduct) (hmass : haar univ = 1) (degree : ℕ) (character : ℕ →₀ ℤ) :
    bandIntegral hbound haar (bandMoment bound degree character) =
      ((∫ real in (0 : ℝ)..bound, real ^ degree : ℝ) : ℂ) *
        ∫ phase, phaseMode character phase ∂haar := by
  let : IsProbabilityMeasure haar := ⟨hmass⟩
  unfold bandIntegral
  calc
    _ = ∫ point : ℝ × PhaseProduct, (((point.1 ^ degree : ℝ) : ℂ) * phaseMode character point.2)
        ∂phaseBandMeasure bound haar := by
      apply integral_congr_ae
      filter_upwards [ae_mem_phaseBand haar hmass (bound := bound)] with point hpoint
      simp only [bandMoment, ContinuousMap.coe_mk, bandProjection,
        projIcc_of_mem hbound (Ioc_subset_Icc_self hpoint)]
    _ = _ := by
      rw [phaseBandMeasure, integral_prod_mul (fun real : ℝ ↦ (↑(real ^ degree) : ℂ))
        (phaseMode character), integral_complex_ofReal, intervalIntegral.integral_of_le hbound]

private theorem tendsto_bandAverage_moment {scale : ℕ → ℝ} (hscale : ∀ index, 0 < scale index)
    (hdiverge : Tendsto scale atTop atTop) {frequency : ℕ → PhaseProduct}
    (hrates : HasPhaseRates scale frequency
      (phaseRelations (zeroRateGroup scale frequency : Set PhaseProduct)))
    (haar : Measure PhaseProduct) (hmass : haar univ = 1)
    (hae : ∀ᵐ phase ∂haar, phase ∈ zeroRateGroup scale frequency)
    (htranslate : ∀ phase ∈ zeroRateGroup scale frequency,
      Measure.map (fun value ↦ phase + value) haar = haar)
    {bound : ℝ} (hbound : 0 ≤ bound) (degree : ℕ) (character : ℕ →₀ ℤ) :
    Tendsto (fun index ↦ bandAverage hbound (scale index) (frequency index)
      (bandMoment bound degree character)) atTop
      (𝓝 (bandIntegral hbound haar (bandMoment bound degree character))) := by
  classical
  simp only [bandAverage_moment hbound (hscale _), bandIntegral_moment hbound haar hmass,
    integral_phaseMode _ haar hmass hae htranslate]
  split_ifs with hrel
  · rw [mul_one]
    have hreal := tendsto_scaledPowerSum hscale hdiverge hbound degree
    have hcomplex := (Complex.continuous_ofReal.tendsto _).comp hreal
    have hcount := tendsto_countMoment hscale hbound hrel degree
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      hcount.add hcomplex
  · rw [mul_zero]
    exact tendsto_sampledMoment_zero hscale hbound degree ((hrates character).2 hrel)

private noncomputable def bandAverageLinear {bound : ℝ} (hbound : 0 ≤ bound)
    (scale : ℝ) (frequency : PhaseProduct) : C(PhaseBand bound, ℂ) →ₗ[ℂ] ℂ where
  toFun := bandAverage hbound scale frequency
  map_add' first last := by
    simp only [bandAverage, ContinuousMap.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' scalar test := by
    simp only [bandAverage, ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc,
      RingHom.id_apply]

private theorem norm_bandAverage_le {bound scale : ℝ} (hbound : 0 ≤ bound) (hscale : 0 < scale)
    (frequency : PhaseProduct) (test : C(PhaseBand bound, ℂ)) :
    ‖bandAverageLinear hbound scale frequency test‖ ≤ bound * ‖test‖ := by
  change ‖bandAverage hbound scale frequency test‖ ≤ _
  unfold bandAverage
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hscale.le]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) hscale.le).trans ?_
  calc
    _ ≤ ((⌊bound * scale⌋₊ : ℝ) * ‖test‖) / scale := by
      apply div_le_div_of_nonneg_right _ hscale.le
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.range ⌊bound * scale⌋₊)
          (fun entry _ ↦ test.norm_coe_le_norm
            (bandProjection hbound (phaseSample scale frequency (entry + 1 : ℕ))))
    _ ≤ _ := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (floor_div_le hbound hscale) (norm_nonneg _)

private theorem integrable_bandProjection {bound : ℝ} (hbound : 0 ≤ bound)
    (haar : Measure PhaseProduct) [IsFiniteMeasure (phaseBandMeasure bound haar)]
    (test : C(PhaseBand bound, ℂ)) :
    Integrable (fun point ↦ test (bandProjection hbound point)) (phaseBandMeasure bound haar) :=
  (integrable_const ‖test‖).mono' ((test.continuous.comp
    (continuous_bandProjection hbound)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ test.norm_coe_le_norm _)

private noncomputable def bandIntegralLinear {bound : ℝ} (hbound : 0 ≤ bound)
    (haar : Measure PhaseProduct) [IsFiniteMeasure (phaseBandMeasure bound haar)] :
    C(PhaseBand bound, ℂ) →ₗ[ℂ] ℂ where
  toFun := bandIntegral hbound haar
  map_add' first last := integral_add (integrable_bandProjection hbound haar first)
    (integrable_bandProjection hbound haar last)
  map_smul' scalar test :=
    integral_const_mul scalar (fun point ↦ test (bandProjection hbound point))

private theorem norm_bandIntegral_le {bound : ℝ} (hbound : 0 ≤ bound) (haar : Measure PhaseProduct)
    (hmass : haar univ = 1) [IsFiniteMeasure (phaseBandMeasure bound haar)]
    (test : C(PhaseBand bound, ℂ)) : ‖bandIntegralLinear hbound haar test‖ ≤ bound * ‖test‖ := by
  change ‖bandIntegral hbound haar test‖ ≤ _
  unfold bandIntegral
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun _ ↦
    test.norm_coe_le_norm _)).trans ?_
  rw [measureReal_def, phaseBandMeasure_univ haar hmass, ENNReal.toReal_ofReal hbound, mul_comm]

private theorem tendsto_bandAverage {scale : ℕ → ℝ} (hscale : ∀ index, 0 < scale index)
    (hdiverge : Tendsto scale atTop atTop) {frequency : ℕ → PhaseProduct}
    (hrates : HasPhaseRates scale frequency
      (phaseRelations (zeroRateGroup scale frequency : Set PhaseProduct)))
    (haar : Measure PhaseProduct) (hmass : haar univ = 1)
    (hae : ∀ᵐ phase ∂haar, phase ∈ zeroRateGroup scale frequency)
    (htranslate : ∀ phase ∈ zeroRateGroup scale frequency,
      Measure.map (fun value ↦ phase + value) haar = haar)
    {bound : ℝ} (hbound : 0 ≤ bound) (test : C(PhaseBand bound, ℂ)) :
    Tendsto (fun index ↦ bandAverage hbound (scale index) (frequency index) test) atTop
      (𝓝 (bandIntegral hbound haar test)) := by
  let : IsFiniteMeasure (phaseBandMeasure bound haar) :=
    ⟨by rw [phaseBandMeasure_univ haar hmass]; exact ENNReal.ofReal_lt_top⟩
  let sample := fun index ↦ bandAverageLinear hbound (scale index) (frequency index)
  let mean := bandIntegralLinear hbound haar
  let modes := range fun mode : ℕ × (ℕ →₀ ℤ) ↦ bandMoment bound mode.1 mode.2
  have hdense : Dense (Submodule.span ℂ modes : Set C(PhaseBand bound, ℂ)) := by
    have heq := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (bandMomentAlgebra bound) (bandMoment_separatesPoints bound)
    rw [← bandMoment_span bound, dense_iff_closure_eq]
    exact congrArg (fun algebra : StarSubalgebra ℂ C(PhaseBand bound, ℂ) ↦
      (algebra : Set C(PhaseBand bound, ℂ))) heq
  refine LinearMap.tendsto_apply_of_dense_of_norm_le (Submodule.span ℂ modes) hdense sample mean
    hbound
    (fun index ↦ norm_bandAverage_le hbound (hscale index) (frequency index))
    (norm_bandIntegral_le hbound haar hmass) (fun value hvalue ↦ ?_) test
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hvalue
  · rintro _ ⟨⟨degree, character⟩, rfl⟩
    exact tendsto_bandAverage_moment hscale hdiverge hrates haar hmass hae htranslate
      hbound degree character
  · simp only [map_zero]; exact tendsto_const_nhds
  · intro first last _ _ hfirst hlast
    simpa only [map_add] using hfirst.add hlast
  · intro scalar value _ hvalue
    simpa only [map_smul, smul_eq_mul] using tendsto_const_nhds.mul hvalue

private theorem phase_tsum_eq_sum {scale bound : ℝ} (hscale : 0 < scale)
    (frequency : PhaseProduct) (test : ℝ × PhaseProduct → ℝ)
    (hzero : ∀ point, bound < point.1 → test point = 0) :
    (∑' entry : ℤ, if 0 < entry then test (phaseSample scale frequency entry) else 0) =
      ∑ entry ∈ Finset.range ⌊bound * scale⌋₊,
        test (phaseSample scale frequency (entry + 1 : ℕ)) := by
  classical
  let liftEntry (entry : ℕ) : ℤ := ((entry + 1 : ℕ) : ℤ)
  let entries := Finset.range ⌊bound * scale⌋₊
  rw [tsum_eq_sum (s := entries.image liftEntry)]
  · rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun entry _ ↦ ite_eq_left (by dsimp [liftEntry]; positivity)
    · intro first _ last _ heq
      dsimp [liftEntry] at heq
      omega
  · intro entry hentry
    split_ifs with hpos
    · apply hzero
      apply (lt_div_iff₀ hscale).mpr
      by_contra! hle
      obtain ⟨entryNat, hnat⟩ := Int.eq_ofNat_of_zero_le hpos.le
      subst entry
      have hnpos : 0 < entryNat := by exact_mod_cast hpos
      obtain ⟨previous, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
      have hle' : ((previous + 1 : ℕ) : ℝ) ≤ bound * scale := by exact_mod_cast hle
      have hfloor := (Nat.le_floor_iff' (Nat.succ_ne_zero previous)).mpr hle'
      exact hentry (Finset.mem_image.mpr ⟨previous, Finset.mem_range.mpr hfloor, rfl⟩)
    · rfl

private theorem integral_phaseBand_eq {bound : ℝ} (haar : Measure PhaseProduct)
    (hmass : haar univ = 1)
    (test : ℝ × PhaseProduct → ℝ) (hzero : ∀ point, bound < point.1 → test point = 0) :
    (∫ point, test point ∂phaseBandMeasure bound haar) =
      ∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar := by
  let : IsProbabilityMeasure haar := ⟨hmass⟩
  have hrestrict : phaseBandMeasure bound haar =
      ((volume.restrict (Ioi (0 : ℝ))).prod haar).restrict
        (Iic bound ×ˢ (univ : Set PhaseProduct)) := by
    rw [phaseBandMeasure, Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_restrict (by measurability), prod_inter_prod, inter_self,
      inter_comm (Iic bound), Ioi_inter_Iic]
  rw [hrestrict]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun point hpoint ↦ hzero point ?_
  simpa only [mem_prod, mem_Iic, mem_univ, and_true, not_le] using hpoint

private theorem tendsto_phaseSample_of_hasPhaseRates {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    {frequency : ℕ → PhaseProduct}
    (hrates : HasPhaseRates scale frequency
      (phaseRelations (zeroRateGroup scale frequency : Set PhaseProduct)))
    (haar : Measure PhaseProduct) (hmass : haar univ = 1)
    (hae : ∀ᵐ phase ∂haar, phase ∈ zeroRateGroup scale frequency)
    (htranslate : ∀ phase ∈ zeroRateGroup scale frequency,
      Measure.map (fun value ↦ phase + value) haar = haar)
    (test : ℝ × PhaseProduct → ℝ) (hcontinuous : Continuous test)
    (hsupport : HasCompactSupport test) :
    Tendsto (fun index ↦ (∑' entry : ℤ,
      if 0 < entry then test (phaseSample (scale index) (frequency index) entry) else 0) /
        scale index) atTop
      (𝓝 (∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar)) := by
  obtain ⟨upper, hupper⟩ := (hsupport.image continuous_fst).bddAbove
  let bound := max 1 upper
  have hbound : 0 ≤ bound := zero_le_one.trans (le_max_left _ _)
  have hzero (point : ℝ × PhaseProduct) (hpoint : bound < point.1) : test point = 0 := by
    by_contra hne
    exact (not_lt_of_ge (hupper (mem_image_of_mem Prod.fst (subset_tsupport _ hne))))
      ((le_max_right _ _).trans_lt hpoint)
  let testBand : C(PhaseBand bound, ℂ) :=
    ⟨fun point ↦ (test ((point.1 : ℝ), point.2) : ℂ),
      Complex.continuous_ofReal.comp (hcontinuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))⟩
  have htend := tendsto_bandAverage hscale hdiverge hrates haar hmass hae htranslate hbound testBand
  have hsample (index : ℕ) : bandAverage hbound (scale index) (frequency index) testBand =
      (((∑' entry : ℤ, if 0 < entry then test (phaseSample (scale index) (frequency index) entry)
        else 0) / scale index : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, phase_tsum_eq_sum (hscale index) _ _ hzero,
      Complex.ofReal_sum, bandAverage]
    congr 1
    refine Finset.sum_congr rfl fun entry hentry ↦ ?_
    change (test (((bandProjection hbound (phaseSample (scale index) (frequency index)
      (entry + 1 : ℕ))).1 : ℝ), _) : ℂ) = _
    rw [bandProjection_sample_fst hbound (hscale index) _ hentry]
    simp only [phaseSample, Int.cast_natCast, bandProjection]
  have hintegral : bandIntegral hbound haar testBand =
      ((∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar : ℝ) : ℂ) := by
    rw [← integral_phaseBand_eq haar hmass test hzero, ← integral_complex_ofReal, bandIntegral]
    apply integral_congr_ae
    filter_upwards [ae_mem_phaseBand haar hmass (bound := bound)] with point hpoint
    simp only [testBand, ContinuousMap.coe_mk, bandProjection,
      projIcc_of_mem hbound (Ioc_subset_Icc_self hpoint), Prod.eta]
  simp only [hsample, hintegral] at htend
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp htend

theorem exists_tendsto_phaseSample_and_phaseRelations_of_hasPhaseRateDichotomy
    (scale : ℕ → ℝ) (hscale : ∀ index, 0 < scale index)
    (hdiverge : Tendsto scale atTop atTop) (frequency : ℕ → PhaseProduct)
    (shift : PhaseProduct) (hshift : Tendsto frequency atTop (𝓝 shift))
    (hrate : HasPhaseRateDichotomy scale frequency) :
    ∃ (group : AddSubgroup PhaseProduct) (haar : Measure PhaseProduct),
      (∀ phase, (∀ character ∈ phaseRelations (group : Set PhaseProduct),
        phaseCharacter character phase = 0) → phase ∈ group) ∧
      IsClosed (group : Set PhaseProduct) ∧ shift ∈ group ∧
      HasPhaseRates scale frequency (phaseRelations (group : Set PhaseProduct)) ∧
      haar univ = 1 ∧ (∀ᵐ phase ∂haar, phase ∈ group) ∧
      (∀ phase ∈ group, Measure.map (fun value ↦ phase + value) haar = haar) ∧
      (∀ (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
        Tendsto (fun index ↦ (∑' entry : ℤ,
          if 0 < entry then test (phaseSample (scale index) (frequency index) entry) else 0) /
            scale index) atTop
          (𝓝 (∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar))) := by
  let group := zeroRateGroup scale frequency
  have hclosed : IsClosed (group : Set PhaseProduct) := isClosed_zeroRateGroup scale frequency
  obtain ⟨haar, hmass, hae, htranslate⟩ :=
    Measure.exists_add_left_invariant_probability_of_isClosed group hclosed
  have hrates := hasPhaseRates_zeroRateGroup hscale hdiverge hrate
  have hmem (phase : PhaseProduct)
      (hphase : ∀ character ∈ phaseRelations (group : Set PhaseProduct),
        phaseCharacter character phase = 0) : phase ∈ group :=
    mem_zeroRateGroup.mpr fun character hzero ↦
      hphase character fun point hpoint ↦ mem_zeroRateGroup.mp hpoint character hzero
  exact ⟨group, haar, hmem, hclosed, shift_mem_zeroRateGroup hdiverge hshift, hrates,
    hmass, hae, htranslate, tendsto_phaseSample_of_hasPhaseRates hscale hdiverge hrates haar hmass
      hae htranslate⟩

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
