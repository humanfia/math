module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.CountableCharacterGroup
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.SubgroupExtension
import Mathlib.Data.Finsupp.Encodable
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Sequences

/-! Adapted from the supplied file `Submission/Erdos197/Topology/Algebra/PhaseDrift.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter
open Filter Set
open scoped Topology

namespace Erdos197

private noncomputable def phaseRepresentative (phase : AddCircle (1 : ℝ)) : ℝ :=
  AddCircle.equivIco (1 : ℝ) (-(1 / 2)) phase

private theorem coe_phaseRepresentative (phase : AddCircle (1 : ℝ)) :
    (phaseRepresentative phase : AddCircle (1 : ℝ)) = phase :=
  AddCircle.coe_equivIco

private theorem phaseRepresentative_coe {value : ℝ} (hvalue : |value| < 1 / 2) :
    phaseRepresentative (value : AddCircle (1 : ℝ)) = value := by
  apply AddCircle.equivIco_coe_of_mem
  obtain ⟨hlower, hupper⟩ := abs_lt.mp hvalue
  exact ⟨hlower.le, by linarith⟩

private theorem abs_phaseRepresentative (phase : AddCircle (1 : ℝ)) :
    |phaseRepresentative phase| = ‖phase‖ := by
  have hmem := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) phase).property
  have hbound : |phaseRepresentative phase| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one, abs_le]
    have hupper : phaseRepresentative phase < -(1 / 2) + 1 := hmem.2
    exact ⟨hmem.1, by linarith⟩
  rw [← (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 hbound, coe_phaseRepresentative]

private noncomputable def signedPhaseRate (scale : ℕ → ℝ) (phase : ℕ → AddCircle (1 : ℝ)) :
    ℕ → ℝ :=
  fun index ↦ scale index * phaseRepresentative (phase index)

private theorem abs_signedPhaseRate {scale : ℕ → ℝ} (hscale : ∀ index, 0 ≤ scale index)
    (phase : ℕ → AddCircle (1 : ℝ)) (index : ℕ) :
    |signedPhaseRate scale phase index| = scale index * ‖phase index‖ := by
  rw [signedPhaseRate, abs_mul, abs_of_nonneg (hscale index), abs_phaseRepresentative]

private theorem tendsto_signedPhaseRate_zero (scale : ℕ → ℝ) :
    Tendsto (signedPhaseRate scale (fun _ ↦ 0)) atTop (𝓝 0) := by
  have hrep : phaseRepresentative 0 = 0 := by
    simpa only [AddCircle.coe_zero] using phaseRepresentative_coe (value := 0) (by norm_num)
  unfold signedPhaseRate
  simpa only [hrep, mul_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))

private theorem tendsto_phaseRepresentative_of_tendsto_signedPhaseRate {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    {phase : ℕ → AddCircle (1 : ℝ)} {limit : ℝ}
    (hlimit : Tendsto (signedPhaseRate scale phase) atTop (𝓝 limit)) :
    Tendsto (fun index ↦ phaseRepresentative (phase index)) atTop (𝓝 0) := by
  simpa only [signedPhaseRate, mul_div_cancel_left₀ _ (hscale _).ne'] using
    hlimit.div_atTop hdiverge

private theorem tendsto_signedPhaseRate_add {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    {first second : ℕ → AddCircle (1 : ℝ)} {firstLimit secondLimit : ℝ}
    (hfirst : Tendsto (signedPhaseRate scale first) atTop (𝓝 firstLimit))
    (hsecond : Tendsto (signedPhaseRate scale second) atTop (𝓝 secondLimit)) :
    Tendsto (signedPhaseRate scale (first + second)) atTop (𝓝 (firstLimit + secondLimit)) := by
  have hsmall :=
    (tendsto_phaseRepresentative_of_tendsto_signedPhaseRate hscale hdiverge hfirst).add
      (tendsto_phaseRepresentative_of_tendsto_signedPhaseRate hscale hdiverge hsecond)
  rw [add_zero] at hsmall
  refine (hfirst.add hsecond).congr' ?_
  filter_upwards [Metric.tendsto_nhds.mp hsmall (1 / 2) (by norm_num)] with index hindex
  rw [Real.dist_eq, sub_zero] at hindex
  have hrep := phaseRepresentative_coe hindex
  rw [AddCircle.coe_add, coe_phaseRepresentative, coe_phaseRepresentative] at hrep
  change _ = scale index * phaseRepresentative (first index + second index)
  rw [hrep, signedPhaseRate, signedPhaseRate, mul_add]

private theorem tendsto_signedPhaseRate_neg {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    {phase : ℕ → AddCircle (1 : ℝ)} {limit : ℝ}
    (hlimit : Tendsto (signedPhaseRate scale phase) atTop (𝓝 limit)) :
    Tendsto (signedPhaseRate scale (-phase)) atTop (𝓝 (-limit)) := by
  have hsmall := (tendsto_phaseRepresentative_of_tendsto_signedPhaseRate
    hscale hdiverge hlimit).neg
  rw [neg_zero] at hsmall
  refine hlimit.neg.congr' ?_
  filter_upwards [Metric.tendsto_nhds.mp hsmall (1 / 2) (by norm_num)] with index hindex
  rw [Real.dist_eq, sub_zero] at hindex
  have hrep := phaseRepresentative_coe hindex
  rw [AddCircle.coe_neg, coe_phaseRepresentative] at hrep
  change _ = scale index * phaseRepresentative (-phase index)
  rw [hrep, mul_neg, signedPhaseRate]

private def finitePhaseRates {Group : Type*} [AddCommGroup Group]
    (evaluate : ℕ → Group →+ AddCircle (1 : ℝ)) (scale : ℕ → ℝ)
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop) :
    AddSubgroup Group where
  carrier := {element | ∃ limit : ℝ,
    Tendsto (signedPhaseRate scale (fun index ↦ evaluate index element)) atTop (𝓝 limit)}
  zero_mem' := by
    exact ⟨0, by simpa only [map_zero] using tendsto_signedPhaseRate_zero scale⟩
  add_mem' := by
    rintro first second ⟨firstLimit, hfirst⟩ ⟨secondLimit, hsecond⟩
    refine ⟨firstLimit + secondLimit, ?_⟩
    have hfun : (fun index ↦ evaluate index (first + second)) =
        (fun index ↦ evaluate index first) + (fun index ↦ evaluate index second) :=
      funext fun index ↦ map_add (evaluate index) first second
    rw [hfun]
    exact tendsto_signedPhaseRate_add hscale hdiverge hfirst hsecond
  neg_mem' := by
    rintro phase ⟨limit, hlimit⟩
    refine ⟨-limit, ?_⟩
    have hfun : (fun index ↦ evaluate index (-phase)) = -(fun index ↦ evaluate index phase) :=
      funext fun index ↦ map_neg (evaluate index) phase
    rw [hfun]
    exact tendsto_signedPhaseRate_neg hscale hdiverge hlimit

private theorem exists_finitePhaseRates_drift {Group : Type*} [AddCommGroup Group]
    (evaluate : ℕ → Group →+ AddCircle (1 : ℝ)) (scale : ℕ → ℝ)
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop) :
    ∃ drift : finitePhaseRates evaluate scale hscale hdiverge →+ ℝ,
      ∀ element : finitePhaseRates evaluate scale hscale hdiverge,
        Tendsto (signedPhaseRate scale (fun index ↦ evaluate index element)) atTop
          (𝓝 (drift element)) := by
  let rates := finitePhaseRates evaluate scale hscale hdiverge
  have hexists (element : rates) : ∃ limit : ℝ,
      Tendsto (signedPhaseRate scale (fun index ↦ evaluate index element)) atTop (𝓝 limit) :=
    element.property
  choose limit hlimit using hexists
  refine ⟨{ toFun := limit, map_zero' := ?_, map_add' := ?_ }, hlimit⟩
  · refine tendsto_nhds_unique (hlimit 0) ?_
    simpa only [AddSubgroup.coe_zero, map_zero] using tendsto_signedPhaseRate_zero scale
  · intro first second
    refine tendsto_nhds_unique (hlimit (first + second)) ?_
    have hfun : (fun index ↦ evaluate index ((first + second : rates) : Group)) =
        (fun index ↦ evaluate index (first : Group)) +
          (fun index ↦ evaluate index (second : Group)) :=
      funext fun index ↦ map_add (evaluate index) (first : Group) (second : Group)
    rw [hfun]
    exact tendsto_signedPhaseRate_add hscale hdiverge (hlimit first) (hlimit second)

private theorem tendsto_adjustedPhaseRate_zero {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) {phase : ℕ → AddCircle (1 : ℝ)} {drift : ℝ}
    (hlimit : Tendsto (signedPhaseRate scale phase) atTop (𝓝 drift)) :
    Tendsto (fun index ↦ scale index *
      ‖phase index - ((drift / scale index : ℝ) : AddCircle (1 : ℝ))‖) atTop (𝓝 0) := by
  have herr : Tendsto (fun index ↦ |signedPhaseRate scale phase index - drift|) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ ↦ drift) atTop (𝓝 drift) := tendsto_const_nhds
    simpa only [sub_self, abs_zero] using (hlimit.sub hconst).abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr
    (fun index ↦ mul_nonneg (hscale index).le (norm_nonneg _)) fun index ↦ ?_
  calc
    _ = scale index * ‖((phaseRepresentative (phase index) - drift / scale index : ℝ) :
        AddCircle (1 : ℝ))‖ := by rw [AddCircle.coe_sub, coe_phaseRepresentative]
    _ ≤ scale index * |phaseRepresentative (phase index) - drift / scale index| := by
      apply mul_le_mul_of_nonneg_left _ (hscale index).le
      exact Real.norm_eq_abs _ ▸ QuotientAddGroup.norm_mk_le_norm
    _ = |scale index * (phaseRepresentative (phase index) - drift / scale index)| := by
      rw [abs_mul, abs_of_nonneg (hscale index).le]
    _ = _ := by rw [mul_sub, mul_div_cancel₀ _ (hscale index).ne', signedPhaseRate]

private theorem tendsto_adjustedPhaseRate_atTop {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) {phase : ℕ → AddCircle (1 : ℝ)} (drift : ℝ)
    (hlimit : Tendsto (fun index ↦ scale index * ‖phase index‖) atTop atTop) :
    Tendsto (fun index ↦ scale index *
      ‖phase index - ((drift / scale index : ℝ) : AddCircle (1 : ℝ))‖) atTop atTop := by
  refine tendsto_atTop.mpr fun bound ↦ ?_
  filter_upwards [tendsto_atTop.mp hlimit (bound + |drift|)] with index hindex
  have hshift : scale index * ‖((drift / scale index : ℝ) : AddCircle (1 : ℝ))‖ ≤ |drift| := by
    calc
      _ ≤ scale index * |drift / scale index| := by
        apply mul_le_mul_of_nonneg_left _ (hscale index).le
        exact Real.norm_eq_abs _ ▸ QuotientAddGroup.norm_mk_le_norm
      _ = |scale index * (drift / scale index)| := by
        rw [abs_mul, abs_of_nonneg (hscale index).le]
      _ = _ := by rw [mul_div_cancel₀ _ (hscale index).ne']
  have htriangle := norm_add_le
    (phase index - ((drift / scale index : ℝ) : AddCircle (1 : ℝ)))
    ((drift / scale index : ℝ) : AddCircle (1 : ℝ))
  rw [sub_add_cancel] at htriangle
  have := mul_le_mul_of_nonneg_left htriangle (hscale index).le
  rw [mul_add] at this
  linarith

private theorem phaseRate_atTop_or_tendsto_signedPhaseRate {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) {phase : ℕ → AddCircle (1 : ℝ)} {limit : EReal}
    (hlimit : Tendsto (fun index ↦ (signedPhaseRate scale phase index : EReal)) atTop (𝓝 limit)) :
    Tendsto (fun index ↦ scale index * ‖phase index‖) atTop atTop ∨
      ∃ value : ℝ, Tendsto (signedPhaseRate scale phase) atTop (𝓝 value) := by
  cases limit using EReal.rec with
  | bot =>
    left
    simp_rw [← abs_signedPhaseRate (fun index ↦ (hscale index).le)]
    exact tendsto_atTop_mono (fun _ ↦ neg_le_abs _) <|
      tendsto_neg_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.mp hlimit)
  | coe value => exact Or.inr ⟨value, EReal.tendsto_coe.mp hlimit⟩
  | top =>
    left
    simp_rw [← abs_signedPhaseRate (fun index ↦ (hscale index).le)]
    exact tendsto_atTop_mono (fun _ ↦ le_abs_self _) (EReal.tendsto_coe_nhds_top_iff.mp hlimit)

private noncomputable def characterSumHom {Group : Type*} [AddCommGroup Group]
    (coordinate : ℕ → Group) : (ℕ →₀ ℤ) →+ Group :=
  Finsupp.liftAddHom fun index ↦
    { toFun := fun coefficient ↦ coefficient • coordinate index
      map_zero' := zero_zsmul _
      map_add' := fun _ _ ↦ add_zsmul _ _ _ }

private theorem map_characterSumHom {Group : Type*} [AddCommGroup Group]
    (coordinate : ℕ → Group) (evaluate : Group →+ AddCircle (1 : ℝ)) (character : ℕ →₀ ℤ) :
    evaluate (characterSumHom coordinate character) =
      phaseCharacter character (fun index ↦ evaluate (coordinate index)) := by
  simp only [characterSumHom, Finsupp.liftAddHom_apply, phaseCharacter, Finsupp.sum,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_zsmul]

private theorem drift_eq_zero_of_dichotomy {Group : Type*} [AddCommGroup Group]
    {evaluate : ℕ → Group →+ AddCircle (1 : ℝ)} {scale : ℕ → ℝ}
    {hscale : ∀ index, 0 < scale index} {hdiverge : Tendsto scale atTop atTop}
    {drift : finitePhaseRates evaluate scale hscale hdiverge →+ ℝ}
    (hdrift : ∀ element : finitePhaseRates evaluate scale hscale hdiverge,
      Tendsto (signedPhaseRate scale (fun index ↦ evaluate index element)) atTop
        (𝓝 (drift element)))
    (element : finitePhaseRates evaluate scale hscale hdiverge)
    (hdichotomy : Tendsto (fun index ↦ scale index * ‖evaluate index element‖) atTop (𝓝 0) ∨
      Tendsto (fun index ↦ scale index * ‖evaluate index element‖) atTop atTop) :
    drift element = 0 := by
  have hrate : Tendsto (fun index ↦ scale index * ‖evaluate index element‖) atTop
      (𝓝 |drift element|) := by
    simpa only [abs_signedPhaseRate (fun index ↦ (hscale index).le)] using (hdrift element).abs
  rcases hdichotomy with hzero | hinfinite
  · exact abs_eq_zero.mp (tendsto_nhds_unique hrate hzero)
  · exact (not_tendsto_nhds_of_tendsto_atTop hinfinite _ hrate).elim

private theorem drift_eq_zero_of_mem_sup_torsion {Group : Type*} [AddCommGroup Group]
    {rates fixed : AddSubgroup Group} (drift : rates →+ ℝ)
    (hzero : ∀ element : rates, (element : Group) ∈ fixed → drift element = 0)
    (element : rates) (hmem : (element : Group) ∈ fixed ⊔ AddCommGroup.torsion Group) :
    drift element = 0 := by
  obtain ⟨other, hother, torsion, htorsion, hsum⟩ := AddSubgroup.mem_sup.mp hmem
  obtain ⟨order, horder, hmul⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp htorsion
  have hfixed : ((order • element : rates) : Group) ∈ fixed := by
    change order • (element : Group) ∈ fixed
    rw [← hsum, nsmul_add, hmul, add_zero]
    exact fixed.nsmul_mem hother order
  have h := hzero (order • element) hfixed
  rw [map_nsmul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast horder.ne')

private noncomputable def phaseAdjustment {Group : Type*} [AddCommGroup Group]
    (evaluate : Group →+ AddCircle (1 : ℝ)) (drift : Group →+ ℝ) (scale : ℝ) :
    Group →+ AddCircle (1 : ℝ) where
  toFun element := evaluate element - ((drift element / scale : ℝ) : AddCircle (1 : ℝ))
  map_zero' := by simp
  map_add' first second := by
    simp only [map_add, add_div, AddCircle.coe_add]
    abel

private noncomputable def phaseSequenceLift
    (generator : (ℕ ⊕ (ℕ ⊕ ℕ)) → ℕ → AddCircle (1 : ℝ)) :
    ((ℕ ⊕ (ℕ ⊕ ℕ)) →₀ ℚ) →ₗ[ℚ] (ℕ → ℝ) :=
  Finsupp.lsum ℚ fun tag ↦
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (fun sample ↦ phaseRepresentative (generator tag sample))

private noncomputable def phaseSequenceHom
    (generator : (ℕ ⊕ (ℕ ⊕ ℕ)) → ℕ → AddCircle (1 : ℝ)) :
    ((ℕ ⊕ (ℕ ⊕ ℕ)) →₀ ℚ) →+ (ℕ → AddCircle (1 : ℝ)) :=
  let lift := phaseSequenceLift generator
  { toFun := fun coeff sample ↦ (lift coeff sample : AddCircle (1 : ℝ))
    map_zero' := by
      funext sample
      change (lift 0 sample : AddCircle (1 : ℝ)) = 0
      rw [map_zero, Pi.zero_apply, AddCircle.coe_zero]
    map_add' := by
      intro first second
      funext sample
      change (lift (first + second) sample : AddCircle (1 : ℝ)) =
        (lift first sample : AddCircle (1 : ℝ)) + (lift second sample : AddCircle (1 : ℝ))
      rw [map_add, Pi.add_apply, AddCircle.coe_add] }

private theorem phaseSequenceHom_single
    (generator : (ℕ ⊕ (ℕ ⊕ ℕ)) → ℕ → AddCircle (1 : ℝ)) (tag : ℕ ⊕ (ℕ ⊕ ℕ)) :
    phaseSequenceHom generator (Finsupp.single tag 1) = generator tag := by
  funext sample
  change (phaseSequenceLift generator (Finsupp.single tag 1) sample : AddCircle (1 : ℝ)) = _
  rw [phaseSequenceLift, Finsupp.lsum_single]
  simpa only [LinearMap.smulRight_apply, LinearMap.id_coe, id_eq, one_smul] using
    coe_phaseRepresentative (generator tag sample)

private theorem exists_nsmul_eq_phaseSequenceHom_range
    (generator : (ℕ ⊕ (ℕ ⊕ ℕ)) → ℕ → AddCircle (1 : ℝ))
    (element : (phaseSequenceHom generator).range) {order : ℕ} (horder : 0 < order) :
    ∃ root : (phaseSequenceHom generator).range, order • root = element := by
  obtain ⟨coeff, hcoeff⟩ := element.property
  refine ⟨(phaseSequenceHom generator).rangeRestrict ((order : ℚ)⁻¹ • coeff), ?_⟩
  apply Subtype.ext
  change order • phaseSequenceHom generator ((order : ℚ)⁻¹ • coeff) = (element : _)
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀, hcoeff]
  exact_mod_cast horder.ne'

private theorem exists_phaseAdjustment_of_prescribed {Group : Type*} [AddCommGroup Group]
    [Countable Group] (scale : ℕ → ℝ) (hscale : ∀ index, 0 < scale index)
    (hdiverge : Tendsto scale atTop atTop) (sample : ℕ → Group →+ AddCircle (1 : ℝ))
    (prescribed : ℕ → Group)
    (hprescribed : HasPhaseRateDichotomy scale (fun index tag ↦ sample index (prescribed tag))) :
    ∃ (subsequence : ℕ → ℕ) (drift : Group →+ ℝ), StrictMono subsequence ∧
      (∀ tag, drift (prescribed tag) = 0) ∧
      (∀ element ∈ AddCommGroup.torsion Group, drift element = 0) ∧
      ∀ element : Group,
        let rate := fun index ↦ scale (subsequence index) *
          ‖phaseAdjustment (sample (subsequence index)) drift (scale (subsequence index)) element‖
        Tendsto rate atTop (𝓝 0) ∨ Tendsto rate atTop atTop := by
  classical
  obtain ⟨limit, subsequence, hmono, hlimit⟩ := SeqCompactSpace.tendsto_subseq
    (fun index element ↦ (signedPhaseRate scale (fun row ↦ sample row element) index : EReal))
  let sampledScale := scale ∘ subsequence
  let evaluate := sample ∘ subsequence
  have hsampledScale (index : ℕ) : 0 < sampledScale index := hscale (subsequence index)
  have hsampledDiverge : Tendsto sampledScale atTop atTop := hdiverge.comp hmono.tendsto_atTop
  let rates := finitePhaseRates evaluate sampledScale hsampledScale hsampledDiverge
  let fixed := (characterSumHom prescribed).range
  obtain ⟨finiteDrift, hfiniteDrift⟩ :=
    exists_finitePhaseRates_drift evaluate sampledScale hsampledScale hsampledDiverge
  have hzero (element : rates) (hmem : (element : Group) ∈ fixed) : finiteDrift element = 0 := by
    obtain ⟨character, hcharacter⟩ := hmem
    have htest (index : ℕ) : evaluate index element =
        phaseCharacter character (fun tag ↦ sample (subsequence index) (prescribed tag)) := by
      rw [← hcharacter]
      exact map_characterSumHom prescribed (evaluate index) character
    apply drift_eq_zero_of_dichotomy hfiniteDrift element
    simp only [htest]
    rcases hprescribed character with hvanish | hinfinite
    · exact Or.inl (hvanish.comp hmono.tendsto_atTop)
    · exact Or.inr (hinfinite.comp hmono.tendsto_atTop)
  obtain ⟨drift, hfinite, hfixed⟩ :=
    AddSubgroup.exists_addMonoidHom_extension_eq_zero rates (fixed ⊔ AddCommGroup.torsion Group)
      finiteDrift
      (fun element ↦ drift_eq_zero_of_mem_sup_torsion finiteDrift hzero element)
  refine ⟨subsequence, drift, hmono, ?_, ?_, ?_⟩
  · intro tag
    refine hfixed _ (AddSubgroup.mem_sup.mpr ⟨prescribed tag, ?_, 0, zero_mem _, add_zero _⟩)
    refine ⟨Finsupp.single tag 1, ?_⟩
    simp only [characterSumHom, Finsupp.liftAddHom_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finsupp.sum_single_index, one_zsmul]
    exact zero_zsmul _
  · intro element hmem
    exact hfixed element (AddSubgroup.mem_sup.mpr ⟨0, zero_mem _, element, hmem, zero_add _⟩)
  · intro element
    have hvalue : Tendsto (fun index ↦
        (signedPhaseRate sampledScale (fun row ↦ evaluate row element) index : EReal))
        atTop (𝓝 (limit element)) := tendsto_pi_nhds.mp hlimit element
    rcases phaseRate_atTop_or_tendsto_signedPhaseRate hsampledScale hvalue with hinfinite | hmem
    · exact Or.inr (tendsto_adjustedPhaseRate_atTop hsampledScale (drift element) hinfinite)
    · have heq := hfinite (⟨element, hmem⟩ : rates)
      have hreal := hfiniteDrift (⟨element, hmem⟩ : rates)
      rw [← heq] at hreal
      exact Or.inl (tendsto_adjustedPhaseRate_zero hsampledScale hreal)

theorem exists_subsequence_hasPhaseRateDichotomy_of_prescribed
    (scale : ℕ → ℝ) (hscale : ∀ index, 0 < scale index)
    (hdiverge : Tendsto scale atTop atTop) (prescribed : ℕ → PhaseProduct)
    (hprescribed : HasPhaseRateDichotomy scale prescribed) (seed : ℕ → PhaseProduct) :
    ∃ (subsequence : ℕ → ℕ) (frequency : ℕ → PhaseProduct)
      (shift : PhaseProduct) (coordinate seedCoordinate : ℕ → ℕ) (drift : ℕ → ℝ),
      StrictMono subsequence ∧ Tendsto frequency atTop (𝓝 shift) ∧
      HasPhaseRateDichotomy (scale ∘ subsequence) frequency ∧
      (∀ index, projectPhase coordinate (frequency index) = prescribed (subsequence index)) ∧
      (∀ modulus : ℕ, 0 < modulus → ∃ ordinary : ℕ, ∀ index,
        frequency index ordinary = ((1 / (modulus : ℝ) : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ tag index, seed (subsequence index) tag = frequency index (seedCoordinate tag) +
        ((drift tag / scale (subsequence index) : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ original order : ℕ, 0 < order → ∃ root : ℕ, ∀ index,
        order • frequency index root = frequency index original) := by
  classical
  let generator : (ℕ ⊕ (ℕ ⊕ ℕ)) → ℕ → AddCircle (1 : ℝ) :=
    Sum.elim (fun tag index ↦ prescribed index tag) <|
      Sum.elim (fun tag index ↦ seed index tag)
        (fun modulus _ ↦ ((1 / (modulus : ℝ) : ℝ) : AddCircle (1 : ℝ)))
  let group := (phaseSequenceHom generator).range
  let includeTag (tag : ℕ ⊕ (ℕ ⊕ ℕ)) : group :=
    (phaseSequenceHom generator).rangeRestrict (Finsupp.single tag 1)
  have htag (tag : ℕ ⊕ (ℕ ⊕ ℕ)) : (includeTag tag : ℕ → AddCircle (1 : ℝ)) = generator tag :=
    phaseSequenceHom_single generator tag
  let sample (index : ℕ) : group →+ AddCircle (1 : ℝ) :=
    (Pi.evalAddMonoidHom (fun _ : ℕ ↦ AddCircle (1 : ℝ)) index).comp group.subtype
  let : Countable group := (phaseSequenceHom generator).rangeRestrict_surjective.countable
  have hsample (index : ℕ) (tag : ℕ ⊕ (ℕ ⊕ ℕ)) : sample index (includeTag tag) =
      generator tag index := congrFun (htag tag) index
  have hprescribedEq : (fun index tag ↦ sample index (includeTag (Sum.inl tag))) = prescribed :=
    funext fun index ↦ funext fun tag ↦ hsample index (Sum.inl tag)
  obtain ⟨first, drift, hfirst, hfixed, htorsion, hrate⟩ := exists_phaseAdjustment_of_prescribed
    scale hscale hdiverge sample (includeTag ∘ Sum.inl) (hprescribedEq ▸ hprescribed)
  obtain ⟨enumerate, henumerate⟩ := exists_surjective_nat group
  let adjusted (index : ℕ) := phaseAdjustment (sample (first index)) drift (scale (first index))
  let frequency : ℕ → PhaseProduct := fun index tag ↦ adjusted index (enumerate tag)
  have hrates : HasPhaseRateDichotomy (scale ∘ first) frequency := by
    intro character
    simpa only [frequency, adjusted, Function.comp_apply, map_characterSumHom] using
      hrate (characterSumHom enumerate character)
  obtain ⟨shift, second, hsecond, hshift⟩ := SeqCompactSpace.tendsto_subseq frequency
  let coordinate (tag : ℕ) := Function.surjInv henumerate (includeTag (Sum.inl tag))
  let seedCoordinate (tag : ℕ) := Function.surjInv henumerate (includeTag (Sum.inr (Sum.inl tag)))
  have hchoose := Function.rightInverse_surjInv henumerate
  refine ⟨first ∘ second, frequency ∘ second, shift, coordinate, seedCoordinate,
    fun tag ↦ drift (includeTag (Sum.inr (Sum.inl tag))), hfirst.comp hsecond, hshift,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro character
    rcases hrates character with hvanish | hinfinite
    · exact Or.inl (hvanish.comp hsecond.tendsto_atTop)
    · exact Or.inr (hinfinite.comp hsecond.tendsto_atTop)
  · intro index
    funext tag
    change adjusted (second index) (enumerate (coordinate tag)) = _
    rw [show enumerate (coordinate tag) = _ from hchoose _]
    have hzero : drift (includeTag (Sum.inl tag)) = 0 := hfixed tag
    simp [adjusted, phaseAdjustment, hzero, hsample, generator]
  · intro modulus hmodulus
    let tag : ℕ ⊕ (ℕ ⊕ ℕ) := Sum.inr (Sum.inr modulus)
    have htor : includeTag tag ∈ AddCommGroup.torsion group := by
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨modulus, hmodulus, ?_⟩
      apply Subtype.ext
      funext index
      change modulus • (includeTag tag : ℕ → AddCircle (1 : ℝ)) index = 0
      rw [htag]
      change modulus • ((1 / (modulus : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
        mul_one_div_cancel (by exact_mod_cast hmodulus.ne'), AddCircle.coe_period]
    obtain ⟨ordinary, hordinary⟩ := henumerate (includeTag tag)
    refine ⟨ordinary, fun index ↦ ?_⟩
    change adjusted (second index) (enumerate ordinary) = _
    rw [hordinary]
    simp [adjusted, phaseAdjustment, htorsion _ htor, hsample, tag, generator]
  · intro tag index
    change _ = adjusted (second index) (enumerate (seedCoordinate tag)) + _
    rw [show enumerate (seedCoordinate tag) = _ from hchoose _]
    simp [adjusted, phaseAdjustment, hsample, generator]
  · intro original order horder
    obtain ⟨element, helement⟩ :=
      exists_nsmul_eq_phaseSequenceHom_range generator (enumerate original) horder
    obtain ⟨root, hroot⟩ := henumerate element
    refine ⟨root, fun index ↦ ?_⟩
    change order • adjusted (second index) (enumerate root) = _
    rw [hroot, ← map_nsmul, helement]
    rfl

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
