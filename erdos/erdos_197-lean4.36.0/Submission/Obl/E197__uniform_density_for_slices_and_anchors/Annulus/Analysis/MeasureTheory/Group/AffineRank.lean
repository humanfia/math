-- Source in the supplied problem: Submission/Erdos197/Analysis/MeasureTheory/Group/AffineRank.lean
import Mathlib
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.CountableCharacterGroup
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.PhaseEquidistribution
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.MeasureTheory.Integral.Map

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
open _root_.Filter _root_.MeasureTheory Set
open MeasureTheory
open scoped ENNReal Topology

namespace Erdos197

private noncomputable def phaseModeContinuousMap (character : ℕ →₀ ℤ) : C(PhaseProduct, ℂ) :=
  ⟨phaseMode character, continuous_phaseMode character⟩

private theorem phaseMode_apply (character : ℕ →₀ ℤ) (point : PhaseProduct) :
    phaseMode character point = (AddCircle.toCircle (phaseCharacter character point) : ℂ) := rfl

private theorem phaseMode_eq_iff (character : ℕ →₀ ℤ) (first last : PhaseProduct) :
    phaseMode character first = phaseMode character last ↔
      phaseCharacter character first = phaseCharacter character last := by
  constructor
  · intro heq
    exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext heq)
  · intro heq
    simp only [phaseMode_apply, heq]

private theorem phaseMode_neg_apply (character : ℕ →₀ ℤ) (point : PhaseProduct) :
    phaseMode character (-point) = phaseMode (-character) point := by
  change ((AddCircle.toCircle (phaseCharacterHom character (-point))) : ℂ) = _
  rw [map_neg]
  simp only [phaseMode_apply, phaseCharacter_neg, phaseCharacterHom, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]

private theorem phaseModeContinuousMap_zero : phaseModeContinuousMap 0 = 1 := by
  ext point
  change phaseMode 0 point = 1
  simp [phaseMode_apply, phaseCharacter]

private theorem phaseModeContinuousMap_add (first last : ℕ →₀ ℤ) :
    phaseModeContinuousMap (first + last) =
      phaseModeContinuousMap first * phaseModeContinuousMap last := by
  ext point
  change phaseMode (first + last) point = phaseMode first point * phaseMode last point
  simp only [phaseMode_apply, phaseCharacter_add,
    AddCircle.toCircle_add, Circle.coe_mul]

private theorem phaseModeContinuousMap_neg (character : ℕ →₀ ℤ) :
    phaseModeContinuousMap (-character) = star (phaseModeContinuousMap character) := by
  ext point
  change phaseMode (-character) point = star (phaseMode character point)
  simp only [phaseMode_apply, phaseCharacter_neg, AddCircle.toCircle_neg,
    Circle.coe_inv_eq_conj, Complex.star_def]

private noncomputable def phaseModeAlgebra : StarSubalgebra ℂ C(PhaseProduct, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range phaseModeContinuousMap)
  star_mem' := by
    change Algebra.adjoin ℂ _ ≤ star (Algebra.adjoin ℂ _)
    refine Algebra.adjoin_le ?_
    rintro _ ⟨character, rfl⟩
    change star (phaseModeContinuousMap character) ∈ Algebra.adjoin ℂ _
    rw [← phaseModeContinuousMap_neg]
    exact Algebra.subset_adjoin ⟨-character, rfl⟩

private theorem phaseModeAlgebra_span : phaseModeAlgebra.toSubalgebra.toSubmodule =
    Submodule.span ℂ (range phaseModeContinuousMap) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro value hvalue
  refine Submonoid.closure_induction (fun _ ↦ id) ⟨0, phaseModeContinuousMap_zero⟩ ?_ hvalue
  rintro _ _ _ _ ⟨first, rfl⟩ ⟨last, rfl⟩
  exact ⟨first + last, phaseModeContinuousMap_add first last⟩

private theorem phaseModeAlgebra_separatesPoints : phaseModeAlgebra.SeparatesPoints := by
  intro first last hne
  obtain ⟨coordinate, hcoord⟩ := Function.ne_iff.mp hne
  let character := Finsupp.single coordinate (1 : ℤ)
  refine ⟨_, ⟨_, Algebra.subset_adjoin
    (show phaseModeContinuousMap character ∈ range phaseModeContinuousMap from ⟨character, rfl⟩),
    rfl⟩, ?_⟩
  change phaseMode character first ≠ phaseMode character last
  rw [ne_eq, phaseMode_eq_iff]
  simpa only [character, phaseCharacter_single, one_zsmul] using hcoord

private noncomputable def phaseModeLp (haar : Measure PhaseProduct) [IsFiniteMeasure haar]
    (character : ℕ →₀ ℤ) : Lp ℂ 2 haar :=
  ContinuousMap.toLp 2 haar ℂ (phaseModeContinuousMap character)

private theorem inner_phaseModeLp (haar : Measure PhaseProduct) [IsFiniteMeasure haar]
    (first last : ℕ →₀ ℤ) :
    inner ℂ (phaseModeLp haar first) (phaseModeLp haar last) =
      ∫ point, phaseModeContinuousMap (last - first) point ∂haar := by
  rw [phaseModeLp, phaseModeLp, ContinuousMap.inner_toLp]
  simp only [sub_eq_add_neg, phaseModeContinuousMap_add, phaseModeContinuousMap_neg,
    ContinuousMap.mul_apply,
    ContinuousMap.star_apply, Complex.star_def]

private theorem inner_phaseModeLp_toLp {haar : Measure PhaseProduct} [IsFiniteMeasure haar]
    {test : PhaseProduct → ℂ} (htest : MemLp test 2 haar) (character : ℕ →₀ ℤ) :
    inner ℂ (phaseModeLp haar character) (htest.toLp test) =
      ∫ point, phaseModeContinuousMap (-character) point * test point ∂haar := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(phaseModeContinuousMap character).coeFn_toLp (p := 2) (𝕜 := ℂ) haar,
    htest.coeFn_toLp] with point hmode hvalue
  rw [phaseModeLp, hmode, hvalue, phaseModeContinuousMap_neg, ContinuousMap.star_apply]
  exact RCLike.inner_apply' _ _

private theorem eq_zero_of_inner_phaseModeLp_eq_zero (haar : Measure PhaseProduct)
    [IsFiniteMeasure haar] (value : Lp ℂ 2 haar)
    (hzero : ∀ character, inner ℂ (phaseModeLp haar character) value = 0) : value = 0 := by
  let functional := (innerSL ℂ value).comp (ContinuousMap.toLp 2 haar ℂ)
  have hspan : Submodule.span ℂ (range phaseModeContinuousMap) ≤
      LinearMap.ker functional.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨character, rfl⟩
    change inner ℂ value (phaseModeLp haar character) = 0
    rw [← inner_conj_symm, hzero, map_zero]
  have hdense : Dense (phaseModeAlgebra : Set C(PhaseProduct, ℂ)) := by
    have heq := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      phaseModeAlgebra phaseModeAlgebra_separatesPoints
    exact dense_iff_closure_eq.mpr (congrArg (fun alg : StarSubalgebra ℂ C(PhaseProduct, ℂ) ↦
      (alg : Set C(PhaseProduct, ℂ))) heq)
  have hclosed : IsClosed {test | functional test = 0} :=
    isClosed_eq functional.continuous continuous_const
  have hvanish : ∀ test : C(PhaseProduct, ℂ), functional test = 0 := by
    intro test
    apply closure_minimal ?_ hclosed (hdense test)
    intro mode hmode
    exact hspan (phaseModeAlgebra_span ▸ hmode)
  have hclosed' : IsClosed {test : Lp ℂ 2 haar | inner ℂ value test = 0} :=
    isClosed_eq (innerSL ℂ value).continuous continuous_const
  have hself : inner ℂ value value = 0 := by
    apply closure_minimal ?_ hclosed'
      (ContinuousMap.toLp_denseRange (μ := haar) (E := ℂ) ℂ (p := 2) (by norm_num) value)
    rintro _ ⟨test, rfl⟩
    exact hvanish test
  exact inner_self_eq_zero.mp hself

private theorem inner_phaseModeLp_eq_of_affine_balance (haar : Measure PhaseProduct)
    [IsFiniteMeasure haar] (anchor shift : PhaseProduct)
    (hbalance : ENNReal.ofReal (1 / 2) •
      (Measure.map (fun point ↦ (2 : ℕ) • point - anchor) haar +
        Measure.map (fun point ↦ (2 : ℕ) • point - anchor - shift) haar) = haar)
    {test : PhaseProduct → ℂ} (htest : MemLp test 2 haar)
    (hfirst : (fun point ↦ test ((2 : ℕ) • point - anchor)) =ᵐ[haar] test)
    (hsecond : (fun point ↦ test ((2 : ℕ) • point - anchor - shift)) =ᵐ[haar] test)
    (character : ℕ →₀ ℤ) :
    inner ℂ (phaseModeLp haar character) (htest.toLp test) =
      phaseMode character anchor * ((1 / 2 : ℝ) • (1 + phaseMode character shift)) *
        inner ℂ (phaseModeLp haar ((2 : ℕ) • character)) (htest.toLp test) := by
  let first : PhaseProduct → PhaseProduct := fun point ↦ (2 : ℕ) • point - anchor
  let second : PhaseProduct → PhaseProduct := fun point ↦ (2 : ℕ) • point - anchor - shift
  have hmode (point : PhaseProduct) :
      phaseMode (-character) ((2 : ℕ) • point) = phaseMode (-((2 : ℕ) • character)) point := by
    have hscale : phaseCharacter (-character) ((2 : ℕ) • point) =
        (2 : ℕ) • phaseCharacter (-character) point :=
      (phaseCharacterHom (-character)).map_nsmul 2 point
    simp only [← smul_neg, phaseMode_apply, hscale, phaseCharacter_nsmul_left]
  have hleft (point : PhaseProduct) :
      phaseMode (-character) (first point) =
        phaseMode character anchor * phaseMode (-((2 : ℕ) • character)) point := by
    simp only [first, sub_eq_add_neg, phaseMode_add, phaseMode_neg_apply, neg_neg, hmode]
    exact mul_comm _ _
  have hright (point : PhaseProduct) :
      phaseMode (-character) (second point) = phaseMode character anchor *
        phaseMode character shift * phaseMode (-((2 : ℕ) • character)) point := by
    change phaseMode (-character) (first point - shift) = _
    simp only [sub_eq_add_neg, phaseMode_add, phaseMode_neg_apply, neg_neg, hleft]
    ring
  have hintegrable : Integrable (fun point ↦ phaseMode (-character) point * test point) haar := by
    refine (htest.integrable (by norm_num)).mono ?_ ?_
    · exact (continuous_phaseMode (-character)).aestronglyMeasurable.mul htest.aestronglyMeasurable
    · exact ae_of_all _ fun point ↦ by simp [norm_phaseMode]
  obtain ⟨_, _, havg⟩ := Measure.integral_eq_average_comp_of_map_add
    (first := first) (second := second)
    (by fun_prop (disch := simp [first])) (by fun_prop (disch := simp [second]))
    hbalance hintegrable
  rw [inner_phaseModeLp_toLp htest, inner_phaseModeLp_toLp htest]
  change (∫ point, phaseMode (-character) point * test point ∂haar) =
    phaseMode character anchor * ((1 / 2 : ℝ) • (1 + phaseMode character shift)) *
      ∫ point, phaseMode (-((2 : ℕ) • character)) point * test point ∂haar
  rw [havg]
  have hleftInt : (∫ point, phaseMode (-character) (first point) * test (first point) ∂haar) =
      phaseMode character anchor * (∫ point, phaseMode (-((2 : ℕ) • character)) point *
        test point ∂haar) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hfirst] with point heq
    rw [hleft, show test (first point) = test point from heq, mul_assoc]
  have hrightInt : (∫ point, phaseMode (-character) (second point) * test (second point) ∂haar) =
      phaseMode character anchor * phaseMode character shift *
        (∫ point, phaseMode (-((2 : ℕ) • character)) point * test point ∂haar) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hsecond] with point heq
    rw [hright, show test (second point) = test point from heq, mul_assoc]
  rw [hleftInt, hrightInt]
  simp only [Complex.real_smul]
  ring

private theorem eq_zero_of_phaseModeLp_recurrence (group : AddSubgroup PhaseProduct)
    (haar : Measure PhaseProduct) [IsProbabilityMeasure haar]
    (hsupport : ∀ᵐ point ∂haar, point ∈ group)
    (hhaar : ∀ point ∈ group, Measure.map (point + ·) haar = haar)
    (anchor shift : PhaseProduct)
    (htorsion : ∀ (character : ℕ →₀ ℤ),
      (∃ order : ℕ, 0 < order ∧ ∀ point ∈ group,
        order • phaseCharacter character point = 0) →
      phaseCharacter character shift = 0 →
      ∀ point ∈ group, phaseCharacter character point = 0)
    (value : Lp ℂ 2 haar) (hcenter : inner ℂ (phaseModeLp haar 0) value = 0)
    (hstep : ∀ character, inner ℂ (phaseModeLp haar character) value =
      phaseMode character anchor * ((1 / 2 : ℝ) • (1 + phaseMode character shift)) *
        inner ℂ (phaseModeLp haar ((2 : ℕ) • character)) value) : value = 0 := by
  classical
  apply eq_zero_of_inner_phaseModeLp_eq_zero haar value
  intro character
  let orbit : ℕ → ℕ →₀ ℤ := fun index ↦ (2 ^ index : ℕ) • character
  let coefficient : ℕ → ℂ := fun index ↦ inner ℂ (phaseModeLp haar (orbit index)) value
  have hrec (index : ℕ) : coefficient index = phaseMode (orbit index) anchor *
      ((1 / 2 : ℝ) • (1 + phaseMode (orbit index) shift)) * coefficient (index + 1) := by
    simpa only [orbit, coefficient, smul_smul, pow_succ', mul_comm 2] using hstep (orbit index)
  have hnorm (index : ℕ) : ‖coefficient index‖ =
      ‖(1 / 2 : ℝ) • (1 + phaseMode (orbit index) shift)‖ * ‖coefficient (index + 1)‖ := by
    rw [hrec index, norm_mul, norm_mul, norm_phaseMode, one_mul]
  have hmono : Monotone (fun index ↦ ‖coefficient index‖) := by
    apply monotone_nat_of_le_succ
    intro index
    rw [hnorm index]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have htriangle := norm_add_le (1 : ℂ) (phaseMode (orbit index) shift)
    rw [norm_one, norm_phaseMode] at htriangle
    linarith
  have hzero (index : ℕ) (hrel : ∀ point ∈ group, phaseCharacter (orbit index) point = 0) :
      coefficient index = 0 := by
    have hae : (phaseModeContinuousMap (orbit index) : PhaseProduct → ℂ) =ᵐ[haar]
        phaseModeContinuousMap 0 := by
      filter_upwards [hsupport] with point hpoint
      rw [phaseModeContinuousMap_zero, ContinuousMap.one_apply]
      exact (phaseMode_eq_one_iff _ _).mpr (hrel point hpoint)
    have heq : phaseModeLp haar (orbit index) = phaseModeLp haar 0 := by
      apply Lp.ext
      exact ((phaseModeContinuousMap (orbit index)).coeFn_toLp (p := 2) (𝕜 := ℂ) haar).trans
        (hae.trans ((phaseModeContinuousMap 0).coeFn_toLp (p := 2) (𝕜 := ℂ) haar).symm)
    simpa only [coefficient, heq] using hcenter
  suffices coefficient 0 = 0 by simpa only [coefficient, orbit, pow_zero, one_nsmul] using this
  by_cases hinj : ∀ first last : ℕ, first < last →
      ∃ point ∈ group, phaseCharacter (orbit first) point ≠ phaseCharacter (orbit last) point
  · have horth : Orthonormal ℂ (fun index ↦ phaseModeLp haar (orbit index)) := by
      rw [orthonormal_iff_ite]
      intro first last
      rw [inner_phaseModeLp]
      by_cases heq : first = last
      · subst last
        simp [phaseModeContinuousMap_zero]
      · simp only [heq, ↓reduceIte]
        apply integral_phaseMode_eq_zero_of_not_mem_phaseRelations group haar hhaar
        apply not_mem_phaseRelations_iff.mpr
        obtain ⟨point, hpoint, hne⟩ : ∃ point ∈ group,
            phaseCharacter (orbit last) point ≠ phaseCharacter (orbit first) point := by
          rcases lt_or_gt_of_ne heq with hlt | hlt
          · obtain ⟨point, hpoint, hne⟩ := hinj first last hlt
            exact ⟨point, hpoint, hne.symm⟩
          · exact hinj last first hlt
        exact ⟨point, hpoint, by
          rw [sub_eq_add_neg (orbit last) (orbit first), phaseCharacter_add, phaseCharacter_neg,
            ← sub_eq_add_neg]
          exact sub_ne_zero.mpr hne⟩
    have hlim : Tendsto (fun index ↦ ‖coefficient index‖ ^ 2) atTop (𝓝 0) :=
      (horth.inner_products_summable value).tendsto_atTop_zero
    have hle (index : ℕ) : ‖coefficient 0‖ ^ 2 ≤ ‖coefficient index‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmono (Nat.zero_le index)) _
    have hsq := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle
    by_contra hne
    exact (not_lt_of_ge hsq) (pow_pos (norm_pos_iff.mpr hne) _)
  · push Not at hinj
    obtain ⟨first, last, hlt, hrepeat⟩ := hinj
    have hpow : (2 : ℕ) ^ first < 2 ^ last := pow_lt_pow_right₀ (by decide) hlt
    let order : ℕ := 2 ^ last - 2 ^ first
    have hperiod (point : PhaseProduct) (hpoint : point ∈ group) :
        order • phaseCharacter character point = 0 := by
      have hsum : order • phaseCharacter character point +
          (2 ^ first : ℕ) • phaseCharacter character point =
            (2 ^ first : ℕ) • phaseCharacter character point := calc
        _ = (2 ^ last : ℕ) • phaseCharacter character point := by
          rw [← add_nsmul, Nat.sub_add_cancel hpow.le]
        _ = _ := by simpa only [orbit, phaseCharacter_nsmul_left] using (hrepeat point hpoint).symm
      exact add_right_cancel (hsum.trans (zero_add _).symm)
    have heq : phaseModeLp haar (orbit first) = phaseModeLp haar (orbit last) := by
      apply Lp.ext
      filter_upwards [(phaseModeContinuousMap (orbit first)).coeFn_toLp (p := 2) (𝕜 := ℂ) haar,
        (phaseModeContinuousMap (orbit last)).coeFn_toLp (p := 2) (𝕜 := ℂ) haar, hsupport]
        with point hfirst hlast hpoint
      rw [phaseModeLp, phaseModeLp, hfirst, hlast]
      change phaseMode (orbit first) point = phaseMode (orbit last) point
      simp only [phaseMode_apply, hrepeat point hpoint]
    have hsame : coefficient first = coefficient last := by simp only [coefficient, heq]
    by_contra hne
    have hpos : 0 < ‖coefficient first‖ := (norm_pos_iff.mpr hne).trans_le (hmono (Nat.zero_le _))
    have hshift : phaseMode (orbit first) shift ≠ 1 := by
      intro hone
      have hrel := htorsion (orbit first) ⟨order, Nat.sub_pos_of_lt hpow, fun point hpoint ↦ by
        change order • phaseCharacter ((2 ^ first : ℕ) • character) point = 0
        rw [phaseCharacter_nsmul_left, smul_comm order, hperiod point hpoint, smul_zero]⟩
        ((phaseMode_eq_one_iff _ _).mp hone)
      exact (ne_of_gt hpos) (by rw [hzero first hrel, norm_zero])
    have hltOne : ‖(1 / 2 : ℝ) • (1 + phaseMode (orbit first) shift)‖ < 1 := by
      have hpara := parallelogram_law_with_norm ℂ (1 : ℂ) (phaseMode (orbit first) shift)
      have hdiff : 0 < ‖(1 : ℂ) - phaseMode (orbit first) shift‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hshift.symm)
      rw [norm_one, norm_phaseMode] at hpara
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [sq_pos_of_pos hdiff, norm_nonneg (1 + phaseMode (orbit first) shift)]
    have hgrowth : ‖coefficient first‖ < ‖coefficient (first + 1)‖ := by
      calc
        ‖coefficient first‖ =
            ‖(1 / 2 : ℝ) • (1 + phaseMode (orbit first) shift)‖ * ‖coefficient (first + 1)‖ :=
          hnorm first
        _ < _ := mul_lt_of_lt_one_left (hpos.trans_le (hmono (Nat.le_succ _))) hltOne
    exact (hgrowth.trans_le (hmono hlt)).ne (congrArg norm hsame)

private theorem ae_eq_const_of_ae_le_two_affine_maps_of_mem_Icc
    (group : AddSubgroup PhaseProduct)
    (haar : Measure PhaseProduct) [IsProbabilityMeasure haar]
    (hsupport : ∀ᵐ point ∂haar, point ∈ group)
    (hhaar : ∀ point ∈ group, Measure.map (fun value ↦ point + value) haar = haar)
    {anchor shift : PhaseProduct}
    (htorsion : ∀ (character : ℕ →₀ ℤ),
      (∃ order : ℕ, 0 < order ∧ ∀ point ∈ group,
        order • phaseCharacter character point = 0) →
      phaseCharacter character shift = 0 →
      ∀ point ∈ group, phaseCharacter character point = 0)
    (hbalance : ENNReal.ofReal (1 / 2) •
      (Measure.map (fun point ↦ (2 : ℕ) • point - anchor) haar +
        Measure.map (fun point ↦ (2 : ℕ) • point - anchor - shift) haar) = haar)
    (rank : PhaseProduct → ℝ) (hrank : Measurable rank)
    (hbound : ∀ᵐ point ∂haar, rank point ∈ Icc (0 : ℝ) 1)
    (hfirst : ∀ᵐ point ∂haar, rank ((2 : ℕ) • point - anchor) ≤ rank point)
    (hsecond : ∀ᵐ point ∂haar, rank ((2 : ℕ) • point - anchor - shift) ≤ rank point) :
    ∃ value : ℝ, rank =ᵐ[haar] fun _ ↦ value := by
  let mean := ∫ point, rank point ∂haar
  let test : PhaseProduct → ℂ := fun point ↦ ((rank point - mean : ℝ) : ℂ)
  have hnorm : ∀ᵐ point ∂haar, ‖rank point‖ ≤ 1 := by
    filter_upwards [hbound] with point hpoint
    simpa only [Real.norm_eq_abs, abs_of_nonneg hpoint.1] using hpoint.2
  have hrankInt := Integrable.of_bound hrank.aestronglyMeasurable 1 hnorm
  have htest : MemLp test 2 haar := by
    apply MemLp.of_bound (C := 1 + ‖mean‖)
    · change AEStronglyMeasurable (fun point ↦ ((rank point - mean : ℝ) : ℂ)) haar
      exact Measurable.aestronglyMeasurable
        (Complex.continuous_ofReal.measurable.comp (hrank.sub measurable_const))
    · filter_upwards [hnorm] with point hpoint
      exact (Complex.norm_real _ ▸ norm_sub_le (rank point) mean).trans
        (add_le_add_left hpoint _)
  obtain ⟨hleft, hright⟩ := Measure.ae_eq_comp_of_ae_le_of_map_add (by fun_prop) (by fun_prop)
    hbalance hrankInt hfirst hsecond
  have hcenter : inner ℂ (phaseModeLp haar 0) (htest.toLp test) = 0 := by
    rw [inner_phaseModeLp_toLp htest, neg_zero, phaseModeContinuousMap_zero]
    simp only [ContinuousMap.one_apply, one_mul, test, integral_complex_ofReal,
      integral_sub hrankInt (integrable_const mean), integral_const, probReal_univ, one_smul,
      mean, sub_self, Complex.ofReal_zero]
  have heq := eq_zero_of_phaseModeLp_recurrence group haar hsupport hhaar anchor shift htorsion
    (htest.toLp test) hcenter (inner_phaseModeLp_eq_of_affine_balance haar anchor shift hbalance
      htest (hleft.fun_comp fun value : ℝ ↦ ((value - mean : ℝ) : ℂ))
      (hright.fun_comp fun value : ℝ ↦ ((value - mean : ℝ) : ℂ)))
  refine ⟨mean, ?_⟩
  have htestZero := htest.coeFn_toLp
  rw [heq] at htestZero
  filter_upwards [htestZero, Lp.coeFn_zero ℂ 2 haar] with point hpoint hzero
  have hreal : rank point - mean = 0 := Complex.ofReal_eq_zero.mp (hpoint.symm.trans hzero)
  exact sub_eq_zero.mp hreal

theorem ae_eq_const_of_ae_le_two_affine_maps (group : AddSubgroup PhaseProduct)
    (haar : Measure PhaseProduct) [IsProbabilityMeasure haar]
    (hsupport : ∀ᵐ point ∂haar, point ∈ group)
    (hhaar : ∀ point ∈ group, Measure.map (fun value ↦ point + value) haar = haar)
    {anchor shift : PhaseProduct}
    (htorsion : ∀ (character : ℕ →₀ ℤ),
      (∃ order : ℕ, 0 < order ∧ ∀ point ∈ group,
        order • phaseCharacter character point = 0) →
      phaseCharacter character shift = 0 →
      ∀ point ∈ group, phaseCharacter character point = 0)
    (hbalance : ENNReal.ofReal (1 / 2) •
      (Measure.map (fun point ↦ (2 : ℕ) • point - anchor) haar +
        Measure.map (fun point ↦ (2 : ℕ) • point - anchor - shift) haar) = haar)
    (rank : PhaseProduct → ℝ) (hrank : Measurable rank)
    (hfirst : ∀ᵐ point ∂haar, rank ((2 : ℕ) • point - anchor) ≤ rank point)
    (hsecond : ∀ᵐ point ∂haar, rank ((2 : ℕ) • point - anchor - shift) ≤ rank point) :
    ∃ value : ℝ, rank =ᵐ[haar] fun _ ↦ value := by
  let normalize := fun value : ℝ ↦ (Real.arctan value + Real.pi / 2) / Real.pi
  have hmono : StrictMono normalize := fun _ _ hlt ↦
    div_lt_div_of_pos_right (add_lt_add_left (Real.arctan_strictMono hlt) _) Real.pi_pos
  have hnormalized : Measurable (normalize ∘ rank) := by
    dsimp [normalize, Function.comp_def]
    exact ((Real.continuous_arctan.measurable.comp hrank).add_const _).div_const _
  have hbound : ∀ᵐ point ∂haar, (normalize ∘ rank) point ∈ Icc (0 : ℝ) 1 := by
    refine Filter.Eventually.of_forall fun point ↦ ⟨?_, ?_⟩
    · exact div_nonneg (by linarith [Real.neg_pi_div_two_lt_arctan (rank point)]) Real.pi_pos.le
    · exact (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.arctan_lt_pi_div_two (rank point)])
  obtain ⟨value, hvalue⟩ := ae_eq_const_of_ae_le_two_affine_maps_of_mem_Icc group haar hsupport
    hhaar htorsion hbalance (normalize ∘ rank) hnormalized hbound
    (hfirst.mono fun _ hle ↦ hmono.monotone hle) (hsecond.mono fun _ hle ↦ hmono.monotone hle)
  obtain ⟨point, hpoint⟩ := hvalue.exists
  exact ⟨rank point, hvalue.mono fun _ hother ↦ hmono.injective (hother.trans hpoint.symm)⟩

end Erdos197

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
