module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionFourierComparison
public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionWeakTests

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionFixedTests.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace Erdos197

private theorem phaseTestAverage_eq_tsum {modulus : ℕ} [NeZero modulus]
    (scale : ℝ) (frequency : PhaseProduct) (weight : ℤ → ℝ)
    (hband : ∀ entry, weight entry ≠ 0 → 0 ≤ entry ∧ entry < modulus)
    (character : ℕ →₀ ℤ) (drift : ℝ) :
    phaseTestAverage scale frequency (fun entry : ZMod modulus ↦ (weight entry.val : ℂ))
      character drift = (∑' entry : ℤ, (weight entry : ℂ) *
        phaseFourierTest character drift (phaseSample scale frequency entry)) / (modulus : ℂ) := by
  classical
  let liftEntry : ZMod modulus → ℤ := fun entry ↦ entry.val
  let term : ℤ → ℂ := fun entry ↦ (weight entry : ℂ) *
    phaseFourierTest character drift (phaseSample scale frequency entry)
  have hlift : Function.Injective liftEntry := fun _ _ h ↦
    ZMod.val_injective modulus (Int.ofNat.inj h)
  have hsum : ∑' entry, term entry = ∑ entry : ZMod modulus, term (liftEntry entry) := by
    refine (tsum_eq_sum (s := Finset.univ.image liftEntry) ?_).trans
      (sum_image (fun _ _ _ _ heq ↦ hlift heq))
    intro entry hout
    by_contra hterm
    have hne : weight entry ≠ 0 := fun hzero ↦ hterm (by simp [term, hzero])
    have hval : ((entry : ZMod modulus).val : ℤ) = entry := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt (hband entry hne).1 (hband entry hne).2]
    exact hout (mem_image.mpr ⟨(entry : ZMod modulus), mem_univ _, hval⟩)
  change _ = (∑' entry, term entry) / _
  rw [hsum, div_eq_mul_inv, mul_comm]
  rfl

private theorem norm_integral_sub_phaseFourierTest_le {base : Measure (ℝ × PhaseProduct)}
    {density approx : ℝ × PhaseProduct → ℝ} (hdensity : Integrable density base)
    (happrox : Integrable approx base) (character : ℕ →₀ ℤ) (drift : ℝ) :
    ‖(∫ point, (density point : ℂ) * phaseFourierTest character drift point ∂base) -
      (∫ point, (approx point : ℂ) * phaseFourierTest character drift point ∂base)‖ ≤
        ∫ point, ‖density point - approx point‖ ∂base := by
  let test := phaseFourierTest character drift
  have htest : Continuous test := continuous_phaseFourierTest _ _
  have htestNorm (point : ℝ × PhaseProduct) : ‖test point‖ = 1 := Circle.norm_coe _
  have hmul {weight : ℝ × PhaseProduct → ℝ} (hint : Integrable weight base) :
      Integrable (fun point ↦ (weight point : ℂ) * test point) base :=
    hint.ofReal.mul_bdd htest.aestronglyMeasurable (ae_of_all _ fun point ↦ (htestNorm point).le)
  change ‖(∫ point, (density point : ℂ) * test point ∂base) -
    (∫ point, (approx point : ℂ) * test point ∂base)‖ ≤ _
  rw [← integral_sub (hmul hdensity) (hmul happrox)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [] with point
  rw [← sub_mul, norm_mul, htestNorm, mul_one, ← Complex.ofReal_sub, Complex.norm_real]

private theorem tendsto_phaseTestAverage_of_tendsto_sum {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    (frequency : ℕ → PhaseProduct) (weight : ℕ → ℤ → ℝ) {length : ℕ} (hlength : 0 < length)
    (hweight : ∀ index entry, weight index entry ≠ 0 →
      0 ≤ entry ∧ entry < progressionModulus length (scale index))
    (character : ℕ →₀ ℤ) (drift : ℝ) {limit : ℂ}
    (hlim : Tendsto (fun index ↦ (∑' entry : ℤ, (weight index entry : ℂ) *
      phaseFourierTest character drift (phaseSample (scale index) (frequency index) entry)) /
        (scale index : ℂ)) atTop (𝓝 limit)) :
    Tendsto (fun index ↦ phaseTestAverage (scale index) (frequency index)
      (fun entry : ZMod (progressionModulus length (scale index)) ↦ (weight index entry.val : ℂ))
      character drift) atTop (𝓝 (limit / (length : ℂ))) := by
  let modulus := fun index ↦ progressionModulus length (scale index)
  have hratio : Tendsto (fun index ↦ (modulus index : ℂ) / (scale index : ℂ)) atTop
      (𝓝 (length : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using
      (Complex.continuous_ofReal.tendsto (length : ℝ)).comp
        (tendsto_progressionModulus_div length hscale hdiverge)
  have hlengthNonzero : (length : ℂ) ≠ 0 := by exact_mod_cast hlength.ne'
  refine (hlim.div hratio hlengthNonzero).congr fun index ↦ ?_
  have hs : (scale index : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hscale index).ne'
  change ((∑' entry : ℤ, (weight index entry : ℂ) * phaseFourierTest character drift
    (phaseSample (scale index) (frequency index) entry)) / (scale index : ℂ)) /
      ((modulus index : ℂ) / (scale index : ℂ)) = _
  rw [div_div_div_cancel_right₀ hs, phaseTestAverage_eq_tsum _ _ _ (hweight index)]

private theorem tendsto_phaseSample_sum_approxFourierTest {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (frequency : ℕ → PhaseProduct)
    (haar : Measure PhaseProduct) [IsFiniteMeasure haar]
    (hbase : ∀ (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, if 0 < entry then
        test (phaseSample (scale index) (frequency index) entry) else 0) / scale index) atTop
        (𝓝 (∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar)))
    (approx : ℝ × PhaseProduct → ℝ) (happrox : Continuous approx)
    (hcompact : HasCompactSupport approx)
    (hpositive : ∀ point, approx point ≠ 0 → 0 < point.1)
    (hfinite : ∀ index,
      (Function.support (approx ∘ phaseSample (scale index) (frequency index))).Finite)
    (character : ℕ →₀ ℤ) (drift : ℝ) :
    Tendsto (fun index ↦ (∑' entry : ℤ,
      (approx (phaseSample (scale index) (frequency index) entry) : ℂ) *
        phaseFourierTest character drift (phaseSample (scale index) (frequency index) entry)) /
        (scale index : ℂ)) atTop
      (𝓝 (∫ point, (approx point : ℂ) * phaseFourierTest character drift point
        ∂(volume : Measure ℝ).prod haar)) := by
  let weight (index : ℕ) := approx ∘ phaseSample (scale index) (frequency index)
  let test := phaseFourierTest character drift
  have htest : Continuous test := continuous_phaseFourierTest character drift
  have hint : Integrable (fun point ↦ (approx point : ℂ) * test point)
      ((volume : Measure ℝ).prod haar) :=
    ((Complex.continuous_ofReal.comp happrox).mul htest).integrable_of_hasCompactSupport
      ((hcompact.comp_left Complex.ofReal_zero).mul_right)
  have hsum (index : ℕ) : Summable (fun entry : ℤ ↦ (weight index entry : ℂ) *
      test (phaseSample (scale index) (frequency index) entry)) := by
    apply summable_of_hasFiniteSupport
    refine (hfinite index).subset fun entry hne ↦ ?_
    contrapose! hne
    simp only [Function.notMem_support] at hne ⊢
    change weight index entry = 0 at hne
    simp [hne]
  have hweak := tendsto_phaseSample_sum_of_tendsto_positive (haar := haar) hscale frequency
    hbase approx happrox hcompact hpositive
  have hre := hweak (Complex.re ∘ test) (Complex.continuous_re.comp htest)
  have him := hweak (Complex.im ∘ test) (Complex.continuous_im.comp htest)
  apply Complex.equivRealProdCLM.toHomeomorph.isInducing.tendsto_nhds_iff.mpr
  change Tendsto (fun index ↦ (_, _)) atTop (𝓝 (_, _))
  convert hre.prodMk_nhds him using 1
  · funext index
    dsimp only [weight, test, Function.comp_apply] at hsum
    simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.re_tsum (hsum index),
      Complex.im_tsum (hsum index), Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, Function.comp_apply, test]
  · apply congrArg nhds
    apply Prod.ext
    · have hreInt := (integral_re hint).symm
      change (∫ point, (approx point : ℂ) * test point ∂(volume : Measure ℝ).prod haar).re =
        ∫ point, ((approx point : ℂ) * test point).re ∂(volume : Measure ℝ).prod haar at hreInt
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Function.comp_apply] using hreInt
    · have himInt := (integral_im hint).symm
      change (∫ point, (approx point : ℂ) * test point ∂(volume : Measure ℝ).prod haar).im =
        ∫ point, ((approx point : ℂ) * test point).im ∂(volume : Measure ℝ).prod haar at himInt
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Function.comp_apply] using himInt

theorem eventually_norm_phaseTestAverage_sub_le_of_integral {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    (frequency : ℕ → PhaseProduct) (haar : Measure PhaseProduct) [IsFiniteMeasure haar]
    (weight : ℕ → ℤ → ℝ) {lower upper : ℝ}
    (hband : ∀ index entry, weight index entry ≠ 0 → (entry : ℝ) / scale index ∈ Icc lower upper)
    (density approx : ℝ × PhaseProduct → ℝ)
    (hdensity : Measurable density) (hdensityBound : ∀ point, ‖density point‖ ≤ 1)
    (hdensitySupport : ∀ᵐ point ∂(volume : Measure ℝ).prod haar,
      density point ≠ 0 → point.1 ∈ Icc lower upper)
    (hdensityInt : Integrable density ((volume : Measure ℝ).prod haar))
    (hweak : ∀ (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, weight index entry *
        test (phaseSample (scale index) (frequency index) entry)) / scale index) atTop
        (𝓝 (∫ point, density point * test point ∂(volume : Measure ℝ).prod haar)))
    (hbase : ∀ (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, if 0 < entry then
        test (phaseSample (scale index) (frequency index) entry) else 0) / scale index) atTop
        (𝓝 (∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar)))
    (happrox : Continuous approx) (hcompact : HasCompactSupport approx)
    {length : ℕ} (hlength : 0 < length)
    (hpositive : ∀ point, approx point ≠ 0 → 0 < point.1)
    (hweightRange : ∀ index entry, weight index entry ≠ 0 →
      0 ≤ entry ∧ entry < progressionModulus length (scale index))
    (happroxRange : ∀ index entry, approx (phaseSample (scale index) (frequency index) entry) ≠ 0 →
      0 ≤ entry ∧ entry < progressionModulus length (scale index))
    {error : ℝ} (herror : (∫ point, ‖density point - approx point‖
      ∂(volume : Measure ℝ).prod haar) / length < error)
    (character : ℕ →₀ ℤ) (drift : ℝ) :
    ∀ᶠ index in atTop, ‖phaseTestAverage (scale index) (frequency index)
      (fun entry : ZMod (progressionModulus length (scale index)) ↦ (weight index entry.val : ℂ) -
        (approx (phaseSample (scale index) (frequency index) (entry.val : ℤ)) : ℂ))
      character drift‖ < error := by
  let base := (volume : Measure ℝ).prod haar
  let sampled (index : ℕ) (entry : ℤ) := approx (phaseSample (scale index) (frequency index) entry)
  let modulus := fun index ↦ progressionModulus length (scale index)
  let test := phaseFourierTest character drift
  have hsampleFinite (index : ℕ) : (Function.support (sampled index)).Finite := by
    exact (Finset.Ico (0 : ℤ) (modulus index : ℤ)).finite_toSet.subset
      (fun entry he ↦ Finset.mem_Ico.mpr (happroxRange index entry he))
  let coeff (w : ℝ × PhaseProduct → ℝ) := ∫ point, (w point : ℂ) * test point ∂base
  let computed (w : ℕ → ℤ → ℝ) (index : ℕ) := phaseTestAverage (scale index) (frequency index)
    (fun entry : ZMod (modulus index) ↦ (w index entry.val : ℂ)) character drift
  have hweightLim : Tendsto (computed weight) atTop (𝓝 (coeff density / (length : ℂ))) :=
    tendsto_phaseTestAverage_of_tendsto_sum hscale hdiverge frequency weight hlength hweightRange
      character drift (tendsto_phaseSample_sum_phaseFourierTest haar hscale frequency weight
        hband density hdensity hdensityBound hdensitySupport hweak character drift)
  have happroxLim : Tendsto (computed sampled) atTop (𝓝 (coeff approx / (length : ℂ))) :=
    tendsto_phaseTestAverage_of_tendsto_sum hscale hdiverge frequency sampled hlength happroxRange
      character drift (tendsto_phaseSample_sum_approxFourierTest hscale frequency haar hbase approx
        happrox hcompact hpositive hsampleFinite character drift)
  have hlim := hweightLim.sub happroxLim
  have hnorm : ‖(coeff density - coeff approx) / (length : ℂ)‖ < error := by
    rw [norm_div, Complex.norm_natCast]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right
      (norm_integral_sub_phaseFourierTest_le hdensityInt
        (happrox.integrable_of_hasCompactSupport hcompact) character drift)
      (Nat.cast_nonneg _)) herror
  rw [← sub_div] at hlim
  refine (hlim.norm.eventually (gt_mem_nhds hnorm)).mono fun index hi ↦ ?_
  change ‖computed weight index - computed sampled index‖ < error at hi
  change ‖phaseTestAverage (scale index) (frequency index)
      (fun entry : ZMod (modulus index) ↦ (weight index entry.val : ℂ) -
        (sampled index entry.val : ℂ)) character drift‖ < error
  simp only [phaseTestAverage, sub_mul, sum_sub_distrib, mul_sub]
  exact hi

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
