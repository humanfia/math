-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/SpectralBands.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianGreen
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.SpectralWindows

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.SpectralBands

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedWeitzenbock
open MeasureTheory Set Filter
open scoped Topology Manifold ContDiff ENNReal

noncomputable section

/-- The real fiber metric of the extended Hessian as a continuous bilinear map. -/
def fiberPair : Variation →L[ℝ] Variation →L[ℝ] ℝ :=
  let P := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let Q := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let v (j : Fin 3) := (ContinuousLinearMap.proj j).comp P
  let s := (ContinuousLinearMap.fst ℝ Spinor ℝ).comp Q
  let z := (ContinuousLinearMap.snd ℝ Spinor ℝ).comp Q
  (∑ j, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (v j) (v j)) +
    spinPair.bilinearComp s s + (ContinuousLinearMap.mul ℝ ℝ).bilinearComp z z

theorem fiberPair_apply (v w : Variation) : fiberPair v w = variationPair v w := by
  simp [fiberPair,variationPair,spinPair_value]

theorem fiberPair_self (v : Variation) :
    fiberPair v v = (∑ j, (v.1 j)^2) + (‖v.2.1.1‖^2 + ‖v.2.1.2‖^2) + v.2.2^2 := by
  simp [fiberPair_apply,variationPair,← spinPair_value,spinPair_self,pow_two]

theorem fiberPair_nonneg (v : Variation) : 0 ≤ fiberPair v v := by rw [fiberPair_self]; positivity

theorem fiberPair_self_eq_zero {v : Variation} : fiberPair v v = 0 ↔ v = 0 := by
  constructor
  · intro he
    rw [fiberPair_self] at he
    have hb (j : Fin 3) := Finset.single_le_sum (fun i _ => sq_nonneg (v.1 i)) (Finset.mem_univ j)
    have ha : v.1 = 0 := funext fun j => by
      change v.1 j = 0
      nlinarith only [he,hb j,sq_nonneg ‖v.2.1.1‖,sq_nonneg ‖v.2.1.2‖,sq_nonneg v.2.2]
    have hz : 0 ≤ ∑ j, (v.1 j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs₁ : ‖v.2.1.1‖ = 0 := by nlinarith only [he,hz,sq_nonneg ‖v.2.1.2‖,sq_nonneg v.2.2]
    have hs₂ : ‖v.2.1.2‖ = 0 := by nlinarith only [he,hz,sq_nonneg ‖v.2.1.1‖,sq_nonneg v.2.2]
    have hs₃ : v.2.2 = 0 := by nlinarith only [he,hz,sq_nonneg ‖v.2.1.1‖,sq_nonneg ‖v.2.1.2‖]
    exact Prod.ext ha (Prod.ext (Prod.ext (norm_eq_zero.mp hs₁) (norm_eq_zero.mp hs₂)) hs₃)
  · rintro rfl; simp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

/-- A band is the algebraic span of the smooth Hessian eigenvectors with eigenvalues in a set. -/
def band (r : ℝ) (u : Configuration I M) (t : ℝ) (J : Set ℝ) : Submodule ℝ (M → Variation) :=
  Submodule.span ℝ {v | ∃ e ∈ J, Eigen g r u t e v}

theorem band_union (r : ℝ) (u : Configuration I M) (t : ℝ) (J K : Set ℝ) :
    band g r u t (J ∪ K) = band g r u t J ⊔ band g r u t K := by
  delta band
  rw [← Submodule.span_union]
  apply congrArg (Submodule.span ℝ)
  apply Set.ext
  intro v
  change (∃ e, (e ∈ J ∨ e ∈ K) ∧ Eigen g r u t e v) ↔
    (∃ e ∈ J, Eigen g r u t e v) ∨ (∃ e ∈ K, Eigen g r u t e v)
  constructor
  · rintro ⟨e,h|h,hv⟩
    · exact Or.inl ⟨e,h,hv⟩
    · exact Or.inr ⟨e,h,hv⟩
  · rintro (⟨e,h,hv⟩|⟨e,h,hv⟩)
    · exact ⟨e,Or.inl h,hv⟩
    · exact ⟨e,Or.inr h,hv⟩

theorem band_continuous {r : ℝ} {u : Configuration I M} {t : ℝ} {J : Set ℝ}
    {v : M → Variation} (hv : v ∈ band g r u t J) : Continuous v := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨e,he,heig⟩ := hv; exact heig.1.continuous
  | zero => exact continuous_zero
  | add v w _ _ hv hw => exact hv.add hw
  | smul c v _ hv => exact continuous_const.smul hv

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BorelSpace M]


def l2Pair (v w : M → Variation) := ∫ x, fiberPair (v x) (w x) ∂g.vol

omit [MeasurableSpace M] [T2Space M] [CompactSpace M] [BorelSpace M] in
private theorem pair_continuous {v w : M → Variation} (hv : Continuous v) (hw : Continuous w) :
    Continuous fun x => fiberPair (v x) (w x) := (fiberPair.continuous.comp hv).clm_apply hw

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem l2Pair_self_eq_zero [BackgroundData g] {v : M → Variation} (hv : Continuous v) : l2Pair g v v = 0 ↔ v = 0 := by
  let _ := BackgroundData.finite (g := g)
  let _ := BackgroundData.openPositive (g := g)
  have hc := pair_continuous hv hv
  constructor
  · intro he
    have hi : Integrable (fun x => fiberPair (v x) (v x)) g.vol := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hae := (integral_eq_zero_iff_of_nonneg (μ := g.vol) (fun x => fiberPair_nonneg (v x)) hi).mp he
    have hh := Measure.eq_of_ae_eq hae hc continuous_zero
    exact funext fun x => fiberPair_self_eq_zero.mp (congrFun hh x)
  · rintro rfl; simp [l2Pair]

variable [BackgroundData g]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BorelSpace M] in
/-- Distinct smooth eigenspaces of the frozen extended Hessian are orthogonal. -/
theorem eigen_orthogonal {r : ℝ} {u : Configuration I M} {t e f : ℝ} {v w : M → Variation}
    (hv : Eigen g r u t e v) (hw : Eigen g r u t f w) (hef : e ≠ f) : l2Pair g v w = 0 := by
  simpa only [l2Pair,fiberPair_apply] using hessian_eigen_orthogonal g (BackgroundData.divergence (g := g)) hv hw hef

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem pair_integrable {v w : M → Variation} (hv : Continuous v) (hw : Continuous w) :
    Integrable (fun x => fiberPair (v x) (w x)) g.vol := by
  let _ := BackgroundData.finite (g := g)
  exact (pair_continuous hv hw).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem l2Pair_add_left {v w z : M → Variation} (hv : Continuous v) (hw : Continuous w)
    (hz : Continuous z) : l2Pair g (v+w) z = l2Pair g v z + l2Pair g w z := by
  simp only [l2Pair,Pi.add_apply,map_add,add_apply,integral_add (pair_integrable g hv hz) (pair_integrable g hw hz)]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem l2Pair_add_right {v w z : M → Variation} (hv : Continuous v) (hw : Continuous w)
    (hz : Continuous z) : l2Pair g v (w+z) = l2Pair g v w + l2Pair g v z := by
  simp only [l2Pair,Pi.add_apply,map_add,integral_add (pair_integrable g hv hw) (pair_integrable g hv hz)]

/-- The spans of two disjoint sets of eigenvalues remain orthogonal. -/
theorem bands_orthogonal {r : ℝ} {u : Configuration I M} {t : ℝ} {J K : Set ℝ}
    (hJK : Disjoint J K) {v w : M → Variation}
    (hv : v ∈ band g r u t J) (hw : w ∈ band g r u t K) : l2Pair g v w = 0 := by
  induction hv,hw using Submodule.span_induction₂ with
  | mem_mem v w hv hw =>
    obtain ⟨e,he,hv⟩ := hv
    obtain ⟨f,hf,hw⟩ := hw
    exact eigen_orthogonal g hv hw (fun h => Set.disjoint_left.mp hJK he (h ▸ hf))
  | zero_left => simp [l2Pair]
  | zero_right => simp [l2Pair]
  | add_left v w z hv hw hz ih₁ ih₂ =>
    rw [l2Pair_add_left g (band_continuous g hv) (band_continuous g hw) (band_continuous g hz),ih₁,ih₂,add_zero]
  | add_right v w z hv hw hz ih₁ ih₂ =>
    rw [l2Pair_add_right g (band_continuous g hv) (band_continuous g hw) (band_continuous g hz),ih₁,ih₂,add_zero]
  | smul_left k v w hv hw ih =>
    simpa only [l2Pair,Pi.smul_apply,map_smul,smul_apply,smul_eq_mul,integral_const_mul,mul_zero] using congrArg (k * ·) ih
  | smul_right k v w hv hw ih =>
    simpa only [l2Pair,Pi.smul_apply,map_smul,smul_eq_mul,integral_const_mul,mul_zero] using congrArg (k * ·) ih

theorem bands_disjoint {r : ℝ} {u : Configuration I M} {t : ℝ} {J K : Set ℝ} (h : Disjoint J K) :
    Disjoint (band g r u t J) (band g r u t K) :=
  Submodule.disjoint_def.mpr fun _ hv hw => (l2Pair_self_eq_zero g (band_continuous g hv)).mp (bands_orthogonal g h hv hw)

/-- The change of window cutoff counts precisely the intervening half-open spectral band. -/
theorem windowRank_split (r : ℝ) (u : Configuration I M) (t : ℝ) {w v : ℝ} (hw : 0 ≤ w) (hv : w ≤ v)
    [FiniteDimensional ℝ (band g r u t (Ico 0 w))] [FiniteDimensional ℝ (band g r u t (Ico w v))] :
    windowRank g r u t v = windowRank g r u t w + Module.finrank ℝ (band g r u t (Ico w v)) := by
  change Module.finrank ℝ (band g r u t (Ico 0 v)) = _
  rw [← Ico_union_Ico_eq_Ico hw hv,band_union]
  have he := Submodule.finrank_sup_add_finrank_inf_eq (band g r u t (Ico 0 w)) (band g r u t (Ico w v))
  rw [(bands_disjoint g Ico_disjoint_Ico_same).eq_bot,finrank_bot,add_zero] at he
  exact he

/-- Gap-band rank transport yields the cutoff-independence needed by spectral flow. -/
theorem hessian_compatible (r : ℝ) (u : Configuration I M)
    (finite : ∀ t w v, FiniteDimensional ℝ (band g r u t (Ico w v)))
    (transport : ∀ a b w v, a ≤ b → 0 < w → w ≤ v →
      (∀ t ∈ Icc a b, inGap g r u t w ∧ inGap g r u t v) →
      Module.finrank ℝ (band g r u a (Ico w v)) = Module.finrank ℝ (band g r u b (Ico w v))) :
    SpectralWindows.Compatible (SpectralWindows.hessianGap g r u) (fun t w => windowRank g r u t w) := by
  intro a b w v hab hgap
  have h (w v : ℝ) (hwv : w ≤ v)
      (hg : ∀ t ∈ Icc a b, SpectralWindows.hessianGap g r u t w ∧ SpectralWindows.hessianGap g r u t v) :
      (windowRank g r u b w : ℤ) - windowRank g r u a w =
        (windowRank g r u b v : ℤ) - windowRank g r u a v := by
    have hw := (hg a (left_mem_Icc.mpr hab)).1.1
    have he := transport a b w v hab hw hwv (fun t ht => ⟨(hg t ht).1.2.1,(hg t ht).2.2.1⟩)
    let _ := finite a 0 w
    let _ := finite b 0 w
    let _ := finite a w v
    let _ := finite b w v
    rw [windowRank_split g r u a hw.le hwv,windowRank_split g r u b hw.le hwv,he]
    push_cast
    abel
  rcases le_total w v with hle | hle
  · exact h w v hle hgap
  · exact (h v w hle (fun t ht => (hgap t ht).symm)).symm

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.SpectralBands
