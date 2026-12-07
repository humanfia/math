import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskNormal
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskPerturbation

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

theorem planarMetricPairing_gram_det (A B C : ℝ) (v w : ℝ × ℝ) :
    planarMetricPairing A B C v v * planarMetricPairing A B C w w -
      planarMetricPairing A B C v w ^ 2 =
      (A * C - B ^ 2) * (v.1 * w.2 - v.2 * w.1) ^ 2 := by
  dsimp [planarMetricPairing]
  ring

theorem planarMetricPairing_gram_density {A B C : ℝ} (hdet : 0 ≤ A * C - B ^ 2)
    (v w : ℝ × ℝ) :
    Real.sqrt (planarMetricPairing A B C v v * planarMetricPairing A B C w w -
      planarMetricPairing A B C v w ^ 2) =
      Real.sqrt (A * C - B ^ 2) * |v.1 * w.2 - v.2 * w.1| := by
  rw [planarMetricPairing_gram_det, Real.sqrt_mul hdet, Real.sqrt_sq_eq_abs]

noncomputable def planarLinearJacobian (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : ℝ :=
  (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1

theorem fderiv_quadraticPerturbation {X Y : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) (r : ℝ) :
    fderiv ℝ (quadraticPerturbation X Y r) p = ContinuousLinearMap.id ℝ (ℝ × ℝ) +
      r • fderiv ℝ X p + (r ^ 2 / 2) • fderiv ℝ Y p :=
  (((hasFDerivAt_id p).add (hX.hasFDerivAt.const_smul r)).add
    (hY.hasFDerivAt.const_smul (r ^ 2 / 2))).fderiv

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_planarJacobian_quadratic
    (A B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    HasDerivAt (fun r : ℝ => planarLinearJacobian
      (ContinuousLinearMap.id ℝ (ℝ × ℝ) + r • A + (r ^ 2 / 2) • B))
      ((A (1, 0)).1 + (A (0, 1)).2) 0 := by
  have hq (a b c : ℝ) :
      HasDerivAt (fun r : ℝ => a + r * b + (r ^ 2 / 2) * c) b 0 := by
    convert ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id 0).mul_const b)).add
      ((((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2).mul_const c) using 1 <;> norm_num <;> rfl
  have h := ((hq 1 (A (1, 0)).1 (B (1, 0)).1).mul
    (hq 1 (A (0, 1)).2 (B (0, 1)).2)).sub
    ((hq 0 (A (1, 0)).2 (B (1, 0)).2).mul
      (hq 0 (A (0, 1)).1 (B (0, 1)).1))
  convert h using 1
  · ext r
    simp [planarLinearJacobian]
  · simp

theorem hasDerivAt_jacobian_quadraticPerturbation
    {X Y : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    HasDerivAt (fun r : ℝ => planarLinearJacobian (fderiv ℝ (quadraticPerturbation X Y r) p))
      ((fderiv ℝ X p (1, 0)).1 + (fderiv ℝ X p (0, 1)).2) 0 := by
  simp only [fderiv_quadraticPerturbation hX hY]
  exact hasDerivAt_planarJacobian_quadratic _ _

theorem hasDerivAt_quadraticPerturbation_zero (X Y : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun r : ℝ => quadraticPerturbation X Y r p) (X p) 0 := by
  convert ((hasDerivAt_const (0 : ℝ) p).add
    ((hasDerivAt_id (0 : ℝ)).smul_const (X p))).add
      ((((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2).smul_const (Y p)) using 1
  · rfl
  · simp

theorem hasDerivAt_weightedJacobian_quadraticPerturbation
    {ρ : ℝ × ℝ → ℝ} {X Y : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hρ : DifferentiableAt ℝ ρ p) (hX : DifferentiableAt ℝ X p)
    (hY : DifferentiableAt ℝ Y p) :
    HasDerivAt (fun r : ℝ => ρ (quadraticPerturbation X Y r p) *
      planarLinearJacobian (fderiv ℝ (quadraticPerturbation X Y r) p))
      (fderiv ℝ ρ p (X p) + ρ p *
        ((fderiv ℝ X p (1, 0)).1 + (fderiv ℝ X p (0, 1)).2)) 0 := by
  have hρr := hρ.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_quadraticPerturbation_zero X Y p)
    (by simp [quadraticPerturbation])
  convert hρr.mul (hasDerivAt_jacobian_quadraticPerturbation hX hY) using 1
  · rfl
  · simp [fderiv_quadraticPerturbation hX hY, planarLinearJacobian, quadraticPerturbation]

set_option backward.isDefEq.respectTransparency false in
theorem weighted_divergence_eq {ρ : ℝ × ℝ → ℝ} {X : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hρ : DifferentiableAt ℝ ρ p) (hX : DifferentiableAt ℝ X p) :
    fderiv ℝ (fun q => ρ q * (X q).1) p (1, 0) +
      fderiv ℝ (fun q => ρ q * (X q).2) p (0, 1) =
      fderiv ℝ ρ p (X p) + ρ p *
        ((fderiv ℝ X p (1, 0)).1 + (fderiv ℝ X p (0, 1)).2) := by
  have hcoord : X p = (X p).1 • ((1, 0) : ℝ × ℝ) + (X p).2 • (0, 1) := by
    ext <;> simp
  have hd : fderiv ℝ ρ p (X p) =
      (X p).1 * fderiv ℝ ρ p (1, 0) + (X p).2 * fderiv ℝ ρ p (0, 1) := by
    calc
      _ = fderiv ℝ ρ p ((X p).1 • ((1, 0) : ℝ × ℝ) + (X p).2 • (0, 1)) :=
        congrArg (fderiv ℝ ρ p) hcoord
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  rw [fderiv_fun_mul hρ hX.fst, fderiv_fun_mul hρ hX.snd,
    hX.hasFDerivAt.fst.fderiv, hX.hasFDerivAt.snd.fderiv, hd]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
theorem diskGram_comp
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {F : ℝ × ℝ → M} {φ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hF : MDifferentiableAt (modelWithCornersSelf ℝ (ℝ × ℝ)) I F (φ p))
    (hφ : DifferentiableAt ℝ φ p) (v w : ℝ × ℝ) :
    diskGram g (F ∘ φ) p v w =
      diskGram g F (φ p) (fderiv ℝ φ p v) (fderiv ℝ φ p w) := by
  unfold diskGram
  rw [mfderiv_comp p hF hφ.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

theorem disk_density_comp
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {F : ℝ × ℝ → M} {φ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hF : MDifferentiableAt (modelWithCornersSelf ℝ (ℝ × ℝ)) I F (φ p))
    (hφ : DifferentiableAt ℝ φ p)
    (hinj : Function.Injective (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F (φ p))) :
    Real.sqrt (diskGram g (F ∘ φ) p (1, 0) (1, 0) *
      diskGram g (F ∘ φ) p (0, 1) (0, 1) - diskGram g (F ∘ φ) p (1, 0) (0, 1) ^ 2) =
      Real.sqrt (diskGram g F (φ p) (1, 0) (1, 0) *
        diskGram g F (φ p) (0, 1) (0, 1) - diskGram g F (φ p) (1, 0) (0, 1) ^ 2) *
      |(fderiv ℝ φ p (1, 0)).1 * (fderiv ℝ φ p (0, 1)).2 -
        (fderiv ℝ φ p (1, 0)).2 * (fderiv ℝ φ p (0, 1)).1| := by
  simp only [diskGram_comp g hF hφ]
  rw [diskGram_eq_planarMetricPairing g F (φ p) (fderiv ℝ φ p (1, 0))
    (fderiv ℝ φ p (1, 0)),
    diskGram_eq_planarMetricPairing g F (φ p) (fderiv ℝ φ p (0, 1))
    (fderiv ℝ φ p (0, 1)),
    diskGram_eq_planarMetricPairing g F (φ p) (fderiv ℝ φ p (1, 0))
    (fderiv ℝ φ p (0, 1))]
  exact planarMetricPairing_gram_density (gram_det_pos_of_injective g _ hinj).le _ _

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
