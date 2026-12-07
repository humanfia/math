import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1Gen

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

noncomputable def pderiv (i : Fin 2) (f : R2 → ℝ) : R2 → ℝ :=
  B1.pd (eb i) f

theorem pderiv_smooth {f : R2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (pderiv i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem pderiv_support {f : R2 → ℝ} (hf : HasCompactSupport f) (i : Fin 2) :
    HasCompactSupport (pderiv i f) := hf.fderiv_apply ℝ (eb i)

theorem pderiv_comm {f : R2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin 2) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  funext x
  exact B1.pd_pd_comm hf.contDiffAt (eb i) (eb j)

theorem pderiv_mul {f g : R2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : Fin 2) :
    pderiv i (fun x => f x * g x) = fun x =>
      pderiv i f x * g x + f x * pderiv i g x := by
  funext x
  dsimp only [pderiv, B1.pd]
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem pderiv_ibp {f g : R2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hfc : HasCompactSupport f) (i : Fin 2) :
    ∫ x, f x * pderiv i g x = -∫ x, pderiv i f x * g x := by
  exact B1.ibp isOpen_univ hfc (subset_univ _) (hf.of_le (by simp)).contDiffOn
    (fun x hx => image_eq_zero_of_notMem_tsupport hx) (hg.of_le (by simp)).contDiffOn (eb i)

theorem integrable_smooth_mul_compact {f g : R2 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) : Integrable (fun x => f x * g x) :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left

/-- Two integrations by parts place one derivative on each flux factor. -/
theorem integrated_mixed_flux {f q : R2 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqc : HasCompactSupport q) (i k : Fin 2) :
    ∫ x, pderiv i q x * pderiv k (pderiv k f) x =
      ∫ x, pderiv k q x * pderiv i (pderiv k f) x := by
  have h1 := pderiv_ibp hq (pderiv_smooth (pderiv_smooth hf k) k) hqc i
  have h2 := pderiv_ibp hq (pderiv_smooth (pderiv_smooth hf k) i) hqc k
  rw [pderiv_comm (pderiv_smooth hf k) i k] at h1
  linarith

/-- The scalar identity behind the interior second derivative estimate. -/
theorem integrated_coefficient_flux {f a : R2 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (i j k : Fin 2) :
    ∫ x, pderiv i (fun y => a y * pderiv j f y) x * pderiv k (pderiv k f) x =
      (∫ x, a x * pderiv k (pderiv j f) x * pderiv i (pderiv k f) x) +
      ∫ x, pderiv k a x * pderiv j f x * pderiv i (pderiv k f) x := by
  rw [integrated_mixed_flux hf (ha.mul (pderiv_smooth hf j))
    (pderiv_support hfc j).mul_left i k, pderiv_mul ha (pderiv_smooth hf j)]
  have hI := integrable_smooth_mul_compact
    (ha.mul (pderiv_smooth (pderiv_smooth hf j) k))
    (pderiv_smooth (pderiv_smooth hf k) i) (pderiv_support (pderiv_support hfc k) i)
  have hJ := integrable_smooth_mul_compact
    ((pderiv_smooth ha k).mul (pderiv_smooth hf j))
    (pderiv_smooth (pderiv_smooth hf k) i) (pderiv_support (pderiv_support hfc k) i)
  simp_rw [add_mul]
  rw [integral_add hJ hI]
  ring

noncomputable def divergenceForm (a : Fin 2 → Fin 2 → R2 → ℝ) (f : R2 → ℝ) : R2 → ℝ :=
  fun x => ∑ i, ∑ j, pderiv i (fun y => a i j y * pderiv j f y) x

theorem divergenceForm_smooth {a : Fin 2 → Fin 2 → R2 → ℝ} {f : R2 → ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j)) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (divergenceForm a f) := by
  apply ContDiff.sum
  intro i hi
  apply ContDiff.sum
  intro j hj
  exact pderiv_smooth ((ha i j).mul (pderiv_smooth hf j)) i

theorem divergenceForm_support {a : Fin 2 → Fin 2 → R2 → ℝ} {f : R2 → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (divergenceForm a f) := by
  have hs : HasCompactSupport (∑ i : Fin 2, ∑ j : Fin 2,
      pderiv i (fun y => a i j y * pderiv j f y)) :=
    HasCompactSupport.finset_sum fun i _ => HasCompactSupport.finset_sum fun j _ =>
      pderiv_support (pderiv_support hf j).mul_left i
  convert hs using 1
  funext x
  simp [divergenceForm]

/-- The energy identity for a single differentiated direction, valid without
symmetry of the coefficient matrix. -/
theorem divergenceForm_energy_identity {a : Fin 2 → Fin 2 → R2 → ℝ} {f : R2 → ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (k : Fin 2) :
    ∫ x, divergenceForm a f x * pderiv k (pderiv k f) x =
      (∑ i, ∑ j, ∫ x, a i j x * pderiv k (pderiv j f) x * pderiv k (pderiv i f) x) +
      ∑ i, ∑ j, ∫ x, pderiv k (a i j) x * pderiv j f x * pderiv k (pderiv i f) x := by
  have hInt (i j : Fin 2) : Integrable (fun x =>
      pderiv i (fun y => a i j y * pderiv j f y) x * pderiv k (pderiv k f) x) :=
    integrable_smooth_mul_compact
      (pderiv_smooth ((ha i j).mul (pderiv_smooth hf j)) i)
      (pderiv_smooth (pderiv_smooth hf k) k) (pderiv_support (pderiv_support hfc k) k)
  simp only [divergenceForm, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj => hInt i j))]
  simp_rw [integral_finsetSum _ (fun j hj => hInt _ j)]
  simp_rw [integrated_coefficient_flux hf hfc (ha _ _), pderiv_comm hf _ k,
    Finset.sum_add_distrib]

theorem young_mul {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    x * y ≤ η * x ^ 2 + y ^ 2 / (4 * η) := by
  have h4 : 0 < 4 * η := by positivity
  apply (mul_le_mul_iff_right₀ h4).mp
  have hd : (4 * η) * (y ^ 2 / (4 * η)) = y ^ 2 := by field_simp
  rw [mul_add, hd]
  nlinarith [sq_nonneg (2 * η * x - y)]

theorem coefficient_young {η L b x y : ℝ} (hη : 0 < η) (hL : |b| ≤ L) :
    -(b * y * x) ≤ η * x ^ 2 + L ^ 2 * y ^ 2 / (4 * η) := by
  have h1 := young_mul hη x (-b * y)
  have h2 : b ^ 2 ≤ L ^ 2 := by
    nlinarith [sq_abs b, abs_nonneg b]
  have h3 : (-b * y) ^ 2 / (4 * η) ≤ L ^ 2 * y ^ 2 / (4 * η) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [mul_pow, neg_sq] using mul_le_mul_of_nonneg_right h2 (sq_nonneg y)
  nlinarith

noncomputable def gradientEnergy (f : R2 → ℝ) : ℝ :=
  ∑ i : Fin 2, ∫ x, pderiv i f x ^ 2

noncomputable def hessianEnergy (f : R2 → ℝ) : ℝ :=
  ∑ k : Fin 2, ∑ i : Fin 2, ∫ x, pderiv k (pderiv i f) x ^ 2

set_option maxHeartbeats 1000000 in
/-- A global H2 estimate for smooth compactly supported functions, with
uniformly elliptic smooth coefficients and bounded first derivatives. -/
theorem smooth_elliptic_hessian_estimate
    {a : Fin 2 → Fin 2 → R2 → ℝ} {f : R2 → ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    {c L : ℝ} (hc : 0 < c)
    (hell : ∀ x (v : Fin 2 → ℝ),
      c * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, a i j x * v j * v i)
    (hDa : ∀ x i j k, |pderiv k (a i j) x| ≤ L) :
    c / 2 * hessianEnergy f ≤
      2 / c * (∫ x, divergenceForm a f x ^ 2) + 8 * L ^ 2 / c * gradientEnergy f := by
  let G := fun i => pderiv i f
  let H := fun k i => pderiv k (G i)
  let Q := divergenceForm a f
  have hG (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (G i) := pderiv_smooth hf i
  have hGc (i : Fin 2) : HasCompactSupport (G i) := pderiv_support hfc i
  have hH (k i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (H k i) := pderiv_smooth (hG i) k
  have hHc (k i : Fin 2) : HasCompactSupport (H k i) := pderiv_support (hGc i) k
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := divergenceForm_smooth ha hf
  have hQc : HasCompactSupport Q := divergenceForm_support hfc
  have hG2 (i : Fin 2) : Integrable (fun x => G i x ^ 2) := by
    simpa only [pow_two] using integrable_smooth_mul_compact (hG i) (hG i) (hGc i)
  have hH2 (k i : Fin 2) : Integrable (fun x => H k i x ^ 2) := by
    simpa only [pow_two] using integrable_smooth_mul_compact (hH k i) (hH k i) (hHc k i)
  have hQ2 : Integrable (fun x => Q x ^ 2) := by
    simpa only [pow_two] using integrable_smooth_mul_compact hQ hQ hQc
  have hP (k i j : Fin 2) : Integrable (fun x => a i j x * H k j x * H k i x) :=
    integrable_smooth_mul_compact ((ha i j).mul (hH k j)) (hH k i) (hHc k i)
  have hB (k i j : Fin 2) : Integrable (fun x => pderiv k (a i j) x * G j x * H k i x) :=
    integrable_smooth_mul_compact ((pderiv_smooth (ha i j) k).mul (hG j))
      (hH k i) (hHc k i)
  have hQH (k : Fin 2) : Integrable (fun x => Q x * H k k x) :=
    integrable_smooth_mul_compact hQ (hH k k) (hHc k k)
  have hcoerc (k : Fin 2) : c * (∑ i, ∫ x, H k i x ^ 2) ≤
      ∑ i, ∑ j, ∫ x, a i j x * H k j x * H k i x := by
    have hleft : Integrable (fun x => c * ∑ i, H k i x ^ 2) :=
      (integrable_finsetSum _ (fun i _ => hH2 k i)).const_mul c
    have hright : Integrable (fun x => ∑ i, ∑ j, a i j x * H k j x * H k i x) :=
      integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hP k i j))
    have hh := integral_mono hleft hright (fun x => hell x (fun i => H k i x))
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hH2 k i),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hP k i j))] at hh
    simpa only [integral_finsetSum _ (fun j _ => hP k _ j)] using hh
  have hforcing (k : Fin 2) : ∫ x, Q x * H k k x ≤
      c / 4 * (∫ x, H k k x ^ 2) + 1 / c * ∫ x, Q x ^ 2 := by
    have hpt (x : R2) : Q x * H k k x ≤ c / 4 * H k k x ^ 2 + 1 / c * Q x ^ 2 := by
      have hh := young_mul (show 0 < c / 4 by positivity) (H k k x) (Q x)
      convert hh using 1 <;> ring
    have hdom : Integrable (fun x => c / 4 * H k k x ^ 2 + 1 / c * Q x ^ 2) :=
      (hH2 k k |>.const_mul _).add (hQ2.const_mul _)
    have hh := integral_mono (hQH k) hdom hpt
    rw [integral_add (hH2 k k |>.const_mul _) (hQ2.const_mul _),
      integral_const_mul, integral_const_mul] at hh
    exact hh
  have herr (k i j : Fin 2) : -(∫ x, pderiv k (a i j) x * G j x * H k i x) ≤
      c / 8 * (∫ x, H k i x ^ 2) + 2 * L ^ 2 / c * ∫ x, G j x ^ 2 := by
    have hpt (x : R2) : -(pderiv k (a i j) x * G j x * H k i x) ≤
        c / 8 * H k i x ^ 2 + 2 * L ^ 2 / c * G j x ^ 2 := by
      have hh := coefficient_young (show 0 < c / 8 by positivity) (hDa x i j k)
        (x := H k i x) (y := G j x)
      convert hh using 1 <;> ring
    have hdom : Integrable (fun x => c / 8 * H k i x ^ 2 + 2 * L ^ 2 / c * G j x ^ 2) :=
      (hH2 k i |>.const_mul _).add (hG2 j |>.const_mul _)
    have hh := integral_mono (hB k i j).neg hdom hpt
    simp only [Pi.neg_apply] at hh
    rw [integral_neg, integral_add (hH2 k i |>.const_mul _) (hG2 j |>.const_mul _),
      integral_const_mul, integral_const_mul] at hh
    exact hh
  have hstep (k : Fin 2) : c * (∑ i, ∫ x, H k i x ^ 2) ≤
      c / 4 * (∫ x, H k k x ^ 2) + 1 / c * (∫ x, Q x ^ 2) +
      ∑ i, ∑ j, (c / 8 * (∫ x, H k i x ^ 2) + 2 * L ^ 2 / c * ∫ x, G j x ^ 2) := by
    have heq := divergenceForm_energy_identity ha hf hfc k
    change (∫ x, Q x * H k k x) =
      (∑ i, ∑ j, ∫ x, a i j x * H k j x * H k i x) +
      ∑ i, ∑ j, ∫ x, pderiv k (a i j) x * G j x * H k i x at heq
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => herr k i j))
    simp only [Finset.sum_neg_distrib] at hb
    linarith only [heq, hb, hcoerc k, hforcing k]
  have h0 := hstep 0
  have h1 := hstep 1
  simp only [Fin.sum_univ_two] at h0 h1
  have h01 : 0 ≤ ∫ x, H 0 1 x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h10 : 0 ≤ ∫ x, H 1 0 x ^ 2 := integral_nonneg fun x => sq_nonneg _
  change c / 2 * (∑ k, ∑ i, ∫ x, H k i x ^ 2) ≤
    2 / c * (∫ x, Q x ^ 2) + 8 * L ^ 2 / c * (∑ i, ∫ x, G i x ^ 2)
  simp only [Fin.sum_univ_two]
  simp only [div_eq_mul_inv] at h0 h1 ⊢
  nlinarith only [h0, h1, mul_nonneg hc.le h01, mul_nonneg hc.le h10]

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
