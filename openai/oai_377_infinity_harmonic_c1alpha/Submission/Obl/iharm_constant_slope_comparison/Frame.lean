import Submission.Lib.IHarmTransform
import Submission.Obl.iharm_constant_slope_comparison.Growth

open Filter
open scoped Topology

namespace Submission.Obl.iharm_constant_slope_comparison

open Submission.Seed.IHarm Submission.Lib.IHarmTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def spaceTimeDirection (L : (E × ℝ) →L[ℝ] ℝ) : E × ℝ :=
  ((InnerProductSpace.toDual ℝ E).symm
    (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), 1)

def HasFits (C0 : ℝ) (v : E × ℝ → ℝ) : Prop :=
  ∀ (x : E) (t r : ℝ), 0 < r → ∃ (p : E) (a : ℝ),
    ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r →
      |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h -
        (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r

def Admissible (C0 : ℝ) (v : E × ℝ → ℝ) : Prop :=
  Continuous v ∧
  (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z →
    ((∀ᶠ w in 𝓝 z, v w ≤ φ w) →
      0 ≤ fderiv ℝ (fderiv ℝ φ) z (spaceTimeDirection (fderiv ℝ φ z))
        (spaceTimeDirection (fderiv ℝ φ z))) ∧
    ((∀ᶠ w in 𝓝 z, φ w ≤ v w) →
      fderiv ℝ (fderiv ℝ φ) z (spaceTimeDirection (fderiv ℝ φ z))
        (spaceTimeDirection (fderiv ℝ φ z)) ≤ 0)) ∧ HasFits C0 v

/-- The shear associated to a fitted spatial slope. -/
def shear (p : E) : (E × ℝ) ≃L[ℝ] E × ℝ where
  toFun z := (z.1 + z.2 • p, z.2)
  invFun z := (z.1 - z.2 • p, z.2)
  map_add' z w := by ext <;> simp [add_smul]; abel
  map_smul' c z := by ext <;> simp [smul_add, mul_smul]
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

@[simp] lemma shear_apply (p : E) (z : E × ℝ) :
    shear p z = (z.1 + z.2 • p, z.2) := rfl

@[simp] lemma shear_symm_apply (p : E) (z : E × ℝ) :
    (shear p).symm z = (z.1 - z.2 • p, z.2) := rfl

noncomputable def frameLinear (p : E) (a : ℝ) : (E × ℝ) →L[ℝ] ℝ :=
  -((innerSL ℝ p).comp (ContinuousLinearMap.fst ℝ E ℝ)) -
    (a + ‖p‖ ^ 2 / 2) • ContinuousLinearMap.snd ℝ E ℝ

@[simp] lemma frameLinear_apply (p : E) (a : ℝ) (z : E × ℝ) :
    frameLinear p a z = -inner ℝ p z.1 - (a + ‖p‖ ^ 2 / 2) * z.2 := rfl

lemma frame_direction (p : E) (a : ℝ) (L : (E × ℝ) →L[ℝ] ℝ) :
    (shear p).symm (spaceTimeDirection
      ((L - frameLinear p a).comp (shear p).symm.toContinuousLinearMap)) =
      spaceTimeDirection L := by
  have hL : ((L - frameLinear p a).comp (shear p).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.inl ℝ E ℝ) =
      L.comp (ContinuousLinearMap.inl ℝ E ℝ) + (InnerProductSpace.toDual ℝ E) p := by
    ext h
    simp [frameLinear_apply]
  simp only [spaceTimeDirection, shear_symm_apply]
  rw [hL, map_add]
  simp

lemma frame_direction_neg (p : E) (a : ℝ) (L : (E × ℝ) →L[ℝ] ℝ) :
    (shear p).symm (spaceTimeDirection
      (-((L - -frameLinear p a).comp (shear p).symm.toContinuousLinearMap))) =
      spaceTimeDirection (-L) := by
  have hL : (-((L - -frameLinear p a).comp (shear p).symm.toContinuousLinearMap)).comp
      (ContinuousLinearMap.inl ℝ E ℝ) =
      (-L).comp (ContinuousLinearMap.inl ℝ E ℝ) + (InnerProductSpace.toDual ℝ E) p := by
    ext h
    simp [frameLinear_apply, add_comm]
  simp only [spaceTimeDirection, shear_symm_apply]
  rw [hL, map_add]
  simp

/-- Put a fit of radius one at the origin into the zero fit at `(0,1)`. -/
noncomputable def fittedFrame (v : E × ℝ → ℝ) (p : E) (a : ℝ) : E × ℝ → ℝ :=
  fun z => v (z.1 + (z.2 - 1) • p, z.2 - 1) - v (0, 0) -
    inner ℝ p z.1 - (a + ‖p‖ ^ 2 / 2) * (z.2 - 1)

lemma fittedFrame_eq (v : E × ℝ → ℝ) (p : E) (a : ℝ) :
    fittedFrame v p a = fun z => v (shear p z + (-p, -1)) + frameLinear p a z +
      (a + ‖p‖ ^ 2 / 2 - v (0, 0)) := by
  funext z
  simp only [fittedFrame, shear_apply, Prod.fst_add, Prod.snd_add,
    frameLinear_apply, Prod.mk_add_mk]
  rw [show z.1 + (z.2 - 1) • p = z.1 + z.2 • p + -p by
    module]
  rw [show z.2 - 1 = z.2 + -1 by ring]
  ring

lemma admissible_fittedFrame {C0 : ℝ} {v : E × ℝ → ℝ}
    (hv : Admissible C0 v) (p : E) (a : ℝ) : Admissible C0 (fittedFrame v p a) := by
  have hsub : IsDirSubsolution spaceTimeDirection Set.univ v := by
    intro z _ φ hφ heq hupper
    exact (hv.2.1 z φ hφ heq).1 hupper
  have hneg : IsDirSubsolution (fun L => spaceTimeDirection (-L)) Set.univ
      (fun z => -v z) := by
    apply dirSubsolution_neg_iff.mpr
    intro z _ φ hφ heq hlower
    exact (hv.2.1 z φ hφ heq).2 hlower
  have hsub' := dirSubsolution_affine_transform hsub (shear p) (-p, -1)
    (frameLinear p a) (a + ‖p‖ ^ 2 / 2 - v (0, 0)) (c := 1) zero_lt_one
  have hneg' := dirSubsolution_affine_transform hneg (shear p) (-p, -1)
    (-frameLinear p a) (-(a + ‖p‖ ^ 2 / 2 - v (0, 0))) (c := 1) zero_lt_one
  simp only [inv_one, one_smul, frame_direction, Set.preimage_univ] at hsub'
  simp only [inv_one, one_smul, frame_direction_neg, Set.preimage_univ] at hneg'
  have hf := fittedFrame_eq v p a
  have hsubf : IsDirSubsolution spaceTimeDirection Set.univ (fittedFrame v p a) := by
    rw [hf]
    exact hsub'
  have hnegf : IsDirSubsolution (fun L => spaceTimeDirection (-L)) Set.univ
      (fun z => -fittedFrame v p a z) := by
    convert hneg' using 1
    funext z
    rw [hf]
    simp only [ContinuousLinearMap.neg_apply]
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold fittedFrame
    exact (((hv.1.comp (by fun_prop)).sub continuous_const).sub
      ((innerSL ℝ p).continuous.comp continuous_fst)).sub (by fun_prop)
  · intro z φ hφ heq
    exact ⟨hsubf z (Set.mem_univ z) φ hφ heq,
      (dirSubsolution_neg_iff.mp hnegf) z (Set.mem_univ z) φ hφ heq⟩
  · intro x t r hr
    obtain ⟨q, b, hfit⟩ := hv.2.2 (x + (t - 1) • p) (t - 1) r hr
    refine ⟨q - p, b - a, ?_⟩
    intro h ℓ hℓ hh
    have hbox : ‖(h + ℓ • p) - ℓ • q‖ ≤ r := by
      convert hh using 1
      congr 1
      simp only [smul_sub]
      abel
    have hbound := hfit (h + ℓ • p) ℓ hℓ hbox
    convert hbound using 1
    dsimp [fittedFrame]
    rw [show (t + ℓ - 1) = (t - 1) + ℓ by ring, add_smul]
    rw [show x + h + ((t - 1) • p + ℓ • p) =
      x + (t - 1) • p + (h + ℓ • p) by abel]
    simp only [inner_add_right, inner_smul_right, inner_sub_left,
      real_inner_self_eq_norm_sq, norm_sub_sq_real]
    congr 1
    ring

lemma fittedFrame_center {C0 : ℝ} {v : E × ℝ → ℝ} (p : E) (a : ℝ)
    (hfit : ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h - ℓ • p‖ ≤ 1 →
      |v (h, ℓ) - v (0, 0) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0) :
    fittedFrame v p a (0, 1) = 0 ∧
      ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 →
        |fittedFrame v p a (h, 1 + ℓ)| ≤ C0 := by
  refine ⟨by simp [fittedFrame], ?_⟩
  intro h ℓ hℓ hh
  have hf := hfit (h + ℓ • p) ℓ hℓ (by simpa using hh)
  convert hf using 1
  simp only [fittedFrame, add_sub_cancel_left, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  congr 1
  ring

lemma fittedFrame_value (v : E × ℝ → ℝ) (p : E) (a : ℝ) (x : E) (t : ℝ) :
    fittedFrame v p a (x - t • p, t + 1) = v (x, t) - v (0, 0) -
      inner ℝ p (x - t • p) - (a + ‖p‖ ^ 2 / 2) * t := by
  simp [fittedFrame]

lemma hasLogGrowth_of_centered_bound (C0 G : ℝ) (hG : 0 ≤ G)
    (hg : ∀ w : E × ℝ → ℝ, Admissible C0 w →
      (w (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 →
        |w (h, 1 + ℓ)| ≤ C0) →
      ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
        |w (x, t)| ≤ G * K * (1 + Real.log K) ^ 2)
    {v : E × ℝ → ℝ} (hv : Admissible C0 v) : HasLogGrowth v := by
  obtain ⟨p, a, hfit⟩ := hv.2.2 0 0 1 zero_lt_one
  have hc := fittedFrame_center p a (by simpa only [zero_add, mul_one] using hfit)
  have hf := hg (fittedFrame v p a) (admissible_fittedFrame hv p a) hc
  let D : ℝ := 2 + ‖p‖
  let H : ℝ := |v (0, 0)| + ‖p‖ * (1 + ‖p‖) + |a + ‖p‖ ^ 2 / 2|
  have hD : 2 ≤ D := by dsimp [D]; linarith [norm_nonneg p]
  have hD0 : 0 < D := by linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨1 + G * D * (1 + Real.log D) ^ 2 + H, ?_, ?_⟩
  · have : 0 ≤ G * D * (1 + Real.log D) ^ 2 := by positivity
    linarith
  intro K hK x t hx ht
  have hK0 : 0 < K := by linarith
  have hlK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hlD : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hy : ‖x - t • p‖ ≤ (1 + ‖p‖) * K := by
    calc
      ‖x - t • p‖ ≤ ‖x‖ + |t| * ‖p‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using norm_sub_le x (t • p)
      _ ≤ K + K * ‖p‖ := add_le_add hx (mul_le_mul_of_nonneg_right ht (norm_nonneg p))
      _ = _ := by ring
  have hyK : ‖x - t • p‖ ≤ D * K := by
    calc
      ‖x - t • p‖ ≤ (1 + ‖p‖) * K := hy
      _ ≤ D * K := by dsimp [D]; gcongr; norm_num
  have htK : |t + 1| ≤ D * K := by
    calc
      |t + 1| ≤ |t| + 1 := by simpa using abs_add_le t 1
      _ ≤ 2 * K := by linarith
      _ ≤ D * K := mul_le_mul_of_nonneg_right hD hK0.le
  have hDK : 2 ≤ D * K := by nlinarith only [hD, hK]
  have hw := hf (D * K) hDK (x - t • p) (t + 1) hyK htK
  have hlog : (1 + Real.log (D * K)) ^ 2 ≤
      (1 + Real.log D) ^ 2 * (1 + Real.log K) ^ 2 := by
    rw [Real.log_mul hD0.ne' hK0.ne']
    calc
      (1 + (Real.log D + Real.log K)) ^ 2 ≤
          ((1 + Real.log D) * (1 + Real.log K)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith only [mul_nonneg hlD hlK]
      _ = _ := by ring
  have hw' : |fittedFrame v p a (x - t • p, t + 1)| ≤
      (G * D * (1 + Real.log D) ^ 2) * K * (1 + Real.log K) ^ 2 := by
    calc
      _ ≤ G * (D * K) * (1 + Real.log (D * K)) ^ 2 := hw
      _ ≤ G * (D * K) * ((1 + Real.log D) ^ 2 * (1 + Real.log K) ^ 2) := by
        gcongr
      _ = _ := by ring
  have hinner : |inner ℝ p (x - t • p)| ≤ (‖p‖ * (1 + ‖p‖)) * K := by
    calc
      _ ≤ ‖p‖ * ‖x - t • p‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖p‖ * ((1 + ‖p‖) * K) := mul_le_mul_of_nonneg_left hy (norm_nonneg p)
      _ = _ := by ring
  have haff : |v (0, 0)| + |inner ℝ p (x - t • p)| +
      |(a + ‖p‖ ^ 2 / 2) * t| ≤ H * K * (1 + Real.log K) ^ 2 := by
    rw [abs_mul]
    have hval : |v (0, 0)| ≤ |v (0, 0)| * K := by
      nlinarith only [abs_nonneg (v (0, 0)), hK]
    have htime := mul_le_mul_of_nonneg_left ht (abs_nonneg (a + ‖p‖ ^ 2 / 2))
    calc
      _ ≤ H * K := by dsimp [H]; linarith
      _ ≤ H * K * (1 + Real.log K) ^ 2 := by
        have : 1 ≤ (1 + Real.log K) ^ 2 := by nlinarith only [hlK, sq_nonneg (Real.log K)]
        nlinarith only [this, show 0 ≤ H * K from mul_nonneg hH hK0.le]
  have hvabs : |v (x, t)| ≤ |fittedFrame v p a (x - t • p, t + 1)| +
      |v (0, 0)| + |inner ℝ p (x - t • p)| + |(a + ‖p‖ ^ 2 / 2) * t| := by
    calc
      |v (x, t)| = |fittedFrame v p a (x - t • p, t + 1) + v (0, 0) +
          inner ℝ p (x - t • p) + (a + ‖p‖ ^ 2 / 2) * t| := by
        rw [fittedFrame_value]
        congr 1
        ring
      _ ≤ _ := by
        have h₁ := abs_add_le (fittedFrame v p a (x - t • p, t + 1)) (v (0, 0))
        have h₂ := abs_add_le (fittedFrame v p a (x - t • p, t + 1) + v (0, 0))
          (inner ℝ p (x - t • p))
        have h₃ := abs_add_le (fittedFrame v p a (x - t • p, t + 1) + v (0, 0) +
          inner ℝ p (x - t • p)) ((a + ‖p‖ ^ 2 / 2) * t)
        linarith only [h₁, h₂, h₃]
  have hnonneg : 0 ≤ K * (1 + Real.log K) ^ 2 := by positivity
  nlinarith only [hw', haff, hvabs, hnonneg]

end Submission.Obl.iharm_constant_slope_comparison
