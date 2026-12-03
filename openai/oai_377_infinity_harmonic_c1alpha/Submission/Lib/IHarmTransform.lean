import Submission.Lib.IHarmCalculus
import Submission.Seed.IHarm.Vocabulary

/-!
# Affine transformations of directional viscosity subsolutions

Domain affine pullbacks, positive range scaling, affine additions, negation as a bridge
between subsolutions and supersolutions, and multiplication of the direction.
The full affine transformation is the shared change of variables from reference NOTES H4.

Adapted from: here:root
-/

open Filter
open scoped Topology

namespace Submission.Lib.IHarmTransform
open Submission.Seed.IHarm Submission.Lib.IHarmCalculus

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma dirSubsolution_affine_pullback {ξ : (V →L[ℝ] ℝ) → V} {U : Set V} {g : V → ℝ}
    (hg : IsDirSubsolution ξ U g) (M : W ≃L[ℝ] V) (b : V) :
    IsDirSubsolution (fun L : W →L[ℝ] ℝ => M.symm (ξ (L.comp M.symm.toContinuousLinearMap)))
      ((fun w => M w + b) ⁻¹' U) (fun w => g (M w + b)) := by
  intro w hw φ hφ htouch hupper
  let z := M w + b
  let b' := -M.symm b
  let ψ : V → ℝ := fun y => φ (M.symm y + b')
  have hb : M.symm z + b' = w := by simp [z, b', map_add]
  have hψ : ContDiffAt ℝ 2 ψ z := by
    apply ContDiffAt.comp z (f := fun y : V => M.symm y + b')
    · simpa only [hb] using hφ
    · exact M.symm.contDiff.contDiffAt.add contDiffAt_const
  have htouchψ : ψ z = g z := by simpa only [ψ, hb, z] using htouch
  have hupperψ : ∀ᶠ y in 𝓝 z, g y ≤ ψ y := by
    have ht : Tendsto (fun y : V => M.symm y + b') (𝓝 z) (𝓝 w) := by
      have ht' : ContinuousAt (fun y : V => M.symm y + b') z := by fun_prop
      simpa only [hb] using ht'.tendsto
    filter_upwards [ht.eventually hupper] with y hy
    simpa [ψ, b', map_add] using hy
  have hφ' : ContDiffAt ℝ 2 φ (M.symm.toContinuousLinearMap z + b') := by
    simpa only [ContinuousLinearEquiv.coe_coe, hb] using hφ
  have hgrad : fderiv ℝ ψ z = (fderiv ℝ φ w).comp M.symm.toContinuousLinearMap := by
    simpa only [ContinuousLinearEquiv.coe_coe, hb, ψ] using
      fderiv_affine_comp (φ := φ) M.symm.toContinuousLinearMap b' z
        (hφ'.differentiableAt (by norm_num))
  have h := hg z hw ψ hψ htouchψ hupperψ
  rw [hgrad] at h
  have hh := fderiv2_affine_comp (φ := φ) M.symm.toContinuousLinearMap b' z
    (ξ ((fderiv ℝ φ w).comp M.symm.toContinuousLinearMap))
    (ξ ((fderiv ℝ φ w).comp M.symm.toContinuousLinearMap)) hφ'
  simp only [ContinuousLinearEquiv.coe_coe, hb] at hh
  change 0 ≤ fderiv ℝ (fderiv ℝ (fun y => φ (M.symm y + b'))) z _ _ at h
  rw [hh] at h
  exact h

open Submission.Seed.IHarm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma dirSubsolution_add_affine {ξ : (V →L[ℝ] ℝ) → V} {U : Set V} {g : V → ℝ}
    (hg : IsDirSubsolution ξ U g) (A : V →L[ℝ] ℝ) (b : ℝ) :
    IsDirSubsolution (fun L => ξ (L - A)) U (fun y => g y + A y + b) := by
  intro z hz φ hφ htouch hupper
  let ψ : V → ℝ := fun y => φ y - A y - b
  have hψ : ContDiffAt ℝ 2 ψ z :=
    (hφ.sub A.contDiff.contDiffAt).sub contDiffAt_const
  have htouchψ : ψ z = g z := by dsimp [ψ]; linarith
  have hupperψ : ∀ᶠ y in 𝓝 z, g y ≤ ψ y := by
    filter_upwards [hupper] with y hy
    dsimp [ψ]
    linarith
  have hgrad : fderiv ℝ ψ z = fderiv ℝ φ z - A := by
    rw [fderiv_sub_const, fderiv_fun_sub (hφ.differentiableAt (by norm_num)) A.differentiableAt,
      A.fderiv]
  have h := hg z hz ψ hψ htouchψ hupperψ
  rw [hgrad] at h
  change 0 ≤ fderiv ℝ (fderiv ℝ (fun y => φ y - A y - b)) z _ _ at h
  rw [fderiv2_sub_affine A b z _ _ hφ] at h
  exact h

lemma dirSubsolution_pos_smul {ξ : (V →L[ℝ] ℝ) → V} {U : Set V} {g : V → ℝ}
    (hg : IsDirSubsolution ξ U g) {c : ℝ} (hc : 0 < c) :
    IsDirSubsolution (fun L => ξ (c⁻¹ • L)) U (fun y => c • g y) := by
  intro z hz φ hφ htouch hupper
  let ψ : V → ℝ := fun y => c⁻¹ • φ y
  have hψ : ContDiffAt ℝ 2 ψ z := hφ.const_smul c⁻¹
  have htouchψ : ψ z = g z := by
    simp [ψ, htouch, smul_eq_mul, hc.ne']
  have hupperψ : ∀ᶠ y in 𝓝 z, g y ≤ ψ y := by
    filter_upwards [hupper] with y hy
    have h := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hc.le)
    simpa [ψ, smul_eq_mul, hc.ne'] using h
  have hgrad : fderiv ℝ ψ z = c⁻¹ • fderiv ℝ φ z :=
    fderiv_fun_const_smul (hφ.differentiableAt (by norm_num)) c⁻¹
  have h := hg z hz ψ hψ htouchψ hupperψ
  rw [hgrad] at h
  change 0 ≤ fderiv ℝ (fderiv ℝ (fun y => c⁻¹ • φ y)) z _ _ at h
  rw [fderiv2_const_smul c⁻¹ z _ _ hφ] at h
  exact nonneg_of_mul_nonneg_right h (inv_pos.mpr hc)

lemma dirSubsolution_neg_iff {ξ : (V →L[ℝ] ℝ) → V} {U : Set V} {g : V → ℝ} :
    IsDirSubsolution (fun L => ξ (-L)) U (fun y => -g y) ↔
      ∀ z ∈ U, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g z →
        (∀ᶠ y in 𝓝 z, φ y ≤ g y) →
        fderiv ℝ (fderiv ℝ φ) z (ξ (fderiv ℝ φ z)) (ξ (fderiv ℝ φ z)) ≤ 0 := by
  constructor
  · intro hg z hz φ hφ htouch hlower
    have h := hg z hz (fun y => -φ y) hφ.neg (congrArg Neg.neg htouch)
      (hlower.mono fun y hy => neg_le_neg hy)
    simp only [fderiv_fun_neg, neg_neg] at h
    rw [fderiv2_neg] at h
    linarith
  · intro hg z hz φ hφ htouch hupper
    have ht : -φ z = g z := by linarith
    have hl : ∀ᶠ y in 𝓝 z, -φ y ≤ g y := by
      filter_upwards [hupper] with y hy
      linarith
    have h := hg z hz (fun y => -φ y) hφ.neg ht hl
    simp only [fderiv_fun_neg] at h
    rw [fderiv2_neg] at h
    linarith


lemma dirSubsolution_affine_transform {ξ : (V →L[ℝ] ℝ) → V} {U : Set V} {g : V → ℝ}
    (hg : IsDirSubsolution ξ U g) (M : W ≃L[ℝ] V) (b : V) (A : W →L[ℝ] ℝ) (a : ℝ)
    {c : ℝ} (hc : 0 < c) :
    IsDirSubsolution
      (fun L : W →L[ℝ] ℝ => M.symm (ξ ((c⁻¹ • (L - A)).comp M.symm.toContinuousLinearMap)))
      ((fun w => M w + b) ⁻¹' U) (fun w => c • g (M w + b) + A w + a) := by
  exact dirSubsolution_add_affine
    (dirSubsolution_pos_smul (dirSubsolution_affine_pullback hg M b) hc) A a

lemma dirSubsolution_smul_direction {ξ : (V →L[ℝ] ℝ) → V} {U : Set V} {g : V → ℝ}
    (hg : IsDirSubsolution ξ U g) (k : (V →L[ℝ] ℝ) → ℝ) :
    IsDirSubsolution (fun L => k L • ξ L) U g := by
  intro z hz φ hφ htouch hupper
  have h := hg z hz φ hφ htouch hupper
  dsimp
  simp only [map_smul, smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg (sq_nonneg (k (fderiv ℝ φ z))) h]


lemma dirSubsolution_smul_direction_iff {ξ : (V →L[ℝ] ℝ) → V} {U : Set V} {g : V → ℝ}
    (k : (V →L[ℝ] ℝ) → ℝ) (hk : ∀ L, k L ≠ 0) :
    IsDirSubsolution (fun L => k L • ξ L) U g ↔ IsDirSubsolution ξ U g := by
  constructor
  · intro hg
    have h := dirSubsolution_smul_direction hg (fun L => (k L)⁻¹)
    simpa only [smul_smul, inv_mul_cancel₀ (hk _), one_smul] using h
  · intro hg
    exact dirSubsolution_smul_direction hg k

end Submission.Lib.IHarmTransform
