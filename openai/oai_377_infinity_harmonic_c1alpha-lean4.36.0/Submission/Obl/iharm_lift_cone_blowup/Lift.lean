import Submission.Lib.IHarmCalculus
import Submission.Lib.IHarmTransform
import Submission.Lib.IHarmBasic
import Submission.Obl.iharm_lift_cone_blowup.EuclideanSplit

/-! Adapted from this LOT tree, root obligation, session x0001,
branch x0001-prelude, commit 4f85918, Submission/Lib/IHarmPrelude/Lift.lean. -/

open Filter
open scoped Topology

namespace Submission.Obl.iharm_lift_cone_blowup
open Submission.Seed.IHarm Submission.Lib.IHarmCalculus Submission.Lib.IHarmTransform
  Submission.Lib.IHarmBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma upper_contact_vertical {g : E → ℝ} {a : ℝ} {φ : E × ℝ → ℝ} {z : E × ℝ}
    (hφ : ContDiffAt ℝ 2 φ z) (htouch : φ z = g z.1 + a * z.2)
    (hupper : ∀ᶠ y in 𝓝 z, g y.1 + a * y.2 ≤ φ y) :
    fderiv ℝ φ z (0, 1) = a ∧
    IsLocalMin (fun t : ℝ => φ (z.1, t) - a * t - g z.1) z.2 := by
  have hline : HasDerivAt (fun t : ℝ => (z.1, t)) (0, 1) z.2 := by
    simpa only [id_eq] using (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have ht : Tendsto (fun t : ℝ => (z.1, t)) (𝓝 z.2) (𝓝 z) := by
    have hc : ContinuousAt (fun t : ℝ => (z.1, t)) z.2 := by fun_prop
    simpa only [Prod.mk.eta] using hc.tendsto
  have hmin : IsLocalMin (fun t : ℝ => φ (z.1, t) - a * t - g z.1) z.2 := by
    change ∀ᶠ t in 𝓝 z.2, φ (z.1, z.2) - a * z.2 - g z.1 ≤ φ (z.1, t) - a * t - g z.1
    filter_upwards [ht.eventually hupper] with t hy
    simp only [Prod.mk.eta] at hy ⊢
    linarith
  refine ⟨?_, hmin⟩
  have hdφ : HasFDerivAt φ (fderiv ℝ φ z) (z.1, z.2) := by
    simpa only [Prod.mk.eta] using (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => φ (z.1, t) - a * t - g z.1)
      (fderiv ℝ φ z (0, 1) - a) z.2 := by
    simpa only [Function.comp_def, Pi.sub_apply, one_mul, mul_one, id_eq] using
      ((hdφ.comp_hasDerivAt z.2 hline).sub ((hasDerivAt_id z.2).const_mul a)).sub_const (g z.1)
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hd)


lemma dirSubsolution_linear_lift {ξ : (E →L[ℝ] ℝ) → E} {U : Set E} {g : E → ℝ}
    (hg : IsDirSubsolution ξ U g) (a : ℝ) :
    IsDirSubsolution
      (fun L : (E × ℝ) →L[ℝ] ℝ => (ξ (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), L (0, 1)))
      (Prod.fst ⁻¹' U) (fun z => g z.1 + a * z.2) := by
  intro z hz φ hφ htouch hupper
  let L := fderiv ℝ φ z
  let p := ξ (L.comp (ContinuousLinearMap.inl ℝ E ℝ))
  have hver := upper_contact_vertical hφ htouch hupper
  have hLa : L (0, 1) = a := hver.1
  change 0 ≤ fderiv ℝ (fderiv ℝ φ) z (p, L (0, 1)) (p, L (0, 1))
  rw [hLa]
  by_cases hp : p = 0
  · let T := ContinuousLinearMap.inr ℝ E ℝ
    let b : E × ℝ := (z.1, 0)
    let A : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
    have hT (t : ℝ) : T t + b = (z.1, t) := by ext <;> simp [T, b]
    have hTz : T z.2 + b = z := by simp only [hT, Prod.mk.eta]
    have hφT : ContDiffAt ℝ 2 φ (T z.2 + b) := by simpa only [hTz] using hφ
    have hf : ContDiffAt ℝ 2 (fun t => φ (T t + b)) z.2 :=
      hφT.comp z.2 (T.contDiff.contDiffAt.add contDiffAt_const)
    have hfmin : IsLocalMin (fun t => φ (T t + b) - A t - g z.1) z.2 := by
      simpa only [hT, A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using hver.2
    have h := fderiv2_nonneg_of_localMin ((hf.sub A.contDiff.contDiffAt).sub contDiffAt_const)
      hfmin a
    rw [fderiv2_sub_affine A (g z.1) z.2 a a hf,
      fderiv2_affine_comp T b z.2 a a hφT, hTz] at h
    simpa only [hp, T, ContinuousLinearMap.inr_apply] using h
  obtain ⟨A₀, _, hA₀⟩ := exists_dual_vector ℝ p (norm_ne_zero_iff.mpr hp)
  let A : E →L[ℝ] ℝ := (a / ‖p‖) • A₀
  have hAp : A p = a := by
    simp only [A, smul_apply, smul_eq_mul, hA₀]
    exact div_mul_cancel₀ a (norm_ne_zero_iff.mpr hp)
  let B : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod A
  let b : E × ℝ := (0, z.2 - A z.1)
  have hB (y : E) : B y + b = (y, A y + (z.2 - A z.1)) := by ext <;> simp [B, b]
  have hBz : B z.1 + b = z := by ext <;> simp [B, b]
  have hBp : B p = (p, a) := by ext <;> simp [B, hAp]
  have hφB : ContDiffAt ℝ 2 φ (B z.1 + b) := by simpa only [hBz] using hφ
  have hf : ContDiffAt ℝ 2 (fun y => φ (B y + b)) z.1 :=
    hφB.comp z.1 (B.contDiff.contDiffAt.add contDiffAt_const)
  let ψ : E → ℝ := fun y => φ (B y + b) - (a • A) y - a * (z.2 - A z.1)
  have hψ : ContDiffAt ℝ 2 ψ z.1 :=
    (hf.sub (a • A).contDiff.contDiffAt).sub contDiffAt_const
  have htouchψ : ψ z.1 = g z.1 := by
    dsimp only [ψ]
    rw [hBz, htouch]
    simp only [smul_apply, smul_eq_mul]
    ring
  have hupperψ : ∀ᶠ y in 𝓝 z.1, g y ≤ ψ y := by
    have ht : Tendsto (fun y => B y + b) (𝓝 z.1) (𝓝 z) := by
      have hc : ContinuousAt (fun y => B y + b) z.1 := by fun_prop
      simpa only [hBz] using hc.tendsto
    filter_upwards [ht.eventually hupper] with y hy
    have hy' : g y + a * (A y + (z.2 - A z.1)) ≤ φ (B y + b) := by
      simpa only [hB] using hy
    dsimp only [ψ]
    simp only [smul_apply, smul_eq_mul]
    nlinarith
  have hgrad : fderiv ℝ ψ z.1 = L.comp (ContinuousLinearMap.inl ℝ E ℝ) := by
    dsimp only [ψ]
    rw [fderiv_sub_const, fderiv_fun_sub (hf.differentiableAt (by norm_num))
      (a • A).differentiableAt, ContinuousLinearMap.fderiv,
      fderiv_affine_comp B b z.1 (hφB.differentiableAt (by norm_num)), hBz]
    ext y
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
      smul_eq_mul]
    change L (B y) - a * A y = L ((ContinuousLinearMap.inl ℝ E ℝ) y)
    have hdecomp : B y = (ContinuousLinearMap.inl ℝ E ℝ) y + A y • (0, 1) := by
      ext <;> simp [B]
    rw [hdecomp, map_add, map_smul, hLa]
    simp only [smul_eq_mul]
    ring
  have h := hg z.1 hz ψ hψ htouchψ hupperψ
  rw [hgrad] at h
  change 0 ≤ fderiv ℝ (fderiv ℝ ψ) z.1 p p at h
  dsimp only [ψ] at h
  rw [fderiv2_sub_affine (a • A) (a * (z.2 - A z.1)) z.1 p p hf,
    fderiv2_affine_comp B b z.1 p p hφB, hBz, hBp] at h
  exact h


lemma infinityHarmonic_linear_lift_split {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsInfinityHarmonic U u)
    (M : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ)
    (hM : ∀ v w : EuclideanSpace ℝ (Fin (d + 1)),
      inner ℝ v w = inner ℝ (M v).1 (M w).1 + (M v).2 * (M w).2) (a : ℝ) :
    IsInfinityHarmonic ((fun Z => (M Z).1) ⁻¹' U) (fun Z => u (M Z).1 + a * (M Z).2) := by
  let ξ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
  let η := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm
  have hdir (L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) :
      M.symm (ξ ((L.comp M.symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)),
        (L.comp M.symm.toContinuousLinearMap) (0, 1)) = η L := by
    apply M.injective
    rw [M.apply_symm_apply]
    exact (split_riesz M hM L).symm
  have hpush : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (a : ℝ), IsDirSubsolution ξ U g →
      IsDirSubsolution η ((fun Z => (M Z).1) ⁻¹' U)
        (fun Z => g (M Z).1 + a * (M Z).2) := by
    intro g a hg
    have h := dirSubsolution_affine_pullback (dirSubsolution_linear_lift hg a) M 0
    simpa only [add_zero, hdir, Set.preimage_preimage, Function.comp_def] using h
  rcases (infinityHarmonic_iff_dirSubsolution U u).mp hu with ⟨hcont, hsub, hneg⟩
  apply (infinityHarmonic_iff_dirSubsolution _ _).mpr
  refine ⟨?_, hpush u a hsub, ?_⟩
  · have hc : ContinuousOn (fun Z => u (M Z).1) ((fun Z => (M Z).1) ⁻¹' U) :=
      hcont.comp (continuous_fst.comp M.continuous).continuousOn (fun _ hx => hx)
    exact hc.add ((continuous_const.mul (continuous_snd.comp M.continuous)).continuousOn)
  · have h := hpush (fun y => -u y) (-a) hneg
    simpa only [neg_mul, neg_add] using h

lemma infinityHarmonic_linear_lift {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsInfinityHarmonic U u) :
    IsInfinityHarmonic
      ((fun Z : EuclideanSpace ℝ (Fin (d + 1)) =>
        (EuclideanSpace.finAddEquivProd (n := d) (m := 1) Z).1) ⁻¹' U)
      (fun Z : EuclideanSpace ℝ (Fin (d + 1)) =>
        u (EuclideanSpace.finAddEquivProd (n := d) (m := 1) Z).1 +
          (EuclideanSpace.finAddEquivProd (n := d) (m := 1) Z).2 0) := by
  have h := infinityHarmonic_linear_lift_split hu (splitEuclidean d) (splitEuclidean_inner d) 1
  simpa only [one_mul, splitEuclidean_fst, splitEuclidean_snd] using h

end Submission.Obl.iharm_lift_cone_blowup

namespace Submission.Obl.iharm_lift_cone_blowup

/-- Lemma 2.1, with the domain restricted to the Euclidean unit ball. -/
theorem lift_clause : ∀ (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ),
    IsInfinityHarmonic (Metric.ball 0 1) u →
    IsInfinityHarmonic (Metric.ball 0 1)
      (fun Z : EuclideanSpace ℝ (Fin (d + 1)) =>
        u (WithLp.toLp 2 (fun i : Fin d => Z (Fin.castSucc i))) + Z (Fin.last d)) := by
  intro d u hu
  have h := infinityHarmonic_linear_lift hu
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ⊆
      (fun Z : EuclideanSpace ℝ (Fin (d + 1)) =>
        (EuclideanSpace.finAddEquivProd (n := d) (m := 1) Z).1) ⁻¹' Metric.ball 0 1 := by
    intro Z hZ
    change (EuclideanSpace.finAddEquivProd Z).1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
    rw [Metric.mem_ball, dist_zero_right] at hZ ⊢
    have heq := splitEuclidean_inner d Z Z
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      splitEuclidean_fst] at heq
    have hnorm := norm_nonneg (EuclideanSpace.finAddEquivProd (n := d) (m := 1) Z).1
    nlinarith [norm_nonneg Z, sq_nonneg ((splitEuclidean d Z).2)]
  exact ⟨h.1.mono hsub, fun z hz => h.2 z (hsub hz)⟩

end Submission.Obl.iharm_lift_cone_blowup
