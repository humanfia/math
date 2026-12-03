-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/Rescaling.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/Rescaling.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Systems
import Submission.Obl.br3_restricted_root_packet_bounds.PhaseDerivatives

/-!
Exact affine phase normalization for a packet localizer. Subtracting the
reference phase cancels the large input-only gradient. The spatial
Hessian of the new gradient is literally the old one at affine coordinates.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped ContDiff

noncomputable def localTime (sc Cr c : ℝ) : ℝ := Cr + sc * (c - 1 / 2)

noncomputable def localVelocity (sv : ℝ) (V v : E2) : E2 := V + sv • v

noncomputable def localPosition (sv sc Cr : ℝ) (V X : E2) (c : ℝ) (x : E2) : E2 :=
  X + (localTime sc Cr c - Cr) • V + (sc * sv) • x

noncomputable def localSpatialArgument (sv sc Cr : ℝ) (V X v p : E2) : E2 :=
  X - Cr • localVelocity sv V v + (sc * sv) • (p + (1 / 2 : ℝ) • v)

noncomputable def localZeta (ζ : E2 → E2 → E2) (sv sc Cr : ℝ) (V X v p : E2) : E2 :=
  (sc * sv)⁻¹ • (ζ (localVelocity sv V v) (localSpatialArgument sv sc Cr V X v p) -
    ζ (localVelocity sv V v) (X - Cr • localVelocity sv V v))

noncomputable def localPhase (Φ : ℝ → E2 → E2 → ℝ) (sv sc Cr : ℝ) (V X : E2)
    (c : ℝ) (x v : E2) : ℝ :=
  (sc * sv ^ 2)⁻¹ *
    (Φ (localTime sc Cr c) (localPosition sv sc Cr V X c x) (localVelocity sv V v) -
      Φ Cr X (localVelocity sv V v))

/-- The transported spatial argument is exact in the affine local coordinates. -/
theorem local_spatial_argument (sv sc Cr : ℝ) (V X : E2) (c : ℝ) (x v : E2) :
    localPosition sv sc Cr V X c x - localTime sc Cr c • localVelocity sv V v =
      localSpatialArgument sv sc Cr V X v (x - c • v) := by
  simp only [localPosition, localTime, localVelocity, localSpatialArgument]
  module

/-- Smoothness of the rescaled gradient uses only joint smoothness of the original. -/
theorem contDiff_localZeta (ζ : E2 → E2 → E2)
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (sv sc Cr : ℝ) (V X : E2) :
    ContDiff ℝ ∞ (Function.uncurry (localZeta ζ sv sc Cr V X)) := by
  have hv : ContDiff ℝ ∞ (fun q : E2 × E2 => localVelocity sv V q.1) :=
    contDiff_const.add (contDiff_fst.const_smul sv)
  have hb : ContDiff ℝ ∞ (fun q : E2 × E2 => X - Cr • localVelocity sv V q.1) :=
    contDiff_const.sub (hv.const_smul Cr)
  have hp : ContDiff ℝ ∞ (fun q : E2 × E2 => localSpatialArgument sv sc Cr V X q.1 q.2) :=
    hb.add ((contDiff_snd.add (contDiff_fst.const_smul (1 / 2 : ℝ))).const_smul (sc * sv))
  exact ((hζ.comp (hv.prodMk hp)).sub (hζ.comp (hv.prodMk hb))).const_smul _

/-- Differentiating in the new spatial variable cancels the normalization. -/
theorem fderiv_localZeta (ζ : E2 → E2 → E2)
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    {sv sc : ℝ} (hsv : sv ≠ 0) (hsc : sc ≠ 0) (Cr : ℝ) (V X v p : E2) :
    fderiv ℝ (localZeta ζ sv sc Cr V X v) p =
      fderiv ℝ (ζ (localVelocity sv V v)) (localSpatialArgument sv sc Cr V X v p) := by
  have hs : ContDiff ℝ ∞ (ζ (localVelocity sv V v)) :=
    hζ.comp (contDiff_const.prodMk contDiff_id)
  have hp : HasFDerivAt (localSpatialArgument sv sc Cr V X v)
      ((sc * sv) • ContinuousLinearMap.id ℝ E2) p :=
    (((hasFDerivAt_id p).add_const ((1 / 2 : ℝ) • v)).const_smul (sc * sv)).const_add _
  have hh := (((hs.differentiable (by simp) _).hasFDerivAt.comp p hp).sub_const
    (ζ (localVelocity sv V v) (X - Cr • localVelocity sv V v))).const_smul (sc * sv)⁻¹
  have heq : (sc * sv)⁻¹ •
      ((fderiv ℝ (ζ (localVelocity sv V v)) (localSpatialArgument sv sc Cr V X v p)).comp
        ((sc * sv) • ContinuousLinearMap.id ℝ E2)) =
      fderiv ℝ (ζ (localVelocity sv V v)) (localSpatialArgument sv sc Cr V X v p) := by
    ext1 u
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_smul]
    rw [inv_mul_cancel₀ (mul_ne_zero hsc hsv), one_smul]
  exact hh.fderiv.trans heq

/-- Symmetry and signed definiteness are preserved without any loss. -/
theorem localZeta_definite (ζ : E2 → E2 → E2)
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    {sv sc : ℝ} (hsv : sv ≠ 0) (hsc : sc ≠ 0) (Cr : ℝ) (V X : E2)
    {a₀ a₁ σ : ℝ}
    (hsym : ∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w =
      inner ℝ u (fderiv ℝ (ζ v) p w))
    (hdef : ∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧
      σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) :
    (∀ v p u w, inner ℝ (fderiv ℝ (localZeta ζ sv sc Cr V X v) p u) w =
      inner ℝ u (fderiv ℝ (localZeta ζ sv sc Cr V X v) p w)) ∧
    (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (localZeta ζ sv sc Cr V X v) p u) u ∧
      σ * inner ℝ (fderiv ℝ (localZeta ζ sv sc Cr V X v) p u) u ≤ a₁ * ‖u‖ ^ 2) := by
  constructor
  · intro v p u w
    simp only [fderiv_localZeta ζ hζ hsv hsc]
    exact hsym _ _ _ _
  · intro v p u
    simp only [fderiv_localZeta ζ hζ hsv hsc]
    exact hdef _ _ _


/-- Joint smoothness of the phase persists under the affine normalization. -/
theorem contDiff_localPhase (Φ : ℝ → E2 → E2 → ℝ)
    (hΦ : ContDiff ℝ ∞ (Function.uncurry (fun c => Function.uncurry (Φ c))))
    (sv sc Cr : ℝ) (V X : E2) :
    ContDiff ℝ ∞ (Function.uncurry (fun c => Function.uncurry (localPhase Φ sv sc Cr V X c))) := by
  have hc : ContDiff ℝ ∞ (fun q : ℝ × E2 × E2 => localTime sc Cr q.1) :=
    contDiff_const.add ((contDiff_fst.sub contDiff_const).const_smul sc)
  have hv : ContDiff ℝ ∞ (fun q : ℝ × E2 × E2 => localVelocity sv V q.2.2) :=
    contDiff_const.add (contDiff_snd.snd.const_smul sv)
  have hx : ContDiff ℝ ∞ (fun q : ℝ × E2 × E2 => localPosition sv sc Cr V X q.1 q.2.1) :=
    (contDiff_const.add ((hc.sub contDiff_const).smul contDiff_const)).add
      (contDiff_snd.fst.const_smul (sc * sv))
  exact ((hΦ.comp (hc.prodMk (hx.prodMk hv))).sub
    (hΦ.comp (contDiff_const.prodMk (contDiff_const.prodMk hv)))).const_smul ((sc * sv ^ 2)⁻¹)

/-- The local phase has exactly the local gradient whenever its time
interval lies in the original phase interval. -/
theorem hasGradientAt_localPhase (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ)
    (hgrad : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {sv sc Cr : ℝ} (hsv : sv ≠ 0) (hsc : sc ≠ 0)
    (hCr : Cr ∈ Set.Icc (0 : ℝ) 1) (V X : E2) (c : ℝ)
    (hc : localTime sc Cr c ∈ Set.Icc (0 : ℝ) 1) (x v : E2) :
    HasGradientAt (localPhase Φ sv sc Cr V X c x)
      (localZeta ζ sv sc Cr V X v (x - c • v)) v := by
  have hv : HasFDerivAt (localVelocity sv V)
      (sv • ContinuousLinearMap.id ℝ E2) v :=
    ((hasFDerivAt_id v).const_smul sv).const_add V
  have h1 := (hasGradientAt_iff_hasFDerivAt.mp
    (hgrad (localTime sc Cr c) hc (localPosition sv sc Cr V X c x)
      (localVelocity sv V v))).comp v hv
  have h2 := (hasGradientAt_iff_hasFDerivAt.mp
    (hgrad Cr hCr X (localVelocity sv V v))).comp v hv
  have hd := (h1.sub h2).const_mul (sc * sv ^ 2)⁻¹
  apply hasGradientAt_iff_hasFDerivAt.mpr
  change HasFDerivAt (localPhase Φ sv sc Cr V X c x) _ v at hd
  refine hd.congr_fderiv ?_
  ext1 u
  simp only [localZeta, InnerProductSpace.toDual_apply_apply, smul_apply,
    sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, smul_eq_mul]
  rw [local_spatial_argument]
  field_simp [hsv, hsc]


/-- Linear part of the affine coordinates at which the old spatial
Hessian is evaluated. -/
noncomputable def localLinear (sv sc Cr : ℝ) : (E2 × E2) →L[ℝ] E2 × E2 :=
  (sv • ContinuousLinearMap.fst ℝ E2 E2).prod
    (((-Cr * sv + sc * sv / 2) • ContinuousLinearMap.fst ℝ E2 E2) +
      ((sc * sv) • ContinuousLinearMap.snd ℝ E2 E2))

theorem local_coordinates_affine (sv sc Cr : ℝ) (V X : E2) (q : E2 × E2) :
    (localVelocity sv V q.1, localSpatialArgument sv sc Cr V X q.1 q.2) =
      (V, X - Cr • V) + localLinear sv sc Cr q := by
  apply Prod.ext
  · rfl
  · change X - Cr • (V + sv • q.1) + (sc * sv) • (q.2 + (1 / 2 : ℝ) • q.1) =
      (X - Cr • V) + ((-Cr * sv + sc * sv / 2) • q.1 + (sc * sv) • q.2)
    module


/-- All localizer scale maps have a fixed operator-norm bound. -/
theorem norm_localLinear_le {sv sc Cr : ℝ} (hsv : 0 ≤ sv) (hsv1 : sv ≤ 1)
    (hsc : 0 ≤ sc) (hsc1 : sc ≤ 1) (hCr : |Cr| ≤ 1) :
    ‖localLinear sv sc Cr‖ ≤ 4 := by
  have hβ0 : 0 ≤ sc * sv := mul_nonneg hsc hsv
  have hβ1 : sc * sv ≤ 1 := (mul_le_mul_of_nonneg_right hsc1 hsv).trans (by simpa using hsv1)
  have hα : |-Cr * sv + sc * sv / 2| ≤ 2 := by
    calc
      _ ≤ |-Cr * sv| + |sc * sv / 2| := abs_add_le _ _
      _ = |Cr| * sv + sc * sv / 2 := by
        simp [abs_mul, abs_div, abs_of_nonneg hsv, abs_of_nonneg hβ0]
      _ ≤ 1 * 1 + 1 / 2 := by gcongr
      _ ≤ 2 := by norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro q
  change max ‖sv • q.1‖
    ‖(-Cr * sv + sc * sv / 2) • q.1 + (sc * sv) • q.2‖ ≤ 4 * ‖q‖
  refine max_le ?_ ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsv]
    calc
      _ ≤ 1 * ‖q‖ := mul_le_mul hsv1 (norm_fst_le q) (norm_nonneg _) zero_le_one
      _ ≤ 4 * ‖q‖ := by nlinarith [norm_nonneg q]
  · calc
      _ ≤ ‖(-Cr * sv + sc * sv / 2) • q.1‖ + ‖(sc * sv) • q.2‖ := norm_add_le _ _
      _ = |-Cr * sv + sc * sv / 2| * ‖q.1‖ + (sc * sv) * ‖q.2‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc, abs_of_nonneg hsv]
      _ ≤ 2 * ‖q‖ + 1 * ‖q‖ := by gcongr <;> first | exact norm_fst_le q | exact norm_snd_le q
      _ ≤ 4 * ‖q‖ := by nlinarith [norm_nonneg q]

/-- Gevrey-3 Hessian bounds persist uniformly under localizer rescaling.
Only the constant changes, by the fixed factor four. -/
theorem localZeta_gevrey (ζ : E2 → E2 → E2)
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    {A sv sc Cr : ℝ} (hA : 1 ≤ A) (hsv : 0 < sv) (hsv1 : sv ≤ 1)
    (hsc : 0 < sc) (hsc1 : sc ≤ 1) (hCr : |Cr| ≤ 1)
    (hgev : ∀ (k : ℕ) (q : E2 × E2),
      ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
        A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) (V X : E2)
    (k : ℕ) (q : E2 × E2) :
    ‖iteratedFDeriv ℝ k
      (Function.uncurry (fun v => fderiv ℝ (localZeta ζ sv sc Cr V X v))) q‖ ≤
        (4 * A) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3 := by
  let M : E2 × E2 → E2 →L[ℝ] E2 := Function.uncurry (fun v => fderiv ℝ (ζ v))
  let L := localLinear sv sc Cr
  let w : E2 × E2 := (V, X - Cr • V)
  have hM : ContDiff ℝ ∞ M :=
    Submission.Obl.br3_restricted_root_packet_bounds.contDiff_spatialDerivative ζ hζ
  have hMt : ContDiff ℝ ∞ (fun y : E2 × E2 => M (w + y)) :=
    hM.comp (contDiff_const.add contDiff_id)
  have heq : Function.uncurry (fun v => fderiv ℝ (localZeta ζ sv sc Cr V X v)) =
      (fun y : E2 × E2 => M (w + y)) ∘ L := by
    funext y
    rw [Function.uncurry_apply_pair, fderiv_localZeta ζ hζ hsv.ne' hsc.ne']
    exact congrArg M (local_coordinates_affine sv sc Cr V X y)
  rw [heq, L.iteratedFDeriv_comp_right hMt q (by simp)]
  have hL : ‖L‖ ≤ 4 := norm_localLinear_le hsv.le hsv1 hsc.le hsc1 hCr
  calc
    _ ≤ ‖iteratedFDeriv ℝ k (fun y : E2 × E2 => M (w + y)) (L q)‖ *
        ∏ _ : Fin k, ‖L‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) * (4 : ℝ) ^ k := by
      apply mul_le_mul
      · rw [iteratedFDeriv_comp_add_left]
        exact hgev k _
      · simpa using pow_le_pow_left₀ (norm_nonneg L) hL k
      · positivity
      · positivity
    _ ≤ (4 * A) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3 := by
      rw [mul_pow]
      have hpow : (4 : ℝ) ^ k ≤ 4 ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      nlinarith [show 0 ≤ A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3 by positivity]


/-- The whole frozen Gevrey phase class is stable under a localizer whose
physical time interval is contained in `[0,1]`. The new Gevrey constant is
independent of the centers and both localization scales. -/
theorem phaseHyp_localPhase {a₀ a₁ A σ : ℝ}
    {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}
    (hphase : PhaseHyp a₀ a₁ A σ ζ Φ) (hA : 1 ≤ A)
    {sv sc Cr : ℝ} (hsv : 0 < sv) (hsv1 : sv ≤ 1)
    (hsc : 0 < sc) (hsc1 : sc ≤ 1)
    (hCr : Cr ∈ Set.Icc (sc / 2) (1 - sc / 2)) (V X : E2) :
    PhaseHyp a₀ a₁ (4 * A) σ (localZeta ζ sv sc Cr V X)
      (localPhase Φ sv sc Cr V X) := by
  obtain ⟨hΦ, hζ, hsym, hdef, hgev, hgrad⟩ := hphase
  have hCr01 : Cr ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hCr.1], by linarith [hCr.2]⟩
  have hCrAbs : |Cr| ≤ 1 := abs_le.mpr ⟨by linarith [hCr01.1], hCr01.2⟩
  have hdef' := localZeta_definite ζ hζ hsv.ne' hsc.ne' Cr V X hsym hdef
  refine ⟨contDiff_localPhase Φ hΦ sv sc Cr V X,
    contDiff_localZeta ζ hζ sv sc Cr V X, hdef'.1, hdef'.2,
    localZeta_gevrey ζ hζ hA hsv hsv1 hsc hsc1 hCrAbs hgev V X, ?_⟩
  intro c hc x v
  apply hasGradientAt_localPhase ζ Φ hgrad hsv.ne' hsc.ne' hCr01 V X c _ x v
  dsimp [localTime]
  exact ⟨by nlinarith [hc.1, hCr.1], by nlinarith [hc.2, hCr.2]⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
