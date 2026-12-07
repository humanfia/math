-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/MovingPhase.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Submission.Obl.br3_packet_preliminary_rate.MixedPhase
import Submission.Obl.br3_packet_preliminary_rate.PhaseWindows
import Submission.Obl.br3_packet_preliminary_rate.Atoms

namespace Submission.Obl.br3_packet_preliminary_rate.MovingPhase

open Set Finset
open scoped ContDiff RealInnerProductSpace
open MixedPhase
open br3_restricted_root_packet_bounds.GramDecay.GramPhase (pDeriv)

noncomputable def phase (Φ : ℝ → Plane → Plane → ℝ)
    (lam cb c ρ : ℝ) (V Y z : Plane) : ℝ :=
  lam * (Φ c Y (V + ρ • z) - Φ cb (Y + (cb - c) • V) (V + ρ • z))

noncomputable def gradientCore (ζ : Plane → Plane → Plane)
    (cb c ρ : ℝ) (V Y z : Plane) : Plane :=
  meanDerivative ζ cb c ρ V (Y + (cb - c) • V) Y z z

theorem contDiff_gradientCore {ζ : Plane → Plane → Plane}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (cb c ρ : ℝ) (V Y : Plane) :
    ContDiff ℝ ∞ (gradientCore ζ cb c ρ V Y) := by
  exact (contDiff_meanDerivative hζ cb c ρ V (Y + (cb - c) • V) Y).clm_apply contDiff_id

theorem hasFDerivAt_phase {ζ : Plane → Plane → Plane}
    {Φ : ℝ → Plane → Plane → ℝ}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {cb c : ℝ} (hcb : cb ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (lam ρ : ℝ) (V Y z : Plane) :
    HasFDerivAt (phase Φ lam cb c ρ V Y)
      (-(lam * ρ ^ 2 * (c - cb)) • innerSL ℝ (gradientCore ζ cb c ρ V Y z)) z := by
  have hv : HasFDerivAt (fun z : Plane => V + ρ • z)
      (ρ • ContinuousLinearMap.id ℝ Plane) z :=
    ((hasFDerivAt_id z).const_smul ρ).const_add V
  have h1 := (hasGradientAt_iff_hasFDerivAt.mp (hgrad c hc Y (V + ρ • z))).comp z hv
  have h2 := (hasGradientAt_iff_hasFDerivAt.mp
    (hgrad cb hcb (Y + (cb - c) • V) (V + ρ • z))).comp z hv
  have h := (h1.sub h2).const_mul lam
  have hd : displacement cb c V (Y + (cb - c) • V) Y = 0 := by
    dsimp [displacement]
    module
  have hg := gradientDifference_eq hζ cb c ρ V (Y + (cb - c) • V) Y z
  rw [hd, zero_sub, map_neg, map_smul] at hg
  refine h.congr_fderiv ?_
  ext w
  have hh := congrArg (fun q : Plane => inner ℝ q w) hg
  dsimp only [gradientDifference] at hh
  simp only [inner_sub_left, inner_neg_left, real_inner_smul_left] at hh
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_right, smul_eq_mul, gradientCore]
  linear_combination lam * ρ * hh

theorem contDiff_phase {ζ : Plane → Plane → Plane}
    {Φ : ℝ → Plane → Plane → ℝ}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {cb c : ℝ} (hcb : cb ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (lam ρ : ℝ) (V Y : Plane) : ContDiff ℝ ∞ (phase Φ lam cb c ρ V Y) := by
  rw [contDiff_infty_iff_fderiv]
  refine ⟨fun z => (hasFDerivAt_phase hζ hgrad hcb hc lam ρ V Y z).differentiableAt, ?_⟩
  have hf : fderiv ℝ (phase Φ lam cb c ρ V Y) = fun z =>
      -(lam * ρ ^ 2 * (c - cb)) • innerSL ℝ (gradientCore ζ cb c ρ V Y z) :=
    funext fun z => (hasFDerivAt_phase hζ hgrad hcb hc lam ρ V Y z).fderiv
  rw [hf]
  exact ((innerSL ℝ).contDiff.comp (contDiff_gradientCore hζ cb c ρ V Y)).const_smul _

noncomputable def jetBound (B : ℕ → ℝ) (K R : ℝ) (k : ℕ) : ℝ :=
  K * ∑ i ∈ range (k + 1), (k.choose i : ℝ) * |B i| * max R 1

theorem norm_iteratedFDeriv_phase_le {ζ : Plane → Plane → Plane}
    {Φ : ℝ → Plane → Plane → ℝ}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (B : ℕ → ℝ)
    (hB : ∀ k q, ‖iteratedFDeriv ℝ k (pDeriv ζ) q‖ ≤ B k)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {lam cb c ρ K R : ℝ}
    (hcb : cb ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hK : |lam * ρ ^ 2 * (c - cb)| ≤ K)
    (V Y : Plane) (k : ℕ) {z : Plane} (hz : ‖z‖ ≤ R) :
    ‖iteratedFDeriv ℝ (k + 1) (phase Φ lam cb c ρ V Y) z‖ ≤ jetBound B K R k := by
  have hg : ContDiff ℝ ∞ (gradientCore ζ cb c ρ V Y) :=
    contDiff_gradientCore hζ cb c ρ V Y
  have hf : fderiv ℝ (phase Φ lam cb c ρ V Y) = fun z =>
      -(lam * ρ ^ 2 * (c - cb)) • innerSL ℝ (gradientCore ζ cb c ρ V Y z) :=
    funext fun z => (hasFDerivAt_phase hζ hgrad hcb hc lam ρ V Y z).fderiv
  have hcore : ‖iteratedFDeriv ℝ k (gradientCore ζ cb c ρ V Y) z‖ ≤
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * |B i| * max R 1 := by
    apply (norm_iteratedFDeriv_clm_apply
      (contDiff_meanDerivative hζ cb c ρ V (Y + (cb - c) • V) Y)
      contDiff_id z (by simp)).trans
    apply sum_le_sum
    intro i hi
    have hm := norm_iteratedFDeriv_meanDerivative_le hζ B hB hcb hc hρ hρ1
      V (Y + (cb - c) • V) Y i z
    have hid : ‖iteratedFDeriv ℝ (k - i) (fun z : Plane => z) z‖ ≤ max R 1 := by
      have h := norm_iteratedFDeriv_affine_le (ContinuousLinearMap.id ℝ Plane)
        (0 : Plane) (k - i) z
      have h' : ‖iteratedFDeriv ℝ (k - i) (fun z : Plane => z) z‖ ≤ max ‖z‖ 1 := by
        simpa using h
      exact h'.trans (max_le_max hz le_rfl)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hm.trans (le_abs_self _)) (by positivity))
      hid (norm_nonneg _) (by positivity)
  rw [← norm_iteratedFDeriv_fderiv, hf]
  have hlin : ContDiff ℝ ∞ (fun z => innerSL ℝ (gradientCore ζ cb c ρ V Y z)) :=
    (innerSL ℝ).contDiff.comp hg
  change ‖iteratedFDeriv ℝ k
    (-(lam * ρ ^ 2 * (c - cb)) • (fun z => innerSL ℝ (gradientCore ζ cb c ρ V Y z))) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hlin.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs, abs_neg]
  have hd := (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left
    (f := gradientCore ζ cb c ρ V Y) (x := z) (n := k) hg.contDiffAt
    (by exact_mod_cast le_top)
  have hlinbound : ‖iteratedFDeriv ℝ k
      (fun z => innerSL ℝ (gradientCore ζ cb c ρ V Y z)) z‖ ≤
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * |B i| * max R 1 := by
    exact hd.trans ((mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hcore))
  exact mul_le_mul hK hlinbound (norm_nonneg _) ((abs_nonneg _).trans hK)

end Submission.Obl.br3_packet_preliminary_rate.MovingPhase
