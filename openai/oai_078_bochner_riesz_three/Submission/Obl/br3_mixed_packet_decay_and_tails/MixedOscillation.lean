/- Adapted from this LOT tree, o083 session x0307, commit 82e536d,
   Submission/Obl/br3_intermediate_packet_decomposition/MixedOscillation.lean. Original attributions are retained below. -/
import Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPhase

open MeasureTheory Set Metric
open scoped ContDiff Nat RealInnerProductSpace

namespace Submission.Obl.br3_mixed_packet_decay_and_tails.MixedOscillation

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay
open Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPhase

set_option synthInstance.maxHeartbeats 200000

noncomputable def phase (Φ : ℝ → E → E → ℝ) (cr c s : ℝ)
    (V X Y z : E) : ℝ :=
  Φ c Y (V + s • z) - Φ cr X (V + s • z)

variable {ζ : E → E → E} {Φ : ℝ → E → E → ℝ}

theorem hasFDerivAt_phase {cr c : ℝ} (hcr : cr ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x v : E,
      HasGradientAt (Φ t x) (ζ v (x - t • v)) v)
    (s : ℝ) (V X Y z : E) :
    HasFDerivAt (phase Φ cr c s V X Y)
      (s • innerSL ℝ (gradientDifference ζ cr c s V X Y z)) z := by
  have hv : HasFDerivAt (fun z : E => V + s • z)
      (s • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).const_smul s).const_add V
  have h1 := (hgrad c hc Y (V + s • z)).hasFDerivAt.comp z hv
  have h2 := (hgrad cr hcr X (V + s • z)).hasFDerivAt.comp z hv
  apply (h1.sub h2).congr_fderiv
  ext u
  simp [gradientDifference, InnerProductSpace.toDual_apply_apply]
  ring

theorem contDiff_phase (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) {cr c : ℝ}
    (hcr : cr ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x v : E,
      HasGradientAt (Φ t x) (ζ v (x - t • v)) v)
    (s : ℝ) (V X Y : E) : ContDiff ℝ ∞ (phase Φ cr c s V X Y) := by
  rw [contDiff_infty_iff_fderiv]
  refine ⟨fun z => (hasFDerivAt_phase hcr hc hgrad s V X Y z).differentiableAt, ?_⟩
  have hf : fderiv ℝ (phase Φ cr c s V X Y) =
      fun z => s • innerSL ℝ (gradientDifference ζ cr c s V X Y z) :=
    funext fun z => (hasFDerivAt_phase hcr hc hgrad s V X Y z).fderiv
  rw [hf]
  have hg : ContDiff ℝ ∞ (gradientDifference ζ cr c s V X Y) := by
    unfold gradientDifference
    have hv : ContDiff ℝ ∞ (fun z : E => V + s • z) := by fun_prop
    exact (hζ.comp (hv.prodMk (contDiff_const.sub (hv.const_smul c)))).sub
      (hζ.comp (hv.prodMk (contDiff_const.sub (hv.const_smul cr))))
  exact ((innerSL ℝ).contDiff.comp hg).const_smul s

noncomputable def normalizedPhase (Φ : ℝ → E → E → ℝ) (a₀ cr c s : ℝ)
    (V X Y z : E) : ℝ :=
  (2 / (a₀ * s * ‖displacement cr c V X Y‖)) * phase Φ cr c s V X Y z

theorem normalizedDisplacement_eq (cr c s : ℝ) (V X Y z : E) :
    normalizedDisplacement cr c s V X Y z =
      ‖displacement cr c V X Y‖⁻¹ •
        (displacement cr c V X Y - ((c - cr) * s) • z) := by
  unfold normalizedDisplacement
  simp only [smul_sub, smul_smul]
  congr 1
  congr 1
  ring

theorem fderiv_normalizedPhase (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    {a₀ cr c s : ℝ} (ha₀ : 0 < a₀) (hs : 0 < s) (V X Y : E)
    (hd : 0 < ‖displacement cr c V X Y‖)
    (hcr : cr ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x v : E,
      HasGradientAt (Φ t x) (ζ v (x - t • v)) v)
    (z : E) :
    fderiv ℝ (normalizedPhase Φ a₀ cr c s V X Y) z =
      (2 / a₀) • innerSL ℝ (meanDerivative ζ cr c s V X Y z
        (normalizedDisplacement cr c s V X Y z)) := by
  have hf := ((hasFDerivAt_phase hcr hc hgrad s V X Y z).const_mul
    (2 / (a₀ * s * ‖displacement cr c V X Y‖))).fderiv
  change fderiv ℝ (normalizedPhase Φ a₀ cr c s V X Y) z = _ at hf
  rw [hf, normalizedDisplacement_eq, map_smul,
    ← gradientDifference_eq hζ cr c s V X Y z]
  ext u
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_smul_left]
  field_simp

end Submission.Obl.br3_mixed_packet_decay_and_tails.MixedOscillation
