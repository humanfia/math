import Submission.P2M.Context_94695b12a3e54db6925a21887c2da0a0
import Submission.Definitions.Def_Geometry_Equichordal_ComplexScaling
import Submission.Theorems.Thm_Geometry_Equichordal_cyclic_action_free_proper_of_scaling_coordinate
import Submission.Theorems.Thm_Geometry_Equichordal_compact_cyclic_quotient_of_scaling_band
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Algebra.Group.Units
                                                          
                                                                                        
                                                                                
                                      

open Geometry.Equichordal Topology Set
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_b83de628c84f4ca6b28ac140036a083d.solution (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    letI : AddAction ℤ ℂˣ := complexScalingAction μ hμ0.ne'
    (∀ n : ℤ, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂˣ => n +ᵥ z)) ∧
      IsAddQuotientCoveringMap (complexScalingProjection μ hμ0.ne') ℤ ∧
      T2Space (ComplexScalingQuotient μ hμ0.ne') ∧
      CompactSpace (ComplexScalingQuotient μ hμ0.ne') ∧
      ConnectedSpace (ComplexScalingQuotient μ hμ0.ne') ∧
      ∀ z w : ℂˣ,
        complexScalingProjection μ hμ0.ne' z = complexScalingProjection μ hμ0.ne' w ↔
          ∃ n : ℤ, (w : ℂ) = (μ : ℂ) ^ n * (z : ℂ) := by
  letI : AddAction ℤ ℂˣ := complexScalingAction μ hμ0.ne'
  have hact (n : ℤ) :
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂˣ => n +ᵥ z) := by
    change ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun z : ℂˣ => (Units.mk0 (μ : ℂ) (Complex.ofReal_ne_zero.mpr hμ0.ne')) ^ n * z)
    exact contMDiff_const.mul contMDiff_id
  have : ContinuousConstVAdd ℤ ℂˣ := ⟨fun n => (hact n).continuous⟩
  let r : ℂˣ → ℝ := fun z => ‖(z : ℂ)‖
  have hr : Continuous r := Units.continuous_val.norm
  have hrpos (z : ℂˣ) : 0 < r z := norm_pos_iff.mpr z.ne_zero
  have hscale (z : ℂˣ) : r ((1 : ℤ) +ᵥ z) = μ * r z := by
    change ‖((Units.mk0 (μ : ℂ) _) ^ (1 : ℤ) * z : ℂˣ).val‖ = μ * ‖(z : ℂ)‖
    simp only [zpow_one, Units.val_mul, Units.val_mk0, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hμ0]
  obtain ⟨hfree, hproper⟩ := cyclic_action_free_proper_of_scaling_coordinate
    r hr hrpos μ hμ0 hμ1 hscale
  have : ProperlyDiscontinuousVAdd ℤ ℂˣ := hproper
  have : IsCancelVAdd ℤ ℂˣ := isCancelVAdd_iff_eq_zero_of_vadd_eq.mpr hfree
  have hcover : IsAddQuotientCoveringMap (complexScalingProjection μ hμ0.ne') ℤ :=
    isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd
  have hband : IsCompact {z : ℂˣ | 1 ≤ r z ∧ r z ≤ 1 / μ} := by
    apply Units.isOpenEmbedding_val.isEmbedding.isCompact_iff.mpr
    have hclosed : IsClosed {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / μ} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hc : IsCompact {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / μ} :=
      (isCompact_closedBall (0 : ℂ) (1 / μ)).of_isClosed_subset hclosed
        (fun z hz => by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2)
    convert hc using 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz.1)
      exact ⟨Units.mk0 z hz0, hz, rfl⟩
  have hcompact : CompactSpace (ComplexScalingQuotient μ hμ0.ne') :=
    (compact_cyclic_quotient_of_scaling_band r hrpos μ 1 hμ0 hμ1 zero_lt_one
      hscale hband).2
  refine ⟨hact, hcover, inferInstance, hcompact,
    hcover.surjective.connectedSpace hcover.continuous, ?_⟩
  intro z w
  constructor
  · intro he
    obtain ⟨n, hn⟩ := hcover.apply_eq_iff_mem_orbit.mp he.symm
    refine ⟨n, ?_⟩
    change n +ᵥ z = w at hn
    have hv := congrArg (fun a : ℂˣ => (a : ℂ)) hn
    change (((Units.mk0 (μ : ℂ) _) ^ n * z : ℂˣ) : ℂ) = (w : ℂ) at hv
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val,
      Units.val_mk0] using hv.symm
  · rintro ⟨n, hn⟩
    apply Eq.symm
    apply hcover.apply_eq_iff_mem_orbit.mpr
    refine ⟨n, ?_⟩
    apply Units.ext
    change (((Units.mk0 (μ : ℂ) _) ^ n * z : ℂˣ) : ℂ) = (w : ℂ)
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val,
      Units.val_mk0] using hn.symm

