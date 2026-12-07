import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.ElementaryCollision
import Submission.Obl.br3_weighted_projection_of_ren_wang.RWApply
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/LargeLoss.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0618; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

/-- The requested collision follows without saturation estimates when the
angular exponent is strictly larger than one. -/
theorem SourceFamily.spatialCollisionAt_large_loss {s d t ζ : ℝ}
    (hsource : SourceFamily s d t) (hζ : 1 - s < ζ) : SpatialCollisionAt s d t ζ := by
  let τ : ℝ := (s + ζ - 1) / 2
  have hτ : 0 < τ := by dsimp [τ]; linarith
  obtain ⟨D₀, hD₀, hpower⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.eventually_rpow_le
      hτ (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨1 / 2, by norm_num, le_rfl, ?_⟩
  intro e η D he hη hD
  obtain ⟨ρ, hρ, hρD, hρ1, P, m, T, hC, hL, hLT, hbad⟩ :=
    hsource e η (min D D₀) he hη (lt_min hD hD₀)
  refine ⟨ρ, hρ, hρD.trans_le (min_le_left _ _), hρ1,
    P, m, T, hC, hL, hLT, hbad, 1 / 2, le_rfl, le_rfl, ?_⟩
  have hh : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ _
  have hh1 : ρ ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hρ.le hρ1.le (by norm_num)
  have heq : ρ ^ ((1 / 2 : ℝ) * (s + ζ)) = ρ ^ (1 / 2 : ℝ) * ρ ^ τ := by
    rw [← Real.rpow_add hρ]
    congr 1
    dsimp [τ]
    ring
  calc
    _ = ρ ^ (1 / 2 : ℝ) * ρ ^ τ := heq
    _ ≤ ρ ^ (1 / 2 : ℝ) * (1 / 4) :=
      mul_le_mul_of_nonneg_left (hpower ρ hρ (hρD.trans_le (min_le_right _ _))) hh.le
    _ = ρ ^ (1 / 2 : ℝ) / 4 := by ring
    _ ≤ _ := hC.conditionalCollision_ge_mesh hh hh1 _

theorem SpatialCollisionAt.mono_loss {s d t ζ ζ' : ℝ}
    (h : SpatialCollisionAt s d t ζ) (hζ : ζ ≤ ζ') : SpatialCollisionAt s d t ζ' := by
  obtain ⟨β, hβ, hβhalf, h⟩ := h
  refine ⟨β, hβ, hβhalf, ?_⟩
  intro e η D he hη hD
  obtain ⟨ρ, hρ, hρD, hρ1, P, m, T, hC, hL, hLT, hbad, b, hb, hbhalf, hcollision⟩ :=
    h e η D he hη hD
  refine ⟨ρ, hρ, hρD, hρ1, P, m, T, hC, hL, hLT, hbad, b, hb, hbhalf, ?_⟩
  apply le_trans _ hcollision
  exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
    (mul_le_mul_of_nonneg_left (add_le_add_right hζ s) (hβ.le.trans hb))

/-- A proof on any fixed positive interval of small losses suffices. -/
theorem spatialCollisionFamily_of_small_losses {s d t ζ₀ : ℝ} (hζ₀ : 0 < ζ₀)
    (h : ∀ ζ : ℝ, 0 < ζ → ζ ≤ ζ₀ → SpatialCollisionAt s d t ζ) :
    SpatialCollisionFamily s d t := by
  intro ζ hζ
  exact (h (min ζ ζ₀) (lt_min hζ hζ₀) (min_le_right _ _)).mono_loss (min_le_left _ _)

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
