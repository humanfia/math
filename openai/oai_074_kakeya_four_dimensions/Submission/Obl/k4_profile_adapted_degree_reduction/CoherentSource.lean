import Submission.Obl.k4_profile_adapted_degree_reduction.NativeCoherentSources

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialStripAtlas
open scoped RealInnerProductSpace

noncomputable section

/-- One actual original-frame velocity strip per fragment, with its original
terminal residual and original weighted product law. -/
def AtlasData.CoherentSource {W C : ℕ} (d : AtlasData W C)
    (Nk loss κ radius : ℝ) (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W)
    (H : Fin W → Set Ev) (ω : Fin W → ℝ) (ν : Fin W → Measure Ln) : Prop :=
  ∃ (V : Fin d.C₂ → Set Ev) (normal : Fin d.C₂ → P2) (offset : Fin d.C₂ → ℝ),
    (∀ b, MeasurableSet (V b)) ∧ (∀ b, V b ⊆ d.F₂ b ∩ H (γ (d.Χ b))) ∧
    (∀ b, ‖normal b‖ = 1) ∧
    (∀ b x, x ∈ V b →
      |inner ℝ (CoarsePlaneAssignments.nativeVelocity (d.frameOf T j b) x.1)
        (normal b)-offset b| ≤ radius) ∧
    ENNReal.ofReal (Nk^(-loss)*κ⁻¹/16) ≤
      ∑ b, ENNReal.ofReal (ω (γ (d.Χ b)))*((ν (γ (d.Χ b))).prod volume) (V b)

/-- The fixed global plane-menu cost is absorbed by a positive-power
margin. No count of cells, gauges, codes or intercepts appears. -/
theorem coherent_menu_mass_floor {N α κ : ℝ} {q : ℕ} {mass : ENNReal}
    (hN : 0 < N) (hα : 0 ≤ α) (hκ : 0 < κ) (hq : 0 < q)
    (hmargin : 8*(18*q : ℕ) ≤ N^(10*α))
    (hmass : ENNReal.ofReal (N^(-22*α)*κ⁻¹/128) ≤ (18*q : ℕ)*mass) :
    ENNReal.ofReal (N^(-(32*α))*κ⁻¹/16) ≤ mass := by
  have hexp : N^(10*α)*N^(-(32*α)) = N^(-22*α) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hm := mul_le_mul_of_nonneg_right hmargin
    (show 0 ≤ N^(-(32*α))*κ⁻¹ by positivity)
  have hexp' : N^(10*α)*(N^(-(32*α))*κ⁻¹) = N^(-22*α)*κ⁻¹ := by
    rw [← mul_assoc,hexp]
  rw [hexp'] at hm
  have hr : (18*q : ℕ)*(N^(-(32*α))*κ⁻¹/16) ≤ N^(-22*α)*κ⁻¹/128 := by
    nlinarith
  have he : ((18*q : ℕ) : ENNReal)*ENNReal.ofReal (N^(-(32*α))*κ⁻¹/16) ≤
      ((18*q : ℕ) : ENNReal)*mass := by
    apply le_trans _ hmass
    simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ ((18*q : ℕ) : ℝ)),
      ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hr
  apply (ENNReal.mul_le_mul_iff_left (by positivity : ((18*q : ℕ) : ENNReal) ≠ 0)
    (by finiteness : ((18*q : ℕ) : ENNReal) ≠ ⊤)).mp
  simpa only [mul_comm] using he

end
end Submission.Obl.k4_profile_adapted_degree_reduction
