/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicCoarseCells.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AnisotropicCoarseCells.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/AnisotropicCoarseCells.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicTransportGeometry
import Submission.Obl.br3_selected_profile_affine_block_laws.MixedInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_particle_predictable_angle_localization (compress compress_re compress_im)
open scoped Classical

/-- Midpoints of the intervals of length two used in exact coarse caps. -/
noncomputable def scalarMidpoint (k : ℤ) : ℝ := 2 * (k : ℝ) + 1

lemma scalarMidpoint_error (x : ℝ) : |x - scalarMidpoint ⌊x / 2⌋| ≤ 1 := by
  have hl := Int.floor_le (x / 2)
  have hu := Int.lt_floor_add_one (x / 2)
  unfold scalarMidpoint
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

noncomputable def coarsePhaseGrid (ρ b d r c₀ : ℝ) (Q V A : ℂ) : Fin 4 → ℤ :=
  let v := anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q 0 V
  let x := anisotropicCoordinates (ρ ^ (b + r)) (ρ ^ d) Q 0 (A + c₀ • V)
  ![⌊v.re / 2⌋, ⌊v.im / 2⌋, ⌊x.re / 2⌋, ⌊x.im / 2⌋]

noncomputable def coarseVelocityCenter (ρ b d : ℝ) (Q : ℂ) (q : Fin 4 → ℤ) : ℂ :=
  anisotropicCenter (ρ ^ b) (ρ ^ d) Q 0 (Complex.mk (scalarMidpoint (q 0)) (scalarMidpoint (q 1)))

noncomputable def coarsePositionCenter (ρ b d r : ℝ) (Q : ℂ) (q : Fin 4 → ℤ) : ℂ :=
  anisotropicCenter (ρ ^ (b + r)) (ρ ^ d) Q 0 (Complex.mk (scalarMidpoint (q 2)) (scalarMidpoint (q 3)))

lemma coarsePhaseGrid_geometry {ρ : ℝ} (hρ : 0 < ρ) (b d r c₀ : ℝ)
    {Q : ℂ} (hQ : ‖Q‖ = 1) (V A : ℂ) :
    let q := coarsePhaseGrid ρ b d r c₀ Q V A
    InRectangle V (coarseVelocityCenter ρ b d Q q) Q (ρ ^ b) (ρ ^ (b + d)) ∧
      InRectangle (A + c₀ • V) (coarsePositionCenter ρ b d r Q q) Q
        (ρ ^ (b + r)) (ρ ^ (b + d + r)) := by
  have hQ0 : Q ≠ 0 := by intro hh; simp [hh] at hQ
  have hd := Real.rpow_pos_of_pos hρ d
  have hrect (z : ℂ) (hz : InRectangle z 0 1 1 1) :
      InRectangle (compress (ρ ^ d) z) 0 1 1 (ρ ^ d) := by
    simp only [InRectangle, sub_zero, mul_one, compress_re, compress_im, abs_mul,
      abs_of_pos hd] at hz ⊢
    exact ⟨hz.1, by nlinarith only [mul_le_mul_of_nonneg_left hz.2 hd.le]⟩
  have hunit (z : ℂ) : InRectangle z
      (Complex.mk (scalarMidpoint ⌊z.re / 2⌋) (scalarMidpoint ⌊z.im / 2⌋)) 1 1 1 := by
    constructor
    · simpa only [mul_one, Complex.sub_re] using scalarMidpoint_error z.re
    · simpa only [mul_one, Complex.sub_im] using scalarMidpoint_error z.im
  have hv := anisotropicCoordinates_rectangle (Real.rpow_pos_of_pos hρ b) hd.ne' hQ0 hrect 0 V
    _ (hunit (anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q 0 V))
  have hx := anisotropicCoordinates_rectangle (Real.rpow_pos_of_pos hρ (b + r)) hd.ne' hQ0 hrect 0 (A + c₀ • V)
    _ (hunit (anisotropicCoordinates (ρ ^ (b + r)) (ρ ^ d) Q 0 (A + c₀ • V)))
  have heq : (b + r) + d = b + d + r := by ring
  simpa only [coarsePhaseGrid, coarseVelocityCenter, coarsePositionCenter, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    mul_one, ← Real.rpow_add hρ, heq] using And.intro hv hx

section FiniteLaw

variable {Ω I P : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [Fintype P]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace P] [MeasurableSingletonClass P]

noncomputable def coarsePhysicalCode (ρ b d r : ℝ) (particle : Ω → I) (pre : Ω → P)
    (V A : I → ℂ) (time : P → ℝ) (frame : P → ℂ) (ω : Ω) : P × (Fin 4 → ℤ) :=
  (pre ω, coarsePhaseGrid ρ b d r (time (pre ω)) (frame (pre ω)) (V (particle ω)) (A (particle ω)))

noncomputable def coarsePhysicalTag (ρ b d r : ℝ) (particle : Ω → I) (pre : Ω → P)
    (V A : I → ℂ) (time : P → ℝ) (frame : P → ℂ) (ω : Ω) :
    ↑(univ.image (coarsePhysicalCode ρ b d r particle pre V A time frame)) :=
  ⟨coarsePhysicalCode ρ b d r particle pre V A time frame ω,
    mem_image.mpr ⟨ω, mem_univ _, rfl⟩⟩

/-- Canonical coarse cells contain each original trajectory exactly, with
centers decoded solely from the actual coarse observation. -/
lemma coarsePhysicalTag_geometry {ρ : ℝ} (hρ : 0 < ρ) (b d r : ℝ)
    (particle : Ω → I) (pre : Ω → P) (V A : I → ℂ) (time : P → ℝ) (frame : P → ℂ)
    (hframe : ∀ p, ‖frame p‖ = 1) (ω : Ω) :
    let q := (coarsePhysicalTag ρ b d r particle pre V A time frame ω).val
    InRectangle (V (particle ω)) (coarseVelocityCenter ρ b d (frame q.1) q.2)
      (frame q.1) (ρ ^ b) (ρ ^ (b + d)) ∧
    InRectangle (A (particle ω) + time q.1 • V (particle ω))
      (coarsePositionCenter ρ b d r (frame q.1) q.2) (frame q.1)
      (ρ ^ (b + r)) (ρ ^ (b + d + r)) :=
  coarsePhaseGrid_geometry hρ b d r (time (pre ω)) (hframe (pre ω)) (V (particle ω)) (A (particle ω))

/-- The actual coarse label is determined by the particle and the retained
time/orientation pre; its conditional recovery cost is exactly zero. -/
lemma coarsePhysicalTag_conditional_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ b d r : ℝ) (particle : Ω → I) (pre : Ω → P)
    (V A : I → ℂ) (time : P → ℝ) (frame : P → ℂ) :
    conditional μ (coarsePhysicalTag ρ b d r particle pre V A time frame)
      (fun ω => (particle ω, pre ω)) = 0 := by
  letI : Nonempty ↑(univ.image (coarsePhysicalCode ρ b d r particle pre V A time frame)) :=
    ⟨coarsePhysicalTag ρ b d r particle pre V A time frame (Classical.choice inferInstance)⟩
  apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
  intro ω ω' h
  apply Subtype.ext
  simp only [Prod.mk.injEq] at h
  simp only [coarsePhysicalTag, coarsePhysicalCode, h.1, h.2]

end FiniteLaw

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
