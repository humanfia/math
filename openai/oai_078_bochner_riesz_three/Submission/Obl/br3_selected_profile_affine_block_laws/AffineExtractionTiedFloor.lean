import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionTied
import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionFloor
import Submission.Obl.br3_selected_profile_affine_block_laws.FrozenBlockTools
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshBlockObservations

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Set PhysicalProfile
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Topology Classical FiniteApertureMesh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace PhysicalProfile

/-- The vector and time/normal presentations have identical ceiling
prefix partitions. -/
theorem ceilDyadicObservation_eq_iff_matched {Ω : Type*} [Fintype Ω]
    (ρ a : ℝ) (value : Ω → Fin 2 → ℝ) (ω ω' : Ω) :
    ceilDyadicObservation ρ a value ω' = ceilDyadicObservation ρ a value ω ↔
      finiteGridTag (matchedLabelGrid ρ 1 a (fun z => value z 0) (fun z => value z 1)) ω' =
      finiteGridTag (matchedLabelGrid ρ 1 a (fun z => value z 0) (fun z => value z 1)) ω := by
  simp only [ceilDyadicObservation, finiteGridTag, Subtype.mk.injEq, matchedLabelGrid,
    dataDepthGrid, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]

/-- Exact recoding of the floor-clock vector as the frozen dyadic
square, without changing its prefix level. -/
theorem floorDyadicObservation_eq_iff_square {Ω : Type*} [Fintype Ω]
    (ρ : ℝ) (N : ℕ) (k : Fin (N + 1)) (value : Ω → Fin 2 → ℝ) (ω ω' : Ω) :
    floorDyadicObservation ρ (blockPrefixDepth N k) value ω' =
      floorDyadicObservation ρ (blockPrefixDepth N k) value ω ↔
      rawObservationCode (fun z => FrozenBlocks.dyadicSquare (FrozenBlocks.meshLevel ρ N k)
        (value z 0) (value z 1)) ω' =
      rawObservationCode (fun z => FrozenBlocks.dyadicSquare (FrozenBlocks.meshLevel ρ N k)
        (value z 0) (value z 1)) ω := by
  simp only [floorDyadicObservation, finiteGridTag, Subtype.mk.injEq, rawObservationCode,
    finiteCoreCoordinateCode, FrozenBlocks.dyadicSquare, FrozenBlocks.meshLevel,
    floorParameterDepthLevel, Real.logb, scalarPrefix, Nat.cast_ofNat,
    funext_iff, Fin.forall_fin_two, Prod.mk.injEq, mul_comm]

end PhysicalProfile

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
    (R : DyadicShapeTimeLimits S)

noncomputable abbrev blockJointFloorAt (v w h : ℝ) (N : ℕ) (k : Fin (N + 1)) (l : ℕ) :=
  rawObservationCode (fun ω => FrozenBlocks.dyadicSquare
    (FrozenBlocks.meshLevel ((R.precisionAt l) ^ h) N k)
    (R.blockTimeParameterAt v w l ω) (R.blockNormalParameterAt v w l ω))

end DyadicShapeTimeLimits

namespace MixedSelectedMeshProfile

variable {γ β : ℝ} (A : MixedSelectedMeshProfile γ β 1)

/-- The actual tied parameter tests are homogeneous at the FLOOR dyadic
levels required by the frozen finite block law. -/
theorem exists_tied_mesh_center_lower
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < 1 → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    {i v w h : ℝ} (hv : 0 < v) (hh : 0 < h) {N : ℕ} (hN : 0 < N)
    (k₀ k₁ : Fin (N + 1)) (hkk : k₀ ≤ k₁) (hadvance : v + h ≤ w)
    (htop : v + h * blockPrefixDepth N k₀ < 1) :
    ∃ α : ℝ, Homogeneous (fun l => (A.limits.precisionAt l) ^ h)
      (fun l => (A.limits.meshAt l).p)
      (fun l ω => (A.limits.physicalAt v (matchedApertureDepths 1 i v) l ω,
        A.limits.blockJointFloorAt v w h N k₀ l ω))
      (A.limits.blockJointFloorAt v w h N k₁) α ∧
      (A.limits.time (v + h * blockPrefixDepth N k₁) -
        A.limits.time (v + h * blockPrefixDepth N k₀)) / h ≤ α := by
  have hdepth : blockPrefixDepth N k₀ ≤ blockPrefixDepth N k₁ := by
    dsimp only [blockPrefixDepth]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hkk) (Nat.cast_nonneg _)
  obtain ⟨α, H, hα⟩ := A.exists_tied_dyadic_center_lower hγ hγ1 hβ Hbase Hbelow hv hh
    (blockPrefixDepth_bounds hN k₀) (blockPrefixDepth_bounds hN k₁) hdepth hadvance htop
  let value := fun l => matchedBlockParameterValues (A.limits.precisionAt l) 1 v w
    (A.limits.timeAt l) (A.limits.normalAt l)
  have Hceil : Homogeneous (fun l => (A.limits.precisionAt l) ^ h)
      (fun l => (A.limits.meshAt l).p)
      (fun l ω => (A.limits.physicalAt v (matchedApertureDepths 1 i v) l ω,
        ceilDyadicObservation ((A.limits.precisionAt l) ^ h) (blockPrefixDepth N k₀) (value l) ω))
      (fun l => ceilDyadicObservation ((A.limits.precisionAt l) ^ h)
        (blockPrefixDepth N k₁) (value l)) α := by
    refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ H
    · intro l ω ω'
      simp only [Prod.mk.injEq, ceilDyadicObservation_eq_iff_matched]
      rfl
    · intro l ω ω'
      exact (ceilDyadicObservation_eq_iff_matched _ _ _ ω ω').symm
  have Hfloor := homogeneous_floor_dyadic_of_ceil
    (fun l => (A.limits.precisionAt l) ^ h) (fun l => (A.limits.precisionAt l) ^ h)
    (fun l => (A.limits.meshAt l).p)
    (fun l => A.limits.physicalAt v (matchedApertureDepths 1 i v) l) value
    (fun l => (A.limits.meshAt l).nonneg) (fun l => (A.limits.meshAt l).prob)
    (fun l => Real.rpow_pos_of_pos (A.limits.precisionAt_pos l) h)
    (fun l => Real.rpow_lt_one (A.limits.precisionAt_pos l).le (A.limits.precisionAt_lt_one l) hh)
    (A.limits.precisionAt_tendsto.rpow_const_nhds_zero hh)
    (fun l => Real.rpow_pos_of_pos (A.limits.precisionAt_pos l) h)
    (fun l => Real.rpow_le_one (A.limits.precisionAt_pos l).le (A.limits.precisionAt_lt_one l).le hh.le)
    hdepth Hceil
  refine ⟨α, ?_, hα⟩
  refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ Hfloor
  · intro l ω ω'
    simp only [Prod.mk.injEq]
    apply and_congr Iff.rfl
    exact floorDyadicObservation_eq_iff_square _ N k₀ (value l) ω ω'
  · intro l ω ω'
    exact floorDyadicObservation_eq_iff_square _ N k₁ (value l) ω ω'

end MixedSelectedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
