import Submission.Obl.br3_selected_profile_affine_block_laws.NativeCodebookPartitions
import Submission.Obl.br3_selected_profile_affine_block_laws.NativeBlockTests

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Set PhysicalProfile
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical Topology FiniteApertureMesh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
    (R : DyadicShapeTimeLimits S)

noncomputable abbrev frozenTestParentAt {n N : ℕ} {T : Type}
    (i v w h : ℝ) (tied : T → Fin (N + 1) × Fin (N + 1))
    (test : FrozenBlocks.FrozenTest n N T) (l : ℕ) (ω : (R.meshAt l).Ω) :=
  (R.physicalAt v (matchedApertureDepths m i v) l ω,
    FrozenBlocks.frozenTestParent tied ((R.precisionAt l) ^ h)
      (R.finiteBlockAt i v w h l).c (R.finiteBlockAt i v w h l).r test
      ((R.finiteBlockAt i v w h l).point ω, (R.finiteBlockAt i v w h l).label ω))

noncomputable abbrev frozenTestChildAt {n N : ℕ} {T : Type}
    (i v w h : ℝ) (tied : T → Fin (N + 1) × Fin (N + 1)) (r : Fin 4 → Fin n)
    (test : FrozenBlocks.FrozenTest n N T) (l : ℕ) (ω : (R.meshAt l).Ω) :=
  FrozenBlocks.frozenTestChild tied r ((R.precisionAt l) ^ h)
    (R.finiteBlockAt i v w h l).frozenPoint (R.finiteBlockAt i v w h l).c
    (R.finiteBlockAt i v w h l).r test
    ((R.finiteBlockAt i v w h l).point ω, (R.finiteBlockAt i v w h l).label ω)

end DyadicShapeTimeLimits

namespace NativeBlockTests

variable {γ β m : ℝ} {M : MixedSelectedMeshProfile γ β m}
    {n N : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {i v w h s σ η : ℝ}
    (C : NativeBlockTests M n N r A i v w h s σ η)

/-- The homogeneous centers indexed in exactly the frozen test order. -/
def frozenCenter {T : Type} (tied : T → Fin (N + 1) × Fin (N + 1)) :
    FrozenBlocks.FrozenTest n N T → ℝ
  | .inl jk => C.groupCenter jk.1 jk.2
  | .inr (.inl jk) => C.parameterCenter jk.1 jk.2
  | .inr (.inr t) => C.tiedCenter (tied t).1 (tied t).2

/-- Every native selected test transfers to the corresponding frozen
finite-codebook observation on the SAME law and at the SAME precision. -/
theorem frozen_homogeneous (hm : 0 ≤ m) (hvw : v ≤ w)
    {T : Type} (tied : T → Fin (N + 1) × Fin (N + 1))
    (htie : ∀ t : T, r 1 = r 2) (horder : ∀ t : T, (tied t).1 ≤ (tied t).2)
    (test : FrozenBlocks.FrozenTest n N T) :
    Homogeneous (fun l => (M.limits.precisionAt l) ^ h) (fun l => (M.limits.meshAt l).p)
      (M.limits.frozenTestParentAt i v w h tied test)
      (fun l => rawObservationCode (M.limits.frozenTestChildAt i v w h tied r test l))
      (C.frozenCenter tied test) := by
  cases test with
  | inl jk =>
    obtain ⟨j, k⟩ := jk
    refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ (C.group_homogeneous j k)
    · intro l ω ω'
      exact (matched_frozen_group_parent_partition tied (M.limits.precisionAt_pos l)
        (M.limits.precisionAt_lt_one l).le hm hvw (M.limits.timeAt l) (M.limits.normalAt l)
        (M.limits.VAt l ∘ M.limits.particleAt l) (M.limits.AAt l ∘ M.limits.particleAt l)
        j k ω ω').symm
    · intro l ω ω'
      have hraw : M.limits.frozenTestChildAt i v w h tied r (.inl (j, k)) l =
          subsetSelectedGrid ((M.limits.precisionAt l) ^ (h * blockPrefixDepth N k))
            (M.limits.blockDataAt i v w h l) (clockCoordinateGroup r j) :=
        matched_frozen_group_child tied r (M.limits.precisionAt_pos l)
          (M.limits.timeAt l) (M.limits.normalAt l) (M.limits.VAt l ∘ M.limits.particleAt l)
          (M.limits.AAt l ∘ M.limits.particleAt l) j k
      simp only [finiteGridTag, rawObservationCode, finiteCoreCoordinateCode, Subtype.mk.injEq]
      rw [congrFun hraw ω', congrFun hraw ω]
  | inr rest =>
    cases rest with
    | inl jk =>
      obtain ⟨j, k⟩ := jk
      refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ (C.parameter_homogeneous j k)
      · intro l ω ω'
        rfl
      · intro l ω ω'
        simp only [rawObservationCode, finiteCoreCoordinateCode, Subtype.mk.injEq]
        change (M.limits.finiteBlockAt i v w h l).prefixChild ((M.limits.precisionAt l) ^ h)
          (.inr (j, k)) ω' = (M.limits.finiteBlockAt i v w h l).prefixChild
          ((M.limits.precisionAt l) ^ h) (.inr (j, k)) ω ↔ _
        dsimp only [DyadicShapeTimeLimits.frozenTestChildAt]
        rw [(M.limits.finiteBlockAt i v w h l).frozen_parameter_child tied r _ j k ω',
          (M.limits.finiteBlockAt i v w h l).frozen_parameter_child tied r _ j k ω]
        exact FrozenBlocks.encodeZ_injective.eq_iff.symm
    | inr t =>
      have hg (l : ℕ) (ω : (M.limits.meshAt l).Ω) :
          (M.limits.finiteBlockAt i v w h l).c ((M.limits.finiteBlockAt i v w h l).label ω) =
          M.limits.blockTimeParameterAt v w l ω :=
        matchedFiniteBlock_c_label _ _ _ _ _ _ _ _ _ _ ω
      have he (l : ℕ) (ω : (M.limits.meshAt l).Ω) :
          (M.limits.finiteBlockAt i v w h l).r ((M.limits.finiteBlockAt i v w h l).label ω) =
          M.limits.blockNormalParameterAt v w l ω :=
        matchedFiniteBlock_r_label _ _ _ _ _ _ _ _ _ _ ω
      refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_
        (C.tied_homogeneous (htie t) (tied t).1 (tied t).2 (horder t))
      · intro l ω ω'
        exact ((M.limits.finiteBlockAt i v w h l).frozen_tied_parent_partition
          (M.limits.physicalAt v (matchedApertureDepths m i v) l) tied
          ((M.limits.precisionAt l) ^ h) t (M.limits.blockTimeParameterAt v w l)
          (M.limits.blockNormalParameterAt v w l) (hg l) (he l) ω ω').symm
      · intro l ω ω'
        simp only [DyadicShapeTimeLimits.blockJointFloorAt, rawObservationCode,
          finiteCoreCoordinateCode, Subtype.mk.injEq]
        dsimp only [DyadicShapeTimeLimits.frozenTestChildAt]
        rw [(M.limits.finiteBlockAt i v w h l).frozen_tied_child tied r _ t
          (M.limits.blockTimeParameterAt v w l) (M.limits.blockNormalParameterAt v w l)
          (hg l) (he l) ω',
          (M.limits.finiteBlockAt i v w h l).frozen_tied_child tied r _ t
          (M.limits.blockTimeParameterAt v w l) (M.limits.blockNormalParameterAt v w l)
          (hg l) (he l) ω]
        exact FrozenBlocks.encodeZZ_injective.eq_iff.symm

end NativeBlockTests

end Submission.Obl.br3_selected_profile_affine_block_laws
