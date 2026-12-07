import Submission.Obl.br3_selected_profile_affine_block_laws.FrozenBlockTails
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedFiniteInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionGroups

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset PhysicalProfile
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace PhysicalProfile

/-- The four original pre-point coordinates in the frozen format. -/
def FiniteAffineBlock.frozenPoint {Ω : Type*} (B : FiniteAffineBlock Ω)
    (P : Fin B.np) : Fin 4 → ℝ := ![B.X P, B.Y P, B.W P, B.Z P]

theorem FiniteAffineBlock.frozenPoint_data {Ω : Type*} (B : FiniteAffineBlock Ω)
    (P : Fin B.np) (θ : Fin B.nl) :
    FrozenBlocks.frozenShear (B.frozenPoint P) (B.c θ) (B.r θ) = B.data P θ := rfl

variable {Ω : Type*} [Fintype Ω] {n N : ℕ} {T : Type}

/-- The actual frozen grouped child is exactly the selected group
prefix on the original sample space, before any law is changed. -/
theorem matched_frozen_group_child (tied : T → Fin (N + 1) × Fin (N + 1))
    (r : Fin 4 → Fin n) {ε h m i v w : ℝ} (hε : 0 < ε)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (j : Fin n) (k : Fin (N + 1)) :
    let B := matchedFiniteBlock ε (ε ^ h) m i v w time normal V A
    (fun ω => FrozenBlocks.frozenTestChild tied r (ε ^ h) B.frozenPoint B.c B.r (.inl (j, k))
      (B.point ω, B.label ω)) =
      subsetSelectedGrid (ε ^ (h * blockPrefixDepth N k))
        (matchedBlockCanonicalData ε (ε ^ h) m i v w time normal V A) (clockCoordinateGroup r j) := by
  intro B
  funext ω z
  have hdata : B.data (B.point ω) (B.label ω) =
      matchedBlockCanonicalData ε (ε ^ h) m i v w time normal V A ω :=
    matchedFiniteBlock_data ε (ε ^ h) m i v w time normal V A ω
  simp only [FrozenBlocks.frozenTestChild, FiniteAffineBlock.frozenPoint_data,
    hdata, FrozenBlocks.groupBins, subsetSelectedGrid,
    clockCoordinateGroup, mem_filter, mem_univ, true_and, blockPrefixRadius,
    ← Real.rpow_mul hε.le]

/-- The frozen coordinate parent and the actual grouped-profile parent
have the same partition. The coarse label is recovered internally. -/
theorem matched_frozen_group_parent_partition
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (tied : T → Fin (N + 1) × Fin (N + 1))
    {ε ρ m i v w : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 ≤ m) (hvw : v ≤ w)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (j : Fin n) (k : Fin (N + 1)) (ω ω' : Ω) :
    let B := matchedFiniteBlock ε ρ m i v w time normal V A
    (matchedBlockBase ε m i v time normal V A ω',
      FrozenBlocks.frozenTestParent (n := n) tied ρ B.c B.r (.inl (j, k)) (B.point ω', B.label ω')) =
    (matchedBlockBase ε m i v time normal V A ω,
      FrozenBlocks.frozenTestParent (n := n) tied ρ B.c B.r (.inl (j, k)) (B.point ω, B.label ω)) ↔
      matchedBlockParent ε m i v w time normal V A ω' =
        matchedBlockParent ε m i v w time normal V A ω := by
  letI : Nonempty Ω := ⟨ω⟩
  intro B
  simpa only [FrozenBlocks.frozenTestParent, Prod.mk.injEq, Fin.succ_inj] using
    matchedFiniteBlock_parent_partition hε hε1 hm hvw time normal V A ω ω'

/-- Parameter parents coincide exactly with the original scalar-test
parents, including their base cell. -/
theorem FiniteAffineBlock.frozen_parameter_parent {J : Type*}
    (B : FiniteAffineBlock Ω) (base : Ω → J) (tied : T → Fin (N + 1) × Fin (N + 1))
    (ρ : ℝ) (j : Fin 2) (k : Fin (N + 1)) (ω : Ω) :
    (base ω, FrozenBlocks.frozenTestParent (n := n) tied ρ B.c B.r (.inr (.inl (j, k)))
      (B.point ω, B.label ω)) = B.prefixParent base (.inr (j, k)) ω := rfl

/-- The frozen parameter child is an injective coding of the original
scalar test child; its surprise partition is unchanged. -/
theorem FiniteAffineBlock.frozen_parameter_child
    (B : FiniteAffineBlock Ω) (tied : T → Fin (N + 1) × Fin (N + 1))
    (r : Fin 4 → Fin n) (ρ : ℝ) (j : Fin 2) (k : Fin (N + 1)) (ω : Ω) :
    FrozenBlocks.frozenTestChild tied r ρ B.frozenPoint B.c B.r (.inr (.inl (j, k)))
      (B.point ω, B.label ω) = FrozenBlocks.encodeZ (B.prefixChild ρ (.inr (j, k)) ω) := rfl

/-- The tied parent is the original dyadic square, recoded by its
least label and then by an actual finite image. -/
theorem FiniteAffineBlock.frozen_tied_parent_partition {J : Type*}
    (B : FiniteAffineBlock Ω) (base : Ω → J) (tied : T → Fin (N + 1) × Fin (N + 1))
    (ρ : ℝ) (t : T) (g e : Ω → ℝ)
    (hg : ∀ ω, B.c (B.label ω) = g ω) (he : ∀ ω, B.r (B.label ω) = e ω) (ω ω' : Ω) :
    (base ω', FrozenBlocks.frozenTestParent (n := n) tied ρ B.c B.r (.inr (.inr t))
      (B.point ω', B.label ω')) =
    (base ω, FrozenBlocks.frozenTestParent (n := n) tied ρ B.c B.r (.inr (.inr t))
      (B.point ω, B.label ω)) ↔
    (base ω', rawObservationCode (fun z => FrozenBlocks.dyadicSquare
      (FrozenBlocks.meshLevel ρ N (tied t).1) (g z) (e z)) ω') =
    (base ω, rawObservationCode (fun z => FrozenBlocks.dyadicSquare
      (FrozenBlocks.meshLevel ρ N (tied t).1) (g z) (e z)) ω) := by
  simp only [FrozenBlocks.frozenTestParent, Prod.mk.injEq, Fin.succ_inj,
    FrozenBlocks.squareRep_eq_iff, rawObservationCode, finiteCoreCoordinateCode,
    Subtype.mk.injEq, hg, he]

/-- The tied frozen child is an injective code of its exact original
fine dyadic square. -/
theorem FiniteAffineBlock.frozen_tied_child
    (B : FiniteAffineBlock Ω) (tied : T → Fin (N + 1) × Fin (N + 1))
    (r : Fin 4 → Fin n) (ρ : ℝ) (t : T) (g e : Ω → ℝ)
    (hg : ∀ ω, B.c (B.label ω) = g ω) (he : ∀ ω, B.r (B.label ω) = e ω) (ω : Ω) :
    FrozenBlocks.frozenTestChild tied r ρ B.frozenPoint B.c B.r (.inr (.inr t))
      (B.point ω, B.label ω) = FrozenBlocks.encodeZZ (FrozenBlocks.dyadicSquare
        (FrozenBlocks.meshLevel ρ N (tied t).2) (g ω) (e ω)) := by
  simp only [FrozenBlocks.frozenTestChild, hg, he]

end PhysicalProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
