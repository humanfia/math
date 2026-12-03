import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.FrozenBlockTools
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedFiniteInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory PhysicalProfile
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private theorem fixed_conditional_congr {Ω X X' Y Y' : Type*} [Fintype Ω]
    (p : Ω → ℝ) (x : Ω → X) (x' : Ω → X') (y : Ω → Y) (y' : Ω → Y')
    (hx : ∀ ω ω', x ω' = x ω ↔ x' ω' = x' ω)
    (hy : ∀ ω ω', y ω' = y ω ↔ y' ω' = y' ω) :
    obsConditional p x y = obsConditional p x' y' := by
  unfold obsConditional
  exact Obs.condEnt_congr p x x' y y' hx hy

namespace PhysicalProfile

/-- The grouped original coordinate information equals the finite
codebook information for ANY assignment of the four clocks to groups.
Generalizes the same-tree o134 GroupedCanonicalInformation identity. -/
theorem conditionalCoordinateMultiInformation_eq_clock_groups
    {Ω J : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (base : Ω → J) {np nl n : ℕ} (particle : Ω → Fin np) (label : Ω → Fin nl)
    (r : Fin 4 → Fin n) (ρ : ℝ) (Q : Fin np → Fin nl → Fin 4 → ℝ) :
    let C : Fin n → (Fin np × Fin nl) → (Fin 4 → ℤ) :=
      fun i u => FrozenBlocks.groupBins r i ρ (Q u.1 u.2)
    conditionalCoordinateMultiInformation p base particle label
      (fun i P θ => finiteCoreCoordinateCode C i (P, θ)) =
      clockGroupMultiInformation p (fun ω => (base ω, label ω)) r ρ
        (fun ω => Q (particle ω) (label ω)) := by
  intro C
  haveI := tableMeasure_probability p hp hp1
  unfold conditionalCoordinateMultiInformation clockGroupMultiInformation
  apply congrArg₂ (fun a b : ℝ => a - b)
  · apply sum_congr rfl
    intro i _
    rw [conditional_tableMeasure_eq_obs p hp hp1]
    simp only [obs_condEnt_canonical]
    refine fixed_conditional_congr p _ _ _ _ ?_ (fun _ _ => Iff.rfl)
    intro ω ω'
    simp only [finiteCoreCoordinateCode, finiteGridTag, Subtype.mk.injEq, C, funext_iff,
      FrozenBlocks.groupBins, subsetSelectedGrid, clockCoordinateGroup,
      mem_filter, mem_univ, true_and]
  · rw [conditional_tableMeasure_eq_obs p hp hp1]
    simp only [obs_condEnt_canonical]
    refine fixed_conditional_congr p _ _ _ _ ?_ (fun _ _ => Iff.rfl)
    intro ω ω'
    constructor
    · intro heq
      apply Subtype.ext
      funext j
      have hj := congrFun (congrArg Subtype.val (congrFun heq (r j))) j
      simpa only [finiteCoreCoordinateCode, finiteGridTag, C, FrozenBlocks.groupBins, ite_true] using hj
    · intro heq
      funext i
      apply Subtype.ext
      funext j
      have hj := congrFun (congrArg Subtype.val heq) j
      dsimp only [finiteCoreCoordinateCode, C, FrozenBlocks.groupBins]
      split_ifs
      · exact hj
      · rfl

/-- The information budget depends only on the original conditioning
partition, rather than its finite alphabet. -/
theorem clockGroupMultiInformation_parent_partition
    {Ω P P' : Type*} [Fintype Ω] [Fintype P] [Fintype P']
    (p : Ω → ℝ) (parent : Ω → P) (parent' : Ω → P')
    {n : ℕ} (r : Fin 4 → Fin n) (ρ : ℝ) (Q : Ω → Fin 4 → ℝ)
    (hparent : ∀ ω ω', parent ω' = parent ω ↔ parent' ω' = parent' ω) :
    clockGroupMultiInformation p parent r ρ Q = clockGroupMultiInformation p parent' r ρ Q := by
  unfold clockGroupMultiInformation
  apply congrArg₂ (fun a b : ℝ => a - b)
  · apply sum_congr rfl
    intro i _
    simp only [obs_condEnt_canonical]
    exact fixed_conditional_congr p _ _ _ _ (fun _ _ => Iff.rfl) hparent
  · simp only [obs_condEnt_canonical]
    exact fixed_conditional_congr p _ _ _ _ (fun _ _ => Iff.rfl) hparent

/-- The ACTUAL finite block codebook has exactly the native original
information budget for arbitrary clock groups. -/
theorem matchedFiniteBlock_clock_information_eq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {ε ρ m i v w : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 ≤ m) (hvw : v ≤ w)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) {n : ℕ} (r : Fin 4 → Fin n) :
    let B := matchedFiniteBlock ε ρ m i v w time normal V A
    let C : Fin n → (Fin B.np × Fin B.nl) → (Fin 4 → ℤ) :=
      fun j u => FrozenBlocks.groupBins r j ρ (B.data u.1 u.2)
    conditionalCoordinateMultiInformation p (matchedBlockBase ε m i v time normal V A) B.point B.label
      (fun j P θ => finiteCoreCoordinateCode C j (P, θ)) =
      clockGroupMultiInformation p (matchedBlockParent ε m i v w time normal V A) r ρ
        (matchedBlockCanonicalData ε ρ m i v w time normal V A) := by
  intro B C
  have H := conditionalCoordinateMultiInformation_eq_clock_groups p hp hp1
    (matchedBlockBase ε m i v time normal V A) B.point B.label r ρ B.data
  have hQ : (fun ω => B.data (B.point ω) (B.label ω)) =
      matchedBlockCanonicalData ε ρ m i v w time normal V A := by
    funext ω
    exact matchedFiniteBlock_data ε ρ m i v w time normal V A ω
  dsimp only at H
  rw [hQ] at H
  exact H.trans (clockGroupMultiInformation_parent_partition p _ _ r ρ _
    (matchedFiniteBlock_parent_partition hε hε1 hm hvw time normal V A))

end PhysicalProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
