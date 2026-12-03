/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/PairedPointCore.lean,
branch x0145 through eba1ea21. Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.PairedCoordinateCodes
import Submission.Lib.BR3OriginalMiddle.DominatedCoverTupleCore
import Submission.Lib.BR3OriginalMiddle.ParentProductFloors

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

/-- Starting from the two named pinned-frame products and a point law
dominated by both original columns, construct ONE actual point core.
It carries the enlarged first-frame and rotated second-frame products,
and every positive finite `(X,N)` parent has controlled final ratio.
There is no fresh KL or conditional independence assumption.
The choice `H = univ`, `δ = 1/28` always satisfies the mass budget;
then the parent-ratio bound is the fixed constant 56. -/
theorem exists_paired_frame_point_core {Ω : Type*} [Fintype Ω]
    {ρ u v α : ℝ} (hρ : 0 < ρ) (hunit : u ^ 2 + v ^ 2 = 1)
    (X Y0 W0 Z0 Y1 W1 Z1 : Ω → ℝ)
    (hY : ∀ P, Y1 P = Y0 P + α * u * X P)
    (hW : ∀ P, W1 P = W0 P + α * v * X P)
    (p : Fin 2 → Ω → ℝ) (q : Ω → ℝ)
    (hp : ∀ i P, 0 ≤ p i P) (hq : ∀ P, 0 ≤ q P)
    (hp1 : ∀ i, ∑ P, p i P = 1) (hq1 : ∑ P, q P = 1)
    (K L : Fin 2 → ℝ) (hK : ∀ i, 0 ≤ K i) (hL : ∀ i, 0 ≤ L i)
    (hdom : ∀ i P, q P ≤ L i * p i P)
    (hprod : ∀ i a,
      fiberIn (p i) univ (fun P => fun g => pairedOldFrameCodes ρ X Y0 W0 Z0 Y1 W1 Z1 i g P) a ≤
        K i * ∏ g, fiberIn (p i) univ (pairedOldFrameCodes ρ X Y0 W0 Z0 Y1 W1 Z1 i g) (a g))
    (H : Finset Ω) {δ : ℝ} (hδ : 0 < δ) (hbudget : 1 / 2 ≤ setMass q H - 7 * δ) :
    ∃ E : Finset Ω, E ⊆ H ∧ 1 / 2 ≤ setMass q E ∧
      (∀ P, finiteCoreNormalizedLaw q E P ≤ 2 * q P) ∧
      (∀ i a,
        fiberIn (finiteCoreNormalizedLaw q E) univ
          (fun P => fun g => pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 i g P) a ≤
          ((L i * K i * ![(7 : ℝ), 25] i) / δ ^ 3) * ∏ g,
            fiberIn (finiteCoreNormalizedLaw q E) univ
              (pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 i g) (a g)) ∧
      (∀ a b, 0 < fiberIn q E (fun P =>
          (pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 1 0 P,
            FiniteBlocks.bin ρ (pairedNormal u v Y0 W0 P))) (a, b) →
        fiberIn (finiteCoreNormalizedLaw q E) univ
            (pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 1 0) a *
          fiberIn (finiteCoreNormalizedLaw q E) univ
            (fun P => FiniteBlocks.bin ρ (pairedNormal u v Y0 W0 P)) b ≤
        (2 / δ) * fiberIn (finiteCoreNormalizedLaw q E) univ (fun P =>
          (pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 1 0 P,
            FiniteBlocks.bin ρ (pairedNormal u v Y0 W0 P))) (a, b)) := by
  let old := pairedOldFrameCodes ρ X Y0 W0 Z0 Y1 W1 Z1
  let new := pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1
  let PX := new 1 0
  let PN := fun P => FiniteBlocks.bin ρ (pairedNormal u v Y0 W0 P)
  let F : Unit → Ω → PairedCoordinateCode × ℤ := fun _ P => (PX P, PN P)
  let w : Unit → (PairedCoordinateCode × ℤ) → ℝ :=
    fun _ a => fiberIn q univ PX a.1 * fiberIn q univ PN a.2
  have hw : ∀ i a, 0 ≤ w i a := fun _ _ =>
    mul_nonneg (fiberIn_nonneg hq _ _ _) (fiberIn_nonneg hq _ _ _)
  have hw1 : ∀ i (B : Finset (PairedCoordinateCode × ℤ)), ∑ a ∈ B, w i a ≤ 1 :=
    fun _ B => finite_marginal_product_sum_le_one q hq hq1 PX PN B
  have hcard : ∀ i g a, ((pairedFrameCover u v i g a).card : ℝ) ≤ (pairedFrameCoverSize i g : ℝ) :=
    fun i g a => Nat.cast_le.mpr (pairedFrameCover_card_le u v i g a)
  have hN : ∀ i g, (0 : ℝ) < (pairedFrameCoverSize i g : ℝ) :=
    fun i g => Nat.cast_pos.mpr (pairedFrameCoverSize_pos i g)
  have hbudget' : 1 / 2 ≤ setMass q H - δ * (Fintype.card (Fin 2) * (3 : ℝ) + Fintype.card Unit) := by
    norm_num only [Fintype.card_fin, Fintype.card_unit, Nat.cast_ofNat, Nat.cast_one] at ⊢
    linarith only [hbudget]
  obtain ⟨E, hEH, hM, hqdom, hproducts, hF⟩ := exists_dominated_cover_tuple_core (by norm_num : 0 < 3)
    p q hp hq hp1 hq1 old new (pairedFrameCover u v)
    (pairedFrameCodes_prediction hρ hunit X Y0 W0 Z0 Y1 W1 Z1 hY hW)
    K L (fun i g => (pairedFrameCoverSize i g : ℝ)) hK hL hN hcard hdom hprod
    F w hw hw1 H hδ hbudget'
  refine ⟨E, hEH, hM, hqdom, ?_, ?_⟩
  · intro i a
    simpa only [pairedFrameCoverSize_prod] using hproducts i a
  · intro a b hparent
    exact finiteCoreNormalizedLaw_parent_product_ratio_half q hq E hM PX PN hδ
      (fun a b => hF () (a, b)) a b hparent

end Submission.Lib.BR3OriginalMiddle
