import Submission.Obl.br3_affine_block_law_closure_rules.PhysicalTriples
import Submission.Obl.br3_affine_block_law_closure_rules.ProjectionAtomTail

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ)

abbrev PairIndex := Fin (Fintype.card (Fin D.M × Fin D.M))

noncomputable def pairAt (b : D.PairIndex) : Fin D.M × Fin D.M :=
  (Fintype.equivFin (Fin D.M × Fin D.M)).symm b

theorem sum_pairAt (f : (Fin D.M × Fin D.M) → ℝ) : ∑ b : D.PairIndex, f (D.pairAt b) = ∑ b, f b :=
  Equiv.sum_comp (Fintype.equivFin (Fin D.M × Fin D.M)).symm f

theorem frame_parameter_cap (hρ : 0 < ρ) (vertical : Bool) (t₁ t₂ R : ℝ) (hR : ρ ≤ R) :
    ∑ l ∈ univ.filter (fun l => |frameX vertical (D.g l) (D.e l) - t₁| ≤ R ∧
      |frameY vertical (D.g l) (D.e l) - t₂| ≤ R), D.ν l ≤ ρ ^ (-κ) * R ^ s := by
  cases vertical
  · apply le_trans ?_ (D.parameter_caps t₁ R hR).1
    apply sum_le_sum_of_subset_of_nonneg _ (fun l _ _ => D.label_nonneg l)
    intro l hl
    simpa [frameX, frameY] using (mem_filter.mp hl).2.1
  · apply le_trans ?_ (D.parameter_caps t₂ R hR).1
    apply sum_le_sum_of_subset_of_nonneg _ (fun l _ _ => D.label_nonneg l)
    intro l hl
    simpa [frameX, frameY] using (mem_filter.mp hl).2.2

end GroupedBlockLaw

namespace PairDirectionData

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ ε : ℝ}
    {D : GroupedBlockLaw r A s σ ρ κ} (P : PairDirectionData D ε)

noncomputable def pairMass (b : D.PairIndex) : ℝ := P.law (D.pairAt b).1 (D.pairAt b).2
noncomputable def thirdTable (l : Fin D.M) (b : D.PairIndex) : ℝ := P.tripleLabels l (D.pairAt b)
noncomputable def pairSlope (b : D.PairIndex) : ℝ := P.slope (D.pairAt b).1 (D.pairAt b).2
noncomputable def thirdScalar (l : Fin D.M) (b : D.PairIndex) : ℝ :=
  frameY P.vertical (D.g l) (D.e l) + P.pairSlope b * frameX P.vertical (D.g l) (D.e l)

theorem pairMass_total : ∑ b, P.pairMass b = 1 := by
  unfold pairMass
  rw [D.sum_pairAt (fun b => P.law b.1 b.2)]
  simpa only [Fintype.sum_prod_type] using P.total

theorem thirdTable_pair (b : D.PairIndex) : ∑ l, P.thirdTable l b = P.pairMass b :=
  P.tripleLabels_pair (D.pairAt b)

theorem thirdTable_total : ∑ l, ∑ b, P.thirdTable l b = 1 := by
  rw [sum_comm]
  simp_rw [P.thirdTable_pair]
  exact P.pairMass_total

/-- At any tested scale the original third population and the selected
full-pair population form a named-reference projection configuration. -/
noncomputable def thirdReference (hρ : 0 < ρ) {δ η : ℝ} (hδ : ρ ≤ δ)
    (hκ : ρ ^ (-κ) ≤ δ ^ (-η)) (hε : ρ ^ (-ε) ≤ δ ^ (-η)) :
    ReferenceData δ η s s where
  np := D.M
  nl := Fintype.card (Fin D.M × Fin D.M)
  π := P.thirdTable
  nonneg := fun l b => P.tripleLabels_nonneg l (D.pairAt b)
  total := P.thirdTable_total
  μ := D.ν
  ν := P.pairMass
  μ_nonneg := D.label_nonneg
  ν_nonneg := fun b => P.nonneg _ _
  μ_total := D.label_total
  ν_total := P.pairMass_total
  K := ρ ^ (-κ)
  K_pos := Real.rpow_pos_of_pos hρ _
  K_le := hκ
  pair := fun l b => P.tripleLabels_product hρ l (D.pairAt b)
  x := fun l => frameX P.vertical (D.g l) (D.e l)
  y := fun l => frameY P.vertical (D.g l) (D.e l)
  xy_le := by
    intro l
    have hg := (D.parameter_bound l).1
    have he := (D.parameter_bound l).2
    cases P.vertical <;> simp [frameX, frameY] <;> constructor <;> linarith
  a := fun b => -P.pairSlope b
  a_le := fun b => by simpa only [abs_neg, pairSlope] using P.slope_bound (D.pairAt b).1 (D.pairAt b).2
  point_frostman := by
    intro t₁ t₂ R hR hR1
    exact (D.frame_parameter_cap hρ P.vertical t₁ t₂ R (hδ.trans hR)).trans
      (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg ((hρ.le.trans hδ).trans hR) s))
  label_frostman := by
    intro t R hR hR1
    have heq : (∑ b ∈ univ.filter (fun b => |-P.pairSlope b - t| ≤ R), P.pairMass b) =
        ∑ k, ∑ l ∈ univ.filter (fun l => |P.slope k l - -t| ≤ R), P.law k l := by
      calc
        _ = ∑ b, if |-P.pairSlope b - t| ≤ R then P.pairMass b else 0 := by rw [sum_filter]
        _ = ∑ b : Fin D.M × Fin D.M,
            if |-P.slope b.1 b.2 - t| ≤ R then P.law b.1 b.2 else 0 :=
          D.sum_pairAt (fun b => if |-P.slope b.1 b.2 - t| ≤ R then P.law b.1 b.2 else 0)
        _ = _ := by
          rw [Fintype.sum_prod_type]
          apply sum_congr rfl
          intro k _
          rw [sum_filter]
          apply sum_congr rfl
          intro l _
          rw [show -P.slope k l - t = -(P.slope k l - -t) by ring, abs_neg]
    rw [heq]
    exact (P.absolute_cap (-t) R (hδ.trans hR) hR1).trans
      (mul_le_mul_of_nonneg_right hε (Real.rpow_nonneg ((hρ.le.trans hδ).trans hR) s))

end PairDirectionData
end Submission.Obl.br3_affine_block_law_closure_rules
