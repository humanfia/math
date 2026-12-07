import Submission.Obl.br3_affine_block_law_closure_rules.ThirdReference
import Submission.Obl.br3_affine_block_law_closure_rules.ScalarFrostman
import Submission.Obl.br3_affine_block_law_closure_rules.TiedInterface

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace PairDirectionData

variable {x q z s σ ρ ε : ℝ} {D : TiedBlockLaw x q z s σ ρ ε}
    (P : PairDirectionData D ε)

/-- A bounded-density scalar trim of the actual physical third-label
table. The cap is conditional on each entire retained first pair. -/
structure ScalarTrimData (γ : ℝ) (J : ℕ) where
  weight : Fin D.M → D.PairIndex → ℝ
  nonneg : ∀ l b, 0 ≤ weight l b
  bound : ∀ l b, weight l b ≤ 2
  total : ∑ l, ∑ b, P.thirdTable l b * weight l b = 1
  cap : ∀ b, 0 < ∑ l, P.thirdTable l b * weight l b → ∀ t R,
    ρ ≤ R → R ≤ 1 →
      ∑ l ∈ univ.filter (fun l => |P.thirdScalar l b - t| ≤ R),
        (P.thirdTable l b * weight l b) / (∑ l, P.thirdTable l b * weight l b) ≤
          (64 * ρ ^ (-(γ + s / J))) * R ^ s

/-- PROJ with dimensions `(s,s)` supplies the finite scalar trim at a
fixed finite depth mesh, without selecting an additional limit profile. -/
theorem scalar_trim_of_projection
    (H : Submission.Lib.BR3RateModel.ProjectionHypothesis)
    (hs : 0 < s) (hs1 : s ≤ 1) {γ : ℝ} (hγ : 0 < γ) (J : ℕ) (hJ : 0 < J) :
    ∃ η ρ₀ : ℝ, 0 < η ∧ 0 < ρ₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → ρ ^ ((1 : ℝ) / J) < min ρ₀ 1 →
      (J : ℝ) * ρ ^ (η / J) ≤ 1 / 4 → ∀ ε : ℝ, ε ≤ η / J →
      ∀ D : TiedBlockLaw x q z s σ ρ ε, ∀ P : PairDirectionData D ε,
        Nonempty (ScalarTrimData P γ J) := by
  obtain ⟨η, ρ₀, hη, hρ₀, htail⟩ := ReferenceData.projection_atom_tail H hs
    (by linarith : s ≤ 2) hs hs1 hγ
  refine ⟨η, ρ₀, hη, hρ₀, ?_⟩
  intro ρ hρ hρhalf hsmall hsum ε hε D P
  have hρ1 : ρ < 1 := hρhalf.trans_lt (by norm_num)
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  let U := fun j : ℕ => ρ ^ (s * ((j : ℝ) / J) - γ)
  let F := fun j b l => ⌊P.thirdScalar l b / dscale ρ J j⌋
  have hbad (j : ℕ) (hj : j ∈ Icc 1 J) :
      (∑ l, ∑ b, if U j * P.pairMass b <
        fiberIn (fun l => P.thirdTable l b) univ (F j b) (F j b l)
        then P.thirdTable l b else 0) ≤ ρ ^ (η / J) := by
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hjJ : j ≤ J := (mem_Icc.mp hj).2
    let d := (j : ℝ) / J
    let δ := dscale ρ J j
    have hd0 : 0 ≤ d := by dsimp [d]; positivity
    have hd1 : d ≤ 1 := (div_le_one hJr).mpr (by exact_mod_cast hjJ)
    have hdlo : (1 : ℝ) / J ≤ d := by dsimp [d]; gcongr; exact_mod_cast hj1
    have hδ : ρ ≤ δ := by
      simpa only [Real.rpow_one, δ, dscale, d] using Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hd1
    have hδsmall : δ < min ρ₀ 1 :=
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hdlo).trans_lt hsmall
    have hLoss : ρ ^ (-ε) ≤ δ ^ (-η) := by
      dsimp [δ, dscale]
      rw [← Real.rpow_mul hρ.le]
      apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
      have hh := mul_le_mul_of_nonneg_right hdlo hη.le
      dsimp [d] at hh
      rw [one_div_mul_eq_div] at hh
      nlinarith
    let T := P.thirdReference hρ hδ hLoss hLoss
    have hχ : min (1 : ℝ) (min s ((s + s) / 2)) = s := by
      rw [show (s + s) / 2 = s by ring, min_self, min_eq_right hs1]
    have htail' := htail δ (Real.rpow_pos_of_pos hρ _) hδsmall T
    rw [hχ] at htail'
    have hthreshold : δ ^ (s - γ) ≤ U j := by
      dsimp [δ, dscale]
      rw [← Real.rpow_mul hρ.le]
      apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
      dsimp [U, d] at *
      nlinarith
    have hmass : (∑ l, ∑ b, if U j * P.pairMass b <
        fiberIn (fun l => P.thirdTable l b) univ (F j b) (F j b l)
        then P.thirdTable l b else 0) ≤ T.heavyProjectionMass (s - γ) := by
      apply sum_le_sum
      intro l _
      apply sum_le_sum
      intro b _
      by_cases hbad : U j * P.pairMass b <
          fiberIn (fun l => P.thirdTable l b) univ (F j b) (F j b l)
      · have hbad' : T.HeavyProjectionAtom (s - γ) l b := by
          have hh := (mul_le_mul_of_nonneg_right hthreshold (P.nonneg _ _)).trans_lt hbad
          have hcol : labelMarginal T.π b = P.pairMass b := P.thirdTable_pair b
          have hmass : T.projectionBinMass l b =
              fiberIn (fun l => P.thirdTable l b) univ (F j b) (F j b l) := by
            unfold ReferenceData.projectionBinMass fiberMass fiberIn
            change (∑ a ∈ univ.filter (fun a : Fin D.M =>
              ⌊(frameY P.vertical (D.g a) (D.e a) -
                (-P.pairSlope b) * frameX P.vertical (D.g a) (D.e a)) / δ⌋ =
              ⌊(frameY P.vertical (D.g l) (D.e l) -
                (-P.pairSlope b) * frameX P.vertical (D.g l) (D.e l)) / δ⌋), P.thirdTable a b) = _
            apply sum_congr ?_ (fun _ _ => rfl)
            ext a
            simp only [mem_filter, mem_univ, true_and]
            simp only [F, thirdScalar, δ, neg_mul, sub_neg_eq_add,
              mem_filter, mem_univ, true_and]
          unfold ReferenceData.HeavyProjectionAtom
          rw [hcol, hmass]
          exact hh
        simp only [if_pos hbad, ReferenceData.heavyProjectionGraph, if_pos hbad']
        exact le_rfl
      · simp only [if_neg hbad]
        exact T.heavyProjectionGraph_nonneg _ _ _
    apply (hmass.trans htail'.le).trans
    dsimp [δ, dscale]
    rw [← Real.rpow_mul hρ.le]
    apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
    have hh := mul_le_mul_of_nonneg_right hdlo hη.le
    dsimp [d] at hh
    convert hh using 1 <;> ring
  have hbadtotal : (∑ j ∈ Icc 1 J, ∑ l, ∑ b,
      if U j * P.pairMass b < fiberIn (fun l => P.thirdTable l b) univ (F j b) (F j b l)
      then P.thirdTable l b else 0) ≤ 1 / 4 := by
    apply (sum_le_sum (fun j hj => hbad j hj)).trans
    simpa only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, Nat.sub_zero] using hsum
  obtain ⟨f, hf, hf1, hfcap, hffloor⟩ := exists_scalar_trim P.thirdTable
    (fun l b => P.tripleLabels_nonneg l (D.pairAt b)) P.thirdTable_total P.pairMass
    (fun b => P.nonneg _ _) P.pairMass_total (Icc 1 J) F U hbadtotal
  refine ⟨{ weight := f
            nonneg := fun l b => (hf l b).1
            bound := fun l b => (hf l b).2
            total := hf1
            cap := ?_ }⟩
  intro b hb t R hR hR1
  exact scalar_frostman_of_trim hρ hρ1 hs.le hγ.le J hJ (fun l => P.thirdTable l b)
    (fun l => P.thirdTable l b * f l b) (fun l => P.tripleLabels_nonneg l (D.pairAt b))
    (fun l => mul_nonneg (P.tripleLabels_nonneg l (D.pairAt b)) (hf l b).1)
    (fun l => by
      have hh := mul_le_mul_of_nonneg_left (hf l b).2 (P.tripleLabels_nonneg l (D.pairAt b))
      simpa only [mul_comm, thirdTable] using hh)
    (fun l => P.thirdScalar l b) (P.nonneg _ _) hb (hffloor b hb)
    (fun j hj hjJ l hl => hfcap j (mem_Icc.mpr ⟨hj, hjJ⟩) l b hl) t R hR hR1

end PairDirectionData
end Submission.Obl.br3_affine_block_law_closure_rules
