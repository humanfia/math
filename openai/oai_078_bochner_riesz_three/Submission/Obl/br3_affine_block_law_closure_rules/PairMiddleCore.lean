import Submission.Obl.br3_affine_block_law_closure_rules.FixedPair
import Submission.Obl.br3_affine_block_law_closure_rules.RefinedPairBins
import Submission.Obl.br3_affine_block_law_closure_rules.MiddleFloor

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace PairDirectionData

variable {x q z s σ ρ ε : ℝ} {D : TiedBlockLaw x q z s σ ρ ε}
    {P : PairDirectionData D ε} {γ : ℝ} {J : ℕ}
    (R : FixedPairData P γ J)

theorem FixedPairData.middle_core (hρ : 0 < ρ) :
    ∃ f : Fin D.N → ℝ, (∀ a, 0 ≤ f a ∧ f a ≤ 2) ∧
      (∑ a, (∑ l, R.law a l) * f a = 1) ∧
      ∀ i : Fin 2, TripleBound (fun a => (∑ l, R.law a l) * f a)
        (fun a => D.groupBins (P.pairLabel R.b i) a 0) (P.refinedMiddle R.b i)
        (fun a => D.groupBins (P.pairLabel R.b i) a 2)
        (fiberIn (D.frameLaw (P.pairLabel R.b i)) univ (fun a => D.groupBins (P.pairLabel R.b i) a 0))
        (fiberIn (fun a => (∑ l, R.law a l) * f a) univ (P.refinedMiddle R.b i))
        (fiberIn (D.frameLaw (P.pairLabel R.b i)) univ (fun a => D.groupBins (P.pairLabel R.b i) a 2))
        (512 * P.K * ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-ε)) := by
  classical
  let m := fun a => ∑ l, R.law a l
  have hm (a : Fin D.N) : 0 ≤ m a := sum_nonneg (fun l _ => R.nonneg a l)
  let μ := fun i => D.frameLaw (P.pairLabel R.b i)
  have hμ (i : Fin 2) (a : Fin D.N) : 0 ≤ μ i a := D.frameLaw_nonneg _ a
  have hμ1 (i : Fin 2) : ∑ a, μ i a = 1 := by
    fin_cases i
    · simpa [μ, pairLabel] using D.frameLaw_total _ R.label₀_pos
    · simpa [μ, pairLabel] using D.frameLaw_total _ R.label₁_pos
  let G := P.refinedMiddle R.b
  let w := fun i => fiberIn (μ i) univ (fun a => D.groupBins (P.pairLabel R.b i) a 0)
  let u := fun i => fiberIn (μ i) univ (fun a => D.groupBins (P.pairLabel R.b i) a 2)
  let v := fun i => refinedMiddleReference (μ i)
    (fun a => D.groupBins (P.pairLabel R.b i) a 1) (G i) 8
  let C := 8 * P.K * ρ ^ (-ε) * ρ ^ (-ε)
  have hC : 0 ≤ C := by have hh := P.K_pos; dsimp [C]; positivity
  have hdom (i : Fin 2) (a : Fin D.N) : m a ≤ C * μ i a := by
    fin_cases i
    · simpa [μ, pairLabel] using R.point₀ a
    · simpa [μ, pairLabel] using R.point₁ a
  have hprod (i : Fin 2) : TripleBound m
      (fun a => D.groupBins (P.pairLabel R.b i) a 0) (G i)
      (fun a => D.groupBins (P.pairLabel R.b i) a 2) (w i) (v i) (u i)
      (C * ρ ^ (-ε) * 8) := by
    have hk : 0 < D.ν (P.pairLabel R.b i) := by
      fin_cases i
      · simpa [pairLabel] using R.label₀_pos
      · simpa [pairLabel] using R.label₁_pos
    exact refined_middle_product (μ i) m (hμ i) (D.groupBins (P.pairLabel R.b i)) (G i)
      hC (by norm_num) (hdom i) (D.frame_group_product hρ _ hk)
  obtain ⟨f, hf, hf1, hfprod⟩ := exists_middle_floor_weight m hm R.total
    (fun i a => D.groupBins (P.pairLabel R.b i) a 0) G
    (fun i a => D.groupBins (P.pairLabel R.b i) a 2) w v u
    (fun i c => fiberIn_nonneg (hμ i) _ _ c)
    (fun i e => refinedMiddleReference_nonneg (μ i) (hμ i) _ _ (by norm_num) e)
    (fun i c => fiberIn_nonneg (hμ i) _ _ c)
    (fun i T => smoothed_reference_subprob (μ i) (hμ i) (hμ1 i)
      (fun a => D.groupBins (P.pairLabel R.b i) a 1) (G i)
      (by norm_num : (0 : ℝ) < 8) (P.refinedMiddle_card hρ R.pair_pos i) T)
    (fun _ => C * ρ ^ (-ε) * 8) (fun _ => by positivity) hprod
  refine ⟨f, hf, hf1, ?_⟩
  intro i c e z
  have hh := hfprod i c e z
  convert hh using 1 <;> dsimp [C] <;> ring

end PairDirectionData
end Submission.Obl.br3_affine_block_law_closure_rules
