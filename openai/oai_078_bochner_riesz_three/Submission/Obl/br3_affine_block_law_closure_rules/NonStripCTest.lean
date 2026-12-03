import Submission.Obl.br3_affine_block_law_closure_rules.EndpointGeometry
import Submission.Obl.br3_affine_block_law_closure_rules.ThreeGroupSlice
import Submission.Obl.br3_affine_block_law_closure_rules.ReferenceResampling
import Submission.Obl.br3_affine_block_law_closure_rules.OneSidedCore
import Submission.Obl.br3_affine_block_law_closure_rules.ReferenceProjection

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace PairDirectionData

variable {x q z s σ ρ κ ε : ℝ} {D : TiedBlockLaw x q z s σ ρ κ}
    (P : PairDirectionData D ε)

/-- The finite no-strip middle-plane test. All source and slope reference
populations are normalized before the full-precision slice is selected. -/
theorem middle_test (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) (hq2 : q ≤ 2)
    (hsep1 : ρ ^ ε ≤ 1) {δ ξ : ℝ} (hδ : ρ ≤ δ)
    (herror : 6 * ρ / ρ ^ ε ≤ δ)
    (hpairLoss : (4 * (P.K * ρ ^ (-κ))) * ρ ^ (-κ) ≤ δ ^ (-ξ))
    (hpointLoss : 4 * ρ ^ (-κ) ≤ δ ^ (-ξ))
    (hlabelLoss : 2 * ρ ^ (-ε) ≤ δ ^ (-ξ))
    (hcountLoss : ρ ^ (-κ) * ρ ^ (-z) ≤ δ ^ (-z - ξ)) :
    Nonempty (ReferenceTest δ ξ q s z) := by
  classical
  obtain ⟨k, hQ, hk, hret⟩ := P.exists_heavy_pin
  let μ := D.frameLaw k
  have hμ : ∀ a, 0 ≤ μ a := D.frameLaw_nonneg k
  have hμ1 : ∑ a, μ a = 1 := D.frameLaw_total k hk
  let K := P.K * ρ ^ (-κ)
  have hK : 0 < K := mul_pos P.K_pos (Real.rpow_pos_of_pos hρ _)
  obtain ⟨p, hp, hp1, hpdom, hpsupp, hppair⟩ := exists_column_core
    (P.pinGraph k) (P.pinGraph_nonneg k) (P.pinGraph_total k hQ)
    μ hμ D.ν D.label_nonneg D.label_total hK.le (P.pinGraph_product hρ k hk hret)
  let ν := fun l => ∑ a, p a l
  have hν (l : Fin D.M) : 0 ≤ ν l := sum_nonneg (fun a _ => hp a l)
  have hν1 : ∑ l, ν l = 1 := by rw [show (∑ l, ν l) = ∑ l, ∑ a, p a l from rfl, sum_comm, hp1]
  have hνdom (l : Fin D.M) : ν l ≤ 2 * P.pinLaw k l := by
    calc
      _ ≤ ∑ a, 2 * P.pinGraph k a l := sum_le_sum (fun a _ => hpdom a l)
      _ = _ := by rw [← mul_sum, P.pinGraph_label]
  have hνcap (t R : ℝ) (hR : δ ≤ R) (hR1 : R ≤ 1) :
      ∑ l ∈ univ.filter (fun l => |P.slope k l - t| ≤ R), ν l ≤ δ ^ (-ξ) * R ^ s := by
    calc
      _ ≤ ∑ l ∈ univ.filter (fun l => |P.slope k l - t| ≤ R), 2 * P.pinLaw k l :=
        sum_le_sum (fun l _ => hνdom l)
      _ = 2 * ∑ l ∈ univ.filter (fun l => |P.slope k l - t| ≤ R), P.pinLaw k l := by rw [mul_sum]
      _ ≤ 2 * (ρ ^ (-ε) * R ^ s) := mul_le_mul_of_nonneg_left
        (P.pinLaw_cap hρ k hQ hret t R (hδ.trans hR) hR1) (by norm_num)
      _ ≤ δ ^ (-ξ) * R ^ s := by
        convert mul_le_mul_of_nonneg_right hlabelLoss
          (Real.rpow_nonneg ((hρ.le.trans hδ).trans hR) s) using 1 <;> ring
  obtain ⟨a₀, ha₀, q', hq', hq'1, hq'supp, hq'cell⟩ := exists_three_group_slice
    μ hμ hμ1 (D.groupBins k) (by positivity : 0 ≤ 4 * K)
    (Real.rpow_nonneg hρ.le (-κ)) (D.frame_group_product hρ k hk)
    p hp hp1 ν hν hppair
  let π := ReferenceResampling.law μ (fun a => D.groupBins k a 1) q' (fun a => D.groupBins k a 1)
  have href (a : Fin D.N) (l : Fin D.M) (ha : 0 < q' a l) :
      0 < fiberIn μ univ (fun a => D.groupBins k a 1) (D.groupBins k a 1) := by
    have hpa := (hq'supp a l ha).1
    have haπ := (P.pinGraph_support (hpsupp a l hpa)).1
    have hma : 0 < μ a := div_pos haπ hk
    exact hma.trans_le (single_le_sum (fun b _ => hμ b)
      (mem_filter.mpr ⟨mem_univ a, rfl⟩))
  have hπ (a : Fin D.N) (l : Fin D.M) : 0 ≤ π a l :=
    ReferenceResampling.nonneg _ _ _ _ hμ hq' a l
  have hπ1 : ∑ a, ∑ l, π a l = 1 := ReferenceResampling.total _ _ _ _ hq' hq'1 href
  have hπpair (a : Fin D.N) (l : Fin D.M) :
      π a l ≤ ((4 * K) * ρ ^ (-κ)) * μ a * ν l :=
    ReferenceResampling.product_bound _ _ _ _ hμ (by positivity) ν hν hq'cell a l
  have hwitness (b : Fin D.N) (l : Fin D.M) (hb : 0 < π b l) :
      ∃ a, 0 < D.π a l ∧ 0 < P.law k l ∧
        D.groupBins k a 0 = D.groupBins k a₀ 0 ∧
        D.groupBins k a 2 = D.groupBins k a₀ 2 ∧
        D.groupBins k a 1 = D.groupBins k b 1 := by
    obtain ⟨a, ha, heq⟩ := ReferenceResampling.positive_witness _ _ _ _ hq' hb
    obtain ⟨hpa, h₀, h₂⟩ := hq'supp a l ha
    obtain ⟨_, hal, hkl⟩ := P.pinGraph_support (hpsupp a l hpa)
    exact ⟨a, hal, hkl, h₀, h₂, heq⟩
  refine ⟨{
    np := D.N, nl := D.M, π := π, nonneg := hπ, total := hπ1
    μ := μ, ν := ν, μ_nonneg := hμ, ν_nonneg := hν, μ_total := hμ1, ν_total := hν1
    K := (4 * K) * ρ ^ (-κ), K_pos := by positivity, K_le := hpairLoss
    pair := hπpair, x := D.middleX P.vertical k, y := D.middleY P.vertical k
    xy_le := D.middle_bound hρ hρhalf P.vertical k
    a := P.slope k, a_le := P.slope_bound k
    point_frostman := ?_, label_frostman := hνcap
    M := ⌊ρ ^ (-κ) * ρ ^ (-z)⌋₊, M_le := ?_, cover := ?_ }⟩
  · intro t₁ t₂ R hR hR1
    exact (D.middle_cap hρ hq2 P.vertical k hk t₁ t₂ R (hδ.trans hR)).trans
      (mul_le_mul_of_nonneg_right hpointLoss
        (Real.rpow_nonneg ((hρ.le.trans hδ).trans hR) q))
  · exact (Nat.floor_le (mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hρ.le _))).trans hcountLoss
  · intro l
    obtain ⟨T, hT, hcover⟩ := P.middle_cover hρ (hρhalf.trans (by norm_num)) hsep1 k a₀ π hwitness l
    exact ⟨T, hT, fun b hb => by
      obtain ⟨c, hc, hbc⟩ := hcover b hb
      exact ⟨c, hc, hbc.trans herror⟩⟩

end PairDirectionData
end Submission.Obl.br3_affine_block_law_closure_rules
