import Submission.Obl.br3_affine_block_law_closure_rules.ReferenceProjection
import Submission.Obl.br3_affine_block_law_closure_rules.MiddleSelect
import Submission.Obl.br3_affine_block_law_closure_rules.BinProduct

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3RateModel

namespace ReferenceData

variable {ρ κ d s : ℝ} (D : ReferenceData ρ κ d s)

noncomputable def projectionBin (P : Fin D.np) (θ : Fin D.nl) : ℤ :=
  ⌊(D.y P - D.a θ * D.x P) / ρ⌋

noncomputable def projectionBinMass (P : Fin D.np) (θ : Fin D.nl) : ℝ :=
  fiberMass (fun Q => D.π Q θ) (fun Q => D.projectionBin Q θ) (D.projectionBin P θ)

def HeavyProjectionAtom (e : ℝ) (P : Fin D.np) (θ : Fin D.nl) : Prop :=
  ρ ^ e * labelMarginal D.π θ < D.projectionBinMass P θ

noncomputable def heavyProjectionGraph (e : ℝ) (P : Fin D.np) (θ : Fin D.nl) : ℝ := by
  classical
  exact if D.HeavyProjectionAtom e P θ then D.π P θ else 0

noncomputable def heavyProjectionMass (e : ℝ) : ℝ :=
  ∑ P, ∑ θ, D.heavyProjectionGraph e P θ

theorem heavyProjectionGraph_nonneg (e : ℝ) (P : Fin D.np) (θ : Fin D.nl) :
    0 ≤ D.heavyProjectionGraph e P θ := by
  unfold heavyProjectionGraph
  split_ifs
  · exact D.nonneg P θ
  · exact le_rfl

theorem heavyProjectionGraph_le (e : ℝ) (P : Fin D.np) (θ : Fin D.nl) :
    D.heavyProjectionGraph e P θ ≤ D.π P θ := by
  unfold heavyProjectionGraph
  split_ifs
  · exact le_rfl
  · exact D.nonneg P θ

/-- A polynomially large mass in heavy conditional projection atoms
would itself be a projection test with too few image cells. -/
noncomputable def heavyProjectionTest (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 ≤ κ) (e : ℝ)
    (hmass : ρ ^ κ ≤ D.heavyProjectionMass e) : ReferenceTest ρ (2 * κ) d s e := by
  classical
  let m := D.heavyProjectionMass e
  have hm : 0 < m := (Real.rpow_pos_of_pos hρ κ).trans_le hmass
  let q := fun P θ => D.heavyProjectionGraph e P θ / m
  have hq (P : Fin D.np) (θ : Fin D.nl) : 0 ≤ q P θ :=
    div_nonneg (D.heavyProjectionGraph_nonneg e P θ) hm.le
  have hq1 : ∑ P, ∑ θ, q P θ = 1 := by
    simp only [q, ← sum_div]
    exact div_self hm.ne'
  have hsupp (P : Fin D.np) (θ : Fin D.nl) (hP : 0 < q P θ) :
      0 < D.π P θ ∧ D.HeavyProjectionAtom e P θ := by
    have hf : D.HeavyProjectionAtom e P θ := by
      by_contra hf
      simp only [q, heavyProjectionGraph, ite_eq_right hf, zero_div, lt_self_iff_false] at hP
    have hπ : 0 < D.π P θ := by
      change 0 < D.heavyProjectionGraph e P θ / m at hP
      rw [heavyProjectionGraph, ite_eq_left hf] at hP
      simpa only [zero_mul] using (lt_div_iff₀ hm).mp hP
    exact ⟨hπ, hf⟩
  have hmono : ρ ^ (-κ) ≤ ρ ^ (-(2 * κ)) :=
    rpow_neg_le_rpow_neg hρ hρ1 (by linarith)
  have hK : D.K / m ≤ ρ ^ (-(2 * κ)) := by
    calc
      _ ≤ ρ ^ (-κ) / m := div_le_div_of_nonneg_right D.K_le hm.le
      _ ≤ ρ ^ (-κ) / ρ ^ κ := div_le_div_of_nonneg_left (Real.rpow_nonneg hρ.le _)
        (Real.rpow_pos_of_pos hρ _) hmass
      _ = _ := by rw [← Real.rpow_sub hρ]; congr 1; ring
  have hM (θ : Fin D.nl) :
      (((univ.filter (fun P => 0 < q P θ)).image (fun P => D.projectionBin P θ)).card : ℝ) ≤
        ρ ^ (-e) := by
    let T := univ.filter (fun P => 0 < q P θ)
    by_cases hT : T.Nonempty
    · obtain ⟨P, hP⟩ := hT
      have hπ := (hsupp P θ (mem_filter.mp hP).2).1
      have hcol : 0 < labelMarginal D.π θ := hπ.trans_le
        (single_le_sum (fun Q _ => D.nonneg Q θ) (mem_univ P))
      have hc := card_image_mul_le_of_heavy (fun Q => D.nonneg Q θ)
        (fun Q => D.projectionBin Q θ) T (ρ ^ e * labelMarginal D.π θ)
        (fun Q hQ => (hsupp Q θ (mem_filter.mp hQ).2).2.le)
      have hc' : (((T.image (fun P => D.projectionBin P θ)).card : ℝ) * ρ ^ e) ≤ 1 := by
        apply (mul_le_mul_iff_left₀ hcol).mp
        simpa only [mul_assoc, one_mul, labelMarginal] using hc
      have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hρ e)).mpr hc'
      simpa only [one_div, Real.rpow_neg hρ.le] using hh
    · have hz : T = ∅ := not_nonempty_iff_eq_empty.mp hT
      change ((T.image _).card : ℝ) ≤ _
      rw [hz, image_empty, card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg hρ.le _
  refine {
    np := D.np, nl := D.nl, π := q, nonneg := hq, total := hq1
    μ := D.μ, ν := D.ν, μ_nonneg := D.μ_nonneg, ν_nonneg := D.ν_nonneg
    μ_total := D.μ_total, ν_total := D.ν_total
    K := D.K / m, K_pos := div_pos D.K_pos hm, K_le := hK
    pair := ?_, x := D.x, y := D.y, xy_le := D.xy_le, a := D.a, a_le := D.a_le
    point_frostman := ?_, label_frostman := ?_
    M := ⌊ρ ^ (-e)⌋₊, M_le := ?_, cover := ?_ }
  · intro P θ
    calc
      _ ≤ D.π P θ / m := div_le_div_of_nonneg_right (D.heavyProjectionGraph_le e P θ) hm.le
      _ ≤ (D.K * D.μ P * D.ν θ) / m := div_le_div_of_nonneg_right (D.pair P θ) hm.le
      _ = _ := by ring
  · intro z₀ z₁ r hr hr1
    exact (D.point_frostman z₀ z₁ r hr hr1).trans (mul_le_mul_of_nonneg_right hmono
      (Real.rpow_nonneg (hρ.le.trans hr) _))
  · intro z r hr hr1
    exact (D.label_frostman z r hr hr1).trans (mul_le_mul_of_nonneg_right hmono
      (Real.rpow_nonneg (hρ.le.trans hr) _))
  · exact (Nat.floor_le (Real.rpow_nonneg hρ.le _)).trans
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
  · intro θ
    let T := (univ.filter (fun P => 0 < q P θ)).image (fun P => D.projectionBin P θ)
    refine ⟨T.image (fun b : ℤ => (b : ℝ) * ρ), card_image_le.trans (Nat.le_floor (hM θ)), ?_⟩
    intro P hP
    refine ⟨(D.projectionBin P θ : ℝ) * ρ,
      mem_image_of_mem _ (mem_image.mpr ⟨P, mem_filter.mpr ⟨mem_univ P, hP⟩, rfl⟩), ?_⟩
    exact abs_sub_bin_le hρ (D.y P - D.a θ * D.x P)

/-- Weighted PROJ suppresses heavy conditional projection atoms at a
polynomial rate. This supplies scalar slope trims without a new profile. -/
theorem projection_atom_tail (H : ProjectionHypothesis) {d s ε : ℝ}
    (hd : 0 < d) (hd2 : d ≤ 2) (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) :
    ∃ κ ρ₀ : ℝ, 0 < κ ∧ 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ D : ReferenceData ρ κ d s,
        D.heavyProjectionMass (min 1 (min d ((d + s) / 2)) - ε) < ρ ^ κ := by
  obtain ⟨η, ρ₀, hη, hρ₀, HP⟩ := ReferenceTest.cell_lower H hd hd2 hs hs1 (half_pos hε)
  refine ⟨η / 4, ρ₀, by positivity, hρ₀, ?_⟩
  intro ρ hρ hρlt D
  by_contra! hmass
  let e := min 1 (min d ((d + s) / 2)) - ε
  let T := D.heavyProjectionTest hρ (hρlt.trans_le (min_le_right _ _)) (by positivity) e hmass
  have hlo := HP ρ hρ (hρlt.trans_le (min_le_left _ _)) (2 * (η / 4)) e (by linarith) T
  have hup : (T.M : ℝ) ≤ ρ ^ (-e) := Nat.floor_le (Real.rpow_nonneg hρ.le _)
  have hh := exponent_of_cell_bounds (t := e) (κ := 0) hρ
    (hρlt.trans_le (min_le_right _ _)) hlo (by simpa using hup)
  dsimp [e] at hh
  linarith

end ReferenceData

end Submission.Obl.br3_affine_block_law_closure_rules
