import Submission.P2M.Context_3ebd36bdc3974cf3a525fca8dcfe9407
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_analytic_derivative
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic
                                                                           
                                                
                     

open Geometry.Equichordal Metric Set Topology Filter

theorem _root_.P2M_Sol_0f747be3dc94439e9834b2cd0da23772.solution (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let L := (1 + μ) / (2 * μ ^ 2)
    0 < μ ∧ μ < 1 ∧ 0 < L ∧ L * μ ^ 2 < 1 ∧
    ∃ r : ℝ, 0 < r ∧ ball ((-1 / 2 : ℂ), (0 : ℂ)) r ⊆ fanPredecessorDomain (b : ℂ) ∧
      ∀ p ∈ ball ((-1 / 2 : ℂ), (0 : ℂ)) r,
      ∀ q ∈ ball ((-1 / 2 : ℂ), (0 : ℂ)) r,
        ‖fanPredecessor (b : ℂ) false p - fanPredecessor (b : ℂ) false q‖ ≤
          L * ‖p - q‖ := by
  let μ : ℝ := (1 - 2 * b) / (1 + 2 * b)
  let L : ℝ := (1 + μ) / (2 * μ ^ 2)
  change 0 < μ ∧ μ < 1 ∧ 0 < L ∧ L * μ ^ 2 < 1 ∧ _
  have hden : 0 < 1 + 2 * b := by linarith
  have hμ : 0 < μ := div_pos (by linarith) hden
  have hμ1 : μ < 1 := (div_lt_one hden).2 (by linarith)
  have hL : 0 < L := div_pos (by linarith) (mul_pos (by norm_num) (sq_pos_of_pos hμ))
  have hLμ : L * μ ^ 2 = (1 + μ) / 2 := by dsimp [L]; field_simp
  have hLbig : μ⁻¹ < L := by
    apply (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hμ))).2
    have heq : μ⁻¹ * (2 * μ ^ 2) = 2 * μ := by field_simp <;> ring
    rw [heq]
    linarith
  have hx : (-1 / 2 : ℂ) + (b : ℂ) ≠ 0 := by
    have h : (-1 / 2 : ℝ) + b ≠ 0 := by linarith
    exact_mod_cast h
  obtain ⟨hopen, han, haxis⟩ := fanPredecessor_analytic_derivative (b : ℂ) false
  obtain ⟨hdom, _, hder⟩ := haxis (-1 / 2) hx
  have hratio : fanSlopeTransfer (b : ℂ) (-1 / 2) = ((μ⁻¹ : ℝ) : ℂ) := by
    have hreal : ((-1 / 2 : ℝ) - b) / ((-1 / 2 : ℝ) + b) = μ⁻¹ := by
      dsimp [μ]
      rw [inv_div]
      apply (div_eq_div_iff (by linarith) (by linarith)).2
      ring
    unfold fanSlopeTransfer
    exact_mod_cast hreal
  have hnorm : ‖fanPredecessorDerivative (b : ℂ) (-1 / 2)‖ ≤ μ⁻¹ := by
    apply (fanPredecessorDerivative (b : ℂ) (-1 / 2)).opNorm_le_bound (inv_nonneg.mpr hμ.le)
    intro p
    change max ‖-p.1‖ ‖fanSlopeTransfer (b : ℂ) (-1 / 2) * p.2‖ ≤ μ⁻¹ * ‖p‖
    rw [norm_neg, hratio, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hμ)]
    apply max_le
    · calc
        ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
        _ ≤ μ⁻¹ * ‖p‖ := by
          simpa using mul_le_mul_of_nonneg_right
            ((one_le_inv₀ hμ).2 hμ1.le) (norm_nonneg p)
    · exact mul_le_mul_of_nonneg_left (norm_snd_le p) (inv_nonneg.mpr hμ.le)
  have hstrict := (han _ hdom).hasStrictFDerivAt
  rw [hder.fderiv] at hstrict
  let C : NNReal := ⟨L, hL.le⟩
  obtain ⟨U, hU, hlip⟩ := hstrict.exists_lipschitzOnWith_of_nnnorm_lt C
    (show ‖fanPredecessorDerivative (b : ℂ) (-1 / 2)‖ < L from hnorm.trans_lt hLbig)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hopen.mem_nhds hdom))
  refine ⟨hμ, hμ1, hL, by rw [hLμ]; linarith, r, hr,
    fun p hp => (hball hp).2, ?_⟩
  intro p hp q hq
  exact (lipschitzOnWith_iff_norm_sub_le.1 hlip) (hball hp).1 (hball hq).1

