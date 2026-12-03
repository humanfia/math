import Submission.Obl.br3_ren_wang.WeightedChart.DyadicTubeClock
import Submission.Obl.br3_ren_wang.WeightedChart.InheritedProfileCost

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Supercritical

/-- The finite cut minimum is independent of which genuine incidence
branches supplied the ordinary window cost. -/
noncomputable def windowCutInf (C : ℕ → ℕ → ℕ → ℕ → ℝ) (a k : ℕ) : ℝ :=
  (originalWindowCuts a k).inf' (originalWindowCuts_nonempty a k)
    (fun q => C a (a + k) q.1 q.2)

/-- Replacing the native clock by its actual original integer parents
costs at most one original block and the reserved terminal blocks.
The point profile itself incurs no rounding error. -/
theorem integer_clock_cost_lower {N J d t U V : ℕ} (hN : 0 < N)
    {E κ : ℝ} (hend : (N : ℝ) * d ≤ (J : ℝ) * t + E) :
    (N : ℝ) * (κ * (((J * V / N : ℕ) : ℝ) - (J * U / N : ℕ)) +
        ((d : ℝ) - (J * V / N : ℕ))) - ((|κ| + 1) * N + E) ≤
      (J : ℝ) * (κ * ((V : ℝ) - U) + ((t : ℝ) - V)) := by
  have hround (j : ℕ) :
      0 ≤ (J : ℝ) * j - (N : ℝ) * (J * j / N : ℕ) ∧
        (J : ℝ) * j - (N : ℝ) * (J * j / N : ℕ) ≤ N := by
    have hlo : N * (J * j / N) ≤ J * j := by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self (J * j) N
    have hhi : J * j < N * (J * j / N) + N := by
      have hm := Nat.mod_lt (J * j) hN
      have hd := Nat.mod_add_div (J * j) N
      omega
    constructor
    · have hh : (N : ℝ) * (J * j / N : ℕ) ≤ (J : ℝ) * j := by exact_mod_cast hlo
      linarith only [hh]
    · have hh : (J : ℝ) * j < (N : ℝ) * (J * j / N : ℕ) + N := by exact_mod_cast hhi
      linarith only [hh]
  obtain ⟨hu0, huN⟩ := hround U
  obtain ⟨hv0, hvN⟩ := hround V
  have habs : |((J : ℝ) * V - (N : ℝ) * (J * V / N : ℕ)) -
      ((J : ℝ) * U - (N : ℝ) * (J * U / N : ℕ))| ≤ N := by
    rw [abs_le]
    constructor <;> linarith only [hu0, huN, hv0, hvN]
  have hmul := mul_le_mul_of_nonneg_left habs (abs_nonneg κ)
  rw [← abs_mul] at hmul
  have hlow := (neg_abs_le (κ * (((J : ℝ) * V - (N : ℝ) * (J * V / N : ℕ)) -
    ((J : ℝ) * U - (N : ℝ) * (J * U / N : ℕ)))))
  nlinarith only [hmul, hlow, hend, hvN]

/-- A lower bound for all eight ORIGINAL cuts survives the native
finite infimum. The head and coarse costs can use any actual incidence
branches. Only the fine clock has been rounded, with its displayed loss. -/
theorem clocked_cut_infimum_lower {N J a k M t : ℕ} (hN : 0 < N)
    (hfit : a + k ≤ M)
    (hmesh : tubeClockScale N a k M ≤ mesh J t)
    (F : ℕ → ℝ) (CO CC : ℕ → ℕ → ℕ → ℕ → ℝ)
    {E κ G : ℝ} (hend : (N : ℝ) * (M - (a + k) : ℕ) ≤ (J : ℝ) * t + E)
    (hgain : ∀ oP oQ u v p q r z : ℕ,
      oP ≤ oQ → oQ ≤ a → u ≤ v → a + v + k ≤ M →
      a + u ≤ p → p ≤ q → q ≤ a + u + k →
      a + v ≤ r → r ≤ z → z ≤ a + v + k →
      G ≤ CO 0 a oP oQ +
        ((F (a + u) - F a + CC (a + u) (a + u + k) p q) +
          (F (a + v) - F a + CC (a + v) (a + v + k) r z)) / 2 +
        ((N : ℝ) * Real.log 2) *
          (κ * ((v : ℝ) - u) + ((M - (a + k) : ℕ) : ℝ) - v)) :
    G - (((|κ| + 1) * N + E) * Real.log 2) ≤
      windowCutInf CO 0 a +
        inheritedWindowProfile J
          (fun j => F (chartParentLevel N a k M J j) - F a +
            windowCutInf CC (chartParentLevel N a k M J j) k) κ 0 t := by
  classical
  obtain ⟨o, ho, hOval⟩ := exists_mem_eq_inf' (originalWindowCuts_nonempty 0 a)
    (fun q : ℕ × ℕ => CO 0 (0 + a) q.1 q.2)
  obtain ⟨hoProd, hoPQ⟩ := mem_filter.mp ho
  have hoQ := (mem_Icc.mp (mem_product.mp hoProd).2).2
  simp only [zero_add] at hoQ hOval
  let H := fun j => F (chartParentLevel N a k M J j) - F a +
    windowCutInf CC (chartParentLevel N a k M J j) k
  obtain ⟨w, hw, hWval⟩ := exists_mem_eq_inf' (originalWindowCuts_nonempty 0 t)
    (fun q : ℕ × ℕ => inheritedWindowCost J H κ (0 + t) q.1 q.2)
  obtain ⟨hwProd, hUV⟩ := mem_filter.mp hw
  have hVt := (mem_Icc.mp (mem_product.mp hwProd).2).2
  simp only [zero_add] at hVt hWval
  have hUt : w.1 ≤ t := hUV.trans hVt
  have hparU := (tubeClockScale_parent hN hfit
    (hmesh.trans (Submission.Obl.br3_rw_multiscale_of_expansion.mesh_mono J hUt))).1
  have hparV := (tubeClockScale_parent hN hfit
    (hmesh.trans (Submission.Obl.br3_rw_multiscale_of_expansion.mesh_mono J hVt))).1
  let u := J * w.1 / N
  let v := J * w.2 / N
  have huv : u ≤ v := Nat.div_le_div_right (Nat.mul_le_mul_left J hUV)
  have hvM : a + v + k ≤ M := by
    have hh := (chartParentLevel_bounds N a k M J w.2 hfit).2.1
    simpa only [hparV, v] using hh
  obtain ⟨pq, hpq, hPQval⟩ := exists_mem_eq_inf' (originalWindowCuts_nonempty (a + u) k)
    (fun q : ℕ × ℕ => CC (a + u) (a + u + k) q.1 q.2)
  obtain ⟨hpqProd, hpqOrd⟩ := mem_filter.mp hpq
  have hp := (mem_Icc.mp (mem_product.mp hpqProd).1).1
  have hq := (mem_Icc.mp (mem_product.mp hpqProd).2).2
  obtain ⟨rz, hrz, hRZval⟩ := exists_mem_eq_inf' (originalWindowCuts_nonempty (a + v) k)
    (fun q : ℕ × ℕ => CC (a + v) (a + v + k) q.1 q.2)
  obtain ⟨hrzProd, hrzOrd⟩ := mem_filter.mp hrz
  have hr := (mem_Icc.mp (mem_product.mp hrzProd).1).1
  have hz := (mem_Icc.mp (mem_product.mp hrzProd).2).2
  have hcert := hgain o.1 o.2 u v pq.1 pq.2 rz.1 rz.2 hoPQ hoQ huv hvM
    hp hpqOrd hq hr hrzOrd hz
  have hclock := mul_le_mul_of_nonneg_right
    (integer_clock_cost_lower (U := w.1) (V := w.2) (κ := κ) hN hend)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hOval : windowCutInf CO 0 a = CO 0 a o.1 o.2 := by
    simpa only [windowCutInf, zero_add] using hOval
  change windowCutInf CC (a + u) k = _ at hPQval
  change windowCutInf CC (a + v) k = _ at hRZval
  have hWval : inheritedWindowProfile J H κ 0 t =
      inheritedWindowCost J H κ t w.1 w.2 := by
    simpa only [inheritedWindowProfile, zero_add] using hWval
  change G - _ ≤ windowCutInf CO 0 a + inheritedWindowProfile J H κ 0 t
  rw [hOval, hWval]
  unfold inheritedWindowCost
  dsimp only [H]
  rw [hparU, hparV]
  change G - _ ≤ CO 0 a o.1 o.2 +
    (((F (a + u) - F a + windowCutInf CC (a + u) k) +
      (F (a + v) - F a + windowCutInf CC (a + v) k)) / 2 + _)
  rw [hPQval, hRZval]
  dsimp only [u, v] at hcert
  nlinarith only [hcert, hclock]

end Submission.Obl.br3_ren_wang.WeightedChart
