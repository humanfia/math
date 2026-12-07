import Submission.P2M.Context_43ca7f7c7d644d69bd8b0b876d36d08a
import Submission.Theorems.Thm_Geometry_Equichordal_cyclic_action_scaling_coordinate
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
                                                                         
                                              
                                              
                                     
                     

open Geometry.Equichordal Set

theorem _root_.P2M_Sol_368fb76a3fbc4d88b9647c56217c6869.solution {X : Type*} [TopologicalSpace X] [AddAction ℤ X]
    (r : X → ℝ) (hr : Continuous r) (hrpos : ∀ x, 0 < r x)
    (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hscale : ∀ x, r ((1 : ℤ) +ᵥ x) = μ * r x) :
    (∀ (n : ℤ) (x : X), n +ᵥ x = x → n = 0) ∧
      ProperlyDiscontinuousVAdd ℤ X := by
  have hsc := cyclic_action_scaling_coordinate r μ (ne_of_gt hμ0) hscale
  refine ⟨?_, ⟨?_⟩⟩
  · intro n x hn
    have heq : μ ^ n = 1 := by
      apply mul_right_cancel₀ (ne_of_gt (hrpos x))
      simpa only [hn, one_mul] using (hsc n x).symm
    exact (zpow_eq_one_iff_right₀ hμ0.le (ne_of_lt hμ1)).mp heq
  · intro K L hK hL
    by_cases hKne : K.Nonempty
    · by_cases hLne : L.Nonempty
      · obtain ⟨k₀, hk₀, hkmin⟩ := hK.exists_isMinOn hKne hr.continuousOn
        obtain ⟨k₁, hk₁, hkmax⟩ := hK.exists_isMaxOn hKne hr.continuousOn
        obtain ⟨l₀, hl₀, hlmin⟩ := hL.exists_isMinOn hLne hr.continuousOn
        obtain ⟨l₁, hl₁, hlmax⟩ := hL.exists_isMaxOn hLne hr.continuousOn
        have hμinv : 1 < μ⁻¹ := (one_lt_inv₀ hμ0).2 hμ1
        obtain ⟨lo, hlo⟩ := exists_mem_Ico_zpow (div_pos (hrpos l₀) (hrpos k₁)) hμinv
        obtain ⟨hi, hhi⟩ := exists_mem_Ico_zpow (div_pos (hrpos l₁) (hrpos k₀)) hμinv
        refine (finite_Icc (-hi) (-lo)).subset ?_
        rintro n ⟨y, ⟨⟨x, hx, rfl⟩, hy⟩⟩
        have hp : 0 < μ ^ n := zpow_pos hμ0 n
        have hlow : r l₀ / r k₁ ≤ μ ^ n := by
          apply (div_le_iff₀ (hrpos k₁)).mpr
          calc
            r l₀ ≤ r (n +ᵥ x) := hlmin hy
            _ = μ ^ n * r x := hsc n x
            _ ≤ μ ^ n * r k₁ := mul_le_mul_of_nonneg_left (hkmax hx) hp.le
        have hhigh : μ ^ n ≤ r l₁ / r k₀ := by
          apply (le_div_iff₀ (hrpos k₀)).mpr
          calc
            μ ^ n * r k₀ ≤ μ ^ n * r x := mul_le_mul_of_nonneg_left (hkmin hx) hp.le
            _ = r (n +ᵥ x) := (hsc n x).symm
            _ ≤ r l₁ := hlmax hy
        have hnlo : n ≤ -lo := by
          apply (zpow_le_zpow_iff_right_of_lt_one₀ hμ0 hμ1).mp
          simpa only [inv_zpow, zpow_neg] using hlo.1.trans hlow
        have hnhi : -(hi + 1) < n := by
          apply (zpow_lt_zpow_iff_right_of_lt_one₀ hμ0 hμ1).mp
          simpa only [inv_zpow, zpow_neg] using hhigh.trans_lt hhi.2
        exact ⟨by omega, hnlo⟩
      · have hLe : L = ∅ := not_nonempty_iff_eq_empty.mp hLne
        simp [hLe]
    · have hKe : K = ∅ := not_nonempty_iff_eq_empty.mp hKne
      simp [hKe]

