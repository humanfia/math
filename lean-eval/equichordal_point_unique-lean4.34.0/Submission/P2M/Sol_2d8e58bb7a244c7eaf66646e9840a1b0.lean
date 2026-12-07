import Submission.P2M.Context_1823dd0c60ad4f04b850edfa5517cf33
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveRootCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
                                                                     
                               
                                       
                              
                               

open Geometry.Equichordal

theorem _root_.P2M_Sol_2d8e58bb7a244c7eaf66646e9840a1b0.solution (b : ℂ) (p : ℂ × ℂ) (hp : p ≠ (b, 0))
    (q : Fin 3 → ℂ) (hq : q ≠ 0) :
    (∀ r : ℂ, affineProjectiveRootVector b p r ≠ 0 ∧
      (CartesianHomogeneousEquationsOn b ![p.1, p.2, 1]
        (affineProjectiveRootVector b p r) ↔ r ^ 2 = affineDiscriminant b p)) ∧
    (CartesianHomogeneousEquationsOn b ![p.1, p.2, 1] q ↔
      ∃! z : ℂ × ℂ, z.1 ^ 2 = affineDiscriminant b p ∧ z.2 ≠ 0 ∧
        q = z.2 • affineProjectiveRootVector b p z.1) := by
  have hp' : p.1 - b ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (Prod.ext (sub_eq_zero.mp h.1) h.2)
  constructor
  · intro r
    constructor
    · intro hr
      have hr0 : r = 0 := congrFun hr 2
      have hx := congrFun hr 0
      have hy := congrFun hr 1
      simp only [affineProjectiveRootVector, hr0, mul_zero, sub_zero,
        mul_one, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
      exact hp'.elim (fun h => h hx) (fun h => h hy)
    · constructor
      · intro h
        have h := h.1
        dsimp [cartesianCircleForm, affineProjectiveRootVector, affineDiscriminant] at h ⊢
        linear_combination -h
      · intro h
        dsimp [affineDiscriminant] at h
        constructor
        · dsimp [cartesianCircleForm, affineProjectiveRootVector]
          linear_combination -h
        · dsimp [cartesianCrossForm, affineProjectiveRootVector]
          ring
  · constructor
    · intro hrel
      have hcirc : (q 0 + p.1 * q 2) ^ 2 + (q 1 + p.2 * q 2) ^ 2 = q 2 ^ 2 := by
        have h := hrel.1
        dsimp [cartesianCircleForm] at h
        linear_combination h
      have hcross : (p.1 - b) * (q 1 + p.2 * q 2) =
          p.2 * (q 0 + p.1 * q 2) := by
        have h := hrel.2
        dsimp [cartesianCrossForm] at h
        linear_combination h
      obtain ⟨c, hc0, hc1⟩ : ∃ c : ℂ,
          q 0 + p.1 * q 2 = c * (p.1 - b) ∧
          q 1 + p.2 * q 2 = c * p.2 := by
        rcases hp' with hx | hy
        · refine ⟨(q 0 + p.1 * q 2) / (p.1 - b), ?_, ?_⟩
          · field_simp
          · field_simp
            linear_combination hcross
        · refine ⟨(q 1 + p.2 * q 2) / p.2, ?_, ?_⟩
          · field_simp
            linear_combination -hcross
          · field_simp
      have hc : c ≠ 0 := by
        intro hz
        have hq2 : q 2 = 0 := by
          apply sq_eq_zero_iff.mp
          rw [← hcirc, hc0, hc1, hz]
          ring
        apply hq
        funext i
        fin_cases i
        · simpa [hz, hq2] using hc0
        · simpa [hz, hq2] using hc1
        · exact hq2
      have hroot : (q 2 / c) ^ 2 = affineDiscriminant b p := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hc)]
        dsimp [affineDiscriminant]
        rw [hc0, hc1] at hcirc
        linear_combination -hcirc
      have hqeq : q = c • affineProjectiveRootVector b p (q 2 / c) := by
        funext i
        fin_cases i <;> dsimp [affineProjectiveRootVector]
        · field_simp
          linear_combination hc0
        · field_simp
          linear_combination hc1
        · field_simp
      refine ⟨(q 2 / c, c), ⟨hroot, hc, hqeq⟩, ?_⟩
      rintro ⟨s, d⟩ ⟨_, hd, hqd⟩
      have hd0 := congrFun hqd 0
      have hd1 := congrFun hqd 1
      have hd2 := congrFun hqd 2
      dsimp [affineProjectiveRootVector] at hd0 hd1 hd2
      have hdc : d = c := by
        rcases hp' with hx | hy
        · apply (mul_right_cancel₀ hx)
          linear_combination hc0 - hd0 - p.1 * hd2
        · apply (mul_right_cancel₀ hy)
          linear_combination hc1 - hd1 - p.2 * hd2
      apply Prod.ext _ hdc
      dsimp
      rw [eq_div_iff hc, ← hdc]
      linear_combination -hd2
    · rintro ⟨⟨r, c⟩, ⟨hr, _, rfl⟩, _⟩
      dsimp at hr
      constructor
      · dsimp [cartesianCircleForm, affineProjectiveRootVector]
        dsimp [affineDiscriminant] at hr
        linear_combination -c ^ 2 * hr
      · dsimp [cartesianCrossForm, affineProjectiveRootVector]
        ring

