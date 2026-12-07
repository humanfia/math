import Submission.P2M.Context_bb3f9f1ea65046e58705c7ffc55e05af
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_projective_finite_fiber
import Mathlib.Data.Fintype.BigOperators
                                                                     
                                                                                
                                        

open Geometry.Equichordal Metric Set

theorem _root_.P2M_Sol_2410c453da85454d970df08c291c16a4.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ < D.r) :
    let S : Set (BoundaryAnchoredHistory D n) :=
      {x | (anchoredHistoryParameter x).val = (D.B.μ : ℂ) ^ n * z}
    (∃ e : (Fin n → Bool) ≃ S, ∀ w i,
      anchoredHistoryPhase (e w).val i = affineToCP2
        (fanHistory (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w z i)) ∧
      S.Finite ∧ S.ncard = 2 ^ n := by
  classical
  dsimp only
  have ht : ‖(D.B.μ : ℂ) ^ n * z‖ < D.r := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg D.B.μ_mem.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg z)
      (pow_le_one₀ D.B.μ_mem.1.le D.B.μ_mem.2.le)).trans_lt hz
  let t : ball (0 : ℂ) D.r := ⟨(D.B.μ : ℂ) ^ n * z, by
    simpa only [mem_ball, dist_zero_right] using ht⟩
  let F : Set (CartesianProjectiveHistory (cfg.b : ℂ) n) :=
    {p | p.val (Fin.last n) = affineToCP2 (D.B.Φs ((D.B.μ : ℂ) ^ n * z))}
  let S : Set (BoundaryAnchoredHistory D n) :=
    {x | (anchoredHistoryParameter x).val = (D.B.μ : ℂ) ^ n * z}
  let e : F ≃ S := {
    toFun := fun p => ⟨⟨(t, p.val), p.property⟩, rfl⟩
    invFun := fun x => ⟨x.val.val.2, by
      have h := x.val.property
      change x.val.val.2.val (Fin.last n) =
        affineToCP2 (D.B.Φs (anchoredHistoryParameter x.val).val) at h
      rw [x.property] at h
      exact h⟩
    left_inv := fun p => rfl
    right_inv := fun x => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact Subtype.ext x.property.symm
      · rfl }
  obtain ⟨⟨a, ha⟩, _, _⟩ := boundaryFanData_projective_finite_fiber cfg D n z hz
  let E : (Fin n → Bool) ≃ S := a.trans e
  refine ⟨⟨E, ha⟩, Set.finite_coe_iff.mp (Finite.of_equiv (Fin n → Bool) E), ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr E, Nat.card_eq_fintype_card]
  simp

