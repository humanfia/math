import Submission.P2M.Context_199e234a18054370a5439cdb5d6bbd14
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_iff_signed_square_root
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_isotropic_fiber
import Mathlib.Tactic
                                                                                
                                                                         
                     

open Geometry.Equichordal Set

theorem _root_.P2M_Sol_014614cbee4b41e48b505a71eabd08b6.solution (b : ℂ) (p q : ℂ × ℂ)
    (h : CartesianAffineRelation b p q) (hp : p ≠ (b, 0)) :
    q ≠ - (2 : ℂ) • p - q ∧
      ∀ q' : ℂ × ℂ, CartesianAffineRelation b p q' ↔
        q' = q ∨ q' = - (2 : ℂ) • p - q := by
  have hD : (p.1 - b) ^ 2 + p.2 ^ 2 ≠ 0 := by
    intro h0
    exact hp ((cartesian_affine_isotropic_fiber b p q h0).mp h).1
  have hd : CartesianAffineRelation b p (- (2 : ℂ) • p - q) := by
    rcases h with ⟨h1, h2⟩
    constructor
    · dsimp
      linear_combination h1
    · dsimp
      linear_combination -h2
  have hne : q ≠ - (2 : ℂ) • p - q := by
    intro he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp at hx hy
    have hx0 : p.1 + q.1 = 0 := by linear_combination hx / 2
    have hy0 : p.2 + q.2 = 0 := by linear_combination hy / 2
    have hc := h.1
    rw [hx0, hy0] at hc
    norm_num at hc
  refine ⟨hne, fun q' => ⟨?_, ?_⟩⟩
  · intro h'
    obtain ⟨r, ⟨hr, hqr⟩, _⟩ :=
      (cartesian_affine_iff_signed_square_root b p q hD).mp h
    obtain ⟨s, ⟨hs, hqs⟩, _⟩ :=
      (cartesian_affine_iff_signed_square_root b p q' hD).mp h'
    rcases eq_or_eq_neg_of_sq_eq_sq s r (hs.trans hr.symm) with hsr | hsr
    · exact Or.inl (hqs.trans (hsr ▸ hqr.symm))
    · right
      have hr0 : r ≠ 0 := fun h0 => hD (by simpa [h0] using hr.symm)
      rw [hqs, hsr, hqr]
      apply Prod.ext <;>
        simp [signedAffineTarget, smul_eq_mul] <;> field_simp [hr0] <;> ring
  · rintro (rfl | rfl)
    · exact h
    · exact hd

