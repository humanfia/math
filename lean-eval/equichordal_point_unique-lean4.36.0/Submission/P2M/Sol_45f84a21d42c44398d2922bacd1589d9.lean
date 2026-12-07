import Submission.P2M.Context_e680bfcf6a6744f8a6b4ef78f8b81c38
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_iff_unique_radial
import Mathlib.Tactic
                                                                           
                     

open Geometry.Equichordal

private lemma radial_square (b r : ℂ) (d : ℂ × ℂ)
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) :
    ((signedAffineSource b r d).1 - b) ^ 2 +
      (signedAffineSource b r d).2 ^ 2 = r ^ 2 := by
  dsimp [signedAffineSource]
  linear_combination r ^ 2 * hd

theorem _root_.P2M_Sol_45f84a21d42c44398d2922bacd1589d9.solution (b : ℂ) (p q : ℂ × ℂ)
    (hp : (p.1 - b) ^ 2 + p.2 ^ 2 ≠ 0) :
    CartesianAffineRelation b p q ↔
      ∃! r : ℂ, r ^ 2 = (p.1 - b) ^ 2 + p.2 ^ 2 ∧
        q = signedAffineTarget b r ((p.1 - b) / r, p.2 / r) := by
  constructor
  · intro h
    obtain ⟨hd, r, ⟨hs, ht⟩, hu⟩ :=
      (cartesian_affine_iff_unique_radial b p q).mp h
    have hr : r ^ 2 = (p.1 - b) ^ 2 + p.2 ^ 2 := by
      have he := radial_square b r (p.1 + q.1, p.2 + q.2) hd
      rw [← hs] at he
      exact he.symm
    have hr0 : r ≠ 0 := fun h0 => hp (by simpa [h0] using hr.symm)
    have hd1 : p.1 + q.1 = (p.1 - b) / r := by
      have hs1 := congrArg Prod.fst hs
      dsimp [signedAffineSource] at hs1
      apply (eq_div_iff hr0).mpr
      linear_combination -hs1
    have hd2 : p.2 + q.2 = p.2 / r := by
      have hs2 := congrArg Prod.snd hs
      dsimp [signedAffineSource] at hs2
      apply (eq_div_iff hr0).mpr
      linear_combination -hs2
    refine ⟨r, ⟨hr, by simpa [hd1, hd2] using ht⟩, ?_⟩
    rintro s ⟨hsq, hqt⟩
    have hs0 : s ≠ 0 := fun h0 => hp (by simpa [h0] using hsq.symm)
    have hx := congrArg Prod.fst hqt
    have hy := congrArg Prod.snd hqt
    dsimp [signedAffineTarget] at hx hy
    have hs1 : p.1 = b + s * (p.1 + q.1) := by
      field_simp [hs0] at hx
      linear_combination -hx
    have hs2 : p.2 = s * (p.2 + q.2) := by
      field_simp [hs0] at hy
      linear_combination -hy
    have hsd1 : (p.1 - b) / s = p.1 + q.1 := by
      apply (div_eq_iff hs0).mpr
      linear_combination hs1
    have hsd2 : p.2 / s = p.2 + q.2 := by
      apply (div_eq_iff hs0).mpr
      linear_combination hs2
    exact hu s ⟨Prod.ext hs1 hs2, by simpa [hsd1, hsd2] using hqt⟩
  · rintro ⟨r, ⟨hr, rfl⟩, _⟩
    have hr0 : r ≠ 0 := fun h0 => hp (by simpa [h0] using hr.symm)
    constructor
    · dsimp [signedAffineTarget]
      field_simp [hr0]
      linear_combination -hr
    · dsimp [signedAffineTarget]
      field_simp [hr0]
      ring

