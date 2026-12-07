import Submission.Obl.hs304_signature_core.Interfaces

open scoped BigOperators
open Submission.Obl.hs304_signature_core.Interfaces

namespace Submission.Obl.hs304_signature_core

/-- The final equal-parts contradiction; the degree is canceled only in Q. -/
theorem character_contradiction (hchar : CharacterTheory)
    (p j : ℕ) [Fact p.Prime] (M : CompactChart p j)
    (a : C(M.Space, Sphere j))
    (hdegree : IsUnit (degree j (M.sphereTest a)))
    (hmove : ∀ k : ℕ, 0 < k → ∃ V : Set M.Space,
      M.SheetRegion k V ∧
        ∃ (D : C(Sphere j, Sphere j)) (h : C(M.Space, Sphere j)),
          degree j D ≠ 0 ∧ (D.comp a).Homotopic h ∧ M.Concentrated h V) :
    False := by
  obtain ⟨L, hL, hdata⟩ := hchar j
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 * L) hp.one_lt
  have hkpos : 0 < k := by
    by_contra h
    have hkzero : k = 0 := by omega
    subst k
    simp only [pow_zero] at hk
    omega
  obtain ⟨Z⟩ := hdata p M k hkpos
  obtain ⟨V, hV, D, h, hs, hhom, hconc⟩ := hmove k hkpos
  have hsQ : (degree j D : ℚ) ≠ 0 := by exact_mod_cast hs
  have heq : ∀ i l : Fin (p ^ k), Z.value a i = Z.value a l := by
    intro i l
    apply mul_left_cancel₀ hsQ
    calc
      (degree j D : ℚ) * Z.value a i = Z.value (D.comp a) i :=
        (Z.covariance D a i).symm
      _ = Z.value h i := Z.homotopy _ _ hhom i
      _ = Z.value h l := Z.equal_concentrated V h hV hconc i l
      _ = Z.value (D.comp a) l := (Z.homotopy _ _ hhom l).symm
      _ = (degree j D : ℚ) * Z.value a l := Z.covariance D a l
  let i₀ : Fin (p ^ k) := ⟨0, pow_pos hp.pos k⟩
  have hsum := Z.sum a
  simp_rw [heq _ i₀] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  obtain ⟨z, hz⟩ := Z.integral a i₀
  have hrat : ((p ^ k : ℕ) : ℚ) * (z : ℚ) =
      4 * (L : ℚ) * (degree j (M.sphereTest a) : ℚ) := by
    calc
      ((p ^ k : ℕ) : ℚ) * (z : ℚ) =
          (L : ℚ) * (((p ^ k : ℕ) : ℚ) * Z.value a i₀) := by rw [← hz]; ring
      _ = (L : ℚ) * (4 * (degree j (M.sphereTest a) : ℚ)) := by rw [hsum]
      _ = _ := by ring
  have hint : ((p ^ k : ℕ) : ℤ) * z =
      4 * (L : ℤ) * degree j (M.sphereTest a) := by exact_mod_cast hrat
  have hdvd : ((p ^ k : ℕ) : ℤ) ∣
      4 * (L : ℤ) * degree j (M.sphereTest a) := ⟨z, hint.symm⟩
  have hdvd' : ((p ^ k : ℕ) : ℤ) ∣ 4 * (L : ℤ) := by
    rcases Int.isUnit_iff.mp hdegree with hδ | hδ <;> simpa [hδ] using hdvd
  have hdvdN : p ^ k ∣ 4 * L := by exact_mod_cast hdvd'
  have hle := Nat.le_of_dvd (by omega : 0 < 4 * L) hdvdN
  omega

end Submission.Obl.hs304_signature_core
