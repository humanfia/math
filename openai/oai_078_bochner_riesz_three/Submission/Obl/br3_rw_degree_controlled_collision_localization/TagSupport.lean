import Submission.Obl.br3_rw_degree_controlled_collision_localization.Collision

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open scoped BigOperators

noncomputable def enlargedTags (J : Finset ℤ) : Finset ℤ := by
  classical
  exact J.biUnion (fun k => Finset.Icc (k - 1) (k + 1))

theorem enlargedTags_card (J : Finset ℤ) :
    ((enlargedTags J).card : ℝ) ≤ 3 * J.card := by
  classical
  have hc (k : ℤ) : (Finset.Icc (k - 1) (k + 1)).card = 3 := by
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ ∑ k ∈ J, ((Finset.Icc (k - 1) (k + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ = _ := by simp only [hc, Nat.cast_ofNat, Finset.sum_const, nsmul_eq_mul]; ring

theorem mem_enlargedTags {J : Finset ℤ} {k j : ℤ} (hk : k ∈ J)
    (hlo : k - 1 ≤ j) (hhi : j ≤ k + 1) : j ∈ enlargedTags J := by
  classical
  exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩

/-- Total support controls collision for the original uniform incidence law. -/
theorem collision_of_support {X Y K : Type*} [DecidableEq Y] [DecidableEq K]
    (P : Finset X) (m : ℕ) (T : X → Finset Y) (tag : Y → K)
    (hP : P.Nonempty) (hm : 0 < m) (hrows : ∀ x ∈ P, (T x).card = m)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hsupport : θ * ((P.biUnion T).image tag).card ≤ 1) :
    θ ≤ incidenceCollision P m T tag := by
  classical
  let B := (P.biUnion T).image tag
  have hsum := incidenceAtom_sum P m T tag hP hm hrows
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ))
    (incidenceAtom P m T tag)
  have hc : 1 ≤ (B.card : ℝ) * incidenceCollision P m T tag := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      hsum, incidenceCollision, B] using hcs
  have hnon := incidenceCollision_nonneg P m T tag
  calc
    θ = θ * 1 := (mul_one θ).symm
    _ ≤ θ * ((B.card : ℝ) * incidenceCollision P m T tag) :=
      mul_le_mul_of_nonneg_left hc hθ
    _ = (θ * B.card) * incidenceCollision P m T tag := by ring
    _ ≤ 1 * incidenceCollision P m T tag :=
      mul_le_mul_of_nonneg_right hsupport hnon
    _ = _ := one_mul _

end Submission.Obl.br3_rw_degree_controlled_collision_localization
