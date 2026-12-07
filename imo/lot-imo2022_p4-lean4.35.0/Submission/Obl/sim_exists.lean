import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.sim_exists`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.sim_exists`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/sim_exists/`
belong to this obligation.
-/

namespace Submission.Obl.sim_exists

open scoped EuclideanGeometry InnerProductSpace
open Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Linear-algebra core of `sim_exists`: if `b`, `c` are linearly independent and the pairs
`(b, c)` and `(d, e)` have the same Gram data (`‖b‖ = ‖d‖`, `‖c‖ = ‖e‖`, `‖b - c‖ = ‖d - e‖`),
then there is a linear map `φ` with `φ b = e`, `φ c = k ^ 2 • d` and `‖φ x‖ = k ‖x‖` for all `x`,
where `k = ‖e‖ / ‖b‖`. -/
lemma exists_similarity [Fact (Module.finrank ℝ V = 2)] (b c d e : V) (hb : b ≠ 0)
    (hbd : ‖b‖ = ‖d‖) (hce : ‖c‖ = ‖e‖) (hbcde : ‖b - c‖ = ‖d - e‖)
    (hli : LinearIndependent ℝ ![b, c]) :
    ∃ (φ : V →ₗ[ℝ] V) (t : ℝ), 0 < t ∧ φ b = e ∧ φ c = t • d ∧
      ∀ x : V, ‖φ x‖ = (‖e‖ / ‖b‖) * ‖x‖ := by
  classical
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc_ne : c ≠ 0 := by simpa using hli.ne_zero (1 : Fin 2)
  have he_pos : 0 < ‖e‖ := by
    rw [← hce]
    exact norm_pos_iff.mpr hc_ne
  set k : ℝ := ‖e‖ / ‖b‖ with hkdef
  have hk_pos : 0 < k := by
    rw [hkdef]
    exact div_pos he_pos hb_pos
  have hk_mul : k * ‖b‖ = ‖e‖ := by
    rw [hkdef]
    field_simp
  -- the equality of the two inner products, from the equality of the three side lengths
  have hinner : ⟪b, c⟫_ℝ = ⟪d, e⟫_ℝ := by
    have h1 : ‖b - c‖ ^ 2 = ‖d - e‖ ^ 2 := by rw [hbcde]
    have h2 : ‖b - c‖ ^ 2 = ‖b‖ ^ 2 - 2 * ⟪b, c⟫_ℝ + ‖c‖ ^ 2 := norm_sub_sq_real b c
    have h3 : ‖d - e‖ ^ 2 = ‖d‖ ^ 2 - 2 * ⟪d, e⟫_ℝ + ‖e‖ ^ 2 := norm_sub_sq_real d e
    nlinarith
  -- the basis `(b, c)`
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ V := by
    rw [Fintype.card_fin]
    exact (Fact.out : Module.finrank ℝ V = 2).symm
  let bs : Basis (Fin 2) ℝ V := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hcoe : ⇑bs = ![b, c] := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hbs0 : bs 0 = b := by rw [hcoe]; rfl
  have hbs1 : bs 1 = c := by rw [hcoe]; rfl
  let φ : V →ₗ[ℝ] V := bs.constr ℝ ![e, k ^ 2 • d]
  have hφb : φ b = e := by
    rw [← hbs0]
    exact bs.constr_basis ℝ ![e, k ^ 2 • d] 0
  have hφc : φ c = k ^ 2 • d := by
    rw [← hbs1]
    exact bs.constr_basis ℝ ![e, k ^ 2 • d] 1
  -- `(b, c)` spans
  have hspan : Submodule.span ℝ ({b, c} : Set V) = ⊤ := by
    have h := hli.span_eq_top_of_card_eq_finrank hcard
    have hrange : Set.range ![b, c] = ({b, c} : Set V) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rwa [hrange] at h
  refine ⟨φ, k ^ 2, by positivity, hφb, hφc, ?_⟩
  intro x
  have hx : x ∈ Submodule.span ℝ ({b, c} : Set V) := by rw [hspan]; trivial
  obtain ⟨a, a', rfl⟩ := Submodule.mem_span_pair.mp hx
  have hmap : φ (a • b + a' • c) = a • e + a' • (k ^ 2 • d) := by
    rw [map_add, map_smul, map_smul, hφb, hφc]
  rw [hmap]
  have hsq : ‖a • e + a' • (k ^ 2 • d)‖ ^ 2 = (k * ‖a • b + a' • c‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq]
    rw [real_inner_comm b c, real_inner_comm d e, hinner]
    rw [hbd.symm, hk_mul.symm]
    have hcs : ‖c‖ = k * ‖b‖ := by rw [hce, ← hk_mul]
    rw [hcs]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

end Submission.Obl.sim_exists

theorem Submission.sim_exists : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] {A B C D E T Q S : Pt}, ((line[ℝ, A, B]).SSameSide C D ∧ (line[ℝ, A, B]).SSameSide D E) → ((line[ℝ, B, C]).SSameSide D E ∧ (line[ℝ, B, C]).SSameSide E A) → ((line[ℝ, C, D]).SSameSide E A ∧ (line[ℝ, C, D]).SSameSide A B) → ((line[ℝ, D, E]).SSameSide A B ∧ (line[ℝ, D, E]).SSameSide B C) → ((line[ℝ, E, A]).SSameSide B C ∧ (line[ℝ, E, A]).SSameSide C D) → dist B C = dist D E → ((line[ℝ, A, B]).SSameSide T C ∧ (line[ℝ, B, C]).SSameSide T D ∧ (line[ℝ, C, D]).SSameSide T E ∧ (line[ℝ, D, E]).SSameSide T A ∧ (line[ℝ, E, A]).SSameSide T B) → dist T B = dist T D → dist T C = dist T E → (EuclideanGeometry.angle B T C = EuclideanGeometry.angle D T E ∧ EuclideanGeometry.angle T B C = EuclideanGeometry.angle T D E ∧ EuclideanGeometry.angle T C B = EuclideanGeometry.angle T E D) → EuclideanGeometry.angle A B T = EuclideanGeometry.angle T E A → Q ∈ line[ℝ, A, B] → Q ∈ line[ℝ, C, T] → S ∈ line[ℝ, A, E] → S ∈ line[ℝ, D, T] → (line[ℝ, A, T]).SOppSide B E → (line[ℝ, C, T]).SOppSide B D → (line[ℝ, D, T]).SOppSide C E → ∃ (φ : V →ₗ[ℝ] V) (t : ℝ), 0 < t ∧ φ (B -ᵥ T) = E -ᵥ T ∧ φ (C -ᵥ T) = t • (D -ᵥ T) ∧ ∀ x : V, ‖φ x‖ = (dist T E / dist T B) * ‖x‖ := by
  intro V Pt _ _ _ _ _ A B C D E T Q S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have hT_BC : T ∉ line[ℝ, B, C] := h7.2.1.left_notMem
  have hB_ne_C : B ≠ C := fun hBC => by
    rw [hBC] at h3
    exact h3.2.right_notMem (left_mem_affineSpan_pair ℝ C D)
  have hT_ne_B : T ≠ B := by
    intro h
    exact hT_BC (h ▸ left_mem_affineSpan_pair ℝ B C)
  -- non-collinearity of `T`, `B`, `C`
  have hnc : ¬ Collinear ℝ ({T, B, C} : Set Pt) := by
    intro hc
    exact hT_BC (Collinear.mem_affineSpan_of_mem_of_ne hc (by simp) (by simp) (by simp) hB_ne_C)
  have haff : AffineIndependent ℝ ![T, B, C] := affineIndependent_iff_not_collinear_set.mpr hnc
  have hli_sub :
      LinearIndependent ℝ (fun i : {x : Fin 3 // x ≠ 0} => ![T, B, C] i -ᵥ ![T, B, C] 0) :=
    (affineIndependent_iff_linearIndependent_vsub ℝ _ 0).mp haff
  have hli : LinearIndependent ℝ ![B -ᵥ T, C -ᵥ T] := by
    have heq : (fun i : {x : Fin 3 // x ≠ 0} => ![T, B, C] i -ᵥ ![T, B, C] 0) ∘
        (finSuccAboveEquiv (0 : Fin 3)) = ![B -ᵥ T, C -ᵥ T] := by
      funext i
      fin_cases i <;> rfl
    exact (linearIndependent_equiv' (finSuccAboveEquiv (0 : Fin 3)) heq).mpr hli_sub
  -- the numerical hypotheses in vector form
  have hb : B -ᵥ T ≠ 0 := by
    rw [vsub_ne_zero]
    exact Ne.symm hT_ne_B
  have hbd : ‖B -ᵥ T‖ = ‖D -ᵥ T‖ := by
    rw [← dist_eq_norm_vsub' V T B, ← dist_eq_norm_vsub' V T D]
    exact h8
  have hce : ‖C -ᵥ T‖ = ‖E -ᵥ T‖ := by
    rw [← dist_eq_norm_vsub' V T C, ← dist_eq_norm_vsub' V T E]
    exact h9
  have hbcde : ‖(B -ᵥ T) - (C -ᵥ T)‖ = ‖(D -ᵥ T) - (E -ᵥ T)‖ := by
    rw [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right,
      ← dist_eq_norm_vsub V B C, ← dist_eq_norm_vsub V D E]
    exact h6
  obtain ⟨φ, t, ht, hφB, hφC, hnorm⟩ :=
    Submission.Obl.sim_exists.exists_similarity (B -ᵥ T) (C -ᵥ T) (D -ᵥ T) (E -ᵥ T) hb hbd hce
      hbcde hli
  refine ⟨φ, t, ht, hφB, hφC, ?_⟩
  intro x
  rw [hnorm x, dist_eq_norm_vsub' V T E, dist_eq_norm_vsub' V T B]
