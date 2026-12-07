import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.vector_parallel_assembly`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.vector_parallel_assembly`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/vector_parallel_assembly/`
belong to this obligation.
-/

open scoped Matrix

theorem Submission.vector_parallel_assembly : ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)], ∀ (a n p o : V) (r R d : ℝ), d = ‖n‖ → 0 < r → r < R → inner ℝ a n = (r ^ 2 + d ^ 2 - R ^ 2) / 2 → inner ℝ p n = d * (d + R - r) / 2 → inner ℝ p a = -(r * (d + R - r)) / 2 → inner ℝ p p * (R + r - d) = r * d * (d + R - r) → inner ℝ o n = d ^ 2 / 2 → inner ℝ o p = inner ℝ p p / 2 → LinearIndependent ℝ ![p, n] → ∃ lam : ℝ, (2 : ℝ) • o - p - a = lam • (p - a) := by
  intro V _inst1 _inst2 hfr a n p o r R d hd hr hrR ha hpn hpa hpp hon hop hind
  -- `finrank ℝ V = 2`
  have hV : Module.finrank ℝ V = 2 := Fact.out
  -- `n ≠ 0`, hence `d = ‖n‖ > 0`
  have hn0 : n ≠ 0 := by simpa using hind.ne_zero 1
  have hdpos : 0 < d := by rw [hd]; exact norm_pos_iff.mpr hn0
  have hden : R + r + d ≠ 0 := by
    have hpos : 0 < R + r + d := by linarith
    exact hpos.ne'
  -- the multiplier and the difference vector `v = (2o - p - a) - lam • (p - a)`
  set lam : ℝ := (R + r - d) / (R + r + d) with hlam
  set v : V := (2 : ℝ) • o - p - a - lam • (p - a) with hv
  -- `v` is orthogonal to `n`
  have hvn : inner ℝ v n = 0 := by
    rw [hv]
    simp only [inner_sub_left, real_inner_smul_left]
    rw [ha, hpn, hon, hlam]
    field_simp
    ring
  -- `v` is orthogonal to `p`
  have hvp : inner ℝ v p = 0 := by
    rw [hv]
    simp only [inner_sub_left, real_inner_smul_left]
    rw [real_inner_comm p a, hpa, hlam]
    field_simp
    nlinarith [hpp]
  -- `p` and `n` span the whole space
  have htop : Submodule.span ℝ (Set.range ![p, n]) = ⊤ :=
    hind.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin]; exact hV.symm)
  have hmem : v ∈ Submodule.span ℝ (Set.range ![p, n]) := by
    rw [htop]; exact Submodule.mem_top
  have hrange : Set.range ![p, n] = ({p, n} : Set V) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  rw [hrange] at hmem
  obtain ⟨c, e, hce⟩ := Submodule.mem_span_pair.mp hmem
  -- hence `v = 0`
  have hvv : inner ℝ v v = 0 := by
    have h1 : inner ℝ v (c • p + e • n) = 0 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hvp, hvn]
      ring
    rw [hce] at h1
    exact h1
  have hv0 : v = 0 := inner_self_eq_zero.mp hvv
  rw [hv] at hv0
  exact ⟨lam, sub_eq_zero.mp hv0⟩
