import Mathlib

open Polynomial Real Complex Matrix Filter Topology Multiset

abbrev putnam_1975_b4_solution : Prop := False
-- False
/--
Let $C = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 = 1\}$ denote the unit circle. Does there exist $B \subseteq C$ for which $B$ is topologically closed and contains exactly one point from each pair of diametrically opposite points in $C$?
-/
theorem putnam_1975_b4
(P : ℝ × ℝ → Prop)
(hP : P = fun (x, y) => x^2 + y^2 = 1)
: (∃ B ⊆ setOf P, IsClosed B ∧ ∀ x y : ℝ, P (x, y) → Xor' ((x, y) ∈ B) ((-x, -y) ∈ B)) ↔ putnam_1975_b4_solution :=
by
  rw [putnam_1975_b4_solution]
  constructor
  · rintro ⟨B, _, hBclosed, hsel⟩
    let γ : ℝ → ℝ × ℝ := fun t => (Real.cos t, Real.sin t)
    let S : Set ℝ := {t | γ t ∈ B}
    have hγcont : Continuous γ := by
      fun_prop
    have hSclosed : IsClosed S := by
      change IsClosed (γ ⁻¹' B)
      exact hBclosed.preimage hγcont
    have hScompl_closed : IsClosed Sᶜ := by
      have hshift : Continuous fun t : ℝ => γ (t + Real.pi) := by
        exact hγcont.comp (continuous_id.add continuous_const)
      have hpre : IsClosed ((fun t : ℝ => γ (t + Real.pi)) ⁻¹' B) :=
        hBclosed.preimage hshift
      convert hpre using 1
      ext t
      have htP : P (γ t) := by
        rw [hP]
        exact Real.cos_sq_add_sin_sq t
      have hx := xor_iff_not_iff'.mp (hsel (Real.cos t) (Real.sin t) htP)
      change (γ t ∉ B) ↔ γ (t + Real.pi) ∈ B
      simpa [γ, Real.cos_add_pi, Real.sin_add_pi] using hx
    have hSopen : IsOpen S := by
      simpa [compl_compl] using hScompl_closed.isOpen_compl
    have hSclopen : IsClopen S := ⟨hSclosed, hSopen⟩
    have h10P : P (1, 0) := by
      rw [hP]
      norm_num
    have hxor10 := hsel 1 0 h10P
    have hSnonempty : S.Nonempty := by
      rcases hxor10 with h | h
      · exact ⟨0, by simpa [S, γ] using h.1⟩
      · exact ⟨Real.pi, by simpa [S, γ, Real.cos_pi, Real.sin_pi] using h.1⟩
    have hScompl_nonempty : Sᶜ.Nonempty := by
      rcases hxor10 with h | h
      · exact ⟨Real.pi, by simpa [S, γ, Real.cos_pi, Real.sin_pi] using h.2⟩
      · exact ⟨0, by simpa [S, γ] using h.2⟩
    have hSuniv : S = Set.univ := hSclopen.eq_univ hSnonempty
    rcases hScompl_nonempty with ⟨t, ht⟩
    exact ht (by simp [hSuniv])
  · exact False.elim
