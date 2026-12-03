import Mathlib
import ChallengeDeps
import Submission.Lib.HS304CharacterLattice
set_option linter.unusedVariables false

/-!
# `Submission.hs304_uniform_sphere_comparison`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_uniform_sphere_comparison`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_uniform_sphere_comparison/`
belong to this obligation.
-/

namespace Submission.Obl.hs304_uniform_sphere_comparison

open Submission.Lib.HS304CharacterLattice
open Submission.Lib.HS304FiniteAlgebra

/-- A comparison with trivial kernel and cokernel admits every exponent bound. -/
theorem bound_of_one {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {f : A →+ B} (h : HasExponentBound f 1) (q : ℕ) :
    HasExponentBound f q := by
  constructor
  · intro x hx
    have hz : x = 0 := by simpa only [one_nsmul] using h.1 x hx
    simp only [hz, nsmul_zero]
  · intro y
    simpa only [one_nsmul] using h.2 (q • y)

/-- Apply the accepted quantitative five lemma to a packaged exact diagram. -/
theorem five_term_bound {c₁ c₂ c₃ c₄ c₅ : Comparison}
    (D : FiveTerm c₁ c₂ c₃ c₄ c₅) (q : ℕ)
    (h₁ : HasExponentBound c₁.map q) (h₂ : HasExponentBound c₂.map q)
    (h₄ : HasExponentBound c₄.map q) (h₅ : HasExponentBound c₅.map q) :
    HasExponentBound c₃.map (q ^ 3) := by
  exact exponent_bound_five_lemma
    D.a₁ D.a₂ D.a₃ D.a₄ D.b₁ D.b₂ D.b₃ D.b₄
    c₁.map c₂.map c₃.map c₄.map c₅.map
    D.comm₁ D.comm₂ D.comm₃ D.comm₄
    D.exactA₁ D.exactA₂ D.exactA₃ D.exactB₁ D.exactB₂ D.exactB₃
    q h₁ h₂ h₄ h₅

/-- The first exact diagram cubes the bound, the dense square multiplies it
by four, and the final exact diagram cubes it once more. -/
theorem pole_step_bound {lower upper : ℤ → Comparison}
    (S : PoleStep lower upper) (q : ℕ)
    (h : ∀ r, HasExponentBound (lower r).map q) :
    ∀ r, HasExponentBound (upper r).map ((2 * 2 * q ^ 3) ^ 3) := by
  have hp : ∀ r, HasExponentBound (S.punctured r).map (q ^ 3) := by
    intro r
    exact five_term_bound (S.first r) q
      (h r) (bound_of_one (S.pointBound r) q)
      (h (r - 1)) (bound_of_one (S.pointBound (r - 1)) q)
  have hr : ∀ r, HasExponentBound (S.relative r).map (2 * 2 * q ^ 3) := by
    intro r
    exact exponent_bound_square (S.middle r).sourceMap (S.middle r).targetMap
      (S.punctured r).map (S.relative r).map (S.middle r).comm
      2 (q ^ 3) (S.middle r).sourceBound (S.middle r).targetBound (hp r)
  intro r
  exact five_term_bound (S.last r) (2 * 2 * q ^ 3)
    (hr (r + 1)) (bound_of_one (S.pointBound r) _)
    (hr r) (bound_of_one (S.pointBound (r - 1)) _)

end Submission.Obl.hs304_uniform_sphere_comparison

theorem Submission.hs304_uniform_sphere_comparison : ∀ (T : Submission.Lib.HS304CharacterLattice.SphereSystem.{1}) (d : ℕ), ∃ e : ℕ, ∀ r : ℤ, Submission.Lib.HS304FiniteAlgebra.HasExponentBound (T.entry d r).map (2 ^ e) := by
  intro T d
  induction d with
  | zero =>
      exact ⟨0, by simpa only [pow_zero] using T.base⟩
  | succ d ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨9 * e + 6, ?_⟩
      have hb := Submission.Obl.hs304_uniform_sphere_comparison.pole_step_bound
        (T.step d) (2 ^ e) he
      have hpow : (2 * 2 * (2 ^ e) ^ 3) ^ 3 = 2 ^ (9 * e + 6) := by
        rw [show (2 : ℕ) * 2 = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_mul]
        congr 1
        omega
      simpa only [hpow] using hb
