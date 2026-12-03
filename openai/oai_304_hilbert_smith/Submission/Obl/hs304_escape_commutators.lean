import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_escape_products
import Submission.Obl.hs304_groupnorm_mixed_cutoff
import Submission.Obl.hs304_escape_commutators.ChainLength
import Submission.Obl.hs304_escape_commutators.Mixed
set_option linter.unusedVariables false

/-!
# `Submission.hs304_escape_commutators`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_escape_commutators`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_escape_commutators/`
belong to this obligation.
-/

open Submission.Obl.hs304_escape_commutators in
theorem Submission.hs304_escape_commutators : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] (K : Set G) (q : G → ℝ), IsCompact K → K ∈ nhds (1 : G) → (∀ x : G, x ∈ K ↔ x⁻¹ ∈ K) → (∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥) → (∀ x : G, 0 ≤ q x) → (∀ (x : G) (n : ℕ), (∀ i : ℕ, i ≤ n → x ^ i ∈ K) ↔ ((n : ℝ) + 1) * q x ≤ 1) → ∃ t D : ℝ, 0 < t ∧ 1 ≤ D ∧ (∀ x y : G, q x < t → q y < t → q (x * y * x⁻¹ * y⁻¹) ≤ D * q x * q y) := by
  intro G _ _ _ _ _ _ K q hKc hK hKs hKn hq0 hq
  obtain ⟨L, p, A, s, P, hLc, hL, hLs, hLn, hp0, hpzero, hpinv,
      hpwin, hplim, hpbasis, hA, hs, hP, hprod, hpower⟩ :=
    Submission.hs304_escape_products (G := G) ⟨K, hK, hKn⟩
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  let l : GroupNorm G := chainNorm p hp0 hpzero hpinv A hApos hprod
  have hlcont : Continuous (l : G → ℝ) :=
    chainNorm_continuous p hp0 hpzero hpinv A hApos hprod hplim
  have hlbasis : ∀ U : Set G, U ∈ nhds (1 : G) →
      ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U :=
    chainLength_basis p A hApos hprod hpbasis
  have hlp (x : G) : l x ≤ p x := chainLength_le p hp0 x
  obtain ⟨f, C, hC, hfcont, hfcompact, hf1, hfsupp, hfmixed⟩ :=
    Submission.hs304_groupnorm_mixed_cutoff l hlcont hlbasis L hL
  have hpmixed : ∀ a b z : G,
      |f (a * z * b) - f (a * z) - f (z * b) + f z| ≤ C * p a * p b := by
    intro a b z
    calc
      |f (a * z * b) - f (a * z) - f (z * b) + f z| ≤ C * l a * l b :=
        hfmixed a b z
      _ ≤ C * p a * p b := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hlp a) hC
        · exact hlp b
        · exact apply_nonneg l b
        · exact mul_nonneg hC (hp0 a)
  have hpcomm := commutator_estimate_of_mixed_cutoff
    hLc hL hLs hLn hp0 hpwin f hC hf1 hfsupp hpmixed
  exact transfer_escape_commutator_estimate
    hKc hK hKs hKn hLc hL hLs hLn hq0 hp0 hq hpwin hpcomm
