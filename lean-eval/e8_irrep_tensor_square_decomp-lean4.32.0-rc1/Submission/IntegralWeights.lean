import Submission.FormalCharacter

namespace Submission.IntegralWeights

open LieModule

noncomputable section

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
  [FiniteDimensional ℂ M]

/-- Every eigenvalue of the semisimple element in an `sl₂` triple is an integer. -/
theorem eigenvalue_eq_int {h e f : L} (t : IsSl2Triple h e f) {μ : ℂ}
    (hμ : (toEnd ℂ L M h).HasEigenvalue μ) :
    ∃ z : ℤ, μ = z := by
  obtain ⟨m, hm⟩ := hμ.exists_hasEigenvector
  let E := toEnd ℂ L M e
  have hex : ∃ k : ℕ, (E ^ k) m = 0 := by
    obtain ⟨k, hk⟩ := Submission.Sl2Weyl.isNilpotent_toEnd_e (M := M) t
    exact ⟨k, by rw [hk, LinearMap.zero_apply]⟩
  obtain ⟨n, hn, hn'⟩ :=
    Nat.exists_not_and_succ_of_not_zero_of_exists hm.2 hex
  have hprimitive :
      t.HasPrimitiveVectorWith ((E ^ n) m) (μ + 2 * n) :=
    { ne_zero := hn
      lie_h := by
        exact t.lie_h_pow_toEnd_e hm.apply_eq_smul n
      lie_e := by
        simpa only [E] using
          (IsSl2Triple.lie_e_pow_toEnd_e (R := ℂ) (L := L) (M := M)
            (e := e) (m := m) n).trans hn' }
  obtain ⟨k, hk⟩ := hprimitive.exists_nat
  refine ⟨(k : ℤ) - 2 * (n : ℤ), ?_⟩
  calc
    μ = (k : ℂ) - 2 * (n : ℂ) := by linear_combination hk
    _ = (((k : ℤ) - 2 * (n : ℤ) : ℤ) : ℂ) := by push_cast; ring

variable {I : Type*} [Fintype I] (b : LieAlgebra.Basis I ℂ L)

/-- A weight has integral coordinates on every simple coroot. -/
theorem weight_apply_h'_eq_int (χ : Weight ℂ b.cartan M) (i : I) :
    ∃ z : ℤ, χ (b.h' i) = z := by
  have hμ := χ.hasEigenvalueAt (b.h' i)
  change (toEnd ℂ L M (b.h i)).HasEigenvalue (χ (b.h' i)) at hμ
  exact eigenvalue_eq_int (M := M) (b.sl2 i) hμ

end

end Submission.IntegralWeights
