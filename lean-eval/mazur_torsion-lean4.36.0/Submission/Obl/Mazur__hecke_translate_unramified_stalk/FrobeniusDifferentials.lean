import Submission.Lib.FieldDerivationConstants
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open Polynomial IntermediateField
open scoped Polynomial
noncomputable section
variable {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
/-- Over a perfect field, the kernel of the universal derivation on a field
extension consists precisely of the pth powers. -/
theorem differential_eq_zero_iff_pth {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    [Algebra k L] (x : L) :
    KaehlerDifferential.D k L x = 0 ↔ ∃ z : L, z ^ p = x := by
  constructor
  · intro hx
    have hbase (b : k) : algebraMap k L b ∈ (frobenius L p).fieldRange := by
      obtain ⟨c, hc⟩ := surjective_frobenius k p b
      exact ⟨algebraMap k L c, (map_pow _ _ _).symm.trans (congrArg (algebraMap k L) hc)⟩
    by_contra hn
    obtain ⟨d, hd⟩ := Submission.Lib.FieldDerivationConstants.exists_derivation_eq_one hbase x hn
    have hz := congrArg d.liftKaehlerDifferential hx
    rw [Derivation.liftKaehlerDifferential_comp_D, map_zero] at hz
    exact one_ne_zero (hd.symm.trans hz)
  · rintro ⟨z, rfl⟩
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero L p, zero_smul]
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
