import Submission.Obl.Mazur__hecke_translate_unramified_stalk.HopfScalars
import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.Lattice
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.HopfScalars
open Coalgebra Bialgebra TensorProduct IsLocalRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R B D : Type*} [CommRing R] [CommRing B] [CommRing D]
private theorem reduction_zero [IsLocalRing R] [Algebra R B]
    (hm : maximalIdeal R = Ideal.span {(5 : R)}) (b : B) :
    ((1 : ResidueField R) ⊗ₜ[R] b) = 0 ↔ (5 : B) ∣ b := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (maximalIdeal R)
  change e (Ideal.Quotient.mk _ b) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem, hm]
  simp only [Ideal.map_span, Set.image_singleton, map_ofNat, Ideal.mem_span_singleton]
private theorem uniqueDiv_free (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Free R M] : HasUniqueDiv M where
  nsmul_right_injective {n} hn x y h :=
    smul_right_injective M (Nat.cast_ne_zero.mpr hn : (n : R) ≠ 0)
      (by simpa only [Nat.cast_smul_eq_nsmul] using h)
private theorem comul_include {k : Type*} [CommRing k] [Algebra R k] [Bialgebra R B] (b : B) :
    comul (R := k) ((1 : k) ⊗ₜ[R] b) =
      AlgebraTensorModule.distribBaseChange R k B B ((1 : k) ⊗ₜ[R] (comul (R := R) b)) := by
  rw [TensorProduct.comul_tmul, comul_one]
  generalize comul (R := R) b = t
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
/-- Reduction into an integral overring detects both types of characters.
The overring only carries an algebra structure. -/
theorem tests_in_overring [IsLocalRing R] [IsDomain R] [CharZero R] [IsNoetherianRing R]
    [Bialgebra R B] [Algebra R D] [Module.Finite R B] [Module.Free R B]
    [Module.Finite R D] [Module.Free R D]
    (hm : maximalIdeal R = Ideal.span {(5 : R)}) (prime : Prime (5 : R))
    (units : ∀ m : ℕ, ¬5 ∣ m → IsUnit (m : R))
    (j : B →ₐ[R] D) (hinj : Function.Injective j) :
    let k := ResidueField R
    let f := extendMap k j
    (∀ x, IsPrimitiveElem k x → f x = 0 → x = 0) ∧
      (∀ x, IsGroupLikeElem k x → f x = 1 → x = 1) := by
  let k := ResidueField R
  let σ := (Algebra.TensorProduct.includeRight : B →ₐ[R] k ⊗[R] B)
  have hs : Function.Surjective σ := Algebra.TensorProduct.includeRight_surjective B (residue_surjective (R := R))
  let e := AlgebraTensorModule.distribBaseChange R k B B
  have := uniqueDiv_free R B
  have := uniqueDiv_free R D
  have := uniqueDiv_free R (B ⊗[R] B)
  obtain ⟨hp,hg⟩ := Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.character_tests
    prime units j hinj (comulAlgHom R B)
  constructor
  · intro x hx h
    obtain ⟨b,rfl⟩ := hs x
    apply (reduction_zero hm b).mpr (hp _ ((reduction_zero hm _).mp h) ?_)
    apply (reduction_zero hm _).mp
    apply e.injective
    change e ((1 : k) ⊗ₜ[R] (comul b - b ⊗ₜ[R] 1 - 1 ⊗ₜ[R] b)) = e 0
    simp only [tmul_sub, map_sub, map_zero, e, AlgebraTensorModule.distribBaseChange_tmul,
      ← comul_include]
    have hΔ := hx.comul_eq_tmul_add_tmul
    change comul (R := k) ((1 : k) ⊗ₜ[R] b) = 1 ⊗ₜ[k] ((1 : k) ⊗ₜ[R] b) + ((1 : k) ⊗ₜ[R] b) ⊗ₜ[k] 1 at hΔ
    rw [hΔ, ← Algebra.TensorProduct.one_def]
    abel
  · intro x hx h
    obtain ⟨b,rfl⟩ := hs x
    change (1 : k) ⊗ₜ[R] b = 1
    rw [← sub_eq_zero, Algebra.TensorProduct.one_def, ← tmul_sub, reduction_zero hm]
    apply hg
    · apply (reduction_zero hm _).mp
      rw [tmul_sub, ← Algebra.TensorProduct.one_def, sub_eq_zero]
      exact h
    · apply (reduction_zero hm _).mp
      apply e.injective
      change e ((1 : k) ⊗ₜ[R] (comul b - b ⊗ₜ[R] b)) = e 0
      simp only [tmul_sub, map_sub, map_zero, e, AlgebraTensorModule.distribBaseChange_tmul,
        ← comul_include, sub_eq_zero]
      exact hx.comul_eq_tmul_self
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.HopfScalars
