import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.Lattice
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open TensorProduct Coalgebra Bialgebra
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
private lemma uniqueDiv_of_free (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Free R M] : HasUniqueDiv M where
  nsmul_right_injective {n} hn := by
    intro a b h
    have h' : (n : R) • a = (n : R) • b := by simpa only [Nat.cast_smul_eq_nsmul] using h
    exact (smul_right_injective M (Nat.cast_ne_zero.mpr hn : (n : R) ≠ 0)) h'
private abbrev residue (R : Type*) [CommRing R] := R ⧸ Ideal.span {(5 : R)}
private lemma reduction_eq_zero_iff [Algebra R B] (b : B) :
    (1 : residue R) ⊗ₜ[R] b = 0 ↔ (5 : B) ∣ b := by
  let I := Ideal.span {(5 : R)}
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
  change e (Ideal.Quotient.mk _ b) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]
  simp only [I, Ideal.map_span, Set.image_singleton, map_ofNat, Ideal.mem_span_singleton]
private lemma comul_one_tmul {S : Type*} [CommRing S] [Algebra R S] [Bialgebra R B] (b : B) :
    comul (R := S) ((1:S) ⊗ₜ[R] b) =
      AlgebraTensorModule.distribBaseChange R S B B
        ((1 : S) ⊗ₜ[R] (comul (R := R) b)) := by
  rw [TensorProduct.comul_tmul, comul_one]
  generalize comul (R := R) b = t
  induction t using TensorProduct.inductionOn with
  | tmul b₁ b₂ => rfl
  | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, ih₁, ih₂]
/-- Integral injectivity rules out primitive and group-like elements of the
kernel on the special fiber. This uses the unramified parameter five. -/
theorem special_fiber_character_tests [IsDomain R] [CharZero R] [IsNoetherianRing R]
    [Bialgebra R B] [Bialgebra R A] [Module.Finite R A] [Module.Free R A]
    [Module.Finite R B] [Module.Free R B] (prime : Prime (5 : R))
    (unit : ∀ m : ℕ, ¬5 ∣ m → IsUnit (m : R))
    (φ : B →ₐc[R] A) (hφ : Function.Injective φ) :
    let k := R ⧸ Ideal.span {(5 : R)}
    let f := Bialgebra.TensorProduct.map (BialgHom.id k k) φ
    (∀ x, IsPrimitiveElem k x → f x = 0 → x = 0) ∧
      (∀ g, IsGroupLikeElem k g → f g = 1 → g = 1) := by
  let k := residue R
  let f := Bialgebra.TensorProduct.map (BialgHom.id k k) φ
  have hsurj : Function.Surjective
      (Algebra.TensorProduct.includeRight : B →ₐ[R] k ⊗[R] B) :=
    Algebra.TensorProduct.includeRight_surjective B Ideal.Quotient.mk_surjective
  let d := AlgebraTensorModule.distribBaseChange R k B B
  have := uniqueDiv_of_free R A
  have := uniqueDiv_of_free R B
  have := uniqueDiv_of_free R (B ⊗[R] B)
  obtain ⟨hprim, hgrp⟩ := character_tests prime unit φ.toAlgHom hφ (comulAlgHom R B)
  constructor
  · intro x hx hf
    obtain ⟨b, rfl⟩ := hsurj x
    apply (reduction_eq_zero_iff (R := R) b).mpr
    apply hprim
    · exact (reduction_eq_zero_iff (R := R) (φ b)).mp hf
    · apply (reduction_eq_zero_iff (R := R) _).mp
      apply d.injective
      change d ((1 : k) ⊗ₜ[R] (comul b - b ⊗ₜ[R] 1 - 1 ⊗ₜ[R] b)) = d 0
      simp only [tmul_sub, map_sub, map_zero, d, AlgebraTensorModule.distribBaseChange_tmul,
        ← comul_one_tmul]
      have hh := hx.comul_eq_tmul_add_tmul
      change comul (R := k) ((1 : k) ⊗ₜ[R] b) =
        1 ⊗ₜ[k] ((1 : k) ⊗ₜ[R] b) + ((1 : k) ⊗ₜ[R] b) ⊗ₜ[k] 1 at hh
      rw [hh, ← Algebra.TensorProduct.one_def]
      abel
  · intro g hg hf
    obtain ⟨b, rfl⟩ := hsurj g
    change (1 : k) ⊗ₜ[R] b = 1
    rw [← sub_eq_zero, Algebra.TensorProduct.one_def, ← tmul_sub, reduction_eq_zero_iff]
    apply hgrp
    · apply (reduction_eq_zero_iff (R := R) (φ b - 1)).mp
      rw [tmul_sub, ← Algebra.TensorProduct.one_def, sub_eq_zero]
      exact hf
    · apply (reduction_eq_zero_iff (R := R) _).mp
      apply d.injective
      change d ((1 : k) ⊗ₜ[R] (comul b - b ⊗ₜ[R] b)) = d 0
      simp only [tmul_sub, map_sub, map_zero, d, AlgebraTensorModule.distribBaseChange_tmul,
        ← comul_one_tmul, sub_eq_zero]
      exact hg.comul_eq_tmul_self
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
