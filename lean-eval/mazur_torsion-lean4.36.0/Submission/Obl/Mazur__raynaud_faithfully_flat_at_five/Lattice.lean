import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.GroupLike
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open TensorProduct
open scoped Pointwise
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
/-- Artin--Rees bounds the denominators introduced by an injective map into a
finite coordinate algebra, even when its source has smaller rank. -/
theorem exists_divisibilityBound [IsNoetherianRing R] [Module.Finite R A]
    (φ : B →ₐ[R] A) (hφ : Function.Injective φ) : ∃ c, DivisibilityBound φ.toRingHom c := by
  let I := Ideal.span {(5 : R)}
  let N := LinearMap.range φ.toLinearMap
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I N
  refine ⟨c, fun n b h ↦ ?_⟩
  obtain ⟨a, ha⟩ := h
  have hmem : φ b ∈ (I ^ (c+n) • ⊤ : Submodule R A) ⊓ N := by
    refine ⟨?_, ⟨b, rfl⟩⟩
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    refine ⟨a, trivial, ?_⟩
    change (5 : R)^(c+n) • a = φ b
    rw [Algebra.smul_def, map_pow, map_ofNat]
    exact ha.symm
  rw [hc _ (by omega), Nat.add_sub_cancel_left] at hmem
  replace hmem := (smul_mono_right (I^n) inf_le_right : _ ≤ I^n • N) hmem
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hmem
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hmem
  exact ⟨v, hφ (by simpa [Algebra.smul_def, map_ofNat] using hv.symm)⟩
/-- Detect divisibility of a pure square tensor using a diagonal coordinate
in a basis of the tensor product. -/
theorem dvd_of_dvd_tmul_self [Module.Free R B] [Module.Finite R B] (hp : Prime (5 : R))
    (b : B) (h : (5 : B ⊗[R] B) ∣ b ⊗ₜ[R] b) : (5 : B) ∣ b := by
  classical
  let β := Module.Free.chooseBasis R B
  let γ := β.tensorProduct β
  obtain ⟨v, hv⟩ := h
  have hv' : b ⊗ₜ[R] b = (5 : R) • v := by simpa only [Algebra.smul_def, map_pow, map_ofNat] using hv
  have hi (i) : (5 : R) ∣ β.repr b i := by
    have he := congrArg (fun t ↦ γ.repr t (i,i)) hv'
    simp only [γ, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, map_smul,
      Finsupp.smul_apply] at he
    exact (hp.dvd_mul.mp ⟨γ.repr v (i,i), he⟩).elim id id
  choose z hz using hi
  refine ⟨∑ i, z i • β i, ?_⟩
  rw [← show (5 : R) • (∑ i, z i • β i) = 5 * ∑ i, z i • β i by simp only [Algebra.smul_def, map_ofNat],
    Finset.smul_sum]
  conv_lhs => rw [← β.sum_repr b]
  simp_rw [smul_smul, ← hz]
/-- The primitive and multiplicative tests for reduction of an injective
homomorphism of finite free coordinate algebras. -/
theorem character_tests [IsNoetherianRing R] [Module.Finite R A]
    [Module.Free R B] [Module.Finite R B] [HasUniqueDiv A] [HasUniqueDiv B]
    [HasUniqueDiv (B ⊗[R] B)] (prime : Prime (5 : R))
    (unit : ∀ m : ℕ, ¬5 ∣ m → IsUnit (m : R))
    (φ : B →ₐ[R] A) (hφ : Function.Injective φ) (Δ : B →ₐ[R] B ⊗[R] B) :
    (∀ b : B, (5 : A) ∣ φ b →
      (5 : B ⊗[R] B) ∣ Δ b - b ⊗ₜ[R] 1 - 1 ⊗ₜ[R] b → (5 : B) ∣ b) ∧
    (∀ b : B, (5 : A) ∣ φ b - 1 →
      (5 : B ⊗[R] B) ∣ Δ b - b ⊗ₜ[R] b → (5 : B) ∣ b - 1) := by
  obtain ⟨c, hc⟩ := exists_divisibilityBound φ hφ
  have huB (m : ℕ) (hm : ¬5 ∣ m) : IsUnit (m : B) := by
    simpa only [map_natCast] using (unit m hm).map (algebraMap R B)
  have huD (m : ℕ) (hm : ¬5 ∣ m) : IsUnit (m : B ⊗[R] B) := by
    simpa only [map_natCast] using (unit m hm).map (algebraMap R (B ⊗[R] B))
  let l := (Algebra.TensorProduct.includeLeft (S := R) (R := R) (A := B) (B := B)).toRingHom
  let r := (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := B)).toRingHom
  have hmul (b : B) : l b * r b = b ⊗ₜ[R] b := by
    change (b ⊗ₜ[R] 1) * (1 ⊗ₜ[R] b) = _
    simp
  have tensor (b : B) (h : (5 : B ⊗[R] B) ∣ l b * r b) : (5 : B) ∣ b :=
    dvd_of_dvd_tmul_self prime b (hmul b ▸ h)
  constructor
  · intro b hb he
    exact five_dvd_of_primitive huB huD Δ.toRingHom l r tensor b (hc.boundedFifths hb) he
  · intro b hb he
    exact five_dvd_of_groupLike huB huD Δ.toRingHom l r tensor φ.toRingHom c hc b
      (by rw [hmul]; exact he) hb
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
