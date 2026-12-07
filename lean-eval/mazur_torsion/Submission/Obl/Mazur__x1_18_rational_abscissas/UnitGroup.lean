import Mathlib
namespace Submission.Obl.Mazur__x1_18_rational_abscissas
open NumberField
noncomputable section
abbrev CubeQuot (G : Type*) [CommGroup G] := G ⧸ (powMonoidHom (α := G) 3).range
abbrev classOf {G : Type*} [CommGroup G] : G →* CubeQuot G :=
  QuotientGroup.mk' _
theorem class_cube {G : Type*} [CommGroup G] (q : CubeQuot G) : q^3 = 1 := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ q
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩
def modThree (e : ℤ) : Fin 3 := ⟨(e%3).toNat, by omega⟩
theorem pow_modThree {G : Type*} [CommGroup G] (q : CubeQuot G) (e : ℤ) :
    q^(modThree e).val = q^e := by
  rw [← zpow_natCast, show ((modThree e).val : ℤ) = e%3 by dsimp [modThree]; omega]
  have h : q^(3*(e/3)) = 1 := by rw [zpow_mul]; simp [class_cube]
  rw [← mul_one (q^(e%3)), ← h, ← zpow_add]
  congr 1
  omega
theorem unit_cube_bound (K : Type*) [Field K] [NumberField K] :
    Finite (CubeQuot (𝓞 K)ˣ) ∧ Nat.card (CubeQuot (𝓞 K)ˣ) ≤ 3*3^(NumberField.Units.rank K) := by
  classical
  obtain ⟨ζ,hζ⟩ := exists_zpow_surjective (NumberField.Units.torsion K)
  let f (e : Fin 3 × (Fin (NumberField.Units.rank K) → Fin 3)) : CubeQuot (𝓞 K)ˣ :=
    classOf (ζ : (𝓞 K)ˣ)^e.1.val * ∏ j, classOf (NumberField.Units.fundSystem K j)^(e.2 j).val
  have hsur : Function.Surjective f := by
    intro q
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨⟨ξ,w⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
    obtain ⟨e,rfl⟩ := hζ ξ
    refine ⟨⟨modThree e, fun i => modThree (w i)⟩,?_⟩
    change _ = classOf u
    rw [hu]
    simp [f,pow_modThree]
  refine ⟨Finite.of_surjective f hsur, ?_⟩
  simpa [Nat.card_prod,Nat.card_fun] using Nat.card_le_card_of_surjective f hsur
abbrev UnitExponents := Fin 3 × Fin 3 × Fin 3
def classProduct {G : Type*} [CommGroup G] (a b c : CubeQuot G) (i : UnitExponents) :
    CubeQuot G := a^i.1.val * b^i.2.1.val * c^i.2.2.val
theorem classProduct_injective {G : Type*} [CommGroup G] {a b c : CubeQuot G}
    (h : ∀ u, classProduct a b c u = 1 → u.1 = 0 ∧ u.2.1 = 0 ∧ u.2.2 = 0) :
    Function.Injective (classProduct a b c) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ he
  let diff (i j : Fin 3) := modThree ((i.val : ℤ) - j.val)
  have hd : classProduct a b c (diff i i', diff j j', diff k k') = 1 := by
    simpa [classProduct,diff,pow_modThree,zpow_sub,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
      div_eq_one.mpr he
  obtain ⟨h1,h2,h3⟩ := h _ hd
  have deq (i j : Fin 3) (hij : diff i j = 0) : i=j := by
    apply Fin.ext
    have hh := congrArg Fin.val hij
    change (((i.val : ℤ)-j.val)%3).toNat = 0 at hh
    omega
  rw [deq i i' h1,deq j j' h2,deq k k' h3]
end
end Submission.Obl.Mazur__x1_18_rational_abscissas
