import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PrimaryReduction
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.TorusCharacters
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PrimaryCharacters
universe u
open CategoryTheory PrimaryDivisible
noncomputable section
variable {k : Type u} [Field k] {ℓ : ℕ}
variable {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
/-- Bounded ℓ-primary characters of a lattice. -/
abbrev Chars (k : Type*) [Field k] (ℓ : ℕ) (X : Type*) [AddCommGroup X] :=
  CommGroup.primaryComponent (Multiplicative X →* kˣ) ℓ
/-- Restriction of a primary character. -/
def restrict (k : Type u) [Field k] (ℓ : ℕ) (f : X →+ Y) : Chars k ℓ Y →* Chars k ℓ X :=
  onTorsion (TorusCharacters.onPoints k f.toMultiplicative) ℓ
private theorem uniform_order {G H : Type*} [Group G] [CommGroup H] [Group.FG G] (χ : G →* H)
    (hx : ∀ x, χ x ∈ CommGroup.primaryComponent H ℓ) : χ ∈ CommGroup.primaryComponent (G →* H) ℓ := by
  classical
  choose n hn using (fun x ↦ CommGroup.mem_primaryComponent.mp (hx x))
  obtain ⟨_,S,_,hS⟩ := Group.fg_iff'.mp ‹Group.FG G›
  let N := S.sup n
  let h := (powMonoidHom (α := H) (ℓ^N)).comp χ
  have e : (⊤ : Subgroup G) ≤ h.ker := by
    rw [← hS,Subgroup.closure_le]
    intro x hSx
    obtain ⟨m,hm⟩ := Nat.pow_dvd_pow ℓ (Finset.le_sup (f := n) (show x ∈ S from hSx))
    change (χ x)^(ℓ^N) = 1
    rw [show ℓ^N = _ from hm,pow_mul,hn,one_pow]
  exact ⟨N,MonoidHom.ext fun x ↦ (MonoidHom.pow_apply ..).trans (e (Subgroup.mem_top x))⟩
private theorem unit_roots [IsAlgClosed k] (n : ℕ) (hn : n ≠ 0) : Function.Surjective (fun x : kˣ ↦ x^n) := by
  intro x
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) (Nat.pos_of_ne_zero hn)
  have hy' : y ≠ 0 := by
    rintro rfl
    exact x.ne_zero (hy.symm.trans (zero_pow hn))
  exact ⟨Units.mk0 y hy',Units.ext hy⟩
/-- A primary character on any sublattice extends as a primary character of the
ambient finitely generated lattice, including nonsaturated sublattices. -/
theorem restrict_surjective [IsAlgClosed k] (hℓ : ℓ.Prime) [Module.Finite ℤ Y] (f : X →+ Y)
    (hi : Function.Injective f) : Function.Surjective (restrict k ℓ f) := by
  let T := CommGroup.primaryComponent kˣ ℓ
  let : DivisibleBy (Additive T) ℕ := divisibleByOfSMulRightSurj _ _ fun {m} hm a ↦ by
    obtain ⟨y,hy⟩ := component_surjective hℓ (unit_roots (k := k) ℓ hℓ.ne_zero) m hm a.toMul
    exact ⟨.ofMul y,congrArg Additive.ofMul hy⟩
  let := AddGroup.divisibleByIntOfDivisibleByNat (Additive T)
  let i := AddCommGrpCat.ofHom f
  have : Mono i := (AddCommGrpCat.mono_iff_injective _).mpr hi
  intro x
  obtain ⟨n,hn⟩ := x.prop
  let χ := x.val.codRestrict T fun u ↦ ⟨n, (MonoidHom.pow_apply x.val _ u).symm.trans (DFunLike.congr_fun hn u)⟩
  let a := AddCommGrpCat.ofHom χ.toAdditiveRight
  let b := Injective.factorThru a i
  let ψ : Multiplicative Y →* T := MonoidHom.toAdditive.symm b.hom
  let z := T.subtype.comp ψ
  have : Group.FG (Multiplicative Y) := AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp inferInstance)
  refine ⟨⟨z,uniform_order z (fun t ↦ (ψ t).prop)⟩,Subtype.ext (MonoidHom.ext fun t ↦ ?_)⟩
  exact congrArg (fun v : Additive T ↦ (v.toMul : kˣ)) (DFunLike.congr_fun
    (congrArg AddCommGrpCat.Hom.hom (Injective.comp_factorThru a i)) t.toAdd)
/-- Primary characters separate lattice points away from the residue characteristic. -/
theorem separates [IsAlgClosed k] (hℓ : ℓ.Prime) [NeZero (ℓ : k)] [Module.Free ℤ X]
    (x : X) (hx : ∀ χ : Chars k ℓ X, χ.val (.ofAdd x) = 1) : x = 0 := by
  classical
  let b := Module.Free.chooseBasis ℤ X
  apply b.repr.injective
  ext i
  rw [map_zero,Finsupp.zero_apply]
  by_contra hz
  let t := b.repr x i
  let n := t.natAbs
  let m := ℓ^n
  have hm : m ≠ 0 := pow_ne_zero n hℓ.ne_zero
  have : NeZero (m : k) := ⟨by change (↑(ℓ^n) : k) ≠ 0; rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m
  let prim := hζ.isUnit_unit hm
  let w : rootsOfUnity m k := ⟨_,prim.pow_eq_one⟩
  let γ : Multiplicative X →* rootsOfUnity m k := {
    toFun v := w^(b.repr v.toAdd i)
    map_one' := by change w^(b.repr 0 i) = 1; simp
    map_mul' u v := by
      change w^(b.repr (u.toAdd+v.toAdd) i) = w^_ * w^_
      rw [map_add,Finsupp.add_apply,zpow_add] }
  let χ := (rootsOfUnity m k).subtype.comp γ
  let a : Chars k ℓ X := ⟨χ,n,MonoidHom.ext fun u ↦ (MonoidHom.pow_apply ..).trans (γ u).prop⟩
  have e : (w.val)^t = 1 := hx a
  have he := Int.natCast_dvd.mp ((prim.zpow_eq_one_iff_dvd t).mp e)
  exact (Nat.not_le_of_gt (Nat.lt_pow_self (n := n) hℓ.one_lt)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) he)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PrimaryCharacters
