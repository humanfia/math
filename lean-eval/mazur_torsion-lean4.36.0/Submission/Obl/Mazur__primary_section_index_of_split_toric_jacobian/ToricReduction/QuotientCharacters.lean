import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PrimaryCharacters
import Submission.Lib.EisensteinWeakDescent.IsogenyIndices
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.QuotientCharacters
universe u
open PrimaryCharacters
noncomputable section
variable {k X : Type u} [Field k] [AddCommGroup X] {ℓ : ℕ}
variable {B : Type*} [CommGroup B] (q : Chars k ℓ X →* B)
/-- Characters of the ambient torus that annihilate the kernel on primary points. -/
def lattice : Submodule ℤ X := AddSubgroup.toIntSubmodule {
  carrier := {x | ∀ χ, q χ = 1 → χ.val (Multiplicative.ofAdd x) = 1}
  zero_mem' := fun χ _ ↦ χ.val.map_one
  add_mem' := by
    intro x y hx hy χ hχ
    change χ.val (Multiplicative.ofAdd x * Multiplicative.ofAdd y) = 1
    rw [map_mul,hx χ hχ,hy χ hχ,one_mul]
  neg_mem' := by
    intro x hx χ hχ
    change χ.val (Multiplicative.ofAdd x)⁻¹ = 1
    rw [map_inv,hx χ hχ,inv_one] }
private abbrev res := restrict k ℓ (lattice q).subtype.toAddMonoidHom
private theorem ker_le : q.ker ≤ (res q).ker := by
  intro χ hχ
  apply Subtype.ext
  exact MonoidHom.ext fun x ↦ x.toAdd.prop χ hχ
/-- The restriction to the annihilator factors through the given surjection. -/
def comparison (hq : Function.Surjective q) : B →* Chars k ℓ (lattice q) :=
  (QuotientGroup.lift q.ker (res q) (ker_le q)).comp
    (QuotientGroup.quotientKerEquivOfSurjective q hq).symm.toMonoidHom
theorem comparison_apply (hq : Function.Surjective q) (χ : Chars k ℓ X) :
    comparison q hq (q χ) = res q χ := by
  let e := QuotientGroup.quotientKerEquivOfSurjective q hq
  change QuotientGroup.lift q.ker (res q) (ker_le q) (e.symm (e (QuotientGroup.mk' q.ker χ))) = _
  rw [e.symm_apply_apply]
  rfl
theorem comparison_surjective [IsAlgClosed k] (hℓ : ℓ.Prime) [Module.Finite ℤ X]
    (hq : Function.Surjective q) : Function.Surjective (comparison q hq) := by
  intro a
  obtain ⟨x,hx⟩ := restrict_surjective (k := k) hℓ (lattice q).subtype.toAddMonoidHom Subtype.val_injective a
  exact ⟨q x,(comparison_apply q hq x).trans hx⟩
variable (E : X →ₗ[ℤ] X) (s : B →* Chars k ℓ X)
  (hE : ∀ χ, s (q χ) = restrict k ℓ E.toAddMonoidHom χ)
include hE in
theorem range_le : E.range ≤ lattice q := by
  rintro _ ⟨x,rfl⟩ χ hχ
  have eq := (hE χ).symm.trans ((congrArg s hχ).trans s.map_one)
  exact congrArg (fun a : Chars k ℓ X ↦ a.val (Multiplicative.ofAdd x)) eq
include hE in
theorem finite_ker_comparison (hq : Function.Surjective q) [Finite s.ker] :
    Finite (comparison q hq).ker := by
  have le : (comparison q hq).ker ≤ s.ker := by
    intro b hb
    obtain ⟨χ,rfl⟩ := hq b
    change comparison q hq (q χ) = 1 at hb
    rw [comparison_apply] at hb
    change s (q χ) = 1
    rw [hE]
    apply Subtype.ext
    exact MonoidHom.ext fun x ↦ congrArg (fun a : Chars k ℓ (lattice q) ↦ a.val
      (Multiplicative.ofAdd ⟨E x.toAdd,range_le q E s hE ⟨_,rfl⟩⟩)) hb
  exact Finite.of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)
include hE in
/-- The projector acts as multiplication by its denominator on the annihilator. -/
theorem projector_on_lattice [IsAlgClosed k] [NeZero (ℓ : k)] [Module.Free ℤ X] (hℓ : ℓ.Prime) {m : ℕ}
    (hm : ∀ b, q (s b) = b^m) (y : lattice q) : E y.val = m • y.val := by
  apply sub_eq_zero.mp
  apply separates (k := k) hℓ
  intro χ
  let a := restrict k ℓ E.toAddMonoidHom χ / χ^m
  have ha : q a = 1 := by
    change q (restrict k ℓ E.toAddMonoidHom χ / χ^m) = 1
    rw [map_div,← hE,hm,map_pow,div_self']
  have hy := y.prop a ha
  change χ.val (Multiplicative.ofAdd (E y.val) / (Multiplicative.ofAdd y.val)^m) = 1
  rw [map_div,map_pow]
  exact hy
include hE in
/-- The annihilator has the rank of the integral projector's image. -/
theorem finrank_lattice [IsAlgClosed k] [NeZero (ℓ : k)] [Module.Free ℤ X] [Module.Finite ℤ X]
    (hℓ : ℓ.Prime) {m : ℕ} (hm : m ≠ 0) (ret : ∀ b, q (s b) = b^m) :
    Module.finrank ℤ (lattice q) = Module.finrank ℤ E.range := by
  apply le_antisymm _ (Submodule.finrank_mono (range_le q E s hE))
  let f := E.rangeRestrict.comp (lattice q).subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro x y he
  have eq : E x.val = E y.val := congrArg Subtype.val he
  rw [projector_on_lattice q E s hE hℓ ret,projector_on_lattice q E s hE hℓ ret] at eq
  exact Subtype.ext (smul_right_injective X (Int.natCast_ne_zero.mpr hm) (by simpa only [Nat.cast_smul_eq_nsmul] using eq))
variable {C : Type*} [CommRing C] (c : C →+* Module.End ℤ X)
  (d : C → B →* B)
  (eqv : ∀ t χ, q (restrict k ℓ (c t).toAddMonoidHom χ) = d t (q χ))
include eqv in
theorem stable (t : C) (y : X) (hy : y ∈ lattice q) : c t y ∈ lattice q := by
  intro χ hχ
  exact hy (restrict k ℓ (c t).toAddMonoidHom χ) (by rw [eqv,hχ,map_one])
/-- The induced action of the commutative operators on the quotient lattice. -/
def action : C →+* Module.End ℤ (lattice q) where
  toFun t := (c t).restrict (p := lattice q) (q := lattice q) (stable q c d eqv t)
  map_one' := LinearMap.ext fun y ↦ Subtype.ext (DFunLike.congr_fun c.map_one y.val)
  map_mul' t u := LinearMap.ext fun y ↦ Subtype.ext (DFunLike.congr_fun (c.map_mul t u) y.val)
  map_zero' := LinearMap.ext fun y ↦ Subtype.ext (DFunLike.congr_fun c.map_zero y.val)
  map_add' t u := LinearMap.ext fun y ↦ Subtype.ext (DFunLike.congr_fun (c.map_add t u) y.val)
include eqv in
theorem action_zero [IsAlgClosed k] [NeZero (ℓ : k)] [Module.Free ℤ X]
    (hℓ : ℓ.Prime) (t : C) (hz : d t = 1) : action q c d eqv t = 0 := by
  ext y : 1
  apply Subtype.ext
  apply separates (k := k) hℓ
  intro χ
  exact y.prop (restrict k ℓ (c t).toAddMonoidHom χ) (by rw [eqv,hz]; rfl)
include eqv in
theorem comparison_equivariant (hq : Function.Surjective q) (t : C) (b : B) :
    comparison q hq (d t b) = restrict k ℓ (action q c d eqv t).toAddMonoidHom (comparison q hq b) := by
  obtain ⟨χ,rfl⟩ := hq b
  rw [← eqv,comparison_apply,comparison_apply]
  rfl
/-- A surjection with finite kernel preserves kernel orders of commuting surjective endomorphisms. -/
theorem card_ker_of_isogeny {B H : Type*} [CommGroup B] [CommGroup H]
    (j : B →* H) (hj : Function.Surjective j) [Finite j.ker]
    (f : B →* B) (g : H →* H) (hf : Function.Surjective f) (he : ∀ x, j (f x) = g (j x)) :
    Nat.card f.ker = Nat.card g.ker := by
  have eq : j.comp f = g.comp j := MonoidHom.ext he
  have u := Submission.Lib.EisensteinWeakDescent.IsogenyIndices.card_ker_comp f j
  have v := Submission.Lib.EisensteinWeakDescent.IsogenyIndices.card_ker_comp j g
  rw [MonoidHom.range_eq_top.mpr hf,inf_top_eq,eq] at u
  rw [MonoidHom.range_eq_top.mpr hj,inf_top_eq] at v
  exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := j.ker)) ((Nat.mul_comm ..).trans (u.trans v.symm))
/-- If a lattice cokernel is killed by a power of ℓ, its full torus kernel consists of
primary characters, and has order equal to the lattice index. -/
theorem card_ker_restrict [IsAlgClosed k] [NeZero (ℓ : k)] (f : X →+ X)
    [f.toMultiplicative.range.FiniteIndex] {n : ℕ}
    (hn : Monoid.exponent (Multiplicative X ⧸ f.toMultiplicative.range) ∣ ℓ^n) :
    Nat.card (restrict k ℓ f).ker = f.toMultiplicative.range.index := by
  let V := f.toMultiplicative.range
  let h := TorusCharacters.onPoints k f.toMultiplicative
  have tors (χ : h.ker) : χ.val ∈ CommGroup.primaryComponent (Multiplicative X →* kˣ) ℓ := by
    refine ⟨n,MonoidHom.ext fun x ↦ ?_⟩
    have hx : x^(ℓ^n) ∈ V := (QuotientGroup.eq_one_iff _).mp ((QuotientGroup.mk' V).map_pow x _ |>.trans
      (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hn (QuotientGroup.mk' V x)))
    obtain ⟨y,hy⟩ := hx
    exact (MonoidHom.pow_apply ..).trans ((χ.val.map_pow x _).symm.trans ((congrArg χ.val hy.symm).trans
      (DFunLike.congr_fun (show h χ.val = 1 from χ.prop) y)))
  let e : (restrict k ℓ f).ker ≃ h.ker := {
    toFun x := ⟨x.val.val,congrArg Subtype.val x.prop⟩
    invFun y := ⟨⟨y.val,tors y⟩,Subtype.ext y.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have : NeZero (Monoid.exponent (Multiplicative X ⧸ V) : k) := ⟨fun hz ↦ by
    obtain ⟨r,hr⟩ := hn
    have eq := congrArg (Nat.cast (R := k)) hr
    rw [Nat.cast_pow,Nat.cast_mul,hz,zero_mul] at eq
    exact pow_ne_zero n (NeZero.ne (ℓ:k)) eq⟩
  exact (Nat.card_congr e).trans (TorusCharacters.card_kernel k f.toMultiplicative)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.QuotientCharacters
