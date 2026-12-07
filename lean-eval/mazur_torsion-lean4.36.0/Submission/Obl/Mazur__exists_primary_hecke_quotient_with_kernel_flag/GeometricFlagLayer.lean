import Submission.Lib.PrimaryHeckeDescent
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GeometricFlagLayer
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.PrimaryHeckeDescent
noncomputable section
variable {ℓ : ℕ} [Fact ℓ.Prime]
private abbrev L := AlgebraicClosure ℚ
/-- A primitive root identifies the additive residue field with the actual
group of roots of unity and intertwines its cyclotomic character. -/
theorem root_character {ζ : L} (hz : IsPrimitiveRoot ζ ℓ) (χ : Galois → ZMod ℓ)
    (hχ : ∀ σ, ζ ^ (χ σ).val = σ ζ) :
    ∃ e : ZMod ℓ ≃+ Additive (rootsOfUnity ℓ L), ∀ σ c,
      ((e (χ σ * c)).toMul.val : L) = σ ((e c).toMul.val : L) := by
  let μ := hz.toRootsOfUnity.val
  have hμ : IsPrimitiveRoot μ ℓ := IsPrimitiveRoot.coe_units_iff.mp hz
  let e := hμ.zmodEquivZPowers.trans (MulEquiv.subgroupCongr hμ.zpowers_eq).toAdditive
  have power (n : ℕ) : ((e (n : ZMod ℓ)).toMul.val : L) = ζ^n := by
    change (((hμ.zmodEquivZPowers (n : ZMod ℓ)).toMul.val : Lˣ) : L) = ζ^n
    rw [hμ.zmodEquivZPowers_apply_natCast]
    rfl
  refine ⟨e,fun σ c ↦ ?_⟩
  have hc : (((χ σ).val * c.val : ℕ) : ZMod ℓ) = χ σ * c := by simp
  rw [← hc, power, pow_mul, hχ, ← map_pow, ← power c.val, ZMod.natCast_zmod_val]
variable {A : AbelianScheme baseQ} (H : AddSubgroup (geometricGroup A)) [Module (ZMod ℓ) H]
/-- Regard a linear subspace of the elementary subgroup as geometric points. -/
def space (S : Submodule (ZMod ℓ) H) : AddSubgroup (geometricGroup A) :=
  S.toAddSubgroup.map H.subtype
theorem mem_space (S : Submodule (ZMod ℓ) H) (x : H) : x.val ∈ space H S ↔ x ∈ S :=
  ⟨fun ⟨y,hy,e⟩ ↦ (Subtype.ext e : y = x) ▸ hy, fun h ↦ ⟨x,h,rfl⟩⟩
theorem space_bot : space H (⊥ : Submodule (ZMod ℓ) H) = ⊥ := by
  change (⊥ : AddSubgroup H).map _ = ⊥
  exact AddSubgroup.map_bot _
theorem space_top : space H (⊤ : Submodule (ZMod ℓ) H) = H := by
  change (⊤ : AddSubgroup H).map _ = H
  rw [← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype]
/-- A character quotient is read off from a linear functional normalized
on its chosen generator, then transported to the ambient geometric group. -/
theorem isLayer_of_line (σ : Galois → H →ₗ[ZMod ℓ] H)
    (hσ : ∀ g x, (σ g x).val = galois A g x.val)
    (S T : Submodule (ZMod ℓ) H) (hS : ∀ g x, x ∈ S → σ g x ∈ S)
    (hT : ∀ g x, x ∈ T → σ g x ∈ T) (v : H) (hv : v ∉ S)
    (hspan : T = S ⊔ Submodule.span (ZMod ℓ) {v})
    (χ : Galois → ZMod ℓ) {ζ : L} (hz : IsPrimitiveRoot ζ ℓ) (hχ : ∀ g, ζ^(χ g).val = g ζ)
    (ev : (∀ g, σ g v - v ∈ S) ∨ ∀ g, σ g v - χ g • v ∈ S) :
    IsLayer ℓ (space H S) (space H T) := by
  have st : S ≤ T := hspan ▸ le_sup_left
  have vt : v ∈ T := (show Submodule.span (ZMod ℓ) {v} ≤ T from hspan ▸ le_sup_right) (Submodule.mem_span_singleton_self v)
  have qv : S.mkQ v ≠ 0 := fun e ↦ hv ((Submodule.Quotient.mk_eq_zero S).mp e)
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one (ZMod ℓ) qv
  let f := d.comp S.mkQ
  have fs (x : H) (hx : x ∈ S) : f x = 0 := by
    change d (S.mkQ x) = 0
    rw [show S.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero]
  have fv : f v = 1 := hd
  have rep (x : H) (hx : x ∈ T) : ∃ y ∈ S, ∃ c : ZMod ℓ, x = y + c • v := by
    obtain ⟨y,hy,z,hz',eqn⟩ := Submodule.mem_sup.mp (hspan ▸ hx)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz'
    exact ⟨y,hy,c,eqn.symm⟩
  have fk (x : T) : f x.val = 0 ↔ x.val ∈ S := by
    refine ⟨?_,fs _⟩
    obtain ⟨y,hy,c,he⟩ := rep x.val x.property
    rw [he,map_add,map_smul,fs y hy,fv,zero_add,smul_eq_mul,mul_one]
    intro hc
    simpa [hc] using hy
  have covariance (g : Galois) (c : ZMod ℓ) (he : σ g v - c • v ∈ S)
      (x : H) (hx : x ∈ T) : f (σ g x) = c * f x := by
    have hv' := fs _ he
    rw [map_sub, map_smul, fv, smul_eq_mul, mul_one, sub_eq_zero] at hv'
    obtain ⟨y,hy,b,rfl⟩ := rep x hx
    rw [map_add, map_smul, map_add, map_add, map_smul, map_smul, fs _ (hS g y hy), fs y hy,
      zero_add, zero_add, hv', fv, smul_eq_mul, smul_eq_mul, mul_one, mul_comm b c]
  let up := T.toAddSubgroup.equivMapOfInjective H.subtype Subtype.val_injective
  let l : space H T →+ ZMod ℓ := (f.comp T.subtype).toAddMonoidHom.comp up.symm.toAddMonoidHom
  have surj : Function.Surjective l := by
    intro c
    refine ⟨up ⟨c • v,T.smul_mem c vt⟩,?_⟩
    change f (up.symm (up _) : T).val = c
    rw [up.symm_apply_apply, map_smul, fv, smul_eq_mul, mul_one]
  have kernel (x : space H T) : l x = 0 ↔ x.val ∈ space H S := by
    obtain ⟨t,rfl⟩ := up.surjective x
    change f (up.symm (up t) : T).val = 0 ↔ t.val.val ∈ space H S
    rw [up.symm_apply_apply, mem_space, fk]
  have action (g : Galois) (c : ZMod ℓ) (he : σ g v - c • v ∈ S)
      (x y : space H T) (hy : y.val = galois A g x.val) : l y = c*l x := by
    obtain ⟨s,rfl⟩ := up.surjective x
    obtain ⟨t,rfl⟩ := up.surjective y
    have hts : t.val = σ g s.val := Subtype.ext (hy.trans (hσ g s.val).symm)
    change f (up.symm (up t) : T).val = c * f (up.symm (up s) : T).val
    rw [up.symm_apply_apply,up.symm_apply_apply,hts,covariance g c he s.val s.property]
  refine ⟨AddSubgroup.map_mono st,?_,?_⟩
  · rintro g _ ⟨x,hx,rfl⟩
    exact ⟨σ g x,hT g x hx,hσ g x⟩
  · rcases ev with tr | cy
    · left
      exact ⟨l,surj,kernel,fun g x y hy ↦ by simpa using action g 1 (by simpa using tr g) x y hy⟩
    · right
      obtain ⟨e,ee⟩ := root_character hz χ hχ
      refine ⟨e.toAddMonoidHom.comp l,e.surjective.comp surj,fun x ↦ ?_,fun g x y hy ↦ ?_⟩
      · exact (map_eq_zero_iff e e.injective).trans (kernel x)
      · change ((e (l y)).toMul.val : L) = g ((e (l x)).toMul.val : L)
        rw [action g (χ g) (cy g) x y hy, ee]
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GeometricFlagLayer
