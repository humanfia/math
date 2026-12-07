import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PrimaryDivisible
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PrimaryDivisible
noncomputable section
variable {G H : Type*} [CommGroup G] [CommGroup H] {ℓ : ℕ}
/-- The primary torsion of a finite-index, ℓ-divisible subgroup is intrinsic to the ambient group. -/
def finiteIndexPrimary (hℓ : ℓ.Prime) (U : Subgroup G) [U.FiniteIndex]
    (hu : Function.Surjective (fun a : U ↦ a^ℓ)) : primary G ℓ ≃* CommGroup.primaryComponent U ℓ := by
  have memU (x : primary G ℓ) : x.val.val ∈ U := by
    obtain ⟨k,hk⟩ := stabilizes_of_bounded hℓ U hu U.index_ne_zero U.pow_index_mem
    obtain ⟨z,rfl⟩ := primary_surjective hℓ hk U.index U.index_ne_zero x
    exact U.pow_index_mem z.val.val
  have memP (u : U) : u.val ∈ part G ℓ := mem_part.mpr fun n ↦ by
    obtain ⟨a,ha⟩ := power_surj hu n u
    exact ⟨a.val,congrArg Subtype.val ha⟩
  exact {
    toFun x := ⟨⟨x.val.val,memU x⟩, by
      obtain ⟨n,hx⟩ := x.prop
      exact ⟨n,Subtype.ext (congrArg (fun z : part G ℓ ↦ z.val) hx)⟩⟩
    invFun y := ⟨⟨y.val.val,memP y.val⟩, by
      obtain ⟨n,hy⟩ := y.prop
      exact ⟨n,Subtype.ext (congrArg (fun z : U ↦ z.val) hy)⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl }
@[simp] theorem finiteIndexPrimary_val (hℓ : ℓ.Prime) (U : Subgroup G) [U.FiniteIndex]
    (hu : Function.Surjective (fun a : U ↦ a^ℓ)) (x : primary G ℓ) :
    (finiteIndexPrimary hℓ U hu x).val.val = x.val.val := rfl
def onTorsion (r : G →* H) (ℓ : ℕ) :
    CommGroup.primaryComponent G ℓ →* CommGroup.primaryComponent H ℓ :=
  (r.comp (CommGroup.primaryComponent G ℓ).subtype).codRestrict _ fun x ↦
    x.prop.imp fun _ hx ↦ (map_pow r x.val _).symm.trans ((congrArg r hx).trans (map_one r))
/-- Transport of primary torsion across a multiplicative equivalence. -/
def torsionCongr (e : G ≃* H) (ℓ : ℕ) : CommGroup.primaryComponent G ℓ ≃* CommGroup.primaryComponent H ℓ where
  toFun := onTorsion e.toMonoidHom ℓ
  invFun := onTorsion e.symm.toMonoidHom ℓ
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_mul' := (onTorsion e.toMonoidHom ℓ).map_mul
/-- Transport of the infinitely divisible primary torsion. -/
def primaryCongr (e : G ≃* H) (ℓ : ℕ) : primary G ℓ ≃* primary H ℓ where
  toFun := mapPrimary e.toMonoidHom ℓ
  invFun := mapPrimary e.symm.toMonoidHom ℓ
  left_inv x := Subtype.ext (Subtype.ext (e.symm_apply_apply x.val.val))
  right_inv x := Subtype.ext (Subtype.ext (e.apply_symm_apply x.val.val))
  map_mul' := (mapPrimary e.toMonoidHom ℓ).map_mul
private theorem pow_inj (hi : Function.Injective (fun a : G ↦ a^ℓ)) (n : ℕ) :
    Function.Injective (fun a : G ↦ a^(ℓ^n)) := by
  induction n with
  | zero => intro x y h; simpa using h
  | succ n ih =>
    intro x y h
    change x^(ℓ^(n+1)) = y^(ℓ^(n+1)) at h
    rw [pow_succ ℓ n,pow_mul,pow_mul] at h
    exact ih (hi h)
/-- A surjection with uniquely ℓ-divisible kernel is an isomorphism on ℓ-primary torsion. -/
theorem bijective_onTorsion (r : G →* H) (hr : Function.Surjective r)
    (hb : Function.Bijective (fun a : r.ker ↦ a^ℓ)) : Function.Bijective (onTorsion r ℓ) := by
  constructor
  · apply (onTorsion r ℓ).ker_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro x hx
    change (onTorsion r ℓ) x = 1 at hx
    let u : r.ker := ⟨x.val,congrArg Subtype.val hx⟩
    obtain ⟨n,hn⟩ := x.prop
    have h : u^(ℓ^n) = (1 : r.ker)^(ℓ^n) := by rw [one_pow]; exact Subtype.ext hn
    change x = 1
    apply Subtype.ext
    exact congrArg (fun z : r.ker ↦ z.val) (pow_inj hb.1 n h)
  · intro y
    obtain ⟨n,hn⟩ := y.prop
    obtain ⟨x,hx⟩ := hr y.val
    let t : r.ker := ⟨x^(ℓ^n),by change r _ = 1; rw [map_pow,hx,hn]⟩
    obtain ⟨v,hv⟩ := power_surj hb.2 n t
    exact ⟨⟨x/v.val,n,by rw [div_pow,show v.val^(ℓ^n) = x^(ℓ^n) from congrArg Subtype.val hv,div_self']⟩,
      Subtype.ext (by change r (x/v.val) = y.val; rw [map_div,v.prop,div_one,hx])⟩
variable (r : G →* H) (U : Subgroup H)
private abbrev restricted : U.comap r →* U :=
  (r.comp (U.comap r).subtype).codRestrict U fun x ↦ x.prop
private theorem restricted_onto (hr : Function.Surjective r) : Function.Surjective (restricted r U) := by
  intro y
  obtain ⟨x,hx⟩ := hr y.val
  exact ⟨⟨x,show r x ∈ U from hx ▸ y.prop⟩,Subtype.ext hx⟩
private def restrictedKer : (restricted r U).ker ≃* r.ker where
  toFun x := ⟨x.val.val,congrArg Subtype.val x.prop⟩
  invFun y := ⟨⟨y.val,show r y.val ∈ U from y.prop ▸ U.one_mem⟩,Subtype.ext y.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
theorem restricted_power (hr : Function.Surjective r)
    (hker : Function.Surjective (fun a : r.ker ↦ a^ℓ)) (hu : Function.Surjective (fun a : U ↦ a^ℓ)) :
    Function.Surjective (fun a : U.comap r ↦ a^ℓ) := by
  let t := restricted r U
  intro x
  obtain ⟨b,hb⟩ := hu (t x)
  obtain ⟨y,hy⟩ := restricted_onto r U hr b
  let v : r.ker := ⟨x.val/y.val^ℓ,by
    change r (x.val/y.val^ℓ) = 1
    rw [map_div,map_pow,show r y.val = b.val from congrArg Subtype.val hy,
      show b.val^ℓ = r x.val from congrArg Subtype.val hb,div_self']⟩
  obtain ⟨a,ha⟩ := hker v
  refine ⟨((restrictedKer r U).symm a).val * y,Subtype.ext ?_⟩
  change (a.val*y.val)^ℓ = x.val
  rw [mul_pow,show a.val^ℓ = x.val/y.val^ℓ from congrArg Subtype.val ha,div_mul_cancel]
/-- Reduction identifies the intrinsic primary torsion with the primary torsion
on a finite-index divisible subgroup of the special fiber. -/
def reductionEquiv (hℓ : ℓ.Prime) [U.FiniteIndex] (hr : Function.Surjective r)
    (hker : Function.Bijective (fun a : r.ker ↦ a^ℓ)) (hu : Function.Surjective (fun a : U ↦ a^ℓ)) :
    primary G ℓ ≃* CommGroup.primaryComponent U ℓ := by
  let t := restricted r U
  let e := restrictedKer r U
  have hp : Function.Bijective (fun a : t.ker ↦ a^ℓ) :=
    by
      have eq : (e.symm ∘ (fun a : r.ker ↦ a^ℓ) ∘ e) = (fun a : t.ker ↦ a^ℓ) :=
        funext fun a ↦ by simp
      exact eq ▸ (e.symm.bijective.comp (hker.comp e.bijective))
  exact (finiteIndexPrimary hℓ (U.comap r) (restricted_power r U hr hker.2 hu)).trans
    (MulEquiv.ofBijective (onTorsion t ℓ) (bijective_onTorsion t (restricted_onto r U hr) hp))
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PrimaryDivisible
