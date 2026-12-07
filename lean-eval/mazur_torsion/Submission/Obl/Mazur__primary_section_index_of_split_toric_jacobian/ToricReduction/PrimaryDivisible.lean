import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.EndomorphismIndex
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PrimaryDivisible
noncomputable section
variable {G H : Type*} [CommGroup G] [CommGroup H] {ℓ : ℕ}
/-- The intersection of all power images is functorial even before showing that
multiplication by ℓ is surjective on it. -/
def part (G : Type*) [CommGroup G] (ℓ : ℕ) : Subgroup G :=
  ⨅ n : ℕ, (powMonoidHom (α := G) (ℓ^n)).range
theorem mem_part {x : G} : x ∈ part G ℓ ↔ ∀ n : ℕ, ∃ y : G, y^(ℓ^n) = x :=
  Subgroup.mem_iInf
theorem map_mem (f : G →* H) {x : G} (hx : x ∈ part G ℓ) : f x ∈ part H ℓ :=
  mem_part.mpr fun n ↦ by
    obtain ⟨y,rfl⟩ := mem_part.mp hx n
    exact ⟨f y,(map_pow f y _).symm⟩
def map (f : G →* H) (ℓ : ℕ) : part G ℓ →* part H ℓ :=
  (f.comp (part G ℓ).subtype).codRestrict _ fun x ↦ map_mem f x.prop
theorem power_surj {A : Type*} [CommGroup A] (h : Function.Surjective (fun a : A ↦ a^ℓ)) (n : ℕ) :
    Function.Surjective (fun a : A ↦ a^(ℓ^n)) := by
  induction n with
  | zero => intro x; exact ⟨x,by simp⟩
  | succ n ih =>
    intro x
    obtain ⟨y,rfl⟩ := h x
    obtain ⟨z,rfl⟩ := ih y
    exact ⟨z,by change z^(ℓ^(n+1)) = (z^(ℓ^n))^ℓ; rw [pow_succ ℓ n,pow_mul]⟩
/-- An ℓ-divisible subgroup of bounded coexponent forces the power images
to stabilize. The prime-to-ℓ part of the coexponent is harmless. -/
theorem stabilizes_of_bounded (hℓ : ℓ.Prime) (U : Subgroup G)
    (hu : Function.Surjective (fun a : U ↦ a^ℓ)) {m : ℕ} (hm : m ≠ 0) (bound : ∀ x : G, x^m ∈ U) :
    ∃ k : ℕ, part G ℓ = (powMonoidHom (α := G) (ℓ^k)).range := by
  obtain ⟨k,s,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm ℓ hℓ.ne_one
  refine ⟨k, le_antisymm (iInf_le _ k) ?_⟩
  rintro _ ⟨x,rfl⟩
  apply mem_part.mpr
  intro n
  let V := (powMonoidHom (α := G) (ℓ^n)).range
  let π := QuotientGroup.mk' V
  have prime : IsPGroup ℓ (G ⧸ V) := fun z ↦ by
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective V z
    exact ⟨n,by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr ⟨t,rfl⟩⟩
  have inj := (prime.powEquiv (hℓ.coprime_iff_not_dvd.mpr hn)).injective
  obtain ⟨v,hv⟩ := power_surj hu n ⟨_,bound x⟩
  have e : π (x^(ℓ^k*s)) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨v.val,congrArg Subtype.val hv⟩
  have es : (π (x^(ℓ^k)))^s = (1 : G ⧸ V)^s := by rw [← map_pow,← pow_mul,e,one_pow]
  exact (QuotientGroup.eq_one_iff _).mp (inj es)
/-- On the stabilized subgroup the ℓ-power map is actually surjective. -/
theorem surjective_of_stable {k : ℕ} (hk : part G ℓ = (powMonoidHom (α := G) (ℓ^k)).range) :
    Function.Surjective (fun a : part G ℓ ↦ a^ℓ) := by
  intro x
  obtain ⟨y,hy⟩ := mem_part.mp x.prop (k+1)
  exact ⟨⟨y^(ℓ^k),hk ▸ ⟨y,rfl⟩⟩,Subtype.ext ((pow_mul y (ℓ^k) ℓ).symm.trans (pow_succ ℓ k ▸ hy))⟩
/-- Bounded torsion accounts for the entire quotient by the stabilized subgroup. -/
theorem finiteIndex_of_stable {k : ℕ} (hk : part G ℓ = (powMonoidHom (α := G) (ℓ^k)).range)
    [Finite (powMonoidHom (α := G) (ℓ^k)).ker] : (part G ℓ).FiniteIndex := by
  let V := part G ℓ
  let K := (powMonoidHom (α := G) (ℓ^k)).ker
  let π := QuotientGroup.mk' V
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective (fun z : K ↦ π z.val)
  intro z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective V z
  let t : V := ⟨x^(ℓ^k),by change _ ∈ part G ℓ; rw [hk]; exact ⟨x,rfl⟩⟩
  obtain ⟨y,hy⟩ := power_surj (surjective_of_stable hk) k t
  have hy' : y.val^(ℓ^k) = x^(ℓ^k) := congrArg Subtype.val hy
  exact ⟨⟨x/y.val,by change (x/y.val)^(ℓ^k) = 1; rw [div_pow,hy',div_self']⟩,by
    change π (x/y.val) = π x
    rw [map_div,show π y.val = 1 from (QuotientGroup.eq_one_iff _).mpr y.prop,div_one]⟩
/-- A quotient up to isogeny inherits stabilization of its power images from a
finite-index, ℓ-divisible subgroup on the source. -/
theorem stabilizes_of_return (hℓ : ℓ.Prime) (q : G →* H) (s : H →* G) {m : ℕ}
    (hm : m ≠ 0) (ret : ∀ y, q (s y) = y^m) (U : Subgroup G) [U.FiniteIndex]
    (hu : Function.Surjective (fun a : U ↦ a^ℓ)) :
    ∃ k : ℕ, part H ℓ = (powMonoidHom (α := H) (ℓ^k)).range := by
  refine stabilizes_of_bounded hℓ (U.map q) ?_ (mul_ne_zero hm U.index_ne_zero) ?_
  · intro y
    obtain ⟨x,hx,he⟩ := y.prop
    obtain ⟨t,ht⟩ := hu ⟨x,hx⟩
    exact ⟨⟨q t.val,⟨t.val,t.prop,rfl⟩⟩,Subtype.ext ((map_pow q t.val ℓ).symm.trans
      ((congrArg q (congrArg Subtype.val ht)).trans he))⟩
  · intro y
    exact ⟨(s y)^U.index,U.pow_index_mem _,by rw [map_pow,ret,pow_mul]⟩
/-- A primary endomorphism is surjective on the stabilized subgroup. Its global
index-to-kernel ratio is the reciprocal of its kernel on that subgroup. -/
theorem index_of_stable {k : ℕ} (hk : part G ℓ = (powMonoidHom (α := G) (ℓ^k)).range)
    [Finite (powMonoidHom (α := G) (ℓ^k)).ker] (f u : G →* G) {n : ℕ}
    (ret : ∀ x, f (u x) = x^(ℓ^n)) :
    f.range.index * Nat.card (map f ℓ).ker = Nat.card f.ker := by
  let U := part G ℓ
  let π := QuotientGroup.mk' U
  let g := QuotientGroup.map U U f (fun _ hx ↦ map_mem f hx)
  have sq (x : G) : π (f x) = g (π x) := rfl
  have hu := finiteIndex_of_stable hk
  have : Finite (G ⧸ U) := Subgroup.finiteIndex_iff_finite_quotient.mp hu
  have hf : Function.Surjective (map f ℓ) := by
    intro y
    obtain ⟨z,hz⟩ := power_surj (surjective_of_stable hk) n y
    exact ⟨map u ℓ z,Subtype.ext ((ret z.val).trans (congrArg Subtype.val hz))⟩
  have hker : π.ker = U := QuotientGroup.ker_mk' _
  let a := EndomorphismIndex.onKernel π f g sq
  let e := MulEquiv.subgroupCongr hker
  have he (x : π.ker) : e (a x) = map f ℓ (e x) := Subtype.ext rfl
  have ha : Function.Surjective a := fun y ↦ by
    obtain ⟨z,hz⟩ := hf (e y)
    exact ⟨e.symm z,e.injective ((he _).trans ((congrArg (map f ℓ) (e.apply_symm_apply z)).trans hz))⟩
  let ek : a.ker ≃ (map f ℓ).ker := {
    toFun x := ⟨e x.val,(he x.val).symm.trans ((congrArg e x.prop).trans e.map_one)⟩
    invFun x := ⟨e.symm x.val,e.injective (by rw [he,e.apply_symm_apply,x.prop,e.map_one])⟩
    left_inv x := Subtype.ext (e.symm_apply_apply x.val)
    right_inv x := Subtype.ext (e.apply_symm_apply x.val) }
  rw [← Nat.card_congr ek]
  exact EndomorphismIndex.index_times_identity_kernel π f g sq (QuotientGroup.mk'_surjective U) ha
/-- Prime-power torsion lying in all of the prime-power images. -/
abbrev primary (G : Type*) [CommGroup G] (ℓ : ℕ) := CommGroup.primaryComponent (part G ℓ) ℓ
/-- Formation of the infinitely divisible primary torsion is functorial. -/
def mapPrimary (f : G →* H) (ℓ : ℕ) : primary G ℓ →* primary H ℓ :=
  ((map f ℓ).comp (primary G ℓ).subtype).codRestrict _ fun x ↦ by
    obtain ⟨n,hn⟩ := x.prop
    exact ⟨n,by change (map f ℓ x.val)^(ℓ^n) = 1; rw [← map_pow,hn,map_one]⟩
/-- The ℓ-primary torsion of an ℓ-divisible group is divisible by all positive integers. -/
theorem component_surjective (hℓ : ℓ.Prime) (surj : Function.Surjective (fun x : G ↦ x^ℓ))
    (m : ℕ) (hm : m ≠ 0) : Function.Surjective (fun a : CommGroup.primaryComponent G ℓ ↦ a^m) := by
  have lift : Function.Surjective (fun a : CommGroup.primaryComponent G ℓ ↦ a^ℓ) := by
    intro x
    obtain ⟨y,hy⟩ := surj x.val
    change y^ℓ = x.val at hy
    obtain ⟨n,hn⟩ := x.prop
    refine ⟨⟨y,n+1,?_⟩,Subtype.ext hy⟩
    rw [pow_succ' ℓ n,pow_mul,hy,hn]
  obtain ⟨e,s,hs,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm ℓ hℓ.ne_one
  let h := (CommGroup.primaryComponent.isPGroup (G := G) (p := ℓ)).powEquiv (hℓ.coprime_iff_not_dvd.mpr hs)
  intro x
  obtain ⟨z,hz⟩ := h.surjective x
  obtain ⟨y,hy⟩ := power_surj lift e z
  exact ⟨y,(pow_mul y _ _).trans ((congrArg (· ^ s) hy).trans hz)⟩
/-- Every nonzero integer acts surjectively on the stabilized primary torsion. -/
theorem primary_surjective (hℓ : ℓ.Prime) {k : ℕ}
    (hk : part G ℓ = (powMonoidHom (α := G) (ℓ^k)).range) (m : ℕ) (hm : m ≠ 0) :
    Function.Surjective (fun a : primary G ℓ ↦ a^m) :=
  component_surjective hℓ (surjective_of_stable hk) m hm
/-- A quotient admitting a return up to a nonzero power is surjective on
infinitely divisible primary torsion, including when that power is divisible by ℓ. -/
theorem primary_quotient_surjective (hℓ : ℓ.Prime) {k : ℕ}
    (hk : part H ℓ = (powMonoidHom (α := H) (ℓ^k)).range) (q : G →* H) (s : H →* G) {m : ℕ}
    (hm : m ≠ 0) (ret : ∀ y, q (s y) = y^m) : Function.Surjective (mapPrimary q ℓ) := by
  intro y
  obtain ⟨z,hz⟩ := primary_surjective hℓ hk m hm y
  refine ⟨mapPrimary s ℓ z,Subtype.ext (Subtype.ext ?_)⟩
  exact (ret z.val.val).trans (congrArg (fun w : primary H ℓ ↦ w.val.val) hz)
/-- The normalized local index of a primary isogeny depends only on the kernel
on infinitely divisible primary torsion. -/
theorem index_primary {k : ℕ} (hk : part G ℓ = (powMonoidHom (α := G) (ℓ^k)).range)
    [Finite (powMonoidHom (α := G) (ℓ^k)).ker] (f u : G →* G) {n : ℕ}
    (ret : ∀ x, f (u x) = x^(ℓ^n)) (back : ∀ x, u (f x) = x^(ℓ^n)) :
    f.range.index * Nat.card (mapPrimary f ℓ).ker = Nat.card f.ker := by
  let e : (mapPrimary f ℓ).ker ≃ (map f ℓ).ker := {
    toFun x := ⟨x.val.val,congrArg Subtype.val x.prop⟩
    invFun x := ⟨⟨x.val,n,Subtype.ext (by
      change x.val.val^(ℓ^n) = 1
      rw [← back,show f x.val.val = 1 from congrArg Subtype.val x.prop,map_one])⟩,
      Subtype.ext x.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr e]
  exact index_of_stable hk f u ret
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PrimaryDivisible
