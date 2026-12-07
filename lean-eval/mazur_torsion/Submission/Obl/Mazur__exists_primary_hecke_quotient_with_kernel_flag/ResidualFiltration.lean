import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualIsogeny
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
variable {U V W B ι : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup B]
/-- In an exact sequence the same fixed cyclic constituent occurs in the
subgroup or in the quotient. No choices depend on a group element. -/
theorem fixedCyclicSubquotient_exact
    (σU : ι → (U →+ U)) (σV : ι → (V →+ V)) (σW : ι → (W →+ W))
    (j : U →+ V) (q : V →+ W) (hj : Function.Injective j) (he : q.ker = j.range)
    (hjσ : ∀ i x, j (σU i x) = σV i (j x)) (hqσ : ∀ i x, q (σV i x) = σW i (q x))
    {ℓ : ℕ} (b : B) (hb : (addOrderOf b).Prime)
    (h : HasFixedCyclicSubquotient σV ℓ b) :
    HasFixedCyclicSubquotient σU ℓ b ∨ HasFixedCyclicSubquotient σW ℓ b := by
  classical
  obtain ⟨S, hℓS, hS, φ, hφ, hφσ⟩ := h
  let L := S.comap j
  let jS := (j.comp L.subtype).codRestrict S (fun x ↦ x.property)
  let u := φ.comp jS
  have : Fact (Nat.card (AddSubgroup.zmultiples b)).Prime := ⟨Nat.card_zmultiples b ▸ hb⟩
  rcases u.range.eq_bot_or_eq_top_of_prime_card with hu | hu
  · right
    let f := q.comp S.subtype
    have hker : f.rangeRestrict.ker ≤ φ.ker := by
      intro x hx
      have hqx : x.val ∈ q.ker := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx)
      obtain ⟨v, hv⟩ := he ▸ hqx
      let v' : L := ⟨v, show j v ∈ S from hv.symm ▸ x.property⟩
      have eq : jS v' = x := Subtype.ext hv
      change φ x = 0
      rw [← eq]
      exact DFunLike.congr_fun (AddMonoidHom.range_eq_bot_iff.mp hu) v'
    let ψ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨φ, hker⟩
    have heval (x : S) : ψ (f.rangeRestrict x) = φ x :=
      AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
    refine ⟨f.range, ?_, ?_, ψ, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      change ℓ • q x.val = 0
      rw [← map_nsmul, hℓS _ x.property, map_zero]
    · rintro i _ ⟨x, rfl⟩
      exact ⟨⟨σV i x.val, hS i _ x.property⟩, hqσ i x.val⟩
    · intro z
      obtain ⟨v, rfl⟩ := hφ z
      exact ⟨f.rangeRestrict v, heval v⟩
    · intro i x y hy
      obtain ⟨v, rfl⟩ := f.rangeRestrict_surjective x
      let v' : S := ⟨σV i v.val, hS i _ v.property⟩
      have eq : y = f.rangeRestrict v' := Subtype.ext (hy.trans (hqσ i v.val).symm)
      rw [eq, heval, heval]
      exact hφσ i v v' rfl
  · left
    refine ⟨L, ?_, ?_, u, AddMonoidHom.range_eq_top.mp hu, ?_⟩
    · intro x hx
      exact hj (by rw [map_nsmul, hℓS (j x) hx, map_zero])
    · intro i x hx
      change j (σU i x) ∈ S
      rw [hjσ]
      exact hS i _ hx
    · rintro i x y hy
      apply hφσ i (jS x) (jS y)
      exact (congrArg j hy).trans (hjσ i x.val)
/-- Over a finite group of points, a fixed nonzero subquotient forces a
nonzero fixed vector for each element acting on the ambient group. -/
theorem exists_fixed_of_fixedCyclicSubquotient [Finite V] (σ : ι → (V →+ V))
    {ℓ : ℕ} {b : B} (hb : b ≠ 0) (h : HasFixedCyclicSubquotient σ ℓ b) (i : ι) :
    ∃ v : V, v ≠ 0 ∧ σ i v = v := by
  classical
  obtain ⟨S, _, hS, φ, hφ, hf⟩ := h
  let s := ((σ i).comp S.subtype).codRestrict S (fun x ↦ hS i _ x.property)
  let d := s - AddMonoidHom.id S
  by_contra hnone
  have hd : Function.Injective d := by
    apply d.ker_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro x hx
    apply Subtype.ext
    by_contra hn
    have e : s x - x = 0 := hx
    exact hnone ⟨x.val, hn, congrArg Subtype.val (sub_eq_zero.mp e)⟩
  obtain ⟨x, hx⟩ := hφ ⟨b, AddSubgroup.mem_zmultiples b⟩
  obtain ⟨y, rfl⟩ := Finite.surjective_of_injective hd x
  have hz : φ (d y) = 0 := by
    change φ (s y - y) = 0
    rw [map_sub, hf i y (s y) rfl, sub_self]
  exact hb (congrArg Subtype.val (hx.symm.trans hz))
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
