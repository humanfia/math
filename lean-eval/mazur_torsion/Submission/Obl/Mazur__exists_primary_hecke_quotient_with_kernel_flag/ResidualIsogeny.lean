import Mathlib
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
variable {A B ι : Type*} [AddCommGroup A] [AddCommGroup B]
/-- A stable subgroup of the prime torsion maps onto the given cyclic group
with trivial action. The action is specified by its additive endomorphisms. -/
def HasFixedCyclicSubquotient (σ : ι → (A →+ A)) (ℓ : ℕ) (b : B) : Prop :=
  ∃ S : AddSubgroup A, (∀ x ∈ S, ℓ • x = 0) ∧ (∀ i, ∀ x ∈ S, σ i x ∈ S) ∧
    ∃ φ : S →+ AddSubgroup.zmultiples b, Function.Surjective φ ∧
      ∀ (i : ι) (x y : S), y.val = σ i x.val → φ y = φ x
/-- A prime-power torsion point above a nonzero point in the cyclic subgroup. -/
def HasPrimaryLift (q : A →+ B) (ℓ : ℕ) (b : B) : Prop :=
  ∃ n : ℕ, ∃ x : A, ℓ ^ n • x = 0 ∧ q x ∈ AddSubgroup.zmultiples b ∧ q x ≠ 0
/-- Removing the prime-to-ℓ part of any lift through an isogeny yields
a nonzero point in the specified cyclic subgroup. -/
theorem primaryLift_of_isogeny (q : A →+ B) (hq : Function.Surjective q) [Finite q.ker]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (b : B) (hb : addOrderOf b = ℓ) : HasPrimaryLift q ℓ b := by
  classical
  let C := AddSubgroup.zmultiples b
  obtain ⟨x, hx⟩ := hq b
  let k : q.ker := ⟨ℓ • x, by
    change q (ℓ • x) = 0
    rw [map_nsmul, hx, ← hb, addOrderOf_nsmul_eq_zero]⟩
  have hn : addOrderOf x ≠ 0 := by
    apply Nat.ne_of_gt
    apply IsOfFinAddOrder.addOrderOf_pos
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    exact ⟨addOrderOf k * ℓ, Nat.mul_pos (addOrderOf_pos k) hℓ.pos,
      (mul_smul _ _ _).trans (congrArg Subtype.val (addOrderOf_nsmul_eq_zero k))⟩
  let m := addOrderOf x / ℓ ^ (addOrderOf x).factorization ℓ
  refine ⟨(addOrderOf x).factorization ℓ, m • x, ?_, ?_, ?_⟩
  · rw [← mul_smul, Nat.ordProj_mul_ordCompl_eq_self, addOrderOf_nsmul_eq_zero]
  · rw [map_nsmul, hx]
    exact C.nsmul_mem (AddSubgroup.mem_zmultiples b) _
  · rw [map_nsmul, hx]
    intro e
    have hdiv : addOrderOf b ∣ m := addOrderOf_dvd_of_nsmul_eq_zero e
    rw [hb] at hdiv
    exact Nat.not_dvd_ordCompl hℓ hn hdiv
/-- With a lift killed by a specified prime power, compatibility of the
actions is needed only on points killed by that same prime power. -/
theorem fixedCyclicSubquotient_of_bounded_primaryLift (q : A →+ B) (σ : ι → (A →+ A))
    (ℓ : ℕ) (hℓ : ℓ.Prime) (b : B) (hb : addOrderOf b = ℓ) (m : ℕ)
    (lift : ∃ x : A, ℓ ^ m • x = 0 ∧ q x ∈ AddSubgroup.zmultiples b ∧ q x ≠ 0)
    (hσ : ∀ i x, ℓ ^ m • x = 0 → q x ∈ AddSubgroup.zmultiples b → q (σ i x) = q x) :
    HasFixedCyclicSubquotient σ ℓ b := by
  classical
  let C := AddSubgroup.zmultiples b
  let P (n : ℕ) := ∃ x : A, ℓ ^ n • x = 0 ∧ q x ∈ C ∧ q x ≠ 0
  have hex : ∃ n, P n := ⟨m, lift⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
    apply Nat.exists_eq_succ_of_ne_zero
    intro e
    obtain ⟨x, hx, _, hqx⟩ := Nat.find_spec hex
    rw [e, pow_zero, one_smul] at hx
    exact hqx (hx ▸ q.map_zero)
  obtain ⟨w, hw, hwC, hqw⟩ : P (n + 1) := hn ▸ Nat.find_spec hex
  have hmin : ¬P n := Nat.find_min hex (by omega)
  let H := (nsmulAddMonoidHom (α := A) (ℓ ^ (n + 1))).ker ⊓ C.comap q
  have hm : n + 1 ≤ m := hn ▸ Nat.find_min' hex lift
  have killed (x : H) : ℓ ^ m • x.val = 0 := by
    obtain ⟨k, hk⟩ := pow_dvd_pow ℓ hm
    rw [hk, mul_comm, mul_smul, (show ℓ ^ (n + 1) • x.val = 0 from x.2.1), smul_zero]
  let d := (nsmulAddMonoidHom (α := A) (ℓ ^ n)).comp H.subtype
  let c : H →+ C := (q.comp H.subtype).codRestrict C (fun x ↦ x.2.2)
  have hk : d.rangeRestrict.ker ≤ c.ker := by
    intro x hx
    apply Subtype.ext
    change q x.val = 0
    by_contra e
    exact hmin ⟨x.val, congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx), x.2.2, e⟩
  let φ := d.rangeRestrict.liftOfSurjective d.rangeRestrict_surjective ⟨c, hk⟩
  have hφ (x : H) : φ (d.rangeRestrict x) = c x :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have memH (i : ι) (x : H) : σ i x.val ∈ H := by
    refine ⟨?_, ?_⟩
    · change ℓ ^ (n + 1) • σ i x.val = 0
      rw [← map_nsmul, (show ℓ ^ (n + 1) • x.val = 0 from x.2.1), map_zero]
    · change q (σ i x.val) ∈ C
      rw [hσ i x.val (killed x) x.2.2]
      exact x.2.2
  have eqd (i : ι) (x : H) :
      σ i (d x) = d ⟨σ i x.val, memH i x⟩ := map_nsmul _ _ _
  refine ⟨d.range, ?_, ?_, φ, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    change ℓ • (ℓ ^ n • x.val) = 0
    rw [← mul_smul, ← pow_succ']
    exact x.2.1
  · rintro i _ ⟨x, rfl⟩
    exact ⟨⟨σ i x.val, memH i x⟩, (eqd i x).symm⟩
  · have : Fact (Nat.card C).Prime := ⟨by rwa [Nat.card_zmultiples, hb]⟩
    apply AddMonoidHom.range_eq_top.mp
    apply φ.range.eq_bot_or_eq_top_of_prime_card.resolve_left
    intro e
    let w' : H := ⟨w, hw, hwC⟩
    have hz := DFunLike.congr_fun (AddMonoidHom.range_eq_bot_iff.mp e) (d.rangeRestrict w')
    rw [hφ] at hz
    exact hqw (congrArg Subtype.val hz)
  · intro i x y hy
    obtain ⟨u, rfl⟩ := d.rangeRestrict_surjective x
    have he : y = d.rangeRestrict ⟨σ i u.val, memH i u⟩ := Subtype.ext (hy.trans (eqd i u))
    rw [he, hφ, hφ]
    exact Subtype.ext (hσ i u.val (killed u) u.2.2)
/-- A primary lift gives a fixed cyclic subquotient for every family of
endomorphisms that leaves its image invariant on the entire preimage. -/
theorem fixedCyclicSubquotient_of_primaryLift (q : A →+ B) (σ : ι → (A →+ A)) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (b : B) (hb : addOrderOf b = ℓ) (lift : HasPrimaryLift q ℓ b)
    (hσ : ∀ i x, q x ∈ AddSubgroup.zmultiples b → q (σ i x) = q x) :
    HasFixedCyclicSubquotient σ ℓ b := by
  obtain ⟨m, hm⟩ := lift
  exact fixedCyclicSubquotient_of_bounded_primaryLift q σ ℓ hℓ b hb m hm
    (fun i x _ ↦ hσ i x)
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
