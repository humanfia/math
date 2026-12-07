import Submission.BrauerLiftBase

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance twoGroupOrbitSumDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

local instance twoGroupOrbitSumDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem sum_eq_sum_fixedPoints_of_isPGroup_two
    {Q α V : Type*} [Group Q] [Finite Q] [Fintype α]
    [MulAction Q α] [AddCommMonoid V] [Module BrauerField V]
    (hQ : IsPGroup 2 Q) (f : α → V)
    (hf : ∀ (q : Q) (a : α), f (q • a) = f a) :
    ∑ a, f a = ∑ a : MulAction.fixedPoints Q α, f a.1 := by
  let Ω := Quotient (MulAction.orbitRel Q α)
  let fiber := fun ω : Ω ↦ {a : α // Quotient.mk'' a = ω}
  let weight : Ω → V := fun ω ↦ ∑ a : fiber ω, f a.1
  have hconstant (ω : Ω) (a : fiber ω) : f a.1 = f ω.out := by
    have hquotient : (Quotient.mk'' a.1 : Ω) = Quotient.mk'' ω.out := by
      exact a.2.trans (Quotient.out_eq ω).symm
    have horbit : a.1 ∈ MulAction.orbit Q ω.out := by
      exact MulAction.orbitRel_apply.mp (Quotient.exact' hquotient)
    obtain ⟨q, hq⟩ := MulAction.mem_orbit_iff.mp horbit
    rw [← hq]
    exact hf q ω.out
  have hcard (ω : Ω) :
      Fintype.card (fiber ω) = Fintype.card (MulAction.orbit Q ω.out) := by
    calc
      Fintype.card (fiber ω) =
          Fintype.card {a : α //
            (Quotient.mk'' a : Ω) = Quotient.mk'' ω.out} := by
        apply Fintype.card_congr
        apply Equiv.subtypeEquivRight
        intro a
        constructor
        · intro h
          exact h.trans (Quotient.out_eq ω).symm
        · intro h
          exact h.trans (Quotient.out_eq ω)
      _ = Fintype.card (MulAction.orbit Q ω.out) := by
        simp only [Quotient.eq'']
        congr
  have hweight (ω : Ω) :
      weight ω = Fintype.card (fiber ω) • f ω.out := by
    dsimp only [weight]
    simp_rw [hconstant ω]
    exact Finset.sum_const _
  have hweight_fixed (ω : Ω)
      (hfixed : ω.out ∈ MulAction.fixedPoints Q α) :
      weight ω = f ω.out := by
    rw [hweight, hcard]
    rw [MulAction.mem_fixedPoints_iff_card_orbit_eq_one.mp hfixed]
    exact one_nsmul _
  have hweight_nonfixed (ω : Ω)
      (hfixed : ω.out ∉ MulAction.fixedPoints Q α) :
      weight ω = 0 := by
    obtain ⟨k, hk⟩ := hQ.card_orbit ω.out
    have hk' : Fintype.card (MulAction.orbit Q ω.out) = 2 ^ k := by
      simpa only [Nat.card_eq_fintype_card] using hk
    have hk0 : k ≠ 0 := by
      intro hkZero
      apply hfixed
      apply MulAction.mem_fixedPoints_iff_card_orbit_eq_one.mpr
      rw [hk', hkZero, pow_zero]
    have htwoDvd : 2 ∣ Fintype.card (fiber ω) := by
      rw [hcard, hk']
      exact dvd_pow_self 2 hk0
    rw [hweight, ← Nat.cast_smul_eq_nsmul BrauerField,
      (CharP.cast_eq_zero_iff BrauerField 2 _).mpr htwoDvd, zero_smul]
  have htotal : (∑ a, f a) = ∑ ω : Ω, weight ω := by
    let e := Equiv.sigmaFiberEquiv (Quotient.mk'' : α → Ω)
    calc
      (∑ a, f a) = ∑ x : (ω : Ω) × fiber ω, f (e x) := by
        exact (Equiv.sum_comp e f).symm
      _ = ∑ ω : Ω, ∑ a : fiber ω, f a.1 := by
        rw [Fintype.sum_sigma]
        rfl
      _ = ∑ ω : Ω, weight ω := by rfl
  have hweight_mk_fixed (a : MulAction.fixedPoints Q α) :
      weight (Quotient.mk'' a.1 : Ω) = f a.1 := by
    let ω : Ω := Quotient.mk'' a.1
    have houtOrbit : ω.out ∈ MulAction.orbit Q a.1 := by
      apply MulAction.orbitRel_apply.mp
      exact Quotient.exact' (Quotient.out_eq ω)
    have houtEq : ω.out = a.1 :=
      MulAction.mem_fixedPoints'.mp a.2 ω.out houtOrbit
    have houtFixed : ω.out ∈ MulAction.fixedPoints Q α := by
      rw [houtEq]
      exact a.2
    calc
      weight (Quotient.mk'' a.1 : Ω) = weight ω := rfl
      _ = f ω.out := hweight_fixed ω houtFixed
      _ = f a.1 := by rw [houtEq]
  have horbits :
      (∑ a : MulAction.fixedPoints Q α, f a.1) =
        ∑ ω : Ω, weight ω := by
    exact Finset.sum_bij_ne_zero
      (fun a _ _ ↦ Quotient.mk'' a.1)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ _ a₂ _ _ heq ↦ by
        apply Subtype.ext
        exact MulAction.mem_fixedPoints'.mp a₂.2 a₁.1
          (Quotient.exact' heq))
      (fun ω _ hω ↦ by
        have hfixed : ω.out ∈ MulAction.fixedPoints Q α := by
          by_contra hnotfixed
          exact hω (hweight_nonfixed ω hnotfixed)
        have hout : f ω.out ≠ 0 := by
          intro hzero
          apply hω
          rw [hweight_fixed ω hfixed, hzero]
        exact ⟨⟨ω.out, hfixed⟩, Finset.mem_univ _, hout,
          Quotient.out_eq ω⟩)
      (fun a _ _ ↦ by
        symm
        exact hweight_mk_fixed a)
  exact htotal.trans horbits.symm

end

end Submission
