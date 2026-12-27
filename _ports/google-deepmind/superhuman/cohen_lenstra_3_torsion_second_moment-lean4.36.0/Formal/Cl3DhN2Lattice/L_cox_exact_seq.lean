/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_quad_order_basis
import Formal.Cl3DhN2Lattice.L_norm_eq_index
import Formal.Cl3DhN2Lattice.L_cox_coprime_equiv
import Formal.Cl3DhN2Lattice.L_cox_ext_contr
import Formal.Cl3DhN2Lattice.L_N3_tot_eq
import Formal.Cl3DhN2Lattice.L_pic_coprime_rep
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_reduced_form

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private def subgroupProdQuotientEquiv {G : Type*} [Group G] (N : Subgroup G) :
    (G ⧸ N) × N ≃ G :=
  Equiv.ofBijective (fun p => Quotient.out p.1 * p.2.1)
    ⟨by
      intro p₁ p₂ h
      dsimp only at h
      have hmem : (Quotient.out p₁.1)⁻¹ * Quotient.out p₂.1 ∈ N := by
        have heq : (Quotient.out p₁.1)⁻¹ * Quotient.out p₂.1 = p₁.2.1 * (p₂.2.1)⁻¹ := by
          calc (Quotient.out p₁.1)⁻¹ * Quotient.out p₂.1
              = (Quotient.out p₁.1)⁻¹ * (Quotient.out p₂.1 * p₂.2.1) * (p₂.2.1)⁻¹ := by group
            _ = (Quotient.out p₁.1)⁻¹ * (Quotient.out p₁.1 * p₁.2.1) * (p₂.2.1)⁻¹ := by rw [← h]
            _ = p₁.2.1 * (p₂.2.1)⁻¹ := by group
        rw [heq]
        exact N.mul_mem p₁.2.2 (N.inv_mem p₂.2.2)
      have hq : p₁.1 = p₂.1 := by
        have hmk : (QuotientGroup.mk (Quotient.out p₁.1) : G ⧸ N) =
            QuotientGroup.mk (Quotient.out p₂.1) := QuotientGroup.eq.mpr hmem
        have hout₁ : (QuotientGroup.mk (Quotient.out p₁.1) : G ⧸ N) = p₁.1 := Quotient.out_eq p₁.1
        have hout₂ : (QuotientGroup.mk (Quotient.out p₂.1) : G ⧸ N) = p₂.1 := Quotient.out_eq p₂.1
        exact hout₁.symm.trans (hmk.trans hout₂)
      have hn : p₁.2 = p₂.2 := by
        apply Subtype.ext
        rw [hq] at h
        exact mul_left_cancel h
      exact Prod.ext hq hn,
    by
      intro g
      let q : G ⧸ N := QuotientGroup.mk g
      have hout : (QuotientGroup.mk (Quotient.out q) : G ⧸ N) = QuotientGroup.mk g :=
        Quotient.out_eq q
      have hmem : (Quotient.out q)⁻¹ * g ∈ N := QuotientGroup.eq.mp hout
      refine ⟨(q, ⟨(Quotient.out q)⁻¹ * g, hmem⟩), ?_⟩
      exact mul_inv_cancel_left (Quotient.out q) g⟩

private lemma finite_of_quotient_and_subgroup {G : Type*} [Group G] (N : Subgroup G)
    [Finite (G ⧸ N)] [Finite N] : Finite G :=
  Finite.of_equiv _ (subgroupProdQuotientEquiv N)

private lemma nat_card_eq_quotient_mul_subgroup {G : Type*} [Group G] (N : Subgroup G) :
    Nat.card G = Nat.card (G ⧸ N) * Nat.card N := by
  rw [← Nat.card_congr (subgroupProdQuotientEquiv N), Nat.card_prod]

private lemma isUnit_of_mul_eq_one_comm {R : Type*} [CommRing R] (a b : R) (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm, h]⟩, rfl⟩

private lemma quotientGroup_mk'_eq_one_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (x : G) : QuotientGroup.mk' N x = 1 ↔ x ∈ N := by
  rw [← map_one (QuotientGroup.mk' N)]
  change (QuotientGroup.mk x : G ⧸ N) = QuotientGroup.mk 1 ↔ x ∈ N
  rw [QuotientGroup.eq, mul_one, inv_mem_iff]

private def IdealRepresentsClass {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal R) (c : ClassGroup R) : Prop :=
  ∃ u : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ,
    (u : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
      (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ∧
    ClassGroup.mk (FractionRing R) u = c

private lemma idealRepresentsClass_unique {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal R} {c₁ c₂ : ClassGroup R}
    (h₁ : IdealRepresentsClass I c₁) (h₂ : IdealRepresentsClass I c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨u₁, hu₁, rfl⟩
  rcases h₂ with ⟨u₂, hu₂, rfl⟩
  congr 1
  exact Units.ext (hu₁.trans hu₂.symm)

private lemma idealRepresentsClass_ne_bot {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal R} {c : ClassGroup R} (h : IdealRepresentsClass I c) : I ≠ ⊥ := by
  rcases h with ⟨u, hu, _⟩
  rintro rfl
  have h0 : (u : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) = 0 := by
    rw [hu, FractionalIdeal.coeIdeal_bot]
  have h1 := u.val_inv
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma idealRepresentsClass_mul {R : Type*} [CommRing R] [IsDomain R]
    {I₁ I₂ : Ideal R} {c₁ c₂ : ClassGroup R}
    (h₁ : IdealRepresentsClass I₁ c₁) (h₂ : IdealRepresentsClass I₂ c₂) :
    IdealRepresentsClass (I₁ * I₂) (c₁ * c₂) := by
  rcases h₁ with ⟨u₁, hu₁, rfl⟩
  rcases h₂ with ⟨u₂, hu₂, rfl⟩
  refine ⟨u₁ * u₂, ?_, map_mul _ u₁ u₂⟩
  rw [Units.val_mul, hu₁, hu₂, FractionalIdeal.coeIdeal_mul]

private lemma idealRepresentsClass_span_singleton {R : Type*} [CommRing R] [IsDomain R]
    {a : R} (ha : a ≠ 0) : IdealRepresentsClass (Ideal.span {a}) 1 := by
  let z : FractionRing R := algebraMap R (FractionRing R) a
  have hz : z ≠ 0 := fun h0 =>
    ha (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
  let u : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ :=
    { val := FractionalIdeal.spanSingleton (nonZeroDivisors R) z
      inv := FractionalIdeal.spanSingleton (nonZeroDivisors R) z⁻¹
      val_inv := by
        rw [FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hz,
          FractionalIdeal.spanSingleton_one]
      inv_val := by
        rw [FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hz,
          FractionalIdeal.spanSingleton_one] }
  refine ⟨u, (FractionalIdeal.coeIdeal_span_singleton a).symm, ?_⟩
  rw [ClassGroup.mk_eq_one_iff, Submodule.isPrincipal_iff]
  exact ⟨z, FractionalIdeal.coe_spanSingleton (nonZeroDivisors R) z⟩

private lemma idealRepresentsClass_one_iff {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal R} (h : IdealRepresentsClass I 1) :
    ∃ a : R, a ≠ 0 ∧ I = Ideal.span {a} := by
  have hI_ne : I ≠ ⊥ := idealRepresentsClass_ne_bot h
  rcases h with ⟨u, hu, hmk⟩
  rw [ClassGroup.mk_eq_one_iff, Submodule.isPrincipal_iff] at hmk
  rcases hmk with ⟨z, hz⟩
  have hu_span : (u : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
      FractionalIdeal.spanSingleton (nonZeroDivisors R) z := by
    ext x
    change x ∈ ((u : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) :
      Submodule R (FractionRing R)) ↔
      x ∈ (FractionalIdeal.spanSingleton (nonZeroDivisors R) z :
        Submodule R (FractionRing R))
    rw [hz, FractionalIdeal.coe_spanSingleton]
  rcases IsFractionRing.div_surjective (A := R) z with ⟨a, b, hb_mem, hab⟩
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
  have hbK : algebraMap R (FractionRing R) b ≠ 0 := fun h0 =>
    hb (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
  have habz : algebraMap R (FractionRing R) b * z = algebraMap R (FractionRing R) a := by
    rw [← hab]
    exact mul_div_cancel₀ _ hbK
  have hinj : Function.Injective
      (fun J : Ideal R => (J : FractionalIdeal (nonZeroDivisors R) (FractionRing R))) :=
    FractionalIdeal.coeIdeal_injective
  have hmul_eq : Ideal.span {b} * I = Ideal.span {a} := by
    apply hinj
    dsimp only
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.coeIdeal_span_singleton, ← hu, hu_span,
      FractionalIdeal.spanSingleton_mul_spanSingleton, habz]
  have ha_mem_b : a ∈ Ideal.span {b} := by
    have hle : Ideal.span {b} * I ≤ Ideal.span {b} :=
      Submodule.mul_le.mpr fun r hr y _ => Ideal.mul_mem_right y _ hr
    apply hle
    rw [hmul_eq]
    exact Ideal.mem_span_singleton_self a
  rcases Ideal.mem_span_singleton.mp ha_mem_b with ⟨c, rfl⟩
  have hI_eq : I = Ideal.span {c} := by
    ext x
    have hcancel : ∀ (J : Ideal R), x ∈ J ↔ b * x ∈ Ideal.span {b} * J := by
      intro J
      constructor
      · intro hx
        exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b) hx
      · intro hbx
        have hex : ∀ w ∈ Ideal.span {b} * J, ∃ y ∈ J, w = b * y := by
          intro w hw
          refine Submodule.mul_induction_on hw ?_ ?_
          · intro r hr y hy
            rcases Ideal.mem_span_singleton.mp hr with ⟨s, rfl⟩
            exact ⟨s * y, J.mul_mem_left s hy, by ring⟩
          · intro u₁ u₂ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
            exact ⟨y₁ + y₂, J.add_mem hy₁ hy₂, by rw [h₁, h₂, mul_add]⟩
        rcases hex (b * x) hbx with ⟨y, hy, hxy⟩
        rwa [mul_left_cancel₀ hb hxy]
    rw [hcancel I, hmul_eq, ← Ideal.span_singleton_mul_span_singleton, ← hcancel (Ideal.span {c})]
  refine ⟨c, ?_, hI_eq⟩
  rintro rfl
  rw [Ideal.span_singleton_zero] at hI_eq
  exact hI_ne hI_eq

private lemma idealRepresentsClass_eq_mul_span {R : Type*} [CommRing R] [IsDomain R]
    {I₁ I₂ : Ideal R} {c : ClassGroup R}
    (h₁ : IdealRepresentsClass I₁ c) (h₂ : IdealRepresentsClass I₂ c) :
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {b} * I₁ = Ideal.span {a} * I₂ := by
  rcases h₁ with ⟨u₁, hu₁, rfl⟩
  rcases h₂ with ⟨u₂, hu₂, hmk₂⟩
  have hmk : ClassGroup.mk (FractionRing R) (u₁ * u₂⁻¹) = 1 := by
    rw [map_mul, map_inv, hmk₂, mul_inv_cancel]
  rw [ClassGroup.mk_eq_one_iff, Submodule.isPrincipal_iff] at hmk
  rcases hmk with ⟨z, hz⟩
  have hu_span : ((u₁ * u₂⁻¹ : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ) :
      FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
      FractionalIdeal.spanSingleton (nonZeroDivisors R) z := by
    ext x
    change x ∈ (((u₁ * u₂⁻¹ : _) : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) :
      Submodule R (FractionRing R)) ↔
      x ∈ (FractionalIdeal.spanSingleton (nonZeroDivisors R) z :
        Submodule R (FractionRing R))
    rw [hz, FractionalIdeal.coe_spanSingleton]
  have hz_ne : z ≠ 0 := by
    rintro rfl
    rw [FractionalIdeal.spanSingleton_zero] at hu_span
    have h1 := (u₁ * u₂⁻¹).val_inv
    rw [hu_span, zero_mul] at h1
    exact zero_ne_one h1
  rcases IsFractionRing.div_surjective (A := R) z with ⟨a, b, hb_mem, hab⟩
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
  have hbK : algebraMap R (FractionRing R) b ≠ 0 := fun h0 =>
    hb (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hab
    exact hz_ne hab.symm
  have habz : algebraMap R (FractionRing R) b * z = algebraMap R (FractionRing R) a := by
    rw [← hab]
    exact mul_div_cancel₀ _ hbK
  have hinj : Function.Injective
      (fun J : Ideal R => (J : FractionalIdeal (nonZeroDivisors R) (FractionRing R))) :=
    FractionalIdeal.coeIdeal_injective
  refine ⟨a, b, ha, hb, ?_⟩
  apply hinj
  dsimp only
  rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul,
    FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
    ← hu₁, ← hu₂]
  have hu₁_eq : (u₁ : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
      ((u₁ * u₂⁻¹ : _) : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) *
        (u₂ : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) := by
    have hmul : u₁ * u₂⁻¹ * u₂ = u₁ := inv_mul_cancel_right u₁ u₂
    rw [← Units.val_mul, hmul]
  rw [hu₁_eq, hu_span, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, habz]

private lemma representsMaxClass_exists (D₀ : ℕ) (J : Ideal (quadInt D₀)) (hJ : J ≠ ⊥) :
    ∃ c' : ClassGroup (quadInt D₀), RepresentsMaxClass D₀ J c' := by
  have hJF : (J : FractionalIdeal (nonZeroDivisors (quadInt D₀))
      (FractionRing (quadInt D₀))) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hJ
  let u := Units.mk0 (J : FractionalIdeal (nonZeroDivisors (quadInt D₀))
    (FractionRing (quadInt D₀))) hJF
  exact ⟨ClassGroup.mk (FractionRing (quadInt D₀)) u, u, rfl, rfl⟩

set_option maxHeartbeats 800000 in
theorem picOrder_three_torsion_le_mul (D₀ f : ℕ) (hD₀ : IsNegFundDisc D₀) (hf : 1 < f)
    (H : Subgroup (conductorQuotGroup D₀ f))
    (hH : H =
      ((QuotientGroup.mk' (conductorZModMap D₀ f).range).comp
        (Units.map (Ideal.Quotient.mk (Ideal.span {(f : quadInt D₀)})).toMonoidHom)).range) :
    (Finite (conductorQuotGroup D₀ f) ∧
      (∀ x y : conductorQuotGroup D₀ f, x * y = y * x) ∧
      (Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3)) ∧
    (∀ [H.Normal],
      ((∃ (ι : (conductorQuotGroup D₀ f ⧸ H) →* picOrder (f ^ 2 * D₀))
          (ψ : picOrder (f ^ 2 * D₀) →* ClassGroup (quadInt D₀)),
          Function.Injective ι ∧ ι.range = ψ.ker ∧ Function.Surjective ψ) ∧
        Finite (picOrder (f ^ 2 * D₀))) ∧
      Nat.card (pic3Subgroup (f ^ 2 * D₀)) ≤
        Nat.card {x : conductorQuotGroup D₀ f ⧸ H // x ^ 3 = 1} *
          Nat.card (cl3Subgroup D₀)) := by
  let D : ℕ := f ^ 2 * D₀
  have hD₀_ge3 : 3 ≤ D₀ := by
    rcases hD₀ with ⟨hmod, _⟩ | ⟨m, rfl, hm, _⟩ <;> omega
  have hD₀_disc : IsNegDisc D₀ := by
    refine ⟨by omega, ?_⟩
    rcases hD₀ with ⟨hmod, _⟩ | ⟨m, rfl, _, _⟩
    · exact Or.inr hmod
    · exact Or.inl (by omega)
  have hf1 : 1 ≤ f := by omega
  have hD_gt4 : 4 < D := by
    change 4 < f ^ 2 * D₀
    have hf2 : 4 ≤ f ^ 2 := by nlinarith
    nlinarith
  have hD_disc : IsNegDisc D := by
    refine ⟨by omega, ?_⟩
    change (f ^ 2 * D₀) % 4 = 0 ∨ (f ^ 2 * D₀) % 4 = 3
    rcases hD₀_disc.2 with h0 | h3
    · left
      rcases Nat.dvd_of_mod_eq_zero h0 with ⟨k, hk⟩
      have hmul : f ^ 2 * D₀ = 4 * (f ^ 2 * k) := by rw [hk]; ring
      rw [hmul]
      omega
    · rcases Nat.even_or_odd' f with ⟨k, rfl | rfl⟩
      · left
        have hmul : (2 * k) ^ 2 * D₀ = 4 * (k ^ 2 * D₀) := by ring
        rw [hmul]
        omega
      · right
        have hmul : (2 * k + 1) ^ 2 * D₀ = 4 * ((k ^ 2 + k) * D₀) + D₀ := by ring
        rw [hmul]
        omega
  have : NeZero f := ⟨by omega⟩
  let emb : quadInt D₀ →+* ℂ :=
    (quadField D₀).val.toRingHom.comp (algebraMap (quadInt D₀) (quadField D₀))
  have emb_inj : Function.Injective emb := by
    intro x y hxy
    apply IsFractionRing.injective (quadInt D₀) (quadField D₀)
    exact Subtype.ext hxy
  obtain ⟨⟨e₀, _⟩, _⟩ := quadField_ringOfIntegers_eq.2.1 D₀ hD₀
  have span_nat_ne_top : ∀ d : ℕ, 1 < d → Ideal.span {(d : quadInt D₀)} ≠ ⊤ := by
    intro d hd htop
    have h1 : (1 : quadInt D₀) ∈ Ideal.span {(d : quadInt D₀)} := by
      rw [htop]
      exact Submodule.mem_top
    rcases Ideal.mem_span_singleton.mp h1 with ⟨β, hβ⟩
    have h1' : (1 : quadOrder D₀) = (d : quadOrder D₀) * e₀.symm β := by
      apply e₀.injective
      rw [map_one, map_mul, map_natCast, RingEquiv.apply_symm_apply]
      exact hβ
    have htop' : Ideal.span {(d : quadOrder D₀)} = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      exact Ideal.mem_span_singleton.mpr ⟨e₀.symm β, h1'⟩
    have hnorm := (quadOrder_norm_eq_index D₀ hD₀_disc).2.2.1 d (by omega)
    unfold idealNorm at hnorm
    rw [htop'] at hnorm
    have hbij : Function.Bijective (fun _ : Unit => (0 : quadOrder D₀ ⧸ (⊤ : Ideal (quadOrder D₀)))) :=
      ⟨fun u₁ u₂ _ => Subsingleton.elim u₁ u₂, fun x => by
        rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
        exact ⟨(), (Ideal.Quotient.eq_zero_iff_mem.mpr Submodule.mem_top).symm⟩⟩
    have hcard1 : Nat.card (quadOrder D₀ ⧸ (⊤ : Ideal (quadOrder D₀))) = 1 := by
      rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
      simp
    rw [hcard1] at hnorm
    nlinarith
  let mkQ : quadInt D₀ →+* (quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) :=
    Ideal.Quotient.mk (Ideal.span {(f : quadInt D₀)})
  have hQ_nontriv : Nontrivial (quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) := by
    refine ⟨⟨0, 1, fun h01 => span_nat_ne_top f hf ?_⟩⟩
    rw [Ideal.eq_top_iff_one, ← Ideal.Quotient.eq_zero_iff_mem]
    exact h01.symm
  -- Part (1): Finiteness, commutativity, and |H| ∈ {1, 2, 3}
  have hf_ord_ne : (f : quadOrder D₀) ≠ 0 := by
    intro h0
    have h0c : (f : ℂ) = 0 := congrArg Subtype.val h0
    exact (by omega : f ≠ 0) (Nat.cast_eq_zero.mp h0c)
  have hf_span_ne_bot : Ideal.span {(f : quadOrder D₀)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr hf_ord_ne
  have hfin_ordQ : Finite (quadOrder D₀ ⧸ Ideal.span {(f : quadOrder D₀)}) :=
    ((quadOrder_norm_eq_index D₀ hD₀_disc).2.2.2 _ hf_span_ne_bot).1
  let lift_e₀ : (quadOrder D₀ ⧸ Ideal.span {(f : quadOrder D₀)}) →+*
      (quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) :=
    Ideal.Quotient.lift (Ideal.span {(f : quadOrder D₀)}) (mkQ.comp e₀.toRingHom) (by
      intro x hx
      rcases Ideal.mem_span_singleton.mp hx with ⟨y, rfl⟩
      change mkQ (e₀ ((f : quadOrder D₀) * y)) = 0
      rw [map_mul, map_natCast, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨e₀ y, rfl⟩)
  have hsurj_e₀ : Function.Surjective lift_e₀ := by
    intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
    refine ⟨Ideal.Quotient.mk _ (e₀.symm x), ?_⟩
    change mkQ (e₀ (e₀.symm x)) = mkQ x
    rw [RingEquiv.apply_symm_apply]
  have hfin_Q : Finite (quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) :=
    Finite.of_surjective lift_e₀ hsurj_e₀
  have hfin_Qu : Finite (quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)})ˣ :=
    Finite.of_injective (fun u : (quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)})ˣ => u.val)
      (fun _ _ h => Units.ext h)
  have hfin_Gf : Finite (conductorQuotGroup D₀ f) :=
    Finite.of_surjective (QuotientGroup.mk' (conductorZModMap D₀ f).range)
      (QuotientGroup.mk'_surjective (conductorZModMap D₀ f).range)
  have hcomm_Gf : ∀ x y : conductorQuotGroup D₀ f, x * y = y * x :=
    fun x y => mul_comm x y
  let φU : (quadInt D₀)ˣ →* conductorQuotGroup D₀ f :=
    (QuotientGroup.mk' (conductorZModMap D₀ f).range).comp
      (Units.map mkQ.toMonoidHom)
  have hmem_order_of_ker : ∀ w : (quadInt D₀)ˣ, w ∈ φU.ker →
      emb (w : quadInt D₀) ∈ quadOrder D := by
    intro w hw
    have hw' : Units.map mkQ.toMonoidHom w ∈ (conductorZModMap D₀ f).range :=
      (quotientGroup_mk'_eq_one_iff (conductorZModMap D₀ f).range (Units.map mkQ.toMonoidHom w)).mp hw
    rcases hw' with ⟨v, hv⟩
    let m : ℤ := ((v : ZMod f).val : ℤ)
    have hm_zmod : (m : ZMod f) = (v : ZMod f) := by simp [m]
    have hmk_eq : mkQ (m : quadInt D₀) = mkQ (w : quadInt D₀) := by
      have hv_val : conductorZModRingHom D₀ f (v : ZMod f) = mkQ (w : quadInt D₀) :=
        congrArg Units.val hv
      rw [← hm_zmod, map_intCast] at hv_val
      rw [← hv_val, map_intCast]
    have hsub_mem : (w : quadInt D₀) - (m : quadInt D₀) ∈ Ideal.span {(f : quadInt D₀)} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change mkQ ((w : quadInt D₀) - (m : quadInt D₀)) = 0
      rw [map_sub, hmk_eq, sub_self]
    rcases Ideal.mem_span_singleton.mp hsub_mem with ⟨α, hα⟩
    have hw_eq : (w : quadInt D₀) = (m : quadInt D₀) + (f : quadInt D₀) * α := by
      linear_combination hα
    have hmem_set := (quadOrder_mem_iff D f D₀ hD_disc hD₀ hf1 rfl).1.2.1
    change emb (w : quadInt D₀) ∈ (quadOrder D : Set ℂ)
    rw [hmem_set]
    refine ⟨m, α, ?_⟩
    rw [hw_eq, map_add, map_intCast, map_mul, map_natCast]
    rfl
  have hker_iff : ∀ u : (quadInt D₀)ˣ, u ∈ φU.ker ↔ u = 1 ∨ u = -1 := by
    intro u
    constructor
    · intro hu
      have hu_inv : u⁻¹ ∈ φU.ker := φU.ker.inv_mem hu
      let z₁ : quadOrder D := ⟨emb u.val, hmem_order_of_ker u hu⟩
      let z₂ : quadOrder D := ⟨emb (u⁻¹).val, hmem_order_of_ker u⁻¹ hu_inv⟩
      let wu : (quadOrder D)ˣ :=
        { val := z₁
          inv := z₂
          val_inv := Subtype.ext (by
            change emb u.val * emb (u⁻¹).val = 1
            rw [← map_mul, Units.mul_inv, map_one])
          inv_val := Subtype.ext (by
            change emb (u⁻¹).val * emb u.val = 1
            rw [← map_mul, Units.inv_mul, map_one]) }
      rcases (quadOrder_mem_iff D f D₀ hD_disc hD₀ hf1 rfl).2.2.2.1 hD_gt4 wu with
        hw1 | hwn1
      · left
        apply Units.ext
        apply emb_inj
        have hval : (wu.val : ℂ) = ((1 : (quadOrder D)ˣ).val : ℂ) :=
          congrArg (fun x : (quadOrder D)ˣ => (x.val : ℂ)) hw1
        change emb u.val = 1 at hval
        rw [hval, Units.val_one, map_one]
      · right
        apply Units.ext
        apply emb_inj
        have hval : (wu.val : ℂ) = ((-1 : (quadOrder D)ˣ).val : ℂ) :=
          congrArg (fun x : (quadOrder D)ˣ => (x.val : ℂ)) hwn1
        change emb u.val = -1 at hval
        rw [hval, Units.val_neg, Units.val_one, map_neg, map_one]
    · rintro (rfl | rfl)
      · exact φU.ker.one_mem
      · change φU (-1) = 1
        apply (quotientGroup_mk'_eq_one_iff (conductorZModMap D₀ f).range _).mpr
        refine ⟨-1, ?_⟩
        apply Units.ext
        change conductorZModRingHom D₀ f (-1 : ZMod f) = mkQ (-1 : quadInt D₀)
        rw [map_neg, map_one, map_neg, map_one]
  have hcard_ker : Nat.card φU.ker = 2 := by
    have h1_ne_neg1 : (1 : (quadInt D₀)ˣ) ≠ -1 := by
      intro h
      have hc : (1 : ℂ) = -1 := by
        have hv : (1 : quadInt D₀) = -1 := congrArg Units.val h
        have he := congrArg emb hv
        simpa using he
      norm_num at hc
    let e_ker : Bool ≃ φU.ker :=
      Equiv.ofBijective
        (fun b => if b then ⟨1, (hker_iff 1).mpr (Or.inl rfl)⟩
          else ⟨-1, (hker_iff (-1)).mpr (Or.inr rfl)⟩)
        ⟨by
          intro b₁ b₂ hb
          cases b₁ <;> cases b₂
          · rfl
          · exfalso; exact h1_ne_neg1 (Subtype.ext_iff.mp hb).symm
          · exfalso; exact h1_ne_neg1 (Subtype.ext_iff.mp hb)
          · rfl,
        by
          rintro ⟨u, hu⟩
          rcases (hker_iff u).mp hu with rfl | rfl
          · exact ⟨true, rfl⟩
          · exact ⟨false, rfl⟩⟩
    rw [← Nat.card_congr e_ker]
    simp
  have hcard_units := (quadField_ringOfIntegers_eq.2.2 D₀ hD₀).1
  have hcard_H : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 := by
    have hrel : Nat.card ((quadInt D₀)ˣ) = Nat.card H * Nat.card φU.ker := by
      rw [nat_card_eq_quotient_mul_subgroup φU.ker,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange φU).toEquiv, ← hH]
    rw [hcard_ker] at hrel
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard_units
    omega
  refine ⟨⟨hfin_Gf, hcomm_Gf, hcard_H⟩, ?_⟩
  -- Parts (2) and (3): Short exact sequence, finiteness of picOrder, and 3-torsion bound
  intro hH_norm
  obtain ⟨ι, hι, ⟨hext, hcontr, _, hcontr_mul⟩, hinv, hprinc_contr, _⟩ :=
    cox_ideal_ext_contr_bijection D D₀ f hD_disc hD₀ hf1 rfl
  have hι_emb : ∀ x : quadOrder D, emb (ι x) = (x : ℂ) := hι
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    apply Subtype.ext
    rw [← hι_emb x, ← hι_emb y, hxy]
  have range_ι_iff : ∀ α : quadInt D₀,
      (∃ ξ : quadOrder D, ι ξ = α) ↔
        ∃ (m : ℤ) (γ : quadInt D₀), α = (m : quadInt D₀) + (f : quadInt D₀) * γ := by
    intro α
    have hmem_set := (quadOrder_mem_iff D f D₀ hD_disc hD₀ hf1 rfl).1.2.1
    constructor
    · rintro ⟨ξ, rfl⟩
      have hξ_mem : (ξ : ℂ) ∈ (quadOrder D : Set ℂ) := ξ.2
      rw [hmem_set] at hξ_mem
      rcases hξ_mem with ⟨m, γ, hmγ⟩
      refine ⟨m, γ, emb_inj ?_⟩
      rw [hι_emb, hmγ, map_add, map_intCast, map_mul, map_natCast]
      rfl
    · rintro ⟨m, γ, rfl⟩
      have hz_mem : (m : ℂ) + (f : ℂ) * emb γ ∈ (quadOrder D : Set ℂ) := by
        rw [hmem_set]
        exact ⟨m, γ, rfl⟩
      refine ⟨⟨(m : ℂ) + (f : ℂ) * emb γ, hz_mem⟩, emb_inj ?_⟩
      rw [hι_emb, map_add, map_intCast, map_mul, map_natCast]
  have isUnit_mkQ_iff_coprime : ∀ α : quadInt D₀,
      IsUnit (mkQ α) ↔ IsCoprimeMaxIdeal D₀ (Ideal.span {α}) f := by
    intro α
    constructor
    · intro hu
      have hmk_ne : mkQ α ≠ 0 := hu.ne_zero
      have hα_ne : α ≠ 0 := fun h0 => hmk_ne (by rw [h0, map_zero])
      have hα_bot : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hα_ne
      rcases hu with ⟨u, hu_eq⟩
      rcases Ideal.Quotient.mk_surjective (↑(u⁻¹) : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) with
        ⟨β, hβ⟩
      have hdiff : α * β - 1 ∈ Ideal.span {(f : quadInt D₀)} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change mkQ (α * β - 1) = 0
        rw [map_sub, map_mul, ← hu_eq, hβ, Units.mul_inv, map_one, sub_self]
      have htop : Ideal.span {α} + Ideal.span {(f : quadInt D₀)} = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        have h1_eq : (1 : quadInt D₀) = α * β + -(α * β - 1) := by ring
        rw [h1_eq]
        exact Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr ⟨β, rfl⟩)
          (Submodule.neg_mem _ hdiff)
      exact ⟨hα_bot,
        ((ideal_coprime_norm_iff_comaximal f hf1).2 D₀ (by omega) _ hα_bot).mpr htop⟩
    · rintro ⟨hα_bot, hcop⟩
      have htop := ((ideal_coprime_norm_iff_comaximal f hf1).2 D₀ (by omega) _ hα_bot).mp hcop
      have h1 : (1 : quadInt D₀) ∈ Ideal.span {α} + Ideal.span {(f : quadInt D₀)} := by
        rw [htop]
        exact Submodule.mem_top
      rcases Submodule.mem_sup.mp h1 with ⟨x, hx, y, hy, hxy⟩
      rcases Ideal.mem_span_singleton.mp hx with ⟨β, rfl⟩
      have hy0 : mkQ y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
      refine isUnit_of_mul_eq_one_comm (mkQ α) (mkQ β) ?_
      calc mkQ α * mkQ β = mkQ (α * β + y) := by rw [map_add, map_mul, hy0, add_zero]
        _ = mkQ 1 := by rw [hxy]
        _ = 1 := map_one mkQ
  have comap_span_of_isUnit_mkQ : ∀ ξ : quadOrder D,
      IsUnit (mkQ (ι ξ)) →
        ξ ≠ 0 ∧ Ideal.comap ι (Ideal.span {ι ξ}) = Ideal.span {ξ} := by
    intro ξ hu
    have hξ_ne : ξ ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hu
      exact hu.ne_zero rfl
    obtain ⟨_, ⟨a, b, hab, hnorm⟩, _⟩ :=
      (quadOrder_norm_eq_index D hD_disc).2.1 ξ hξ_ne
    have hmul_conj : ξ * orderConj D ξ =
        (idealNorm D (Ideal.span {ξ}) : quadOrder D) := by
      apply Subtype.ext
      apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
      change 4 * ((ξ : ℂ) * starRingEnd ℂ (ξ : ℂ)) =
        4 * (idealNorm D (Ideal.span {ξ}) : ℂ)
      have hconj_c : starRingEnd ℂ (ξ : ℂ) =
          ((a : ℂ) - (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
        rw [hab]
        have hI : starRingEnd ℂ Complex.I = -Complex.I := by simp
        have hR : starRingEnd ℂ (Real.sqrt D : ℂ) = (Real.sqrt D : ℂ) := by simp
        simp only [map_div₀, map_add, map_mul, map_intCast, map_ofNat, hI, hR]
        ring
      have hsqI : Complex.I ^ 2 = -1 := Complex.I_sq
      have hsqR : (Real.sqrt D : ℂ) ^ 2 = (D : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D), Complex.ofReal_natCast]
      rw [hconj_c, hab]
      have hprod : 4 * ((((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2) *
          (((a : ℂ) - (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)) =
          (a : ℂ) ^ 2 - (b : ℂ) ^ 2 * Complex.I ^ 2 * (Real.sqrt D : ℂ) ^ 2 := by ring
      rw [hprod, hsqI, hsqR]
      have hcast : (a : ℂ) ^ 2 - (b : ℂ) ^ 2 * (-1) * (D : ℂ) =
          ((a ^ 2 + (D : ℤ) * b ^ 2 : ℤ) : ℂ) := by
        push_cast
        ring
      rw [hcast, ← hnorm]
      push_cast
      rfl
    have hι_conj : ι (orderConj D ξ) = maxOrderConj D₀ (ι ξ) := by
      apply emb_inj
      rw [hι_emb]
      change starRingEnd ℂ (ξ : ℂ) =
        ((algebraMap (quadInt D₀) (quadField D₀) (maxOrderConj D₀ (ι ξ)) : quadField D₀) : ℂ)
      rw [algebraMap_maxOrderConj]
      change starRingEnd ℂ (ξ : ℂ) = starRingEnd ℂ (emb (ι ξ))
      rw [hι_emb]
    have hu_conj : IsUnit (mkQ (maxOrderConj D₀ (ι ξ))) := by
      rcases hu with ⟨u, hu_eq⟩
      rcases Ideal.Quotient.mk_surjective (↑(u⁻¹) : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) with
        ⟨β, hβ⟩
      have hdiff : ι ξ * β - 1 ∈ Ideal.span {(f : quadInt D₀)} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change mkQ (ι ξ * β - 1) = 0
        rw [map_sub, map_mul, ← hu_eq, hβ, Units.mul_inv, map_one, sub_self]
      rcases Ideal.mem_span_singleton.mp hdiff with ⟨γ, hγ⟩
      have hdiff_conj : maxOrderConj D₀ (ι ξ) * maxOrderConj D₀ β - 1 ∈
          Ideal.span {(f : quadInt D₀)} := by
        refine Ideal.mem_span_singleton.mpr ⟨maxOrderConj D₀ γ, ?_⟩
        have hc := congrArg (maxOrderConj D₀) hγ
        simpa [map_sub, map_mul, map_one, map_natCast] using hc
      refine isUnit_of_mul_eq_one_comm (mkQ (maxOrderConj D₀ (ι ξ))) (mkQ (maxOrderConj D₀ β)) ?_
      have hmk0 : mkQ (maxOrderConj D₀ (ι ξ) * maxOrderConj D₀ β - 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hdiff_conj
      rw [map_sub, map_mul, map_one, sub_eq_zero] at hmk0
      exact hmk0
    let N := idealNorm D (Ideal.span {ξ})
    have hN_eq : (N : quadInt D₀) = ι ξ * maxOrderConj D₀ (ι ξ) := by
      rw [← hι_conj, ← map_mul, hmul_conj, map_natCast]
    have huN : IsUnit (mkQ (N : quadInt D₀)) := by
      rw [hN_eq, map_mul]
      exact hu.mul hu_conj
    have hcopN : Nat.Coprime N f := by
      by_contra hncop
      let d := Nat.gcd N f
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right N (by omega)
      have hd_gt1 : 1 < d := by
        change d ≠ 1 at hncop
        omega
      rcases Nat.gcd_dvd N f with ⟨⟨n, hn⟩, ⟨k, hk⟩⟩
      rcases huN with ⟨uN, huN_eq⟩
      rcases Ideal.Quotient.mk_surjective (↑(uN⁻¹) : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) with
        ⟨δ, hδ⟩
      have hdiffN : (N : quadInt D₀) * δ - 1 ∈ Ideal.span {(f : quadInt D₀)} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change mkQ ((N : quadInt D₀) * δ - 1) = 0
        rw [map_sub, map_mul, ← huN_eq, hδ, Units.mul_inv, map_one, sub_self]
      rcases Ideal.mem_span_singleton.mp hdiffN with ⟨γ, hγ⟩
      have htop_d : Ideal.span {(d : quadInt D₀)} = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        refine Ideal.mem_span_singleton.mpr ⟨(n : quadInt D₀) * δ - (k : quadInt D₀) * γ, ?_⟩
        have hn' : (N : quadInt D₀) = (d : quadInt D₀) * (n : quadInt D₀) := by
          rw [hn, Nat.cast_mul]
        have hk' : (f : quadInt D₀) = (d : quadInt D₀) * (k : quadInt D₀) := by
          rw [hk, Nat.cast_mul]
        rw [hn', hk'] at hγ
        linear_combination -hγ
      exact span_nat_ne_top d hd_gt1 htop_d
    exact ⟨hξ_ne, hprinc_contr ξ hcopN⟩
  have isUnit_zmod_of_isUnit_mkQ : ∀ m : ℤ,
      IsUnit (mkQ (m : quadInt D₀)) → IsUnit (m : ZMod f) := by
    intro m hum
    have hcop : Nat.Coprime m.natAbs f := by
      by_contra hncop
      obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, d = Nat.gcd m.natAbs f := ⟨_, rfl⟩
      have hd_gt1 : 1 < d := by
        have hd_pos : 0 < Nat.gcd m.natAbs f := Nat.gcd_pos_of_pos_right m.natAbs (by omega)
        change Nat.gcd m.natAbs f ≠ 1 at hncop
        omega
      have hdm : (d : ℤ) ∣ m := by
        rcases Nat.gcd_dvd_left m.natAbs f with ⟨q, hq⟩
        rw [← hd_eq] at hq
        rcases Int.natAbs_eq m with hm | hm
        · refine ⟨(q : ℤ), ?_⟩
          have hq' : (m.natAbs : ℤ) = (d : ℤ) * (q : ℤ) := by exact_mod_cast hq
          linarith
        · refine ⟨-(q : ℤ), ?_⟩
          have hq' : (m.natAbs : ℤ) = (d : ℤ) * (q : ℤ) := by exact_mod_cast hq
          linarith
      rcases hdm with ⟨n, hn⟩
      have hdf : d ∣ f := by
        rw [hd_eq]
        exact Nat.gcd_dvd_right m.natAbs f
      rcases hdf with ⟨k, hk⟩
      rcases hum with ⟨um, hum_eq⟩
      rcases Ideal.Quotient.mk_surjective (↑(um⁻¹) : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) with
        ⟨δ, hδ⟩
      have hdiffm : (m : quadInt D₀) * δ - 1 ∈ Ideal.span {(f : quadInt D₀)} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change mkQ ((m : quadInt D₀) * δ - 1) = 0
        rw [map_sub, map_mul, ← hum_eq, hδ, Units.mul_inv, map_one, sub_self]
      rcases Ideal.mem_span_singleton.mp hdiffm with ⟨γ, hγ⟩
      have htop_d : Ideal.span {(d : quadInt D₀)} = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        refine Ideal.mem_span_singleton.mpr ⟨(n : quadInt D₀) * δ - (k : quadInt D₀) * γ, ?_⟩
        have hcast_m : (m : quadInt D₀) = (d : quadInt D₀) * (n : quadInt D₀) := by
          have hn' : (m : quadInt D₀) = (((d : ℤ) * n : ℤ) : quadInt D₀) :=
            congrArg (Int.cast : ℤ → quadInt D₀) hn
          rw [hn', Int.cast_mul, Int.cast_natCast]
        have hcast_f : (f : quadInt D₀) = (d : quadInt D₀) * (k : quadInt D₀) := by
          have hk' : (f : quadInt D₀) = ((d * k : ℕ) : quadInt D₀) :=
            congrArg (Nat.cast : ℕ → quadInt D₀) hk
          rw [hk', Nat.cast_mul]
        rw [hcast_m, hcast_f] at hγ
        linear_combination -hγ
      exact span_nat_ne_top d hd_gt1 htop_d
    have hgcd1 : Int.gcd m (f : ℤ) = 1 := by
      simpa [Int.gcd] using hcop
    have hbez := Int.gcd_eq_gcd_ab m (f : ℤ)
    rw [hgcd1] at hbez
    refine isUnit_of_mul_eq_one_comm (m : ZMod f) (Int.gcdA m (f : ℤ) : ZMod f) ?_
    have hz := congrArg (Int.cast : ℤ → ZMod f) hbez
    push_cast at hz
    rw [ZMod.natCast_self, zero_mul, add_zero] at hz
    exact hz.symm
  -- Construct ψ : picOrder D →* ClassGroup (quadInt D₀)
  have map_ι_ne_bot : ∀ {I : Ideal (quadOrder D)}, I ≠ ⊥ → Ideal.map ι I ≠ ⊥ := by
    intro I hI hmap_bot
    apply hI
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hιx : ι x ∈ Ideal.map ι I := Ideal.mem_map_of_mem ι hx
    rw [hmap_bot, Submodule.mem_bot] at hιx
    exact hι_inj (hιx.trans (map_zero ι).symm)
  let maxIdealClass : ∀ (J : Ideal (quadInt D₀)), J ≠ ⊥ → ClassGroup (quadInt D₀) :=
    fun J hJ => (representsMaxClass_exists D₀ J hJ).choose
  have maxIdealClass_spec : ∀ (J : Ideal (quadInt D₀)) (hJ : J ≠ ⊥),
      RepresentsMaxClass D₀ J (maxIdealClass J hJ) :=
    fun J hJ => (representsMaxClass_exists D₀ J hJ).choose_spec
  let ψ_fun : picOrder D → ClassGroup (quadInt D₀) := fun c =>
    let hrep := exists_coprime_ideal_in_class.1 D hD_disc f hf1 c
    maxIdealClass (Ideal.map ι hrep.choose) (map_ι_ne_bot hrep.choose_spec.2.1.1)
  have ψ_spec : ∀ (I : Ideal (quadOrder D)) (c : picOrder D)
      (hrc : RepresentsPicClass D I c),
      ψ_fun c = maxIdealClass (Ideal.map ι I) (map_ι_ne_bot (idealRepresentsClass_ne_bot hrc)) := by
    intro I c hrc
    let hrep := exists_coprime_ideal_in_class.1 D hD_disc f hf1 c
    let I₀ := hrep.choose
    have hrc₀ : RepresentsPicClass D I₀ c := hrep.choose_spec.2.2
    rcases idealRepresentsClass_eq_mul_span hrc₀ hrc with ⟨a, b, ha, hb, hab⟩
    have hιa : ι a ≠ 0 := fun h0 => ha (hι_inj (h0.trans (map_zero ι).symm))
    have hιb : ι b ≠ 0 := fun h0 => hb (hι_inj (h0.trans (map_zero ι).symm))
    have hmap_eq : Ideal.span {ι b} * Ideal.map ι I₀ = Ideal.span {ι a} * Ideal.map ι I := by
      have hm := congrArg (Ideal.map ι) hab
      simpa [Ideal.map_mul, Ideal.map_span] using hm
    have hL : IdealRepresentsClass (Ideal.span {ι b} * Ideal.map ι I₀) (ψ_fun c) := by
      simpa [one_mul] using idealRepresentsClass_mul (idealRepresentsClass_span_singleton hιb)
        (maxIdealClass_spec (Ideal.map ι I₀) (map_ι_ne_bot hrep.choose_spec.2.1.1))
    have hR : IdealRepresentsClass (Ideal.span {ι a} * Ideal.map ι I)
        (maxIdealClass (Ideal.map ι I) (map_ι_ne_bot (idealRepresentsClass_ne_bot hrc))) := by
      simpa [one_mul] using idealRepresentsClass_mul (idealRepresentsClass_span_singleton hιa)
        (maxIdealClass_spec (Ideal.map ι I) (map_ι_ne_bot (idealRepresentsClass_ne_bot hrc)))
    rw [hmap_eq] at hL
    exact idealRepresentsClass_unique hL hR
  let ψ : picOrder D →* ClassGroup (quadInt D₀) :=
    MonoidHom.mk' ψ_fun (by
      intro c₁ c₂
      rcases exists_coprime_ideal_in_class.1 D hD_disc f hf1 c₁ with
        ⟨I₁, _, _, hrc₁⟩
      rcases exists_coprime_ideal_in_class.1 D hD_disc f hf1 c₂ with
        ⟨I₂, _, _, hrc₂⟩
      have hrc₁₂ : RepresentsPicClass D (I₁ * I₂) (c₁ * c₂) :=
        idealRepresentsClass_mul hrc₁ hrc₂
      rw [ψ_spec I₁ c₁ hrc₁, ψ_spec I₂ c₂ hrc₂, ψ_spec (I₁ * I₂) (c₁ * c₂) hrc₁₂]
      let c_LHS := maxIdealClass (Ideal.map ι (I₁ * I₂))
        (map_ι_ne_bot (idealRepresentsClass_ne_bot hrc₁₂))
      have hmap_LHS : IdealRepresentsClass (Ideal.map ι (I₁ * I₂)) c_LHS :=
        maxIdealClass_spec (Ideal.map ι (I₁ * I₂))
          (map_ι_ne_bot (idealRepresentsClass_ne_bot hrc₁₂))
      rw [Ideal.map_mul] at hmap_LHS
      have hmap_RHS := idealRepresentsClass_mul
        (maxIdealClass_spec (Ideal.map ι I₁) (map_ι_ne_bot (idealRepresentsClass_ne_bot hrc₁)))
        (maxIdealClass_spec (Ideal.map ι I₂) (map_ι_ne_bot (idealRepresentsClass_ne_bot hrc₂)))
      exact idealRepresentsClass_unique hmap_LHS hmap_RHS)
  have hψ_surj : Function.Surjective ψ := by
    intro c'
    rcases exists_coprime_ideal_in_class.2 D₀ hD₀ f hf1 c' with ⟨J, hJcop, hJrep⟩
    let I := Ideal.comap ι J
    have hIcop : IsCoprimeIdeal D I f := (hcontr J hJcop).1
    have hmapI : Ideal.map ι I = J := (hcontr J hJcop).2.1
    rcases (hinv I hIcop).2.1 with ⟨c, hIrep⟩
    refine ⟨c, ?_⟩
    change ψ_fun c = c'
    rw [ψ_spec I c hIrep]
    let c_map := maxIdealClass (Ideal.map ι I) (map_ι_ne_bot hIcop.1)
    have hspec : IdealRepresentsClass (Ideal.map ι I) c_map :=
      maxIdealClass_spec (Ideal.map ι I) (map_ι_ne_bot hIcop.1)
    rw [hmapI] at hspec
    exact idealRepresentsClass_unique hspec hJrep
  -- Construct φ : (quadInt D₀ ⧸ (f))ˣ →* picOrder D
  have comap_inv_of_isUnit : ∀ α : quadInt D₀, IsUnit (mkQ α) →
      IsInvertibleIdeal D (Ideal.comap ι (Ideal.span {α})) := by
    intro α hu
    have hcop_max := (isUnit_mkQ_iff_coprime α).mp hu
    have hcop_ord := (hcontr (Ideal.span {α}) hcop_max).1
    exact (hinv _ hcop_ord).2.1
  let φ_fun : (quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)})ˣ → picOrder D := fun u =>
    let hlift := Ideal.Quotient.mk_surjective (u : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)})
    (comap_inv_of_isUnit hlift.choose (by rw [hlift.choose_spec]; exact u.isUnit)).choose
  have φ_spec : ∀ (u : (quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)})ˣ)
      (α : quadInt D₀) (hα : mkQ α = (u : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}))
      (c : picOrder D)
      (hc : RepresentsPicClass D (Ideal.comap ι (Ideal.span {α})) c),
      φ_fun u = c := by
    intro u α hα c hc
    let hlift := Ideal.Quotient.mk_surjective (u : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)})
    let α₀ := hlift.choose
    have hα₀ : mkQ α₀ = (u : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) := hlift.choose_spec
    have hc₀ : RepresentsPicClass D (Ideal.comap ι (Ideal.span {α₀})) (φ_fun u) :=
      (comap_inv_of_isUnit α₀ (by rw [hα₀]; exact u.isUnit)).choose_spec
    rcases Ideal.Quotient.mk_surjective (↑(u⁻¹) : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) with
      ⟨β, hβ⟩
    have hu_β : IsUnit (mkQ β) := by rw [hβ]; exact (u⁻¹).isUnit
    rcases comap_inv_of_isUnit β hu_β with ⟨c_β, hc_β⟩
    have hcop_α : IsCoprimeMaxIdeal D₀ (Ideal.span {α}) f :=
      (isUnit_mkQ_iff_coprime α).mp (by rw [hα]; exact u.isUnit)
    have hcop_α₀ : IsCoprimeMaxIdeal D₀ (Ideal.span {α₀}) f :=
      (isUnit_mkQ_iff_coprime α₀).mp (by rw [hα₀]; exact u.isUnit)
    have hcop_β : IsCoprimeMaxIdeal D₀ (Ideal.span {β}) f :=
      (isUnit_mkQ_iff_coprime β).mp hu_β
    have prod_eq_one : ∀ (γ : quadInt D₀) (c_γ : picOrder D),
        mkQ γ = (u : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) →
        IsCoprimeMaxIdeal D₀ (Ideal.span {γ}) f →
        RepresentsPicClass D (Ideal.comap ι (Ideal.span {γ})) c_γ →
        c_γ * c_β = 1 := by
      intro γ c_γ hγ hcop_γ hc_γ
      have hdiff : γ * β - 1 ∈ Ideal.span {(f : quadInt D₀)} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change mkQ (γ * β - 1) = 0
        rw [map_sub, map_mul, hγ, hβ, Units.mul_inv, map_one, sub_self]
      rcases Ideal.mem_span_singleton.mp hdiff with ⟨δ, hδ⟩
      have hγβ_range : ∃ ξ : quadOrder D, ι ξ = γ * β := by
        rw [range_ι_iff]
        refine ⟨1, δ, ?_⟩
        push_cast
        linear_combination hδ
      rcases hγβ_range with ⟨ξ, hξ⟩
      have hu_ξ : IsUnit (mkQ (ι ξ)) := by
        rw [hξ, map_mul, hγ, hβ, Units.mul_inv]
        exact isUnit_one
      obtain ⟨hξ_ne, hcomap_ξ⟩ := comap_span_of_isUnit_mkQ ξ hu_ξ
      have hmul_comap : Ideal.comap ι (Ideal.span {γ * β}) =
          Ideal.comap ι (Ideal.span {γ}) * Ideal.comap ι (Ideal.span {β}) := by
        rw [← Ideal.span_singleton_mul_span_singleton]
        exact (hcontr_mul _ _ hcop_γ hcop_β).2
      have hrep_prod : IdealRepresentsClass (Ideal.span {ξ}) (c_γ * c_β) := by
        rw [← hcomap_ξ, hξ, hmul_comap]
        exact idealRepresentsClass_mul hc_γ hc_β
      exact idealRepresentsClass_unique hrep_prod (idealRepresentsClass_span_singleton hξ_ne)
    have h1 := prod_eq_one α₀ (φ_fun u) hα₀ hcop_α₀ hc₀
    have h2 := prod_eq_one α c hα hcop_α hc
    exact mul_right_cancel (h1.trans h2.symm)
  let φ : (quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)})ˣ →* picOrder D :=
    MonoidHom.mk' φ_fun (by
      intro u₁ u₂
      rcases Ideal.Quotient.mk_surjective (u₁ : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) with
        ⟨α₁, hα₁⟩
      rcases Ideal.Quotient.mk_surjective (u₂ : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) with
        ⟨α₂, hα₂⟩
      have hu₁ : IsUnit (mkQ α₁) := by rw [hα₁]; exact u₁.isUnit
      have hu₂ : IsUnit (mkQ α₂) := by rw [hα₂]; exact u₂.isUnit
      rcases comap_inv_of_isUnit α₁ hu₁ with ⟨c₁, hc₁⟩
      rcases comap_inv_of_isUnit α₂ hu₂ with ⟨c₂, hc₂⟩
      have hα₁₂ : mkQ (α₁ * α₂) = ((u₁ * u₂ : _) : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) := by
        rw [map_mul, hα₁, hα₂, Units.val_mul]
      have hmul_comap : Ideal.comap ι (Ideal.span {α₁ * α₂}) =
          Ideal.comap ι (Ideal.span {α₁}) * Ideal.comap ι (Ideal.span {α₂}) := by
        rw [← Ideal.span_singleton_mul_span_singleton]
        exact (hcontr_mul _ _ ((isUnit_mkQ_iff_coprime α₁).mp hu₁)
          ((isUnit_mkQ_iff_coprime α₂).mp hu₂)).2
      have hc₁₂ : IdealRepresentsClass (Ideal.comap ι (Ideal.span {α₁ * α₂}))
          (c₁ * c₂) := by
        rw [hmul_comap]
        exact idealRepresentsClass_mul hc₁ hc₂
      rw [φ_spec u₁ α₁ hα₁ c₁ hc₁, φ_spec u₂ α₂ hα₂ c₂ hc₂,
        φ_spec (u₁ * u₂) (α₁ * α₂) hα₁₂ (c₁ * c₂) hc₁₂])
  -- Exactness: φ.range = ψ.ker
  have hφ_range_eq_ψ_ker : φ.range = ψ.ker := by
    ext c
    constructor
    · rintro ⟨u, rfl⟩
      rcases Ideal.Quotient.mk_surjective (u : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) with
        ⟨α, hα⟩
      have hu : IsUnit (mkQ α) := by rw [hα]; exact u.isUnit
      have hcop_α : IsCoprimeMaxIdeal D₀ (Ideal.span {α}) f :=
        (isUnit_mkQ_iff_coprime α).mp hu
      have hα_ne : α ≠ 0 := Ideal.span_singleton_eq_bot.not.mp hcop_α.1
      rcases comap_inv_of_isUnit α hu with ⟨c₀, hc₀⟩
      have hφu : φ u = c₀ := φ_spec u α hα c₀ hc₀
      change ψ (φ u) = 1
      rw [hφu]
      change ψ_fun c₀ = 1
      rw [ψ_spec _ c₀ hc₀]
      have hmap_eq : Ideal.map ι (Ideal.comap ι (Ideal.span {α})) = Ideal.span {α} :=
        (hcontr (Ideal.span {α}) hcop_α).2.1
      let c_map := maxIdealClass (Ideal.map ι (Ideal.comap ι (Ideal.span {α})))
        (map_ι_ne_bot (idealRepresentsClass_ne_bot hc₀))
      have hspec : IdealRepresentsClass (Ideal.map ι (Ideal.comap ι (Ideal.span {α}))) c_map :=
        maxIdealClass_spec (Ideal.map ι (Ideal.comap ι (Ideal.span {α})))
          (map_ι_ne_bot (idealRepresentsClass_ne_bot hc₀))
      rw [hmap_eq] at hspec
      exact idealRepresentsClass_unique hspec (idealRepresentsClass_span_singleton hα_ne)
    · intro hc_ker
      rcases exists_coprime_ideal_in_class.1 D hD_disc f hf1 c with
        ⟨I, _, hIcop, hIrep⟩
      have hψc : maxIdealClass (Ideal.map ι I) (map_ι_ne_bot hIcop.1) = 1 := by
        rw [← ψ_spec I c hIrep]
        exact hc_ker
      have hrep1 : IdealRepresentsClass (Ideal.map ι I) 1 := by
        rw [← hψc]
        exact maxIdealClass_spec (Ideal.map ι I) (map_ι_ne_bot hIcop.1)
      rcases idealRepresentsClass_one_iff hrep1 with ⟨α, _, hmap_span⟩
      have hcop_α : IsCoprimeMaxIdeal D₀ (Ideal.span {α}) f := by
        rw [← hmap_span]
        exact (hext I hIcop).1
      have hu : IsUnit (mkQ α) := (isUnit_mkQ_iff_coprime α).mpr hcop_α
      let u := hu.unit
      have hcomap_eq : Ideal.comap ι (Ideal.span {α}) = I := by
        rw [← hmap_span]
        exact (hext I hIcop).2.1
      refine ⟨u, ?_⟩
      change φ_fun u = c
      have hu_spec : mkQ α = (u : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) :=
        (IsUnit.unit_spec hu).symm
      have hrep_u : IdealRepresentsClass (Ideal.comap ι (Ideal.span {α})) c := by
        rw [hcomap_eq]
        exact hIrep
      exact φ_spec u α hu_spec c hrep_u
  -- Kernel of φ and descent to conductorQuotGroup D₀ f ⧸ H
  have hZ_le_ker : (conductorZModMap D₀ f).range ≤ φ.ker := by
    rintro _ ⟨v, rfl⟩
    let m : ℤ := ((v : ZMod f).val : ℤ)
    have hm_zmod : (m : ZMod f) = (v : ZMod f) := by simp [m]
    have hm_mk : mkQ (ι (m : quadOrder D)) =
        ((conductorZModMap D₀ f v : _) : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) := by
      change mkQ (ι (m : quadOrder D)) = conductorZModRingHom D₀ f (v : ZMod f)
      rw [← hm_zmod, map_intCast, map_intCast, map_intCast]
    have hum : IsUnit (mkQ (ι (m : quadOrder D))) := by
      rw [hm_mk]
      exact (conductorZModMap D₀ f v).isUnit
    obtain ⟨hm_ne, hcomap_m⟩ := comap_span_of_isUnit_mkQ (m : quadOrder D) hum
    have hrep1 : IdealRepresentsClass
        (Ideal.comap ι (Ideal.span {ι (m : quadOrder D)})) 1 := by
      rw [hcomap_m]
      exact idealRepresentsClass_span_singleton hm_ne
    exact φ_spec (conductorZModMap D₀ f v) (ι (m : quadOrder D)) hm_mk 1 hrep1
  let φ₁ : conductorQuotGroup D₀ f →* picOrder D :=
    QuotientGroup.lift (conductorZModMap D₀ f).range φ hZ_le_ker
  have hφ₁_ker_eq_H : φ₁.ker = H := by
    rw [hH]
    ext g
    rcases QuotientGroup.mk'_surjective (conductorZModMap D₀ f).range g with ⟨u, rfl⟩
    change φ u = 1 ↔ QuotientGroup.mk' (conductorZModMap D₀ f).range u ∈ φU.range
    constructor
    · intro hφu
      rcases Ideal.Quotient.mk_surjective (u : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) with
        ⟨α, hα⟩
      have hu : IsUnit (mkQ α) := by rw [hα]; exact u.isUnit
      have hcop_α : IsCoprimeMaxIdeal D₀ (Ideal.span {α}) f :=
        (isUnit_mkQ_iff_coprime α).mp hu
      rcases comap_inv_of_isUnit α hu with ⟨c₀, hc₀⟩
      have hc₀_eq : c₀ = 1 := by
        rw [← φ_spec u α hα c₀ hc₀]
        exact hφu
      rw [hc₀_eq] at hc₀
      rcases idealRepresentsClass_one_iff hc₀ with ⟨ξ, _, hcomap_ξ⟩
      have hspan_eq : Ideal.span {α} = Ideal.span {ι ξ} := by
        calc Ideal.span {α}
            = Ideal.map ι (Ideal.comap ι (Ideal.span {α})) :=
              ((hcontr (Ideal.span {α}) hcop_α).2.1).symm
          _ = Ideal.map ι (Ideal.span {ξ}) := by rw [hcomap_ξ]
          _ = Ideal.span {ι ξ} := by rw [Ideal.map_span, Set.image_singleton]
      have hassoc : Associated (ι ξ) α :=
        Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm
      rcases hassoc with ⟨ε, hε⟩
      rcases (range_ι_iff (ι ξ)).mp ⟨ξ, rfl⟩ with ⟨m, γ, hmγ⟩
      have hmk_α : (u : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) =
          mkQ (ε : quadInt D₀) * mkQ (m : quadInt D₀) := by
        have hfg : mkQ ((f : quadInt D₀) * γ) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨γ, rfl⟩)
        rw [← hα, ← hε, hmγ, map_mul, map_add, hfg, add_zero, mul_comm]
      have hum_mk : IsUnit (mkQ (m : quadInt D₀)) := by
        have heq_m : mkQ (m : quadInt D₀) =
            ((Units.map mkQ.toMonoidHom ε⁻¹ * u : _) :
              quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) := by
          change mkQ (m : quadInt D₀) =
            mkQ (↑(ε⁻¹) : quadInt D₀) * (u : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)})
          rw [hmk_α, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
        rw [heq_m]
        exact (Units.map mkQ.toMonoidHom ε⁻¹ * u).isUnit
      let v : (ZMod f)ˣ := (isUnit_zmod_of_isUnit_mkQ m hum_mk).unit
      have hu_eq : u = Units.map mkQ.toMonoidHom ε * conductorZModMap D₀ f v := by
        apply Units.ext
        change (u : quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) =
          mkQ (ε : quadInt D₀) * conductorZModRingHom D₀ f (v : ZMod f)
        have hv_eq : (v : ZMod f) = (m : ZMod f) := IsUnit.unit_spec _
        rw [hv_eq, hmk_α, map_intCast, map_intCast]
      refine ⟨ε, ?_⟩
      change (QuotientGroup.mk (Units.map mkQ.toMonoidHom ε) : conductorQuotGroup D₀ f) =
        QuotientGroup.mk u
      rw [QuotientGroup.eq]
      refine ⟨v, ?_⟩
      rw [hu_eq, inv_mul_cancel_left]
    · rintro ⟨ε, hε⟩
      have hdiff_Z : (Units.map mkQ.toMonoidHom ε)⁻¹ * u ∈ (conductorZModMap D₀ f).range := by
        change (QuotientGroup.mk (Units.map mkQ.toMonoidHom ε) : conductorQuotGroup D₀ f) =
          QuotientGroup.mk u at hε
        exact QuotientGroup.eq.mp hε
      rcases hdiff_Z with ⟨v, hv⟩
      have hu_eq : u = Units.map mkQ.toMonoidHom ε * conductorZModMap D₀ f v := by
        rw [hv, mul_inv_cancel_left]
      have hφ_ε : φ (Units.map mkQ.toMonoidHom ε) = 1 := by
        have hspan_top : Ideal.span {(ε : quadInt D₀)} = ⊤ :=
          Ideal.span_singleton_eq_top.mpr ε.isUnit
        have hcomap_top : Ideal.comap ι (Ideal.span {(ε : quadInt D₀)}) =
            Ideal.span {(1 : quadOrder D)} := by
          rw [hspan_top, Ideal.comap_top, Ideal.span_singleton_one]
        have hrep1 : IdealRepresentsClass
            (Ideal.comap ι (Ideal.span {(ε : quadInt D₀)})) 1 := by
          rw [hcomap_top]
          exact idealRepresentsClass_span_singleton one_ne_zero
        exact φ_spec (Units.map mkQ.toMonoidHom ε) (ε : quadInt D₀) rfl 1 hrep1
      have hφ_v : φ (conductorZModMap D₀ f v) = 1 := hZ_le_ker ⟨v, rfl⟩
      rw [hu_eq, map_mul, hφ_ε, hφ_v, one_mul]
  let ι_hom : (conductorQuotGroup D₀ f ⧸ H) →* picOrder D :=
    QuotientGroup.lift H φ₁ (le_of_eq hφ₁_ker_eq_H.symm)
  have hι_hom_inj : Function.Injective ι_hom := by
    intro x y hxy
    rcases QuotientGroup.mk'_surjective H x with ⟨g₁, rfl⟩
    rcases QuotientGroup.mk'_surjective H y with ⟨g₂, rfl⟩
    change (QuotientGroup.mk g₁ : conductorQuotGroup D₀ f ⧸ H) = QuotientGroup.mk g₂
    rw [QuotientGroup.eq, ← hφ₁_ker_eq_H, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact hxy
  have hι_hom_range : ι_hom.range = ψ.ker := by
    rw [← hφ_range_eq_ψ_ker]
    ext c
    constructor
    · rintro ⟨x, rfl⟩
      rcases QuotientGroup.mk'_surjective H x with ⟨g, rfl⟩
      rcases QuotientGroup.mk'_surjective (conductorZModMap D₀ f).range g with ⟨u, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨QuotientGroup.mk' H (QuotientGroup.mk' (conductorZModMap D₀ f).range u), rfl⟩
  -- Finiteness of picOrder D
  have hfin_cl : Finite (ClassGroup (quadInt D₀)) := (N3Tot_eq_half_sum.1 D₀ hD₀).1
  have hfin_Kf : Finite (conductorQuotGroup D₀ f ⧸ H) :=
    Finite.of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
  have hfin_ker : Finite ψ.ker := by
    rw [← hι_hom_range]
    exact Finite.of_surjective ι_hom.rangeRestrict ι_hom.rangeRestrict_surjective
  have hfin_quot_ker : Finite (picOrder D ⧸ ψ.ker) :=
    Finite.of_injective (QuotientGroup.kerLift ψ) (QuotientGroup.kerLift_injective ψ)
  have hfin_pic : Finite (picOrder D) :=
    finite_of_quotient_and_subgroup ψ.ker
  -- Part (3): 3-torsion cardinality inequality
  let ψ₃ : pic3Subgroup D →* cl3Subgroup D₀ :=
    { toFun := fun c => ⟨ψ c.1, by
        have hc3 : c.1 ^ 3 = 1 := c.2
        change (ψ c.1) ^ 3 = 1
        rw [← map_pow, hc3, map_one]⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun a b => Subtype.ext (map_mul ψ a.1 b.1) }
  have hcard_ker3 : Nat.card ψ₃.ker =
      Nat.card {x : conductorQuotGroup D₀ f ⧸ H // x ^ 3 = 1} := by
    symm
    apply Nat.card_congr
    refine Equiv.ofBijective
      (fun x => ⟨⟨ι_hom x.1, by
          change (ι_hom x.1) ^ 3 = 1
          rw [← map_pow, x.2, map_one]⟩, by
        rw [MonoidHom.mem_ker]
        apply Subtype.ext
        change ψ (ι_hom x.1) = 1
        rw [← MonoidHom.mem_ker, ← hι_hom_range]
        exact ⟨x.1, rfl⟩⟩)
      ⟨by
        intro x₁ x₂ hx
        apply Subtype.ext
        apply hι_hom_inj
        exact congrArg (fun z : ψ₃.ker => z.1.1) hx,
      by
        rintro ⟨⟨c, hc3⟩, hcker⟩
        have hc_mem : c ∈ ι_hom.range := by
          rw [hι_hom_range, MonoidHom.mem_ker]
          exact congrArg Subtype.val (MonoidHom.mem_ker.mp hcker)
        rcases hc_mem with ⟨x, rfl⟩
        have hx3 : x ^ 3 = 1 := by
          apply hι_hom_inj
          rw [map_pow, map_one]
          exact hc3
        refine ⟨⟨x, hx3⟩, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        rfl⟩
  have hquot_le : Nat.card (pic3Subgroup D ⧸ ψ₃.ker) ≤ Nat.card (cl3Subgroup D₀) := by
    have : Finite (cl3Subgroup D₀) := (N3Tot_eq_half_sum.1 D₀ hD₀).2.1
    have : Finite (pic3Subgroup D ⧸ ψ₃.ker) :=
      Finite.of_injective (QuotientGroup.kerLift ψ₃) (QuotientGroup.kerLift_injective ψ₃)
    let _ := Fintype.ofFinite (cl3Subgroup D₀)
    let _ := Fintype.ofFinite (pic3Subgroup D ⧸ ψ₃.ker)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (QuotientGroup.kerLift ψ₃)
      (QuotientGroup.kerLift_injective ψ₃)
  have hcard_pic3_le : Nat.card (pic3Subgroup D) ≤
      Nat.card {x : conductorQuotGroup D₀ f ⧸ H // x ^ 3 = 1} *
        Nat.card (cl3Subgroup D₀) := by
    rw [nat_card_eq_quotient_mul_subgroup ψ₃.ker, hcard_ker3, mul_comm]
    exact Nat.mul_le_mul_left _ hquot_le
  exact ⟨⟨⟨ι_hom, ψ, hι_hom_inj, hι_hom_range, hψ_surj⟩, hfin_pic⟩, hcard_pic3_le⟩

end Cl3DhN2Lattice
end
