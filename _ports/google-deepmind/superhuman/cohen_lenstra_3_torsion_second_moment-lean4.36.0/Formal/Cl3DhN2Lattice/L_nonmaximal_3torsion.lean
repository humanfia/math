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
import Formal.Cl3DhN2Lattice.L_quad_order_basis
import Formal.Cl3DhN2Lattice.L_cox_ext_contr
import Formal.Cl3DhN2Lattice.L_cox_exact_seq
import Formal.Cl3DhN2Lattice.L_quot_3torsion_bound
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_reduced_form

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private def quotientSpanNatMulEquiv {R : Type*} [CommRing R] {a b : ℕ} (hab : Nat.Coprime a b) :
    (R ⧸ Ideal.span {((a * b : ℕ) : R)}) ≃+*
      (R ⧸ Ideal.span {(a : R)}) × (R ⧸ Ideal.span {(b : R)}) := by
  let I : Ideal R := Ideal.span {(a : R)}
  let J : Ideal R := Ideal.span {(b : R)}
  let K : Ideal R := Ideal.span {((a * b : ℕ) : R)}
  let f : (R ⧸ K) →+* (R ⧸ I) × (R ⧸ J) :=
    Ideal.Quotient.lift K ((Ideal.Quotient.mk I).prod (Ideal.Quotient.mk J)) (fun x hx => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [Nat.cast_mul]
      apply Prod.ext
      · change Ideal.Quotient.mk I ((a : R) * (b : R) * r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_assoc]
        exact dvd_mul_right _ _
      · change Ideal.Quotient.mk J ((a : R) * (b : R) * r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨(a : R) * r, by ring⟩)
  refine RingEquiv.ofBijective f ?_
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
  have huvR : (u : R) * (a : R) + (v : R) * (b : R) = 1 := by
    have h := congrArg (Int.castRingHom R) huv
    simpa using h
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk I x = 0 := congrArg Prod.fst hx
    have h2 : Ideal.Quotient.mk J x = 0 := congrArg Prod.snd hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h2)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Nat.cast_mul]
    refine ⟨s * (u : R) + r * (v : R), ?_⟩
    calc
      x = x * ((u : R) * (a : R) + (v : R) * (b : R)) := by rw [huvR, mul_one]
      _ = ((b : R) * s) * ((u : R) * (a : R)) + ((a : R) * r) * ((v : R) * (b : R)) := by
            rw [mul_add, ← hs, ← hr]
      _ = (a : R) * (b : R) * (s * (u : R) + r * (v : R)) := by ring
  · rintro ⟨x, y⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk K (y * ((u : R) * (a : R)) + x * ((v : R) * (b : R))), ?_⟩
    apply Prod.ext
    · change Ideal.Quotient.mk I (y * ((u : R) * (a : R)) + x * ((v : R) * (b : R))) =
        Ideal.Quotient.mk I x
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨(u : R) * (y - x), ?_⟩
      have hvb : (v : R) * (b : R) = 1 - (u : R) * (a : R) := eq_sub_of_add_eq' huvR
      rw [hvb]
      ring
    · change Ideal.Quotient.mk J (y * ((u : R) * (a : R)) + x * ((v : R) * (b : R))) =
        Ideal.Quotient.mk J y
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨(v : R) * (x - y), ?_⟩
      have hua : (u : R) * (a : R) = 1 - (v : R) * (b : R) := eq_sub_of_add_eq huvR
      rw [hua]
      ring

private def quotientProdEquivOfEquiv
    {G A B : Type*} [Group G] [Group A] [Group B]
    (e : G ≃* A × B)
    (NG : Subgroup G) (NA : Subgroup A) (NB : Subgroup B)
    [NG.Normal] [NA.Normal] [NB.Normal]
    (hN : ∀ g : G, g ∈ NG ↔ (e g).1 ∈ NA ∧ (e g).2 ∈ NB) :
    (G ⧸ NG) ≃* (A ⧸ NA) × (B ⧸ NB) := by
  let φ : G →* (A ⧸ NA) × (B ⧸ NB) :=
    MonoidHom.prod
      ((QuotientGroup.mk' NA).comp ((MonoidHom.fst A B).comp e.toMonoidHom))
      ((QuotientGroup.mk' NB).comp ((MonoidHom.snd A B).comp e.toMonoidHom))
  let ψ : (G ⧸ NG) →* (A ⧸ NA) × (B ⧸ NB) :=
    QuotientGroup.lift NG φ (fun g hg => by
      obtain ⟨ha, hb⟩ := (hN g).mp hg
      apply Prod.ext
      · show (QuotientGroup.mk (e g).1 : A ⧸ NA) = 1
        exact (QuotientGroup.eq_one_iff _).mpr ha
      · show (QuotientGroup.mk (e g).2 : B ⧸ NB) = 1
        exact (QuotientGroup.eq_one_iff _).mpr hb)
  refine MulEquiv.ofBijective ψ ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : ψ (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hxy, mul_inv_cancel]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x * y⁻¹)
    rw [← hg] at h1
    have h1' : ((QuotientGroup.mk (e g).1 : A ⧸ NA), (QuotientGroup.mk (e g).2 : B ⧸ NB)) =
        (1, 1) := h1
    have ha : (e g).1 ∈ NA := (QuotientGroup.eq_one_iff _).mp (congrArg Prod.fst h1')
    have hb : (e g).2 ∈ NB := (QuotientGroup.eq_one_iff _).mp (congrArg Prod.snd h1')
    have hxy1 : x * y⁻¹ = 1 := by
      rw [← hg]
      exact (QuotientGroup.eq_one_iff g).mpr ((hN g).mpr ⟨ha, hb⟩)
    exact mul_inv_eq_one.mp hxy1
  · rintro ⟨qa, qb⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective qa
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qb
    refine ⟨QuotientGroup.mk (e.symm (a, b)), ?_⟩
    change ((QuotientGroup.mk (e (e.symm (a, b))).1 : A ⧸ NA),
        (QuotientGroup.mk (e (e.symm (a, b))).2 : B ⧸ NB)) =
      (QuotientGroup.mk a, QuotientGroup.mk b)
    rw [e.apply_symm_apply]

private def threeTorsionProdEquiv {G A B : Type*} [Monoid G] [Monoid A] [Monoid B]
    (e : G ≃* A × B) :
    {x : G // x ^ 3 = 1} ≃ {a : A // a ^ 3 = 1} × {b : B // b ^ 3 = 1} where
  toFun x :=
    (⟨(e x.1).1, by
        have h := congrArg Prod.fst (map_pow e x.1 3)
        simpa [x.2] using h.symm⟩,
      ⟨(e x.1).2, by
        have h := congrArg Prod.snd (map_pow e x.1 3)
        simpa [x.2] using h.symm⟩)
  invFun p :=
    ⟨e.symm (p.1.1, p.2.1), by
      rw [← map_pow]
      have h : ((p.1.1, p.2.1) : A × B) ^ 3 = 1 := Prod.ext p.1.2 p.2.2
      rw [h, map_one]⟩
  left_inv x := Subtype.ext (by simp)
  right_inv p := Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))

private theorem card_threeTorsion_quotient_of_mulEquiv
    {G A B : Type*} [Group G] [Group A] [Group B]
    (e : G ≃* A × B)
    (NG : Subgroup G) (NA : Subgroup A) (NB : Subgroup B)
    [NG.Normal] [NA.Normal] [NB.Normal]
    (hN : ∀ g : G, g ∈ NG ↔ (e g).1 ∈ NA ∧ (e g).2 ∈ NB) :
    Nat.card {x : G ⧸ NG // x ^ 3 = 1} =
      Nat.card {x : A ⧸ NA // x ^ 3 = 1} * Nat.card {x : B ⧸ NB // x ^ 3 = 1} := by
  rw [Nat.card_congr (threeTorsionProdEquiv (quotientProdEquivOfEquiv e NG NA NB hN)),
    Nat.card_prod]

private theorem card_quotUnits_three_torsion_of_ringEquiv
    {S S₁ S₂ T T₁ T₂ : Type*}
    [CommRing S] [CommRing S₁] [CommRing S₂]
    [CommRing T] [CommRing T₁] [CommRing T₂]
    (eS : S ≃+* S₁ × S₂) (eT : T ≃+* T₁ × T₂)
    (hT : Function.Surjective (Int.cast : ℤ → T))
    (g : T →+* S) (g₁ : T₁ →+* S₁) (g₂ : T₂ →+* S₂) :
    Nat.card {x : Sˣ ⧸ (Units.map g.toMonoidHom).range // x ^ 3 = 1} =
      Nat.card {x : S₁ˣ ⧸ (Units.map g₁.toMonoidHom).range // x ^ 3 = 1} *
        Nat.card {x : S₂ˣ ⧸ (Units.map g₂.toMonoidHom).range // x ^ 3 = 1} := by
  let eU : Sˣ ≃* S₁ˣ × S₂ˣ := (Units.mapEquiv eS.toMulEquiv).trans MulEquiv.prodUnits
  let eTU : Tˣ ≃* T₁ˣ × T₂ˣ := (Units.mapEquiv eT.toMulEquiv).trans MulEquiv.prodUnits
  have hcomm_ring : ∀ z : T, eS (g z) = (g₁ (eT z).1, g₂ (eT z).2) := by
    intro z
    obtain ⟨m, rfl⟩ := hT z
    rw [map_intCast, map_intCast, map_intCast]
    apply Prod.ext <;> simp
  have hcomm_units : ∀ w : Tˣ,
      eU (Units.map g.toMonoidHom w) =
        (Units.map g₁.toMonoidHom (eTU w).1, Units.map g₂.toMonoidHom (eTU w).2) := by
    intro w
    apply Prod.ext <;> apply Units.ext
    · exact congrArg Prod.fst (hcomm_ring (w : T))
    · exact congrArg Prod.snd (hcomm_ring (w : T))
  refine card_threeTorsion_quotient_of_mulEquiv eU _ _ _ (fun x => ?_)
  constructor
  · rintro ⟨w, rfl⟩
    rw [hcomm_units]
    exact ⟨⟨(eTU w).1, rfl⟩, ⟨(eTU w).2, rfl⟩⟩
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    refine ⟨eTU.symm (w₁, w₂), eU.injective ?_⟩
    rw [hcomm_units, MulEquiv.apply_symm_apply]
    exact Prod.ext hw₁ hw₂

private theorem quot_three_torsion_le_three_of_comm
    {G : Type} [Group G] [Finite G] (hcomm : ∀ x y : G, x * y = y * x)
    (H : Subgroup G) [H.Normal] (hH : Nat.card H ∈ ({1, 2, 3} : Set ℕ)) :
    Nat.card {x : G ⧸ H // x ^ 3 = 1} ≤ 3 * Nat.card {g : G // g ^ 3 = 1} := by
  let instCG : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  have h1 := local_conductor_group_3torsion_le_three.{0}.1
  exact @h1 G instCG ‹Finite G› H hH

private theorem card_conductorQuotGroup_three_torsion_le
    (D₀ : ℕ) (hD₀ : IsNegFundDisc D₀) :
    ∀ f : ℕ, 1 ≤ f → Nat.Coprime f 6 →
      Nat.card {x : conductorQuotGroup D₀ f // x ^ 3 = 1} ≤ 3 ^ f.primeFactors.card := (by
  intro f
  induction f using Nat.strong_induction_on with
  | ind f ih =>
    intro hf hcop
    by_cases hf1 : f = 1
    · subst hf1
      have : Subsingleton (conductorQuotGroup D₀ 1) := by
        refine ⟨fun x y => ?_⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
        congr 1
        apply Units.ext
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
          (x : quadInt D₀ ⧸ Ideal.span {((1 : ℕ) : quadInt D₀)})
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
          (y : quadInt D₀ ⧸ Ideal.span {((1 : ℕ) : quadInt D₀)})
        rw [← hx, ← hy, Ideal.Quotient.eq, Nat.cast_one, Ideal.span_singleton_one]
        trivial
      simp
    · set q := f.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqdvd : q ∣ f := Nat.minFac_dvd f
      set e := f.factorization q
      have he : 1 ≤ e := hq.factorization_pos_of_dvd (by omega) hqdvd
      set a := q ^ e
      set b := f / a
      have hadvd : a ∣ f := Nat.ordProj_dvd f q
      have hab_mul : a * b = f := Nat.mul_div_cancel' hadvd
      have ha_ge : 2 ≤ a := by
        calc
          2 ≤ q := hq.two_le
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos he
      have hb_pos : 1 ≤ b :=
        Nat.pos_of_ne_zero fun hb0 => by rw [hb0, mul_zero] at hab_mul; omega
      have hb_lt : b < f := by nlinarith
      have hq_not_dvd_b : ¬ q ∣ b := by
        rintro ⟨k, hk⟩
        have hdiv : q ^ (e + 1) ∣ f := ⟨k, by rw [pow_succ, mul_assoc, ← hk, hab_mul]⟩
        have hle : e + 1 ≤ f.factorization q :=
          (hq.pow_dvd_iff_le_factorization (by omega)).mp hdiv
        omega
      have hab_cop : Nat.Coprime a b :=
        (hq.coprime_iff_not_dvd.mpr hq_not_dvd_b).pow_left e
      have hb_cop6 : Nat.Coprime b 6 :=
        hcop.coprime_dvd_left ⟨a, by rw [mul_comm, hab_mul]⟩
      have hq5 : 5 ≤ q := by
        have hq2 : q ≠ 2 := by
          intro h
          have hd : 2 ∣ Nat.gcd f 6 := Nat.dvd_gcd (h ▸ hqdvd) (by norm_num)
          rw [hcop.gcd_eq_one] at hd
          norm_num at hd
        have hq3 : q ≠ 3 := by
          intro h
          have hd : 3 ∣ Nat.gcd f 6 := Nat.dvd_gcd (h ▸ hqdvd) (by norm_num)
          rw [hcop.gcd_eq_one] at hd
          norm_num at hd
        have hq4 : q ≠ 4 := by
          intro h
          rw [h] at hq
          norm_num at hq
        have := hq.two_le
        omega
      have hmul_card :
          Nat.card {x : conductorQuotGroup D₀ f // x ^ 3 = 1} =
            Nat.card {x : conductorQuotGroup D₀ a // x ^ 3 = 1} *
              Nat.card {x : conductorQuotGroup D₀ b // x ^ 3 = 1} := by
        rw [← hab_mul]
        exact card_quotUnits_three_torsion_of_ringEquiv
          (quotientSpanNatMulEquiv (R := quadInt D₀) hab_cop)
          (ZMod.chineseRemainder hab_cop)
          (fun z => by
            obtain ⟨m, hm⟩ :=
              Ideal.Quotient.mk_surjective ((Int.quotientSpanNatEquivZMod (a * b)).symm z)
            refine ⟨m, ?_⟩
            have h1 := congrArg (Int.quotientSpanNatEquivZMod (a * b)) hm
            rw [RingEquiv.apply_symm_apply] at h1
            rw [← h1, ← map_intCast (Int.quotientSpanNatEquivZMod (a * b)) m]
            congr 1)
          (conductorZModRingHom D₀ (a * b))
          (conductorZModRingHom D₀ a)
          (conductorZModRingHom D₀ b)
      have hloc : Nat.card {x : conductorQuotGroup D₀ a // x ^ 3 = 1} ≤ 3 :=
        local_conductor_group_3torsion_le_three.{0}.2 D₀ q e hD₀ hq hq5 he
      have hrec :
          Nat.card {x : conductorQuotGroup D₀ b // x ^ 3 = 1} ≤ 3 ^ b.primeFactors.card :=
        ih b hb_lt hb_pos hb_cop6
      have hpf : f.primeFactors.card = b.primeFactors.card + 1 := by
        have hq_not_mem : q ∉ b.primeFactors := by
          simp [Nat.mem_primeFactors, hq_not_dvd_b]
        have hpa : a.primeFactors = {q} := by
          rw [Nat.primeFactors_pow q (by omega), hq.primeFactors]
        rw [← hab_mul, Nat.primeFactors_mul (by omega) (by omega), hpa,
          Finset.singleton_union, Finset.card_insert_of_notMem hq_not_mem]
      rw [hmul_card, hpf, pow_succ']
      exact Nat.mul_le_mul hloc hrec
  )

theorem nonmaximal_pic_three_torsion_le
    (D₀ f : ℕ) (hD₀ : IsNegFundDisc D₀) (hf : 1 ≤ f) (hcop : Nat.Coprime f 6) :
    Nat.card (pic3Subgroup (f ^ 2 * D₀)) ≤
      3 ^ (f.primeFactors.card + 1) * Nat.card (cl3Subgroup D₀) := by
  by_cases hf1 : f = 1
  · subst hf1
    have hD₀_disc : IsNegDisc D₀ := by
      rcases hD₀ with ⟨hmod, _⟩ | ⟨m, rfl, hmod, _⟩
      · exact ⟨by omega, Or.inr hmod⟩
      · exact ⟨by omega, Or.inl (by omega)⟩
    obtain ⟨_, _, _, _, _, h4⟩ :=
      cox_ideal_ext_contr_bijection D₀ D₀ 1 hD₀_disc hD₀ le_rfl (by simp)
    obtain ⟨_, _, φ, _, _⟩ := h4 rfl
    have heq : pic3Subgroup D₀ ≃ cl3Subgroup D₀ :=
      { toFun := fun x => ⟨φ x.1, by
          change (φ x.1) ^ 3 = 1
          rw [← map_pow, show x.1 ^ 3 = 1 from x.2, map_one]⟩
        invFun := fun y => ⟨φ.symm y.1, by
          change (φ.symm y.1) ^ 3 = 1
          rw [← map_pow, show y.1 ^ 3 = 1 from y.2, map_one]⟩
        left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
    rw [one_pow, one_mul, Nat.card_congr heq]
    simp only [Nat.primeFactors_one, Finset.card_empty, zero_add, pow_one]
    omega
  · have hgt : 1 < f := by omega
    let H : Subgroup (conductorQuotGroup D₀ f) :=
      ((QuotientGroup.mk' (conductorZModMap D₀ f).range).comp
        (Units.map (Ideal.Quotient.mk (Ideal.span {(f : quadInt D₀)})).toMonoidHom)).range
    obtain ⟨⟨hfin, hcomm, hHcard⟩, h2⟩ :=
      picOrder_three_torsion_le_mul D₀ f hD₀ hgt H rfl
    have : Finite (conductorQuotGroup D₀ f) := hfin
    have : H.Normal := ⟨fun _ ha _ => by rw [hcomm, inv_mul_cancel_left]; exact ha⟩
    have hstep1 :
        Nat.card (pic3Subgroup (f ^ 2 * D₀)) ≤
          Nat.card {x : conductorQuotGroup D₀ f ⧸ H // x ^ 3 = 1} *
            Nat.card (cl3Subgroup D₀) :=
      h2.2
    have hHmem : Nat.card H ∈ ({1, 2, 3} : Set ℕ) := by
      simpa using hHcard
    have hstep2 :
        Nat.card {x : conductorQuotGroup D₀ f ⧸ H // x ^ 3 = 1} ≤
          3 * Nat.card {g : conductorQuotGroup D₀ f // g ^ 3 = 1} :=
      quot_three_torsion_le_three_of_comm hcomm H hHmem
    have hstep3 :
        Nat.card {g : conductorQuotGroup D₀ f // g ^ 3 = 1} ≤
          3 ^ f.primeFactors.card :=
      card_conductorQuotGroup_three_torsion_le D₀ hD₀ f hf hcop
    calc
      Nat.card (pic3Subgroup (f ^ 2 * D₀))
        ≤ Nat.card {x : conductorQuotGroup D₀ f ⧸ H // x ^ 3 = 1} *
            Nat.card (cl3Subgroup D₀) := hstep1
      _ ≤ (3 * Nat.card {g : conductorQuotGroup D₀ f // g ^ 3 = 1}) *
            Nat.card (cl3Subgroup D₀) := Nat.mul_le_mul_right _ hstep2
      _ ≤ (3 * 3 ^ f.primeFactors.card) *
            Nat.card (cl3Subgroup D₀) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hstep3)
      _ = 3 ^ (f.primeFactors.card + 1) * Nat.card (cl3Subgroup D₀) := by
            rw [pow_succ']

end Cl3DhN2Lattice
end
