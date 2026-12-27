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
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma negFundDisc_pos_and_dvd (D₀ : ℕ) (hD₀ : IsNegFundDisc D₀) :
    1 ≤ D₀ ∧ 4 ∣ D₀ * (D₀ + 1) := by
  rcases hD₀ with ⟨hmod, _⟩ | ⟨m, rfl, hm, _⟩
  · exact ⟨by omega, dvd_mul_of_dvd_right ⟨(D₀ + 1) / 4, by omega⟩ D₀⟩
  · exact ⟨by omega, dvd_mul_of_dvd_left ⟨m, rfl⟩ _⟩

private lemma monic_and_natDegree_quad {K : Type*} [Field K] (b c : K) :
    (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c).Monic ∧
      (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree = 2 := by
  have h1 : (Polynomial.C b * Polynomial.X).degree < (Polynomial.X ^ 2 : Polynomial K).degree := by
    rw [Polynomial.degree_X_pow]
    calc (Polynomial.C b * Polynomial.X).degree
        ≤ (Polynomial.C b).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
      _ < ((2 : ℕ) : WithBot ℕ) := by decide
  have h2 : (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X).degree = ((2 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
  have h3 : (Polynomial.C c : Polynomial K).degree <
      (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X).degree := by
    rw [h2]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c).degree =
      ((2 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt h3, h2]
  exact ⟨((Polynomial.monic_X_pow 2).sub_of_left h1).add_of_left h3,
    Polynomial.natDegree_eq_of_degree_eq_some hdeg⟩

private lemma eq_C_add_C_mul_X_of_degree_lt_two {K : Type*} [Field K]
    (r : Polynomial K) (hr : r.degree < ((2 : ℕ) : WithBot ℕ)) :
    r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · have hzero : r.coeff (n + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hr (WithBot.coe_le_coe.mpr (Nat.le_add_left 2 n)))
    rw [hzero]
    simp

private lemma monic_quad_quot_equiv {K : Type*} [Field K] (h : Polynomial K)
    (hh_monic : h.Monic) (hh_deg : h.natDegree = 2) :
    ∃ e : (K × K) ≃ (Polynomial K ⧸ Ideal.span {h}),
      ∀ a b : K,
        e (a, b) = Ideal.Quotient.mk (Ideal.span {h}) (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
  let f : K × K → Polynomial K ⧸ Ideal.span {h} :=
    fun ab => Ideal.Quotient.mk (Ideal.span {h}) (Polynomial.C ab.1 + Polynomial.C ab.2 * Polynomial.X)
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
      change Ideal.Quotient.mk (Ideal.span {h}) _ = Ideal.Quotient.mk (Ideal.span {h}) _ at hab
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hab
      set d : Polynomial K := Polynomial.C (a₁ - a₂) + Polynomial.C (b₁ - b₂) * Polynomial.X
      have hd_dvd : h ∣ d := by
        rcases hab with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have : (Polynomial.C a₁ + Polynomial.C b₁ * Polynomial.X) -
            (Polynomial.C a₂ + Polynomial.C b₂ * Polynomial.X) = d := by
          simp only [d, map_sub]
          ring
        rw [← this, hq]
      have hd_zero : d = 0 := by
        by_contra hne
        have hle : h.natDegree ≤ d.natDegree := Polynomial.natDegree_le_of_dvd hd_dvd hne
        have hd_le : d.natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · simp
          · refine (Polynomial.natDegree_mul_le).trans ?_
            simp
        omega
      have h0 : a₁ - a₂ = 0 := by simpa [d] using congr_arg (fun g => g.coeff 0) hd_zero
      have h1 : b₁ - b₂ = 0 := by simpa [d] using congr_arg (fun g => g.coeff 1) hd_zero
      exact Prod.ext (sub_eq_zero.mp h0) (sub_eq_zero.mp h1)
    · intro x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      set r := g % h
      have hdeg_h : h.degree = ((2 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hh_monic.ne_zero, hh_deg]
      have hr_lt : r.degree < ((2 : ℕ) : WithBot ℕ) := by
        rw [← hdeg_h]
        exact Polynomial.degree_mod_lt g hh_monic.ne_zero
      have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X :=
        eq_C_add_C_mul_X_of_degree_lt_two r hr_lt
      refine ⟨(r.coeff 0, r.coeff 1), ?_⟩
      change Ideal.Quotient.mk (Ideal.span {h}) _ = Ideal.Quotient.mk (Ideal.span {h}) g
      rw [← hr_eq, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-(g / h), ?_⟩
      have hdiv : h * (g / h) + r = g := EuclideanDomain.div_add_mod g h
      linear_combination hdiv
  exact ⟨Equiv.ofBijective f hf_bij, fun _ _ => rfl⟩

private lemma isField_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hR : IsField R) : IsField S where
  exists_pair_ne :=
    let ⟨x, y, hxy⟩ := hR.exists_pair_ne
    ⟨e x, e y, fun h => hxy (e.injective h)⟩
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    have ha' : e.symm a ≠ 0 := fun h => ha (by simpa using congr_arg e h)
    obtain ⟨b, hb⟩ := hR.mul_inv_cancel ha'
    refine ⟨e b, ?_⟩
    calc a * e b = e (e.symm a) * e b := by rw [e.apply_symm_apply]
      _ = e (e.symm a * b) := (map_mul e _ _).symm
      _ = e 1 := by rw [hb]
      _ = 1 := map_one e

private lemma not_isField_of_exists_sq_zero {R : Type*} [CommRing R]
    (h : ∃ ε : R, ε ≠ 0 ∧ ε ^ 2 = 0) : ¬ IsField R := by
  intro hF
  obtain ⟨ε, hε0, hε2⟩ := h
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel hε0
  have h1 : (1 : R) = 0 := by
    calc (1 : R) = ε * u := hu.symm
      _ = (ε * u) * (ε * u) := by rw [hu, one_mul]
      _ = ε ^ 2 * u ^ 2 := by ring
      _ = 0 := by rw [hε2, zero_mul]
  obtain ⟨x, y, hxy⟩ := hF.exists_pair_ne
  exact hxy (by rw [← mul_one x, ← mul_one y, h1, mul_zero, mul_zero])

private lemma not_ringEquiv_prod_of_exists_sq_zero {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    (h : ∃ ε : R, ε ≠ 0 ∧ ε ^ 2 = 0) : ¬ Nonempty (R ≃+* (ZMod p × ZMod p)) := by
  rintro ⟨e⟩
  obtain ⟨ε, hε0, hε2⟩ := h
  have hsq : (e ε) ^ 2 = 0 := by rw [← map_pow, hε2, map_zero]
  have h1 : (e ε).1 ^ 2 = 0 := congr_arg Prod.fst hsq
  have h2 : (e ε).2 ^ 2 = 0 := congr_arg Prod.snd hsq
  have he0 : e ε = 0 := Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2)
  exact hε0 (e.injective (by rw [he0, map_zero]))

private lemma not_isField_prod (p : ℕ) [Fact p.Prime] : ¬ IsField (ZMod p × ZMod p) := by
  intro hF
  have h10 : ((1 : ZMod p), (0 : ZMod p)) ≠ 0 := by simp
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel h10
  have h01 : (0 : ZMod p) = 1 := by simpa using congr_arg Prod.snd hu
  exact zero_ne_one h01

private lemma exists_sq_zero_ram (p : ℕ) [Fact p.Prime] :
    ∃ ε : Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2},
      ε ≠ 0 ∧ ε ^ 2 = 0 := by
  obtain ⟨e, he⟩ := monic_quad_quot_equiv ((Polynomial.X : Polynomial (ZMod p)) ^ 2)
    (Polynomial.monic_X_pow 2) (Polynomial.natDegree_X_pow 2)
  refine ⟨Ideal.Quotient.mk _ Polynomial.X, ?_, ?_⟩
  · intro h0
    have h0' : e (0, 1) = e (0, 0) := by
      rw [he, he]
      simpa using h0
    have : ((0 : ZMod p), (1 : ZMod p)) = (0, 0) := e.injective h0'
    exact one_ne_zero (congr_arg Prod.snd this)
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)

private lemma card_units_ram (p : ℕ) [Fact p.Prime] :
    Nat.card ((Polynomial (ZMod p) ⧸
      Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2})ˣ) = p * (p - 1) := by
  let I : Ideal (Polynomial (ZMod p)) := Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2}
  let A := Polynomial (ZMod p) ⧸ I
  obtain ⟨e, he⟩ := monic_quad_quot_equiv ((Polynomial.X : Polynomial (ZMod p)) ^ 2)
    (Polynomial.monic_X_pow 2) (Polynomial.natDegree_X_pow 2)
  have h01_ne : (1 : A) ≠ 0 := by
    intro h
    have : e (1, 0) = e (0, 0) := by
      rw [he, he]
      simpa using h
    exact one_ne_zero (congr_arg Prod.fst (e.injective this))
  have htoUnit : ∀ (u : (ZMod p)ˣ) (b : ZMod p),
      Ideal.Quotient.mk I (Polynomial.C (u : ZMod p) + Polynomial.C b * Polynomial.X) *
        Ideal.Quotient.mk I (Polynomial.C ((u⁻¹ : (ZMod p)ˣ) : ZMod p) -
          Polynomial.C (((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * b) * Polynomial.X) = 1 := by
    intro u b
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-Polynomial.C (((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * b ^ 2), ?_⟩
    have hu : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := u.mul_inv
    calc (Polynomial.C (u : ZMod p) + Polynomial.C b * Polynomial.X) *
            (Polynomial.C ((u⁻¹ : (ZMod p)ˣ) : ZMod p) -
              Polynomial.C (((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * b) * Polynomial.X) - 1
        = Polynomial.C ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) - 1) +
          Polynomial.C (b * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) *
            (1 - (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))) * Polynomial.X +
          Polynomial.X ^ 2 * (-Polynomial.C (((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * b ^ 2)) := by
            simp only [map_sub, map_mul, map_pow, map_one]
            ring
      _ = Polynomial.X ^ 2 * (-Polynomial.C (((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * b ^ 2)) := by
            rw [hu, sub_self, map_zero, mul_zero, map_zero, zero_mul, zero_add, zero_add]
  have hfst_ne : ∀ v : Aˣ, (e.symm (v : A)).1 ≠ 0 := by
    intro v ha
    set ab := e.symm (v : A)
    have hv : (v : A) = Ideal.Quotient.mk I (Polynomial.C ab.2 * Polynomial.X) := by
      have h1 : e (ab.1, ab.2) = (v : A) := e.apply_symm_apply (v : A)
      rw [he, ha, map_zero, zero_add] at h1
      exact h1.symm
    have hv2 : (v : A) ^ 2 = 0 := by
      rw [hv, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨Polynomial.C (ab.2 ^ 2), by simp only [map_pow]; ring⟩
    have h1 : (1 : A) = 0 := by
      calc (1 : A) = ((v : A) * (v⁻¹ : Aˣ)) ^ 2 := by rw [Units.mul_inv, one_pow]
        _ = (v : A) ^ 2 * ((v⁻¹ : Aˣ) : A) ^ 2 := by ring
        _ = 0 := by rw [hv2, zero_mul]
    exact h01_ne h1
  let uEquiv : ((ZMod p)ˣ × ZMod p) ≃ Aˣ :=
    { toFun := fun ub =>
        { val := Ideal.Quotient.mk I (Polynomial.C (ub.1 : ZMod p) + Polynomial.C ub.2 * Polynomial.X)
          inv := Ideal.Quotient.mk I (Polynomial.C ((ub.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
            Polynomial.C (((ub.1⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * ub.2) * Polynomial.X)
          val_inv := htoUnit ub.1 ub.2
          inv_val := by rw [mul_comm]; exact htoUnit ub.1 ub.2 }
      invFun := fun v => (Units.mk0 (e.symm (v : A)).1 (hfst_ne v), (e.symm (v : A)).2)
      left_inv := fun ⟨u, b⟩ => by
        have hsymm : e.symm (Ideal.Quotient.mk I
            (Polynomial.C (u : ZMod p) + Polynomial.C b * Polynomial.X)) = ((u : ZMod p), b) := by
          rw [← he]
          exact e.symm_apply_apply ((u : ZMod p), b)
        apply Prod.ext
        · apply Units.ext
          change (e.symm (Ideal.Quotient.mk I
            (Polynomial.C (u : ZMod p) + Polynomial.C b * Polynomial.X))).1 = (u : ZMod p)
          rw [hsymm]
        · change (e.symm (Ideal.Quotient.mk I
            (Polynomial.C (u : ZMod p) + Polynomial.C b * Polynomial.X))).2 = b
          rw [hsymm]
      right_inv := fun v => by
        ext
        set ab := e.symm (v : A)
        change Ideal.Quotient.mk I (Polynomial.C ab.1 + Polynomial.C ab.2 * Polynomial.X) = (v : A)
        rw [← he]
        exact e.apply_symm_apply (v : A) }
  rw [← Nat.card_congr uEquiv, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units,
    ZMod.card, Nat.card_zmod, mul_comm]

private def quot_sub_C_sq_ringEquiv (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    (Polynomial (ZMod p) ⧸
      Ideal.span {((Polynomial.X : Polynomial (ZMod p)) - Polynomial.C r) ^ 2}) ≃+*
    (Polynomial (ZMod p) ⧸
      Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2}) :=
  let I₁ : Ideal (Polynomial (ZMod p)) :=
    Ideal.span {((Polynomial.X : Polynomial (ZMod p)) - Polynomial.C r) ^ 2}
  let I₂ : Ideal (Polynomial (ZMod p)) :=
    Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2}
  let fwdRaw : Polynomial (ZMod p) →+* (Polynomial (ZMod p) ⧸ I₂) :=
    Polynomial.eval₂RingHom ((Ideal.Quotient.mk I₂).comp Polynomial.C)
      (Ideal.Quotient.mk I₂ (Polynomial.X + Polynomial.C r))
  let bwdRaw : Polynomial (ZMod p) →+* (Polynomial (ZMod p) ⧸ I₁) :=
    Polynomial.eval₂RingHom ((Ideal.Quotient.mk I₁).comp Polynomial.C)
      (Ideal.Quotient.mk I₁ (Polynomial.X - Polynomial.C r))
  let fwd : (Polynomial (ZMod p) ⧸ I₁) →+* (Polynomial (ZMod p) ⧸ I₂) :=
    Ideal.Quotient.lift I₁ fwdRaw (by
      intro g hg
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
      rw [map_mul]
      have h0 : fwdRaw ((Polynomial.X - Polynomial.C r) ^ 2) = 0 := by
        simp only [fwdRaw, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
          Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply,
          ← map_sub, ← map_pow]
        rw [add_sub_cancel_right, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [h0, zero_mul])
  let bwd : (Polynomial (ZMod p) ⧸ I₂) →+* (Polynomial (ZMod p) ⧸ I₁) :=
    Ideal.Quotient.lift I₂ bwdRaw (by
      intro g hg
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
      rw [map_mul]
      have h0 : bwdRaw (Polynomial.X ^ 2) = 0 := by
        simp only [bwdRaw, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          ← map_pow]
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [h0, zero_mul])
  have hleft : bwd.comp fwd = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext'
    · ext a
      simp [fwd, bwd, fwdRaw, bwdRaw]
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, fwd, bwd,
        Ideal.Quotient.lift_mk, fwdRaw, bwdRaw, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        Polynomial.eval₂_add, Polynomial.eval₂_C, ← map_add, sub_add_cancel]
  have hright : fwd.comp bwd = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext'
    · ext a
      simp [fwd, bwd, fwdRaw, bwdRaw]
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, fwd, bwd,
        Ideal.Quotient.lift_mk, fwdRaw, bwdRaw, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        Polynomial.eval₂_sub, Polynomial.eval₂_C, ← map_sub, add_sub_cancel_right]
  { toFun := fwd
    invFun := bwd
    left_inv := fun x => RingHom.congr_fun hleft x
    right_inv := fun x => RingHom.congr_fun hright x
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

private lemma irreducible_quad_of_no_root {K : Type*} [Field K] (f : Polynomial K)
    (hf_deg : f.natDegree = 2) (hno : ∀ r : K, Polynomial.eval r f ≠ 0) :
    Irreducible f := by
  have hf_ne : f ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hf_deg
    omega
  constructor
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha_ne : a ≠ 0 := fun h => hf_ne (by rw [hab, h, zero_mul])
    have hb_ne : b ≠ 0 := fun h => hf_ne (by rw [hab, h, mul_zero])
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hf_deg]
    by_cases ha0 : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => ha_ne (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, h0, map_zero]))
    · by_cases hb0 : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => hb_ne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, h0, map_zero]))
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have ha_lt : a.degree < ((2 : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree ha_ne, ha1]
          decide
        have ha_eq := eq_C_add_C_mul_X_of_degree_lt_two a ha_lt
        have hc1_ne : a.coeff 1 ≠ 0 := by
          intro h0
          simp only [h0, map_zero, zero_mul, add_zero] at ha_eq
          have := congr_arg Polynomial.natDegree ha_eq
          simp at this
          omega
        let r : K := -(a.coeff 0) / (a.coeff 1)
        have har : Polynomial.eval r a = 0 := by
          conv_lhs => rw [ha_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
            r]
          field_simp [hc1_ne]
          ring
        exact hno r (by rw [hab, Polynomial.eval_mul, har, zero_mul])

theorem quadInt_quot_prime_trichotomy
    (D₀ p : ℕ) (hD₀ : IsNegFundDisc D₀) (hp : p.Prime) :
    ∃ ψ : (quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) ≃+*
        (Polynomial (ZMod p) ⧸ Ideal.span
          {(Polynomial.X ^ 2 -
              Polynomial.C (D₀ : ZMod p) * Polynomial.X +
              Polynomial.C ((D₀ * (D₀ + 1) / 4 : ℕ) : ZMod p) :
            Polynomial (ZMod p))}),
      Finite (quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) ∧
      Nat.card (quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) = p ^ 2 ∧
      (Nonempty ((quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) ≃+*
          (Polynomial (ZMod p) ⧸
            Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2})) ↔
        p ∣ D₀) ∧
      ((Nonempty ((quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) ≃+*
            (Polynomial (ZMod p) ⧸
              Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2})) ∧
          ¬ IsField (quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) ∧
          ¬ Nonempty ((quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) ≃+*
            (ZMod p × ZMod p)) ∧
          p ∣ D₀ ∧
          Nat.card ((quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)})ˣ) = p * (p - 1)) ∨
       (¬ Nonempty ((quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) ≃+*
            (Polynomial (ZMod p) ⧸
              Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2})) ∧
          IsField (quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) ∧
          ¬ Nonempty ((quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) ≃+*
            (ZMod p × ZMod p)) ∧
          ¬ (p ∣ D₀) ∧
          IsCyclic ((quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)})ˣ) ∧
          Nat.card ((quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)})ˣ) = p ^ 2 - 1) ∨
       (¬ Nonempty ((quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) ≃+*
            (Polynomial (ZMod p) ⧸
              Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2})) ∧
          ¬ IsField (quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) ∧
          Nonempty ((quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) ≃+*
            (ZMod p × ZMod p)) ∧
          ¬ (p ∣ D₀) ∧
          ∃ (r₁ r₂ : ZMod p)
            (φ : (quadInt D₀ ⧸ Ideal.span {(p : quadInt D₀)}) ≃+* (ZMod p × ZMod p)),
            r₁ ≠ r₂ ∧
            Polynomial.eval r₁
              (Polynomial.X ^ 2 -
                Polynomial.C (D₀ : ZMod p) * Polynomial.X +
                Polynomial.C ((D₀ * (D₀ + 1) / 4 : ℕ) : ZMod p)) = 0 ∧
            Polynomial.eval r₂
              (Polynomial.X ^ 2 -
                Polynomial.C (D₀ : ZMod p) * Polynomial.X +
                Polynomial.C ((D₀ * (D₀ + 1) / 4 : ℕ) : ZMod p)) = 0 ∧
            (∀ g : Polynomial (ZMod p),
              φ (ψ.symm (Ideal.Quotient.mk
                (Ideal.span
                  {(Polynomial.X ^ 2 -
                      Polynomial.C (D₀ : ZMod p) * Polynomial.X +
                      Polynomial.C ((D₀ * (D₀ + 1) / 4 : ℕ) : ZMod p) :
                    Polynomial (ZMod p))}) g)) =
                (Polynomial.eval r₁ g, Polynomial.eval r₂ g)) ∧
            (∀ x : quadInt D₀,
              φ (Ideal.Quotient.mk (Ideal.span {(p : quadInt D₀)}) (maxOrderConj D₀ x)) =
                Prod.swap
                  (φ (Ideal.Quotient.mk (Ideal.span {(p : quadInt D₀)}) x))))) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hD₀_pos, h4dvd⟩ := negFundDisc_pos_and_dvd D₀ hD₀
  set c₀ : ℕ := D₀ * (D₀ + 1) / 4
  have h4c₀ : 4 * c₀ = D₀ * (D₀ + 1) := Nat.mul_div_cancel' h4dvd
  obtain ⟨_, _, _, huniq_ℂ, _, _⟩ := quadField_ringOfIntegers_eq.1 D₀ hD₀_pos
  obtain ⟨⟨eOrd, heOrd⟩, hmemOrd⟩ := quadField_ringOfIntegers_eq.2.1 D₀ hD₀
  let toC : quadInt D₀ →+* ℂ :=
    (quadField D₀).val.toRingHom.comp (algebraMap (quadInt D₀) (quadField D₀))
  have htoC_inj : Function.Injective toC :=
    Subtype.val_injective.comp (IsFractionRing.injective (quadInt D₀) (quadField D₀))
  let ω_ℂ : ℂ := ((D₀ : ℂ) + Complex.I * (Real.sqrt D₀ : ℂ)) / 2
  have hω_mem : ω_ℂ ∈ quadOrder D₀ := Subring.subset_closure (Set.mem_singleton _)
  let ω : quadInt D₀ := eOrd ⟨ω_ℂ, hω_mem⟩
  have htoC_ω : toC ω = ω_ℂ := heOrd ⟨ω_ℂ, hω_mem⟩
  have hω_quad : ω ^ 2 - (D₀ : quadInt D₀) * ω + (c₀ : quadInt D₀) = 0 := by
    apply htoC_inj
    simp only [map_add, map_sub, map_pow, map_mul, map_natCast, map_zero, htoC_ω]
    have hsq : (Real.sqrt D₀ : ℂ) ^ 2 = (D₀ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D₀), Complex.ofReal_natCast]
    have hc4 : (4 : ℂ) * (c₀ : ℂ) = (D₀ : ℂ) * ((D₀ : ℂ) + 1) := by
      exact_mod_cast h4c₀
    apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
    simp only [ω_ℂ, mul_zero]
    linear_combination hc4 + (Real.sqrt D₀ : ℂ) ^ 2 * Complex.I_sq - hsq
  have hω_conj : maxOrderConj D₀ ω = (D₀ : quadInt D₀) - ω := by
    apply htoC_inj
    have hlhs : toC (maxOrderConj D₀ ω) = starRingEnd ℂ ω_ℂ := by
      change ((algebraMap (quadInt D₀) (quadField D₀) (maxOrderConj D₀ ω) : quadField D₀) : ℂ) =
        starRingEnd ℂ ω_ℂ
      rw [algebraMap_maxOrderConj]
      exact congr_arg (starRingEnd ℂ) htoC_ω
    rw [hlhs, map_sub, map_natCast, htoC_ω]
    have hI : starRingEnd ℂ Complex.I = -Complex.I := by simp
    have hR : starRingEnd ℂ (Real.sqrt D₀ : ℂ) = (Real.sqrt D₀ : ℂ) := by simp
    simp only [ω_ℂ, map_div₀, map_add, map_natCast, map_mul, map_ofNat, hI, hR]
    ring
  have hbasis_exists : ∀ x : quadInt D₀, ∃ m n : ℤ,
      x = (m : quadInt D₀) + (n : quadInt D₀) * ω := by
    intro x
    obtain ⟨m, n, hmn⟩ := (hmemOrd (eOrd.symm x : ℂ)).mp (eOrd.symm x).2
    refine ⟨m, n, htoC_inj ?_⟩
    have hxC : toC x = (eOrd.symm x : ℂ) := by
      simpa [toC] using heOrd (eOrd.symm x)
    rw [hxC, hmn]
    simp only [map_add, map_mul, map_intCast, htoC_ω, ω_ℂ]
  have hbasis_uniq : ∀ m₁ n₁ m₂ n₂ : ℤ,
      (m₁ : quadInt D₀) + (n₁ : quadInt D₀) * ω = (m₂ : quadInt D₀) + (n₂ : quadInt D₀) * ω →
      m₁ = m₂ ∧ n₁ = n₂ := by
    intro m₁ n₁ m₂ n₂ h
    have hC : (m₁ : ℂ) + (n₁ : ℂ) * ω_ℂ = (m₂ : ℂ) + (n₂ : ℂ) * ω_ℂ := by
      simpa [map_add, map_mul, map_intCast, htoC_ω] using congr_arg toC h
    have hQ := huniq_ℂ
      ((m₁ : ℚ) + (n₁ : ℚ) * (D₀ : ℚ) / 2) ((n₁ : ℚ) / 2)
      ((m₂ : ℚ) + (n₂ : ℚ) * (D₀ : ℚ) / 2) ((n₂ : ℚ) / 2) (by
        push_cast
        simp only [ω_ℂ] at hC
        linear_combination hC)
    have hn : n₁ = n₂ := by exact_mod_cast (show (n₁ : ℚ) = (n₂ : ℚ) by linarith [hQ.2])
    subst hn
    have hm : m₁ = m₂ := by exact_mod_cast (show (m₁ : ℚ) = (m₂ : ℚ) by linarith [hQ.1])
    exact ⟨hm, rfl⟩
  let Ip : Ideal (quadInt D₀) := Ideal.span {(p : quadInt D₀)}
  let Rp := quadInt D₀ ⧸ Ip
  let fbar : Polynomial (ZMod p) :=
    Polynomial.X ^ 2 - Polynomial.C (D₀ : ZMod p) * Polynomial.X + Polynomial.C (c₀ : ZMod p)
  let If : Ideal (Polynomial (ZMod p)) := Ideal.span {fbar}
  let Q := Polynomial (ZMod p) ⧸ If
  obtain ⟨hf_monic, hf_ndeg⟩ := monic_and_natDegree_quad (D₀ : ZMod p) (c₀ : ZMod p)
  obtain ⟨eQ, heQ⟩ := monic_quad_quot_equiv fbar hf_monic hf_ndeg
  let ΦRaw : Polynomial (ZMod p) →+* Rp :=
    Polynomial.eval₂RingHom (conductorZModRingHom D₀ p) (Ideal.Quotient.mk Ip ω)
  let Φ : Q →+* Rp :=
    Ideal.Quotient.lift If ΦRaw (by
      intro g hg
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
      rw [map_mul]
      have h0 : ΦRaw fbar = 0 := by
        change Polynomial.eval₂ (conductorZModRingHom D₀ p) (Ideal.Quotient.mk Ip ω)
          (Polynomial.X ^ 2 - Polynomial.C (D₀ : ZMod p) * Polynomial.X +
            Polynomial.C (c₀ : ZMod p)) = 0
        rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
          Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, map_natCast, map_natCast]
        have hmk : Ideal.Quotient.mk Ip (ω ^ 2 - (D₀ : quadInt D₀) * ω + (c₀ : quadInt D₀)) = 0 := by
          rw [hω_quad, map_zero]
        simpa [map_add, map_sub, map_pow, map_mul, map_natCast] using hmk
      rw [h0, zero_mul])
  have hΦ_mk : ∀ g : Polynomial (ZMod p), Φ (Ideal.Quotient.mk If g) = ΦRaw g := fun _ => rfl
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro x₁ x₂ hx
      have hsub : Φ (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
      rw [← sub_eq_zero]
      set y := x₁ - x₂
      set ab := eQ.symm y
      have hy : y = Ideal.Quotient.mk If (Polynomial.C ab.1 + Polynomial.C ab.2 * Polynomial.X) := by
        have h1 : eQ (ab.1, ab.2) = y := eQ.apply_symm_apply y
        rw [heQ] at h1
        exact h1.symm
      rw [hy, hΦ_mk] at hsub
      have hcast : ∀ a : ZMod p,
          conductorZModRingHom D₀ p a = Ideal.Quotient.mk Ip ((a.val : ℤ) : quadInt D₀) := by
        intro a
        conv_lhs => rw [← ZMod.natCast_zmod_val a]
        rw [map_natCast, Int.cast_natCast, map_natCast]
      have hmemIp : ((ab.1.val : ℤ) : quadInt D₀) + ((ab.2.val : ℤ) : quadInt D₀) * ω ∈ Ip := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simp only [ΦRaw, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_X, hcast] at hsub
        simpa [map_add, map_mul] using hsub
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmemIp
      obtain ⟨m', n', rfl⟩ := hbasis_exists z
      have hz' : ((ab.1.val : ℤ) : quadInt D₀) + ((ab.2.val : ℤ) : quadInt D₀) * ω =
          (((p : ℤ) * m' : ℤ) : quadInt D₀) + (((p : ℤ) * n' : ℤ) : quadInt D₀) * ω := by
        rw [hz]
        push_cast
        ring
      obtain ⟨hm1, hn1⟩ := hbasis_uniq _ _ _ _ hz'
      have ha_dvd : p ∣ ab.1.val := Int.ofNat_dvd.mp ⟨m', hm1⟩
      have hb_dvd : p ∣ ab.2.val := Int.ofNat_dvd.mp ⟨n', hn1⟩
      have ha0 : ab.1 = 0 := by
        rw [← ZMod.natCast_zmod_val ab.1, ZMod.natCast_eq_zero_iff]
        exact ha_dvd
      have hb0 : ab.2 = 0 := by
        rw [← ZMod.natCast_zmod_val ab.2, ZMod.natCast_eq_zero_iff]
        exact hb_dvd
      rw [hy, ha0, hb0]
      simp
    · intro x
      obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨m, n, rfl⟩ := hbasis_exists x₀
      refine ⟨Ideal.Quotient.mk If
        (Polynomial.C (m : ZMod p) + Polynomial.C (n : ZMod p) * Polynomial.X), ?_⟩
      rw [hΦ_mk]
      change Polynomial.eval₂ (conductorZModRingHom D₀ p) (Ideal.Quotient.mk Ip ω)
        (Polynomial.C (m : ZMod p) + Polynomial.C (n : ZMod p) * Polynomial.X) = _
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
        Polynomial.eval₂_X, map_intCast, map_intCast, map_add, map_mul, map_intCast, map_intCast]
  let ψ : Rp ≃+* Q := (RingEquiv.ofBijective Φ hΦ_bij).symm
  have hψ_symm : ∀ g : Polynomial (ZMod p),
      ψ.symm (Ideal.Quotient.mk If g) = Φ (Ideal.Quotient.mk If g) := fun _ => rfl
  have : Finite Q := Finite.of_equiv (ZMod p × ZMod p) eQ
  have hfinRp : Finite Rp := Finite.of_equiv Q ψ.symm.toEquiv
  have hcardQ : Nat.card Q = p ^ 2 := by
    rw [← Nat.card_congr eQ, Nat.card_prod, Nat.card_zmod, sq]
  have hcardRp : Nat.card Rp = p ^ 2 := by
    rw [Nat.card_congr ψ.toEquiv, hcardQ]
  let Aram := Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2}
  have hram_imp : Nonempty (Rp ≃+* Aram) →
      ¬ IsField Rp ∧ ¬ Nonempty (Rp ≃+* (ZMod p × ZMod p)) := by
    rintro ⟨e⟩
    obtain ⟨ε, hε0, hε2⟩ := exists_sq_zero_ram p
    have hsq : ∃ x : Rp, x ≠ 0 ∧ x ^ 2 = 0 :=
      ⟨e.symm ε, fun h => hε0 (by simpa using congr_arg e h),
        by rw [← map_pow, hε2, map_zero]⟩
    exact ⟨not_isField_of_exists_sq_zero hsq, not_ringEquiv_prod_of_exists_sq_zero p hsq⟩
  have h4c_mod : (4 : ZMod p) * (c₀ : ZMod p) = (D₀ : ZMod p) * ((D₀ : ZMod p) + 1) := by
    have := congr_arg (Nat.cast (R := ZMod p)) h4c₀
    simpa [Nat.cast_mul, Nat.cast_add] using this
  have htri :
      (Nonempty (Rp ≃+* Aram) ∧
          ¬ IsField Rp ∧
          ¬ Nonempty (Rp ≃+* (ZMod p × ZMod p)) ∧
          p ∣ D₀ ∧
          Nat.card (Rpˣ) = p * (p - 1)) ∨
       (¬ Nonempty (Rp ≃+* Aram) ∧
          IsField Rp ∧
          ¬ Nonempty (Rp ≃+* (ZMod p × ZMod p)) ∧
          ¬ (p ∣ D₀) ∧
          IsCyclic (Rpˣ) ∧
          Nat.card (Rpˣ) = p ^ 2 - 1) ∨
       (¬ Nonempty (Rp ≃+* Aram) ∧
          ¬ IsField Rp ∧
          Nonempty (Rp ≃+* (ZMod p × ZMod p)) ∧
          ¬ (p ∣ D₀) ∧
          ∃ (r₁ r₂ : ZMod p) (φ : Rp ≃+* (ZMod p × ZMod p)),
            r₁ ≠ r₂ ∧
            Polynomial.eval r₁ fbar = 0 ∧
            Polynomial.eval r₂ fbar = 0 ∧
            (∀ g : Polynomial (ZMod p),
              φ (ψ.symm (Ideal.Quotient.mk If g)) =
                (Polynomial.eval r₁ g, Polynomial.eval r₂ g)) ∧
            (∀ x : quadInt D₀,
              φ (Ideal.Quotient.mk Ip (maxOrderConj D₀ x)) =
                Prod.swap (φ (Ideal.Quotient.mk Ip x)))) := by
    by_cases hpD : p ∣ D₀
    · left
      have hD_zero : (D₀ : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff D₀ p).mpr hpD
      have hf_sq : ∃ r : ZMod p, fbar = (Polynomial.X - Polynomial.C r) ^ 2 := by
        by_cases hp2 : p = 2
        · subst hp2
          refine ⟨(c₀ : ZMod 2), ?_⟩
          have hlt := ZMod.val_lt (c₀ : ZMod 2)
          have hval : (c₀ : ZMod 2).val = 0 ∨ (c₀ : ZMod 2).val = 1 := by omega
          rcases hval with h0 | h1
          · have hc : (c₀ : ZMod 2) = 0 := by
              rw [← ZMod.natCast_zmod_val (c₀ : ZMod 2), h0]; rfl
            simp [fbar, hD_zero, hc]
          · have hc : (c₀ : ZMod 2) = 1 := by
              rw [← ZMod.natCast_zmod_val (c₀ : ZMod 2), h1]; rfl
            simp only [fbar, hD_zero, hc, map_zero, zero_mul, sub_zero, map_one]
            have h2z : (2 : Polynomial (ZMod 2)) = 0 := by
              change ((2 : ℕ) : Polynomial (ZMod 2)) = 0
              rw [← map_natCast Polynomial.C]
              have h2mod : ((2 : ℕ) : ZMod 2) = 0 := rfl
              rw [h2mod, map_zero]
            linear_combination Polynomial.X * h2z
        · have h2_ne : (2 : ZMod p) ≠ 0 := by
            intro h
            have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
            have := (Nat.dvd_prime Nat.prime_two).mp h2dvd
            rcases this with h1 | h2
            · exact hp.ne_one h1
            · exact hp2 h2
          have h4_ne : (4 : ZMod p) ≠ 0 := by
            have : (4 : ZMod p) = 2 * 2 := by norm_num
            rw [this]
            exact mul_ne_zero h2_ne h2_ne
          have hc_zero : (c₀ : ZMod p) = 0 := by
            rw [hD_zero, zero_mul] at h4c_mod
            exact (mul_eq_zero.mp h4c_mod).resolve_left h4_ne
          exact ⟨0, by simp [fbar, hD_zero, hc_zero]⟩
      obtain ⟨r, hr⟩ := hf_sq
      have he_iso : Rp ≃+* Aram :=
        ψ.trans ((Ideal.quotEquivOfEq (by simp [If, hr])).trans
          (quot_sub_C_sq_ringEquiv p r))
      obtain ⟨hnotF, hnotP⟩ := hram_imp ⟨he_iso⟩
      have hcardU : Nat.card (Rpˣ) = p * (p - 1) := by
        rw [Nat.card_congr (Units.mapEquiv he_iso.toMulEquiv).toEquiv]
        exact card_units_ram p
      exact ⟨⟨he_iso⟩, hnotF, hnotP, hpD, hcardU⟩
    · right
      by_cases hroot : ∃ r₁ : ZMod p, Polynomial.eval r₁ fbar = 0
      · right
        obtain ⟨r₁, hr₁⟩ := hroot
        let r₂ : ZMod p := (D₀ : ZMod p) - r₁
        have hr₁_eq : r₁ ^ 2 - (D₀ : ZMod p) * r₁ + (c₀ : ZMod p) = 0 := by
          simpa [fbar] using hr₁
        have hr_ne : r₁ ≠ r₂ := by
          intro h
          have h2r : 2 * r₁ - (D₀ : ZMod p) = 0 := by
            have : r₁ = (D₀ : ZMod p) - r₁ := h
            linear_combination this
          have hD0 : (D₀ : ZMod p) = 0 := by
            linear_combination 4 * hr₁_eq - (2 * r₁ - (D₀ : ZMod p)) * h2r - h4c_mod
          exact hpD ((ZMod.natCast_eq_zero_iff D₀ p).mp hD0)
        have hr₂ : Polynomial.eval r₂ fbar = 0 := by
          simp only [fbar, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, r₂]
          linear_combination hr₁_eq
        let θRaw : Polynomial (ZMod p) →+* (ZMod p × ZMod p) :=
          RingHom.prod (Polynomial.evalRingHom r₁) (Polynomial.evalRingHom r₂)
        let θHom : Q →+* (ZMod p × ZMod p) :=
          Ideal.Quotient.lift If θRaw (by
            intro g hg
            obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
            rw [map_mul]
            have h0 : θRaw fbar = 0 := Prod.ext hr₁ hr₂
            rw [h0, zero_mul])
        have hθ_mk : ∀ g : Polynomial (ZMod p),
            θHom (Ideal.Quotient.mk If g) = (Polynomial.eval r₁ g, Polynomial.eval r₂ g) :=
          fun _ => rfl
        have hθ_surj : Function.Surjective θHom := by
          rintro ⟨u, v⟩
          have hdiff : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr_ne.symm
          refine ⟨Ideal.Quotient.mk If
            (Polynomial.C ((v - u) / (r₂ - r₁)) * (Polynomial.X - Polynomial.C r₁) +
              Polynomial.C u), ?_⟩
          rw [hθ_mk]
          ext
          · simp
          · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_sub, Polynomial.eval_X]
            field_simp [hdiff]
            ring
        have hθ_bij : Function.Bijective θHom := by
          letI : Fintype Q := Fintype.ofFinite Q
          refine (Fintype.bijective_iff_surjective_and_card θHom).mpr ⟨hθ_surj, ?_⟩
          rw [← Nat.card_eq_fintype_card, hcardQ, Fintype.card_prod, ZMod.card, sq]
        let θ : Q ≃+* (ZMod p × ZMod p) := RingEquiv.ofBijective θHom hθ_bij
        let φ : Rp ≃+* (ZMod p × ZMod p) := ψ.trans θ
        have hnotRam : ¬ Nonempty (Rp ≃+* Aram) := fun h => (hram_imp h).2 ⟨φ⟩
        have hnotF : ¬ IsField Rp := fun hF => not_isField_prod p (isField_of_ringEquiv φ hF)
        have hφ_eval : ∀ g : Polynomial (ZMod p),
            φ (ψ.symm (Ideal.Quotient.mk If g)) =
              (Polynomial.eval r₁ g, Polynomial.eval r₂ g) := by
          intro g
          simp only [φ, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
          exact hθ_mk g
        have hφ_ω : φ (Ideal.Quotient.mk Ip ω) = (r₁, r₂) := by
          have hω_eq : Ideal.Quotient.mk Ip ω = ψ.symm (Ideal.Quotient.mk If Polynomial.X) := by
            rw [hψ_symm, hΦ_mk]
            simp [ΦRaw]
          rw [hω_eq, hφ_eval]
          simp
        have hφ_conj : ∀ x : quadInt D₀,
            φ (Ideal.Quotient.mk Ip (maxOrderConj D₀ x)) =
              Prod.swap (φ (Ideal.Quotient.mk Ip x)) := by
          intro x
          obtain ⟨m, n, rfl⟩ := hbasis_exists x
          have hconj_eq : maxOrderConj D₀ ((m : quadInt D₀) + (n : quadInt D₀) * ω) =
              (m : quadInt D₀) + (n : quadInt D₀) * ((D₀ : quadInt D₀) - ω) := by
            simp [map_add, map_mul, map_intCast, hω_conj]
          rw [hconj_eq]
          simp only [map_add, map_mul, map_sub, map_intCast, map_natCast, hφ_ω]
          ext
          · simp [r₂]
          · simp [r₂]
        exact ⟨hnotRam, hnotF, ⟨φ⟩, hpD, r₁, r₂, φ, hr_ne, hr₁, hr₂, hφ_eval, hφ_conj⟩
      · left
        push_neg at hroot
        have hf_irred : Irreducible fbar := irreducible_quad_of_no_root fbar hf_ndeg hroot
        have : If.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hf_irred
        letI : Field Q := Ideal.Quotient.field If
        have hfieldQ : IsField Q := Field.toIsField Q
        have hfieldRp : IsField Rp := isField_of_ringEquiv ψ.symm hfieldQ
        have hnotRam : ¬ Nonempty (Rp ≃+* Aram) := fun h => (hram_imp h).1 hfieldRp
        have hnotProd : ¬ Nonempty (Rp ≃+* (ZMod p × ZMod p)) := by
          rintro ⟨e⟩
          exact not_isField_prod p (isField_of_ringEquiv e hfieldRp)
        have hcycQ : IsCyclic (Qˣ) := inferInstance
        let uEq : Qˣ ≃* Rpˣ := Units.mapEquiv ψ.symm.toMulEquiv
        have hcycRp : IsCyclic (Rpˣ) := isCyclic_of_surjective uEq.toMonoidHom uEq.surjective
        have hcardU : Nat.card (Rpˣ) = p ^ 2 - 1 := by
          classical
          letI : Fintype Q := Fintype.ofFinite Q
          rw [← Nat.card_congr uEq.toEquiv, Nat.card_eq_fintype_card, Fintype.card_units,
            ← Nat.card_eq_fintype_card, hcardQ]
        exact ⟨hnotRam, hfieldRp, hnotProd, hpD, hcycRp, hcardU⟩
  have hiff_ram : Nonempty (Rp ≃+* Aram) ↔ p ∣ D₀ := by
    rcases htri with h1 | h2 | h3
    · exact ⟨fun _ => h1.2.2.2.1, fun _ => h1.1⟩
    · exact ⟨fun h => absurd h h2.1, fun h => absurd h h2.2.2.2.1⟩
    · exact ⟨fun h => absurd h h3.1, fun h => absurd h h3.2.2.2.1⟩
  exact ⟨ψ, hfinRp, hcardRp, hiff_ram, htri⟩

end Cl3DhN2Lattice
end
