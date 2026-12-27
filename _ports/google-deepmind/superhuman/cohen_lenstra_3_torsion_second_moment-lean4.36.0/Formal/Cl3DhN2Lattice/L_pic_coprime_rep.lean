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
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_norm_eq_index
import Formal.Cl3DhN2Lattice.L_cox_coprime_equiv
import Formal.Cl3DhN2Lattice.L_cox_ext_contr
import Formal.Cl3DhN2Lattice.L_reduced_form_ideal
import Formal.Cl3DhN2Lattice.L_reduced_form_exists
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_psi

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private theorem exists_coprime_form_value
    (D : ℕ) (a₀ b₀ c₀ : ℤ)
    (hD : IsNegDisc D)
    (ha₀ : 0 < a₀)
    (hdisc : b₀ ^ 2 - 4 * a₀ * c₀ = -(D : ℤ))
    (hprim : Nat.gcd (Nat.gcd a₀.natAbs b₀.natAbs) c₀.natAbs = 1)
    (f : ℕ) (hf : 1 ≤ f) :
    ∃ m n : ℤ,
      0 < a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2 ∧
      Nat.Coprime (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2).natAbs f := by
  classical
  let S₁ : Finset ℕ := f.primeFactors.filter (fun p => ¬ (p : ℤ) ∣ a₀)
  let S₂ : Finset ℕ := f.primeFactors.filter (fun p => (p : ℤ) ∣ a₀ ∧ ¬ (p : ℤ) ∣ c₀)
  let m : ℤ := ∏ p ∈ S₁, (p : ℤ)
  let n : ℤ := ∏ p ∈ S₂, (p : ℤ)
  have hm_pos : 0 < m := by
    apply Finset.prod_pos
    intro p hp
    have hp' : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    exact Int.natCast_pos.mpr hp'.pos
  have hM_pos : 0 < a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2 := by
    have h4 : 4 * a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) =
        (2 * a₀ * n - b₀ * m) ^ 2 + (D : ℤ) * m ^ 2 := by
      nlinarith
    have hD_pos : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD.1
    have hsq : 0 ≤ (2 * a₀ * n - b₀ * m) ^ 2 := sq_nonneg _
    have hm_sq : 1 ≤ m ^ 2 := by nlinarith
    nlinarith
  have hdvd_prod_iff : ∀ (S : Finset ℕ) (p : ℕ), p.Prime →
      (∀ q ∈ S, q.Prime) → ((p : ℤ) ∣ ∏ q ∈ S, (q : ℤ) ↔ p ∈ S) := by
    intro S p hp hS
    rw [(Nat.prime_iff_prime_int.mp hp).dvd_finsetProd_iff]
    constructor
    · rintro ⟨q, hqS, hpq⟩
      have hpq' : p ∣ q := Int.natCast_dvd_natCast.mp hpq
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS q hqS)).mp hpq'
      exact heq ▸ hqS
    · intro hpS
      exact ⟨p, hpS, dvd_refl _⟩
  have hS₁_prime : ∀ q ∈ S₁, q.Prime := fun q hq =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
  have hS₂_prime : ∀ q ∈ S₂, q.Prime := fun q hq =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
  refine ⟨m, n, hM_pos, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hgcd
  set p : ℕ := (Nat.gcd (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2).natAbs f).minFac
  have hp : p.Prime := Nat.minFac_prime hgcd
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_dvd_gcd : p ∣ Nat.gcd (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2).natAbs f :=
    Nat.minFac_dvd _
  have hp_dvd_M : (p : ℤ) ∣ a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2 :=
    Int.natCast_dvd.mpr (dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left _ _))
  have hp_dvd_f : p ∣ f := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right _ _)
  have hp_mem : p ∈ f.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_f, by omega⟩
  by_cases ha : (p : ℤ) ∣ a₀
  · by_cases hc : (p : ℤ) ∣ c₀
    · have hnm : ¬ (p : ℤ) ∣ m := by
        rw [hdvd_prod_iff S₁ p hp hS₁_prime, Finset.mem_filter]
        exact fun h => h.2 ha
      have hnn : ¬ (p : ℤ) ∣ n := by
        rw [hdvd_prod_iff S₂ p hp hS₂_prime, Finset.mem_filter]
        exact fun h => h.2.2 hc
      have hnb : ¬ (p : ℤ) ∣ b₀ := by
        intro hb
        have hd1 : p ∣ Nat.gcd a₀.natAbs b₀.natAbs :=
          Nat.dvd_gcd (Int.natCast_dvd.mp ha) (Int.natCast_dvd.mp hb)
        have hd2 : p ∣ Nat.gcd (Nat.gcd a₀.natAbs b₀.natAbs) c₀.natAbs :=
          Nat.dvd_gcd hd1 (Int.natCast_dvd.mp hc)
        rw [hprim] at hd2
        exact hp.not_dvd_one hd2
      have hbnm : (p : ℤ) ∣ b₀ * n * m := by
        have heq : b₀ * n * m =
            a₀ * n ^ 2 + c₀ * m ^ 2 - (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) := by ring
        rw [heq]
        exact dvd_sub (dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hc _)) hp_dvd_M
      rcases hp_int.dvd_or_dvd hbnm with hbn | hm'
      · rcases hp_int.dvd_or_dvd hbn with hb' | hn'
        · exact hnb hb'
        · exact hnn hn'
      · exact hnm hm'
    · have hnm : ¬ (p : ℤ) ∣ m := by
        rw [hdvd_prod_iff S₁ p hp hS₁_prime, Finset.mem_filter]
        exact fun h => h.2 ha
      have hdn : (p : ℤ) ∣ n := by
        rw [hdvd_prod_iff S₂ p hp hS₂_prime, Finset.mem_filter]
        exact ⟨hp_mem, ha, hc⟩
      have hcm2 : (p : ℤ) ∣ c₀ * m ^ 2 := by
        have heq : c₀ * m ^ 2 =
            (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) - a₀ * n ^ 2 + b₀ * n * m := by ring
        rw [heq]
        exact dvd_add
          (dvd_sub hp_dvd_M (dvd_mul_of_dvd_right (dvd_pow hdn (by decide)) _))
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdn _) _)
      rcases hp_int.dvd_or_dvd hcm2 with hc' | hm2
      · exact hc hc'
      · exact hnm (hp_int.dvd_of_dvd_pow hm2)
  · have hdm : (p : ℤ) ∣ m := by
      rw [hdvd_prod_iff S₁ p hp hS₁_prime, Finset.mem_filter]
      exact ⟨hp_mem, ha⟩
    have hnn : ¬ (p : ℤ) ∣ n := by
      rw [hdvd_prod_iff S₂ p hp hS₂_prime, Finset.mem_filter]
      exact fun h => ha h.2.1
    have han2 : (p : ℤ) ∣ a₀ * n ^ 2 := by
      have heq : a₀ * n ^ 2 =
          (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) + b₀ * n * m - c₀ * m ^ 2 := by ring
      rw [heq]
      exact dvd_sub
        (dvd_add hp_dvd_M (dvd_mul_of_dvd_right hdm _))
        (dvd_mul_of_dvd_right (dvd_pow hdm (by decide)) _)
    rcases hp_int.dvd_or_dvd han2 with ha' | hn2
    · exact ha ha'
    · exact hnn (hp_int.dvd_of_dvd_pow hn2)

private theorem isNegDisc_of_isNegFundDisc {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀) : IsNegDisc D₀ := by
  rcases hD₀ with ⟨hmod, _⟩ | ⟨m, rfl, hmod, _⟩
  · exact ⟨by omega, Or.inr hmod⟩
  · exact ⟨by omega, Or.inl (by omega)⟩

private theorem exists_coprime_ideal_in_picClass
    (D : ℕ) (hD : IsNegDisc D) (f : ℕ) (hf : 1 ≤ f) (c : picOrder D) :
    ∃ I : Ideal (quadOrder D),
      IsInvertibleIdeal D I ∧ IsCoprimeIdeal D I f ∧ RepresentsPicClass D I c := by
  obtain ⟨a₀, b₀, c₀, hred, hrep₀⟩ := exists_reducedForm_of_pic D hD c⁻¹
  rcases hred with ⟨ha₀, hdisc, hprim, _, _, _⟩
  obtain ⟨_, ⟨hI₀_mul_conj, _, hI₀_frac_inv⟩, _, ⟨_, hform_elem⟩, _⟩ :=
    formIdeal_mul_conj D a₀ b₀ c₀ hD ha₀ hdisc hprim
  obtain ⟨m, n, hM_pos, hM_cop⟩ :=
    exists_coprime_form_value D a₀ b₀ c₀ hD ha₀ hdisc hprim f hf
  set M : ℤ := a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2
  obtain ⟨ξ, _, _, hξ_mem, _, hξ_mul_conj, _, _⟩ := hform_elem m n
  let I₀ : Ideal (quadOrder D) := formIdeal D a₀ b₀
  let I₀bar : Ideal (quadOrder D) := Ideal.map (orderConj D).toRingHom I₀
  let I : Ideal (quadOrder D) :=
    { carrier := {x : quadOrder D | (a₀ : quadOrder D) * x ∈ Ideal.span {ξ} * I₀bar}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change (a₀ : quadOrder D) * (x + y) ∈ Ideal.span {ξ} * I₀bar
        rw [mul_add]
        exact Submodule.add_mem _ hx hy
      smul_mem' := fun r {x} hx => by
        change (a₀ : quadOrder D) * (r * x) ∈ Ideal.span {ξ} * I₀bar
        have heq : (a₀ : quadOrder D) * (r * x) = r * ((a₀ : quadOrder D) * x) := by ring
        rw [heq]
        exact Ideal.mul_mem_left _ r hx }
  have hspan_le : Ideal.span {ξ} * I₀bar ≤ Ideal.span {(a₀ : quadOrder D)} := by
    rw [← hI₀_mul_conj]
    exact Ideal.mul_mono_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hξ_mem))
  have hI_mul : Ideal.span {(a₀ : quadOrder D)} * I = Ideal.span {ξ} * I₀bar := by
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro r hr x hx
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
      have heq : (a₀ : quadOrder D) * s * x = s * ((a₀ : quadOrder D) * x) := by ring
      rw [heq]
      exact Ideal.mul_mem_left _ s hx
    · intro y hy
      obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp (hspan_le hy)
      have hxI : x ∈ I := hy
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hxI
  have hM_mem : (M : quadOrder D) ∈ I := by
    change (a₀ : quadOrder D) * (M : quadOrder D) ∈ Ideal.span {ξ} * I₀bar
    have hprod : (a₀ : quadOrder D) * (M : quadOrder D) = ξ * orderConj D ξ := by
      rw [hξ_mul_conj, Int.cast_mul]
    rw [hprod]
    exact Ideal.mul_mem_mul
      (Ideal.subset_span (Set.mem_singleton _))
      (Ideal.mem_map_of_mem (orderConj D).toRingHom hξ_mem)
  have hM_nat_eq : (M.natAbs : ℤ) = M := Int.natAbs_of_nonneg (le_of_lt hM_pos)
  have hM_nat_mem : (M.natAbs : quadOrder D) ∈ I := by
    have hcast : (M.natAbs : quadOrder D) = (M : quadOrder D) := by
      rw [← Int.cast_natCast, hM_nat_eq]
    rw [hcast]
    exact hM_mem
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hM_nat_mem
    have h0 : M.natAbs = 0 := Nat.cast_eq_zero.mp hM_nat_mem
    omega
  have hcomax : I + Ideal.span {(f : quadOrder D)} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hgcd : (1 : ℤ) = (M.natAbs : ℤ) * Nat.gcdA M.natAbs f +
        (f : ℤ) * Nat.gcdB M.natAbs f := by
      have h := Nat.gcd_eq_gcd_ab M.natAbs f
      rwa [hM_cop.gcd_eq_one, Nat.cast_one] at h
    have h1 : (1 : quadOrder D) = (M.natAbs : quadOrder D) * (Nat.gcdA M.natAbs f : quadOrder D) +
        (f : quadOrder D) * (Nat.gcdB M.natAbs f : quadOrder D) := by
      have h := congrArg (Int.cast : ℤ → quadOrder D) hgcd
      rw [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
        Int.cast_natCast] at h
      exact h
    rw [h1]
    exact Submodule.add_mem_sup
      (Ideal.mul_mem_right _ _ hM_nat_mem)
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
  have hcop : IsCoprimeIdeal D I f :=
    ⟨hI_ne_bot, (ideal_coprime_norm_iff_comaximal f hf).1 D hD I hI_ne_bot |>.mpr hcomax⟩
  have hrep : RepresentsPicClass D I c := by
    obtain ⟨u₀, hu₀_val, hu₀_mk⟩ := hrep₀
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hξ_mul_conj
      have hzero : a₀ * M = 0 := Int.cast_eq_zero.mp hξ_mul_conj.symm
      nlinarith
    have hξK_ne : algebraMap (quadOrder D) (FractionRing (quadOrder D)) ξ ≠ 0 :=
      (map_ne_zero_iff (algebraMap (quadOrder D) (FractionRing (quadOrder D)))
        (IsFractionRing.injective (quadOrder D) (FractionRing (quadOrder D)))).mpr hξ_ne
    have ha₀K_ne : (a₀ : FractionRing (quadOrder D)) ≠ 0 :=
      Int.cast_ne_zero.mpr (by omega)
    let pξ : (FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))ˣ :=
      toPrincipalIdeal (quadOrder D) (FractionRing (quadOrder D)) (Units.mk0 _ hξK_ne)
    let u : (FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))ˣ :=
      pξ * u₀⁻¹
    have hpξ_val :
        (pξ : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) =
        FractionalIdeal.spanSingleton (nonZeroDivisors (quadOrder D))
          (algebraMap (quadOrder D) (FractionRing (quadOrder D)) ξ) := by
      simp [pξ, coe_toPrincipalIdeal]
    have hu₀_inv :
        ((u₀⁻¹ : (FractionalIdeal (nonZeroDivisors (quadOrder D))
          (FractionRing (quadOrder D)))ˣ) :
          FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) =
        FractionalIdeal.spanSingleton (nonZeroDivisors (quadOrder D))
            ((a₀ : FractionRing (quadOrder D))⁻¹) *
          (I₀bar : FractionalIdeal (nonZeroDivisors (quadOrder D))
            (FractionRing (quadOrder D))) := by
      set J : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)) :=
        FractionalIdeal.spanSingleton (nonZeroDivisors (quadOrder D))
            ((a₀ : FractionRing (quadOrder D))⁻¹) *
          (I₀bar : FractionalIdeal (nonZeroDivisors (quadOrder D))
            (FractionRing (quadOrder D)))
      have h1 : (u₀ : FractionalIdeal (nonZeroDivisors (quadOrder D))
          (FractionRing (quadOrder D))) * J = 1 := by
        rw [hu₀_val]
        exact hI₀_frac_inv
      calc
        ((u₀⁻¹ : (FractionalIdeal (nonZeroDivisors (quadOrder D))
            (FractionRing (quadOrder D)))ˣ) :
            FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))
            = ((u₀⁻¹ : (FractionalIdeal (nonZeroDivisors (quadOrder D))
                (FractionRing (quadOrder D)))ˣ) :
                FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) *
              ((u₀ : FractionalIdeal (nonZeroDivisors (quadOrder D))
                (FractionRing (quadOrder D))) * J) := by rw [h1, mul_one]
        _ = (((u₀⁻¹ * u₀ : (FractionalIdeal (nonZeroDivisors (quadOrder D))
                (FractionRing (quadOrder D)))ˣ) :
                FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))) *
              J := by rw [Units.val_mul, mul_assoc]
        _ = J := by rw [inv_mul_cancel, Units.val_one, one_mul]
    have hu_val :
        (u : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) =
        (I : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) := by
      have hmul_eq :
          ((Ideal.span {(a₀ : quadOrder D)} * I : Ideal (quadOrder D)) :
            FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) =
          ((Ideal.span {ξ} * I₀bar : Ideal (quadOrder D)) :
            FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) :=
        congrArg _ hI_mul
      rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
        map_intCast] at hmul_eq
      change (pξ : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) *
          ((u₀⁻¹ : (FractionalIdeal (nonZeroDivisors (quadOrder D))
            (FractionRing (quadOrder D)))ˣ) :
            FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) = _
      rw [hpξ_val, hu₀_inv, mul_left_comm, ← hmul_eq, ← mul_assoc,
        FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ ha₀K_ne,
        FractionalIdeal.spanSingleton_one, one_mul]
    have hu_mk : ClassGroup.mk (FractionRing (quadOrder D)) u = c := by
      change ClassGroup.mk (FractionRing (quadOrder D)) (pξ * u₀⁻¹) = c
      rw [map_mul, map_inv, hu₀_mk, inv_inv]
      have hpξ_one : ClassGroup.mk (FractionRing (quadOrder D)) pξ = 1 :=
        ClassGroup.mk_eq_one_iff.mpr
          ⟨algebraMap (quadOrder D) (FractionRing (quadOrder D)) ξ, by
            rw [hpξ_val]
            simp⟩
      rw [hpξ_one, one_mul]
    exact ⟨u, hu_val, hu_mk⟩
  exact ⟨I, ⟨c, hrep⟩, hcop, hrep⟩

theorem exists_coprime_ideal_in_class :
    (∀ D : ℕ, IsNegDisc D → ∀ f : ℕ, 1 ≤ f → ∀ c : picOrder D,
      ∃ I : Ideal (quadOrder D),
        IsInvertibleIdeal D I ∧ IsCoprimeIdeal D I f ∧ RepresentsPicClass D I c) ∧
    (∀ D₀ : ℕ, IsNegFundDisc D₀ → ∀ f : ℕ, 1 ≤ f → ∀ c : ClassGroup (quadInt D₀),
      ∃ I : Ideal (quadInt D₀),
        IsCoprimeMaxIdeal D₀ I f ∧ RepresentsMaxClass D₀ I c) := by
  refine ⟨exists_coprime_ideal_in_picClass, ?_⟩
  intro D₀ hD₀ f hf c
  have hD₀_disc : IsNegDisc D₀ := isNegDisc_of_isNegFundDisc hD₀
  obtain ⟨_, _, _, _, _, h1⟩ :=
    cox_ideal_ext_contr_bijection D₀ D₀ 1 hD₀_disc hD₀ (le_refl 1) (by ring)
  obtain ⟨e, _, φ, hφ, _⟩ := h1 rfl
  obtain ⟨I, _, hcop, hrep⟩ := exists_coprime_ideal_in_picClass D₀ hD₀_disc f hf (φ.symm c)
  refine ⟨Ideal.map e.toRingHom I, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro hbot
      apply hcop.1
      rw [eq_bot_iff]
      intro x hx
      have hx' : e x ∈ Ideal.map e.toRingHom I := Ideal.mem_map_of_mem e.toRingHom hx
      rw [hbot, Ideal.mem_bot] at hx'
      exact Ideal.mem_bot.mpr (e.injective (by simpa using hx'))
    · have hquot : (quadOrder D₀ ⧸ I) ≃+* (quadInt D₀ ⧸ Ideal.map e.toRingHom I) :=
        Ideal.quotientEquiv I (Ideal.map e.toRingHom I) e rfl
      have hnorm : maxIdealNorm D₀ (Ideal.map e.toRingHom I) = idealNorm D₀ I := by
        unfold maxIdealNorm idealNorm
        exact (Nat.card_congr hquot.toEquiv).symm
      rw [hnorm]
      exact hcop.2
  · have h := (hφ I (φ.symm c)).mp hrep
    simpa using h

end Cl3DhN2Lattice
end
