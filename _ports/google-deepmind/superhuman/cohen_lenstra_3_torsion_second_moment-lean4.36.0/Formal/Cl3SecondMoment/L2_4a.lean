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
import Formal.Cl3SecondMoment.D_cubic_char

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def omegaC : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma omegaC_sq : omegaC ^ 2 = ⟨-1 / 2, -Real.sqrt 3 / 2⟩ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [omegaC, sq, Complex.mul_re]
    linarith
  · simp only [omegaC, sq, Complex.mul_im]
    linarith

private lemma omegaC_pow_three : omegaC ^ 3 = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, omegaC_sq]
  apply Complex.ext
  · simp only [omegaC, Complex.mul_re, Complex.one_re]
    linarith
  · simp only [omegaC, Complex.mul_im, Complex.one_im]
    linarith

private lemma omegaC_ne_one : omegaC ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp [omegaC] at hre
  norm_num at hre

private lemma omegaC_ne_zero : omegaC ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [omegaC] at hre

private lemma complex_star_eq_sq_of_pow_three {z : ℂ} (hz : z ^ 3 = 1) :
    star z = z ^ 2 := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    norm_num at hz
  have hns : Complex.normSq z = 1 := by
    have h1 : (Complex.normSq z) ^ 3 = 1 := by
      rw [← map_pow, hz, map_one]
    have hnn : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
    nlinarith [sq_nonneg (Complex.normSq z)]
  have hmul : z * star z = 1 := by
    change z * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj, hns]
    simp
  apply mul_left_cancel₀ hz0
  rw [hmul, ← pow_succ', hz]

private lemma card_ker_mul_card_range {G H : Type*} [Group G] [Group H] (f : G →* H) :
    Nat.card f.ker * Nat.card f.range = Nat.card G := by
  have hq : Nat.card (G ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  rw [← hq, mul_comm]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker).symm

private lemma exists_primitive_cubic_char {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ χ : DirichletCharacter ℂ p, χ.IsPrimitive ∧ χ ^ 3 = 1 ∧ χ ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  have h3dvd : 3 ∣ p - 1 := by omega
  let n : ℕ := p - 1
  have : NeZero n := ⟨by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = n := ZMod.card_units p
  have hgn : g ^ n = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  let f_int : ℤ →+ Additive (ZMod p)ˣ :=
    { toFun := fun k => Additive.ofMul (g ^ k)
      map_zero' := by simp
      map_add' := fun a b => by simp [zpow_add] }
  have hf_int : f_int (n : ℤ) = 0 := by
    change Additive.ofMul (g ^ (n : ℤ)) = Additive.ofMul 1
    rw [zpow_natCast, hgn]
  let φ : ZMod n →+ Additive (ZMod p)ˣ := ZMod.lift n ⟨f_int, hf_int⟩
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Additive.toMul y))
    refine ⟨(k : ZMod n), ?_⟩
    simp only [φ, ZMod.lift_coe, f_int, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact congrArg Additive.ofMul hk
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hφ_surj, ?_⟩
    rw [ZMod.card, Fintype.card_congr Additive.toMul, hcard]
  let e : ZMod n ≃+ Additive (ZMod p)ˣ := AddEquiv.ofBijective φ hφ_bij
  let ωu : ℂˣ := Units.mk0 omegaC omegaC_ne_zero
  have hωu3 : ωu ^ 3 = 1 := Units.ext (by simpa [ωu] using omegaC_pow_three)
  let w_int : ℤ →+ Additive ℂˣ :=
    { toFun := fun k => Additive.ofMul (ωu ^ k)
      map_zero' := by simp
      map_add' := fun a b => by simp [zpow_add] }
  have hw_int : w_int (3 : ℤ) = 0 := by
    change Additive.ofMul (ωu ^ (3 : ℤ)) = Additive.ofMul 1
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, hωu3]
  let ψ3 : ZMod 3 →+ Additive ℂˣ := ZMod.lift 3 ⟨w_int, hw_int⟩
  let cast3 : ZMod n →+ ZMod 3 := (ZMod.castHom h3dvd (ZMod 3)).toAddMonoidHom
  let hadd : Additive (ZMod p)ˣ →+ Additive ℂˣ := ψ3.comp (cast3.comp e.symm.toAddMonoidHom)
  let hmul : (ZMod p)ˣ →* ℂˣ :=
    { toFun := fun u => Additive.toMul (hadd (Additive.ofMul u))
      map_one' := map_zero hadd
      map_mul' := fun a b => map_add hadd (Additive.ofMul a) (Additive.ofMul b) }
  let χ : DirichletCharacter ℂ p := MulChar.ofUnitHom hmul
  have hχ_coe : ∀ u : (ZMod p)ˣ, χ (u : ZMod p) = ((hmul u : ℂˣ) : ℂ) :=
    MulChar.ofUnitHom_coe hmul
  have hχ_pow3 : χ ^ 3 = 1 := by
    ext u
    rw [pow_succ, sq, MulChar.mul_apply, MulChar.mul_apply, MulChar.one_apply_coe, hχ_coe u]
    have h3z : 3 • cast3 (e.symm (Additive.ofMul u)) = 0 := by
      rw [nsmul_eq_mul]
      have h30 : ((3 : ℕ) : ZMod 3) = 0 := by decide
      rw [h30, zero_mul]
    have h3a : 3 • hadd (Additive.ofMul u) = 0 := by
      change 3 • ψ3 (cast3 (e.symm (Additive.ofMul u))) = 0
      rw [← map_nsmul, h3z, map_zero]
    have h3u : hmul u ^ 3 = 1 := h3a
    have h3c : ((hmul u : ℂˣ) : ℂ) ^ 3 = 1 := by
      rw [← Units.val_pow_eq_pow_val, h3u, Units.val_one]
    simpa [pow_succ, sq] using h3c
  have hχ_ne1 : χ ≠ 1 := by
    intro h1
    have hval := congrArg (fun f : DirichletCharacter ℂ p => f (g : ZMod p)) h1
    rw [MulChar.one_apply_coe] at hval
    have heg : e 1 = Additive.ofMul g := by
      have h1z : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := by simp
      rw [h1z]
      change (ZMod.lift n ⟨f_int, hf_int⟩) ((1 : ℤ) : ZMod n) = Additive.ofMul g
      rw [ZMod.lift_coe]
      simp [f_int]
    have hesymm : e.symm (Additive.ofMul g) = 1 := by
      rw [← heg, AddEquiv.symm_apply_apply]
    have hcast1 : cast3 1 = 1 := map_one (ZMod.castHom h3dvd (ZMod 3))
    have hψ1 : ψ3 1 = Additive.ofMul ωu := by
      have h1z : (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) := by simp
      rw [h1z]
      change (ZMod.lift 3 ⟨w_int, hw_int⟩) ((1 : ℤ) : ZMod 3) = Additive.ofMul ωu
      rw [ZMod.lift_coe]
      simp [w_int]
    have hχg : χ (g : ZMod p) = omegaC := by
      rw [hχ_coe g]
      change ((Additive.toMul (ψ3 (cast3 (e.symm (Additive.ofMul g)))) : ℂˣ) : ℂ) = omegaC
      rw [hesymm, hcast1, hψ1]
      rfl
    rw [hχg] at hval
    exact omegaC_ne_one hval
  have hχ_prim : χ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    rcases hp.eq_one_or_self_of_dvd χ.conductor χ.conductor_dvd_level with h1 | hp'
    · exfalso
      exact hχ_ne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
    · exact hp'
  exact ⟨χ, hχ_prim, hχ_pow3, hχ_ne1⟩

theorem cubic_trace_props {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ((cubicChar p).IsPrimitive ∧
      cubicChar p ≠ 1 ∧
      orderOf (cubicChar p) = 3 ∧
      cubicChar p ^ 3 = 1 ∧
      (∀ a : ZMod p, star (cubicChar p a) = (cubicChar p ^ 2) a) ∧
      cubicChar p ^ 2 = (cubicChar p)⁻¹) ∧
    (∀ m : ℤ,
      cubicChar p (m : ZMod p) + star (cubicChar p (m : ZMod p)) = (cubicTrace p m : ℂ) ∧
      cubicTrace p m ∈ ({-1, 0, 2} : Set ℝ) ∧
      |cubicTrace p m| ≤ 2 ∧
      -cubicTrace p m ≤ 1) ∧
    (∀ m : ℤ, cubicTrace p m = 0 ↔ (p : ℤ) ∣ m) ∧
    (∀ m : ℤ, ¬ (p : ℤ) ∣ m →
      (Nat.card {r : (ZMod p)ˣ // (r : ZMod p) ^ 3 = (m : ZMod p)} : ℝ) =
        1 + cubicTrace p m) := by
  have : Fact p.Prime := ⟨hp⟩
  have h_ex : ∃ χ : DirichletCharacter ℂ p, χ.IsPrimitive ∧ χ ^ 3 = 1 ∧ χ ≠ 1 :=
    exists_primitive_cubic_char hp hp3
  have hdef : cubicChar p = h_ex.choose := by
    simp [cubicChar, hp, hp3, h_ex]
  have hspec := h_ex.choose_spec
  rw [← hdef] at hspec
  obtain ⟨hprim, hpow3, hne1⟩ := hspec
  have hord : orderOf (cubicChar p) = 3 := by
    have hdvd : orderOf (cubicChar p) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow3
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact h3
  have hunit_pow3 : ∀ a : ZMod p, a ≠ 0 → (cubicChar p a) ^ 3 = 1 := by
    intro a ha
    let u : (ZMod p)ˣ := Units.mk0 a ha
    have h1 := congrArg (fun f : DirichletCharacter ℂ p => f (u : ZMod p)) hpow3
    rw [MulChar.one_apply_coe, pow_succ, sq, MulChar.mul_apply, MulChar.mul_apply] at h1
    simpa [u, pow_succ, sq] using h1
  have hstar : ∀ a : ZMod p, star (cubicChar p a) = (cubicChar p ^ 2) a := by
    intro a
    rw [sq, MulChar.mul_apply, ← sq]
    by_cases ha : a = 0
    · subst ha
      rw [MulChar.map_zero]
      simp
    · exact complex_star_eq_sq_of_pow_three (hunit_pow3 a ha)
  have hinv : cubicChar p ^ 2 = (cubicChar p)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, hpow3]
  have htrace_zero : ∀ m : ℤ, (m : ZMod p) = 0 → cubicTrace p m = 0 := by
    intro m hm
    simp [cubicTrace, hm, MulChar.map_zero]
  have htrace_one : ∀ m : ℤ, (m : ZMod p) ≠ 0 → cubicChar p (m : ZMod p) = 1 →
      cubicTrace p m = 2 := by
    intro m _ h1
    simp [cubicTrace, h1]
    norm_num
  have htrace_other : ∀ m : ℤ, (m : ZMod p) ≠ 0 → cubicChar p (m : ZMod p) ≠ 1 →
      cubicTrace p m = -1 := by
    intro m hm0 hne
    set z := cubicChar p (m : ZMod p)
    have hz3 : z ^ 3 = 1 := hunit_pow3 (m : ZMod p) hm0
    have hsz : star z = z ^ 2 := complex_star_eq_sq_of_pow_three hz3
    have hfac : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hz3
    have hz2 : z ^ 2 + z + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    have hsum : cubicChar p (m : ZMod p) + star (cubicChar p (m : ZMod p)) = -1 := by
      change z + star z = -1
      rw [hsz]
      linear_combination hz2
    rw [cubicTrace, hsum]
    simp
  refine ⟨⟨hprim, hne1, hord, hpow3, hstar, hinv⟩, ?_, ?_, ?_⟩
  · intro m
    have hre : cubicChar p (m : ZMod p) + star (cubicChar p (m : ZMod p)) =
        (cubicTrace p m : ℂ) := by
      apply Complex.ext
      · simp [cubicTrace]
      · simp [cubicTrace]
    have hmem : cubicTrace p m ∈ ({-1, 0, 2} : Set ℝ) := by
      by_cases hm0 : (m : ZMod p) = 0
      · simp [htrace_zero m hm0]
      · by_cases h1 : cubicChar p (m : ZMod p) = 1
        · simp [htrace_one m hm0 h1]
        · simp [htrace_other m hm0 h1]
    refine ⟨hre, hmem, ?_, ?_⟩
    · rcases hmem with h | h | h <;> rw [h] <;> norm_num
    · rcases hmem with h | h | h <;> rw [h] <;> norm_num
  · intro m
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h0
      by_contra hm0
      by_cases h1 : cubicChar p (m : ZMod p) = 1
      · linarith [htrace_one m hm0 h1]
      · linarith [htrace_other m hm0 h1]
    · exact htrace_zero m
  · intro m hndvd
    have hm0 : (m : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    let u : (ZMod p)ˣ := Units.mk0 (m : ZMod p) hm0
    let cubeHom : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom 3
    let χu : (ZMod p)ˣ →* ℂˣ :=
      { toFun := fun r =>
          Units.mk0 (cubicChar p (r : ZMod p)) (by
            intro h0
            have h3 := hunit_pow3 (r : ZMod p) r.ne_zero
            rw [h0] at h3
            norm_num at h3)
        map_one' := by
          ext
          simp
        map_mul' := fun a b => by
          ext
          simp [map_mul] }
    have hrange_le : cubeHom.range ≤ χu.ker := by
      rintro y ⟨r, rfl⟩
      rw [MonoidHom.mem_ker]
      ext
      simp only [χu, cubeHom, powMonoidHom_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        Units.val_mk0, Units.val_one, Units.val_pow_eq_pow_val, map_pow]
      exact hunit_pow3 (r : ZMod p) r.ne_zero
    have hker_le3 : Nat.card cubeHom.ker ≤ 3 := by
      let P : Polynomial (ZMod p) := Polynomial.X ^ 3 - 1
      have hP0 : P ≠ 0 := by
        intro h0
        have hev := congrArg (Polynomial.eval (0 : ZMod p)) h0
        simp [P] at hev
      have hPdeg : P.natDegree ≤ 3 := by
        calc
          P.natDegree ≤ max (Polynomial.X ^ 3 : Polynomial (ZMod p)).natDegree
              (1 : Polynomial (ZMod p)).natDegree := Polynomial.natDegree_sub_le _ _
          _ ≤ 3 := by simp
      let f : cubeHom.ker → P.roots.toFinset := fun r =>
        ⟨(r.1 : ZMod p), by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
          have hr3 : r.1 ^ 3 = 1 := r.2
          simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one]
          rw [← Units.val_pow_eq_pow_val, hr3, Units.val_one, sub_self]⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        apply Subtype.ext
        apply Units.ext
        exact congrArg Subtype.val hab
      rw [Nat.card_eq_fintype_card]
      calc
        Fintype.card cubeHom.ker ≤ Fintype.card P.roots.toFinset :=
          Fintype.card_le_of_injective f hf_inj
        _ = P.roots.toFinset.card := Fintype.card_coe _
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ 3 := hPdeg
    have hrange_ge3 : 3 ≤ Nat.card χu.range := by
      have hex_ne : ∃ v : (ZMod p)ˣ, cubicChar p (v : ZMod p) ≠ 1 := by
        by_contra hall
        apply hne1
        ext a
        have ha : cubicChar p (a : ZMod p) = 1 := by
          by_contra h
          exact hall ⟨a, h⟩
        rw [ha, MulChar.one_apply_coe]
      obtain ⟨v, hv⟩ := hex_ne
      let ζ : ℂˣ := χu v
      have hζ1 : ζ ≠ 1 := by
        intro h
        apply hv
        exact congrArg Units.val h
      have hζ3 : ζ ^ 3 = 1 := by
        ext
        simpa [ζ, χu] using hunit_pow3 (v : ZMod p) v.ne_zero
      have hζ2_ne1 : ζ ^ 2 ≠ 1 := by
        intro h2
        apply hζ1
        calc
          ζ = ζ ^ 3 * (ζ ^ 2)⁻¹ := by group
          _ = 1 * 1⁻¹ := by rw [hζ3, h2]
          _ = 1 := by simp
      have hζ_ne_ζ2 : ζ ≠ ζ ^ 2 := by
        intro h
        apply hζ1
        have : ζ * 1 = ζ * ζ := by simpa [sq] using h
        exact (mul_left_cancel this).symm
      let e0 : χu.range := ⟨1, ⟨1, map_one χu⟩⟩
      let e1 : χu.range := ⟨ζ, ⟨v, rfl⟩⟩
      let e2 : χu.range := ⟨ζ ^ 2, ⟨v ^ 2, map_pow χu v 2⟩⟩
      let S : Finset χu.range := {e0, e1, e2}
      have hScard : S.card = 3 := by
        have h01 : e0 ≠ e1 := fun h => hζ1 (congrArg Subtype.val h).symm
        have h02 : e0 ≠ e2 := fun h => hζ2_ne1 (congrArg Subtype.val h).symm
        have h12 : e1 ≠ e2 := fun h => hζ_ne_ζ2 (congrArg Subtype.val h)
        simp [S, h01, h02, h12]
      rw [Nat.card_eq_fintype_card, ← hScard]
      exact Finset.card_le_univ S
    have hprod1 : Nat.card cubeHom.ker * Nat.card cubeHom.range = Nat.card (ZMod p)ˣ :=
      card_ker_mul_card_range cubeHom
    have hprod2 : Nat.card χu.ker * Nat.card χu.range = Nat.card (ZMod p)ˣ :=
      card_ker_mul_card_range χu
    let incl : cubeHom.range → χu.ker := fun x => ⟨x.1, hrange_le x.2⟩
    have hincl_inj : Function.Injective incl := fun a b h =>
      Subtype.ext (congrArg (Subtype.val : χu.ker → (ZMod p)ˣ) h)
    have hle_bc : Nat.card cubeHom.range ≤ Nat.card χu.ker := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective incl hincl_inj
    have hb_pos : 0 < Nat.card cubeHom.range := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ⟨⟨1, ⟨1, map_one cubeHom⟩⟩⟩
    have hker_eq3 : Nat.card cubeHom.ker = 3 := by
      nlinarith
    have hbc_eq : Nat.card cubeHom.range = Nat.card χu.ker := by
      nlinarith
    have hrange_eq : cubeHom.range = χu.ker := by
      have hbij : Function.Bijective incl := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hincl_inj, ?_⟩
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact hbc_eq
      apply le_antisymm hrange_le
      intro x hx
      obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
      have hxy : y.1 = x := congrArg (Subtype.val : χu.ker → (ZMod p)ˣ) hy
      rw [← hxy]
      exact y.2
    have heq_sub :
        Nat.card {r : (ZMod p)ˣ // (r : ZMod p) ^ 3 = (m : ZMod p)} =
        Nat.card {r : (ZMod p)ˣ // r ^ 3 = u} := by
      apply Nat.card_congr
      refine
        { toFun := fun r => ⟨r.1, Units.ext (by simpa [u] using r.2)⟩
          invFun := fun r => ⟨r.1, by simpa [u] using congrArg Units.val r.2⟩
          left_inv := fun r => rfl
          right_inv := fun r => rfl }
    rw [heq_sub]
    by_cases h1 : cubicChar p (m : ZMod p) = 1
    · have hu_mem : u ∈ cubeHom.range := by
        rw [hrange_eq, MonoidHom.mem_ker]
        ext
        simpa [χu, u] using h1
      obtain ⟨r₀, hr₀⟩ := hu_mem
      have hr₀' : r₀ ^ 3 = u := hr₀
      have hcard_fib : Nat.card {r : (ZMod p)ˣ // r ^ 3 = u} = Nat.card cubeHom.ker := by
        apply Nat.card_congr
        refine
          { toFun := fun r => ⟨r.1 * r₀⁻¹, by
              change (r.1 * r₀⁻¹) ^ 3 = 1
              rw [mul_pow, inv_pow, r.2, hr₀', mul_inv_cancel]⟩
            invFun := fun k => ⟨k.1 * r₀, by
              rw [mul_pow, show k.1 ^ 3 = 1 from k.2, hr₀', one_mul]⟩
            left_inv := fun r => by ext; simp
            right_inv := fun k => by ext; simp }
      rw [hcard_fib, hker_eq3, htrace_one m hm0 h1]
      norm_num
    · have hu_not : u ∉ cubeHom.range := by
        rw [hrange_eq, MonoidHom.mem_ker]
        intro hker
        apply h1
        have := congrArg Units.val hker
        simpa [χu, u] using this
      have : IsEmpty {r : (ZMod p)ˣ // r ^ 3 = u} :=
        ⟨fun r => hu_not ⟨r.1, r.2⟩⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, htrace_other m hm0 h1]
      norm_num

end Cl3SecondMoment
end
