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
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.D_padic_meas

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma padicInt_isUnit_iff_not_dvd {p : ℕ} [Fact p.Prime] (x : PadicInt p) :
    IsUnit x ↔ ¬ ((p : PadicInt p) ∣ x) := by
  constructor
  · intro hx ⟨k, hk⟩
    rw [hk] at hx
    have hp_unit : IsUnit (p : PadicInt p) := isUnit_of_mul_isUnit_left hx
    have hp_norm : ‖(p : PadicInt p)‖ = 1 := PadicInt.isUnit_iff.mp hp_unit
    rw [PadicInt.norm_p] at hp_norm
    have hlt : (p : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    linarith
  · intro hndvd
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hndvd (dvd_zero _)
    have hspec := PadicInt.unitCoeff_spec hx0
    rcases Nat.eq_zero_or_pos x.valuation with hval | hval
    · rw [hval, pow_zero, mul_one] at hspec
      rw [hspec]
      exact Units.isUnit _
    · exfalso
      apply hndvd
      rw [hspec]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ hval.ne') _

private lemma padicInt_toZMod_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] (x : PadicInt p) :
    PadicInt.toZMod x = 0 ↔ (p : PadicInt p) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    padicInt_isUnit_iff_not_dvd, not_not]

private lemma padicInt_unit_mod_two [Fact (Nat.Prime 2)] (u : (PadicInt 2)ˣ) :
    ∃ m : PadicInt 2, u.val = 1 + 2 * m := by
  have hu_ne : PadicInt.toZMod u.val ≠ 0 := by
    intro h0
    have hu : IsUnit (PadicInt.toZMod u.val) := u.isUnit.map PadicInt.toZMod
    rw [h0] at hu
    exact not_isUnit_zero hu
  have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z
    · left; rfl
    · right; rfl
  have hu_one : PadicInt.toZMod u.val = 1 := (hcases _).resolve_left hu_ne
  have hdvd : ((2 : ℕ) : PadicInt 2) ∣ u.val - 1 := by
    rw [← padicInt_toZMod_eq_zero_iff_dvd, map_sub, hu_one, map_one, sub_self]
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨m, ?_⟩
  norm_num at hm
  linear_combination hm

private lemma padicInt_isSquare_one_add_of_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (a : PadicInt p) (ha : ∃ k : PadicInt p, a = 1 + (p : PadicInt p) * k) :
    ∃ u : (PadicInt p)ˣ, u.val ^ 2 = a := by
  obtain ⟨k, rfl⟩ := ha
  let F : Polynomial (PadicInt p) := Polynomial.X ^ 2 - Polynomial.C (1 + (p : PadicInt p) * k)
  have hFeval : F.eval 1 = -((p : PadicInt p) * k) := by
    simp [F]
  have hFderiv : F.derivative = 2 * Polynomial.X := by
    dsimp only [F]
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, sq,
      Polynomial.derivative_mul, Polynomial.derivative_X]
    ring
  have hFdeval : F.derivative.eval 1 = 2 := by
    simp [hFderiv]
  have hp_gt2 : 2 < p := by
    have h2le := (Fact.out : p.Prime).two_le
    omega
  have h2_ndvd : ¬ (p ∣ 2) := fun h => by
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have h2_zmod : PadicInt.toZMod (2 : PadicInt p) ≠ 0 := by
    rw [show (2 : PadicInt p) = ((2 : ℕ) : PadicInt p) by norm_num,
      map_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact h2_ndvd
  have h2_unit : IsUnit (2 : PadicInt p) :=
    (padicInt_isUnit_iff_not_dvd 2).mpr (mt (padicInt_toZMod_eq_zero_iff_dvd 2).mpr h2_zmod)
  have h2_norm : ‖(2 : PadicInt p)‖ = 1 := PadicInt.isUnit_iff.mp h2_unit
  have hnorm : ‖F.eval 1‖ < ‖F.derivative.eval 1‖ ^ 2 := by
    rw [hFeval, hFdeval, h2_norm, one_pow, norm_neg]
    calc ‖(p : PadicInt p) * k‖
        ≤ ‖(p : PadicInt p)‖ * ‖k‖ := norm_mul_le _ _
      _ ≤ ‖(p : PadicInt p)‖ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one k) (norm_nonneg _)
      _ = (p : ℝ)⁻¹ := by rw [mul_one, PadicInt.norm_p]
      _ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨z, hz, _, _, _⟩ := hensels_lemma hnorm
  have hz2 : z ^ 2 = 1 + (p : PadicInt p) * k := by
    simp only [F, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hz
    exact sub_eq_zero.mp hz
  have hz_unit : IsUnit z := by
    rw [padicInt_isUnit_iff_not_dvd, ← padicInt_toZMod_eq_zero_iff_dvd]
    intro h0
    have hp0 : PadicInt.toZMod (p : PadicInt p) = 0 :=
      (padicInt_toZMod_eq_zero_iff_dvd _).mpr dvd_rfl
    have hsq := congrArg PadicInt.toZMod hz2
    simp only [map_pow, map_add, map_one, map_mul, h0, hp0,
      zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] at hsq
    exact zero_ne_one hsq
  obtain ⟨u, rfl⟩ := hz_unit
  exact ⟨u, hz2⟩

private lemma padicInt_isSquare_one_add_eight [Fact (Nat.Prime 2)]
    (a : PadicInt 2) (ha : ∃ k : PadicInt 2, a = 1 + (2 : PadicInt 2) ^ 3 * k) :
    ∃ u : (PadicInt 2)ˣ, u.val ^ 2 = a := by
  obtain ⟨k, rfl⟩ := ha
  let F : Polynomial (PadicInt 2) := Polynomial.X ^ 2 - Polynomial.C (1 + (2 : PadicInt 2) ^ 3 * k)
  have hFeval : F.eval 1 = -((2 : PadicInt 2) ^ 3 * k) := by
    simp [F]
  have hFderiv : F.derivative = 2 * Polynomial.X := by
    dsimp only [F]
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, sq,
      Polynomial.derivative_mul, Polynomial.derivative_X]
    ring
  have hFdeval : F.derivative.eval 1 = 2 := by
    simp [hFderiv]
  have h2_norm : ‖(2 : PadicInt 2)‖ = (2 : ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p := 2))
  have h23 : ‖(2 : PadicInt 2) ^ 3‖ ≤ ‖(2 : PadicInt 2)‖ ^ 3 := by
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    calc ‖(2 : PadicInt 2) * 2 * 2‖
        ≤ ‖(2 : PadicInt 2) * 2‖ * ‖(2 : PadicInt 2)‖ := norm_mul_le _ _
      _ ≤ ‖(2 : PadicInt 2)‖ * ‖(2 : PadicInt 2)‖ * ‖(2 : PadicInt 2)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
  have hnorm : ‖F.eval 1‖ < ‖F.derivative.eval 1‖ ^ 2 := by
    rw [hFeval, hFdeval, norm_neg]
    calc ‖(2 : PadicInt 2) ^ 3 * k‖
        ≤ ‖(2 : PadicInt 2) ^ 3‖ * ‖k‖ := norm_mul_le _ _
      _ ≤ ‖(2 : PadicInt 2)‖ ^ 3 * 1 :=
          mul_le_mul h23 (PadicInt.norm_le_one k)
            (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
      _ < ‖(2 : PadicInt 2)‖ ^ 2 := by
          rw [h2_norm]
          norm_num
  obtain ⟨z, hz, _, _, _⟩ := hensels_lemma hnorm
  have hz2 : z ^ 2 = 1 + (2 : PadicInt 2) ^ 3 * k := by
    simp only [F, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hz
    exact sub_eq_zero.mp hz
  have hz_unit : IsUnit z := by
    rw [padicInt_isUnit_iff_not_dvd, ← padicInt_toZMod_eq_zero_iff_dvd]
    intro h0
    have hp0 : PadicInt.toZMod (2 : PadicInt 2) = 0 := by
      rw [show (2 : PadicInt 2) = ((2 : ℕ) : PadicInt 2) by norm_num,
        padicInt_toZMod_eq_zero_iff_dvd]
    have hsq := congrArg PadicInt.toZMod hz2
    simp only [map_pow, map_add, map_one, map_mul, h0, hp0,
      zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_mul, add_zero] at hsq
    exact zero_ne_one hsq
  obtain ⟨u, rfl⟩ := hz_unit
  exact ⟨u, hz2⟩

private lemma localQuadNorm_mul {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z w : localQuadAlg p D) :
    localQuadNorm (z * w) = localQuadNorm z * localQuadNorm w := by
  simp [localQuadNorm]
  ring

private lemma localMaxOrder_isUnit_of_norm_eq_unit {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (x₁ y₁ : PadicInt p) (u : (PadicInt p)ˣ)
    (hnorm : x₁ ^ 2 + localOrderTraceCoeff p D * x₁ * y₁ +
      localOrderNormCoeff p D * y₁ ^ 2 = u.val) :
    ∃ α : (localMaxOrder p D)ˣ, α.val = ⟨x₁, y₁⟩ := by
  let a : localMaxOrder p D := ⟨x₁, y₁⟩
  let b : localMaxOrder p D :=
    ⟨u⁻¹.val * (x₁ + localOrderTraceCoeff p D * y₁), u⁻¹.val * (-y₁)⟩
  have hmul_inv : u⁻¹.val * u.val = 1 := by exact_mod_cast u.inv_mul
  have hab : a * b = 1 := by
    ext
    · rw [show (1 : localMaxOrder p D).re = 1 from rfl]
      simp [a, b]
      have hnorm_coe : (x₁ : Padic p) ^ 2 + (localOrderTraceCoeff p D : Padic p) * (x₁ : Padic p) * (y₁ : Padic p) +
          (localOrderNormCoeff p D : Padic p) * (y₁ : Padic p) ^ 2 = (u.val : Padic p) := by
        have h := congrArg (fun z : PadicInt p => (z : Padic p)) hnorm
        push_cast at h
        exact h
      have hmul_inv_coe : (u⁻¹.val : Padic p) * (u.val : Padic p) = 1 := by
        rw [← PadicInt.coe_mul, hmul_inv]
        exact PadicInt.coe_one
      rw [← hmul_inv_coe]
      linear_combination (u⁻¹.val : Padic p) * hnorm_coe
    · rw [show (1 : localMaxOrder p D).im = 0 from rfl]
      simp [a, b]
      ring
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

private lemma zmod_exists_sq_add_mul_sq {p : ℕ} [Fact p.Prime]
    {d u : ZMod p} (hd : d ≠ 0) :
    ∃ a b : ZMod p, a ^ 2 + d * b ^ 2 = u := by
  let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  have h0S : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
  have hcard_p : p ≤ 1 + 2 * (S.erase 0).card := by
    have hsum : (Finset.univ : Finset (ZMod p)).card =
        ∑ s ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
    rw [Finset.card_univ, ZMod.card, ← Finset.add_sum_erase _ _ h0S] at hsum
    refine hsum.le.trans (add_le_add ?_ ?_)
    · have hfib0 : Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0) = {0} := by
        ext x
        simp [sq_eq_zero_iff]
      rw [hfib0, Finset.card_singleton]
    · calc
        ∑ s ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card
            ≤ ∑ _s ∈ S.erase 0, 2 := by
              apply Finset.sum_le_sum
              intro s hs
              obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hs)
              have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = s) ⊆ {x₀, -x₀} := by
                intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                rw [← hx₀] at hx
                have hfac : (x - x₀) * (x + x₀) = 0 := by linear_combination hx
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rcases mul_eq_zero.mp hfac with h1 | h2
                · left; exact sub_eq_zero.mp h1
                · right; exact eq_neg_of_add_eq_zero_left h2
              exact (Finset.card_le_card hsub).trans (by
                simpa using Finset.card_insert_le x₀ {-x₀})
        _ = 2 * (S.erase 0).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  have hcard_erase : (S.erase 0).card = S.card - 1 := Finset.card_erase_of_mem h0S
  have h2S : p + 1 ≤ 2 * S.card := by omega
  let T : Finset (ZMod p) := S.image (fun s : ZMod p => u - d * s)
  have hinj : Function.Injective (fun s : ZMod p => u - d * s) := by
    intro s₁ s₂ h
    have h' : d * s₁ = d * s₂ := by linear_combination -h
    exact mul_left_cancel₀ hd h'
  have hT_card : T.card = S.card := Finset.card_image_of_injective S hinj
  have hunion : (S ∪ T).card ≤ p := by
    calc (S ∪ T).card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
      _ = p := ZMod.card p
  have hinter_pos : 0 < (S ∩ T).card := by
    have := Finset.card_union_add_card_inter S T
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter] at hw
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hw.1
  obtain ⟨s, hs, hsw⟩ := Finset.mem_image.mp hw.2
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hs
  refine ⟨a, b, ?_⟩
  rw [ha, hb]
  linear_combination -hsw

theorem padicInt_one_add_pow_three_isSquare (p : ℕ) [Fact p.Prime] :
    (∀ a : PadicInt p, (∃ k : PadicInt p, a = 1 + (p : PadicInt p) ^ 3 * k) →
      ∃ u : (PadicInt p)ˣ, u.val ^ 2 = a) ∧
    (p ≠ 2 → ∀ a : PadicInt p, (∃ k : PadicInt p, a = 1 + (p : PadicInt p) * k) →
      ∃ u : (PadicInt p)ˣ, u.val ^ 2 = a) ∧
    (∀ D ∈ localFundDisc p, IsLocalQuadSplit p D →
      ∃ δ : (PadicInt p)ˣ, δ.val ^ 2 = -D) ∧
    (∀ D ∈ localFundDisc p, IsLocalQuadInert p D →
      Set.range (fun α : (localMaxOrder p D)ˣ =>
          localQuadNorm (localOrderToAlg p D α.val)) =
        Set.range (fun u : (PadicInt p)ˣ => (u.val : Padic p))) := by
  have h1b : p ≠ 2 → ∀ a : PadicInt p, (∃ k : PadicInt p, a = 1 + (p : PadicInt p) * k) →
      ∃ u : (PadicInt p)ˣ, u.val ^ 2 = a :=
    padicInt_isSquare_one_add_of_odd
  have h1a : ∀ a : PadicInt p, (∃ k : PadicInt p, a = 1 + (p : PadicInt p) ^ 3 * k) →
      ∃ u : (PadicInt p)ˣ, u.val ^ 2 = a := by
    intro a ⟨k, hk⟩
    by_cases hp2 : p = 2
    · subst hp2
      exact padicInt_isSquare_one_add_eight a ⟨k, by simpa using hk⟩
    · exact h1b hp2 a ⟨(p : PadicInt p) ^ 2 * k, by rw [hk]; ring⟩
  refine ⟨h1a, h1b, ?_, ?_⟩
  · intro D _ hsplit
    by_cases hp2 : p = 2
    · subst hp2
      unfold IsLocalQuadSplit at hsplit
      rw [if_pos rfl] at hsplit
      obtain ⟨k, hk⟩ := hsplit
      exact padicInt_isSquare_one_add_eight (-D) ⟨-1 - k, by rw [hk]; ring⟩
    · unfold IsLocalQuadSplit at hsplit
      rw [if_neg hp2] at hsplit
      obtain ⟨hndvdD, x, m, hm⟩ := hsplit
      have hndvdx : ¬ ((p : PadicInt p) ∣ x) := by
        intro ⟨c, hc⟩
        apply hndvdD
        refine ⟨m - (p : PadicInt p) * c ^ 2, ?_⟩
        linear_combination hm - (x + (p : PadicInt p) * c) * hc
      obtain ⟨ux, hux⟩ := (padicInt_isUnit_iff_not_dvd x).mpr hndvdx
      have hmul_inv : ux.val * ux⁻¹.val = 1 := by exact_mod_cast ux.mul_inv
      obtain ⟨v, hv⟩ := h1b hp2 (1 + (p : PadicInt p) * (-(ux⁻¹.val ^ 2 * m)))
        ⟨-(ux⁻¹.val ^ 2 * m), rfl⟩
      refine ⟨ux * v, ?_⟩
      change (ux.val * v.val) ^ 2 = -D
      calc (ux.val * v.val) ^ 2
          = ux.val ^ 2 * v.val ^ 2 := by ring
        _ = ux.val ^ 2 * (1 + (p : PadicInt p) * (-(ux⁻¹.val ^ 2 * m))) := by rw [hv]
        _ = ux.val ^ 2 - (ux.val * ux⁻¹.val) ^ 2 * ((p : PadicInt p) * m) := by ring
        _ = x ^ 2 - (p : PadicInt p) * m := by rw [hmul_inv, hux]; ring
        _ = -D := by linear_combination hm
  · intro D hD hinert
    obtain ⟨⟨_, ⟨φ, hφ⟩, _, _, _, hnorm_formula, _⟩, _, _⟩ := localOrder_mem_iff p D hD
    ext y
    constructor
    · rintro ⟨α, rfl⟩
      let a : localMaxOrder p D := α.val
      let b : localMaxOrder p D := α⁻¹.val
      let na : PadicInt p := a.re ^ 2 + localOrderTraceCoeff p D * a.re * a.im +
        localOrderNormCoeff p D * a.im ^ 2
      let nb : PadicInt p := b.re ^ 2 + localOrderTraceCoeff p D * b.re * b.im +
        localOrderNormCoeff p D * b.im ^ 2
      have hna : localQuadNorm (localOrderToAlg p D a) = (na : Padic p) :=
        hnorm_formula a.re a.im
      have hnb : localQuadNorm (localOrderToAlg p D b) = (nb : Padic p) :=
        hnorm_formula b.re b.im
      have hmul_coe : ((na * nb : PadicInt p) : Padic p) = ((1 : PadicInt p) : Padic p) := by
        rw [PadicInt.coe_mul, PadicInt.coe_one, ← hna, ← hnb, ← localQuadNorm_mul,
          ← hφ a, ← hφ b, ← map_mul]
        have hab : a * b = 1 := by exact_mod_cast α.mul_inv
        rw [hab, map_one]
        unfold localQuadNorm
        rw [show (1 : localQuadAlg p D).re = 1 from rfl,
          show (1 : localQuadAlg p D).im = 0 from rfl]
        ring
      have hmul : na * nb = 1 := PadicInt.ext hmul_coe
      exact ⟨⟨na, nb, hmul, by rw [mul_comm]; exact hmul⟩, hna.symm⟩
    · rintro ⟨u, rfl⟩
      by_cases hp2 : p = 2
      · subst hp2
        unfold IsLocalQuadInert at hinert
        rw [if_pos rfl] at hinert
        obtain ⟨k, hk⟩ := hinert
        have h34 : ∃ k' : PadicInt 2, D = 3 + 4 * k' := ⟨2 * k, by rw [hk]; ring⟩
        have hτ : localOrderTraceCoeff 2 D = 1 := by
          unfold localOrderTraceCoeff
          rw [if_pos rfl, if_pos h34]
        have hν : localOrderNormCoeff 2 D = 2 * k + 1 := by
          unfold localOrderNormCoeff
          rw [if_pos rfl, dif_pos h34]
          have hch := Classical.choose_spec h34
          have h4 : (4 : PadicInt 2) * Classical.choose h34 = 4 * (2 * k) := by
            linear_combination -hch + hk
          have h4ne : (4 : PadicInt 2) ≠ 0 := by norm_num
          rw [mul_left_cancel₀ h4ne h4]
        obtain ⟨m, hm⟩ := padicInt_unit_mod_two u
        obtain ⟨r, hr2⟩ := padicInt_isSquare_one_add_eight
          (1 + (2 : PadicInt 2) ^ 3 * (m - k)) ⟨m - k, rfl⟩
        obtain ⟨x, hx⟩ := padicInt_unit_mod_two r
        have h4x : (4 : PadicInt 2) * (x ^ 2 + x) = 4 * (2 * m - 2 * k) := by
          calc (4 : PadicInt 2) * (x ^ 2 + x)
              = (1 + 2 * x) ^ 2 - 1 := by ring
            _ = r.val ^ 2 - 1 := by rw [← hx]
            _ = 1 + (2 : PadicInt 2) ^ 3 * (m - k) - 1 := by rw [hr2]
            _ = 4 * (2 * m - 2 * k) := by ring
        have hx2 : x ^ 2 + x = 2 * m - 2 * k := mul_left_cancel₀ (by norm_num) h4x
        have hnorm_eq : x ^ 2 + localOrderTraceCoeff 2 D * x * 1 +
            localOrderNormCoeff 2 D * 1 ^ 2 = u.val := by
          rw [hτ, hν]
          linear_combination hx2 - hm
        obtain ⟨α, hα⟩ := localMaxOrder_isUnit_of_norm_eq_unit x 1 u hnorm_eq
        exact ⟨α, by
          change localQuadNorm (localOrderToAlg 2 D α.val) = (u.val : Padic 2)
          rw [hα, hnorm_formula, hnorm_eq]⟩
      · unfold IsLocalQuadInert at hinert
        rw [if_neg hp2] at hinert
        have hndvdD : ¬ ((p : PadicInt p) ∣ D) := fun h =>
          hinert ⟨0, by simpa using h⟩
        have hd_ne : PadicInt.toZMod D ≠ 0 :=
          mt (padicInt_toZMod_eq_zero_iff_dvd D).mp hndvdD
        have hu_ne : PadicInt.toZMod u.val ≠ 0 := by
          intro h0
          have hu : IsUnit (PadicInt.toZMod u.val) := u.isUnit.map PadicInt.toZMod
          rw [h0] at hu
          exact not_isUnit_zero hu
        obtain ⟨a, b, hab⟩ := zmod_exists_sq_add_mul_sq (u := PadicInt.toZMod u.val) hd_ne
        let x₀ : PadicInt p := (a.val : PadicInt p)
        let y₀ : PadicInt p := (b.val : PadicInt p)
        have hx₀ : PadicInt.toZMod x₀ = a := by simp [x₀]
        have hy₀ : PadicInt.toZMod y₀ = b := by simp [y₀]
        have hdvd_diff : (p : PadicInt p) ∣ (u.val - (x₀ ^ 2 + D * y₀ ^ 2)) := by
          rw [← padicInt_toZMod_eq_zero_iff_dvd]
          simp [hx₀, hy₀, hab]
        obtain ⟨m, hm⟩ := hdvd_diff
        have hτ : localOrderTraceCoeff p D = 0 := by
          unfold localOrderTraceCoeff
          rw [if_neg hp2]
        have hν : localOrderNormCoeff p D = D := by
          unfold localOrderNormCoeff
          rw [if_neg hp2]
        have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
          by_cases ha0 : a = 0
          · right
            intro hb0
            rw [ha0, hb0] at hab
            simp at hab
            exact hu_ne hab.symm
          · exact Or.inl ha0
        rcases hab_ne with ha0 | hb0
        · have hx₀_unit : IsUnit x₀ :=
            (padicInt_isUnit_iff_not_dvd x₀).mpr
              (mt (padicInt_toZMod_eq_zero_iff_dvd x₀).mpr (by rw [hx₀]; exact ha0))
          obtain ⟨ux, hux⟩ := hx₀_unit
          have hmul_inv : ux.val * ux⁻¹.val = 1 := by exact_mod_cast ux.mul_inv
          obtain ⟨v, hv⟩ := h1b hp2 (1 + (p : PadicInt p) * (ux⁻¹.val ^ 2 * m))
            ⟨ux⁻¹.val ^ 2 * m, rfl⟩
          have hnorm_eq : (x₀ * v.val) ^ 2 + localOrderTraceCoeff p D * (x₀ * v.val) * y₀ +
              localOrderNormCoeff p D * y₀ ^ 2 = u.val := by
            rw [hτ, hν]
            calc (x₀ * v.val) ^ 2 + 0 * (x₀ * v.val) * y₀ + D * y₀ ^ 2
                = ux.val ^ 2 * v.val ^ 2 + D * y₀ ^ 2 := by rw [hux]; ring
              _ = ux.val ^ 2 * (1 + (p : PadicInt p) * (ux⁻¹.val ^ 2 * m)) + D * y₀ ^ 2 := by
                  rw [hv]
              _ = ux.val ^ 2 + (ux.val * ux⁻¹.val) ^ 2 * ((p : PadicInt p) * m) + D * y₀ ^ 2 := by
                  ring
              _ = x₀ ^ 2 + (p : PadicInt p) * m + D * y₀ ^ 2 := by rw [hmul_inv, hux]; ring
              _ = u.val := by linear_combination -hm
          obtain ⟨α, hα⟩ := localMaxOrder_isUnit_of_norm_eq_unit (x₀ * v.val) y₀ u hnorm_eq
          exact ⟨α, by
            change localQuadNorm (localOrderToAlg p D α.val) = (u.val : Padic p)
            rw [hα, hnorm_formula, hnorm_eq]⟩
        · have hy₀_unit : IsUnit y₀ :=
            (padicInt_isUnit_iff_not_dvd y₀).mpr
              (mt (padicInt_toZMod_eq_zero_iff_dvd y₀).mpr (by rw [hy₀]; exact hb0))
          obtain ⟨uy, huy⟩ := hy₀_unit
          obtain ⟨uD, huD⟩ := (padicInt_isUnit_iff_not_dvd D).mpr hndvdD
          have hmul_y : uy.val * uy⁻¹.val = 1 := by exact_mod_cast uy.mul_inv
          have hmul_D : uD.val * uD⁻¹.val = 1 := by exact_mod_cast uD.mul_inv
          obtain ⟨v, hv⟩ := h1b hp2 (1 + (p : PadicInt p) * (uD⁻¹.val * uy⁻¹.val ^ 2 * m))
            ⟨uD⁻¹.val * uy⁻¹.val ^ 2 * m, rfl⟩
          have hnorm_eq : x₀ ^ 2 + localOrderTraceCoeff p D * x₀ * (y₀ * v.val) +
              localOrderNormCoeff p D * (y₀ * v.val) ^ 2 = u.val := by
            rw [hτ, hν]
            calc x₀ ^ 2 + 0 * x₀ * (y₀ * v.val) + D * (y₀ * v.val) ^ 2
                = x₀ ^ 2 + uD.val * uy.val ^ 2 * v.val ^ 2 := by rw [huD, huy]; ring
              _ = x₀ ^ 2 + uD.val * uy.val ^ 2 *
                    (1 + (p : PadicInt p) * (uD⁻¹.val * uy⁻¹.val ^ 2 * m)) := by rw [hv]
              _ = x₀ ^ 2 + uD.val * uy.val ^ 2 +
                    (uD.val * uD⁻¹.val) * (uy.val * uy⁻¹.val) ^ 2 * ((p : PadicInt p) * m) := by
                  ring
              _ = x₀ ^ 2 + D * y₀ ^ 2 + (p : PadicInt p) * m := by
                  rw [hmul_D, hmul_y, huD, huy]; ring
              _ = u.val := by linear_combination -hm
          obtain ⟨α, hα⟩ := localMaxOrder_isUnit_of_norm_eq_unit x₀ (y₀ * v.val) u hnorm_eq
          exact ⟨α, by
            change localQuadNorm (localOrderToAlg p D α.val) = (u.val : Padic p)
            rw [hα, hnorm_formula, hnorm_eq]⟩

end Cl3DhN2Lattice
end
