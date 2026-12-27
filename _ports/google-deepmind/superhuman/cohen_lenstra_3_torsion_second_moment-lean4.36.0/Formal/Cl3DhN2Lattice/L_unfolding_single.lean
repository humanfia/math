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
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_quad_order_basis
import Formal.Cl3DhN2Lattice.L_norm_eq_index
import Formal.Cl3DhN2Lattice.L_cox_ext_contr
import Formal.Cl3DhN2Lattice.L_psi_props
import Formal.Cl3DhN2Lattice.L_eisenstein_inv
import Formal.Cl3DhN2Lattice.L_reduced_form_ideal
import Formal.Cl3DhN2Lattice.L_reduced_form_exists
import Formal.Cl3DhN2Lattice.L_reduced_form_unique
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma mem_coeIdeal_aux {D : ℕ} {I : Ideal (quadOrder D)}
    {y : FractionRing (quadOrder D)} :
    y ∈ (I : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) ↔
      ∃ x ∈ I, algebraMap (quadOrder D) (FractionRing (quadOrder D)) x = y :=
  Submodule.mem_map

private lemma span_singleton_eq_iff_eq_or_neg (D f D₀ : ℕ) (hD : IsNegDisc D) (hD4 : 4 < D)
    (hDf : D = f ^ 2 * D₀) (hD₀ : IsNegFundDisc D₀) (hf1 : 1 ≤ f)
    {x y : quadOrder D} (hx : x ≠ 0)
    (hspan : Ideal.span ({x} : Set (quadOrder D)) = Ideal.span ({y} : Set (quadOrder D))) :
    x = y ∨ x = -y := by
  have hyx : y ∣ x :=
    Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span (Set.mem_singleton x))
  have hxy : x ∣ y :=
    Ideal.mem_span_singleton.mp (hspan.symm ▸ Ideal.subset_span (Set.mem_singleton y))
  obtain ⟨r, hr⟩ := hyx
  obtain ⟨s, hs⟩ := hxy
  have hsr : s * r = 1 := by
    apply mul_left_cancel₀ hx
    calc
      x * (s * r) = (x * s) * r := (mul_assoc x s r).symm
      _ = y * r := by rw [← hs]
      _ = x := hr.symm
      _ = x * 1 := (mul_one x).symm
  let u : (quadOrder D)ˣ := ⟨r, s, by rw [mul_comm]; exact hsr, hsr⟩
  have hu := (quadOrder_mem_iff D f D₀ hD hD₀ hf1 hDf).2.2.2.1 hD4 u
  rcases hu with hu | hu
  · left
    have : r = 1 := congrArg Units.val hu
    rw [hr, this, mul_one]
  · right
    have : r = -1 := congrArg Units.val hu
    rw [hr, this, mul_neg, mul_one]

private lemma eisenstein_eq_tsum_posHalf (T : ℝ) (hT : 0 < T) (z : UpperHalfPlane) :
    let Ppos : Set (ℤ × ℤ) :=
      {p | Int.gcd p.1 p.2 = 1 ∧ (0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2))}
    let g : ℤ × ℤ → ℝ :=
      fun p => psiT T (z.im / ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2)
    Set.Finite {p : Ppos | g p.1 ≠ 0} ∧
    eisenstein T z = ∑' p : Ppos, g p.1 := by
  classical
  intro Ppos g
  have hinv := eisenstein_sl2_invariant T hT z
  have hfin : Set.Finite {p : ℤ × ℤ | g p ≠ 0} := hinv.1.1
  have hfin_pos : Set.Finite {p : Ppos | g p.1 ≠ 0} :=
    hfin.preimage Subtype.val_injective.injOn
  refine ⟨hfin_pos, ?_⟩
  have hgn : ∀ p : ℤ × ℤ, g (-p) = g p := by
    intro p
    show psiT T (z.im / ‖((-p.1 : ℤ) : ℂ) * (z : ℂ) + ((-p.2 : ℤ) : ℂ)‖ ^ 2) =
      psiT T (z.im / ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2)
    have hnorm : ‖((-p.1 : ℤ) : ℂ) * (z : ℂ) + ((-p.2 : ℤ) : ℂ)‖ =
        ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ := by
      have : ((-p.1 : ℤ) : ℂ) * (z : ℂ) + ((-p.2 : ℤ) : ℂ) =
          -((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) := by
        push_cast
        ring
      rw [this, norm_neg]
    rw [hnorm]
  have hsplit : ∀ p : ℤ × ℤ,
      (if Int.gcd p.1 p.2 = 1 then g p else 0) =
      (if p ∈ Ppos then g p else 0) + (if -p ∈ Ppos then g p else 0) := by
    intro p
    have hgcd_neg : Int.gcd (-p.1) (-p.2) = Int.gcd p.1 p.2 := by simp [Int.gcd]
    by_cases hgcd : Int.gcd p.1 p.2 = 1
    · have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
        by_contra h
        push Not at h
        rw [h.1, h.2] at hgcd
        norm_num at hgcd
      rcases lt_trichotomy p.1 0 with h1 | h1 | h1
      · have hp1 : p ∉ Ppos := by
          simp only [Ppos, Set.mem_ofPred_eq]
          omega
        have hp2 : -p ∈ Ppos := by
          show Int.gcd (-p.1) (-p.2) = 1 ∧ (0 < -p.1 ∨ (-p.1 = 0 ∧ 0 < -p.2))
          rw [hgcd_neg]
          exact ⟨hgcd, Or.inl (by omega)⟩
        simp [hgcd, hp1, hp2]
      · have h2ne : p.2 ≠ 0 := hne.resolve_left (not_not.mpr h1)
        rcases lt_or_gt_of_ne h2ne with h2 | h2
        · have hp1 : p ∉ Ppos := by
            simp only [Ppos, Set.mem_ofPred_eq]
            omega
          have hp2 : -p ∈ Ppos := by
            show Int.gcd (-p.1) (-p.2) = 1 ∧ (0 < -p.1 ∨ (-p.1 = 0 ∧ 0 < -p.2))
            rw [hgcd_neg]
            exact ⟨hgcd, Or.inr ⟨by omega, by omega⟩⟩
          simp [hgcd, hp1, hp2]
        · have hp1 : p ∈ Ppos := ⟨hgcd, Or.inr ⟨h1, h2⟩⟩
          have hp2 : -p ∉ Ppos := by
            show ¬ (Int.gcd (-p.1) (-p.2) = 1 ∧ (0 < -p.1 ∨ (-p.1 = 0 ∧ 0 < -p.2)))
            omega
          simp [hgcd, hp1, hp2]
      · have hp1 : p ∈ Ppos := ⟨hgcd, Or.inl h1⟩
        have hp2 : -p ∉ Ppos := by
          show ¬ (Int.gcd (-p.1) (-p.2) = 1 ∧ (0 < -p.1 ∨ (-p.1 = 0 ∧ 0 < -p.2)))
          omega
        simp [hgcd, hp1, hp2]
    · have hp1 : p ∉ Ppos := fun h => hgcd h.1
      have hp2 : -p ∉ Ppos := by
        intro h
        have h1 : Int.gcd (-p.1) (-p.2) = 1 := h.1
        rw [hgcd_neg] at h1
        exact hgcd h1
      simp [hgcd, hp1, hp2]
  have hs1 : Summable (fun p : ℤ × ℤ => if p ∈ Ppos then g p else 0) := by
    apply summable_of_hasFiniteSupport
    refine hfin.subset ?_
    intro p hp
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
    exact hp.2
  have hs2 : Summable (fun p : ℤ × ℤ => if -p ∈ Ppos then g p else 0) := by
    apply summable_of_hasFiniteSupport
    refine hfin.subset ?_
    intro p hp
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
    exact hp.2
  have heq_neg :
      (∑' p : ℤ × ℤ, if -p ∈ Ppos then g p else 0) =
      (∑' p : ℤ × ℤ, if p ∈ Ppos then g p else 0) := by
    have hfun : (fun p : ℤ × ℤ => if -p ∈ Ppos then g p else 0) =
        (fun p : ℤ × ℤ => if -p ∈ Ppos then g (-p) else 0) := by
      ext p
      by_cases h : -p ∈ Ppos <;> simp [h, hgn]
    rw [hfun]
    exact (Equiv.neg (ℤ × ℤ)).tsum_eq (fun p : ℤ × ℤ => if p ∈ Ppos then g p else 0)
  rw [hinv.1.2.1]
  have htsum_eq :
      (∑' p : ℤ × ℤ, if Int.gcd p.1 p.2 = 1 then g p else 0) =
      (∑' p : ℤ × ℤ, if p ∈ Ppos then g p else 0) +
        (∑' p : ℤ × ℤ, if -p ∈ Ppos then g p else 0) := by
    conv_lhs =>
      arg 1
      ext p
      rw [hsplit p]
    exact hs1.tsum_add hs2
  rw [htsum_eq, heq_neg]
  have hhalf : (1 / 2 : ℝ) * ((∑' p : ℤ × ℤ, if p ∈ Ppos then g p else 0) +
      (∑' p : ℤ × ℤ, if p ∈ Ppos then g p else 0)) =
      ∑' p : ℤ × ℤ, if p ∈ Ppos then g p else 0 := by ring
  rw [hhalf]
  have hind : (fun p : ℤ × ℤ => if p ∈ Ppos then g p else 0) = Ppos.indicator g := by
    ext p
    simp [Set.indicator]
  rw [hind, tsum_subtype Ppos g]

private lemma eisenstein_cmPoint_refl (D : ℕ) (hD : IsNegDisc D) (c : picOrder D)
    (T : ℝ) (hT : 0 < T) :
    eisenstein T (cmPoint D c⁻¹) =
      eisenstein T ⟨-starRingEnd ℂ (cmPoint D c : ℂ), by simpa using (cmPoint D c).im_pos⟩ ∧
    eisenstein T ⟨-starRingEnd ℂ (cmPoint D c : ℂ), by simpa using (cmPoint D c).im_pos⟩ =
      eisenstein T (cmPoint D c) := by
  let τ' : UpperHalfPlane :=
    ⟨-starRingEnd ℂ (cmPoint D c : ℂ), by simpa using (cmPoint D c).im_pos⟩
  obtain ⟨γ, hγ⟩ := ((reducedForm_unique D hD).2.1 c).2.2.1
  refine ⟨?_, ?_⟩
  · rw [← hγ]
    exact (eisenstein_sl2_invariant T hT τ').2.2.1 γ
  · exact (eisenstein_sl2_invariant T hT (cmPoint D c)).2.2.2.1

private lemma unfolding_pic_core (D f D₀ : ℕ) (hD : IsNegDisc D) (hD4 : 4 < D)
    (hDf : D = f ^ 2 * D₀) (hD₀ : IsNegFundDisc D₀) (hf1 : 1 ≤ f)
    (c : picOrder D) (T : ℝ) (hT : 0 < T) :
    (Function.support (fun I : {I : Ideal (quadOrder D) //
        RepresentsPicClass D I c ∧ IsPrimitiveIdeal D I ∧ Nat.Coprime (idealNorm D I) f} =>
      psiT T (Real.sqrt (D : ℝ) / (2 * (idealNorm D I.1 : ℝ))))).Finite ∧
    (∑' I : {I : Ideal (quadOrder D) //
        RepresentsPicClass D I c ∧ IsPrimitiveIdeal D I ∧ Nat.Coprime (idealNorm D I) f},
      psiT T (Real.sqrt (D : ℝ) / (2 * (idealNorm D I.1 : ℝ)))) ≤
      eisenstein T (cmPoint D c) ∧
    (f = 1 →
      (∑' I : {I : Ideal (quadOrder D) //
          RepresentsPicClass D I c ∧ IsPrimitiveIdeal D I ∧ Nat.Coprime (idealNorm D I) f},
        psiT T (Real.sqrt (D : ℝ) / (2 * (idealNorm D I.1 : ℝ)))) =
        eisenstein T (cmPoint D c)) := by
  classical
  let S := nonZeroDivisors (quadOrder D)
  let K := FractionRing (quadOrder D)
  let τ : UpperHalfPlane := cmPoint D c
  -- Choose the unique reduced primitive form (a₀, b₀, c₀) with formIdeal ∈ c⁻¹
  have hrf := (reducedForm_unique D hD).2.1 c
  obtain ⟨a₀, b₀, c₀, hred, hrep₀⟩ := hrf.2.2.2.1
  have hτ_props := hrf.2.2.2.2 a₀ b₀ c₀ hred hrep₀
  have hτ_eq : τ = formRoot D a₀ b₀ := hτ_props.1
  have hτ_im : τ.im = Real.sqrt (D : ℝ) / (2 * (a₀ : ℝ)) := hτ_props.2.2.1
  have ha₀ : 0 < a₀ := hred.1
  have hdisc : b₀ ^ 2 - 4 * a₀ * c₀ = -(D : ℤ) := hred.2.1
  have hprim : Nat.gcd (Nat.gcd a₀.natAbs b₀.natAbs) c₀.natAbs = 1 := hred.2.2.1
  let I₀ : Ideal (quadOrder D) := formIdeal D a₀ b₀
  have hform := formIdeal_mul_conj D a₀ b₀ c₀ hD ha₀ hdisc hprim
  have hI₀_mem : ∀ x : quadOrder D, x ∈ I₀ ↔
      ∃ n m : ℤ, (x : ℂ) = (n : ℂ) * (a₀ : ℂ) +
        (m : ℂ) * ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) := hform.1.2.2.1
  have hI₀_conj : I₀ * Ideal.map (orderConj D).toRingHom I₀ =
      Ideal.span ({(a₀ : quadOrder D)} : Set (quadOrder D)) := hform.2.1.1
  have hform4 := hform.2.2.2.1.2
  obtain ⟨u₀, hu₀_val, hu₀_mk⟩ := hrep₀
  -- Define elem m n ∈ I₀
  let elem : ℤ → ℤ → quadOrder D := fun m n => (hform4 m n).choose
  have helem_coe : ∀ m n : ℤ, (elem m n : ℂ) = (n : ℂ) * (a₀ : ℂ) +
      (m : ℂ) * ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) :=
    fun m n => (hform4 m n).choose_spec.1
  have helem_mem : ∀ m n : ℤ, elem m n ∈ I₀ :=
    fun m n => (hform4 m n).choose_spec.2.2.1
  have helem_conj : ∀ m n : ℤ, elem m n * orderConj D (elem m n) =
      ((a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) : ℤ) : quadOrder D) :=
    fun m n => (hform4 m n).choose_spec.2.2.2.2.1
  have helem_norm : ∀ m n : ℤ,
      ((a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) : ℤ) : ℝ) =
      (a₀ : ℝ) ^ 2 * ‖(m : ℂ) * (τ : ℂ) + (n : ℂ)‖ ^ 2 := by
    intro m n
    rw [hτ_eq]
    exact (hform4 m n).choose_spec.2.2.2.2.2.2
  have helem_inj : ∀ {m₁ n₁ m₂ n₂ : ℤ}, elem m₁ n₁ = elem m₂ n₂ → m₁ = m₂ ∧ n₁ = n₂ := by
    intro m₁ n₁ m₂ n₂ h
    have hc : (elem m₁ n₁ : ℂ) = (elem m₂ n₂ : ℂ) := congrArg Subtype.val h
    rw [helem_coe, helem_coe] at hc
    have him := congrArg Complex.im hc
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (D : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD.1)
    have hcalc_im : ∀ m n : ℤ,
        ((n : ℂ) * (a₀ : ℂ) +
          (m : ℂ) * ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2)).im =
        (m : ℝ) * (Real.sqrt (D : ℝ) / 2) := by
      intro m n
      simp [div_eq_mul_inv]
    rw [hcalc_im, hcalc_im] at him
    have hm_real : (m₁ : ℝ) = (m₂ : ℝ) :=
      mul_right_cancel₀ (div_pos hsqrt_pos zero_lt_two).ne' him
    have hm : m₁ = m₂ := Int.cast_injective hm_real
    subst hm
    have hna : (n₁ : ℂ) * (a₀ : ℂ) = (n₂ : ℂ) * (a₀ : ℂ) := add_right_cancel hc
    have ha₀_ne : (a₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha₀.ne'
    have hn_c : (n₁ : ℂ) = (n₂ : ℂ) := mul_right_cancel₀ ha₀_ne hna
    exact ⟨rfl, Int.cast_injective hn_c⟩
  have helem_zero : elem 0 0 = 0 := by
    apply Subtype.ext
    rw [helem_coe]
    simp
  have helem_neg : ∀ m n : ℤ, elem (-m) (-n) = -elem m n := by
    intro m n
    apply Subtype.ext
    change (elem (-m) (-n) : ℂ) = -(elem m n : ℂ)
    rw [helem_coe, helem_coe]
    push_cast
    ring
  have helem_mul : ∀ g m n : ℤ, elem (g * m) (g * n) = (g : quadOrder D) * elem m n := by
    intro g m n
    apply Subtype.ext
    change (elem (g * m) (g * n) : ℂ) = (g : ℂ) * (elem m n : ℂ)
    rw [helem_coe, helem_coe]
    push_cast
    ring
  have helem_ne_zero : ∀ {m n : ℤ}, Int.gcd m n = 1 → elem m n ≠ 0 := by
    intro m n hgcd h0
    rw [← helem_zero] at h0
    obtain ⟨hm, hn⟩ := helem_inj h0
    rw [hm, hn] at hgcd
    norm_num at hgcd
  have hmem_elem : ∀ {x : quadOrder D}, x ∈ I₀ → ∃ m n : ℤ, x = elem m n := by
    intro x hx
    obtain ⟨n, m, hnm⟩ := (hI₀_mem x).mp hx
    refine ⟨m, n, Subtype.ext ?_⟩
    rw [hnm, helem_coe]
  -- Define integral ideal idealOf p for p : ℤ × ℤ
  let idealOf : ℤ × ℤ → Ideal (quadOrder D) := fun p =>
    let J : FractionalIdeal S K :=
      FractionalIdeal.spanSingleton S (algebraMap (quadOrder D) K (elem p.1 p.2)) * u₀⁻¹.val
    { carrier := {x : quadOrder D | algebraMap (quadOrder D) K x ∈ J}
      add_mem' := fun hx hy => by
        show algebraMap (quadOrder D) K (_ + _) ∈ J
        rw [map_add]
        exact J.1.add_mem hx hy
      zero_mem' := by
        show algebraMap (quadOrder D) K 0 ∈ J
        rw [map_zero]
        exact J.1.zero_mem
      smul_mem' := fun r x hx => by
        show algebraMap (quadOrder D) K (r * x) ∈ J
        rw [map_mul, ← Algebra.smul_def]
        exact J.1.smul_mem r hx }
  have hidealOf_coe : ∀ p : ℤ × ℤ,
      (idealOf p : FractionalIdeal S K) =
      FractionalIdeal.spanSingleton S (algebraMap (quadOrder D) K (elem p.1 p.2)) * u₀⁻¹.val := by
    intro p
    set J : FractionalIdeal S K :=
      FractionalIdeal.spanSingleton S (algebraMap (quadOrder D) K (elem p.1 p.2)) * u₀⁻¹.val
    have hle_u0 : FractionalIdeal.spanSingleton S (algebraMap (quadOrder D) K (elem p.1 p.2)) ≤
        u₀.val := by
      rw [FractionalIdeal.spanSingleton_le_iff_mem, hu₀_val]
      exact mem_coeIdeal_aux.mpr ⟨elem p.1 p.2, helem_mem p.1 p.2, rfl⟩
    have hJ_le_one : J ≤ 1 := by
      calc
        J ≤ u₀.val * u₀⁻¹.val := mul_le_mul_of_nonneg_right hle_u0 bot_le
        _ = (u₀ * u₀⁻¹).val := rfl
        _ = 1 := by rw [mul_inv_cancel]; rfl
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_coeIdeal_aux.mp hy
      exact hx
    · intro hy
      have hy1 : y ∈ (1 : FractionalIdeal S K) := hJ_le_one hy
      rw [← FractionalIdeal.coeIdeal_top] at hy1
      obtain ⟨x, -, rfl⟩ := mem_coeIdeal_aux.mp hy1
      exact mem_coeIdeal_aux.mpr ⟨x, hy, rfl⟩
  have hidealOf_mul : ∀ p : ℤ × ℤ, idealOf p * I₀ = Ideal.span {elem p.1 p.2} := by
    intro p
    apply FractionalIdeal.coeIdeal_injective (K := K)
    dsimp only
    rw [FractionalIdeal.coeIdeal_mul, hidealOf_coe, ← hu₀_val, mul_assoc]
    have hu_inv : u₀⁻¹.val * u₀.val = 1 := by
      change (u₀⁻¹ * u₀).val = 1
      rw [inv_mul_cancel]
      rfl
    rw [hu_inv, mul_one, FractionalIdeal.coeIdeal_span_singleton]
  have hcancel_I0 : ∀ {I₁ I₂ : Ideal (quadOrder D)}, I₁ * I₀ = I₂ * I₀ → I₁ = I₂ := by
    intro I₁ I₂ h
    apply FractionalIdeal.coeIdeal_injective (K := K)
    dsimp only
    have h' : (I₁ : FractionalIdeal S K) * u₀.val = (I₂ : FractionalIdeal S K) * u₀.val := by
      rw [hu₀_val, ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul, h]
    calc
      (I₁ : FractionalIdeal S K) = (I₁ : FractionalIdeal S K) * (u₀ * u₀⁻¹).val := by
        rw [mul_inv_cancel]; exact (mul_one _).symm
      _ = ((I₁ : FractionalIdeal S K) * u₀.val) * u₀⁻¹.val := by
        rw [Units.val_mul, ← mul_assoc]
      _ = ((I₂ : FractionalIdeal S K) * u₀.val) * u₀⁻¹.val := by rw [h']
      _ = (I₂ : FractionalIdeal S K) * (u₀ * u₀⁻¹).val := by
        rw [Units.val_mul, mul_assoc]
      _ = (I₂ : FractionalIdeal S K) := by rw [mul_inv_cancel]; exact mul_one _
  have hidealOf_neg : ∀ p : ℤ × ℤ, idealOf (-p) = idealOf p := by
    intro p
    apply hcancel_I0
    rw [hidealOf_mul, hidealOf_mul]
    show Ideal.span {elem (-p.1) (-p.2)} = Ideal.span {elem p.1 p.2}
    rw [helem_neg, Ideal.span_singleton_neg]
  have hidealOf_rep : ∀ {p : ℤ × ℤ}, Int.gcd p.1 p.2 = 1 →
      RepresentsPicClass D (idealOf p) c := by
    intro p hgcd
    have hξ : elem p.1 p.2 ≠ 0 := helem_ne_zero hgcd
    let x : K := algebraMap (quadOrder D) K (elem p.1 p.2)
    have hx : x ≠ 0 := by
      intro h0
      exact hξ (IsFractionRing.injective (quadOrder D) K (by simpa [x] using h0))
    let vx : (FractionalIdeal S K)ˣ :=
      { val := FractionalIdeal.spanSingleton S x
        inv := FractionalIdeal.spanSingleton S x⁻¹
        val_inv := by
          rw [FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hx,
            FractionalIdeal.spanSingleton_one]
        inv_val := by
          rw [FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hx,
            FractionalIdeal.spanSingleton_one] }
    have hvx_one : ClassGroup.mk K vx = 1 := by
      rw [ClassGroup.mk_eq_one_iff]
      refine ⟨x, Submodule.ext fun y => ?_⟩
      change y ∈ FractionalIdeal.spanSingleton S x ↔ y ∈ Submodule.span (quadOrder D) {x}
      simp only [FractionalIdeal.mem_spanSingleton, Submodule.mem_span_singleton, Algebra.smul_def]
    refine ⟨vx * u₀⁻¹, ?_, ?_⟩
    · change vx.val * u₀⁻¹.val = (idealOf p : FractionalIdeal S K)
      rw [hidealOf_coe]
    · rw [map_mul, map_inv, hvx_one, hu₀_mk, one_mul, inv_inv]
  have hidealOf_prim : ∀ {p : ℤ × ℤ}, Int.gcd p.1 p.2 = 1 →
      IsPrimitiveIdeal D (idealOf p) := by
    intro p hgcd g hg hle
    have hmul : Ideal.span {elem p.1 p.2} ≤ Ideal.span {(g : quadOrder D)} * I₀ := by
      rw [← hidealOf_mul p]
      exact Ideal.mul_mono_left hle
    let M : Ideal (quadOrder D) :=
      { carrier := {z : quadOrder D | ∃ y ∈ I₀, z = (g : quadOrder D) * y}
        add_mem' := by
          rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
          exact ⟨y₁ + y₂, I₀.add_mem hy₁ hy₂, (mul_add _ _ _).symm⟩
        zero_mem' := ⟨0, I₀.zero_mem, (mul_zero _).symm⟩
        smul_mem' := by
          rintro r _ ⟨y, hy, rfl⟩
          exact ⟨r * y, I₀.mul_mem_left r hy, by ring⟩ }
    have hM : Ideal.span {(g : quadOrder D)} * I₀ ≤ M := by
      refine Ideal.mul_le.mpr ?_
      intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨r * b, I₀.mul_mem_left r hb, by ring⟩
    obtain ⟨y, hy, heq⟩ := hM (hmul (Ideal.subset_span (Set.mem_singleton _)))
    obtain ⟨m', n', rfl⟩ := hmem_elem hy
    have heq' : elem p.1 p.2 = elem ((g : ℤ) * m') ((g : ℤ) * n') := by
      rw [helem_mul]
      simpa using heq
    obtain ⟨hm, hn⟩ := helem_inj heq'
    have hgdvd : g ∣ Int.gcd p.1 p.2 := by
      have h1 : (g : ℤ) ∣ p.1 := ⟨m', hm⟩
      have h2 : (g : ℤ) ∣ p.2 := ⟨n', hn⟩
      exact Nat.dvd_gcd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2)
    rw [hgcd] at hgdvd
    have := Nat.le_of_dvd zero_lt_one hgdvd
    omega
  -- Define Ppos and obtain the bijection / map
  let Ppos : Set (ℤ × ℤ) :=
    {p | Int.gcd p.1 p.2 = 1 ∧ (0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2))}
  let A := {I : Ideal (quadOrder D) //
    RepresentsPicClass D I c ∧ IsPrimitiveIdeal D I ∧ Nat.Coprime (idealNorm D I) f}
  have hidealOf_inj_pos : ∀ {p₁ p₂ : Ppos}, idealOf p₁.1 = idealOf p₂.1 → p₁ = p₂ := by
    intro p₁ p₂ h
    have hspan : Ideal.span {elem p₁.1.1 p₁.1.2} = Ideal.span {elem p₂.1.1 p₂.1.2} := by
      rw [← hidealOf_mul p₁.1, ← hidealOf_mul p₂.1, h]
    have hne : elem p₁.1.1 p₁.1.2 ≠ 0 := helem_ne_zero p₁.2.1
    rcases span_singleton_eq_iff_eq_or_neg D f D₀ hD hD4 hDf hD₀ hf1 hne hspan with heq | heq
    · obtain ⟨hm, hn⟩ := helem_inj heq
      exact Subtype.ext (Prod.ext hm hn)
    · rw [← helem_neg] at heq
      obtain ⟨hm, hn⟩ := helem_inj heq
      have h1 := p₁.2.2
      have h2 := p₂.2.2
      omega
  have hexists_pos : ∀ {I : Ideal (quadOrder D)},
      RepresentsPicClass D I c → IsPrimitiveIdeal D I →
      ∃ p : Ppos, idealOf p.1 = I := by
    intro I hrep hprimI
    obtain ⟨u, hu_val, hu_mk⟩ := hrep
    have hmk_one : ClassGroup.mk K (u * u₀) = 1 := by
      rw [map_mul, hu_mk, hu₀_mk, mul_inv_cancel]
    obtain ⟨x, hx_eq⟩ := (ClassGroup.mk_eq_one_iff).mp hmk_one
    have hx_val : (u * u₀).val = FractionalIdeal.spanSingleton S x := by
      ext y
      change y ∈ ((u * u₀).val : Submodule (quadOrder D) K) ↔ y ∈ FractionalIdeal.spanSingleton S x
      rw [hx_eq]
      simp only [FractionalIdeal.mem_spanSingleton, Submodule.mem_span_singleton, Algebra.smul_def]
    have hcoe_eq : ((I * I₀ : Ideal (quadOrder D)) : FractionalIdeal S K) =
        FractionalIdeal.spanSingleton S x := by
      rw [FractionalIdeal.coeIdeal_mul, ← hu_val, ← hu₀_val]
      exact hx_val
    have hx_mem : x ∈ ((I * I₀ : Ideal (quadOrder D)) : FractionalIdeal S K) := by
      rw [hcoe_eq]
      exact FractionalIdeal.mem_spanSingleton_self S x
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := mem_coeIdeal_aux.mp hx_mem
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      have hx0 : x = 0 := by rw [← hξ_eq, h0, map_zero]
      have hbot : (u * u₀).val = 0 := by
        rw [hx_val, hx0, FractionalIdeal.spanSingleton_zero]
      have h1 : (1 : FractionalIdeal S K) = 0 := by
        calc
          (1 : FractionalIdeal S K) = ((u * u₀) * (u * u₀)⁻¹).val := by
            rw [mul_inv_cancel]; rfl
          _ = (u * u₀).val * (u * u₀)⁻¹.val := rfl
          _ = 0 := by rw [hbot, zero_mul]
      have h10 : (1 : K) ∈ FractionalIdeal.spanSingleton S (0 : K) := by
        rw [FractionalIdeal.spanSingleton_zero, ← h1, ← FractionalIdeal.spanSingleton_one]
        exact FractionalIdeal.mem_spanSingleton_self S 1
      rw [FractionalIdeal.mem_spanSingleton] at h10
      obtain ⟨r, hr⟩ := h10
      simp at hr
    have hmul_eq : I * I₀ = Ideal.span {ξ} := by
      apply FractionalIdeal.coeIdeal_injective (K := K)
      dsimp only
      rw [hcoe_eq, ← hξ_eq, FractionalIdeal.coeIdeal_span_singleton]
    have hξ_I0 : ξ ∈ I₀ :=
      (Ideal.mul_le.mpr fun a _ b hb => I₀.mul_mem_left a hb) hξ_mem
    obtain ⟨m, n, rfl⟩ := hmem_elem hξ_I0
    have hgcd : Int.gcd m n = 1 := by
      set g := Int.gcd m n
      have hg_pos : 0 < g := by
        by_contra h
        have hg0 : g = 0 := by omega
        have hm0 : m = 0 := (Int.gcd_eq_zero_iff.mp hg0).1
        have hn0 : n = 0 := (Int.gcd_eq_zero_iff.mp hg0).2
        exact hξ_ne (by rw [hm0, hn0, helem_zero])
      by_contra hne1
      have hg1 : 1 < g := by omega
      obtain ⟨m', hm'⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left m.natAbs n.natAbs)
      obtain ⟨n', hn'⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right m.natAbs n.natAbs)
      have hfactor : elem m n = (g : quadOrder D) * elem m' n' := by
        have hm'' : m = (g : ℤ) * m' := hm'
        have hn'' : n = (g : ℤ) * n' := hn'
        conv_lhs => rw [hm'', hn'']
        rw [helem_mul]
        simp
      have hle_mul : I * I₀ ≤ Ideal.span {(g : quadOrder D)} * I₀ := by
        rw [hmul_eq, Ideal.span_singleton_le_iff_mem, hfactor]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) (helem_mem m' n')
      have hle_g : I ≤ Ideal.span {(g : quadOrder D)} := by
        rw [← FractionalIdeal.coeIdeal_le_coeIdeal (K := K)]
        have h1 : (I : FractionalIdeal S K) * u₀.val ≤
            (Ideal.span {(g : quadOrder D)} : FractionalIdeal S K) * u₀.val := by
          rw [hu₀_val, ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul,
            FractionalIdeal.coeIdeal_le_coeIdeal]
          exact hle_mul
        calc
          (I : FractionalIdeal S K) = (I : FractionalIdeal S K) * (u₀ * u₀⁻¹).val := by
            rw [mul_inv_cancel]; exact (mul_one _).symm
          _ = ((I : FractionalIdeal S K) * u₀.val) * u₀⁻¹.val := by
            rw [Units.val_mul, ← mul_assoc]
          _ ≤ ((Ideal.span {(g : quadOrder D)} : FractionalIdeal S K) * u₀.val) * u₀⁻¹.val :=
            mul_le_mul_of_nonneg_right h1 bot_le
          _ = (Ideal.span {(g : quadOrder D)} : FractionalIdeal S K) * (u₀ * u₀⁻¹).val := by
            rw [Units.val_mul, mul_assoc]
          _ = (Ideal.span {(g : quadOrder D)} : FractionalIdeal S K) := by
            rw [mul_inv_cancel]; exact mul_one _
      exact hprimI g hg1 hle_g
    have hI_eq : idealOf (m, n) = I := by
      apply hcancel_I0
      rw [hidealOf_mul, hmul_eq]
    by_cases hpos : (m, n) ∈ Ppos
    · exact ⟨⟨(m, n), hpos⟩, hI_eq⟩
    · have hne : m ≠ 0 ∨ n ≠ 0 := by
        by_contra h
        push Not at h
        rw [h.1, h.2] at hgcd
        norm_num at hgcd
      have hpos' : ¬ (0 < m ∨ (m = 0 ∧ 0 < n)) := fun h => hpos ⟨hgcd, h⟩
      have hneg_pos : (-(m, n)) ∈ Ppos := by
        show Int.gcd (-m) (-n) = 1 ∧ (0 < -m ∨ (-m = 0 ∧ 0 < -n))
        refine ⟨by simpa [Int.gcd] using hgcd, ?_⟩
        omega
      refine ⟨⟨-(m, n), hneg_pos⟩, ?_⟩
      rw [hidealOf_neg, hI_eq]
  -- Norm identity for ideals coprime to f
  obtain ⟨ι, -, -, hcox_conj, -, -⟩ :=
    cox_ideal_ext_contr_bijection D D₀ f hD hD₀ hf1 hDf
  have hnorm_eq : ∀ {I : Ideal (quadOrder D)} {p : ℤ × ℤ},
      Int.gcd p.1 p.2 = 1 →
      Nat.Coprime (idealNorm D I) f →
      idealOf p = I →
      Real.sqrt (D : ℝ) / (2 * (idealNorm D I : ℝ)) =
        τ.im / ‖(p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)‖ ^ 2 := by
    intro I p hgcd hcop hIp
    have hmul : I * I₀ = Ideal.span {elem p.1 p.2} := by
      rw [← hIp, hidealOf_mul]
    have hξ_ne : elem p.1 p.2 ≠ 0 := helem_ne_zero hgcd
    have hI_ne : I ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.bot_mul] at hmul
      have h0 : elem p.1 p.2 ∈ (⊥ : Ideal (quadOrder D)) := by
        rw [hmul]
        exact Ideal.subset_span (Set.mem_singleton _)
      exact hξ_ne (Ideal.mem_bot.mp h0)
    have hI_conj : I * Ideal.map (orderConj D).toRingHom I =
        Ideal.span ({(idealNorm D I : quadOrder D)} : Set (quadOrder D)) :=
      (hcox_conj I ⟨hI_ne, hcop⟩).1
    have hspan_eq :
        Ideal.span ({elem p.1 p.2 * orderConj D (elem p.1 p.2)} : Set (quadOrder D)) =
        Ideal.span ({(idealNorm D I : quadOrder D) * (a₀ : quadOrder D)} : Set (quadOrder D)) := by
      calc
        Ideal.span ({elem p.1 p.2 * orderConj D (elem p.1 p.2)} : Set (quadOrder D))
            = Ideal.span {elem p.1 p.2} * Ideal.span {orderConj D (elem p.1 p.2)} :=
              (Ideal.span_singleton_mul_span_singleton _ _).symm
        _ = (I * I₀) * Ideal.map (orderConj D).toRingHom (I * I₀) := by
              rw [hmul, Ideal.map_span, Set.image_singleton]; rfl
        _ = (I * I₀) * (Ideal.map (orderConj D).toRingHom I *
              Ideal.map (orderConj D).toRingHom I₀) := by
              rw [Ideal.map_mul]
        _ = (I * Ideal.map (orderConj D).toRingHom I) *
              (I₀ * Ideal.map (orderConj D).toRingHom I₀) := by ring
        _ = Ideal.span {(idealNorm D I : quadOrder D)} * Ideal.span {(a₀ : quadOrder D)} := by
              rw [hI_conj, hI₀_conj]
        _ = Ideal.span {(idealNorm D I : quadOrder D) * (a₀ : quadOrder D)} :=
              Ideal.span_singleton_mul_span_singleton _ _
    set Q : ℤ := a₀ * (a₀ * p.2 ^ 2 - b₀ * p.2 * p.1 + c₀ * p.1 ^ 2)
    have hconj_ne : elem p.1 p.2 * orderConj D (elem p.1 p.2) ≠ 0 := by
      refine mul_ne_zero hξ_ne ?_
      intro h0
      exact hξ_ne ((orderConj D).map_eq_zero_iff.mp h0)
    have hQ_cast : elem p.1 p.2 * orderConj D (elem p.1 p.2) = (Q : quadOrder D) :=
      helem_conj p.1 p.2
    have hQ_ne : Q ≠ 0 := by
      intro h0
      apply hconj_ne
      rw [hQ_cast, h0, Int.cast_zero]
    have hQ_nonneg : (0 : ℝ) ≤ (Q : ℝ) := by
      rw [helem_norm p.1 p.2]
      positivity
    have hQ_pos : 0 < Q := by
      have : (0 : ℤ) ≤ Q := by exact_mod_cast hQ_nonneg
      omega
    have hNA_nonneg : (0 : ℤ) ≤ (idealNorm D I : ℤ) * a₀ := by positivity
    have hcases := span_singleton_eq_iff_eq_or_neg D f D₀ hD hD4 hDf hD₀ hf1 hconj_ne hspan_eq
    have hQ_eq : Q = (idealNorm D I : ℤ) * a₀ := by
      have hcast_eq : ((idealNorm D I : quadOrder D) * (a₀ : quadOrder D) : quadOrder D) =
          (((idealNorm D I : ℤ) * a₀ : ℤ) : quadOrder D) := by
        push_cast; rfl
      rw [hQ_cast, hcast_eq] at hcases
      rcases hcases with h | h
      · have hc : (Q : ℂ) = (((idealNorm D I : ℤ) * a₀ : ℤ) : ℂ) := by
          simpa using congrArg Subtype.val h
        exact Int.cast_injective hc
      · have hc : (Q : ℂ) = -(((idealNorm D I : ℤ) * a₀ : ℤ) : ℂ) := by
          simpa using congrArg Subtype.val h
        have hi : Q = -((idealNorm D I : ℤ) * a₀) := by
          exact_mod_cast hc
        linarith
    have ha₀_real_pos : (0 : ℝ) < (a₀ : ℝ) := Int.cast_pos.mpr ha₀
    have hnorm_real : (idealNorm D I : ℝ) =
        (a₀ : ℝ) * ‖(p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)‖ ^ 2 := by
      apply mul_right_cancel₀ ha₀_real_pos.ne'
      have hQr : ((idealNorm D I : ℝ) * (a₀ : ℝ)) = (Q : ℝ) := by
        exact_mod_cast hQ_eq.symm
      rw [hQr, helem_norm p.1 p.2]
      ring
    rw [hnorm_real, hτ_im]
    ring
  -- Assemble the injective map ιA : A → Ppos
  let ιA : A → Ppos := fun I => (hexists_pos I.2.1 I.2.2.1).choose
  have hιA_spec : ∀ I : A, idealOf (ιA I).1 = I.1 :=
    fun I => (hexists_pos I.2.1 I.2.2.1).choose_spec
  have hιA_inj : Function.Injective ιA := by
    intro I₁ I₂ h
    apply Subtype.ext
    rw [← hιA_spec I₁, ← hιA_spec I₂, h]
  let g : ℤ × ℤ → ℝ := fun p => psiT T (τ.im / ‖(p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)‖ ^ 2)
  let FA : A → ℝ := fun I => psiT T (Real.sqrt (D : ℝ) / (2 * (idealNorm D I.1 : ℝ)))
  have hFA_eq : ∀ I : A, FA I = g (ιA I).1 := by
    intro I
    show psiT T (Real.sqrt (D : ℝ) / (2 * (idealNorm D I.1 : ℝ))) =
      psiT T (τ.im / ‖((ιA I).1.1 : ℂ) * (τ : ℂ) + ((ιA I).1.2 : ℂ)‖ ^ 2)
    rw [hnorm_eq (ιA I).2.1 I.2.2.2 (hιA_spec I)]
  obtain ⟨hfin_pos, heis_eq⟩ := eisenstein_eq_tsum_posHalf T hT τ
  have hfin_A : (Function.support FA).Finite := by
    have hsub : Function.support FA ⊆ ιA ⁻¹' {p : Ppos | g p.1 ≠ 0} := by
      intro I hI
      rw [Function.mem_support, hFA_eq I] at hI
      exact hI
    exact (hfin_pos.preimage hιA_inj.injOn).subset hsub
  have hg_nonneg : ∀ p : Ppos, 0 ≤ g p.1 :=
    fun p => ((psi_integral_eq.2.2.2.2.2 T hT).1 _).1
  refine ⟨hfin_A, ?_, ?_⟩
  · change ∑' I : A, FA I ≤ eisenstein T τ
    rw [heis_eq]
    have hsum_A : ∑' I : A, FA I = ∑ I ∈ hfin_A.toFinset, FA I :=
      tsum_eq_sum fun I hI => by
        rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hI
        exact hI
    have hsum_P : ∑' p : Ppos, g p.1 = ∑ p ∈ hfin_pos.toFinset, g p.1 :=
      tsum_eq_sum fun p hp => by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hp
        exact hp
    rw [hsum_A, hsum_P]
    calc
      ∑ I ∈ hfin_A.toFinset, FA I = ∑ I ∈ hfin_A.toFinset, g (ιA I).1 :=
        Finset.sum_congr rfl fun I _ => hFA_eq I
      _ = ∑ p ∈ hfin_A.toFinset.image ιA, g p.1 :=
        (Finset.sum_image (f := fun p : Ppos => g p.1) fun _ _ _ _ h => hιA_inj h).symm
      _ ≤ ∑ p ∈ hfin_pos.toFinset, g p.1 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hg_nonneg p)
        intro p hp
        obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hp
        rw [Set.Finite.mem_toFinset, Function.mem_support, hFA_eq I] at hI
        exact hfin_pos.mem_toFinset.mpr hI
  · intro hf_eq
    change ∑' I : A, FA I = eisenstein T τ
    rw [heis_eq]
    have hιA_surj : Function.Surjective ιA := by
      intro p
      let I : A := ⟨idealOf p.1, hidealOf_rep p.2.1, hidealOf_prim p.2.1,
        by rw [hf_eq]; exact Nat.coprime_one_right _⟩
      refine ⟨I, ?_⟩
      apply hidealOf_inj_pos
      exact hιA_spec I
    let eA : A ≃ Ppos := Equiv.ofBijective ιA ⟨hιA_inj, hιA_surj⟩
    have hfun : FA = fun I : A => g (eA I).1 := funext hFA_eq
    rw [hfun]
    exact eA.tsum_eq (fun p : Ppos => g p.1)

theorem unfolding_single_le (D f D₀ : ℕ) (hD : IsNegDisc D) (hD4 : 4 < D)
    (hDf : D = f ^ 2 * D₀) (hD₀ : IsNegFundDisc D₀) (hf1 : 1 ≤ f) (hf_odd : Odd f)
    (c : picOrder D) (T : ℝ) (hT : 0 < T) :
    (Function.support (fun I : {I : Ideal (quadOrder D) //
        RepresentsPicClass D I c ∧ IsPrimitiveIdeal D I ∧ Nat.Coprime (idealNorm D I) f} =>
      psiT T (Real.sqrt (D : ℝ) / (2 * (idealNorm D I.1 : ℝ))))).Finite ∧
    (∑' I : {I : Ideal (quadOrder D) //
        RepresentsPicClass D I c ∧ IsPrimitiveIdeal D I ∧ Nat.Coprime (idealNorm D I) f},
      psiT T (Real.sqrt (D : ℝ) / (2 * (idealNorm D I.1 : ℝ)))) ≤
      eisenstein T (cmPoint D c) ∧
    (f = 1 →
      (∑' I : {I : Ideal (quadOrder D) //
          RepresentsPicClass D I c ∧ IsPrimitiveIdeal D I ∧ Nat.Coprime (idealNorm D I) f},
        psiT T (Real.sqrt (D : ℝ) / (2 * (idealNorm D I.1 : ℝ)))) =
        eisenstein T (cmPoint D c) ∧
      ∀ c' : ClassGroup (quadInt D),
        (Function.support (fun I : {I : Ideal (quadInt D) //
            RepresentsMaxClass D I c' ∧ IsPrimitiveMaxIdeal D I} =>
          psiT T (Real.sqrt (D : ℝ) / (2 * (maxIdealNorm D I.1 : ℝ))))).Finite ∧
        (∑' I : {I : Ideal (quadInt D) //
            RepresentsMaxClass D I c' ∧ IsPrimitiveMaxIdeal D I},
          psiT T (Real.sqrt (D : ℝ) / (2 * (maxIdealNorm D I.1 : ℝ)))) =
          eisenstein T (cmPointMax D c') ∧
        eisenstein T (cmPointMax D c'⁻¹) =
          eisenstein T
            ⟨-starRingEnd ℂ (cmPointMax D c' : ℂ), by simpa using (cmPointMax D c').im_pos⟩ ∧
        eisenstein T
            ⟨-starRingEnd ℂ (cmPointMax D c' : ℂ), by simpa using (cmPointMax D c').im_pos⟩ =
          eisenstein T (cmPointMax D c')) ∧
    eisenstein T (cmPoint D c⁻¹) =
      eisenstein T ⟨-starRingEnd ℂ (cmPoint D c : ℂ), by simpa using (cmPoint D c).im_pos⟩ ∧
    eisenstein T ⟨-starRingEnd ℂ (cmPoint D c : ℂ), by simpa using (cmPoint D c).im_pos⟩ =
      eisenstein T (cmPoint D c) := by
  have _ := hf_odd
  obtain ⟨hfin, hle, heq1⟩ := unfolding_pic_core D f D₀ hD hD4 hDf hD₀ hf1 c T hT
  obtain ⟨hrefl1, hrefl2⟩ := eisenstein_cmPoint_refl D hD c T hT
  refine ⟨hfin, hle, ?_, hrefl1, hrefl2⟩
  intro hf
  refine ⟨heq1 hf, ?_⟩
  have hDD₀ : D = D₀ := by simpa [hf] using hDf
  have hDfund : IsNegFundDisc D := hDD₀ ▸ hD₀
  have hfund_part := (reducedForm_unique D hD).2.2 hDfund
  obtain ⟨e, φ, he, hφ⟩ := hfund_part.1
  have hcompat := (hfund_part.2.1 e φ he (fun I c₀ h => (hφ I c₀).mp h)).2
  have hmap_symm : ∀ J : Ideal (quadInt D),
      Ideal.map e.toRingHom (Ideal.map e.symm.toRingHom J) = J := by
    intro J
    rw [Ideal.map_map]
    have : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ := by
      ext x; simp
    rw [this, Ideal.map_id]
  have hsymm_map : ∀ I : Ideal (quadOrder D),
      Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom I) = I := by
    intro I
    rw [Ideal.map_map]
    have : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := by
      ext x; simp
    rw [this, Ideal.map_id]
  have hprim_iff : ∀ I : Ideal (quadOrder D),
      IsPrimitiveIdeal D I ↔ IsPrimitiveMaxIdeal D (Ideal.map e.toRingHom I) := by
    intro I
    constructor
    · intro hI m hm hle
      apply hI m hm
      have h1 := Ideal.map_mono (f := e.symm.toRingHom) hle
      rw [hsymm_map, Ideal.map_span, Set.image_singleton] at h1
      simpa using h1
    · intro hI m hm hle
      apply hI m hm
      have h1 := Ideal.map_mono (f := e.toRingHom) hle
      rw [Ideal.map_span, Set.image_singleton] at h1
      simpa using h1
  have hnorm_map : ∀ I : Ideal (quadOrder D),
      maxIdealNorm D (Ideal.map e.toRingHom I) = idealNorm D I := by
    intro I
    exact (Nat.card_congr (Ideal.quotientEquiv I (Ideal.map e.toRingHom I) e rfl).toEquiv).symm
  intro c'
  let c₀ : picOrder D := φ.symm c'
  have hφc₀ : φ c₀ = c' := φ.apply_symm_apply c'
  have hcm : cmPointMax D c' = cmPoint D c₀ := by
    rw [← hφc₀]
    exact (hcompat c₀).1
  have hcm_inv : cmPointMax D c'⁻¹ = cmPoint D c₀⁻¹ := by
    rw [← hφc₀, ← map_inv φ c₀]
    exact (hcompat c₀⁻¹).1
  obtain ⟨hfin₀, -, heq₀⟩ := unfolding_pic_core D f D₀ hD hD4 hDf hD₀ hf1 c₀ T hT
  have heq₀' := heq₀ hf
  let eIdeal :
      {I : Ideal (quadOrder D) //
        RepresentsPicClass D I c₀ ∧ IsPrimitiveIdeal D I ∧ Nat.Coprime (idealNorm D I) f} ≃
      {J : Ideal (quadInt D) // RepresentsMaxClass D J c' ∧ IsPrimitiveMaxIdeal D J} :=
    { toFun := fun I =>
        ⟨Ideal.map e.toRingHom I.1,
          hφc₀ ▸ (hφ I.1 c₀).mp I.2.1,
          (hprim_iff I.1).mp I.2.2.1⟩
      invFun := fun J =>
        ⟨Ideal.map e.symm.toRingHom J.1,
          (hφ _ c₀).mpr (by rw [hmap_symm, hφc₀]; exact J.2.1),
          (hprim_iff _).mpr (by rw [hmap_symm]; exact J.2.2),
          by rw [hf]; exact Nat.coprime_one_right _⟩
      left_inv := fun I => Subtype.ext (hsymm_map I.1)
      right_inv := fun J => Subtype.ext (hmap_symm J.1) }
  let f₀ : {I : Ideal (quadOrder D) //
      RepresentsPicClass D I c₀ ∧ IsPrimitiveIdeal D I ∧ Nat.Coprime (idealNorm D I) f} → ℝ :=
    fun I => psiT T (Real.sqrt (D : ℝ) / (2 * (idealNorm D I.1 : ℝ)))
  let f₁ : {J : Ideal (quadInt D) // RepresentsMaxClass D J c' ∧ IsPrimitiveMaxIdeal D J} → ℝ :=
    fun J => psiT T (Real.sqrt (D : ℝ) / (2 * (maxIdealNorm D J.1 : ℝ)))
  have hf_comp : ∀ I, f₁ (eIdeal I) = f₀ I := by
    intro I
    show psiT T (Real.sqrt (D : ℝ) / (2 * (maxIdealNorm D (Ideal.map e.toRingHom I.1) : ℝ))) =
      psiT T (Real.sqrt (D : ℝ) / (2 * (idealNorm D I.1 : ℝ)))
    rw [hnorm_map]
  obtain ⟨hrefl1₀, hrefl2₀⟩ := eisenstein_cmPoint_refl D hD c₀ T hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsup : Function.support f₁ = eIdeal '' Function.support f₀ := by
      ext J
      constructor
      · intro hJ
        refine ⟨eIdeal.symm J, ?_, eIdeal.apply_symm_apply J⟩
        rw [Function.mem_support, ← hf_comp, eIdeal.apply_symm_apply]
        exact hJ
      · rintro ⟨I, hI, rfl⟩
        rw [Function.mem_support, hf_comp]
        exact hI
    rw [hsup]
    exact hfin₀.image eIdeal
  · rw [hcm, ← heq₀']
    calc
      ∑' J, f₁ J = ∑' I, f₁ (eIdeal I) := (eIdeal.tsum_eq f₁).symm
      _ = ∑' I, f₀ I := by congr 1; ext I; exact hf_comp I
  · rw [hcm_inv]
    simpa [hcm] using hrefl1₀
  · simpa [hcm] using hrefl2₀

end Cl3DhN2Lattice
end
