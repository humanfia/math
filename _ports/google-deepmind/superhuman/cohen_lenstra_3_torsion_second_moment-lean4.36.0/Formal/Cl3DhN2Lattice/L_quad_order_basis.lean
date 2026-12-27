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
import Formal.Cl3DhN2Lattice.L_disc_factor
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem quadOrder_mem_iff (D f D₀ : ℕ) (hD : IsNegDisc D) (hD₀ : IsNegFundDisc D₀)
    (hf : 1 ≤ f) (hfac : D = f ^ 2 * D₀) :
    ((quadOrder D : Set ℂ) =
        {z : ℂ | ∃ x y : ℤ,
          z = (x : ℂ) + (y : ℂ) * (((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2)} ∧
      (quadOrder D : Set ℂ) =
        {z : ℂ | ∃ (m : ℤ) (α : quadInt D₀),
          z = (m : ℂ) + (f : ℂ) *
            ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ)} ∧
      (∃ b : Module.Basis (Fin 2) ℤ (quadOrder D),
        (b 0 : ℂ) = 1 ∧ (b 1 : ℂ) = ((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) ∧
      (quadOrder D : Set ℂ) ⊆
        {z : ℂ | ∃ α : quadInt D₀,
          z = ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ)}) ∧
    (∀ a b : ℤ,
      ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∈ quadOrder D ↔
        a ≡ b * (D : ℤ) [ZMOD 2]) ∧
    (∀ p : ℕ, p.Prime → ∀ a b : ℤ,
      ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∈ quadOrder D →
        ((∃ η ∈ quadOrder D,
            ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 = (p : ℂ) * η) ↔
          (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ a / (p : ℤ) ≡ (b / (p : ℤ)) * (D : ℤ) [ZMOD 2]) ∧
        (Odd p → (p : ℤ) ∣ a → (p : ℤ) ∣ b →
          a / (p : ℤ) ≡ (b / (p : ℤ)) * (D : ℤ) [ZMOD 2])) ∧
    (4 < D → ∀ u : (quadOrder D)ˣ, u = 1 ∨ u = -1) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ f → ∀ ξ ∈ quadOrder D,
      (∃ η ∈ quadOrder D, ξ = (p : ℂ) * η) ↔
        (∃ α : quadInt D₀,
          ξ = (p : ℂ) * ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ))) := by
  let ω : ℂ := ((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2
  have hω_mem : ω ∈ quadOrder D := Subring.subset_closure (Set.mem_singleton _)
  have h4dvd : 4 ∣ D * (D + 1) := by
    rcases hD.2 with h4 | h4
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h4) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
  let k : ℕ := D * (D + 1) / 4
  have hk : 4 * k = D * (D + 1) := Nat.mul_div_cancel' h4dvd
  have hkC : (4 : ℂ) * (k : ℂ) = (D : ℂ) * ((D : ℂ) + 1) := by exact_mod_cast hk
  have hsq : (Complex.I * (Real.sqrt D : ℂ)) ^ 2 = -(D : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D),
      Complex.ofReal_natCast, neg_one_mul]
  have hω_sq : ω ^ 2 = (D : ℂ) * ω - (k : ℂ) := by
    dsimp only [ω]
    linear_combination hsq / 4 + hkC / 4
  -- Part (1a): 𝒪_{-D} = ℤ + ℤ ω
  let S : Subring ℂ :=
    { carrier := {z : ℂ | ∃ x y : ℤ, z = (x : ℂ) + (y : ℂ) * ω}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        exact ⟨x₁ + x₂, y₁ + y₂, by push_cast; ring⟩
      neg_mem' := by
        rintro _ ⟨x, y, rfl⟩
        exact ⟨-x, -y, by push_cast; ring⟩
      mul_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        refine ⟨x₁ * x₂ - y₁ * y₂ * (k : ℤ), x₁ * y₂ + y₁ * x₂ + y₁ * y₂ * (D : ℤ), ?_⟩
        push_cast
        linear_combination (y₁ : ℂ) * (y₂ : ℂ) * hω_sq }
  have hS_eq : quadOrder D = S := by
    apply le_antisymm
    · rw [quadOrder, Subring.closure_le, Set.singleton_subset_iff]
      exact ⟨0, 1, by simp [ω]⟩
    · rintro _ ⟨x, y, rfl⟩
      exact add_mem (intCast_mem (quadOrder D) x)
        (mul_mem (intCast_mem (quadOrder D) y) hω_mem)
  have h1a : (quadOrder D : Set ℂ) =
      {z : ℂ | ∃ x y : ℤ, z = (x : ℂ) + (y : ℂ) * ω} :=
    congr_arg SetLike.coe hS_eq
  have hmem : ∀ z : ℂ, z ∈ quadOrder D ↔ ∃ x y : ℤ, z = (x : ℂ) + (y : ℂ) * ω :=
    fun z => Set.ext_iff.mp h1a z
  -- Uniqueness of coordinates in {1, i√D} and {1, ω}
  have hsqrt_pos : (0 : ℝ) < Real.sqrt D := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD.1)
  have huniq_sqrt : ∀ a₁ b₁ a₂ b₂ : ℤ,
      (a₁ : ℂ) + (b₁ : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
        (a₂ : ℂ) + (b₂ : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) →
      a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h
    have hre := congr_arg Complex.re h
    have him := congr_arg Complex.im h
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_im, zero_mul, mul_zero,
      sub_zero, add_zero] at hre
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, zero_mul, one_mul, mul_zero,
      add_zero, zero_add] at him
    refine ⟨by exact_mod_cast hre, ?_⟩
    have hbR : (b₁ : ℝ) = (b₂ : ℝ) := mul_right_cancel₀ hsqrt_pos.ne' him
    exact_mod_cast hbR
  have huniq_ω : ∀ x₁ y₁ x₂ y₂ : ℤ,
      (x₁ : ℂ) + (y₁ : ℂ) * ω = (x₂ : ℂ) + (y₂ : ℂ) * ω → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ h
    have h2eq : ((2 * x₁ + y₁ * (D : ℤ) : ℤ) : ℂ) + (y₁ : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
        ((2 * x₂ + y₂ * (D : ℤ) : ℤ) : ℂ) + (y₂ : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) := by
      push_cast
      dsimp only [ω] at h
      linear_combination 2 * h
    obtain ⟨hx, hy⟩ := huniq_sqrt _ _ _ _ h2eq
    exact ⟨by subst hy; omega, hy⟩
  -- Part (1b): 𝒪_{-D} = ℤ + f 𝒪_{K_{-D₀}}
  obtain ⟨⟨e, he⟩, hmem₀⟩ := quadField_ringOfIntegers_eq.2.1 D₀ hD₀
  have hmax_iff : ∀ z : ℂ,
      (∃ α : quadInt D₀,
        z = ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ)) ↔
        z ∈ quadOrder D₀ := by
    intro z
    constructor
    · rintro ⟨α, rfl⟩
      rw [← e.apply_symm_apply α, he]
      exact (e.symm α).2
    · intro hz
      exact ⟨e ⟨z, hz⟩, (he ⟨z, hz⟩).symm⟩
  let ω₀ : ℂ := ((D₀ : ℂ) + Complex.I * (Real.sqrt D₀ : ℂ)) / 2
  obtain ⟨q, hq⟩ := Nat.even_mul_pred_self f
  have hq_nat : f ^ 2 = f + 2 * q := by
    cases f with
    | zero => omega
    | succ n =>
      simp only [Nat.add_sub_cancel] at hq
      nlinarith only [hq]
  have hqC : (f : ℂ) ^ 2 = (f : ℂ) + 2 * (q : ℂ) := by exact_mod_cast hq_nat
  have hDC : (D : ℂ) = (f : ℂ) ^ 2 * (D₀ : ℂ) := by exact_mod_cast hfac
  have hsqrt_fac : Real.sqrt D = (f : ℝ) * Real.sqrt D₀ := by
    rw [hfac, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _)]
  have hsqrt_facC : (Real.sqrt D : ℂ) = (f : ℂ) * (Real.sqrt D₀ : ℂ) := by
    exact_mod_cast hsqrt_fac
  let c₀ : ℤ := (q : ℤ) * (D₀ : ℤ)
  have hω_rel : ω = (c₀ : ℂ) + (f : ℂ) * ω₀ := by
    dsimp only [ω, ω₀, c₀]
    rw [hDC, hqC, hsqrt_facC]
    push_cast
    ring
  have h1b : (quadOrder D : Set ℂ) =
      {z : ℂ | ∃ (m : ℤ) (α : quadInt D₀),
        z = (m : ℂ) + (f : ℂ) *
          ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ)} := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, y, rfl⟩ := (hmem z).mp hz
      have hy_mem : (y : ℂ) * ω₀ ∈ quadOrder D₀ :=
        (hmem₀ _).mpr ⟨0, y, by simp [ω₀]⟩
      obtain ⟨α, hα⟩ := (hmax_iff _).mpr hy_mem
      refine ⟨x + y * c₀, α, ?_⟩
      rw [← hα, hω_rel]
      push_cast
      ring
    · rintro ⟨m, α, rfl⟩
      have hα_mem : ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ) ∈
          quadOrder D₀ := (hmax_iff _).mp ⟨α, rfl⟩
      obtain ⟨a, b, hab⟩ := (hmem₀ _).mp hα_mem
      apply (hmem _).mpr
      refine ⟨m + (f : ℤ) * a - b * c₀, b, ?_⟩
      rw [hab, hω_rel]
      dsimp only [ω₀]
      push_cast
      ring
  -- Part (1c): ℤ-basis {1, ω}
  have h1c : ∃ b : Module.Basis (Fin 2) ℤ (quadOrder D),
      (b 0 : ℂ) = 1 ∧ (b 1 : ℂ) = ω := by
    let v : Fin 2 → quadOrder D := fun i => if i = 0 then 1 else ⟨ω, hω_mem⟩
    have hli : LinearIndependent ℤ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hgC : (g 0 : ℂ) + (g 1 : ℂ) * ω = ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * ω := by
        have hval := congr_arg Subtype.val hg
        simp [v, Fin.sum_univ_two, zsmul_eq_mul] at hval
        simpa using hval
      obtain ⟨h0, h1⟩ := huniq_ω (g 0) (g 1) 0 0 hgC
      intro i
      fin_cases i
      · exact h0
      · exact h1
    have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
      intro w _
      obtain ⟨x, y, hxy⟩ := (hmem (w : ℂ)).mp w.2
      have hweq : w = x • v 0 + y • v 1 := by
        apply Subtype.ext
        simp [v, zsmul_eq_mul, hxy]
      rw [hweq]
      exact add_mem (Submodule.smul_mem _ x (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ y (Submodule.subset_span ⟨1, rfl⟩))
    refine ⟨Module.Basis.mk hli hsp, ?_, ?_⟩
    · simp [Module.Basis.mk_apply, v]
    · simp [Module.Basis.mk_apply, v]
  -- Part (1d): 𝒪_{-D} ⊆ 𝒪_{K_{-D₀}}
  have h1d : (quadOrder D : Set ℂ) ⊆
      {z : ℂ | ∃ α : quadInt D₀,
        z = ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ)} := by
    intro z hz
    rw [h1b] at hz
    obtain ⟨m, α, rfl⟩ := hz
    apply (hmax_iff _).mpr
    exact add_mem (intCast_mem (quadOrder D₀) m)
      (mul_mem (natCast_mem (quadOrder D₀) f) ((hmax_iff _).mp ⟨α, rfl⟩))
  -- Part (2): (a + b i√D)/2 ∈ 𝒪_{-D} ↔ a ≡ b D [ZMOD 2]
  have h2 : ∀ a b : ℤ,
      ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∈ quadOrder D ↔
        a ≡ b * (D : ℤ) [ZMOD 2] := by
    intro a b
    constructor
    · intro h
      obtain ⟨x, y, hxy⟩ := (hmem _).mp h
      have heq : (a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
          ((2 * x + y * (D : ℤ) : ℤ) : ℂ) + (y : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) := by
        push_cast
        dsimp only [ω] at hxy
        linear_combination 2 * hxy
      obtain ⟨ha, hb⟩ := huniq_sqrt _ _ _ _ heq
      rw [Int.modEq_iff_dvd]
      exact ⟨-x, by rw [ha, hb]; ring⟩
    · intro hmod
      obtain ⟨x, hx⟩ := Int.modEq_iff_dvd.mp hmod
      apply (hmem _).mpr
      refine ⟨-x, b, ?_⟩
      have ha : (a : ℂ) = (b : ℂ) * (D : ℂ) - 2 * (x : ℂ) := by
        have haZ : a = b * (D : ℤ) - 2 * x := by linarith only [hx]
        exact_mod_cast haZ
      dsimp only [ω]
      rw [ha]
      push_cast
      ring
  -- Part (3): p-divisibility criterion in 𝒪_{-D}
  have h3 : ∀ p : ℕ, p.Prime → ∀ a b : ℤ,
      ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∈ quadOrder D →
        ((∃ η ∈ quadOrder D,
            ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 = (p : ℂ) * η) ↔
          (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ a / (p : ℤ) ≡ (b / (p : ℤ)) * (D : ℤ) [ZMOD 2]) ∧
        (Odd p → (p : ℤ) ∣ a → (p : ℤ) ∣ b →
          a / (p : ℤ) ≡ (b / (p : ℤ)) * (D : ℤ) [ZMOD 2]) := by
    intro p hp a b hξ
    have hpZ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    constructor
    · constructor
      · rintro ⟨η, hη, hηeq⟩
        obtain ⟨x, y, rfl⟩ := (hmem η).mp hη
        have heq : (a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
            (((p : ℤ) * (2 * x + y * (D : ℤ)) : ℤ) : ℂ) +
              (((p : ℤ) * y : ℤ) : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) := by
          push_cast
          dsimp only [ω] at hηeq
          linear_combination 2 * hηeq
        obtain ⟨ha, hb⟩ := huniq_sqrt _ _ _ _ heq
        refine ⟨⟨2 * x + y * (D : ℤ), ha⟩, ⟨y, hb⟩, ?_⟩
        rw [ha, hb, Int.mul_ediv_cancel_left _ hpZ, Int.mul_ediv_cancel_left _ hpZ,
          Int.modEq_iff_dvd]
        exact ⟨-x, by ring⟩
      · rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩, hmod⟩
        rw [ha', hb', Int.mul_ediv_cancel_left _ hpZ, Int.mul_ediv_cancel_left _ hpZ] at hmod
        refine ⟨((a' : ℂ) + (b' : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2,
          (h2 a' b').mpr hmod, ?_⟩
        rw [ha', hb']
        push_cast
        ring
    · intro hodd hpa hpb
      have hmod : a ≡ b * (D : ℤ) [ZMOD 2] := (h2 a b).mp hξ
      obtain ⟨a', ha'⟩ := hpa
      obtain ⟨b', hb'⟩ := hpb
      rw [ha', hb', Int.mul_ediv_cancel_left _ hpZ, Int.mul_ediv_cancel_left _ hpZ]
      obtain ⟨r, hr⟩ := hodd
      obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp hmod
      rw [Int.modEq_iff_dvd]
      have hp_eq : (p : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hr
      rw [ha', hb', hp_eq] at hs
      exact ⟨s - (r : ℤ) * (b' * (D : ℤ) - a'), by linear_combination hs⟩
  -- Part (4): Units of 𝒪_{-D} for D > 4
  have h4 : 4 < D → ∀ u : (quadOrder D)ˣ, u = 1 ∨ u = -1 := by
    intro hD4 u
    have hconj_ω : starRingEnd ℂ ω = (D : ℂ) - ω := by
      dsimp only [ω]
      rw [map_div₀, map_add, map_natCast, map_mul, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal]
      ring
    have hnorm : ∀ x y : ℤ,
        ((x : ℂ) + (y : ℂ) * ω) * starRingEnd ℂ ((x : ℂ) + (y : ℂ) * ω) =
          ((x ^ 2 + x * y * (D : ℤ) + y ^ 2 * (k : ℤ) : ℤ) : ℂ) := by
      intro x y
      rw [map_add, map_mul, map_intCast, map_intCast, hconj_ω]
      push_cast
      linear_combination -((y : ℂ) ^ 2) * hω_sq
    obtain ⟨x, y, hx⟩ := (hmem ((u : quadOrder D) : ℂ)).mp (u : quadOrder D).2
    obtain ⟨x', y', hx'⟩ := (hmem ((↑u⁻¹ : quadOrder D) : ℂ)).mp (↑u⁻¹ : quadOrder D).2
    have huv : ((u : quadOrder D) : ℂ) * ((↑u⁻¹ : quadOrder D) : ℂ) = 1 := by
      have h := congr_arg (quadOrder D).subtype (Units.mul_inv u)
      rwa [map_mul, map_one] at h
    set Nu : ℤ := x ^ 2 + x * y * (D : ℤ) + y ^ 2 * (k : ℤ)
    set Nv : ℤ := x' ^ 2 + x' * y' * (D : ℤ) + y' ^ 2 * (k : ℤ)
    have hmulC : ((Nu * Nv : ℤ) : ℂ) = 1 := by
      push_cast
      rw [← hnorm x y, ← hnorm x' y', ← hx, ← hx']
      calc
        _ = (((u : quadOrder D) : ℂ) * ((↑u⁻¹ : quadOrder D) : ℂ)) *
              starRingEnd ℂ (((u : quadOrder D) : ℂ) * ((↑u⁻¹ : quadOrder D) : ℂ)) := by
          rw [map_mul]; ring
        _ = 1 := by rw [huv, map_one, mul_one]
    have hmul : Nu * Nv = 1 := by exact_mod_cast hmulC
    have hkZ : 4 * (k : ℤ) = (D : ℤ) * ((D : ℤ) + 1) := by exact_mod_cast hk
    have h4Nu : 4 * Nu = (2 * x + y * (D : ℤ)) ^ 2 + (D : ℤ) * y ^ 2 := by
      dsimp only [Nu]
      linear_combination y ^ 2 * hkZ
    have hD4Z : (4 : ℤ) < (D : ℤ) := by exact_mod_cast hD4
    have hNu_nonneg : 0 ≤ Nu := by
      have hsq1 : 0 ≤ (2 * x + y * (D : ℤ)) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (D : ℤ) * y ^ 2 := mul_nonneg (by omega) (sq_nonneg y)
      omega
    have hNu_one : Nu = 1 := by
      have hNu0 : Nu ≠ 0 := fun h => by rw [h, zero_mul] at hmul; omega
      have hNv_pos : 0 < Nv := by
        by_contra h
        have hle : Nu * Nv ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hNu_nonneg (by omega)
        omega
      by_contra hne
      have hNu2 : 2 ≤ Nu := by omega
      have hNv1 : 1 ≤ Nv := by omega
      have hle : 2 * 1 ≤ Nu * Nv := mul_le_mul hNu2 hNv1 zero_le_one hNu_nonneg
      omega
    have h4eq : (2 * x + y * (D : ℤ)) ^ 2 + (D : ℤ) * y ^ 2 = 4 := by omega
    have hy0 : y = 0 := by
      by_contra hy
      have hy1 : 1 ≤ y ^ 2 := by rcases lt_or_gt_of_ne hy with h | h <;> nlinarith only [h]
      have hDle : (D : ℤ) ≤ (D : ℤ) * y ^ 2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hy1 (show (0 : ℤ) ≤ D by omega)
      have hsq1 : 0 ≤ (2 * x + y * (D : ℤ)) ^ 2 := sq_nonneg _
      omega
    rw [hy0] at h4eq
    have h4x : 4 * x ^ 2 = 4 := by linear_combination h4eq
    have hxsq : x ^ 2 = 1 := by omega
    rcases sq_eq_one_iff.mp hxsq with rfl | rfl
    · left
      apply Units.ext
      apply Subtype.ext
      simp [hx, hy0]
    · right
      apply Units.ext
      apply Subtype.ext
      simp [hx, hy0]
  -- Part (5): p-divisibility equivalence for primes p ∤ f
  have h5 : ∀ p : ℕ, p.Prime → ¬ p ∣ f → ∀ ξ ∈ quadOrder D,
      (∃ η ∈ quadOrder D, ξ = (p : ℂ) * η) ↔
        (∃ α : quadInt D₀,
          ξ = (p : ℂ) * ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ)) := by
    intro p hp hpf ξ hξ
    constructor
    · rintro ⟨η, hη, rfl⟩
      obtain ⟨α, hα⟩ := h1d hη
      exact ⟨α, by rw [hα]⟩
    · rintro ⟨α, hα⟩
      set w : ℂ := ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ)
      have hcop : Nat.Coprime p f := hp.coprime_iff_not_dvd.mpr hpf
      have hbezZ : (p : ℤ) * Nat.gcdA p f + (f : ℤ) * Nat.gcdB p f = 1 := by
        have h := Nat.gcd_eq_gcd_ab p f
        rw [hcop.gcd_eq_one, Nat.cast_one] at h
        exact h.symm
      have hbezC : (p : ℂ) * (Nat.gcdA p f : ℂ) + (f : ℂ) * (Nat.gcdB p f : ℂ) = 1 := by
        exact_mod_cast hbezZ
      have hfw : (f : ℂ) * w ∈ quadOrder D := by
        change (f : ℂ) * w ∈ (quadOrder D : Set ℂ)
        rw [h1b]
        exact ⟨0, α, by simp [w]⟩
      have hw_eq : w = (Nat.gcdA p f : ℂ) * ξ + (Nat.gcdB p f : ℂ) * ((f : ℂ) * w) := by
        rw [hα]
        linear_combination -w * hbezC
      have hw_mem : w ∈ quadOrder D := by
        rw [hw_eq]
        exact add_mem (mul_mem (intCast_mem (quadOrder D) _) hξ)
          (mul_mem (intCast_mem (quadOrder D) _) hfw)
      exact ⟨w, hw_mem, hα⟩
  exact ⟨⟨h1a, h1b, h1c, h1d⟩, h2, h3, h4, h5⟩

end Cl3DhN2Lattice
end
