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
import Formal.Cl3DhN2Lattice.L_quad_order_basis
import Formal.Cl3DhN2Lattice.L_norm_eq_index
import Formal.Cl3DhN2Lattice.L_strict_fd
import Formal.Cl3DhN2Lattice.L_reduced_form_ideal
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_psi

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma mem_quadOrder_iff (D : ℕ) (hD : IsNegDisc D) (z : ℂ) :
    z ∈ quadOrder D ↔
      ∃ x y : ℤ, z = (x : ℂ) + (y : ℂ) * (((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) := by
  let ω : ℂ := ((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2
  have hdiv : 4 ∣ D ^ 2 + D := by
    have hmod : (D * D + D) % 4 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod]
      rcases hD.2 with h | h <;> simp [h]
    rw [sq]
    exact Nat.dvd_of_mod_eq_zero hmod
  let k : ℕ := (D ^ 2 + D) / 4
  have hk : (4 : ℂ) * (k : ℂ) = (D : ℂ) ^ 2 + (D : ℂ) := by
    have hnat : 4 * k = D ^ 2 + D := Nat.mul_div_cancel' hdiv
    exact_mod_cast hnat
  have hω_sq : ω ^ 2 = -(k : ℂ) + (D : ℂ) * ω := by
    have hsqrt : (Real.sqrt D : ℂ) ^ 2 = (D : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D), Complex.ofReal_natCast]
    dsimp only [ω]
    linear_combination (Complex.I_sq * (D : ℂ) + Complex.I ^ 2 * hsqrt + hk) / 4
  constructor
  · intro hz
    let S : Subring ℂ :=
      { carrier := {w : ℂ | ∃ x y : ℤ, w = (x : ℂ) + (y : ℂ) * ω}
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
    have hle : quadOrder D ≤ S := by
      rw [quadOrder, Subring.closure_le, Set.singleton_subset_iff]
      exact ⟨0, 1, by simp [ω]⟩
    exact hle hz
  · rintro ⟨x, y, rfl⟩
    exact add_mem (intCast_mem (quadOrder D) x)
      (mul_mem (intCast_mem (quadOrder D) y) (Subring.subset_closure (Set.mem_singleton _)))

private lemma omega_im (D : ℕ) :
    (((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2).im = Real.sqrt D / 2 := by
  have h1 : (((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) =
      ((D : ℝ) / 2 : ℝ) + ((Real.sqrt D / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1]
  simp

private lemma int_div_mod (u : ℤ) (d : ℕ) (hd : 0 < d) :
    ∃ q r : ℤ, u = (d : ℤ) * q + r ∧ 0 ≤ r ∧ r < (d : ℤ) := by
  cases u with
  | ofNat n =>
    refine ⟨((n / d : ℕ) : ℤ), ((n % d : ℕ) : ℤ), ?_, Int.natCast_nonneg _, ?_⟩
    · change (n : ℤ) = _
      exact_mod_cast (Nat.div_add_mod n d).symm
    · exact_mod_cast Nat.mod_lt n hd
  | negSucc n =>
    have hlt : n % d < d := Nat.mod_lt n hd
    refine ⟨-((n / d + 1 : ℕ) : ℤ), ((d - 1 - n % d : ℕ) : ℤ), ?_, Int.natCast_nonneg _, ?_⟩
    · have h1 : (d : ℤ) * ((n / d : ℕ) : ℤ) + ((n % d : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast Nat.div_add_mod n d
      have h2 : ((d - 1 - n % d : ℕ) : ℤ) = (d : ℤ) - 1 - ((n % d : ℕ) : ℤ) := by omega
      rw [Int.negSucc_eq, h2, Nat.cast_add, Nat.cast_one]
      linear_combination h1
    · omega

private lemma classGroup_mk_eq_quot (D : ℕ)
    (w : (FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))ˣ) :
    ClassGroup.mk (FractionRing (quadOrder D)) w =
      QuotientGroup.mk' (toPrincipalIdeal (quadOrder D) (FractionRing (quadOrder D))).range w := by
  have h : FractionalIdeal.canonicalEquiv (nonZeroDivisors (quadOrder D))
      (FractionRing (quadOrder D)) (FractionRing (quadOrder D)) = RingEquiv.refl _ := by simp
  rw [ClassGroup.mk, h]
  change QuotientGroup.mk' _ _ = QuotientGroup.mk' _ _
  exact congr_arg _ (Units.ext rfl)

private lemma classGroup_mk_toPrincipalIdeal (D : ℕ)
    (x : (FractionRing (quadOrder D))ˣ) :
    ClassGroup.mk (FractionRing (quadOrder D))
      (toPrincipalIdeal (quadOrder D) (FractionRing (quadOrder D)) x) = 1 := by
  rw [classGroup_mk_eq_quot]
  exact (QuotientGroup.eq_one_iff
    (N := (toPrincipalIdeal (quadOrder D) (FractionRing (quadOrder D))).range) _).mpr ⟨x, rfl⟩

private lemma exists_integral_rep (D : ℕ) (c : picOrder D) :
    ∃ (𝔞 : Ideal (quadOrder D))
      (v : (FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))ˣ),
      𝔞 ≠ ⊥ ∧
      (v : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) =
        (𝔞 : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) ∧
      ClassGroup.mk (FractionRing (quadOrder D)) v = c := by
  let R := quadOrder D
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective c
  have hu_mk : ClassGroup.mk (FractionRing R) u = c := by
    rw [classGroup_mk_eq_quot]
    exact hu
  obtain ⟨d, hd, hden⟩ := (u : FractionalIdeal (nonZeroDivisors R) (FractionRing R)).isFractional
  have hd_ne : algebraMap R (FractionRing R) d ≠ 0 :=
    (map_ne_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))).mpr (nonZeroDivisors.ne_zero hd)
  let pv : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ :=
    toPrincipalIdeal R (FractionRing R) (Units.mk0 (algebraMap R (FractionRing R) d) hd_ne)
  let v : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ := pv * u
  have hv_int : ∀ x ∈ (v.val : Submodule R (FractionRing R)),
      ∃ r : R, algebraMap R (FractionRing R) r = x := by
    intro x hx
    have hmul : (v.val : Submodule R (FractionRing R)) =
        Submodule.span R {algebraMap R (FractionRing R) d} *
          (u.val : Submodule R (FractionRing R)) := by
      have hv1 : v.val =
          FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R (FractionRing R) d) *
            u.val := by
        simp [v, pv]
      rw [hv1, FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton]
    rw [hmul] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨t, ht⟩ := hden b hb
      refine ⟨s * t, ?_⟩
      rw [map_mul, ht, Algebra.smul_def, Algebra.smul_def]
      ring
    · rintro y₁ y₂ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
      exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂]⟩
  let 𝔞 : Ideal R :=
    (v.val : Submodule R (FractionRing R)).comap (Algebra.linearMap R (FractionRing R))
  have hv_eq : v.val = (𝔞 : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) := by
    apply FractionalIdeal.coeToSubmodule_injective
    dsimp only
    rw [FractionalIdeal.coe_coeIdeal]
    ext x
    constructor
    · intro hx
      obtain ⟨r, rfl⟩ := hv_int x hx
      exact Submodule.mem_map.mpr ⟨r, hx, rfl⟩
    · intro hx
      obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hx
      exact hr
  have h𝔞_ne : 𝔞 ≠ ⊥ := by
    intro hbot
    rw [hbot, FractionalIdeal.coeIdeal_bot] at hv_eq
    have h1 : (1 : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) = 0 := by
      calc (1 : FractionalIdeal (nonZeroDivisors R) (FractionRing R))
          = v.val * v.inv := v.val_inv.symm
        _ = 0 := by rw [hv_eq, zero_mul]
    have hsub := congr_arg
      (fun I : FractionalIdeal (nonZeroDivisors R) (FractionRing R) =>
        (I : Submodule R (FractionRing R))) h1
    rw [FractionalIdeal.coe_one, FractionalIdeal.coe_zero, Submodule.one_eq_range] at hsub
    have hmem : (1 : FractionRing R) ∈ (⊥ : Submodule R (FractionRing R)) := by
      rw [← hsub]
      exact ⟨1, show algebraMap R (FractionRing R) 1 = 1 from map_one _⟩
    simp at hmem
  have hv_mk : ClassGroup.mk (FractionRing R) v = c := by
    change ClassGroup.mk (FractionRing R) (pv * u) = c
    rw [map_mul, hu_mk]
    have hpv : ClassGroup.mk (FractionRing R) pv = 1 :=
      classGroup_mk_toPrincipalIdeal D (Units.mk0 (algebraMap R (FractionRing R) d) hd_ne)
    rw [hpv, one_mul]
  exact ⟨𝔞, v, h𝔞_ne, hv_eq, hv_mk⟩

private lemma multiplier_mem_quadOrder (D : ℕ)
    (e : FractionRing (quadOrder D) ≃+* quadField D)
    (he : ∀ x : quadOrder D,
      (e (algebraMap (quadOrder D) (FractionRing (quadOrder D)) x) : ℂ) = (x : ℂ))
    (𝔞 : Ideal (quadOrder D))
    (v : (FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))ˣ)
    (hv : (v : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) =
      (𝔞 : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))))
    (z : ℂ) (hz : z ∈ quadField D)
    (hmul : ∀ a ∈ 𝔞, ∃ a' ∈ 𝔞, z * (a : ℂ) = (a' : ℂ)) :
    z ∈ quadOrder D := by
  let R := quadOrder D
  let φ : FractionRing R →+* ℂ := (quadField D).subtype.comp e.toRingHom
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ_alg : ∀ x : R, φ (algebraMap R (FractionRing R) x) = (x : ℂ) := he
  let x : FractionRing R := e.symm ⟨z, hz⟩
  have hφx : φ x = z := by
    change (e (e.symm ⟨z, hz⟩) : ℂ) = z
    simp
  have hx_mul : ∀ y ∈ (v.val : Submodule R (FractionRing R)),
      x * y ∈ (v.val : Submodule R (FractionRing R)) := by
    intro y hy
    rw [hv, FractionalIdeal.coe_coeIdeal] at hy ⊢
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨a', ha', ha'eq⟩ := hmul a ha
    refine Submodule.mem_map.mpr ⟨a', ha', ?_⟩
    apply hφ_inj
    change φ (algebraMap R (FractionRing R) a') = φ (x * algebraMap R (FractionRing R) a)
    rw [map_mul, hφx, hφ_alg, hφ_alg, ha'eq]
  have hvv : (v.val : Submodule R (FractionRing R)) * (v.inv : Submodule R (FractionRing R)) = 1 := by
    rw [← FractionalIdeal.coe_mul, v.val_inv, FractionalIdeal.coe_one]
  have h1_mem : (1 : FractionRing R) ∈
      (v.val : Submodule R (FractionRing R)) * (v.inv : Submodule R (FractionRing R)) := by
    rw [hvv, Submodule.one_eq_range]
    exact ⟨1, show algebraMap R (FractionRing R) 1 = 1 from map_one _⟩
  have hx1 : x * 1 ∈
      (v.val : Submodule R (FractionRing R)) * (v.inv : Submodule R (FractionRing R)) := by
    refine Submodule.mul_induction_on h1_mem ?_ ?_
    · intro a ha b hb
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (hx_mul a ha) hb
    · intro w₁ w₂ h₁ h₂
      rw [mul_add]
      exact add_mem h₁ h₂
  rw [mul_one, hvv, Submodule.one_eq_range] at hx1
  obtain ⟨r, hr⟩ := hx1
  have : z = (r : ℂ) := by
    rw [← hφx, ← hr]
    exact hφ_alg r
  rw [this]
  exact r.2

private lemma representsPicClass_of_scale (D : ℕ)
    (e : FractionRing (quadOrder D) ≃+* quadField D)
    (he : ∀ x : quadOrder D,
      (e (algebraMap (quadOrder D) (FractionRing (quadOrder D)) x) : ℂ) = (x : ℂ))
    (c : picOrder D)
    (𝔞 𝔞' : Ideal (quadOrder D))
    (v : (FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))ˣ)
    (hv : (v : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) =
      (𝔞 : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))))
    (hvc : ClassGroup.mk (FractionRing (quadOrder D)) v = c)
    (μ : ℂ) (hμ_mem : μ ∈ quadField D) (hμ_ne : μ ≠ 0)
    (hfwd : ∀ a ∈ 𝔞, ∃ a' ∈ 𝔞', μ * (a : ℂ) = (a' : ℂ))
    (hbwd : ∀ a' ∈ 𝔞', ∃ a ∈ 𝔞, μ * (a : ℂ) = (a' : ℂ)) :
    RepresentsPicClass D 𝔞' c := by
  let R := quadOrder D
  let φ : FractionRing R →+* ℂ := (quadField D).subtype.comp e.toRingHom
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ_alg : ∀ x : R, φ (algebraMap R (FractionRing R) x) = (x : ℂ) := he
  let q : FractionRing R := e.symm ⟨μ, hμ_mem⟩
  have hφq : φ q = μ := by
    change (e (e.symm ⟨μ, hμ_mem⟩) : ℂ) = μ
    simp
  have hq_ne : q ≠ 0 := by
    intro h0
    apply hμ_ne
    rw [← hφq, h0, map_zero]
  let pq : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ :=
    toPrincipalIdeal R (FractionRing R) (Units.mk0 q hq_ne)
  let v' : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ := pq * v
  refine ⟨v', ?_, ?_⟩
  · have hmul : v'.val =
        FractionalIdeal.spanSingleton (nonZeroDivisors R) q *
          (𝔞 : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) := by
      rw [Units.val_mul, hv]
      simp [pq]
    apply FractionalIdeal.coeToSubmodule_injective
    dsimp only
    rw [hmul, FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton,
      FractionalIdeal.coe_coeIdeal, FractionalIdeal.coe_coeIdeal]
    ext y
    constructor
    · intro hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro s hs t ht
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hs
        obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp ht
        obtain ⟨a', ha', ha'eq⟩ := hfwd (r * a) (Ideal.mul_mem_left 𝔞 r ha)
        refine Submodule.mem_map.mpr ⟨a', ha', ?_⟩
        apply hφ_inj
        change φ (algebraMap R (FractionRing R) a') =
          φ ((r • q) * algebraMap R (FractionRing R) a)
        rw [Algebra.smul_def, map_mul, map_mul, hφq, hφ_alg, hφ_alg, hφ_alg, ← ha'eq,
          Subring.coe_mul]
        ring
      · intro w₁ w₂ h₁ h₂
        exact add_mem h₁ h₂
    · intro hy
      obtain ⟨a', ha', rfl⟩ := Submodule.mem_map.mp hy
      obtain ⟨a, ha, haeq⟩ := hbwd a' ha'
      have heq : Algebra.linearMap R (FractionRing R) a' =
          q * Algebra.linearMap R (FractionRing R) a := by
        apply hφ_inj
        change φ (algebraMap R (FractionRing R) a') = φ (q * algebraMap R (FractionRing R) a)
        rw [map_mul, hφq, hφ_alg, hφ_alg, haeq]
      rw [heq]
      exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self q)
        (Submodule.mem_map.mpr ⟨a, ha, rfl⟩)
  · change ClassGroup.mk (FractionRing R) (pq * v) = c
    rw [map_mul, hvc]
    have hpq : ClassGroup.mk (FractionRing R) pq = 1 :=
      classGroup_mk_toPrincipalIdeal D (Units.mk0 q hq_ne)
    rw [hpq, one_mul]

private lemma ideal_exists_Z_basis (D : ℕ) (hD : IsNegDisc D)
    (𝔞 : Ideal (quadOrder D)) (h𝔞 : 𝔞 ≠ ⊥) :
    ∃ α β : quadOrder D,
      α ∈ 𝔞 ∧ β ∈ 𝔞 ∧ (α : ℂ) ≠ 0 ∧ 0 < ((β : ℂ) / (α : ℂ)).im ∧
      (∀ x : quadOrder D, x ∈ 𝔞 ↔
        ∃ m n : ℤ, (x : ℂ) = (m : ℂ) * (α : ℂ) + (n : ℂ) * (β : ℂ)) := by
  classical
  let ω : ℂ := ((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2
  have hω_mem : ω ∈ quadOrder D := Subring.subset_closure (Set.mem_singleton _)
  have hω_im : ω.im = Real.sqrt D / 2 := omega_im D
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD.1)
  have hω_im_pos : 0 < ω.im := by rw [hω_im]; positivity
  obtain ⟨ξ, hξ_mem, hξ_ne⟩ : ∃ ξ ∈ 𝔞, ξ ≠ 0 := by
    by_contra h
    push Not at h
    apply h𝔞
    rw [eq_bot_iff]
    intro x hx
    exact Ideal.mem_bot.mpr (h x hx)
  have hξC_ne : (ξ : ℂ) ≠ 0 := by
    intro h0
    exact hξ_ne (Subtype.ext h0)
  have hnorm_mem : ξ * orderConj D ξ ∈ 𝔞 := Ideal.mul_mem_right (orderConj D ξ) 𝔞 hξ_mem
  have hnorm_eq : ((ξ * orderConj D ξ : quadOrder D) : ℂ) = (Complex.normSq (ξ : ℂ) : ℂ) := by
    change (ξ : ℂ) * starRingEnd ℂ (ξ : ℂ) = _
    exact Complex.mul_conj (ξ : ℂ)
  obtain ⟨u₀, v₀, huv₀⟩ := (mem_quadOrder_iff D hD _).mp (ξ * orderConj D ξ).2
  have hv₀ : v₀ = 0 := by
    have him := congr_arg Complex.im (hnorm_eq.symm.trans huv₀)
    simp only [Complex.ofReal_im, Complex.add_im, Complex.intCast_im, Complex.mul_im,
      Complex.intCast_re, zero_mul, add_zero, zero_add] at him
    have : (v₀ : ℝ) = 0 := by nlinarith
    exact_mod_cast this
  have hu₀_eq : (u₀ : ℝ) = Complex.normSq (ξ : ℂ) := by
    have hre := congr_arg Complex.re (hnorm_eq.symm.trans huv₀)
    rw [hv₀] at hre
    simpa using hre.symm
  have hu₀_pos : 0 < u₀ := by
    have : (0 : ℝ) < (u₀ : ℝ) := by
      rw [hu₀_eq]
      exact Complex.normSq_pos.mpr hξC_ne
    exact_mod_cast this
  have hu₀_mem : (u₀.natAbs : quadOrder D) ∈ 𝔞 := by
    have heq : (u₀.natAbs : quadOrder D) = ξ * orderConj D ξ := by
      apply Subtype.ext
      rw [huv₀, hv₀]
      simp only [Int.cast_zero, zero_mul, add_zero, SubringClass.coe_natCast]
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
    rw [heq]
    exact hnorm_mem
  have hS₀ : ∃ k : ℕ, 0 < k ∧ (k : quadOrder D) ∈ 𝔞 :=
    ⟨u₀.natAbs, by omega, hu₀_mem⟩
  let d₀ : ℕ := Nat.find hS₀
  have hd₀_spec : 0 < d₀ ∧ (d₀ : quadOrder D) ∈ 𝔞 := Nat.find_spec hS₀
  have hd₀_pos : 0 < d₀ := hd₀_spec.1
  have hd₀_dvd : ∀ u : ℤ, (u : quadOrder D) ∈ 𝔞 → (d₀ : ℤ) ∣ u := by
    intro u hu
    obtain ⟨q, r, hu_eq, hr_nonneg, hr_lt⟩ := int_div_mod u d₀ hd₀_pos
    have hr_mem : (r : quadOrder D) ∈ 𝔞 := by
      have hru : r = u - (d₀ : ℤ) * q := by linarith
      rw [hru, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      exact sub_mem hu (Ideal.mul_mem_right (q : quadOrder D) 𝔞 hd₀_spec.2)
    have hr0 : r = 0 := by
      by_contra hne
      have hmin := Nat.find_min hS₀ (show r.natAbs < d₀ by omega)
      apply hmin
      refine ⟨by omega, ?_⟩
      have : ((r.natAbs : ℕ) : quadOrder D) = (r : quadOrder D) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hr_nonneg]
      rwa [this]
    exact ⟨q, by linarith⟩
  have hS₁ : ∃ k : ℕ, 0 < k ∧ ∃ x ∈ 𝔞, ∃ u : ℤ, (x : ℂ) = (u : ℂ) + (k : ℂ) * ω := by
    refine ⟨d₀, hd₀_pos, (d₀ : quadOrder D) * ⟨ω, hω_mem⟩,
      Ideal.mul_mem_right ⟨ω, hω_mem⟩ 𝔞 hd₀_spec.2, 0, ?_⟩
    simp
  let d₁ : ℕ := Nat.find hS₁
  have hd₁_spec : 0 < d₁ ∧ ∃ x ∈ 𝔞, ∃ u : ℤ, (x : ℂ) = (u : ℂ) + (d₁ : ℂ) * ω :=
    Nat.find_spec hS₁
  have hd₁_pos : 0 < d₁ := hd₁_spec.1
  obtain ⟨β, hβ_mem, u₁, hβ_eq⟩ := hd₁_spec.2
  let α : quadOrder D := (d₀ : quadOrder D)
  have hα_mem : α ∈ 𝔞 := hd₀_spec.2
  have hα_ne : (α : ℂ) ≠ 0 := by
    change ((d₀ : ℂ)) ≠ 0
    exact Nat.cast_ne_zero.mpr (by omega)
  have hτ_im : 0 < ((β : ℂ) / (α : ℂ)).im := by
    have hαC : (α : ℂ) = ((d₀ : ℝ) : ℂ) := by simp [α]
    rw [hαC, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
    have hβ_im : (β : ℂ).im = (d₁ : ℝ) * ω.im := by
      rw [hβ_eq]
      simp [Complex.add_im, Complex.mul_im]
    rw [hβ_im]
    have hd₁R : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr hd₁_pos
    have hd₀R : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀_pos
    positivity
  refine ⟨α, β, hα_mem, hβ_mem, hα_ne, hτ_im, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨u, v, huv⟩ := (mem_quadOrder_iff D hD (x : ℂ)).mp x.2
    obtain ⟨q, r, hv_eq, hr_nonneg, hr_lt⟩ := int_div_mod v d₁ hd₁_pos
    have hdiff_mem : x - (q : quadOrder D) * β ∈ 𝔞 :=
      sub_mem hx (Ideal.mul_mem_left 𝔞 (q : quadOrder D) hβ_mem)
    have hdiff_eq : ((x - (q : quadOrder D) * β : quadOrder D) : ℂ) =
        ((u - q * u₁ : ℤ) : ℂ) + (r : ℂ) * ω := by
      change (x : ℂ) - ((q : quadOrder D) : ℂ) * (β : ℂ) = _
      rw [SubringClass.coe_intCast, huv, hβ_eq, hv_eq]
      dsimp only [ω]
      push_cast
      ring
    have hr0 : r = 0 := by
      by_contra hne
      have hmin := Nat.find_min hS₁ (show r.natAbs < d₁ by omega)
      apply hmin
      refine ⟨by omega, x - (q : quadOrder D) * β, hdiff_mem, u - q * u₁, ?_⟩
      rw [hdiff_eq]
      have : ((r.natAbs : ℕ) : ℂ) = (r : ℂ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hr_nonneg]
      rw [this]
    have hint_eq : ((u - q * u₁ : ℤ) : quadOrder D) = x - (q : quadOrder D) * β := by
      apply Subtype.ext
      rw [hdiff_eq, hr0]
      simp
    have hint_mem : ((u - q * u₁ : ℤ) : quadOrder D) ∈ 𝔞 := hint_eq ▸ hdiff_mem
    obtain ⟨m, hm⟩ := hd₀_dvd (u - q * u₁) hint_mem
    refine ⟨m, q, ?_⟩
    have hαC : (α : ℂ) = (d₀ : ℂ) := by simp [α]
    have h1 : ((u - q * u₁ : ℤ) : ℂ) = (d₀ : ℂ) * (m : ℂ) := by exact_mod_cast hm
    have h2 : (x : ℂ) - (q : ℂ) * (β : ℂ) = ((u - q * u₁ : ℤ) : ℂ) := by
      simpa [hr0] using hdiff_eq
    rw [hαC]
    linear_combination h2 + h1
  · rintro ⟨m, n, hmn⟩
    have heq : x = (m : quadOrder D) * α + (n : quadOrder D) * β := by
      apply Subtype.ext
      simpa using hmn
    rw [heq]
    exact add_mem (Ideal.mul_mem_left 𝔞 (m : quadOrder D) hα_mem)
      (Ideal.mul_mem_left 𝔞 (n : quadOrder D) hβ_mem)

private lemma sl2_smul_coe (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) :
    ((γ • τ : UpperHalfPlane) : ℂ) =
      ((γ.1 0 0 : ℂ) * (τ : ℂ) + (γ.1 0 1 : ℂ)) /
      ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp

theorem exists_reducedForm_of_pic (D : ℕ) (hD : IsNegDisc D) (c : picOrder D) :
    ∃ a₀ b₀ c₀ : ℤ,
      IsReducedForm D a₀ b₀ c₀ ∧
      RepresentsPicClass D (formIdeal D a₀ b₀) c := by
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD.1)
  obtain ⟨⟨hK_frac, e, he⟩, _, _, _⟩ := quadOrder_norm_eq_index D hD
  obtain ⟨𝔞, v, h𝔞_ne, hv_eq, hvc⟩ := exists_integral_rep D c
  obtain ⟨α, β, hα_mem, hβ_mem, hα_ne, hτ_im, hbasis⟩ := ideal_exists_Z_basis D hD 𝔞 h𝔞_ne
  let τ : UpperHalfPlane := ⟨(β : ℂ) / (α : ℂ), hτ_im⟩
  obtain ⟨γ, hτ'_mem⟩ := strictFundDom_exists_unique.1 τ
  let τ' : UpperHalfPlane := γ • τ
  have hτ'_im_pos : 0 < τ'.im := τ'.2
  let p : ℤ := γ.1 0 0
  let q : ℤ := γ.1 0 1
  let r : ℤ := γ.1 1 0
  let s : ℤ := γ.1 1 1
  have hdet : p * s - q * r = 1 := by
    have h := γ.prop
    rw [Matrix.det_fin_two] at h
    exact h
  let α' : quadOrder D := (r : quadOrder D) * β + (s : quadOrder D) * α
  let β' : quadOrder D := (p : quadOrder D) * β + (q : quadOrder D) * α
  have hα'_mem : α' ∈ 𝔞 :=
    add_mem (Ideal.mul_mem_left 𝔞 (r : quadOrder D) hβ_mem)
      (Ideal.mul_mem_left 𝔞 (s : quadOrder D) hα_mem)
  have hβ'_mem : β' ∈ 𝔞 :=
    add_mem (Ideal.mul_mem_left 𝔞 (p : quadOrder D) hβ_mem)
      (Ideal.mul_mem_left 𝔞 (q : quadOrder D) hα_mem)
  have hα'_coe : (α' : ℂ) = (r : ℂ) * (β : ℂ) + (s : ℂ) * (α : ℂ) := by simp [α']
  have hβ'_coe : (β' : ℂ) = (p : ℂ) * (β : ℂ) + (q : ℂ) * (α : ℂ) := by simp [β']
  have hrs_ne : (r : ℂ) * (τ : ℂ) + (s : ℂ) ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im] at him
    have hr0 : (r : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt hτ_im)
    have hrZ : r = 0 := by exact_mod_cast hr0
    rw [hrZ, Int.cast_zero, zero_mul, zero_add] at h0
    have hsZ : s = 0 := by exact_mod_cast h0
    rw [hrZ, hsZ] at hdet
    omega
  have hα'_ne : (α' : ℂ) ≠ 0 := by
    have : (α' : ℂ) = ((r : ℂ) * (τ : ℂ) + (s : ℂ)) * (α : ℂ) := by
      rw [hα'_coe]
      change _ = ((r : ℂ) * ((β : ℂ) / (α : ℂ)) + (s : ℂ)) * (α : ℂ)
      field_simp [hα_ne]
    rw [this]
    exact mul_ne_zero hrs_ne hα_ne
  have hτ'_eq : (τ' : ℂ) = (β' : ℂ) / (α' : ℂ) := by
    have hsmul := sl2_smul_coe γ τ
    change (τ' : ℂ) = ((p : ℂ) * ((β : ℂ) / (α : ℂ)) + (q : ℂ)) /
      ((r : ℂ) * ((β : ℂ) / (α : ℂ)) + (s : ℂ)) at hsmul
    rw [hsmul, hα'_coe, hβ'_coe]
    field_simp [hα_ne]
  have hβ'_eq : (β' : ℂ) = (τ' : ℂ) * (α' : ℂ) := by
    rw [hτ'_eq, div_mul_cancel₀ _ hα'_ne]
  have hτ'_in_K : (τ' : ℂ) ∈ quadField D :=
    (hK_frac _).mpr ⟨(β' : ℂ), (α' : ℂ), β'.2, α'.2, hα'_ne, hτ'_eq⟩
  have hbasis' : ∀ x : quadOrder D, x ∈ 𝔞 ↔
      ∃ m n : ℤ, (x : ℂ) = ((m : ℂ) + (n : ℂ) * (τ' : ℂ)) * (α' : ℂ) := by
    intro x
    constructor
    · intro hx
      obtain ⟨m, n, hmn⟩ := (hbasis x).mp hx
      refine ⟨m * p - n * q, -m * r + n * s, ?_⟩
      have hdetC : (p : ℂ) * (s : ℂ) - (q : ℂ) * (r : ℂ) = 1 := by exact_mod_cast hdet
      rw [hmn]
      push_cast
      have h1 : (m : ℂ) * (α : ℂ) + (n : ℂ) * (β : ℂ) =
          ((m : ℂ) * (p : ℂ) - (n : ℂ) * (q : ℂ)) * (α' : ℂ) +
          (-(m : ℂ) * (r : ℂ) + (n : ℂ) * (s : ℂ)) * (β' : ℂ) := by
        rw [hα'_coe, hβ'_coe]
        linear_combination -((m : ℂ) * (α : ℂ) + (n : ℂ) * (β : ℂ)) * hdetC
      rw [h1, hβ'_eq]
      ring
    · rintro ⟨m, n, hmn⟩
      have hx_eq : x = (m : quadOrder D) * α' + (n : quadOrder D) * β' := by
        apply Subtype.ext
        rw [hmn]
        simp only [Subring.coe_add, Subring.coe_mul, SubringClass.coe_intCast, hβ'_eq]
        ring
      rw [hx_eq]
      exact add_mem (Ideal.mul_mem_left 𝔞 (m : quadOrder D) hα'_mem)
        (Ideal.mul_mem_left 𝔞 (n : quadOrder D) hβ'_mem)
  let ω : ℂ := ((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2
  have hω_mem : ω ∈ quadOrder D := Subring.subset_closure (Set.mem_singleton _)
  have hω_im : ω.im = Real.sqrt D / 2 := omega_im D
  have hω_im_pos : 0 < ω.im := by rw [hω_im]; positivity
  have hden_eq : ((α' * orderConj D α' : quadOrder D) : ℂ) = (Complex.normSq (α' : ℂ) : ℂ) := by
    change (α' : ℂ) * starRingEnd ℂ (α' : ℂ) = _
    exact Complex.mul_conj (α' : ℂ)
  obtain ⟨A, Ay, hAAy⟩ := (mem_quadOrder_iff D hD _).mp (α' * orderConj D α').2
  have hAy0 : Ay = 0 := by
    have him := congr_arg Complex.im (hden_eq.symm.trans hAAy)
    simp only [Complex.ofReal_im, Complex.add_im, Complex.intCast_im, Complex.mul_im,
      Complex.intCast_re, zero_mul, add_zero, zero_add] at him
    have : (Ay : ℝ) = 0 := by nlinarith
    exact_mod_cast this
  have hAC : (A : ℂ) = (α' : ℂ) * starRingEnd ℂ (α' : ℂ) := by
    have h1 := hden_eq.symm.trans hAAy
    rw [hAy0] at h1
    simp only [Int.cast_zero, zero_mul, add_zero] at h1
    rw [← h1]
    exact (Complex.mul_conj (α' : ℂ)).symm
  have hA_pos : 0 < A := by
    have hre := congr_arg Complex.re hAC
    rw [Complex.mul_conj] at hre
    simp only [Complex.intCast_re, Complex.ofReal_re] at hre
    have : (0 : ℝ) < (A : ℝ) := by
      rw [hre]
      exact Complex.normSq_pos.mpr hα'_ne
    exact_mod_cast this
  obtain ⟨U, V, hUV⟩ := (mem_quadOrder_iff D hD _).mp (β' * orderConj D α').2
  let X : ℤ := 2 * U + V * (D : ℤ)
  let Y : ℤ := V
  have hnum_eq : (β' : ℂ) * starRingEnd ℂ (α' : ℂ) =
      ((X : ℂ) + (Y : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
    change ((β' * orderConj D α' : quadOrder D) : ℂ) = _
    rw [hUV]
    simp only [X, Y]
    push_cast
    ring
  have hτ'_frac : 2 * (A : ℂ) * (τ' : ℂ) - (X : ℂ) =
      (Y : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) := by
    have h1 : (A : ℂ) * (τ' : ℂ) = (β' : ℂ) * starRingEnd ℂ (α' : ℂ) := by
      rw [hAC, hτ'_eq]
      field_simp [hα'_ne]
    rw [mul_assoc, h1, hnum_eq]
    ring
  let a₁ : ℤ := 4 * A ^ 2
  let b₁ : ℤ := -4 * A * X
  let c₁ : ℤ := X ^ 2 + Y ^ 2 * (D : ℤ)
  have hquad₁ : (a₁ : ℂ) * (τ' : ℂ) ^ 2 + (b₁ : ℂ) * (τ' : ℂ) + (c₁ : ℂ) = 0 := by
    have hsq := congr_arg (fun z : ℂ => z ^ 2) hτ'_frac
    have hsqrt : (Real.sqrt D : ℂ) ^ 2 = (D : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D), Complex.ofReal_natCast]
    have hrhs : ((Y : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) ^ 2 = -((Y : ℂ) ^ 2 * (D : ℂ)) := by
      rw [mul_pow, mul_pow, Complex.I_sq, hsqrt]
      ring
    rw [hrhs] at hsq
    simp only [a₁, b₁, c₁]
    push_cast
    linear_combination hsq
  have ha₁_pos : 0 < a₁ := by
    dsimp only [a₁]
    nlinarith
  let g : ℕ := Nat.gcd (Nat.gcd a₁.natAbs b₁.natAbs) c₁.natAbs
  have hg_dvd_a₁_nat : g ∣ a₁.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hg_dvd_b₁_nat : g ∣ b₁.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg_dvd_c₁_nat : g ∣ c₁.natAbs := Nat.gcd_dvd_right _ _
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    rw [hg0, zero_dvd_iff] at hg_dvd_a₁_nat
    omega
  let a₀ : ℤ := a₁ / (g : ℤ)
  let b₀ : ℤ := b₁ / (g : ℤ)
  let c₀ : ℤ := c₁ / (g : ℤ)
  have ha₁_eq : (g : ℤ) * a₀ = a₁ := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hg_dvd_a₁_nat)
  have hb₁_eq : (g : ℤ) * b₀ = b₁ := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hg_dvd_b₁_nat)
  have hc₁_eq : (g : ℤ) * c₀ = c₁ := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hg_dvd_c₁_nat)
  have ha₀_pos : 0 < a₀ := by
    have : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
    nlinarith
  have hprim : Nat.gcd (Nat.gcd a₀.natAbs b₀.natAbs) c₀.natAbs = 1 := by
    have ha_n : g * a₀.natAbs = a₁.natAbs := by
      have := congr_arg Int.natAbs ha₁_eq
      simpa [Int.natAbs_mul] using this
    have hb_n : g * b₀.natAbs = b₁.natAbs := by
      have := congr_arg Int.natAbs hb₁_eq
      simpa [Int.natAbs_mul] using this
    have hc_n : g * c₀.natAbs = c₁.natAbs := by
      have := congr_arg Int.natAbs hc₁_eq
      simpa [Int.natAbs_mul] using this
    have hmul : g * Nat.gcd (Nat.gcd a₀.natAbs b₀.natAbs) c₀.natAbs = g * 1 := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ha_n, hb_n, hc_n, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hquad : (a₀ : ℂ) * (τ' : ℂ) ^ 2 + (b₀ : ℂ) * (τ' : ℂ) + (c₀ : ℂ) = 0 := by
    have hgC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (g : ℂ) * (a₀ : ℂ) = (a₁ : ℂ) := by exact_mod_cast ha₁_eq
    have h2 : (g : ℂ) * (b₀ : ℂ) = (b₁ : ℂ) := by exact_mod_cast hb₁_eq
    have h3 : (g : ℂ) * (c₀ : ℂ) = (c₁ : ℂ) := by exact_mod_cast hc₁_eq
    have hprod : (g : ℂ) * ((a₀ : ℂ) * (τ' : ℂ) ^ 2 + (b₀ : ℂ) * (τ' : ℂ) + (c₀ : ℂ)) = 0 := by
      linear_combination hquad₁ + h1 * (τ' : ℂ) ^ 2 + h2 * (τ' : ℂ) + h3
    exact (mul_eq_zero.mp hprod).resolve_left hgC
  have hre_rel : 2 * (a₀ : ℝ) * τ'.re + (b₀ : ℝ) = 0 := by
    let w : ℂ := 2 * (a₀ : ℂ) * (τ' : ℂ) + (b₀ : ℂ)
    have hw_sq : w ^ 2 = (b₀ : ℂ) ^ 2 - 4 * (a₀ : ℂ) * (c₀ : ℂ) := by
      dsimp only [w]
      linear_combination 4 * (a₀ : ℂ) * hquad
    have him := congr_arg Complex.im hw_sq
    have hlr : (w ^ 2).im = 2 * w.re * w.im := by
      rw [sq, Complex.mul_im]
      ring
    have hrhs : ((b₀ : ℂ) ^ 2 - 4 * (a₀ : ℂ) * (c₀ : ℂ)).im = 0 := by
      have : ((b₀ : ℂ) ^ 2 - 4 * (a₀ : ℂ) * (c₀ : ℂ)) =
          (((b₀ : ℝ) ^ 2 - 4 * (a₀ : ℝ) * (c₀ : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_im]
    rw [hlr, hrhs] at him
    have hw_im : w.im = 2 * (a₀ : ℝ) * τ'.im := by
      simp [w, Complex.add_im, Complex.mul_im]
    have hw_re : w.re = 2 * (a₀ : ℝ) * τ'.re + (b₀ : ℝ) := by
      simp [w, Complex.add_re, Complex.mul_re]
    have ha₀R : (0 : ℝ) < (a₀ : ℝ) := Int.cast_pos.mpr ha₀_pos
    have hw_im_pos : 0 < w.im := by rw [hw_im]; positivity
    have : w.re = 0 := by nlinarith
    rwa [hw_re] at this
  have hdisc_rel : -((2 * (a₀ : ℝ) * τ'.im) ^ 2) = (b₀ : ℝ) ^ 2 - 4 * (a₀ : ℝ) * (c₀ : ℝ) := by
    let w : ℂ := 2 * (a₀ : ℂ) * (τ' : ℂ) + (b₀ : ℂ)
    have hw_sq : w ^ 2 = (b₀ : ℂ) ^ 2 - 4 * (a₀ : ℂ) * (c₀ : ℂ) := by
      dsimp only [w]
      linear_combination 4 * (a₀ : ℂ) * hquad
    have hre := congr_arg Complex.re hw_sq
    have hlr : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
      rw [sq, Complex.mul_re]
      ring
    have hrhs : ((b₀ : ℂ) ^ 2 - 4 * (a₀ : ℂ) * (c₀ : ℂ)).re =
        (b₀ : ℝ) ^ 2 - 4 * (a₀ : ℝ) * (c₀ : ℝ) := by
      have : ((b₀ : ℂ) ^ 2 - 4 * (a₀ : ℂ) * (c₀ : ℂ)) =
          (((b₀ : ℝ) ^ 2 - 4 * (a₀ : ℝ) * (c₀ : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    have hw_im : w.im = 2 * (a₀ : ℝ) * τ'.im := by
      simp [w, Complex.add_im, Complex.mul_im]
    have hw_re : w.re = 0 := by
      have : w.re = 2 * (a₀ : ℝ) * τ'.re + (b₀ : ℝ) := by
        simp [w, Complex.add_re, Complex.mul_re]
      linarith
    rw [hlr, hrhs, hw_re, hw_im] at hre
    linarith
  have hlin_ind : ∀ u₁ v₁ u₂ v₂ : ℤ,
      (u₁ : ℂ) + (v₁ : ℂ) * (τ' : ℂ) = (u₂ : ℂ) + (v₂ : ℂ) * (τ' : ℂ) →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ h
    have him := congr_arg Complex.im h
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
      zero_mul, add_zero, zero_add] at him
    have hvR : (v₁ : ℝ) = (v₂ : ℝ) := mul_right_cancel₀ (ne_of_gt hτ'_im_pos) him
    have hvZ : v₁ = v₂ := by exact_mod_cast hvR
    rw [hvZ] at h
    have huC : (u₁ : ℂ) = (u₂ : ℂ) := add_right_cancel h
    exact ⟨by exact_mod_cast huC, hvZ⟩
  have h_a₀τ'_mem : (a₀ : ℂ) * (τ' : ℂ) ∈ quadOrder D := by
    have hK : (a₀ : ℂ) * (τ' : ℂ) ∈ quadField D :=
      mul_mem (intCast_mem (quadField D) a₀) hτ'_in_K
    refine multiplier_mem_quadOrder D e he 𝔞 v hv_eq ((a₀ : ℂ) * (τ' : ℂ)) hK ?_
    intro a ha
    obtain ⟨m, n, hmn⟩ := (hbasis' a).mp ha
    let a' : quadOrder D :=
      ((-n * c₀ : ℤ) : quadOrder D) * α' + ((a₀ * m - n * b₀ : ℤ) : quadOrder D) * β'
    have ha'_mem : a' ∈ 𝔞 :=
      add_mem (Ideal.mul_mem_left 𝔞 _ hα'_mem) (Ideal.mul_mem_left 𝔞 _ hβ'_mem)
    refine ⟨a', ha'_mem, ?_⟩
    rw [hmn]
    simp only [a', Subring.coe_add, Subring.coe_mul, SubringClass.coe_intCast, hβ'_eq]
    push_cast
    linear_combination (n : ℂ) * (α' : ℂ) * hquad
  have h_mem_sub : ∀ z ∈ quadOrder D,
      ∃ m k : ℤ, z = (m : ℂ) + (k : ℂ) * ((a₀ : ℂ) * (τ' : ℂ)) := by
    intro z hz
    have hzα : ⟨z, hz⟩ * α' ∈ 𝔞 := Ideal.mul_mem_left 𝔞 ⟨z, hz⟩ hα'_mem
    obtain ⟨m, n, hmn⟩ := (hbasis' (⟨z, hz⟩ * α')).mp hzα
    have hz_eq : z = (m : ℂ) + (n : ℂ) * (τ' : ℂ) :=
      mul_right_cancel₀ hα'_ne hmn
    have hzβ : ⟨z, hz⟩ * β' ∈ 𝔞 := Ideal.mul_mem_left 𝔞 ⟨z, hz⟩ hβ'_mem
    obtain ⟨u, w, huw⟩ := (hbasis' (⟨z, hz⟩ * β')).mp hzβ
    have hzt_eq : z * (τ' : ℂ) = (u : ℂ) + (w : ℂ) * (τ' : ℂ) := by
      apply mul_right_cancel₀ hα'_ne
      change z * (τ' : ℂ) * (α' : ℂ) = _
      rw [mul_assoc, ← hβ'_eq]
      exact huw
    have hcomb : ((-n * c₀ : ℤ) : ℂ) + ((a₀ * m - n * b₀ : ℤ) : ℂ) * (τ' : ℂ) =
        ((a₀ * u : ℤ) : ℂ) + ((a₀ * w : ℤ) : ℂ) * (τ' : ℂ) := by
      push_cast
      linear_combination (a₀ : ℂ) * hzt_eq - (a₀ : ℂ) * (τ' : ℂ) * hz_eq - (n : ℂ) * hquad
    obtain ⟨hc_eq, hb_eq⟩ := hlin_ind (-n * c₀) (a₀ * m - n * b₀) (a₀ * u) (a₀ * w) hcomb
    have hdvd_c : a₀ ∣ n * c₀ := ⟨-u, by linarith⟩
    have hdvd_b : a₀ ∣ n * b₀ := ⟨m - w, by linarith⟩
    have hdvd_c_n : a₀.natAbs ∣ n.natAbs * c₀.natAbs := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd_c
    have hdvd_b_n : a₀.natAbs ∣ n.natAbs * b₀.natAbs := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd_b
    have hdvd_a_n : a₀.natAbs ∣ n.natAbs * a₀.natAbs := Nat.dvd_mul_left _ _
    have hdvd_n_nat : a₀.natAbs ∣ n.natAbs := by
      have h1 := Nat.dvd_gcd (Nat.dvd_gcd hdvd_a_n hdvd_b_n) hdvd_c_n
      rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hprim, mul_one] at h1
      exact h1
    have hdvd_n : a₀ ∣ n := Int.natAbs_dvd_natAbs.mp hdvd_n_nat
    obtain ⟨k, hk⟩ := hdvd_n
    refine ⟨m, k, ?_⟩
    rw [hz_eq, hk]
    push_cast
    ring
  have ha₀τ'_im : (a₀ : ℝ) * τ'.im = Real.sqrt D / 2 := by
    obtain ⟨x₁, y₁, hxy₁⟩ := (mem_quadOrder_iff D hD _).mp h_a₀τ'_mem
    obtain ⟨x₂, y₂, hxy₂⟩ := h_mem_sub ω hω_mem
    have him₁ : (a₀ : ℝ) * τ'.im = (y₁ : ℝ) * (Real.sqrt D / 2) := by
      have := congr_arg Complex.im hxy₁
      simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
        Complex.add_im, zero_add] at this
      change (a₀ : ℝ) * τ'.im = (y₁ : ℝ) * ω.im at this
      rw [this, hω_im]
    have him₂ : Real.sqrt D / 2 = (y₂ : ℝ) * ((a₀ : ℝ) * τ'.im) := by
      have := congr_arg Complex.im hxy₂
      simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
        Complex.add_im, zero_add] at this
      change ω.im = (y₂ : ℝ) * ((a₀ : ℝ) * τ'.im) at this
      rw [← hω_im, this]
    have hprodR : (y₂ : ℝ) * (y₁ : ℝ) = 1 := by
      have hpos : 0 < Real.sqrt D / 2 := by positivity
      have h1 : ((y₂ : ℝ) * (y₁ : ℝ)) * (Real.sqrt D / 2) = 1 * (Real.sqrt D / 2) := by
        rw [mul_assoc, ← him₁, ← him₂, one_mul]
      exact mul_right_cancel₀ (ne_of_gt hpos) h1
    have hprodZ : y₂ * y₁ = 1 := by exact_mod_cast hprodR
    have ha₀R : (0 : ℝ) < (a₀ : ℝ) := Int.cast_pos.mpr ha₀_pos
    have hy₁_posR : (0 : ℝ) < (y₁ : ℝ) := by nlinarith
    have hy₁_pos : 0 < y₁ := by exact_mod_cast hy₁_posR
    have hy₁_eq : y₁ = 1 := by
      have h2 := Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm y₂ y₁ ▸ hprodZ)
      omega
    rw [him₁, hy₁_eq, Int.cast_one, one_mul]
  have hdisc : b₀ ^ 2 - 4 * a₀ * c₀ = -(D : ℤ) := by
    have hsq : (2 * (a₀ : ℝ) * τ'.im) ^ 2 = (D : ℝ) := by
      have h1 : 2 * (a₀ : ℝ) * τ'.im = Real.sqrt D := by linarith
      rw [h1, Real.sq_sqrt (Nat.cast_nonneg D)]
    have hR : ((b₀ ^ 2 - 4 * a₀ * c₀ : ℤ) : ℝ) = (-(D : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  have ha₀τ'_eq : (a₀ : ℂ) * (τ' : ℂ) = (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 := by
    apply Complex.ext
    · have h1 : ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2).re = -(b₀ : ℝ) / 2 := by
        have h : (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 =
            (-(b₀ : ℝ) / 2 : ℝ) + ((Real.sqrt D / 2 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h]; simp
      rw [h1]
      simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
      change (a₀ : ℝ) * τ'.re = -(b₀ : ℝ) / 2
      linarith
    · have h1 : ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2).im = Real.sqrt D / 2 := by
        have h : (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 =
            (-(b₀ : ℝ) / 2 : ℝ) + ((Real.sqrt D / 2 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h]; simp
      rw [h1]
      simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
      exact ha₀τ'_im
  have ha₀R : (0 : ℝ) < (a₀ : ℝ) := Int.cast_pos.mpr ha₀_pos
  have hτ'_re_eq : τ'.re = -(b₀ : ℝ) / (2 * (a₀ : ℝ)) := by
    field_simp [ne_of_gt ha₀R]
    linarith
  have hτ'_abs_re : |τ'.re| = |(b₀ : ℝ)| / (2 * (a₀ : ℝ)) := by
    rw [hτ'_re_eq, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * (a₀ : ℝ))]
  have hτ'_norm_eq : τ'.re ^ 2 + τ'.im ^ 2 = (c₀ : ℝ) / (a₀ : ℝ) := by
    have h4 : 4 * (a₀ : ℝ) ^ 2 * (τ'.re ^ 2 + τ'.im ^ 2) = 4 * (a₀ : ℝ) * (c₀ : ℝ) := by
      have hdiscR : (b₀ : ℝ) ^ 2 - 4 * (a₀ : ℝ) * (c₀ : ℝ) = -(D : ℝ) := by exact_mod_cast hdisc
      have him_sq : (2 * (a₀ : ℝ) * τ'.im) ^ 2 = (D : ℝ) := by
        have : 2 * (a₀ : ℝ) * τ'.im = Real.sqrt D := by linarith
        rw [this, Real.sq_sqrt (Nat.cast_nonneg D)]
      have hre_sq : (2 * (a₀ : ℝ) * τ'.re) ^ 2 = (b₀ : ℝ) ^ 2 := by
        have : 2 * (a₀ : ℝ) * τ'.re = -(b₀ : ℝ) := by linarith
        rw [this, neg_sq]
      linarith
    field_simp [ne_of_gt ha₀R]
    have h4a : (4 * (a₀ : ℝ)) * ((τ'.re ^ 2 + τ'.im ^ 2) * (a₀ : ℝ)) =
        (4 * (a₀ : ℝ)) * (c₀ : ℝ) := by
      linear_combination h4
    exact mul_left_cancel₀ (by positivity : (4 * (a₀ : ℝ)) ≠ 0) h4a
  have habs_le : |b₀| ≤ a₀ := by
    have h1 : |τ'.re| ≤ 1 / 2 := hτ'_mem.1.1
    rw [hτ'_abs_re] at h1
    have h2 : |(b₀ : ℝ)| ≤ (a₀ : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (a₀ : ℝ))] at h1
      linarith
    exact_mod_cast h2
  have ha_le_c : a₀ ≤ c₀ := by
    have h1 : 1 ≤ τ'.re ^ 2 + τ'.im ^ 2 := hτ'_mem.1.2
    rw [hτ'_norm_eq, le_div_iff₀ ha₀R] at h1
    have h2 : (a₀ : ℝ) ≤ (c₀ : ℝ) := by linarith
    exact_mod_cast h2
  have hbdy : (|b₀| = a₀ ∨ a₀ = c₀) → 0 ≤ b₀ := by
    intro h
    have hτ'_re_le : τ'.re ≤ 0 := by
      apply hτ'_mem.2
      rcases h with hb | hc
      · left
        rw [hτ'_abs_re]
        have hbR : |(b₀ : ℝ)| = (a₀ : ℝ) := by exact_mod_cast hb
        rw [hbR]
        field_simp [ne_of_gt ha₀R]
      · right
        rw [hτ'_norm_eq]
        have hcR : (a₀ : ℝ) = (c₀ : ℝ) := by exact_mod_cast hc
        rw [← hcR, div_self (ne_of_gt ha₀R)]
    have : (0 : ℝ) ≤ (b₀ : ℝ) := by nlinarith
    exact_mod_cast this
  have hred : IsReducedForm D a₀ b₀ c₀ :=
    ⟨ha₀_pos, hdisc, hprim, habs_le, ha_le_c, hbdy⟩
  have hform_mem := (formIdeal_mul_conj D a₀ b₀ c₀ hD ha₀_pos hdisc hprim).1.2.2.1
  let μ : ℂ := (a₀ : ℂ) / (α' : ℂ)
  have hμ_mem : μ ∈ quadField D :=
    (hK_frac _).mpr ⟨(a₀ : ℂ), (α' : ℂ), intCast_mem (quadOrder D) a₀, α'.2, hα'_ne, rfl⟩
  have hμ_ne : μ ≠ 0 := by
    refine div_ne_zero ?_ hα'_ne
    exact Int.cast_ne_zero.mpr (by omega)
  have hrep : RepresentsPicClass D (formIdeal D a₀ b₀) c := by
    refine representsPicClass_of_scale D e he c 𝔞 (formIdeal D a₀ b₀) v hv_eq hvc μ hμ_mem hμ_ne
      ?_ ?_
    · intro a ha
      obtain ⟨n, m, hnm⟩ := (hbasis' a).mp ha
      let β₀ : quadOrder D := ⟨(a₀ : ℂ) * (τ' : ℂ), h_a₀τ'_mem⟩
      let a' : quadOrder D := (n : quadOrder D) * (a₀ : quadOrder D) + (m : quadOrder D) * β₀
      have ha'_eq : (a' : ℂ) = (n : ℂ) * (a₀ : ℂ) +
          (m : ℂ) * ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) := by
        simp [a', β₀, ha₀τ'_eq]
      have ha'_mem : a' ∈ formIdeal D a₀ b₀ := (hform_mem a').mpr ⟨n, m, ha'_eq⟩
      refine ⟨a', ha'_mem, ?_⟩
      rw [hnm, ha'_eq, ← ha₀τ'_eq]
      dsimp only [μ]
      field_simp [hα'_ne]
    · intro a' ha'
      obtain ⟨n, m, hnm⟩ := (hform_mem a').mp ha'
      let a : quadOrder D := (n : quadOrder D) * α' + (m : quadOrder D) * β'
      have ha_mem : a ∈ 𝔞 :=
        add_mem (Ideal.mul_mem_left 𝔞 (n : quadOrder D) hα'_mem)
          (Ideal.mul_mem_left 𝔞 (m : quadOrder D) hβ'_mem)
      refine ⟨a, ha_mem, ?_⟩
      rw [hnm, ← ha₀τ'_eq]
      simp only [a, Subring.coe_add, Subring.coe_mul, SubringClass.coe_intCast, hβ'_eq, μ]
      field_simp [hα'_ne]
  exact ⟨a₀, b₀, c₀, hred, hrep⟩

end Cl3DhN2Lattice
end
