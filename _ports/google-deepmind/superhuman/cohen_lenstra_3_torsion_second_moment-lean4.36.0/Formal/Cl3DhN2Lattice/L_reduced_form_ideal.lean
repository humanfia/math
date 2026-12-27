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
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_psi

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma quadOrder_mem_of_modEq_two (D : ℕ) (b : ℤ) (hmod : Int.ModEq 2 (-b) (D : ℤ)) :
    (-(b : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 ∈ quadOrder D := by
  have hk_eq : 2 * ((-b - (D : ℤ)) / 2) = -b - (D : ℤ) := by
    have hrem : (-b) % 2 = (D : ℤ) % 2 := hmod
    omega
  set k : ℤ := (-b - (D : ℤ)) / 2
  have hcast : -(b : ℂ) = 2 * (k : ℂ) + (D : ℂ) := by
    have h : -b = 2 * k + (D : ℤ) := by omega
    exact_mod_cast h
  have hβ_eq : (-(b : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 =
      (k : ℂ) + ((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 := by
    rw [hcast]
    ring
  rw [hβ_eq]
  exact add_mem (intCast_mem (quadOrder D) k)
    (Subring.subset_closure (Set.mem_singleton _))

private lemma linear_comb_beta_inj (D : ℕ) (b : ℤ) (hDpos : 0 < D)
    {u₁ v₁ u₂ v₂ : ℤ}
    (h : (u₁ : ℂ) + (v₁ : ℂ) * ((-(b : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) =
         (u₂ : ℂ) + (v₂ : ℂ) * ((-(b : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have him := congr_arg Complex.im h
  have hβ_im : ((-(b : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2).im = Real.sqrt D / 2 := by
    simp [div_eq_mul_inv]
  have hv_real : (v₁ : ℝ) * (Real.sqrt D / 2) = (v₂ : ℝ) * (Real.sqrt D / 2) := by
    simpa [Complex.add_im, Complex.mul_im, hβ_im] using him
  have hsqrt_pos : (0 : ℝ) < Real.sqrt D / 2 :=
    div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hDpos)) zero_lt_two
  have hv : v₁ = v₂ := by
    have : (v₁ : ℝ) = (v₂ : ℝ) := mul_right_cancel₀ hsqrt_pos.ne' hv_real
    exact_mod_cast this
  subst hv
  have hu_c : (u₁ : ℂ) = (u₂ : ℂ) := add_right_cancel h
  exact ⟨by exact_mod_cast hu_c, rfl⟩

private lemma formIdeal_one_eq_top (D : ℕ) (b : ℤ) (hmod : Int.ModEq 2 (-b) (D : ℤ)) :
    formIdeal D 1 b = ⊤ := by
  have hmem : (-(b : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 ∈ quadOrder D :=
    quadOrder_mem_of_modEq_two D b hmod
  rw [formIdeal, dif_pos hmem, Ideal.eq_top_iff_one]
  exact Ideal.subset_span (by simp)

private lemma representsPicClass_top_one (D : ℕ) :
    RepresentsPicClass D (⊤ : Ideal (quadOrder D)) 1 := by
  refine ⟨1, ?_, ?_⟩
  · simp
  · exact map_one _

theorem formIdeal_mul_conj
    (D : ℕ) (a₀ b₀ c₀ : ℤ)
    (hD : IsNegDisc D)
    (ha₀ : 0 < a₀)
    (hdisc : b₀ ^ 2 - 4 * a₀ * c₀ = -(D : ℤ))
    (hprim : Nat.gcd (Nat.gcd a₀.natAbs b₀.natAbs) c₀.natAbs = 1) :
    (Int.ModEq 2 (-b₀) (D : ℤ) ∧
      (∀ z : ℂ, z ∈ quadOrder D ↔
        ∃ u v : ℤ, z = (u : ℂ) + (v : ℂ) * ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2)) ∧
      (∀ x : quadOrder D, x ∈ formIdeal D a₀ b₀ ↔
        ∃ n m : ℤ, (x : ℂ) = (n : ℂ) * (a₀ : ℂ) +
          (m : ℂ) * ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2)) ∧
      (∃ b : Module.Basis (Fin 2) ℤ (formIdeal D a₀ b₀),
        ((b 0 : quadOrder D) : ℂ) = (a₀ : ℂ) ∧
        ((b 1 : quadOrder D) : ℂ) = (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) ∧
      (idealNorm D (formIdeal D a₀ b₀) : ℤ) = a₀) ∧
    (formIdeal D a₀ b₀ * Ideal.map (orderConj D).toRingHom (formIdeal D a₀ b₀) =
        Ideal.span {(a₀ : quadOrder D)} ∧
      IsInvertibleIdeal D (formIdeal D a₀ b₀) ∧
      (formIdeal D a₀ b₀ :
          FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) *
        (FractionalIdeal.spanSingleton (nonZeroDivisors (quadOrder D))
            ((a₀ : FractionRing (quadOrder D))⁻¹) *
          (Ideal.map (orderConj D).toRingHom (formIdeal D a₀ b₀) :
            FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))) = 1) ∧
    IsPrimitiveIdeal D (formIdeal D a₀ b₀) ∧
    ((formRoot D a₀ b₀ : ℂ) =
        (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / (2 * (a₀ : ℂ)) ∧
      ∀ m n : ℤ,
        ∃ ξ : quadOrder D,
          (ξ : ℂ) = (n : ℂ) * (a₀ : ℂ) +
            (m : ℂ) * ((-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) ∧
          (ξ : ℂ) = (a₀ : ℂ) * ((m : ℂ) * (formRoot D a₀ b₀ : ℂ) + (n : ℂ)) ∧
          ξ ∈ formIdeal D a₀ b₀ ∧
          Algebra.norm ℤ ξ = a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) ∧
          ξ * orderConj D ξ =
            ((a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) : ℤ) : quadOrder D) ∧
          Complex.normSq (ξ : ℂ) =
            ((a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) : ℤ) : ℝ) ∧
          ((a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) : ℤ) : ℝ) =
            (a₀ : ℝ) ^ 2 * ‖(m : ℂ) * (formRoot D a₀ b₀ : ℂ) + (n : ℂ)‖ ^ 2) ∧
    (4 < D →
      (4 ∣ D →
        IsReducedForm D 1 0 ((D : ℤ) / 4) ∧
        formIdeal D 1 0 = ⊤ ∧
        RepresentsPicClass D (formIdeal D 1 0) 1 ∧
        (formRoot D 1 0).im = Real.sqrt D / 2) ∧
      (D % 4 = 3 →
        IsReducedForm D 1 1 (((D : ℤ) + 1) / 4) ∧
        formIdeal D 1 1 = ⊤ ∧
        RepresentsPicClass D (formIdeal D 1 1) 1 ∧
        (formRoot D 1 1).im = Real.sqrt D / 2)) := by
  set β : ℂ := (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2
  have hmod : Int.ModEq 2 (-b₀) (D : ℤ) := by
    change (-b₀) % 2 = (D : ℤ) % 2
    have hdisc' : b₀ ^ 2 - 4 * (a₀ * c₀) = -(D : ℤ) := by
      simpa [mul_assoc] using hdisc
    set q : ℤ := b₀ / 2
    have hr : b₀ % 2 = 0 ∨ b₀ % 2 = 1 := by omega
    rcases hr with hr0 | hr1
    · have hb : b₀ = 2 * q := by omega
      have hsq : b₀ ^ 2 = 4 * q ^ 2 := by rw [hb]; ring
      omega
    · have hb : b₀ = 2 * q + 1 := by omega
      have hsq : b₀ ^ 2 = 4 * q ^ 2 + 4 * q + 1 := by rw [hb]; ring
      omega
  have hβ_mem : β ∈ quadOrder D := quadOrder_mem_of_modEq_two D b₀ hmod
  let βO : quadOrder D := ⟨β, hβ_mem⟩
  have hdisc_c : (b₀ : ℂ) ^ 2 - 4 * (a₀ : ℂ) * (c₀ : ℂ) = -(D : ℂ) := by
    exact_mod_cast hdisc
  have hsqrt_sq : (Complex.I * (Real.sqrt D : ℂ)) ^ 2 = -(D : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D),
      Complex.ofReal_natCast, neg_one_mul]
  have hβ_sq : β ^ 2 = -((a₀ : ℂ) * (c₀ : ℂ)) - (b₀ : ℂ) * β := by
    have h1 : β ^ 2 = ((b₀ : ℂ) ^ 2 - 2 * (b₀ : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) +
        (Complex.I * (Real.sqrt D : ℂ)) ^ 2) / 4 := by
      dsimp [β]; ring
    rw [h1, hsqrt_sq]
    have h2 : (D : ℂ) = 4 * (a₀ : ℂ) * (c₀ : ℂ) - (b₀ : ℂ) ^ 2 := by linear_combination hdisc_c
    rw [h2]
    dsimp [β]
    ring
  have horder_mem : ∀ z : ℂ, z ∈ quadOrder D ↔ ∃ u v : ℤ, z = (u : ℂ) + (v : ℂ) * β := by
    let S : Subring ℂ :=
      { carrier := {z : ℂ | ∃ u v : ℤ, z = (u : ℂ) + (v : ℂ) * β}
        zero_mem' := ⟨0, 0, by simp⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
          exact ⟨u₁ + u₂, v₁ + v₂, by push_cast; ring⟩
        neg_mem' := by
          rintro _ ⟨u, v, rfl⟩
          exact ⟨-u, -v, by push_cast; ring⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
          refine ⟨u₁ * u₂ - v₁ * v₂ * a₀ * c₀, u₁ * v₂ + v₁ * u₂ - v₁ * v₂ * b₀, ?_⟩
          push_cast
          linear_combination (v₁ : ℂ) * (v₂ : ℂ) * hβ_sq }
    have hle : quadOrder D ≤ S := by
      rw [quadOrder, Subring.closure_le, Set.singleton_subset_iff]
      set k : ℤ := (-b₀ - (D : ℤ)) / 2
      have hk : -b₀ = 2 * k + (D : ℤ) := by
        have hrem : (-b₀) % 2 = (D : ℤ) % 2 := hmod
        omega
      refine ⟨-k, 1, ?_⟩
      have hkc : -(b₀ : ℂ) = 2 * (k : ℂ) + (D : ℂ) := by exact_mod_cast hk
      dsimp [β]
      push_cast
      rw [hkc]
      ring
    intro z
    constructor
    · exact fun hz => hle hz
    · rintro ⟨u, v, rfl⟩
      exact add_mem (intCast_mem (quadOrder D) u) (mul_mem (intCast_mem (quadOrder D) v) hβ_mem)
  have hform_eq : formIdeal D a₀ b₀ = Ideal.span {(a₀ : quadOrder D), βO} := by
    rw [formIdeal, dif_pos hβ_mem]
  have hform_mem : ∀ x : quadOrder D, x ∈ formIdeal D a₀ b₀ ↔
      ∃ n m : ℤ, (x : ℂ) = (n : ℂ) * (a₀ : ℂ) + (m : ℂ) * β := by
    let J : Ideal (quadOrder D) :=
      { carrier := {x : quadOrder D | ∃ n m : ℤ, (x : ℂ) = (n : ℂ) * (a₀ : ℂ) + (m : ℂ) * β}
        zero_mem' := ⟨0, 0, by simp⟩
        add_mem' := by
          rintro x y ⟨n₁, m₁, hx⟩ ⟨n₂, m₂, hy⟩
          exact ⟨n₁ + n₂, m₁ + m₂, by push_cast [hx, hy]; ring⟩
        smul_mem' := by
          rintro r x ⟨n, m, hx⟩
          obtain ⟨u, v, hr⟩ := (horder_mem (r : ℂ)).mp r.2
          refine ⟨u * n - v * m * c₀, u * m + v * n * a₀ - v * m * b₀, ?_⟩
          change ((r * x : quadOrder D) : ℂ) = _
          rw [Subring.coe_mul, hr, hx]
          push_cast
          linear_combination (v : ℂ) * (m : ℂ) * hβ_sq }
    have hle : formIdeal D a₀ b₀ ≤ J := by
      rw [hform_eq, Ideal.span_le]
      rintro x (rfl | rfl)
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp [βO]⟩
    intro x
    constructor
    · exact fun hx => hle hx
    · rintro ⟨n, m, hx⟩
      have hx_eq : x = (n : quadOrder D) * (a₀ : quadOrder D) + (m : quadOrder D) * βO := by
        apply Subtype.ext
        simpa [βO] using hx
      rw [hx_eq, hform_eq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  -- Free ℤ-basis of quadOrder D: {1, βO}
  let vO : Fin 2 → quadOrder D := ![1, βO]
  have hvO_li : LinearIndependent ℤ vO := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgc : ((∑ i : Fin 2, g i • vO i : quadOrder D) : ℂ) = 0 := by
      rw [hg]; rfl
    rw [Fin.sum_univ_two] at hgc
    have hgc' : (g 0 : ℂ) + (g 1 : ℂ) * β = ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * β := by
      simpa [vO, zsmul_eq_mul, βO] using hgc
    have h0 := linear_comb_beta_inj D b₀ hD.1 hgc'
    rw [Fin.forall_fin_two]
    exact h0
  have hvO_sp : ⊤ ≤ Submodule.span ℤ (Set.range vO) := by
    intro x _
    obtain ⟨u, v, hx⟩ := (horder_mem (x : ℂ)).mp x.2
    have hxeq : x = u • vO 0 + v • vO 1 := by
      apply Subtype.ext
      simpa [vO, zsmul_eq_mul, βO] using hx
    rw [hxeq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ u (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ v (Submodule.subset_span ⟨1, rfl⟩))
  let bO : Module.Basis (Fin 2) ℤ (quadOrder D) := Module.Basis.mk hvO_li hvO_sp
  have hbO0 : bO 0 = 1 := by simp [bO, vO]
  have hbO1 : bO 1 = βO := by simp [bO, vO]
  -- Free ℤ-basis of formIdeal D a₀ b₀: {a₀, βO}
  have ha₀_memI : (a₀ : quadOrder D) ∈ formIdeal D a₀ b₀ := by
    rw [hform_eq]; exact Ideal.subset_span (by simp)
  have hβO_memI : βO ∈ formIdeal D a₀ b₀ := by
    rw [hform_eq]; exact Ideal.subset_span (by simp)
  let vI : Fin 2 → formIdeal D a₀ b₀ := ![⟨(a₀ : quadOrder D), ha₀_memI⟩, ⟨βO, hβO_memI⟩]
  have hvI_li : LinearIndependent ℤ vI := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgc : (((∑ i : Fin 2, g i • vI i : formIdeal D a₀ b₀) : quadOrder D) : ℂ) = 0 := by
      rw [hg]; rfl
    rw [Fin.sum_univ_two] at hgc
    have hgc' : ((g 0 * a₀ : ℤ) : ℂ) + (g 1 : ℂ) * β = ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * β := by
      push_cast
      simpa [vI, zsmul_eq_mul, βO] using hgc
    have h0 := linear_comb_beta_inj D b₀ hD.1 hgc'
    rw [Fin.forall_fin_two]
    exact ⟨(mul_eq_zero.mp h0.1).resolve_right (ne_of_gt ha₀), h0.2⟩
  have hvI_sp : ⊤ ≤ Submodule.span ℤ (Set.range vI) := by
    intro x _
    obtain ⟨n, m, hx⟩ := (hform_mem x.1).mp x.2
    have hxeq : x = n • vI 0 + m • vI 1 := by
      apply Subtype.ext
      apply Subtype.ext
      simpa [vI, zsmul_eq_mul, βO] using hx
    rw [hxeq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ n (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ m (Submodule.subset_span ⟨1, rfl⟩))
  let bI : Module.Basis (Fin 2) ℤ (formIdeal D a₀ b₀) := Module.Basis.mk hvI_li hvI_sp
  have hbI_spec : ((bI 0 : quadOrder D) : ℂ) = (a₀ : ℂ) ∧ ((bI 1 : quadOrder D) : ℂ) = β := by
    constructor <;> simp [bI, vI, βO]
  -- Norm of formIdeal D a₀ b₀ equals a₀
  have hnorm_I : (idealNorm D (formIdeal D a₀ b₀) : ℤ) = a₀ := by
    let φ : quadOrder D → ZMod a₀.natAbs := fun x => ((bO.repr x 0 : ℤ) : ZMod a₀.natAbs)
    have hrepr_eq : ∀ x : quadOrder D,
        (x : ℂ) = (bO.repr x 0 : ℂ) + (bO.repr x 1 : ℂ) * β := by
      intro x
      have hx := (bO.sum_repr x).symm
      rw [Fin.sum_univ_two, hbO0, hbO1] at hx
      conv_lhs => rw [hx]
      simp [zsmul_eq_mul, βO]
    have hmem_iff_dvd : ∀ x : quadOrder D, x ∈ formIdeal D a₀ b₀ ↔ a₀ ∣ bO.repr x 0 := by
      intro x
      rw [hform_mem]
      constructor
      · rintro ⟨n, m, hx⟩
        have h1 := linear_comb_beta_inj D b₀ hD.1
          (u₁ := bO.repr x 0) (v₁ := bO.repr x 1) (u₂ := n * a₀) (v₂ := m)
          (by push_cast; rw [← hrepr_eq x, hx])
        exact ⟨n, by linarith [h1.1]⟩
      · rintro ⟨n, hn⟩
        exact ⟨n, bO.repr x 1, by rw [hrepr_eq x, hn]; push_cast; ring⟩
    have ha₀_nat : (a₀.natAbs : ℤ) = a₀ := Int.natAbs_of_nonneg (le_of_lt ha₀)
    have hφ_sub : ∀ x y : quadOrder D, φ x = φ y ↔ x - y ∈ formIdeal D a₀ b₀ := by
      intro x y
      rw [hmem_iff_dvd, map_sub, Finsupp.coe_sub, Pi.sub_apply]
      dsimp [φ]
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, ha₀_nat]
    let f : (quadOrder D ⧸ formIdeal D a₀ b₀) → ZMod a₀.natAbs :=
      Quotient.lift φ (fun x y hxy => by
        have hmk : Ideal.Quotient.mk (formIdeal D a₀ b₀) x =
            Ideal.Quotient.mk (formIdeal D a₀ b₀) y := Quotient.sound hxy
        exact (hφ_sub x y).mpr (Ideal.Quotient.eq.mp hmk))
    have : NeZero a₀.natAbs := ⟨by omega⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · intro q₁ q₂ hq
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q₁
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q₂
        change φ x = φ y at hq
        exact Ideal.Quotient.eq.mpr ((hφ_sub x y).mp hq)
      · intro z
        refine ⟨Ideal.Quotient.mk (formIdeal D a₀ b₀) ((z.val : ℤ) : quadOrder D), ?_⟩
        change (((bO.repr ((z.val : ℤ) : quadOrder D) 0 : ℤ) : ZMod a₀.natAbs)) = z
        have hcast_eq : ((z.val : ℤ) : quadOrder D) = (z.val : ℤ) • bO 0 := by
          rw [hbO0, zsmul_eq_mul, mul_one]
        rw [hcast_eq, map_zsmul, bO.repr_self]
        simp
    have hcard : idealNorm D (formIdeal D a₀ b₀) = a₀.natAbs := by
      rw [idealNorm, Nat.card_congr (Equiv.ofBijective f hf_bij),
        Nat.card_eq_fintype_card, ZMod.card]
    rw [hcard, ha₀_nat]
  -- Part 2: conjugate ideal product and invertibility
  let βbarO : quadOrder D := orderConj D βO
  have hβbar_c : (βbarO : ℂ) = (-(b₀ : ℂ) - Complex.I * (Real.sqrt D : ℂ)) / 2 := by
    change starRingEnd ℂ β = _
    dsimp [β]
    simp only [map_div₀, map_add, map_neg, map_intCast, map_mul, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]
    ring
  have hβ_add_bar : βO + βbarO = -(b₀ : quadOrder D) := by
    apply Subtype.ext
    simp only [Subring.coe_add, Subring.coe_neg, Subring.coe_intCast, hβbar_c]
    change β + (-(b₀ : ℂ) - Complex.I * (Real.sqrt D : ℂ)) / 2 = -(b₀ : ℂ)
    dsimp [β]
    ring
  have hβ_mul_bar : βO * βbarO = (a₀ : quadOrder D) * (c₀ : quadOrder D) := by
    apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_intCast, hβbar_c]
    change β * ((-(b₀ : ℂ) - Complex.I * (Real.sqrt D : ℂ)) / 2) = (a₀ : ℂ) * (c₀ : ℂ)
    have h1 : β * ((-(b₀ : ℂ) - Complex.I * (Real.sqrt D : ℂ)) / 2) =
        ((b₀ : ℂ) ^ 2 - (Complex.I * (Real.sqrt D : ℂ)) ^ 2) / 4 := by
      dsimp [β]; ring
    rw [h1, hsqrt_sq]
    linear_combination hdisc_c / 4
  have hIbar_eq : Ideal.map (orderConj D).toRingHom (formIdeal D a₀ b₀) =
      Ideal.span {(a₀ : quadOrder D), βbarO} := by
    rw [hform_eq, Ideal.map_span]
    congr 1
    ext x
    simp [βbarO, eq_comm]
  have hmul_conj : formIdeal D a₀ b₀ * Ideal.map (orderConj D).toRingHom (formIdeal D a₀ b₀) =
      Ideal.span {(a₀ : quadOrder D)} := by
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro x hx y hy
      rw [hform_eq, Ideal.mem_span_pair] at hx
      rw [hIbar_eq, Ideal.mem_span_pair] at hy
      obtain ⟨r₁, r₂, rfl⟩ := hx
      obtain ⟨s₁, s₂, rfl⟩ := hy
      rw [Ideal.mem_span_singleton]
      refine ⟨r₁ * s₁ * (a₀ : quadOrder D) + r₁ * s₂ * βbarO + r₂ * s₁ * βO +
        r₂ * s₂ * (c₀ : quadOrder D), ?_⟩
      linear_combination r₂ * s₂ * hβ_mul_bar
    · rw [Ideal.span_singleton_le_iff_mem]
      have haa : (a₀ : quadOrder D) * (a₀ : quadOrder D) ∈
          formIdeal D a₀ b₀ * Ideal.map (orderConj D).toRingHom (formIdeal D a₀ b₀) :=
        Ideal.mul_mem_mul ha₀_memI (by rw [hIbar_eq]; exact Ideal.subset_span (by simp))
      have haβbar : (a₀ : quadOrder D) * βbarO ∈
          formIdeal D a₀ b₀ * Ideal.map (orderConj D).toRingHom (formIdeal D a₀ b₀) :=
        Ideal.mul_mem_mul ha₀_memI (by rw [hIbar_eq]; exact Ideal.subset_span (by simp))
      have hβa : βO * (a₀ : quadOrder D) ∈
          formIdeal D a₀ b₀ * Ideal.map (orderConj D).toRingHom (formIdeal D a₀ b₀) :=
        Ideal.mul_mem_mul hβO_memI (by rw [hIbar_eq]; exact Ideal.subset_span (by simp))
      have hac : (a₀ : quadOrder D) * (c₀ : quadOrder D) ∈
          formIdeal D a₀ b₀ * Ideal.map (orderConj D).toRingHom (formIdeal D a₀ b₀) := by
        rw [← hβ_mul_bar]
        exact Ideal.mul_mem_mul hβO_memI (by rw [hIbar_eq]; exact Ideal.subset_span (by simp))
      have hab : (a₀ : quadOrder D) * (b₀ : quadOrder D) ∈
          formIdeal D a₀ b₀ * Ideal.map (orderConj D).toRingHom (formIdeal D a₀ b₀) := by
        have hsum : (a₀ : quadOrder D) * (b₀ : quadOrder D) = -(βO * (a₀ : quadOrder D) +
            (a₀ : quadOrder D) * βbarO) := by
          have : (a₀ : quadOrder D) * (βO + βbarO) = (a₀ : quadOrder D) * -(b₀ : quadOrder D) :=
            congr_arg ((a₀ : quadOrder D) * ·) hβ_add_bar
          linear_combination this
        rw [hsum]
        exact neg_mem (Ideal.add_mem _ hβa haβbar)
      set g : ℕ := Int.gcd a₀ b₀
      have hg_eq : (g : ℤ) = a₀ * Int.gcdA a₀ b₀ + b₀ * Int.gcdB a₀ b₀ := Int.gcd_eq_gcd_ab a₀ b₀
      have hg_c : Int.gcd (g : ℤ) c₀ = 1 := by
        simpa [g, Int.gcd] using hprim
      have h1_eq : (1 : ℤ) = (g : ℤ) * Int.gcdA (g : ℤ) c₀ + c₀ * Int.gcdB (g : ℤ) c₀ := by
        have := Int.gcd_eq_gcd_ab (g : ℤ) c₀
        rw [hg_c] at this
        simpa using this
      set x : ℤ := Int.gcdA a₀ b₀ * Int.gcdA (g : ℤ) c₀
      set y : ℤ := Int.gcdB a₀ b₀ * Int.gcdA (g : ℤ) c₀
      set z : ℤ := Int.gcdB (g : ℤ) c₀
      have hbez : x * a₀ + y * b₀ + z * c₀ = 1 := by
        dsimp [x, y, z]
        linear_combination -h1_eq - Int.gcdA (g : ℤ) c₀ * hg_eq
      have ha_comb : (a₀ : quadOrder D) =
          (x : quadOrder D) * ((a₀ : quadOrder D) * (a₀ : quadOrder D)) +
          (y : quadOrder D) * ((a₀ : quadOrder D) * (b₀ : quadOrder D)) +
          (z : quadOrder D) * ((a₀ : quadOrder D) * (c₀ : quadOrder D)) := by
        have hbezc : (x : quadOrder D) * (a₀ : quadOrder D) +
            (y : quadOrder D) * (b₀ : quadOrder D) +
            (z : quadOrder D) * (c₀ : quadOrder D) = 1 := by exact_mod_cast hbez
        linear_combination -(a₀ : quadOrder D) * hbezc
      rw [ha_comb]
      exact Ideal.add_mem _
        (Ideal.add_mem _ (Ideal.mul_mem_left _ _ haa) (Ideal.mul_mem_left _ _ hab))
        (Ideal.mul_mem_left _ _ hac)
  have hfrac_inv :
      (formIdeal D a₀ b₀ :
          FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) *
        (FractionalIdeal.spanSingleton (nonZeroDivisors (quadOrder D))
            ((a₀ : FractionRing (quadOrder D))⁻¹) *
          (Ideal.map (orderConj D).toRingHom (formIdeal D a₀ b₀) :
            FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))) = 1 := by
    have ha₀_ne_R : (a₀ : quadOrder D) ≠ 0 := by
      intro h
      have hc : (a₀ : ℂ) = 0 := congr_arg Subtype.val h
      exact (ne_of_gt ha₀) (by exact_mod_cast hc)
    have ha₀_ne_K : (a₀ : FractionRing (quadOrder D)) ≠ 0 := by
      intro h
      apply ha₀_ne_R
      apply IsFractionRing.injective (quadOrder D) (FractionRing (quadOrder D))
      simpa using h
    rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, hmul_conj,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton]
    have halg : algebraMap (quadOrder D) (FractionRing (quadOrder D)) (a₀ : quadOrder D) =
        (a₀ : FractionRing (quadOrder D)) := map_intCast _ a₀
    rw [halg, inv_mul_cancel₀ ha₀_ne_K, FractionalIdeal.spanSingleton_one]
  have hinv_I : IsInvertibleIdeal D (formIdeal D a₀ b₀) := by
    let u : (FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))ˣ :=
      ⟨(formIdeal D a₀ b₀ : _),
       FractionalIdeal.spanSingleton (nonZeroDivisors (quadOrder D))
           ((a₀ : FractionRing (quadOrder D))⁻¹) *
         (Ideal.map (orderConj D).toRingHom (formIdeal D a₀ b₀) : _),
       hfrac_inv,
       by rw [mul_comm]; exact hfrac_inv⟩
    exact ⟨ClassGroup.mk (FractionRing (quadOrder D)) u, u, rfl, rfl⟩
  -- Part 3: primitivity
  have hprim_I : IsPrimitiveIdeal D (formIdeal D a₀ b₀) := by
    intro m hm hle
    have hmem : βO ∈ Ideal.span {(m : quadOrder D)} := hle hβO_memI
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨r, hr⟩ := hmem
    obtain ⟨u, v, hrc⟩ := (horder_mem (r : ℂ)).mp r.2
    have hβeq : ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * β =
        (((m : ℤ) * u : ℤ) : ℂ) + (((m : ℤ) * v : ℤ) : ℂ) * β := by
      have hval := congr_arg Subtype.val hr
      change β = (m : ℂ) * (r : ℂ) at hval
      rw [hrc] at hval
      push_cast
      linear_combination hval
    have h1 := (linear_comb_beta_inj D b₀ hD.1 hβeq).2
    have hdvd : (m : ℤ) ∣ 1 := ⟨v, h1⟩
    have hm1 : m ∣ 1 := Int.ofNat_dvd.mp hdvd
    have := Nat.le_of_dvd zero_lt_one hm1
    omega
  -- Part 4: formRoot and norm formulas
  have hroot_eq : (formRoot D a₀ b₀ : ℂ) =
      (-(b₀ : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / (2 * (a₀ : ℂ)) := by
    rw [formRoot, dif_pos ⟨hD.1, ha₀⟩]
  have hβO_sq : βO ^ 2 = -((a₀ : quadOrder D) * (c₀ : quadOrder D)) - (b₀ : quadOrder D) * βO := by
    apply Subtype.ext
    simpa [βO] using hβ_sq
  have hpart4_all : ∀ m n : ℤ,
      ∃ ξ : quadOrder D,
        (ξ : ℂ) = (n : ℂ) * (a₀ : ℂ) + (m : ℂ) * β ∧
        (ξ : ℂ) = (a₀ : ℂ) * ((m : ℂ) * (formRoot D a₀ b₀ : ℂ) + (n : ℂ)) ∧
        ξ ∈ formIdeal D a₀ b₀ ∧
        Algebra.norm ℤ ξ = a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) ∧
        ξ * orderConj D ξ =
          ((a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) : ℤ) : quadOrder D) ∧
        Complex.normSq (ξ : ℂ) =
          ((a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) : ℤ) : ℝ) ∧
        ((a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) : ℤ) : ℝ) =
          (a₀ : ℝ) ^ 2 * ‖(m : ℂ) * (formRoot D a₀ b₀ : ℂ) + (n : ℂ)‖ ^ 2 := by
    intro m n
    let ξ : quadOrder D := (n : quadOrder D) * (a₀ : quadOrder D) + (m : quadOrder D) * βO
    have hξ1 : (ξ : ℂ) = (n : ℂ) * (a₀ : ℂ) + (m : ℂ) * β := by simp [ξ, βO]
    have hξ2 : (ξ : ℂ) = (a₀ : ℂ) * ((m : ℂ) * (formRoot D a₀ b₀ : ℂ) + (n : ℂ)) := by
      have ha₀c : (a₀ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ha₀)
      rw [hξ1, hroot_eq]
      dsimp [β]
      field_simp [ha₀c]
      ring
    have hξ_mem : ξ ∈ formIdeal D a₀ b₀ := (hform_mem ξ).mpr ⟨n, m, hξ1⟩
    have hξ_norm : Algebra.norm ℤ ξ = a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) := by
      rw [Algebra.norm_eq_matrix_det bO ξ, Matrix.det_fin_two]
      have hlm : ∀ i j : Fin 2, Algebra.leftMulMatrix bO ξ i j = bO.repr (ξ * bO j) i := by
        intro i j
        change LinearMap.toMatrix bO bO (Algebra.lmul ℤ (quadOrder D) ξ) i j = _
        rw [LinearMap.toMatrix_apply]
        rfl
      have h0 : ξ * bO 0 = (n * a₀) • bO 0 + m • bO 1 := by
        rw [hbO0, hbO1, mul_one]
        simp [ξ, zsmul_eq_mul]
      have h1 : ξ * bO 1 = (-(m * a₀ * c₀)) • bO 0 + (n * a₀ - m * b₀) • bO 1 := by
        rw [hbO0, hbO1]
        simp only [ξ, zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_mul, Int.cast_sub]
        linear_combination (m : quadOrder D) * hβO_sq
      have hm00 : Algebra.leftMulMatrix bO ξ 0 0 = n * a₀ := by
        rw [hlm, h0, map_add, map_zsmul, map_zsmul, bO.repr_self, bO.repr_self]
        simp
      have hm10 : Algebra.leftMulMatrix bO ξ 1 0 = m := by
        rw [hlm, h0, map_add, map_zsmul, map_zsmul, bO.repr_self, bO.repr_self]
        simp
      have hm01 : Algebra.leftMulMatrix bO ξ 0 1 = -(m * a₀ * c₀) := by
        rw [hlm, h1, map_add, map_zsmul, map_zsmul, bO.repr_self, bO.repr_self]
        simp
      have hm11 : Algebra.leftMulMatrix bO ξ 1 1 = n * a₀ - m * b₀ := by
        rw [hlm, h1, map_add, map_zsmul, map_zsmul, bO.repr_self, bO.repr_self]
        simp
      rw [hm00, hm11, hm01, hm10]
      ring
    have hξ_conj : ξ * orderConj D ξ =
        ((a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) : ℤ) : quadOrder D) := by
      have hconj : orderConj D ξ =
          (n : quadOrder D) * (a₀ : quadOrder D) + (m : quadOrder D) * βbarO := by
        simp [ξ, βbarO]
      rw [hconj]
      dsimp [ξ]
      push_cast
      linear_combination (n : quadOrder D) * (a₀ : quadOrder D) * (m : quadOrder D) * hβ_add_bar +
        (m : quadOrder D) ^ 2 * hβ_mul_bar
    have hξ_normSq : Complex.normSq (ξ : ℂ) =
        ((a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) : ℤ) : ℝ) := by
      apply Complex.ofReal_injective
      rw [← Complex.mul_conj]
      have hval := congr_arg Subtype.val hξ_conj
      simpa [orderConj] using hval
    have hξ_abs : ((a₀ * (a₀ * n ^ 2 - b₀ * n * m + c₀ * m ^ 2) : ℤ) : ℝ) =
        (a₀ : ℝ) ^ 2 * ‖(m : ℂ) * (formRoot D a₀ b₀ : ℂ) + (n : ℂ)‖ ^ 2 := by
      rw [← hξ_normSq, Complex.normSq_eq_norm_sq, hξ2, norm_mul, mul_pow]
      congr 1
      rw [Complex.norm_intCast, sq_abs]
    exact ⟨ξ, hξ1, hξ2, hξ_mem, hξ_norm, hξ_conj, hξ_normSq, hξ_abs⟩
  -- Part 5: trivial class reduced forms for D > 4
  have hpart5 : 4 < D →
      (4 ∣ D →
        IsReducedForm D 1 0 ((D : ℤ) / 4) ∧
        formIdeal D 1 0 = ⊤ ∧
        RepresentsPicClass D (formIdeal D 1 0) 1 ∧
        (formRoot D 1 0).im = Real.sqrt D / 2) ∧
      (D % 4 = 3 →
        IsReducedForm D 1 1 (((D : ℤ) + 1) / 4) ∧
        formIdeal D 1 1 = ⊤ ∧
        RepresentsPicClass D (formIdeal D 1 1) 1 ∧
        (formRoot D 1 1).im = Real.sqrt D / 2) := by
    intro hD4
    constructor
    · intro h4
      have hmod0 : Int.ModEq 2 (-(0 : ℤ)) (D : ℤ) := by
        change (-(0 : ℤ)) % 2 = (D : ℤ) % 2
        omega
      have htop0 : formIdeal D 1 0 = ⊤ := formIdeal_one_eq_top D 0 hmod0
      refine ⟨?_, htop0, ?_, ?_⟩
      · refine ⟨by omega, by omega, by simp, by norm_num, by omega, fun _ => by norm_num⟩
      · rw [htop0]; exact representsPicClass_top_one D
      · change ((formRoot D 1 0 : ℂ)).im = Real.sqrt D / 2
        rw [formRoot, dif_pos ⟨hD.1, zero_lt_one⟩]
        simp [div_eq_mul_inv]
    · intro h3
      have hmod1 : Int.ModEq 2 (-(1 : ℤ)) (D : ℤ) := by
        change (-(1 : ℤ)) % 2 = (D : ℤ) % 2
        omega
      have htop1 : formIdeal D 1 1 = ⊤ := formIdeal_one_eq_top D 1 hmod1
      refine ⟨?_, htop1, ?_, ?_⟩
      · refine ⟨by omega, by omega, by simp, by norm_num, by omega, fun _ => by norm_num⟩
      · rw [htop1]; exact representsPicClass_top_one D
      · change ((formRoot D 1 1 : ℂ)).im = Real.sqrt D / 2
        rw [formRoot, dif_pos ⟨hD.1, zero_lt_one⟩]
        simp [div_eq_mul_inv]
  exact ⟨⟨hmod, horder_mem, hform_mem, ⟨bI, hbI_spec⟩, hnorm_I⟩,
    ⟨hmul_conj, hinv_I, hfrac_inv⟩,
    hprim_I,
    ⟨hroot_eq, hpart4_all⟩,
    hpart5⟩

end Cl3DhN2Lattice
end
