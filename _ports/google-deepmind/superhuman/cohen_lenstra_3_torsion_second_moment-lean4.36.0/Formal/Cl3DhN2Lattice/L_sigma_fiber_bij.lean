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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.L_syzygy_a
import Formal.Cl3DhN2Lattice.L_syzygy_b
import Formal.Cl3DhN2Lattice.L_local_order_membership

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma quad_smul_cancel {F : Type*} [Field F] {a : F} {c : F} (hc : c ≠ 0)
    {ξ η : QuadraticAlgebra F a 0} (h : c • ξ = c • η) : ξ = η := by
  ext
  · exact mul_left_cancel₀ hc (by simpa using congr_arg QuadraticAlgebra.re h)
  · exact mul_left_cancel₀ hc (by simpa using congr_arg QuadraticAlgebra.im h)

private lemma padicInt_coe_inj {p : ℕ} [Fact p.Prime] {a b : PadicInt p}
    (h : (a : Padic p) = (b : Padic p)) : a = b := by
  rcases a with ⟨va, ha⟩
  rcases b with ⟨vb, hb⟩
  change va = vb at h
  subst h
  rfl

private lemma padicInt_coe_two (p : ℕ) [Fact p.Prime] :
    ((2 : PadicInt p) : Padic p) = 2 := by
  have h1 : (((1 : PadicInt p) + 1 : PadicInt p) : Padic p) = (1 : Padic p) + 1 := by simp
  rw [one_add_one_eq_two, one_add_one_eq_two] at h1
  exact h1

private lemma isUnit_of_mul_one {R : Type*} [CommRing R] (a b : R) (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm, h]⟩, rfl⟩

private lemma syzygy_cast_mul {F : Type*} [Field F] {D₁ D₂ : F} (hD : D₁ = D₂)
    (a b : SyzygyAlgebra D₁) :
    (⟨(a * b).re, (a * b).im⟩ : SyzygyAlgebra D₂) =
      (⟨a.re, a.im⟩ : SyzygyAlgebra D₂) * ⟨b.re, b.im⟩ := by
  subst hD
  rfl

private lemma syzygy_cast_smul {F : Type*} [Field F] {D₁ D₂ : F} (hD : D₁ = D₂)
    (c : F) (a : SyzygyAlgebra D₁) :
    (⟨(c • a).re, (c • a).im⟩ : SyzygyAlgebra D₂) = c • (⟨a.re, a.im⟩ : SyzygyAlgebra D₂) := by
  subst hD
  rfl

private lemma syzygy_cast_conj {F : Type*} [Field F] {D₁ D₂ : F} (hD : D₁ = D₂)
    (a : SyzygyAlgebra D₁) :
    (⟨(syzygyConj a).re, (syzygyConj a).im⟩ : SyzygyAlgebra D₂) =
      syzygyConj (⟨a.re, a.im⟩ : SyzygyAlgebra D₂) := by
  subst hD
  rfl

private lemma syzygy_cast_norm {F : Type*} [Field F] {D₁ D₂ : F} (hD : D₁ = D₂)
    (a : SyzygyAlgebra D₁) :
    syzygyNorm (⟨a.re, a.im⟩ : SyzygyAlgebra D₂) = syzygyNorm a := by
  subst hD
  rfl

private lemma localQuadNorm_eq_syzygyNorm {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z : localQuadAlg p D) : localQuadNorm z = syzygyNorm z := by
  simp [localQuadNorm, syzygyNorm, syzygyConj]
  ring

private lemma mul_localQuadConj {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z : localQuadAlg p D) :
    z * localQuadConj z = (localQuadNorm z) • (1 : localQuadAlg p D) := by
  have h1r : (1 : localQuadAlg p D).re = 1 := rfl
  have h1i : (1 : localQuadAlg p D).im = 0 := rfl
  ext <;> simp [localQuadConj, localQuadNorm, h1r, h1i] <;> ring

private lemma localQuadConj_conj {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z : localQuadAlg p D) : localQuadConj (localQuadConj z) = z := by
  ext <;> simp [localQuadConj]

private lemma localQuadConj_mul {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z w : localQuadAlg p D) :
    localQuadConj (z * w) = localQuadConj z * localQuadConj w := by
  ext
  · simp [localQuadConj]
  · simp [localQuadConj]; ring

private lemma localQuadConj_smul {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (c : Padic p) (z : localQuadAlg p D) :
    localQuadConj (c • z) = c • localQuadConj z := by
  ext <;> simp [localQuadConj]

private lemma localQuadNorm_mul {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z w : localQuadAlg p D) :
    localQuadNorm (z * w) = localQuadNorm z * localQuadNorm w := by
  simp [localQuadNorm]
  ring

private lemma localQuadNorm_smul {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (c : Padic p) (z : localQuadAlg p D) :
    localQuadNorm (c • z) = c ^ 2 * localQuadNorm z := by
  simp [localQuadNorm]
  ring

private lemma localQuadNorm_conj {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z : localQuadAlg p D) :
    localQuadNorm (localQuadConj z) = localQuadNorm z := by
  simp [localQuadNorm, localQuadConj]

private lemma padicInt_not_isUnit_p (p : ℕ) [Fact p.Prime] : ¬ IsUnit (p : PadicInt p) := by
  intro h
  have h1 : ‖(p : PadicInt p)‖ = 1 := PadicInt.isUnit_iff.mp h
  rw [PadicInt.norm_p] at h1
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hmul : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  rw [h1, mul_one] at hmul
  linarith

private lemma localFundDisc_ne_zero (p : ℕ) [Fact p.Prime] {D : PadicInt p}
    (hD : D ∈ localFundDisc p) : D ≠ 0 := by
  intro h0
  subst h0
  unfold localFundDisc at hD
  split_ifs at hD with hp2
  · subst hp2
    have hnu : ¬ IsUnit (2 : PadicInt 2) := by
      simpa using padicInt_not_isUnit_p 2
    rcases hD with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
    · exact hnu (isUnit_of_mul_one (2 : PadicInt 2) (-(1 + 2 * m)) (by linear_combination hm))
    · have h4 : (4 : PadicInt 2) * (1 + 4 * m) = 0 := by linear_combination -hm
      have h1 : 1 + 4 * m = 0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
      exact hnu (isUnit_of_mul_one (2 : PadicInt 2) (-2 * m) (by linear_combination -h1))
    · have h8 : (8 : PadicInt 2) * (1 + 2 * m) = 0 := by linear_combination -hm
      have h1 : 1 + 2 * m = 0 := (mul_eq_zero.mp h8).resolve_left (by norm_num)
      exact hnu (isUnit_of_mul_one (2 : PadicInt 2) (-m) (by linear_combination -h1))
  · exact hD (dvd_zero _)

private lemma padicInt_isUnit_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (D : PadicInt p) (hD : D ∈ localFundDisc p) : IsUnit (2 : PadicInt p) := by
  have hmem := (((localOrder_mem_iff p D hD).2.1.1 1 0).1 hp).1
  rcases hmem with ⟨ξ, hξ⟩
  have h1r : (1 : localQuadAlg p D).re = 1 := rfl
  have hre := congr_arg QuadraticAlgebra.re hξ
  simp [localOrderToAlg, localOmega, localQuadGen, hp, h1r] at hre
  apply isUnit_of_mul_one (2 : PadicInt p) ξ.re
  apply padicInt_coe_inj
  simp [padicInt_coe_two, hre]

private lemma localOrderToAlg_eq_half (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (ξ : localMaxOrder p D) :
    localOrderToAlg p D ξ =
      ⟨((2 * ξ.re + localOrderTraceCoeff p D * ξ.im : PadicInt p) : Padic p) / 2,
       ((if p = 2 then ξ.im else 2 * ξ.im : PadicInt p) : Padic p) / 2⟩ := by
  by_cases hp2 : p = 2
  · by_cases h3 : ∃ k : PadicInt p, D = 3 + 4 * k
    · ext
      · simp [localOrderToAlg, localOmega, localOrderTraceCoeff, hp2, h3, padicInt_coe_two]; ring
      · simp [localOrderToAlg, localOmega, localOrderTraceCoeff, hp2, h3, div_eq_mul_inv]
    · ext
      · simp [localOrderToAlg, localOmega, localOrderTraceCoeff, hp2, h3, padicInt_coe_two]
      · simp [localOrderToAlg, localOmega, localOrderTraceCoeff, hp2, h3, div_eq_mul_inv]
  · ext <;> simp [localOrderToAlg, localOmega, localOrderTraceCoeff, hp2, padicInt_coe_two] <;> ring

private lemma localOrderToAlg_gamma (p k : ℕ) [Fact p.Prime] (D x₀ : PadicInt p)
    (hD : D ∈ localFundDisc p) :
    localOrderToAlg p D (localGamma p k D x₀) =
      ⟨(localR p k D x₀ : Padic p) / 2, ((p ^ k : ℕ) : Padic p) / 2⟩ := by
  rw [localOrderToAlg_eq_half]
  unfold localGamma localY0 localR localOrderTraceCoeff
  by_cases hp2 : p = 2
  · subst hp2
    by_cases h3 : ∃ m : PadicInt 2, D = 3 + 4 * m
    · ext <;> simp [h3, padicInt_coe_two]
    · ext <;> simp [h3, padicInt_coe_two]
  · have h2u : IsUnit (2 : PadicInt p) := padicInt_isUnit_two p hp2 D hD
    have hmul : (2 : PadicInt p) * (Ring.inverse (2 : PadicInt p) * (p : PadicInt p) ^ k) =
        (p : PadicInt p) ^ k := by
      rw [← mul_assoc, Ring.mul_inverse_cancel (2 : PadicInt p) h2u, one_mul]
    ext
    · simp [hp2, padicInt_coe_two]
    · simp [hp2, hmul]

private lemma localOrderToAlg_conj (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (ξ : localMaxOrder p D) :
    localOrderToAlg p D (localOrderConj p D ξ) = localQuadConj (localOrderToAlg p D ξ) := by
  rw [localOrderToAlg_eq_half, localOrderToAlg_eq_half]
  by_cases hp2 : p = 2
  · ext <;> (simp [localOrderConj, localQuadConj, hp2, padicInt_coe_two]; ring)
  · ext <;> (simp [localOrderConj, localQuadConj, hp2, padicInt_coe_two]; ring)

private lemma localOrderToAlg_smul (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (c : PadicInt p) (ξ : localMaxOrder p D) :
    localOrderToAlg p D (c • ξ) = (c : Padic p) • localOrderToAlg p D ξ := by
  rw [localOrderToAlg_eq_half, localOrderToAlg_eq_half]
  by_cases hp2 : p = 2
  · ext <;> (simp [hp2, padicInt_coe_two]; ring)
  · ext
    · simp [hp2, padicInt_coe_two]; ring
    · simp [hp2, padicInt_coe_two]

private lemma localOrderConj_smul (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (c : PadicInt p) (ξ : localMaxOrder p D) :
    localOrderConj p D (c • ξ) = c • localOrderConj p D ξ := by
  ext
  · simp [localOrderConj]; ring
  · simp [localOrderConj]

private lemma localOrder_p_dvd_iff (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (β : localMaxOrder p D) :
    (p : localMaxOrder p D) ∣ β ↔ (p : PadicInt p) ∣ β.re ∧ (p : PadicInt p) ∣ β.im := by
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨⟨ξ.re, by simp⟩, ⟨ξ.im, by simp⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, b⟩, by ext <;> simp [ha, hb]⟩

private lemma localOrder_p_dvd_iff_alg (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (β : localMaxOrder p D) :
    (p : localMaxOrder p D) ∣ β ↔
      ∃ ξ ∈ localMaxOrderSet p D,
        localOrderToAlg p D β = (p : localQuadAlg p D) * ξ := by
  obtain ⟨hinj, ⟨φ, hφ⟩, _⟩ := (localOrder_mem_iff p D hD).1
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨localOrderToAlg p D a, ⟨a, rfl⟩, ?_⟩
    rw [← hφ, map_mul, map_natCast, hφ]
  · rintro ⟨_, ⟨a, rfl⟩, h⟩
    refine ⟨a, hinj ?_⟩
    rw [h, ← hφ ((p : localMaxOrder p D) * a), map_mul, map_natCast, hφ]

private lemma isClopen_dvd_padicInt {p : ℕ} [Fact p.Prime] {c : PadicInt p} (hc : c ≠ 0) :
    IsClopen {a : PadicInt p | c ∣ a} := by
  refine ⟨?_, ?_⟩
  · have heq : {a : PadicInt p | c ∣ a} = (fun b : PadicInt p => c * b) '' Set.univ := by
      ext a
      simp [dvd_def, eq_comm]
    rw [heq]
    exact (isCompact_univ.image (continuous_const.mul continuous_id)).isClosed
  · rw [Metric.isOpen_iff]
    intro a ha
    refine ⟨‖c‖, norm_pos_iff.mpr hc, ?_⟩
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hxa : ‖x - a‖ ≤ ‖c‖ := hx.le
    have hxa' : ‖((x - a : PadicInt p) : Padic p)‖ ≤ ‖(c : Padic p)‖ := by
      rwa [PadicInt.norm_def, PadicInt.norm_def] at hxa
    have hcQ : (c : Padic p) ≠ 0 := fun h0 => hc (padicInt_coe_inj (by simpa using h0))
    have hq : ‖((x - a : PadicInt p) : Padic p) / (c : Padic p)‖ ≤ 1 := by
      rw [norm_div]
      exact div_le_one_of_le₀ hxa' (norm_nonneg _)
    let b : PadicInt p := ⟨((x - a : PadicInt p) : Padic p) / (c : Padic p), hq⟩
    have hcb : c * b = x - a := by
      apply padicInt_coe_inj
      change (c : Padic p) * (((x - a : PadicInt p) : Padic p) / (c : Padic p)) =
        ((x - a : PadicInt p) : Padic p)
      exact mul_div_cancel₀ _ hcQ
    have hdvd : c ∣ x - a := ⟨b, hcb.symm⟩
    simpa using dvd_add hdvd ha

private lemma exists_smul_eq_iff {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (c : PadicInt p) (η : localMaxOrder p D) :
    (∃ α : localMaxOrder p D, c • α = η) ↔ c ∣ η.re ∧ c ∣ η.im := by
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨⟨α.re, by simp⟩, ⟨α.im, by simp⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, b⟩, by ext <;> simp [ha, hb]⟩

private lemma exists_smul_eq_and_not_p_dvd_iff {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    {c : PadicInt p} (hc : c ≠ 0) (η : localMaxOrder p D) :
    (∃ β : localMaxOrder p D, c • β = η ∧ ¬ ((p : localMaxOrder p D) ∣ β)) ↔
      (c ∣ η.re ∧ c ∣ η.im) ∧ ¬ (c * (p : PadicInt p) ∣ η.re ∧ c * (p : PadicInt p) ∣ η.im) := by
  constructor
  · rintro ⟨β, rfl, hnd⟩
    refine ⟨⟨⟨β.re, by simp⟩, ⟨β.im, by simp⟩⟩, ?_⟩
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    apply hnd
    rw [localOrder_p_dvd_iff]
    refine ⟨⟨a, mul_left_cancel₀ hc ?_⟩, ⟨b, mul_left_cancel₀ hc ?_⟩⟩
    · simpa [mul_assoc] using ha
    · simpa [mul_assoc] using hb
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hnd⟩
    refine ⟨⟨a, b⟩, by ext <;> simp [ha, hb], ?_⟩
    rw [localOrder_p_dvd_iff]
    rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    apply hnd
    have ha'' : a = (p : PadicInt p) * a' := ha'
    have hb'' : b = (p : PadicInt p) * b' := hb'
    exact ⟨⟨a', by rw [ha, ha'', mul_assoc]⟩, ⟨b', by rw [hb, hb'', mul_assoc]⟩⟩

private lemma isClopen_preimage_localFiberSet (p k : ℕ) [Fact p.Prime] (D : PadicInt p)
    (γ : localMaxOrder p D) {y z : PadicInt p} (hy : y ≠ 0) (hz : z ≠ 0) :
    IsClopen ((localOrderEquiv p D) ⁻¹' localFiberSet p k D γ y z) := by
  have hpne : (p : PadicInt p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hzp : z * (p : PadicInt p) ≠ 0 := mul_ne_zero hz hpne
  have hy2p : y ^ 2 * (p : PadicInt p) ≠ 0 := mul_ne_zero hy2 hpne
  have hcont_mul : ∀ (g h : (Fin 2 → PadicInt p) → localMaxOrder p D),
      Continuous (fun v => (g v).re) → Continuous (fun v => (g v).im) →
      Continuous (fun v => (h v).re) → Continuous (fun v => (h v).im) →
      Continuous (fun v => (g v * h v).re) ∧ Continuous (fun v => (g v * h v).im) := by
    intro g h hgr hgi hhr hhi
    constructor
    · have : (fun v => (g v * h v).re) = fun v =>
          (g v).re * (h v).re + (-(localOrderNormCoeff p D)) * ((g v).im * (h v).im) := by
        ext v; simp; ring
      rw [this]
      exact (hgr.mul hhr).add (continuous_const.mul (hgi.mul hhi))
    · have : (fun v => (g v * h v).im) = fun v =>
          (g v).re * (h v).im + (g v).im * (h v).re +
            localOrderTraceCoeff p D * ((g v).im * (h v).im) := by
        ext v; simp; ring
      rw [this]
      exact ((hgr.mul hhi).add (hgi.mul hhr)).add (continuous_const.mul (hgi.mul hhi))
  have hconj_re : Continuous (fun v : Fin 2 → PadicInt p =>
      (localOrderConj p D ⟨v 0, v 1⟩).re) :=
    (continuous_apply 0).add (continuous_const.mul (continuous_apply 1))
  have hconj_im : Continuous (fun v : Fin 2 → PadicInt p =>
      (localOrderConj p D ⟨v 0, v 1⟩).im) :=
    (continuous_apply 1).neg
  let f₁ : (Fin 2 → PadicInt p) → localMaxOrder p D :=
    fun v => localOrderConj p D ⟨v 0, v 1⟩ * γ
  let f₂ : (Fin 2 → PadicInt p) → localMaxOrder p D :=
    fun v => (⟨v 0, v 1⟩ : localMaxOrder p D) * γ
  let f₃ : (Fin 2 → PadicInt p) → localMaxOrder p D :=
    fun v => localOrderConj p D ⟨v 0, v 1⟩ * γ ^ 2
  obtain ⟨hre₁, him₁⟩ := hcont_mul _ _ hconj_re hconj_im continuous_const continuous_const
  obtain ⟨hre₂, him₂⟩ := hcont_mul (fun v => ⟨v 0, v 1⟩) (fun _ => γ)
    (continuous_apply 0) (continuous_apply 1) continuous_const continuous_const
  obtain ⟨hre₃, him₃⟩ := hcont_mul _ (fun _ => γ ^ 2)
    hconj_re hconj_im continuous_const continuous_const
  have hf_clopen : ∀ (c : PadicInt p), c ≠ 0 →
      ∀ (g : (Fin 2 → PadicInt p) → localMaxOrder p D),
        Continuous (fun v => (g v).re) → Continuous (fun v => (g v).im) →
        IsClopen {v : Fin 2 → PadicInt p | c ∣ (g v).re ∧ c ∣ (g v).im} := by
    intro c hc g hre him
    exact ((isClopen_dvd_padicInt hc).preimage hre).inter ((isClopen_dvd_padicInt hc).preimage him)
  let base : Set (Fin 2 → PadicInt p) :=
    {v | y ∣ (f₁ v).re ∧ y ∣ (f₁ v).im} ∩
    {v | z ∣ (f₂ v).re ∧ z ∣ (f₂ v).im} ∩
    {v | y ^ 2 ∣ (f₃ v).re ∧ y ^ 2 ∣ (f₃ v).im}
  have hbase : IsClopen base :=
    ((hf_clopen y hy f₁ hre₁ him₁).inter (hf_clopen z hz f₂ hre₂ him₂)).inter
      (hf_clopen (y ^ 2) hy2 f₃ hre₃ him₃)
  by_cases hk : 1 ≤ k
  · by_cases hpD : (p : PadicInt p) ∣ D
    · by_cases hsq : ¬ ((p : PadicInt p) ^ 2 ∣ y) ∧ ¬ ((p : PadicInt p) ^ 2 ∣ z)
      · suffices (localOrderEquiv p D) ⁻¹' localFiberSet p k D γ y z = base by
          rw [this]; exact hbase
        ext v
        have hv : localOrderEquiv p D v = ⟨v 0, v 1⟩ := rfl
        simp only [Set.mem_preimage, hv, localFiberSet, Set.mem_ofPred_eq, base, Set.mem_inter_iff,
          f₁, f₂, f₃]
        constructor
        · rintro ⟨α₂, β₁, β₂, h1, h2, h3, _⟩
          exact ⟨⟨(exists_smul_eq_iff y _).mp ⟨α₂, h1⟩, (exists_smul_eq_iff z _).mp ⟨β₁, h2⟩⟩,
            (exists_smul_eq_iff (y ^ 2) _).mp ⟨β₂, h3⟩⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          obtain ⟨α₂, hα₂⟩ := (exists_smul_eq_iff y _).mpr h1
          obtain ⟨β₁, hβ₁⟩ := (exists_smul_eq_iff z _).mpr h2
          obtain ⟨β₂, hβ₂⟩ := (exists_smul_eq_iff (y ^ 2) _).mpr h3
          exact ⟨α₂, β₁, β₂, hα₂, hβ₁, hβ₂, fun _ => ⟨fun _ => hsq, fun h => absurd hpD h⟩⟩
      · suffices (localOrderEquiv p D) ⁻¹' localFiberSet p k D γ y z = ∅ by
          rw [this]; exact isClopen_empty
        ext v
        simp only [Set.mem_preimage, localFiberSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨_, _, _, _, _, _, hcond⟩
        exact hsq ((hcond hk).1 hpD)
    · suffices (localOrderEquiv p D) ⁻¹' localFiberSet p k D γ y z =
          base ∩
          {v | z * (p : PadicInt p) ∣ (f₂ v).re ∧ z * (p : PadicInt p) ∣ (f₂ v).im}ᶜ ∩
          {v | y ^ 2 * (p : PadicInt p) ∣ (f₃ v).re ∧ y ^ 2 * (p : PadicInt p) ∣ (f₃ v).im}ᶜ by
        rw [this]
        exact (hbase.inter (hf_clopen _ hzp f₂ hre₂ him₂).compl).inter
          (hf_clopen _ hy2p f₃ hre₃ him₃).compl
      ext v
      have hv : localOrderEquiv p D v = ⟨v 0, v 1⟩ := rfl
      simp only [Set.mem_preimage, hv, localFiberSet, Set.mem_ofPred_eq, base, Set.mem_inter_iff,
        Set.mem_compl_iff, f₁, f₂, f₃]
      constructor
      · rintro ⟨α₂, β₁, β₂, h1, h2, h3, hcond⟩
        obtain ⟨hnb1, hnb2⟩ := (hcond hk).2 hpD
        have h1' := (exists_smul_eq_iff y _).mp ⟨α₂, h1⟩
        have h2' := (exists_smul_eq_and_not_p_dvd_iff hz _).mp ⟨β₁, h2, hnb1⟩
        have h3' := (exists_smul_eq_and_not_p_dvd_iff hy2 _).mp ⟨β₂, h3, hnb2⟩
        exact ⟨⟨⟨⟨h1', h2'.1⟩, h3'.1⟩, h2'.2⟩, h3'.2⟩
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, hnb1⟩, hnb2⟩
        obtain ⟨α₂, hα₂⟩ := (exists_smul_eq_iff y _).mpr h1
        obtain ⟨β₁, hβ₁, hnd1⟩ := (exists_smul_eq_and_not_p_dvd_iff hz _).mpr ⟨h2, hnb1⟩
        obtain ⟨β₂, hβ₂, hnd2⟩ := (exists_smul_eq_and_not_p_dvd_iff hy2 _).mpr ⟨h3, hnb2⟩
        exact ⟨α₂, β₁, β₂, hα₂, hβ₁, hβ₂, fun _ =>
          ⟨fun h => absurd h hpD, fun _ => ⟨hnd1, hnd2⟩⟩⟩
  · suffices (localOrderEquiv p D) ⁻¹' localFiberSet p k D γ y z = base by
      rw [this]; exact hbase
    ext v
    have hv : localOrderEquiv p D v = ⟨v 0, v 1⟩ := rfl
    simp only [Set.mem_preimage, hv, localFiberSet, Set.mem_ofPred_eq, base, Set.mem_inter_iff,
      f₁, f₂, f₃]
    constructor
    · rintro ⟨α₂, β₁, β₂, h1, h2, h3, _⟩
      exact ⟨⟨(exists_smul_eq_iff y _).mp ⟨α₂, h1⟩, (exists_smul_eq_iff z _).mp ⟨β₁, h2⟩⟩,
        (exists_smul_eq_iff (y ^ 2) _).mp ⟨β₂, h3⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨α₂, hα₂⟩ := (exists_smul_eq_iff y _).mpr h1
      obtain ⟨β₁, hβ₁⟩ := (exists_smul_eq_iff z _).mpr h2
      obtain ⟨β₂, hβ₂⟩ := (exists_smul_eq_iff (y ^ 2) _).mpr h3
      exact ⟨α₂, β₁, β₂, hα₂, hβ₁, hβ₂, fun h => absurd h hk⟩

private lemma localFiberSet_smul_unit (p k : ℕ) [Fact p.Prime] (D : PadicInt p)
    (γ : localMaxOrder p D) (y z : PadicInt p)
    (u : (PadicInt p)ˣ) {α₁ : localMaxOrder p D}
    (h : α₁ ∈ localFiberSet p k D γ y z) :
    (u : PadicInt p) • α₁ ∈ localFiberSet p k D γ y z := by
  obtain ⟨α₂, β₁, β₂, h1, h2, h3, hcond⟩ := h
  refine ⟨(u : PadicInt p) • α₂, (u : PadicInt p) • β₁, (u : PadicInt p) • β₂, ?_, ?_, ?_, ?_⟩
  · rw [smul_smul, mul_comm, ← smul_smul, h1, localOrderConj_smul, smul_mul_assoc]
  · rw [smul_smul, mul_comm, ← smul_smul, h2, smul_mul_assoc]
  · rw [smul_smul, mul_comm, ← smul_smul, h3, localOrderConj_smul, smul_mul_assoc]
  · intro hk
    obtain ⟨hd, hnd⟩ := hcond hk
    refine ⟨hd, fun hpD => ?_⟩
    obtain ⟨hnb1, hnb2⟩ := hnd hpD
    constructor
    · rintro ⟨ξ, hξ⟩
      apply hnb1
      refine ⟨((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) • ξ, ?_⟩
      have h' := congr_arg (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) • ·) hξ
      rw [smul_smul, Units.inv_mul, one_smul, ← mul_smul_comm] at h'
      exact h'
    · rintro ⟨ξ, hξ⟩
      apply hnb2
      refine ⟨((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) • ξ, ?_⟩
      have h' := congr_arg (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) • ·) hξ
      rw [smul_smul, Units.inv_mul, one_smul, ← mul_smul_comm] at h'
      exact h'

theorem localValidSet_fiber_bijection
    (p k : ℕ) [Fact p.Prime] (D : PadicInt p) (hD : D ∈ localFundDisc p)
    (x₀ y z : PadicInt p) (hy : y ≠ 0) (hz : z ≠ 0)
    (hN : localOrderNorm p D (localGamma p k D x₀) = y * z) :
    (IsCompact ((localOrderEquiv p D) ⁻¹'
        (localFiberSet p k D (localGamma p k D x₀) y z)) ∧
      IsOpen ((localOrderEquiv p D) ⁻¹'
        (localFiberSet p k D (localGamma p k D x₀) y z)) ∧
      ∀ u : (PadicInt p)ˣ, ∀ α₁ : localMaxOrder p D,
        (u : PadicInt p) • α₁ ∈ localFiberSet p k D (localGamma p k D x₀) y z ↔
          α₁ ∈ localFiberSet p k D (localGamma p k D x₀) y z) ∧
    (∃ E : Finset (PadicInt p), E.card ≤ 3 ∧
      ∀ y₁ : PadicInt p, y₁ ∉ E →
        ∃ f : (Fin 4 → PadicInt p) → PadicInt p,
          (∀ x ∈ {x ∈ localValidOpen p k |
              syzygyPhi ((p ^ k : ℕ) : Padic p) (fun i => (x i : Padic p)) =
                ![(D : Padic p), (localR p k D x₀ : Padic p), (y : Padic p),
                  ((if p = 2 then y₁ else 2 * y₁ : PadicInt p) : Padic p)]},
            localOrderToAlg p D ⟨f x, y₁⟩ =
              ⟨(syzygyAlpha1 (fun i => (x i : Padic p)) ((p ^ k : ℕ) : Padic p)).re,
               (syzygyAlpha1 (fun i => (x i : Padic p)) ((p ^ k : ℕ) : Padic p)).im⟩) ∧
          Set.BijOn f
            {x ∈ localValidOpen p k |
              syzygyPhi ((p ^ k : ℕ) : Padic p) (fun i => (x i : Padic p)) =
                ![(D : Padic p), (localR p k D x₀ : Padic p), (y : Padic p),
                  ((if p = 2 then y₁ else 2 * y₁ : PadicInt p) : Padic p)]}
            {x₁ : PadicInt p |
              localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ∧
              (⟨x₁, y₁⟩ : localMaxOrder p D) ∈
                localFiberSet p k D (localGamma p k D x₀) y z ∧
              localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) =
                ((y ^ 2 * z : PadicInt p) : Padic p)}) := by
  classical
  constructor
  · have hcl : IsClopen ((localOrderEquiv p D) ⁻¹'
        (localFiberSet p k D (localGamma p k D x₀) y z)) :=
      isClopen_preimage_localFiberSet p k D (localGamma p k D x₀) hy hz
    refine ⟨hcl.isClosed.isCompact, hcl.isOpen, fun u α₁ => ?_⟩
    refine ⟨fun h => ?_, localFiberSet_smul_unit p k D _ y z u⟩
    have h' := localFiberSet_smul_unit p k D (localGamma p k D x₀) y z u⁻¹ h
    rwa [smul_smul, Units.inv_mul, one_smul] at h'
  · set γ : localMaxOrder p D := localGamma p k D x₀
    set r : PadicInt p := localR p k D x₀
    set s : Padic p := ((p ^ k : ℕ) : Padic p)
    set yQ : Padic p := (y : Padic p)
    set zQ : Padic p := (z : Padic p)
    set DQ : Padic p := (D : Padic p)
    set rQ : Padic p := (r : Padic p)
    set Γ : localQuadAlg p D := localOrderToAlg p D γ
    have hs : s ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
    have hyQ : yQ ≠ 0 := fun h0 => hy (padicInt_coe_inj (by simpa [yQ] using h0))
    have hzQ : zQ ≠ 0 := fun h0 => hz (padicInt_coe_inj (by simpa [zQ] using h0))
    have hDne : D ≠ 0 := localFundDisc_ne_zero p hD
    have hDQ : DQ ≠ 0 := fun h0 => hDne (padicInt_coe_inj (by simpa [DQ] using h0))
    have hcoe_y2 : ((y ^ 2 : PadicInt p) : Padic p) = yQ ^ 2 := by simp [yQ]
    have hcoe_y2z : ((y ^ 2 * z : PadicInt p) : Padic p) = yQ ^ 2 * zQ := by simp [yQ, zQ]
    obtain ⟨hinj, ⟨φ, hφ⟩, _, _, _, hnorm_eq, _⟩ := (localOrder_mem_iff p D hD).1
    have htoAlg_mul : ∀ a b : localMaxOrder p D,
        localOrderToAlg p D (a * b) = localOrderToAlg p D a * localOrderToAlg p D b := by
      intro a b
      rw [← hφ, ← hφ, ← hφ, map_mul]
    have htoAlg_sq : ∀ a : localMaxOrder p D,
        localOrderToAlg p D (a ^ 2) = (localOrderToAlg p D a) ^ 2 := by
      intro a
      rw [← hφ, ← hφ, map_pow]
    have hΓ_eq : Γ = ⟨rQ / 2, s / 2⟩ := localOrderToAlg_gamma p k D x₀ hD
    have hNΓ : localQuadNorm Γ = yQ * zQ := by
      have h := hnorm_eq γ.re γ.im
      change localQuadNorm Γ = ((localOrderNorm p D γ : PadicInt p) : Padic p) at h
      rw [hN] at h
      simpa [yQ, zQ] using h
    have hval_pk : padicValNat p (p ^ k) = k := by
      first
        | (change ((p ^ k).factorization p = k); rw [Nat.factorization_pow]; simp; done)
        | (change ((p ^ k).factorization p = k); rw [Nat.factorization_pow]; simp [Nat.Prime.factorization_self]; done)
        | (change ((p ^ k).factorization p = k); rw [Nat.factorization_pow]; simp [Nat.factorization_self]; done)
        | (change ((p ^ k).factorization p = k); rw [Nat.factorization_pow]; simp [Nat.Prime.factorization]; done)
        | (change ((p ^ k).factorization p = k); rw [Nat.factorization_pow]; rw [Nat.Prime.factorization_self (Fact.out : p.Prime)]; simp; done)
        | (rw [show padicValNat p (p ^ k) = (p ^ k).factorization p from rfl, Nat.factorization_pow]; simp; done)
        | (rw [padicValNat_eq_factorization, Nat.factorization_pow]; simp; done)
        | (rw [padicValNat.eq_factorization, Nat.factorization_pow]; simp; done)
        | (simp; done)
        | (simp [Nat.factorization_pow]; done)
        | (simp [padicValNat]; done)
        | (have h₁ : k ≤ padicValNat p (p ^ k) := (padicValNat_dvd_iff_le (Fact.out : p.Prime)).mpr (dvd_refl (p ^ k))
           have h₂ : padicValNat p (p ^ k) ≤ k := by
             by_contra h
             have hle : k + 1 ≤ padicValNat p (p ^ k) := Nat.lt_iff_add_one_le.mp h
             have hd : p ^ (k + 1) ∣ p ^ k := (padicValNat_dvd_iff_le (Fact.out : p.Prime)).mp hle
             have hpos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
             have hle' : p ^ (k + 1) ≤ p ^ k := Nat.le_of_dvd hpos hd
             have hlt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_succ (Fact.out : p.Prime).one_lt k
             omega
           exact le_antisymm h₂ h₁; done)
        | exact padicValNat_pow_self p k
        | exact padicValNat_self_pow p k
        | exact padicValNat_prime_pow p k
        | exact Nat.padicValNat_pow_self p k
        | exact padicValNat.pow_self (p := p) k
        | exact padicValNat.self_pow (p := p) k
        | exact padicValNat.prime_pow (p := p) k
        | exact padicValNat.pow_self p k
        | exact padicValNat.self_pow p k
        | exact padicValNat.prime_pow p k
        | exact padicValNat.pow_self p k (Fact.out : p.Prime)
        | exact padicValNat.prime_pow p (Fact.out : p.Prime) k
        | exact padicValNat_pow_self p (Fact.out : p.Prime) k
        | exact padicValNat_self_pow p (Fact.out : p.Prime) k
    let q : Padic p → Padic p := fun a =>
      if p = 2 then a * s / zQ else a * s / (2 * zQ)
    have hq_neg : ∀ a : Padic p, q (-a) = -q a := by
      intro a
      dsimp only [q]
      split_ifs <;> ring
    let E : Finset (PadicInt p) :=
      if ha : ∃ a : Padic p, a ^ 2 = yQ * zQ ^ 2 then
        let a₀ := Classical.choose ha
        if ht : ∃ t : PadicInt p, (t : Padic p) = q a₀ then
          let t := Classical.choose ht
          {0, t, -t}
        else {0}
      else {0}
    refine ⟨E, ?_, ?_⟩
    · dsimp only [E]
      split_ifs with ha ht
      · set t := Classical.choose ht
        calc ({0, t, -t} : Finset (PadicInt p)).card
            ≤ ({t, -t} : Finset (PadicInt p)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({-t} : Finset (PadicInt p)).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      · simp
      · simp
    · intro y₁ hy₁E
      have h0E : (0 : PadicInt p) ∈ E := by
        dsimp only [E]
        split_ifs <;> simp
      have hy₁_ne : y₁ ≠ 0 := fun h0 => hy₁E (h0 ▸ h0E)
      set v₁ : PadicInt p := if p = 2 then y₁ else 2 * y₁
      have hv₁Q : (v₁ : Padic p) ≠ 0 := by
        dsimp only [v₁]
        split_ifs
        · exact fun h0 => hy₁_ne (padicInt_coe_inj (by simpa using h0))
        · simp only [PadicInt.coe_mul, padicInt_coe_two]
          exact mul_ne_zero two_ne_zero
            (fun h0 => hy₁_ne (padicInt_coe_inj (by simpa using h0)))
      let fiber : Set (Fin 4 → PadicInt p) :=
        {x ∈ localValidOpen p k |
          syzygyPhi s (fun i => (x i : Padic p)) = ![DQ, rQ, yQ, (v₁ : Padic p)]}
      have hfiber_z : ∀ x ∈ fiber,
          syzygyD (fun i => (x i : Padic p)) s = DQ ∧
          syzygyR (fun i => (x i : Padic p)) s = rQ ∧
          syzygyY (fun i => (x i : Padic p)) s = yQ ∧
          syzygyZ (fun i => (x i : Padic p)) s = zQ ∧
          (x 0 : Padic p) = (v₁ : Padic p) := by
        intro x hx
        set xQ : Fin 4 → Padic p := fun i => (x i : Padic p)
        have hphi : syzygyPhi s xQ = ![DQ, rQ, yQ, (v₁ : Padic p)] := hx.2
        have hDx : syzygyD xQ s = DQ := by simpa [syzygyPhi] using congr_fun hphi 0
        have hRx : syzygyR xQ s = rQ := by simpa [syzygyPhi] using congr_fun hphi 1
        have hYx : syzygyY xQ s = yQ := by simpa [syzygyPhi] using congr_fun hphi 2
        have hX0 : xQ 0 = (v₁ : Padic p) := by simpa [syzygyPhi] using congr_fun hphi 3
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h_ng, _, _, _, _⟩ := syzygy_forward xQ s hs
        have hng' : syzygyNorm (⟨rQ / 2, s / 2⟩ : localQuadAlg p D) =
            yQ * syzygyZ xQ s := by
          have := syzygy_cast_norm hDx (syzygyGamma xQ s)
          rw [h_ng, hYx] at this
          simpa [syzygyGamma, hRx] using this
        rw [← localQuadNorm_eq_syzygyNorm, ← hΓ_eq, hNΓ] at hng'
        have hZx : syzygyZ xQ s = zQ := mul_left_cancel₀ hyQ hng'.symm
        exact ⟨hDx, hRx, hYx, hZx, hX0⟩
      have him_a2_ne : ∀ (x₁ : PadicInt p) (a₂ : localMaxOrder p D),
          y • a₂ = localOrderConj p D ⟨x₁, y₁⟩ * γ →
          localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = ((y ^ 2 * z : PadicInt p) : Padic p) →
          (localOrderToAlg p D a₂).im ≠ 0 := by
        intro x₁ a₂ ha₂ hNa₁ him0
        set A₁ := localOrderToAlg p D ⟨x₁, y₁⟩
        set A₂ := localOrderToAlg p D a₂
        set a := A₂.re
        have hA₂_eq : A₂ = ⟨a, 0⟩ := by ext <;> simp [a, him0]
        have h1 : yQ • A₂ = localQuadConj A₁ * Γ := by
          have := congr_arg (localOrderToAlg p D) ha₂
          rw [localOrderToAlg_smul, htoAlg_mul, localOrderToAlg_conj] at this
          exact this
        have hNa : a ^ 2 = yQ * zQ ^ 2 := by
          have hnm := congr_arg localQuadNorm h1
          rw [localQuadNorm_smul, localQuadNorm_mul, localQuadNorm_conj, hNΓ, hNa₁, hcoe_y2z] at hnm
          have hnm2 : localQuadNorm A₂ = a ^ 2 := by
            rw [hA₂_eq]
            simp [localQuadNorm]
          rw [hnm2] at hnm
          apply mul_left_cancel₀ (pow_ne_zero 2 hyQ)
          linear_combination hnm
        have h2 : A₂ * localQuadConj Γ = zQ • localQuadConj A₁ := by
          apply quad_smul_cancel hyQ
          calc yQ • (A₂ * localQuadConj Γ)
              = (yQ • A₂) * localQuadConj Γ := (smul_mul_assoc _ _ _).symm
            _ = (localQuadConj A₁ * Γ) * localQuadConj Γ := by rw [h1]
            _ = localQuadConj A₁ * (Γ * localQuadConj Γ) := mul_assoc _ _ _
            _ = localQuadConj A₁ * ((yQ * zQ) • (1 : localQuadAlg p D)) := by
                  rw [mul_localQuadConj, hNΓ]
            _ = (yQ * zQ) • localQuadConj A₁ := by rw [mul_smul_comm, mul_one]
            _ = yQ • (zQ • localQuadConj A₁) := (smul_smul _ _ _).symm
        have heq : a * (s / 2) = zQ * A₁.im := by
          have h := congr_arg QuadraticAlgebra.im h2
          rw [hA₂_eq, hΓ_eq] at h
          simpa [localQuadConj] using h
        have hA₁im : A₁.im = (v₁ : Padic p) / 2 := by
          have := congr_arg QuadraticAlgebra.im (localOrderToAlg_eq_half p D ⟨x₁, y₁⟩)
          simpa [A₁, v₁] using this
        have hy₁q : (y₁ : Padic p) = q a := by
          rw [hA₁im] at heq
          dsimp only [q, v₁] at heq ⊢
          by_cases hp2 : p = 2
          · simp only [hp2, ↓reduceIte] at heq ⊢
            rw [eq_div_iff hzQ]
            linear_combination -2 * heq
          · simp only [hp2, ↓reduceIte] at heq ⊢
            rw [show ((2 * y₁ : PadicInt p) : Padic p) = 2 * (y₁ : Padic p) by
              simp [padicInt_coe_two]] at heq
            rw [eq_div_iff (mul_ne_zero two_ne_zero hzQ)]
            linear_combination -2 * heq
        apply hy₁E
        have ha_ex : ∃ b : Padic p, b ^ 2 = yQ * zQ ^ 2 := ⟨a, hNa⟩
        dsimp only [E]
        rw [dif_pos ha_ex]
        set a₀ := Classical.choose ha_ex
        have ha₀_sq : a₀ ^ 2 = yQ * zQ ^ 2 := Classical.choose_spec ha_ex
        have hor : a = a₀ ∨ a = -a₀ := sq_eq_sq_iff_eq_or_eq_neg.mp (hNa.trans ha₀_sq.symm)
        rcases hor with ha_eq | ha_eq
        · rw [ha_eq] at hy₁q
          have ht_ex : ∃ t : PadicInt p, (t : Padic p) = q a₀ := ⟨y₁, hy₁q⟩
          rw [dif_pos ht_ex]
          have hty : Classical.choose ht_ex = y₁ :=
            padicInt_coe_inj ((Classical.choose_spec ht_ex).trans hy₁q.symm)
          simp [hty]
        · rw [ha_eq, hq_neg] at hy₁q
          have hny₁q : ((-y₁ : PadicInt p) : Padic p) = q a₀ := by
            simp [hy₁q]
          have ht_ex : ∃ t : PadicInt p, (t : Padic p) = q a₀ := ⟨-y₁, hny₁q⟩
          rw [dif_pos ht_ex]
          have hty : Classical.choose ht_ex = -y₁ :=
            padicInt_coe_inj ((Classical.choose_spec ht_ex).trans hny₁q.symm)
          simp [hty]
      let f : (Fin 4 → PadicInt p) → PadicInt p := fun x =>
        if h : ∃ x₁ : PadicInt p,
            localOrderToAlg p D ⟨x₁, y₁⟩ =
              ⟨(syzygyAlpha1 (fun i => (x i : Padic p)) s).re,
               (syzygyAlpha1 (fun i => (x i : Padic p)) s).im⟩ then
          Classical.choose h
        else 0
      have hf_spec : ∀ x ∈ fiber,
          localOrderToAlg p D ⟨f x, y₁⟩ =
            ⟨(syzygyAlpha1 (fun i => (x i : Padic p)) s).re,
             (syzygyAlpha1 (fun i => (x i : Padic p)) s).im⟩ := by
        intro x hx
        set xQ : Fin 4 → Padic p := fun i => (x i : Padic p)
        obtain ⟨hDx, _, _, _, hX0⟩ := hfiber_z x hx
        obtain ⟨_, _, _, D', _, _, _, _, _, _, _, hD'eq, _, _, _, _, _, hα₁_mem, _⟩ := hx.1.1
        have hD' : D' = D := padicInt_coe_inj (by rw [hD'eq, hDx])
        subst D'
        obtain ⟨a₁, ha₁⟩ := hα₁_mem
        have him_eq : a₁.im = y₁ := by
          have him := congr_arg QuadraticAlgebra.im
            ((localOrderToAlg_eq_half p D a₁).symm.trans ha₁)
          simp only [syzygyAlpha1, hX0] at him
          have hmul2 : ((if p = 2 then a₁.im else 2 * a₁.im : PadicInt p) : Padic p) =
              (v₁ : Padic p) := by
            linear_combination 2 * him
          dsimp only [v₁] at hmul2
          split_ifs at hmul2
          · exact padicInt_coe_inj hmul2
          · simp only [PadicInt.coe_mul, padicInt_coe_two] at hmul2
            exact padicInt_coe_inj (mul_left_cancel₀ two_ne_zero hmul2)
        have hex : ∃ x₁ : PadicInt p,
            localOrderToAlg p D ⟨x₁, y₁⟩ =
              ⟨(syzygyAlpha1 xQ s).re, (syzygyAlpha1 xQ s).im⟩ := by
          refine ⟨a₁.re, ?_⟩
          have : (⟨a₁.re, y₁⟩ : localMaxOrder p D) = a₁ := by ext <;> simp [him_eq]
          rw [this, ha₁]
        dsimp only [f]
        rw [dif_pos hex]
        exact Classical.choose_spec hex
      refine ⟨f, hf_spec, ?_, ?_, ?_⟩
      · -- MapsTo
        intro x hx
        set xQ : Fin 4 → Padic p := fun i => (x i : Padic p)
        obtain ⟨hDx, hRx, hYx, hZx, _⟩ := hfiber_z x hx
        have hspec := hf_spec x hx
        have hopen := hx.1.2
        have hu1_ne : syzygyU1 xQ s ≠ 0 := right_ne_zero_of_mul hopen
        obtain ⟨y', z', r', D', _, _, _, _, hy'eq, hz'eq, hr'eq, hD'eq, _, _, _, _, _,
          _, hα₂_mem, _, hβ₁_mem, hβ₂_mem, hcond⟩ := hx.1.1
        have hy' : y' = y := padicInt_coe_inj (by rw [hy'eq, hYx])
        have hz' : z' = z := padicInt_coe_inj (by rw [hz'eq, hZx])
        have hD' : D' = D := padicInt_coe_inj (by rw [hD'eq, hDx])
        subst y'
        subst z'
        subst D'
        obtain ⟨_, _, _, _, h_a1g, _, h_b1, h_b2, _, h_na1, _, _, _, _, _, _⟩ :=
          syzygy_forward xQ s hs
        set A₁ : localQuadAlg p D := ⟨(syzygyAlpha1 xQ s).re, (syzygyAlpha1 xQ s).im⟩
        set A₂ : localQuadAlg p D := ⟨(syzygyAlpha2 xQ s).re, (syzygyAlpha2 xQ s).im⟩
        set B₁ : localQuadAlg p D := ⟨(syzygyBeta1 xQ s).re, (syzygyBeta1 xQ s).im⟩
        set B₂ : localQuadAlg p D := ⟨(syzygyBeta2 xQ s).re, (syzygyBeta2 xQ s).im⟩
        have hΓx : (⟨(syzygyGamma xQ s).re, (syzygyGamma xQ s).im⟩ : localQuadAlg p D) = Γ := by
          rw [hΓ_eq]
          ext
          · exact congr_arg (· / 2) hRx
          · rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [hspec]
          change 2 * (syzygyU1 xQ s / 2) ≠ 0
          rwa [mul_div_cancel₀ _ (two_ne_zero : (2 : Padic p) ≠ 0)]
        · obtain ⟨a₂, ha₂⟩ := hα₂_mem
          obtain ⟨b₁, hb₁⟩ := hβ₁_mem
          obtain ⟨b₂, hb₂⟩ := hβ₂_mem
          have h1 : localQuadConj A₁ * Γ = yQ • A₂ := by
            have := congr_arg
              (fun ξ : SyzygyAlgebra (syzygyD xQ s) => (⟨ξ.re, ξ.im⟩ : localQuadAlg p D)) h_a1g
            rw [syzygy_cast_mul hDx, syzygy_cast_conj hDx, syzygy_cast_smul hDx, hYx, hΓx] at this
            exact this
          have h2 : A₁ * Γ = zQ • B₁ := by
            have := congr_arg
              (fun ξ : SyzygyAlgebra (syzygyD xQ s) => (⟨ξ.re, ξ.im⟩ : localQuadAlg p D)) h_b1
            rw [syzygy_cast_mul hDx, syzygy_cast_smul hDx, hZx, hΓx] at this
            exact this
          have h3 : A₂ * Γ = yQ • B₂ := by
            have := congr_arg
              (fun ξ : SyzygyAlgebra (syzygyD xQ s) => (⟨ξ.re, ξ.im⟩ : localQuadAlg p D)) h_b2
            rw [syzygy_cast_mul hDx, syzygy_cast_smul hDx, hYx, hΓx] at this
            exact this
          refine ⟨a₂, b₁, b₂, ?_, ?_, ?_, ?_⟩
          · apply hinj
            rw [localOrderToAlg_smul, htoAlg_mul, localOrderToAlg_conj, hspec, ha₂]
            exact h1.symm
          · apply hinj
            rw [localOrderToAlg_smul, htoAlg_mul, hspec, hb₁]
            exact h2.symm
          · apply hinj
            rw [localOrderToAlg_smul, htoAlg_mul, localOrderToAlg_conj, htoAlg_sq, hspec, hb₂,
              hcoe_y2]
            change yQ ^ 2 • B₂ = localQuadConj A₁ * Γ ^ 2
            calc yQ ^ 2 • B₂ = yQ • (yQ • B₂) := by rw [smul_smul, sq]
              _ = yQ • (A₂ * Γ) := by rw [h3]
              _ = (yQ • A₂) * Γ := (smul_mul_assoc _ _ _).symm
              _ = (localQuadConj A₁ * Γ) * Γ := by rw [h1]
              _ = localQuadConj A₁ * Γ ^ 2 := by rw [mul_assoc, sq]
          · intro hk
            have hk' : 1 ≤ padicValNat p (p ^ k) := by rw [hval_pk]; exact hk
            obtain ⟨hd, hnd⟩ := hcond hk'
            refine ⟨hd, fun hpD => ?_⟩
            obtain ⟨hnb1, hnb2⟩ := hnd hpD
            refine ⟨?_, ?_⟩
            · rw [localOrder_p_dvd_iff_alg p D hD b₁, hb₁]
              exact hnb1
            · rw [localOrder_p_dvd_iff_alg p D hD b₂, hb₂]
              exact hnb2
        · rw [hspec, localQuadNorm_eq_syzygyNorm, syzygy_cast_norm hDx, h_na1, hYx, hZx, hcoe_y2z]
      · -- InjOn
        intro x hx x' hx' hfx
        set xQ : Fin 4 → Padic p := fun i => (x i : Padic p)
        set x'Q : Fin 4 → Padic p := fun i => (x' i : Padic p)
        obtain ⟨_, hRx, hYx, hZx, hX0⟩ := hfiber_z x hx
        obtain ⟨_, hRx', hYx', hZx', hX0'⟩ := hfiber_z x' hx'
        have hX0_eq : xQ 0 = (v₁ : Padic p) := hX0
        have hX0'_eq : x'Q 0 = (v₁ : Padic p) := hX0'
        have hu1_eq : syzygyU1 xQ s = syzygyU1 x'Q s := by
          have heq : (⟨(syzygyAlpha1 xQ s).re, (syzygyAlpha1 xQ s).im⟩ : localQuadAlg p D) =
              ⟨(syzygyAlpha1 x'Q s).re, (syzygyAlpha1 x'Q s).im⟩ := by
            rw [← hf_spec x hx, hfx, hf_spec x' hx']
          have htr := congr_arg localQuadTrace heq
          simp only [localQuadTrace, syzygyAlpha1,
            mul_div_cancel₀ _ (two_ne_zero : (2 : Padic p) ≠ 0)] at htr
          exact htr
        have hadd : zQ * xQ 2 + yQ * xQ 1 = syzygyU1 xQ s * s := by
          unfold syzygyU1
          rw [hYx, hZx, div_mul_cancel₀ _ hs]
        have hadd' : zQ * x'Q 2 + yQ * x'Q 1 = syzygyU1 x'Q s * s := by
          unfold syzygyU1
          rw [hYx', hZx', div_mul_cancel₀ _ hs]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsub, _⟩ := syzygy_forward xQ s hs
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsub', _⟩ := syzygy_forward x'Q s hs
        rw [hYx, hZx, hRx, hX0_eq] at hsub
        rw [hYx', hZx', hRx', hX0'_eq] at hsub'
        have hx0 : xQ 0 = x'Q 0 := hX0_eq.trans hX0'_eq.symm
        have hx1 : xQ 1 = x'Q 1 := by
          apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : Padic p) ≠ 0) hyQ)
          rw [hu1_eq] at hadd
          linear_combination hadd - hadd' - hsub + hsub'
        have hx2 : xQ 2 = x'Q 2 := by
          apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : Padic p) ≠ 0) hzQ)
          rw [hu1_eq] at hadd
          linear_combination hadd - hadd' + hsub - hsub'
        have hz_eq : xQ 1 ^ 2 + xQ 0 * xQ 3 = zQ * s ^ 2 := by
          rw [← hZx]
          unfold syzygyZ
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hs)]
        have hz_eq' : x'Q 1 ^ 2 + x'Q 0 * x'Q 3 = zQ * s ^ 2 := by
          rw [← hZx']
          unfold syzygyZ
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hs)]
        have hx3 : xQ 3 = x'Q 3 := by
          rw [hX0_eq] at hz_eq
          rw [hX0'_eq] at hz_eq'
          apply mul_left_cancel₀ hv₁Q
          rw [hx1] at hz_eq
          linear_combination hz_eq - hz_eq'
        ext i
        fin_cases i
        · first | exact hx0 | exact padicInt_coe_inj hx0
        · first | exact hx1 | exact padicInt_coe_inj hx1
        · first | exact hx2 | exact padicInt_coe_inj hx2
        · first | exact hx3 | exact padicInt_coe_inj hx3
      · -- SurjOn
        intro x₁ hx₁
        obtain ⟨htr, hmem, hNa₁⟩ := hx₁
        set a₁ : localMaxOrder p D := ⟨x₁, y₁⟩
        obtain ⟨a₂, b₁, b₂, ha₂, hb₁, hb₂, hcond⟩ := hmem
        set A₁ : localQuadAlg p D := localOrderToAlg p D a₁
        set A₂ : localQuadAlg p D := localOrderToAlg p D a₂
        set B₁ : localQuadAlg p D := localOrderToAlg p D b₁
        set B₂ : localQuadAlg p D := localOrderToAlg p D b₂
        let u₁ : PadicInt p := 2 * a₁.re + localOrderTraceCoeff p D * a₁.im
        let u₂ : PadicInt p := 2 * a₂.re + localOrderTraceCoeff p D * a₂.im
        let v₂ : PadicInt p := if p = 2 then a₂.im else 2 * a₂.im
        let w₁ : PadicInt p := 2 * b₁.re + localOrderTraceCoeff p D * b₁.im
        let t₁ : PadicInt p := if p = 2 then b₁.im else 2 * b₁.im
        let w₂ : PadicInt p := 2 * b₂.re + localOrderTraceCoeff p D * b₂.im
        let t₂ : PadicInt p := if p = 2 then b₂.im else 2 * b₂.im
        let x : Fin 4 → PadicInt p := ![v₁, v₂, t₁, t₂]
        let xQ : Fin 4 → Padic p := fun i => (x i : Padic p)
        have hA₁_half : A₁ = ⟨(u₁ : Padic p) / 2, xQ 0 / 2⟩ := by
          simpa [xQ, x, u₁, v₁, a₁] using localOrderToAlg_eq_half p D a₁
        have hA₂_half : A₂ = ⟨(u₂ : Padic p) / 2, xQ 1 / 2⟩ := by
          simpa [xQ, x, u₂, v₂] using localOrderToAlg_eq_half p D a₂
        have hB₁_half : B₁ = ⟨(w₁ : Padic p) / 2, xQ 2 / 2⟩ := by
          simpa [xQ, x, w₁, t₁] using localOrderToAlg_eq_half p D b₁
        have hB₂_half : B₂ = ⟨(w₂ : Padic p) / 2, xQ 3 / 2⟩ := by
          simpa [xQ, x, w₂, t₂] using localOrderToAlg_eq_half p D b₂
        have h1 : localQuadConj A₁ * Γ = yQ • A₂ := by
          have := congr_arg (localOrderToAlg p D) ha₂
          rw [localOrderToAlg_smul, htoAlg_mul, localOrderToAlg_conj] at this
          exact this.symm
        have h2 : localQuadConj A₂ * Γ = zQ • A₁ := by
          have hc1 := congr_arg localQuadConj h1
          rw [localQuadConj_mul, localQuadConj_conj, localQuadConj_smul] at hc1
          apply quad_smul_cancel hyQ
          calc yQ • (localQuadConj A₂ * Γ)
              = (yQ • localQuadConj A₂) * Γ := (smul_mul_assoc _ _ _).symm
            _ = (A₁ * localQuadConj Γ) * Γ := by rw [← hc1]
            _ = A₁ * (Γ * localQuadConj Γ) := by rw [mul_assoc, mul_comm (localQuadConj Γ) Γ]
            _ = A₁ * ((yQ * zQ) • (1 : localQuadAlg p D)) := by rw [mul_localQuadConj, hNΓ]
            _ = (yQ * zQ) • A₁ := by rw [mul_smul_comm, mul_one]
            _ = yQ • (zQ • A₁) := (smul_smul _ _ _).symm
        have h3 : A₁ * Γ = zQ • B₁ := by
          have := congr_arg (localOrderToAlg p D) hb₁
          rw [localOrderToAlg_smul, htoAlg_mul] at this
          exact this.symm
        have h4 : A₂ * Γ = yQ • B₂ := by
          have h := congr_arg (localOrderToAlg p D) hb₂
          rw [localOrderToAlg_smul, htoAlg_mul, localOrderToAlg_conj, htoAlg_sq, hcoe_y2] at h
          apply quad_smul_cancel hyQ
          calc yQ • (A₂ * Γ) = (yQ • A₂) * Γ := (smul_mul_assoc _ _ _).symm
            _ = (localQuadConj A₁ * Γ) * Γ := by rw [h1]
            _ = localQuadConj A₁ * Γ ^ 2 := by rw [mul_assoc, sq]
            _ = yQ ^ 2 • B₂ := h.symm
            _ = yQ • (yQ • B₂) := by rw [sq, smul_smul]
        have h5 : syzygyNorm Γ = yQ * zQ := by
          rw [← localQuadNorm_eq_syzygyNorm, hNΓ]
        have h6 : syzygyNorm A₁ = yQ ^ 2 * zQ := by
          rw [← localQuadNorm_eq_syzygyNorm, hNa₁, hcoe_y2z]
        have h7 : syzygyNorm A₂ = yQ * zQ ^ 2 := by
          rw [← localQuadNorm_eq_syzygyNorm]
          have hnm := congr_arg localQuadNorm h1
          rw [localQuadNorm_smul, localQuadNorm_mul, localQuadNorm_conj, hNΓ, hNa₁, hcoe_y2z] at hnm
          apply mul_left_cancel₀ (pow_ne_zero 2 hyQ)
          linear_combination -hnm
        have hne_conv : yQ * zQ * s * xQ 0 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hyQ hzQ) hs) (by simpa [xQ, x] using hv₁Q)
        rw [hA₁_half, hA₂_half, hΓ_eq] at h1 h2
        rw [hA₁_half, hB₁_half, hΓ_eq] at h3
        rw [hA₂_half, hB₂_half, hΓ_eq] at h4
        rw [hΓ_eq] at h5
        rw [hA₁_half] at h6
        rw [hA₂_half] at h7
        obtain ⟨hy_eq, hz_eq, hr_eq, hD_eq, hu1_eq, hu2_eq, hw1_eq, hw2_eq⟩ :=
          syzygy_converse yQ zQ rQ DQ (u₁ : Padic p) (u₂ : Padic p) (w₁ : Padic p)
            (w₂ : Padic p) xQ s hne_conv h1 h2 h3 h4 h5 h6 h7
        have hα₁_eq : (⟨(syzygyAlpha1 xQ s).re, (syzygyAlpha1 xQ s).im⟩ : localQuadAlg p D) =
            A₁ := by
          rw [hA₁_half]
          simp [syzygyAlpha1, ← hu1_eq]
        have hα₂_eq : (⟨(syzygyAlpha2 xQ s).re, (syzygyAlpha2 xQ s).im⟩ : localQuadAlg p D) =
            A₂ := by
          rw [hA₂_half]
          simp [syzygyAlpha2, ← hu2_eq]
        have hγ_eq : (⟨(syzygyGamma xQ s).re, (syzygyGamma xQ s).im⟩ : localQuadAlg p D) = Γ := by
          rw [hΓ_eq]
          simp [syzygyGamma, ← hr_eq]
        have hβ₁_eq : (⟨(syzygyBeta1 xQ s).re, (syzygyBeta1 xQ s).im⟩ : localQuadAlg p D) =
            B₁ := by
          rw [hB₁_half]
          simp [syzygyBeta1, ← hw1_eq]
        have hβ₂_eq : (⟨(syzygyBeta2 xQ s).re, (syzygyBeta2 xQ s).im⟩ : localQuadAlg p D) =
            B₂ := by
          rw [hB₂_half]
          simp [syzygyBeta2, ← hw2_eq]
        have hx_valid : x ∈ localValidSetPow p k := by
          refine ⟨y, z, r, D, u₁, u₂, w₁, w₂,
            hy_eq, hz_eq, hr_eq, hD_eq, hu1_eq, hu2_eq, hw1_eq, hw2_eq, hD, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · change (⟨(syzygyAlpha1 xQ s).re, (syzygyAlpha1 xQ s).im⟩ : localQuadAlg p D) ∈ _
            rw [hα₁_eq]; exact ⟨a₁, rfl⟩
          · change (⟨(syzygyAlpha2 xQ s).re, (syzygyAlpha2 xQ s).im⟩ : localQuadAlg p D) ∈ _
            rw [hα₂_eq]; exact ⟨a₂, rfl⟩
          · change (⟨(syzygyGamma xQ s).re, (syzygyGamma xQ s).im⟩ : localQuadAlg p D) ∈ _
            rw [hγ_eq]; exact ⟨γ, rfl⟩
          · change (⟨(syzygyBeta1 xQ s).re, (syzygyBeta1 xQ s).im⟩ : localQuadAlg p D) ∈ _
            rw [hβ₁_eq]; exact ⟨b₁, rfl⟩
          · change (⟨(syzygyBeta2 xQ s).re, (syzygyBeta2 xQ s).im⟩ : localQuadAlg p D) ∈ _
            rw [hβ₂_eq]; exact ⟨b₂, rfl⟩
          · intro hk
            rw [hval_pk] at hk
            obtain ⟨hd, hnd⟩ := hcond hk
            refine ⟨hd, fun hpD => ?_⟩
            obtain ⟨hnb1, hnb2⟩ := hnd hpD
            refine ⟨?_, ?_⟩
            · change ¬ ∃ ξ ∈ localMaxOrderSet p D,
                (⟨(syzygyBeta1 xQ s).re, (syzygyBeta1 xQ s).im⟩ : localQuadAlg p D) =
                  (p : localQuadAlg p D) * ξ
              rw [hβ₁_eq, ← localOrder_p_dvd_iff_alg p D hD b₁]
              exact hnb1
            · change ¬ ∃ ξ ∈ localMaxOrderSet p D,
                (⟨(syzygyBeta2 xQ s).re, (syzygyBeta2 xQ s).im⟩ : localQuadAlg p D) =
                  (p : localQuadAlg p D) * ξ
              rw [hβ₂_eq, ← localOrder_p_dvd_iff_alg p D hD b₂]
              exact hnb2
        have hx1_ne : xQ 1 ≠ 0 := by
          intro h0
          apply him_a2_ne x₁ a₂ ha₂ hNa₁
          change A₂.im = 0
          rw [hA₂_half, h0]
          simp
        have hu1_ne : (u₁ : Padic p) ≠ 0 := by
          intro h0
          apply htr
          change localQuadTrace A₁ = 0
          rw [hA₁_half, h0]
          simp [localQuadTrace]
        have hx_open : x ∈ localValidOpen p k := by
          refine ⟨hx_valid, ?_⟩
          change xQ 0 * xQ 1 * syzygyY xQ s * syzygyZ xQ s * syzygyD xQ s * syzygyU1 xQ s ≠ 0
          rw [← hy_eq, ← hz_eq, ← hD_eq, ← hu1_eq]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (mul_ne_zero (by simpa [xQ, x] using hv₁Q) hx1_ne) hyQ) hzQ) hDQ) hu1_ne
        have hx_phi : syzygyPhi s xQ = ![DQ, rQ, yQ, (v₁ : Padic p)] := by
          unfold syzygyPhi
          rw [← hD_eq, ← hr_eq, ← hy_eq]
          rfl
        have hx_fiber : x ∈ fiber := ⟨hx_open, hx_phi⟩
        refine ⟨x, hx_fiber, ?_⟩
        have hfx_eq := (hf_spec x hx_fiber).trans hα₁_eq
        exact congr_arg QuadraticAlgebra.re (hinj hfx_eq)

end Cl3DhN2Lattice
end
