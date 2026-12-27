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
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.L1_ring_of_integers
import Formal.Cl3SecondMoment.L1_ideal_norm_conj

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private abbrev ImagQuadO (D : ℕ) [Fact (IsNegFundDisc D)] :=
  NumberField.RingOfIntegers (ImagQuadField D)

private lemma imagQuad_natCast_eq (D : ℕ) (n : ℕ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    ext <;> simp <;> rfl

private lemma imagQuad_intCast_eq (D : ℕ) (z : ℤ) :
    (z : ImagQuadField D) = ⟨(z : ℚ), 0⟩ := (by
  ext
  · exact QuadraticAlgebra.re_intCast z
  · exact QuadraticAlgebra.im_intCast z
  )

private lemma ringOfIntegers_natCast_val (D : ℕ) [Fact (IsNegFundDisc D)] (n : ℕ) :
    ((n : ImagQuadO D).1) = ⟨(n : ℚ), 0⟩ := by
  have h : ((n : ImagQuadO D).1) = (n : ImagQuadField D) :=
    map_natCast (integralClosure ℤ (ImagQuadField D)).val n
  rw [h]
  exact imagQuad_natCast_eq D n

private lemma ringOfIntegers_intCast_val (D : ℕ) [Fact (IsNegFundDisc D)] (z : ℤ) :
    ((z : ImagQuadO D).1) = ⟨(z : ℚ), 0⟩ := by
  have h : ((z : ImagQuadO D).1) = (z : ImagQuadField D) :=
    map_intCast (integralClosure ℤ (ImagQuadField D)).val z
  rw [h]
  exact imagQuad_intCast_eq D z

private lemma idealNorm_mul {D : ℕ} [Fact (IsNegFundDisc D)]
    (I J : Ideal (ImagQuadO D)) :
    idealNorm (I * J) = idealNorm I * idealNorm J := by
  exact map_mul Ideal.absNorm I J

private lemma idealNorm_pow {D : ℕ} [Fact (IsNegFundDisc D)]
    (I : Ideal (ImagQuadO D)) (k : ℕ) :
    idealNorm (I ^ k) = idealNorm I ^ k := by
  exact map_pow Ideal.absNorm I k

private lemma idealNorm_bot {D : ℕ} [Fact (IsNegFundDisc D)] :
    idealNorm (⊥ : Ideal (ImagQuadO D)) = 0 := by
  rw [idealNorm, ← Ideal.zero_eq_bot, map_zero]

private lemma idealNorm_top {D : ℕ} [Fact (IsNegFundDisc D)] :
    idealNorm (⊤ : Ideal (ImagQuadO D)) = 1 := by
  rw [idealNorm, ← Ideal.one_eq_top, map_one]

private lemma idealNorm_eq_one_iff {D : ℕ} [Fact (IsNegFundDisc D)]
    (I : Ideal (ImagQuadO D)) :
    idealNorm I = 1 ↔ I = ⊤ := by
  constructor
  · intro h1
    have hI0 : I ≠ ⊥ := by
      intro hbot
      rw [hbot, idealNorm_bot] at h1
      omega
    have hmul := (ideal_mul_conj_eq_norm hI0).2.2.1.1
    rw [h1, Nat.cast_one, Ideal.span_singleton_one] at hmul
    exact top_le_iff.mp (hmul ▸ Ideal.mul_le_left)
  · rintro rfl
    exact idealNorm_top

private lemma idealNorm_dvd_of_le {D : ℕ} [Fact (IsNegFundDisc D)]
    {I J : Ideal (ImagQuadO D)} (h : I ≤ J) :
    idealNorm J ∣ idealNorm I := by
  rcases Ideal.dvd_iff_le.mpr h with ⟨K, rfl⟩
  rw [idealNorm_mul]
  exact dvd_mul_right _ _

private lemma idealNorm_span_natCast {D : ℕ} [Fact (IsNegFundDisc D)] (n : ℕ) :
    idealNorm (Ideal.span {(n : ImagQuadO D)}) = n ^ 2 := by
  have h := (ideal_mul_conj_eq_norm (D := D) (a := ⊤) top_ne_bot).2.1 (n : ImagQuadO D)
  rw [ringOfIntegers_natCast_val D n] at h
  simp only [ImagQuadField.quadNorm, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h
  exact_mod_cast h

private lemma idealNorm_span_intCast {D : ℕ} [Fact (IsNegFundDisc D)] (z : ℤ) :
    idealNorm (Ideal.span {(z : ImagQuadO D)}) = z.natAbs ^ 2 := by
  have h := (ideal_mul_conj_eq_norm (D := D) (a := ⊤) top_ne_bot).2.1 (z : ImagQuadO D)
  rw [ringOfIntegers_intCast_val D z] at h
  simp only [ImagQuadField.quadNorm, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h
  have hq : (z : ℚ) ^ 2 = ((z.natAbs ^ 2 : ℕ) : ℚ) := by
    have hz : z ^ 2 = ((z.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Int.natAbs_sq]
    rw [← Int.cast_pow, hz, Int.cast_natCast]
  rw [hq] at h
  exact_mod_cast h

private lemma conjAut_involutive (D : ℕ) [Fact (IsNegFundDisc D)] (x : ImagQuadO D) :
    conjAut D (conjAut D x) = x :=
  Subtype.ext (star_star x.1)

private lemma mem_conjIdeal_iff {D : ℕ} [Fact (IsNegFundDisc D)]
    {I : Ideal (ImagQuadO D)} {x : ImagQuadO D} :
    x ∈ conjIdeal I ↔ conjAut D x ∈ I := by
  constructor
  · intro hx
    have hle : conjIdeal I ≤ Ideal.comap (conjAut D).toRingHom I := by
      rw [conjIdeal, Ideal.map_le_iff_le_comap]
      intro y hy
      change conjAut D (conjAut D y) ∈ I
      rw [conjAut_involutive]
      exact hy
    exact hle hx
  · intro hx
    have hmem : conjAut D (conjAut D x) ∈ conjIdeal I :=
      Ideal.mem_map_of_mem (conjAut D).toRingHom hx
    rwa [conjAut_involutive] at hmem

private lemma conjIdeal_isPrime {D : ℕ} [Fact (IsNegFundDisc D)]
    {P : Ideal (ImagQuadO D)} (hP : P.IsPrime) :
    (conjIdeal P).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : ImagQuadO D) ∈ conjIdeal P :=
      htop.symm ▸ Submodule.mem_top
    rw [mem_conjIdeal_iff, map_one] at h1
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  · intro x y hxy
    rw [mem_conjIdeal_iff, map_mul] at hxy
    rcases hP.mem_or_mem hxy with hx | hy
    · exact Or.inl (mem_conjIdeal_iff.mpr hx)
    · exact Or.inr (mem_conjIdeal_iff.mpr hy)

private lemma conjIdeal_pow {D : ℕ} [Fact (IsNegFundDisc D)]
    (I : Ideal (ImagQuadO D)) (k : ℕ) :
    conjIdeal (I ^ k) = (conjIdeal I) ^ k := by
  simp [conjIdeal, Ideal.map_pow]

private lemma sup_eq_top_of_ne_primes {D : ℕ} [Fact (IsNegFundDisc D)]
    {P Q : Ideal (ImagQuadO D)}
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hne : P ≠ Q) :
    P ⊔ Q = ⊤ := by
  have hPmax : P.IsMaximal := hP.isMaximal hP0
  have hQmax : Q.IsMaximal := hQ.isMaximal hQ0
  by_cases htop : P ⊔ Q = ⊤
  · exact htop
  · exfalso
    have hP_eq : P = P ⊔ Q := hPmax.eq_of_le htop le_sup_left
    have hQP : Q ≤ P := le_sup_right.trans hP_eq.symm.le
    exact hne (hQmax.eq_of_le hP.ne_top hQP).symm

private lemma pow_sup_pow_eq_top {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I ⊔ J = ⊤) (k : ℕ) : I ^ k ⊔ J ^ k = ⊤ := by
  have h1 : (1 : R) ∈ I ⊔ J := h.symm ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp h1 with ⟨a, ha, b, hb, hab⟩
  have hcop : IsCoprime a b := ⟨1, 1, by simp [hab]⟩
  rcases hcop.pow (m := k) (n := k) with ⟨u, v, huv⟩
  rw [eq_top_iff]
  intro x _
  have h1' : (1 : R) ∈ I ^ k ⊔ J ^ k := by
    rw [← huv]
    exact Submodule.add_mem_sup
      ((I ^ k).mul_mem_left u (Ideal.pow_mem_pow ha k))
      ((J ^ k).mul_mem_left v (Ideal.pow_mem_pow hb k))
  simpa using (I ^ k ⊔ J ^ k).mul_mem_left x h1'

private lemma mul_eq_inf_of_sup_eq_top {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I ⊔ J = ⊤) : I * J = I ⊓ J := by
  apply le_antisymm
  · exact le_inf Ideal.mul_le_left Ideal.mul_le_right
  · intro x hx
    have h1 : (1 : R) ∈ I ⊔ J := h.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp h1 with ⟨a, ha, b, hb, hab⟩
    have hx' : x = a * x + x * b := by
      calc x = x * (a + b) := by rw [hab, mul_one]
        _ = a * x + x * b := by ring
    rw [hx']
    exact (I * J).add_mem (Ideal.mul_mem_mul ha hx.2) (Ideal.mul_mem_mul hx.1 hb)

private lemma prime_ne_mul_primes {D : ℕ} [Fact (IsNegFundDisc D)]
    {I Q R : Ideal (ImagQuadO D)}
    (hI : I.IsPrime) (hQ : Q.IsPrime) (hR : R.IsPrime) (hI0 : I ≠ ⊥) :
    I ≠ Q * R := by
  intro heq
  have hQR_le : Q * R ≤ I := heq ▸ le_rfl
  rcases hI.mul_le.mp hQR_le with hQI | hRI
  · have hQ_eq : Q = I := le_antisymm hQI (heq ▸ Ideal.mul_le_left)
    have hn : idealNorm I = idealNorm I * idealNorm R := by
      conv_lhs => rw [heq, hQ_eq, idealNorm_mul]
    have hIpos : 0 < idealNorm I := (ideal_mul_conj_eq_norm hI0).1.2
    have hR1 : idealNorm R = 1 :=
      mul_left_cancel₀ hIpos.ne' (by simpa using hn.symm : idealNorm I * idealNorm R = idealNorm I * 1)
    exact hR.ne_top ((idealNorm_eq_one_iff R).mp hR1)
  · have hR_eq : R = I := le_antisymm hRI (heq ▸ Ideal.mul_le_right)
    have hn : idealNorm I = idealNorm Q * idealNorm I := by
      conv_lhs => rw [heq, hR_eq, idealNorm_mul]
    have hIpos : 0 < idealNorm I := (ideal_mul_conj_eq_norm hI0).1.2
    have hQ1 : idealNorm Q = 1 :=
      mul_right_cancel₀ hIpos.ne' (by simpa using hn.symm : idealNorm Q * idealNorm I = 1 * idealNorm I)
    exact hQ.ne_top ((idealNorm_eq_one_iff Q).mp hQ1)

private lemma ramified_factor_unique {D : ℕ} [Fact (IsNegFundDisc D)]
    {I P Q R : Ideal (ImagQuadO D)}
    (hI0 : I ≠ ⊥) (hP : P.IsPrime) (hQ : Q.IsPrime) (hR : R.IsPrime)
    (hIP : I = P ^ 2) (hIQR : I = Q * R) :
    Q = P ∧ R = P := by
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h, ← Ideal.zero_eq_bot, zero_pow (by norm_num : 2 ≠ 0), Ideal.zero_eq_bot] at hIP
    exact hI0 hIP
  have hPmax : P.IsMaximal := hP.isMaximal hP0
  have hPQ : P ≤ Q := by
    have hle : P ^ 2 ≤ Q := hIP ▸ hIQR ▸ Ideal.mul_le_left
    rw [sq] at hle
    exact (hQ.mul_le.mp hle).elim id id
  have hPR : P ≤ R := by
    have hle : P ^ 2 ≤ R := hIP ▸ hIQR ▸ Ideal.mul_le_right
    rw [sq] at hle
    exact (hR.mul_le.mp hle).elim id id
  exact ⟨(hPmax.eq_of_le hQ.ne_top hPQ).symm, (hPmax.eq_of_le hR.ne_top hPR).symm⟩

private lemma exists_sq_mem_not_mem_of_dvd_D {D : ℕ} [hD : Fact (IsNegFundDisc D)]
    {p : ℕ} (hp : Nat.Prime p) (hpD : p ∣ D) :
    ∃ α : ImagQuadO D,
      α ^ 2 ∈ Ideal.span {(p : ImagQuadO D)} ∧
      α ∉ Ideal.span {(p : ImagQuadO D)} := (by
  set Ip : Ideal (ImagQuadO D) := Ideal.span {(p : ImagQuadO D)}
  have hIp_norm : idealNorm Ip = p ^ 2 := idealNorm_span_natCast p
  have not_mem_of_not_dvd : ∀ α : ImagQuadO D, ∀ n : ℕ,
      ImagQuadField.quadNorm α.1 = (n : ℚ) → ¬ (p ^ 2 ∣ n) → α ∉ Ip := by
    intro α n hqn hndvd hmem
    have hdvd : idealNorm Ip ∣ idealNorm (Ideal.span {α}) :=
      idealNorm_dvd_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    have hαn : idealNorm (Ideal.span {α}) = n := by
      have h := (ideal_mul_conj_eq_norm (D := D) (a := ⊤) top_ne_bot).2.1 α
      rw [hqn] at h
      exact_mod_cast h
    rw [hIp_norm, hαn] at hdvd
    exact hndvd hdvd
  by_cases hp2 : p = 2
  · subst hp2
    have h4D : 4 ∣ D ∧ Squarefree (D / 4) ∧ ((D / 4) % 4 = 1 ∨ (D / 4) % 4 = 2) := by
      rcases hD.out.2 with ⟨_, hmod⟩ | hcase
      · omega
      · exact hcase
    set d₀ := D / 4
    have hD4 : D = 4 * d₀ := by omega
    rcases h4D.2.2 with hd1 | hd2
    · have hα_mem : ImagQuadField.mkHalf D 2 1 ∈ integralClosure ℤ (ImagQuadField D) := by
        rw [(mem_ringOfIntegers_iff hD.out).1]
        refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
        rw [Int.modEq_iff_dvd]
        exact ⟨2 * (d₀ : ℤ) - 1, by push_cast [hD4]; ring⟩
      let α : ImagQuadO D := ⟨ImagQuadField.mkHalf D 2 1, hα_mem⟩
      have hγ_mem : ImagQuadField.mkHalf D ((1 - (d₀ : ℤ) : ℤ) : ℚ) 1 ∈
          integralClosure ℤ (ImagQuadField D) := by
        rw [(mem_ringOfIntegers_iff hD.out).1]
        refine ⟨1 - (d₀ : ℤ), 1, rfl, by norm_num, ?_⟩
        rw [Int.modEq_iff_dvd]
        obtain ⟨m, hm⟩ : ∃ m : ℕ, d₀ = 4 * m + 1 := ⟨d₀ / 4, by omega⟩
        exact ⟨2 * (d₀ : ℤ) + 2 * (m : ℤ), by push_cast [hD4, hm]; ring⟩
      let γ : ImagQuadO D := ⟨ImagQuadField.mkHalf D ((1 - (d₀ : ℤ) : ℤ) : ℚ) 1, hγ_mem⟩
      refine ⟨α, ?_, ?_⟩
      · have hsq : α ^ 2 = ((2 : ℕ) : ImagQuadO D) * γ := by
          apply Subtype.ext
          change α.1 ^ 2 = ((2 : ℕ) : ImagQuadO D).1 * γ.1
          rw [sq, ringOfIntegers_natCast_val D 2]
          ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            α, γ, ImagQuadField.mkHalf] <;> push_cast [hD4] <;> ring
        rw [hsq]
        exact Ideal.mul_mem_right γ Ip (Ideal.subset_span rfl)
      · apply not_mem_of_not_dvd α (1 + d₀)
        · simp [α, ImagQuadField.quadNorm, ImagQuadField.mkHalf, hD4]
          ring
        · omega
    · have hα_mem : ImagQuadField.mkHalf D 0 1 ∈ integralClosure ℤ (ImagQuadField D) := by
        rw [(mem_ringOfIntegers_iff hD.out).1]
        refine ⟨0, 1, by norm_num, by norm_num, ?_⟩
        rw [Int.modEq_iff_dvd]
        exact ⟨2 * (d₀ : ℤ), by push_cast [hD4]; ring⟩
      let α : ImagQuadO D := ⟨ImagQuadField.mkHalf D 0 1, hα_mem⟩
      obtain ⟨k, hk⟩ : ∃ k : ℕ, d₀ = 2 * k := ⟨d₀ / 2, by omega⟩
      refine ⟨α, ?_, ?_⟩
      · have hsq : α ^ 2 = ((2 : ℕ) : ImagQuadO D) * (-(k : ImagQuadO D)) := by
          apply Subtype.ext
          change α.1 ^ 2 = ((2 : ℕ) : ImagQuadO D).1 * -((k : ImagQuadO D).1)
          rw [sq, ringOfIntegers_natCast_val D 2, ringOfIntegers_natCast_val D k]
          ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, α, ImagQuadField.mkHalf] <;>
            push_cast [hD4, hk] <;> ring
        rw [hsq]
        exact Ideal.mul_mem_right (-(k : ImagQuadO D)) Ip (Ideal.subset_span rfl)
      · apply not_mem_of_not_dvd α d₀
        · simp [α, ImagQuadField.quadNorm, ImagQuadField.mkHalf, hD4]
          ring
        · omega
  · have hα_mem : ImagQuadField.mkHalf D 0 2 ∈ integralClosure ℤ (ImagQuadField D) := by
      rw [(mem_ringOfIntegers_iff hD.out).1]
      refine ⟨0, 2, by norm_num, by norm_num, ?_⟩
      rw [Int.modEq_iff_dvd]
      exact ⟨(D : ℤ), by ring⟩
    let α : ImagQuadO D := ⟨ImagQuadField.mkHalf D 0 2, hα_mem⟩
    rcases hpD with ⟨k, hk⟩
    refine ⟨α, ?_, ?_⟩
    · have hsq : α ^ 2 = (p : ImagQuadO D) * (-(k : ImagQuadO D)) := by
        apply Subtype.ext
        change α.1 ^ 2 = ((p : ImagQuadO D).1) * -((k : ImagQuadO D).1)
        rw [sq, ringOfIntegers_natCast_val D p, ringOfIntegers_natCast_val D k]
        ext <;> simp [α, ImagQuadField.mkHalf, hk]
      rw [hsq]
      exact Ideal.mul_mem_right (-(k : ImagQuadO D)) Ip (Ideal.subset_span rfl)
    · apply not_mem_of_not_dvd α D
      · simp [α, ImagQuadField.quadNorm, ImagQuadField.mkHalf]
      · intro hp2D
        rcases hD.out.2 with ⟨hsq, _⟩ | ⟨h4D, hsq, _⟩
        · exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (by simpa [sq] using hp2D)))
        · have hcop : Nat.Coprime (p ^ 2) 4 := by
            have hc2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (by
              intro h
              exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) h) hp.two_le))
            have : Nat.Coprime (p ^ 2) (2 ^ 2) := hc2.pow 2 2
            simpa using this
          have hp2d0 : p ^ 2 ∣ D / 4 := by
            have hD4 : 4 * (D / 4) = D := Nat.mul_div_cancel' h4D
            rw [← hD4] at hp2D
            exact hcop.dvd_of_dvd_mul_left hp2D
          exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (by simpa [sq] using hp2d0)))
  )

private lemma dvd_D_of_ramified {D : ℕ} [hD : Fact (IsNegFundDisc D)]
    {p : ℕ} (hp : Nat.Prime p)
    {P : Ideal (ImagQuadO D)}
    (hIp : Ideal.span {(p : ImagQuadO D)} = P ^ 2)
    (hP : P.IsPrime) (hPconj : P = conjIdeal P) (hPnorm : idealNorm P = p) :
    p ∣ D := by
  set Ip : Ideal (ImagQuadO D) := Ideal.span {(p : ImagQuadO D)}
  have hIp_norm : idealNorm Ip = p ^ 2 := idealNorm_span_natCast p
  have hP_ne_Ip : P ≠ Ip := by
    intro heq
    have : p = p ^ 2 := hPnorm.symm.trans (by rw [heq, hIp_norm])
    nlinarith [hp.two_le]
  have hIp_le_P : Ip ≤ P := by
    rw [hIp, sq]
    exact Ideal.mul_le_left
  have hnot_le : ¬ (P ≤ Ip) := fun h => hP_ne_Ip (le_antisymm h hIp_le_P)
  have hex : ∃ α ∈ P, α ∉ Ip := by
    by_contra h
    exact hnot_le (fun α hαP => by_contra fun hαIp => h ⟨α, hαP, hαIp⟩)
  rcases hex with ⟨α, hαP, hα_not_Ip⟩
  have hmk0 : α.1 = ImagQuadField.mkHalf D (2 * α.1.re) (2 * α.1.im) := by
    ext <;> simp [ImagQuadField.mkHalf]
  have hα_int : ImagQuadField.mkHalf D (2 * α.1.re) (2 * α.1.im) ∈
      integralClosure ℤ (ImagQuadField D) := hmk0 ▸ α.2
  rcases ((mem_ringOfIntegers_iff hD.out).1 (2 * α.1.re) (2 * α.1.im)).mp hα_int with
    ⟨a, b, ha_eq, hb_eq, hmod⟩
  have hα_mk : α.1 = ImagQuadField.mkHalf D (a : ℚ) (b : ℚ) := by
    rw [hmk0, ha_eq, hb_eq]
  have hconjαP : conjAut D α ∈ P := by
    rw [hPconj] at hαP
    exact mem_conjIdeal_iff.mp hαP
  -- α + conj α = a ∈ P, hence p ∣ a
  have hsum : α + conjAut D α = (a : ImagQuadO D) := by
    apply Subtype.ext
    change α.1 + ImagQuadField.conj α.1 = ((a : ImagQuadO D).1)
    rw [hα_mk, ringOfIntegers_intCast_val D a]
    ext <;> simp [ImagQuadField.conj, ImagQuadField.mkHalf] <;> ring
  have ha_mem_P : (a : ImagQuadO D) ∈ P := hsum ▸ P.add_mem hαP hconjαP
  have hpa : (p : ℤ) ∣ a := by
    have hdvd : idealNorm P ∣ idealNorm (Ideal.span {(a : ImagQuadO D)}) :=
      idealNorm_dvd_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem_P))
    rw [hPnorm, idealNorm_span_intCast a] at hdvd
    have hp_abs : p ∣ a.natAbs := hp.dvd_of_dvd_pow hdvd
    exact Int.natCast_dvd.mpr hp_abs
  -- α * conj α = n ∈ P^2 = Ip, hence p ∣ n
  have hinfo := (mem_ringOfIntegers_iff hD.out).2.1 α.1 (a : ℚ) (b : ℚ) hα_mk α.2
  rcases hinfo.2.2.2.2.1 with ⟨n, hqn⟩
  have h4n_q : 4 * (n : ℚ) = (a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2 := by
    have hq2 := hinfo.2.2.2.1
    rw [hqn] at hq2
    linarith
  have h4n : 4 * (n : ℤ) = a ^ 2 + (D : ℤ) * b ^ 2 := by
    exact_mod_cast h4n_q
  have hprod : α * conjAut D α = (n : ImagQuadO D) := by
    apply Subtype.ext
    change α.1 * ImagQuadField.conj α.1 = ((n : ImagQuadO D).1)
    rw [ringOfIntegers_natCast_val D n, ← hqn]
    ext <;> simp [ImagQuadField.conj, ImagQuadField.quadNorm] <;> ring
  have hn_mem_Ip : (n : ImagQuadO D) ∈ Ip := by
    rw [← hprod, hIp, sq]
    exact Ideal.mul_mem_mul hαP hconjαP
  have hpn : p ∣ n := by
    have hdvd : idealNorm Ip ∣ idealNorm (Ideal.span {(n : ImagQuadO D)}) :=
      idealNorm_dvd_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hn_mem_Ip))
    rw [hIp_norm, idealNorm_span_natCast n] at hdvd
    exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd
  -- Helper: if a = p * a', b = p * b', and a' ≡ D * b' [ZMOD 2], then α ∈ Ip (contradiction)
  have contra_of_div : ∀ a' b' : ℤ, a = (p : ℤ) * a' → b = (p : ℤ) * b' →
      a' ≡ (D : ℤ) * b' [ZMOD 2] → False := by
    intro a' b' ha' hb' hmod'
    have hβ_mem : ImagQuadField.mkHalf D (a' : ℚ) (b' : ℚ) ∈
        integralClosure ℤ (ImagQuadField D) := by
      rw [(mem_ringOfIntegers_iff hD.out).1]
      exact ⟨a', b', rfl, rfl, hmod'⟩
    let β : ImagQuadO D := ⟨ImagQuadField.mkHalf D (a' : ℚ) (b' : ℚ), hβ_mem⟩
    have hα_eq : α = (p : ImagQuadO D) * β := by
      apply Subtype.ext
      change α.1 = ((p : ImagQuadO D).1) * β.1
      rw [hα_mk, ringOfIntegers_natCast_val D p]
      have haq : (a : ℚ) = (p : ℚ) * (a' : ℚ) := by exact_mod_cast ha'
      have hbq : (b : ℚ) = (p : ℚ) * (b' : ℚ) := by exact_mod_cast hb'
      ext <;> simp [β, ImagQuadField.mkHalf, haq, hbq] <;> ring
    exact hα_not_Ip (hα_eq ▸ Ideal.mul_mem_right β Ip (Ideal.subset_span rfl))
  by_cases hp2 : p = 2
  · subst hp2
    by_contra hnot2D
    have hD_odd : ∃ k : ℕ, D = 2 * k + 1 := ⟨D / 2, by omega⟩
    rcases hD_odd with ⟨k, hk⟩
    rcases hpa with ⟨a', ha'⟩
    rcases hpn with ⟨n', hn'⟩
    have h2b : (2 : ℤ) ∣ b := by
      rw [Int.modEq_iff_dvd] at hmod
      rcases hmod with ⟨t, ht⟩
      refine ⟨t + a' - (k : ℤ) * b, ?_⟩
      push_cast [hk, ha'] at ht
      linarith
    rcases h2b with ⟨b', hb'⟩
    have h4n' : 2 * (n' : ℤ) = a' ^ 2 + (2 * (k : ℤ) + 1) * b' ^ 2 := by
      push_cast [hk, hn', ha', hb'] at h4n
      ring_nf at h4n ⊢
      linarith
    have hmod' : a' ≡ (D : ℤ) * b' [ZMOD 2] := by
      rw [Int.modEq_iff_dvd]
      rcases Int.even_or_odd a' with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
        rcases Int.even_or_odd b' with ⟨v, hv⟩ | ⟨v, hv⟩
      · refine ⟨(D : ℤ) * v - u, ?_⟩
        rw [hu, hv]; ring
      · exfalso
        have h1 : 2 * ((n' : ℤ) - 2 * u ^ 2 - (k : ℤ) * (2 * v + 1) ^ 2 - 2 * v ^ 2 - 2 * v) = 1 := by
          rw [hu, hv] at h4n'
          ring_nf at h4n' ⊢
          linarith
        omega
      · exfalso
        have h1 : 2 * ((n' : ℤ) - 2 * u ^ 2 - 2 * u - (2 * (k : ℤ) + 1) * (2 * v ^ 2)) = 1 := by
          rw [hu, hv] at h4n'
          ring_nf at h4n' ⊢
          linarith
        omega
      · refine ⟨2 * (k : ℤ) * v + (k : ℤ) + v - u, ?_⟩
        push_cast [hk]
        rw [hu, hv]; ring
    exact contra_of_div a' b' (by simpa using ha') (by simpa using hb') hmod'
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    rcases hpa with ⟨a', ha'⟩
    rcases hpn with ⟨n', hn'⟩
    have hpDb2 : (p : ℤ) ∣ (D : ℤ) * b ^ 2 := by
      refine ⟨4 * (n' : ℤ) - (p : ℤ) * a' ^ 2, ?_⟩
      push_cast [hn', ha'] at h4n
      ring_nf at h4n ⊢
      linarith
    have hp_not_b : ¬ ((p : ℤ) ∣ b) := by
      intro hpb
      rcases hpb with ⟨b', hb'⟩
      rcases hodd with ⟨k, hk⟩
      have hmod' : a' ≡ (D : ℤ) * b' [ZMOD 2] := by
        rw [Int.modEq_iff_dvd] at hmod ⊢
        rcases hmod with ⟨t, ht⟩
        refine ⟨t - (k : ℤ) * ((D : ℤ) * b' - a'), ?_⟩
        rw [ha', hb'] at ht
        push_cast [hk] at ht
        ring_nf at ht ⊢
        linarith
      exact contra_of_div a' b' ha' hb' hmod'
    have hnat_dvd : p ∣ D * b.natAbs ^ 2 := by
      rw [← Int.natCast_dvd_natCast]
      push_cast
      rw [sq_abs]
      exact hpDb2
    rcases hp.dvd_mul.mp hnat_dvd with h1 | h2
    · exact h1
    · exfalso
      exact hp_not_b (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h2))

private lemma split_quotient_equiv_zmod {D : ℕ} [Fact (IsNegFundDisc D)]
    {p : ℕ} (hp : Nat.Prime p)
    {P : Ideal (ImagQuadO D)}
    (hIp : Ideal.span {(p : ImagQuadO D)} = P * conjIdeal P)
    (hP : P.IsPrime) (hPne : P ≠ conjIdeal P) (hPnorm : idealNorm P = p)
    (k : ℕ) :
    Nonempty (ZMod (p ^ k) ≃+* (ImagQuadO D ⧸ (P ^ k))) := by
  set Ip : Ideal (ImagQuadO D) := Ideal.span {(p : ImagQuadO D)}
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h, idealNorm_bot] at hPnorm
    exact hp.ne_zero hPnorm.symm
  have hPc_prime : (conjIdeal P).IsPrime := conjIdeal_isPrime hP
  have hPc0 : conjIdeal P ≠ ⊥ := by
    intro h
    have hn := (ideal_mul_conj_eq_norm hP0).1.1
    rw [h, idealNorm_bot, hPnorm] at hn
    exact hp.ne_zero hn.symm
  have hsup1 : P ⊔ conjIdeal P = ⊤ :=
    sup_eq_top_of_ne_primes hP hP0 hPc_prime hPc0 hPne
  have hsupk : P ^ k ⊔ (conjIdeal P) ^ k = ⊤ := pow_sup_pow_eq_top hsup1 k
  have hinfk : P ^ k * (conjIdeal P) ^ k = P ^ k ⊓ (conjIdeal P) ^ k :=
    mul_eq_inf_of_sup_eq_top hsupk
  have hmulk : P ^ k * (conjIdeal P) ^ k = Ideal.span {((p ^ k : ℕ) : ImagQuadO D)} := by
    rw [← mul_pow, ← hIp, Ideal.span_singleton_pow, ← Nat.cast_pow]
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hchar : CharP (ImagQuadO D ⧸ (P ^ k)) (p ^ k) := by
    refine ⟨fun m => ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk (P ^ k)) m, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hm
      have hmc : (m : ImagQuadO D) ∈ (conjIdeal P) ^ k := by
        rw [← conjIdeal_pow, mem_conjIdeal_iff, map_natCast]
        exact hm
      have hminf : (m : ImagQuadO D) ∈ Ideal.span {((p ^ k : ℕ) : ImagQuadO D)} := by
        rw [← hmulk, hinfk]
        exact ⟨hm, hmc⟩
      have hdvd : idealNorm (Ideal.span {((p ^ k : ℕ) : ImagQuadO D)}) ∣
          idealNorm (Ideal.span {(m : ImagQuadO D)}) :=
        idealNorm_dvd_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hminf))
      rw [idealNorm_span_natCast (p ^ k), idealNorm_span_natCast m] at hdvd
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd
    · rintro ⟨q, rfl⟩
      have hpP : (p : ImagQuadO D) ∈ P := by
        have hle : Ip ≤ P := hIp ▸ Ideal.mul_le_left
        exact hle (Ideal.subset_span rfl)
      have hpkP : ((p ^ k : ℕ) : ImagQuadO D) ∈ P ^ k := by
        rw [Nat.cast_pow]
        exact Ideal.pow_mem_pow hpP k
      rw [Nat.cast_mul]
      exact (P ^ k).mul_mem_right (q : ImagQuadO D) hpkP
  let f : ZMod (p ^ k) →+* (ImagQuadO D ⧸ (P ^ k)) :=
    ZMod.castHom (dvd_refl (p ^ k)) (ImagQuadO D ⧸ (P ^ k))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hval : ((x - y).val : ImagQuadO D ⧸ (P ^ k)) = 0 := by
      have := congrArg f (ZMod.natCast_zmod_val (x - y))
      rw [map_natCast] at this
      exact this.trans h0
    have hdvd : p ^ k ∣ (x - y).val :=
      (CharP.cast_eq_zero_iff (ImagQuadO D ⧸ (P ^ k)) (p ^ k) _).mp hval
    have hlt : (x - y).val < p ^ k := ZMod.val_lt (x - y)
    have hv0 : (x - y).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    have hsub0 : x - y = 0 := by
      rw [← ZMod.natCast_zmod_val (x - y), hv0, Nat.cast_zero]
    exact sub_eq_zero.mp hsub0
  have hcard_quot : Nat.card (ImagQuadO D ⧸ (P ^ k)) = p ^ k := by
    have hnorm_pk : idealNorm (P ^ k) = p ^ k := by
      rw [idealNorm_pow, hPnorm]
    rw [← hnorm_pk, idealNorm, Ideal.absNorm_apply]
    rfl
  have hfin : Finite (ImagQuadO D ⧸ (P ^ k)) := by
    have hpos : 0 < Nat.card (ImagQuadO D ⧸ (P ^ k)) := by
      rw [hcard_quot]
      exact pow_pos hp.pos k
    exact (Nat.card_pos_iff.mp hpos).2
  let : Fintype (ImagQuadO D ⧸ (P ^ k)) := Fintype.ofFinite (ImagQuadO D ⧸ (P ^ k))
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf_inj, ?_⟩
    rw [ZMod.card, Fintype.card_eq_nat_card, hcard_quot]
  exact ⟨RingEquiv.ofBijective f hf_bij⟩

theorem prime_splitting_imag_quad (D : ℕ) [Fact (IsNegFundDisc D)] (p : ℕ) (hp : Nat.Prime p) :
    ((∃ P : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
        Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} = P ∧
        P.IsPrime ∧
        idealNorm P = p ^ 2 ∧
        ¬ (p ∣ D) ∧
        ∀ a : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
          IsPrimitiveIdeal a → multiplicity P a = 0) ∨
      (∃ P : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
        Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} = P ^ 2 ∧
        P.IsPrime ∧
        P = conjIdeal P ∧
        idealNorm P = p ∧
        (∀ Q : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
          Q.IsPrime →
          Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} = Q ^ 2 → Q = P) ∧
        p ∣ D ∧
        ∀ a : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
          IsPrimitiveIdeal a → multiplicity P a = 0 ∨ multiplicity P a = 1) ∨
      (∃ P : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
        Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} = P * conjIdeal P ∧
        P.IsPrime ∧
        (conjIdeal P).IsPrime ∧
        P ≠ conjIdeal P ∧
        idealNorm P = p ∧
        idealNorm (conjIdeal P) = p ∧
        ¬ (p ∣ D) ∧
        (∀ k : ℕ, 1 ≤ k →
          Nonempty (ZMod (p ^ k) ≃+*
            (NumberField.RingOfIntegers (ImagQuadField D) ⧸ (P ^ k)))) ∧
        ∀ a : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
          IsPrimitiveIdeal a →
          min (multiplicity P a) (multiplicity (conjIdeal P) a) = 0)) ∧
    ¬ ((Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))}).IsPrime ∧
        ∃ P : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
          P.IsPrime ∧
          Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} = P ^ 2) ∧
    ¬ ((Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))}).IsPrime ∧
        ∃ P : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
          P.IsPrime ∧ (conjIdeal P).IsPrime ∧ P ≠ conjIdeal P ∧
          Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} = P * conjIdeal P) ∧
    ¬ ((∃ P : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
          P.IsPrime ∧
          Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} = P ^ 2) ∧
        (∃ P : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
          P.IsPrime ∧ (conjIdeal P).IsPrime ∧ P ≠ conjIdeal P ∧
          Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} = P * conjIdeal P)) ∧
    ((∃ P : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
        Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} = P ^ 2 ∧
        P.IsPrime ∧
        P = conjIdeal P ∧
        idealNorm P = p) ↔ p ∣ D) := by
  set Ip : Ideal (ImagQuadO D) := Ideal.span {(p : ImagQuadO D)}
  have hIp_norm : idealNorm Ip = p ^ 2 := idealNorm_span_natCast p
  have hIp_ne_bot : Ip ≠ ⊥ := by
    intro h
    rw [h, idealNorm_bot] at hIp_norm
    exact pow_ne_zero 2 hp.ne_zero hIp_norm.symm
  have hIp_ne_top : Ip ≠ ⊤ := by
    intro h
    rw [h, idealNorm_top] at hIp_norm
    nlinarith [hp.two_le]
  have not_Ip_dvd_prim : ∀ a : Ideal (ImagQuadO D), IsPrimitiveIdeal a → ¬ (Ip ∣ a) := by
    intro a ha
    exact ((ideal_mul_conj_eq_norm ha.1).2.2.2.2.mp ha) p hp
  have htri :
      (∃ P : Ideal (ImagQuadO D), Ip = P ∧ P.IsPrime ∧ idealNorm P = p ^ 2 ∧ ¬ (p ∣ D) ∧
        ∀ a : Ideal (ImagQuadO D), IsPrimitiveIdeal a → multiplicity P a = 0) ∨
      (∃ P : Ideal (ImagQuadO D), Ip = P ^ 2 ∧ P.IsPrime ∧ P = conjIdeal P ∧ idealNorm P = p ∧
        (∀ Q : Ideal (ImagQuadO D), Q.IsPrime → Ip = Q ^ 2 → Q = P) ∧ p ∣ D ∧
        ∀ a : Ideal (ImagQuadO D), IsPrimitiveIdeal a →
          multiplicity P a = 0 ∨ multiplicity P a = 1) ∨
      (∃ P : Ideal (ImagQuadO D), Ip = P * conjIdeal P ∧ P.IsPrime ∧ (conjIdeal P).IsPrime ∧
        P ≠ conjIdeal P ∧ idealNorm P = p ∧ idealNorm (conjIdeal P) = p ∧ ¬ (p ∣ D) ∧
        (∀ k : ℕ, 1 ≤ k → Nonempty (ZMod (p ^ k) ≃+* (ImagQuadO D ⧸ (P ^ k)))) ∧
        ∀ a : Ideal (ImagQuadO D), IsPrimitiveIdeal a →
          min (multiplicity P a) (multiplicity (conjIdeal P) a) = 0) := by
    rcases Ideal.exists_le_maximal Ip hIp_ne_top with ⟨P, hPmax, hIp_le_P⟩
    have hP : P.IsPrime := hPmax.isPrime
    have hP0 : P ≠ ⊥ := fun h => hIp_ne_bot (le_bot_iff.mp (h ▸ hIp_le_P))
    rcases Ideal.dvd_iff_le.mpr hIp_le_P with ⟨Q, hIp_eq⟩
    have hnorm_prod : p ^ 2 = idealNorm P * idealNorm Q := by
      rw [← hIp_norm, hIp_eq, idealNorm_mul]
    have hPn_dvd : idealNorm P ∣ p ^ 2 := ⟨idealNorm Q, hnorm_prod⟩
    have hPn_ne1 : idealNorm P ≠ 1 := fun h => hP.ne_top ((idealNorm_eq_one_iff P).mp h)
    rcases (Nat.dvd_prime_pow hp).mp hPn_dvd with ⟨j, hjle, hPnj⟩
    have hj_ne0 : j ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hPnj
      exact hPn_ne1 hPnj
    have hj_cases : j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl
    · -- idealNorm P = p: ramified or split
      rw [pow_one] at hPnj
      have hPmul : P * conjIdeal P = Ip := by
        have h := (ideal_mul_conj_eq_norm hP0).2.2.1.1
        rw [hPnj] at h
        exact h
      have hPc_prime : (conjIdeal P).IsPrime := conjIdeal_isPrime hP
      have hPc_norm : idealNorm (conjIdeal P) = p := by
        rw [(ideal_mul_conj_eq_norm hP0).1.1, hPnj]
      by_cases hPeq : P = conjIdeal P
      · -- Ramified case
        right; left
        have hIp_sq : Ip = P ^ 2 := by
          rw [← hPmul, ← hPeq, sq]
        refine ⟨P, hIp_sq, hP, hPeq, hPnj, ?_, ?_, ?_⟩
        · intro Q' hQ' hIpQ'
          exact (ramified_factor_unique hIp_ne_bot hP hQ' hQ' hIp_sq (by simpa [sq] using hIpQ')).1
        · exact dvd_D_of_ramified hp hIp_sq hP hPeq hPnj
        · intro a ha
          by_contra hnot
          have h2 : 2 ≤ multiplicity P a := by omega
          have hdvd : Ip ∣ a := by
            rw [hIp_sq]
            exact dvd_trans (pow_dvd_pow P h2) (pow_multiplicity_dvd P a)
          exact not_Ip_dvd_prim a ha hdvd
      · -- Split case
        right; right
        have hPc0 : conjIdeal P ≠ ⊥ := by
          intro h
          rw [h, idealNorm_bot] at hPc_norm
          exact hp.ne_zero hPc_norm.symm
        have hsup : P ⊔ conjIdeal P = ⊤ :=
          sup_eq_top_of_ne_primes hP hP0 hPc_prime hPc0 hPeq
        have hinf : P * conjIdeal P = P ⊓ conjIdeal P :=
          mul_eq_inf_of_sup_eq_top hsup
        refine ⟨P, hPmul.symm, hP, hPc_prime, hPeq, hPnj, hPc_norm, ?_, ?_, ?_⟩
        · intro hpD
          rcases exists_sq_mem_not_mem_of_dvd_D hp hpD with ⟨α, hα2, hα⟩
          change α ^ 2 ∈ Ip at hα2
          change α ∉ Ip at hα
          rw [← hPmul, hinf] at hα2 hα
          have hαP : α ∈ P := (hP.mem_or_mem (by simpa [sq] using hα2.1)).elim id id
          have hαPc : α ∈ conjIdeal P :=
            (hPc_prime.mem_or_mem (by simpa [sq] using hα2.2)).elim id id
          exact hα ⟨hαP, hαPc⟩
        · intro k _
          exact split_quotient_equiv_zmod hp hPmul.symm hP hPeq hPnj k
        · intro a ha
          by_contra hne0
          have h1 : 1 ≤ multiplicity P a := by omega
          have h2 : 1 ≤ multiplicity (conjIdeal P) a := by omega
          have hPa : P ∣ a := by
            simpa [pow_one] using dvd_trans (pow_dvd_pow P h1) (pow_multiplicity_dvd P a)
          have hPca : conjIdeal P ∣ a := by
            simpa [pow_one] using dvd_trans (pow_dvd_pow (conjIdeal P) h2)
              (pow_multiplicity_dvd (conjIdeal P) a)
          have hle : a ≤ Ip := by
            rw [← hPmul, hinf]
            exact le_inf (Ideal.dvd_iff_le.mp hPa) (Ideal.dvd_iff_le.mp hPca)
          exact not_Ip_dvd_prim a ha (Ideal.dvd_iff_le.mpr hle)
    · -- idealNorm P = p ^ 2: inert case
      left
      have hQ1 : idealNorm Q = 1 := by
        rw [hPnj] at hnorm_prod
        exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
          (by simpa using hnorm_prod.symm : p ^ 2 * idealNorm Q = p ^ 2 * 1)
      have hQtop : Q = ⊤ := (idealNorm_eq_one_iff Q).mp hQ1
      have hIpP : Ip = P := by rw [hIp_eq, hQtop, Ideal.mul_top]
      refine ⟨P, hIpP, hP, hPnj, ?_, ?_⟩
      · intro hpD
        rcases exists_sq_mem_not_mem_of_dvd_D hp hpD with ⟨α, hα2, hα⟩
        change α ^ 2 ∈ Ip at hα2
        change α ∉ Ip at hα
        rw [hIpP] at hα2 hα
        exact hα ((hP.mem_or_mem (by simpa [sq] using hα2)).elim id id)
      · intro a ha
        by_contra hne0
        have h1 : 1 ≤ multiplicity P a := by omega
        have hdvd : Ip ∣ a := by
          rw [hIpP]
          simpa [pow_one] using dvd_trans (pow_dvd_pow P h1) (pow_multiplicity_dvd P a)
        exact not_Ip_dvd_prim a ha hdvd
  refine ⟨htri, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hIp_prime, P, hP, hIp_sq⟩
    exact prime_ne_mul_primes hIp_prime hP hP hIp_ne_bot (by simpa [sq] using hIp_sq)
  · rintro ⟨hIp_prime, P, hP, hPc, _, hIp_mul⟩
    exact prime_ne_mul_primes hIp_prime hP hPc hIp_ne_bot hIp_mul
  · rintro ⟨⟨P, hP, hIp_sq⟩, ⟨Q, hQ, hQc, hQne, hIp_mul⟩⟩
    have ⟨hQP, hQcP⟩ := ramified_factor_unique hIp_ne_bot hP hQ hQc hIp_sq hIp_mul
    exact hQne (hQP.trans hQcP.symm)
  · constructor
    · rintro ⟨P, hIp_sq, hP, hPconj, hPnorm⟩
      exact dvd_D_of_ramified hp hIp_sq hP hPconj hPnorm
    · intro hpD
      rcases htri with ⟨_, _, _, _, hndvd, _⟩ |
        ⟨P, hIp_sq, hP, hPconj, hPnorm, _, _, _⟩ |
        ⟨_, _, _, _, _, _, _, hndvd, _, _⟩
      · exact (hndvd hpD).elim
      · exact ⟨P, hIp_sq, hP, hPconj, hPnorm⟩
      · exact (hndvd hpD).elim

end Cl3SecondMoment
end
