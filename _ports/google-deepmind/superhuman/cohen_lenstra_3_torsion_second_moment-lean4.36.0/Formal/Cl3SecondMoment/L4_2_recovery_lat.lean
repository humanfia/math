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
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_m1_zero_quartic
import Formal.Cl3SecondMoment.L1_ring_of_integers
import Formal.Cl3SecondMoment.L1_unit_cube_roots
import Formal.Cl3SecondMoment.L4_2_step1
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma neg_fund_disc_mul_sq_inj {D D' g g' : ℕ}
    (hD_pos : 1 ≤ D) (hD'_pos : 1 ≤ D') (hg_pos : 1 ≤ g) (hg'_pos : 1 ≤ g')
    (heq : D * g ^ 2 = D' * g' ^ 2) (hD : IsNegFundDisc D) (hD' : IsNegFundDisc D') :
    D = D' ∧ g = g' := (by
  have hD0 : D ≠ 0 := by omega
  have hD'0 : D' ≠ 0 := by omega
  have hg0 : g ≠ 0 := by omega
  have hg'0 : g' ≠ 0 := by omega
  have huniq : ∀ {a b x y : ℕ}, a ≠ 0 → b ≠ 0 → x ≠ 0 → y ≠ 0 →
      Squarefree a → Squarefree b → a * x ^ 2 = b * y ^ 2 → a = b := by
    intro a b x y ha hb hx hy hsa hsb hab
    apply Nat.factorization_inj ha hb
    ext p
    by_cases hp : p.Prime
    · have hval := congrArg (fun n : ℕ => n.factorization p) hab
      simp only [Nat.factorization_mul ha (pow_ne_zero 2 hx),
        Nat.factorization_mul hb (pow_ne_zero 2 hy), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hval
      have hbound : ∀ {m : ℕ}, m ≠ 0 → Squarefree m → m.factorization p ≤ 1 := by
        intro m hm hs
        by_contra h
        have hd : p ^ 2 ∣ m :=
          (hp.pow_dvd_iff_le_factorization hm).mpr (by omega)
        rw [sq] at hd
        exact hp.ne_one (Nat.isUnit_iff.mp (hs p hd))
      have ha' := hbound ha hsa
      have hb' := hbound hb hsb
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hD_eq : D = D' := by
    rcases hD.2 with ⟨hs, hm⟩ | ⟨hd, hs, hm⟩ <;>
      rcases hD'.2 with ⟨hs', hm'⟩ | ⟨hd', hs', hm'⟩
    · exact huniq hD0 hD'0 hg0 hg'0 hs hs' heq
    · have hf : 4 * (D' / 4) = D' := Nat.mul_div_cancel' hd'
      have he : D * g ^ 2 = D' / 4 * (2 * g') ^ 2 := by
        calc D * g ^ 2 = D' * g' ^ 2 := heq
          _ = (4 * (D' / 4)) * g' ^ 2 := by rw [hf]
          _ = D' / 4 * (2 * g') ^ 2 := by ring
      have h := huniq hD0 (by omega : D' / 4 ≠ 0) hg0
        (by omega : 2 * g' ≠ 0) hs hs' he
      omega
    · have hf : 4 * (D / 4) = D := Nat.mul_div_cancel' hd
      have he : D / 4 * (2 * g) ^ 2 = D' * g' ^ 2 := by
        calc D / 4 * (2 * g) ^ 2 = (4 * (D / 4)) * g ^ 2 := by ring
          _ = D * g ^ 2 := by rw [hf]
          _ = D' * g' ^ 2 := heq
      have h := huniq (by omega : D / 4 ≠ 0) hD'0
        (by omega : 2 * g ≠ 0) hg'0 hs hs' he
      omega
    · have hf : 4 * (D / 4) = D := Nat.mul_div_cancel' hd
      have hf' : 4 * (D' / 4) = D' := Nat.mul_div_cancel' hd'
      have he : D / 4 * g ^ 2 = D' / 4 * g' ^ 2 := by
        apply Nat.mul_left_cancel (by norm_num : 0 < 4)
        rw [← mul_assoc, ← mul_assoc, hf, hf']
        exact heq
      have h := huniq (by omega : D / 4 ≠ 0) (by omega : D' / 4 ≠ 0)
        hg0 hg'0 hs hs' he
      omega
  refine ⟨hD_eq, ?_⟩
  subst hD_eq
  have hgsq : g ^ 2 = g' ^ 2 := Nat.mul_left_cancel (by omega : 0 < D) heq
  exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hgsq
  )

private lemma m1ZeroTuple_unique_D_g (B : ℝ) (t₁ t₂ : M1ZeroTuple)
    (ht₁ : IsM1ZeroTuple B t₁) (ht₂ : IsM1ZeroTuple B t₂)
    (hr2 : t₁.r2 = t₂.r2) (hr3 : t₁.r3 = t₂.r3) (hr4 : t₁.r4 = t₂.r4)
    (hd' : t₁.d' = t₂.d') (hy2 : t₁.y2 = t₂.y2) (hy3 : t₁.y3 = t₂.y3) :
    t₁.D = t₂.D ∧ t₁.g = t₂.g := by
  have hZ2 : t₁.Z2 = t₂.Z2 := by simp only [M1ZeroTuple.Z2, hr3, hr4, hy2]
  have hZ3 : t₁.Z3 = t₂.Z3 := by simp only [M1ZeroTuple.Z3, hr2, hr4, hy3]
  have hZ4 : t₁.Z4 = t₂.Z4 := by simp only [M1ZeroTuple.Z4, hd', hZ2, hZ3]
  have hS2 : t₁.S2 = t₂.S2 := by simp only [M1ZeroTuple.S2, hZ2, hZ3, hZ4]
  have hdisc : (t₁.D : ℤ) * (t₁.g : ℤ) ^ 2 * (t₁.r2 * t₁.r3 * t₁.r4) ^ 6 * (t₁.d' : ℤ) ^ 2 =
      (t₂.D : ℤ) * (t₂.g : ℤ) ^ 2 * (t₁.r2 * t₁.r3 * t₁.r4) ^ 6 * (t₁.d' : ℤ) ^ 2 := by
    calc (t₁.D : ℤ) * (t₁.g : ℤ) ^ 2 * (t₁.r2 * t₁.r3 * t₁.r4) ^ 6 * (t₁.d' : ℤ) ^ 2
        = 4 * (t₁.d' : ℤ) ^ 2 * t₁.Z2 * t₁.Z3 * t₁.Z4 - t₁.S2 ^ 2 := ht₁.disc_eq
      _ = 4 * (t₂.d' : ℤ) ^ 2 * t₂.Z2 * t₂.Z3 * t₂.Z4 - t₂.S2 ^ 2 := by
          rw [hd', hZ2, hZ3, hZ4, hS2]
      _ = (t₂.D : ℤ) * (t₂.g : ℤ) ^ 2 * (t₂.r2 * t₂.r3 * t₂.r4) ^ 6 * (t₂.d' : ℤ) ^ 2 :=
          ht₂.disc_eq.symm
      _ = (t₂.D : ℤ) * (t₂.g : ℤ) ^ 2 * (t₁.r2 * t₁.r3 * t₁.r4) ^ 6 * (t₁.d' : ℤ) ^ 2 := by
          rw [hr2, hr3, hr4, hd']
  have hfac_ne : (t₁.r2 * t₁.r3 * t₁.r4) ^ 6 * (t₁.d' : ℤ) ^ 2 ≠ 0 := by
    have hr := ht₁.r_prod_pos
    have hd := ht₁.d'_pos
    positivity
  have hmul : (t₁.D : ℤ) * (t₁.g : ℤ) ^ 2 = (t₂.D : ℤ) * (t₂.g : ℤ) ^ 2 := by
    apply mul_right_cancel₀ hfac_ne
    linarith
  have hmul_nat : t₁.D * t₁.g ^ 2 = t₂.D * t₂.g ^ 2 := by exact_mod_cast hmul
  exact neg_fund_disc_mul_sq_inj ht₁.isNegFundDisc.1 ht₂.isNegFundDisc.1
    ht₁.g_pos ht₂.g_pos hmul_nat ht₁.isNegFundDisc ht₂.isNegFundDisc

private lemma gcd3_cubes_eq_one_of_isPrimVec {r2 r3 r4 : ℤ} (hp : IsPrimVec ![r2, r3, r4]) :
    Nat.gcd (Nat.gcd (r2.natAbs ^ 3) (r3.natAbs ^ 3)) (r4.natAbs ^ 3) = 1 := by
  by_contra hne
  set k := Nat.gcd (Nat.gcd (r2.natAbs ^ 3) (r3.natAbs ^ 3)) (r4.natAbs ^ 3)
  have hq : k.minFac.Prime := Nat.minFac_prime hne
  have hqd : k.minFac ∣ k := Nat.minFac_dvd k
  have hd2 : k.minFac ∣ r2.natAbs :=
    hq.dvd_of_dvd_pow (hqd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)))
  have hd3 : k.minFac ∣ r3.natAbs :=
    hq.dvd_of_dvd_pow (hqd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
  have hd4 : k.minFac ∣ r4.natAbs :=
    hq.dvd_of_dvd_pow (hqd.trans (Nat.gcd_dvd_right _ _))
  have hd_all : k.minFac ∣ Finset.gcd Finset.univ (fun i : Fin 3 => (![r2, r3, r4] i).natAbs) := by
    apply Finset.dvd_gcd
    intro i _
    fin_cases i
    · exact hd2
    · exact hd3
    · exact hd4
  rw [hp] at hd_all
  exact hq.not_dvd_one hd_all

private lemma int_cube_inj {a b : ℤ} (h : a ^ 3 = b ^ 3) : a = b := by
  have hfac : (a - b) * (4 * (a ^ 2 + a * b + b ^ 2)) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hab | hq
  · linarith
  · have : (2 * a + b) ^ 2 + 3 * b ^ 2 = 0 := by linarith
    have hb : b = 0 := by nlinarith
    have ha : a = 0 := by nlinarith
    rw [ha, hb]

private lemma quadAlg_div_eq_field_div {D : ℕ} [Fact (IsNegFundDisc D)]
    (a b : ImagQuadField D) :
    @HDiv.hDiv (ImagQuadField D) (ImagQuadField D) (ImagQuadField D)
      (@instHDiv (ImagQuadField D) QuadraticAlgebra.instDiv) a b =
    @HDiv.hDiv (ImagQuadField D) (ImagQuadField D) (ImagQuadField D)
      (@instHDiv (ImagQuadField D) DivInvMonoid.toDiv) a b := by
  change QuadraticAlgebra.instDiv.div a b =
    a * ⟨b.re / ImagQuadField.quadNorm b, -b.im / ImagQuadField.quadNorm b⟩
  delta QuadraticAlgebra.instDiv
  try delta QuadraticAlgebra.instInv
  dsimp only
  have hnorm : QuadraticAlgebra.norm b = ImagQuadField.quadNorm b := by
    simp [QuadraticAlgebra.norm, ImagQuadField.quadNorm]
    ring
  ext <;>
    simp [hnorm, div_eq_mul_inv] <;>
    ring

private lemma datum_v1_mul_w2 {p : Rank2Pair} (dat : Rank2Datum p) :
    dat.v1 * dat.w2 = dat.u1 * dat.q2 + 2 * (dat.y2 : ℤ) * dat.n2 := by
  have hy2_ne : (dat.y2 : ImagQuadField p.D) ≠ 0 := by
    exact_mod_cast (by have := dat.hy2_gt; omega : dat.y2 ≠ 0)
  have hdef := dat.hgamma2_def
  rw [quadAlg_div_eq_field_div] at hdef
  have heq : (dat.gamma2 : ImagQuadField p.D) * (dat.y2 : ImagQuadField p.D) =
      (dat.beta1 : ImagQuadField p.D) * ImagQuadField.conj (dat.alpha2 : ImagQuadField p.D) :=
    (eq_div_iff hy2_ne).mp hdef
  rw [dat.hgamma2_eq, dat.hbeta1_eq, dat.halpha2_eq] at heq
  have him := congrArg QuadraticAlgebra.im heq
  simp only [ImagQuadField.mkHalf, ImagQuadField.conj, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_natCast] at him
  have hq : (dat.v1 : ℚ) * (dat.w2 : ℚ) =
      (dat.u1 : ℚ) * (dat.q2 : ℚ) + 2 * (dat.y2 : ℚ) * (dat.n2 : ℚ) := by
    linarith
  exact_mod_cast hq

private lemma datum_v1_mul_w3 {p : Rank2Pair} (dat : Rank2Datum p) :
    dat.v1 * dat.w3 = dat.u1 * dat.q3 + 2 * (dat.y3 : ℤ) * dat.n3 := by
  have hy3_ne : (dat.y3 : ImagQuadField p.D) ≠ 0 := by
    exact_mod_cast (by have := dat.hy3_gt; omega : dat.y3 ≠ 0)
  have hdef := dat.hgamma3_def
  rw [quadAlg_div_eq_field_div] at hdef
  have heq : (dat.gamma3 : ImagQuadField p.D) * (dat.y3 : ImagQuadField p.D) =
      (dat.beta1 : ImagQuadField p.D) * ImagQuadField.conj (dat.alpha3 : ImagQuadField p.D) :=
    (eq_div_iff hy3_ne).mp hdef
  rw [dat.hgamma3_eq, dat.hbeta1_eq, dat.halpha3_eq] at heq
  have him := congrArg QuadraticAlgebra.im heq
  simp only [ImagQuadField.mkHalf, ImagQuadField.conj, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_natCast] at him
  have hq : (dat.v1 : ℚ) * (dat.w3 : ℚ) =
      (dat.u1 : ℚ) * (dat.q3 : ℚ) + 2 * (dat.y3 : ℚ) * (dat.n3 : ℚ) := by
    linarith
  exact_mod_cast hq

private lemma ideal_cube_inj {D : ℕ} [Fact (IsNegFundDisc D)]
    {a b : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) (h : a ^ 3 = b ^ 3) : a = b := by
  have ha0 : a ≠ 0 := by rwa [Submodule.zero_eq_bot]
  have hb0 : b ≠ 0 := by rwa [Submodule.zero_eq_bot]
  have hfac : UniqueFactorizationMonoid.normalizedFactors (a ^ 3) =
      UniqueFactorizationMonoid.normalizedFactors (b ^ 3) := by rw [h]
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_pow] at hfac
  have hfac' : UniqueFactorizationMonoid.normalizedFactors a =
      UniqueFactorizationMonoid.normalizedFactors b := by
    ext q
    have hcnt := congrArg (Multiset.count q) hfac
    simp only [Multiset.count_nsmul] at hcnt
    omega
  have hassoc : Associated a b :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors ha0 hb0).mpr
      hfac'
  rcases hassoc with ⟨u, hu⟩
  have hu1 : (u : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) = 1 := by
    rw [Ideal.one_eq_top]
    apply top_unique
    calc (⊤ : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
        = (1 : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) := Ideal.one_eq_top.symm
      _ = ((u⁻¹ : (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))ˣ) :
            Ideal (NumberField.RingOfIntegers (ImagQuadField D))) *
          (u : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) := u.inv_mul.symm
      _ ≤ (u : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) := Ideal.mul_le_right
  simpa [hu1] using hu

private lemma datum_u1_from_params {p : Rank2Pair} (dat : Rank2Datum p) {B : ℝ}
    (hB : 2 ≤ B) (hD_ge : B ^ 4 ≤ (p.D : ℝ)) (hD_lt : (p.D : ℝ) < 2 * B ^ 4)
    {r2 r3 r4 : ℤ} {d' y2 y3 g : ℕ} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1)
    (hv1 : 1 ≤ dat.v1) (hM1 : dat.M1 = 0)
    (hy2 : dat.y2 = y2) (hy3 : dat.y3 = y3)
    (ht : IsM1ZeroTuple B (M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p.D g))
    (hq2 : dat.q2 = (g : ℤ) * r2 ^ 3)
    (hq3 : dat.q3 = (g : ℤ) * r3 ^ 3)
    (hq4 : dat.q4 = (g : ℤ) * r4 ^ 3)
    (hn2 : dat.n2 = σ * (d' : ℤ) * (g : ℤ) * r2) :
    σ * (d' : ℤ) * (r2 * r3 * r4) ^ 2 * dat.u1 =
      -(M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p.D g).S2 := by
  obtain ⟨_, ⟨r2', r3', r4', g', d'', σ', rfl, Z2', Z3', Z4', S2',
    hZ2', hZ3', hZ4', hS2', hdom, _, _, h1, _, h3⟩, _⟩ :=
    m1_zero_step1_reduction dat hB hD_ge hD_lt hv1 hM1
  have hgcd1 : Nat.gcd (Nat.gcd (r2.natAbs ^ 3) (r3.natAbs ^ 3)) (r4.natAbs ^ 3) = 1 :=
    gcd3_cubes_eq_one_of_isPrimVec ht.r_prim
  have hgcd2 : Nat.gcd (Nat.gcd (r2'.natAbs ^ 3) (r3'.natAbs ^ 3)) (r4'.natAbs ^ 3) = 1 :=
    gcd3_cubes_eq_one_of_isPrimVec hdom.1
  have ha2 : g * r2.natAbs ^ 3 = g' * r2'.natAbs ^ 3 := by
    have h := hq2.symm.trans h1.2.1
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h
  have ha3 : g * r3.natAbs ^ 3 = g' * r3'.natAbs ^ 3 := by
    have h := hq3.symm.trans h1.2.2.1
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h
  have ha4 : g * r4.natAbs ^ 3 = g' * r4'.natAbs ^ 3 := by
    have h := hq4.symm.trans h1.2.2.2.1
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h
  have hg_eq : g = g' := by
    calc g = g * Nat.gcd (Nat.gcd (r2.natAbs ^ 3) (r3.natAbs ^ 3)) (r4.natAbs ^ 3) := by
            rw [hgcd1, mul_one]
      _ = Nat.gcd (Nat.gcd (g * r2.natAbs ^ 3) (g * r3.natAbs ^ 3)) (g * r4.natAbs ^ 3) := by
            rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
      _ = Nat.gcd (Nat.gcd (g' * r2'.natAbs ^ 3) (g' * r3'.natAbs ^ 3)) (g' * r4'.natAbs ^ 3) := by
            rw [ha2, ha3, ha4]
      _ = g' * Nat.gcd (Nat.gcd (r2'.natAbs ^ 3) (r3'.natAbs ^ 3)) (r4'.natAbs ^ 3) := by
            rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
      _ = g' := by rw [hgcd2, mul_one]
  subst hg_eq
  have hg_ne : (g : ℤ) ≠ 0 := by have : 1 ≤ g := ht.g_pos; omega
  have hr2_eq : r2 = r2' := int_cube_inj (mul_left_cancel₀ hg_ne (hq2.symm.trans h1.2.1))
  have hr3_eq : r3 = r3' := int_cube_inj (mul_left_cancel₀ hg_ne (hq3.symm.trans h1.2.2.1))
  have hr4_eq : r4 = r4' := int_cube_inj (mul_left_cancel₀ hg_ne (hq4.symm.trans h1.2.2.2.1))
  subst hr2_eq hr3_eq hr4_eq
  have hr2_ne : r2 ≠ 0 := by
    rintro rfl
    have h0 : 1 ≤ |(0 : ℤ)| := ht.r2_abs_ge_one
    norm_num at h0
  have hsd : σ * (d' : ℤ) = σ' * (d'' : ℤ) := by
    have h := hn2.symm.trans h1.2.2.2.2.1
    have hmul : (σ * (d' : ℤ)) * ((g : ℤ) * r2) = (σ' * (d'' : ℤ)) * ((g : ℤ) * r2) := by
      linarith
    exact mul_right_cancel₀ (mul_ne_zero hg_ne hr2_ne) hmul
  have hd'_eq : d' = d'' := by
    have h1' : (σ * (d' : ℤ)).natAbs = d' := by
      rcases hσ with rfl | rfl <;> simp
    have h2' : (σ' * (d'' : ℤ)).natAbs = d'' := by
      rcases hdom.2.2.2.2 with rfl | rfl <;> simp
    rw [← h1', ← h2', hsd]
  subst hd'_eq
  have hd'_ne : (d' : ℤ) ≠ 0 := by have : 1 ≤ d' := ht.d'_pos; omega
  have hσ_eq : σ = σ' := mul_right_cancel₀ hd'_ne hsd
  subst hσ_eq
  have hZ2_eq : Z2' = (M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p.D g).Z2 := by
    simp [M1ZeroTuple.Z2, hZ2', hy2]
  have hZ3_eq : Z3' = (M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p.D g).Z3 := by
    simp [M1ZeroTuple.Z3, hZ3', hy3]
  have hZ4_eq : Z4' = (M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p.D g).Z4 := by
    simp only [M1ZeroTuple.Z4]
    linarith [h3.1, hZ2_eq, hZ3_eq]
  have hS2_eq : S2' = (M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p.D g).S2 := by
    simp [M1ZeroTuple.S2, hS2', hZ2_eq, hZ3_eq, hZ4_eq]
  rw [← hS2_eq]
  exact h3.2.1

private lemma rank2Pair_unique_of_sign {B : ℝ} (hB : 2 ≤ B)
    (r2 r3 r4 : ℤ) (d' y2 y3 : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    {p₁ p₂ : Rank2Pair}
    (hp₁ : B ^ 4 ≤ (p₁.D : ℝ) ∧ (p₁.D : ℝ) < 2 * B ^ 4 ∧
      ∃ (dat : Rank2Datum p₁) (g : ℕ),
        1 ≤ dat.v1 ∧ dat.M1 = 0 ∧ dat.y2 = y2 ∧ dat.y3 = y3 ∧
        IsM1ZeroTuple B (M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p₁.D g) ∧
        dat.v1 = (g : ℤ) * r2 * r3 * r4 ∧
        dat.q2 = (g : ℤ) * r2 ^ 3 ∧ dat.q3 = (g : ℤ) * r3 ^ 3 ∧
        dat.q4 = (g : ℤ) * r4 ^ 3 ∧
        dat.n2 = σ * (d' : ℤ) * (g : ℤ) * r2 ∧
        dat.n3 = σ * (d' : ℤ) * (g : ℤ) * r3 ∧
        dat.n4 = σ * (d' : ℤ) * (g : ℤ) * r4)
    (hp₂ : B ^ 4 ≤ (p₂.D : ℝ) ∧ (p₂.D : ℝ) < 2 * B ^ 4 ∧
      ∃ (dat : Rank2Datum p₂) (g : ℕ),
        1 ≤ dat.v1 ∧ dat.M1 = 0 ∧ dat.y2 = y2 ∧ dat.y3 = y3 ∧
        IsM1ZeroTuple B (M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p₂.D g) ∧
        dat.v1 = (g : ℤ) * r2 * r3 * r4 ∧
        dat.q2 = (g : ℤ) * r2 ^ 3 ∧ dat.q3 = (g : ℤ) * r3 ^ 3 ∧
        dat.q4 = (g : ℤ) * r4 ^ 3 ∧
        dat.n2 = σ * (d' : ℤ) * (g : ℤ) * r2 ∧
        dat.n3 = σ * (d' : ℤ) * (g : ℤ) * r3 ∧
        dat.n4 = σ * (d' : ℤ) * (g : ℤ) * r4) :
    p₁ = p₂ := by
  obtain ⟨hD1_ge, hD1_lt, dat₁, g₁, hv1_1, hM1_1, hy2_1, hy3_1, ht₁,
    hv1_eq1, hq2_1, hq3_1, hq4_1, hn2_1, hn3_1, _⟩ := hp₁
  obtain ⟨hD2_ge, hD2_lt, dat₂, g₂, hv1_2, hM1_2, hy2_2, hy3_2, ht₂,
    hv1_eq2, hq2_2, hq3_2, hq4_2, hn2_2, hn3_2, _⟩ := hp₂
  obtain ⟨hD_eq, hg_eq⟩ := m1ZeroTuple_unique_D_g B _ _ ht₁ ht₂ rfl rfl rfl rfl rfl rfl
  dsimp only at hD_eq hg_eq
  subst hg_eq
  rcases p₁ with ⟨D₁, hgt₁, H₁, hH₁⟩
  rcases p₂ with ⟨D₂, hgt₂, H₂, hH₂⟩
  dsimp only at *
  subst hD_eq
  have hu1_1 := datum_u1_from_params dat₁ hB hD1_ge hD1_lt hσ hv1_1 hM1_1 hy2_1 hy3_1 ht₁
    hq2_1 hq3_1 hq4_1 hn2_1
  have hu1_2 := datum_u1_from_params dat₂ hB hD2_ge hD2_lt hσ hv1_2 hM1_2 hy2_2 hy3_2 ht₂
    hq2_2 hq3_2 hq4_2 hn2_2
  have hcoeff_ne : σ * (d' : ℤ) * (r2 * r3 * r4) ^ 2 ≠ 0 := by
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hd'_ne : (d' : ℤ) ≠ 0 := by have : 1 ≤ d' := ht₁.d'_pos; omega
    have hr_ne : (r2 * r3 * r4) ^ 2 ≠ 0 := by have : 0 < r2 * r3 * r4 := ht₁.r_prod_pos; positivity
    exact mul_ne_zero (mul_ne_zero hσ_ne hd'_ne) hr_ne
  have hu1_eq : dat₁.u1 = dat₂.u1 := mul_left_cancel₀ hcoeff_ne (hu1_1.trans hu1_2.symm)
  have hv1_eq : dat₁.v1 = dat₂.v1 := hv1_eq1.trans hv1_eq2.symm
  have hq2_eq : dat₁.q2 = dat₂.q2 := hq2_1.trans hq2_2.symm
  have hq3_eq : dat₁.q3 = dat₂.q3 := hq3_1.trans hq3_2.symm
  have hn2_eq : dat₁.n2 = dat₂.n2 := hn2_1.trans hn2_2.symm
  have hn3_eq : dat₁.n3 = dat₂.n3 := hn3_1.trans hn3_2.symm
  have hy2_eq : dat₁.y2 = dat₂.y2 := hy2_1.trans hy2_2.symm
  have hy3_eq : dat₁.y3 = dat₂.y3 := hy3_1.trans hy3_2.symm
  have hv1_ne : dat₁.v1 ≠ 0 := by omega
  have hw2_eq : dat₁.w2 = dat₂.w2 := by
    apply mul_left_cancel₀ hv1_ne
    have h1 := datum_v1_mul_w2 dat₁
    have h2 := datum_v1_mul_w2 dat₂
    rw [h1, hu1_eq, hq2_eq, hy2_eq, hn2_eq, ← h2, hv1_eq]
  have hw3_eq : dat₁.w3 = dat₂.w3 := by
    apply mul_left_cancel₀ hv1_ne
    have h1 := datum_v1_mul_w3 dat₁
    have h2 := datum_v1_mul_w3 dat₂
    rw [h1, hu1_eq, hq3_eq, hy3_eq, hn3_eq, ← h2, hv1_eq]
  have halpha2_eq : dat₁.alpha2 = dat₂.alpha2 :=
    Subtype.ext (dat₁.halpha2_eq.trans (by rw [hw2_eq, hq2_eq]; exact dat₂.halpha2_eq.symm))
  have halpha3_eq : dat₁.alpha3 = dat₂.alpha3 :=
    Subtype.ext (dat₁.halpha3_eq.trans (by rw [hw3_eq, hq3_eq]; exact dat₂.halpha3_eq.symm))
  have ha2_eq : dat₁.a2 = dat₂.a2 :=
    ideal_cube_inj dat₁.ha2_prim.1 dat₂.ha2_prim.1
      (by rw [← dat₁.halpha2_span, ← dat₂.halpha2_span, halpha2_eq])
  have ha3_eq : dat₁.a3 = dat₂.a3 :=
    ideal_cube_inj dat₁.ha3_prim.1 dat₂.ha3_prim.1
      (by rw [← dat₁.halpha3_span, ← dat₂.halpha3_span, halpha3_eq])
  have hc2_eq : dat₁.c2 = dat₂.c2 := by
    rw [← dat₁.ha2_class, ← dat₂.ha2_class]
    congr 1
    exact Subtype.ext ha2_eq
  have hc1c2_eq : dat₁.c1 * dat₁.c2 = dat₂.c1 * dat₂.c2 := by
    rw [← dat₁.ha3_class, ← dat₂.ha3_class]
    congr 1
    exact Subtype.ext ha3_eq
  have hc1_eq : dat₁.c1 = dat₂.c1 := by
    rw [hc2_eq] at hc1c2_eq
    exact mul_right_cancel hc1c2_eq
  have hH_eq : H₁ = H₂ := by
    have h1 := dat₁.hH_gen
    have h2 := dat₂.hH_gen
    dsimp only at h1 h2
    rw [h1, h2, hc1_eq, hc2_eq]
  exact Rank2Pair.mk_eq_mk_iff.mpr hH_eq

private def quadRootSet (n : ℕ) : Set (ZMod n) :=
  {lam : ZMod n | lam ^ 2 + lam + 1 = 0}

private lemma no_quad_root_zmod2 : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide

private lemma no_quad_root_zmod9 : ∀ x : ZMod 9, x ^ 2 + x + 1 ≠ 0 := by decide

private lemma quad_root_zmod3_eq_one : ∀ x : ZMod 3, x ^ 2 + x + 1 = 0 → x = 1 := by decide

private lemma ncard_quadRootSet_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    Set.ncard (quadRootSet (p ^ e)) ≤ 2 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hemp : quadRootSet (2 ^ e) = ∅ := by
      ext lam
      simp only [quadRootSet, Set.mem_empty_iff_false, iff_false]
      intro hlam
      have hdvd : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
      have h0 := congrArg (ZMod.castHom hdvd (ZMod 2)) hlam
      simp only [map_add, map_pow, map_one, map_zero] at h0
      exact no_quad_root_zmod2 _ h0
    rw [hemp, Set.ncard_empty]
    omega
  · by_cases hp3 : p = 3
    · subst hp3
      by_cases he1 : e = 1
      · subst he1
        have hsub : quadRootSet (3 ^ 1) ⊆ {1} := by
          intro x hx
          simp only [Set.mem_singleton_iff]
          exact quad_root_zmod3_eq_one x hx
        calc Set.ncard (quadRootSet (3 ^ 1))
            ≤ Set.ncard ({1} : Set (ZMod (3 ^ 1))) :=
              Set.ncard_le_ncard hsub (Set.finite_singleton 1)
          _ = 1 := Set.ncard_singleton 1
          _ ≤ 2 := by omega
      · have hemp : quadRootSet (3 ^ e) = ∅ := by
          ext lam
          simp only [quadRootSet, Set.mem_empty_iff_false, iff_false]
          intro hlam
          have hdvd : 9 ∣ 3 ^ e := by
            have : 3 ^ 2 ∣ 3 ^ e := Nat.pow_dvd_pow 3 (by omega)
            simpa using this
          have h0 := congrArg (ZMod.castHom hdvd (ZMod 9)) hlam
          simp only [map_add, map_pow, map_one, map_zero] at h0
          exact no_quad_root_zmod9 _ h0
        rw [hemp, Set.ncard_empty]
        omega
    · have hp_gt2 : 2 < p := by have := hp.two_le; omega
      have hcop2 : Nat.Coprime 2 (p ^ e) := by
        apply Nat.Coprime.pow_right
        exact (Nat.prime_two.coprime_iff_not_dvd).mpr (fun hd => hp2 (hp.eq_one_or_self_of_dvd 2 hd |>.resolve_left (by norm_num)).symm)
      have hcop3 : Nat.Coprime 3 (p ^ e) := by
        apply Nat.Coprime.pow_right
        exact (Nat.prime_three.coprime_iff_not_dvd).mpr (fun hd => hp3 (hp.eq_one_or_self_of_dvd 3 hd |>.resolve_left (by norm_num)).symm)
      have hu2 : IsUnit (2 : ZMod (p ^ e)) := by
        simpa using (ZMod.isUnit_iff_coprime 2 (p ^ e)).mpr hcop2
      have hu3 : IsUnit (3 : ZMod (p ^ e)) := by
        simpa using (ZMod.isUnit_iff_coprime 3 (p ^ e)).mpr hcop3
      let U : (ZMod (p ^ e))ˣ := hu3.neg.unit
      have hU_val : (U : ZMod (p ^ e)) = -3 := rfl
      have hsq_eq : ∀ lam ∈ quadRootSet (p ^ e), (2 * lam + 1) ^ 2 = (U : ZMod (p ^ e)) := by
        intro lam hlam
        rw [hU_val]
        have h : lam ^ 2 + lam + 1 = 0 := hlam
        linear_combination 4 * h
      have hmul_inv : ∀ lam ∈ quadRootSet (p ^ e),
          (2 * lam + 1) * ((2 * lam + 1) * ((U⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))) = 1 := by
        intro lam hlam
        calc (2 * lam + 1) * ((2 * lam + 1) * ((U⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)))
            = (2 * lam + 1) ^ 2 * ((U⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) := by ring
          _ = (U : ZMod (p ^ e)) * ((U⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) := by rw [hsq_eq lam hlam]
          _ = 1 := U.mul_inv
      let f : quadRootSet (p ^ e) → {x : (ZMod (p ^ e))ˣ // x ^ 2 = U} :=
        fun lam => ⟨⟨2 * lam.1 + 1,
            (2 * lam.1 + 1) * ((U⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)),
            hmul_inv lam.1 lam.2,
            by rw [mul_comm]; exact hmul_inv lam.1 lam.2⟩,
          by
            apply Units.ext
            simpa [Units.val_pow_eq_pow_val] using hsq_eq lam.1 lam.2⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        have hval : (2 * a.1 + 1 : ZMod (p ^ e)) = 2 * b.1 + 1 := by
          have := congrArg (fun z : {x : (ZMod (p ^ e))ˣ // x ^ 2 = U} => (z.1 : ZMod (p ^ e))) hab
          simpa [f] using this
        have hmul : (2 : ZMod (p ^ e)) * a.1 = 2 * b.1 := by linear_combination hval
        apply Subtype.ext
        exact hu2.mul_left_cancel hmul
      rw [Set.ncard_def]
      exact (Nat.card_le_card_of_injective f hf_inj).trans
        ((card_unit_cube_roots_prime_pow hp he U).2.2.2.2 hp_gt2)

private lemma ncard_quadRootSet_mul_of_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    Set.ncard (quadRootSet (a * b)) = Set.ncard (quadRootSet a) * Set.ncard (quadRootSet b) := by
  have : NeZero a := ⟨Nat.ne_of_gt ha⟩
  have : NeZero b := ⟨Nat.ne_of_gt hb⟩
  have : NeZero (a * b) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)⟩
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  let eqv : quadRootSet (a * b) ≃ quadRootSet a × quadRootSet b :=
    { toFun := fun x =>
        (⟨(e x.1).1, by
            have h := congrArg (fun z => (e z).1) x.2
            simpa [quadRootSet] using h⟩,
         ⟨(e x.1).2, by
            have h := congrArg (fun z => (e z).2) x.2
            simpa [quadRootSet] using h⟩)
      invFun := fun y =>
        ⟨e.symm (y.1.1, y.2.1), by
          apply e.injective
          simp only [RingEquiv.apply_symm_apply, map_add, map_pow, map_one, map_zero]
          ext
          · exact y.1.2
          · exact y.2.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
  rw [Set.ncard_def, Set.ncard_def, Set.ncard_def]
  exact (Nat.card_congr eqv).trans (Nat.card_prod _ _)

private lemma ncard_quadRootSet_le (n : ℕ) (hn : 1 ≤ n) :
    Set.ncard (quadRootSet n) ≤ 2 ^ smallOmega n := (by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have hcard : Set.ncard (quadRootSet 1) ≤ Nat.card (ZMod 1) := by
        rw [Set.ncard_def]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have h1 : Nat.card (ZMod 1) = 1 := by simp
      have h2 : smallOmega 1 = 0 := by simp [smallOmega]
      rw [h1] at hcard
      rw [h2]
      simpa using hcard
    · have hp : n.minFac.Prime := Nat.minFac_prime hn1
      have hn0 : n ≠ 0 := by omega
      set p := n.minFac
      set e := n.factorization p
      have he : 1 ≤ e :=
        (hp.dvd_iff_one_le_factorization hn0).mp (Nat.minFac_dvd n)
      set a := p ^ e
      set b := n / a
      have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have ha_pos : 1 ≤ a := Nat.one_le_pow e p hp.pos
      have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun hb0 => by
        rw [hb0, mul_zero] at hab
        omega
      have hcop : Nat.Coprime a b := (Nat.coprime_ordCompl hp hn0).pow_left e
      have homega_a : smallOmega a = 1 := by
        simp [smallOmega, a, Nat.primeFactors_pow p (by omega : e ≠ 0), hp.primeFactors]
      by_cases hb1 : b = 1
      · have hna : n = a := by rw [← hab, hb1, mul_one]
        rw [hna, homega_a, pow_one]
        exact ncard_quadRootSet_prime_pow hp he
      · have ha_gt1 : 1 < a := by
          calc 1 < p := hp.one_lt
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
        have hb_lt : b < n := by
          rw [← hab]
          exact lt_mul_of_one_lt_left hb_pos ha_gt1
        have homega_ab : smallOmega n = smallOmega a + smallOmega b := by
          rw [← hab, smallOmega, smallOmega, smallOmega,
            Nat.primeFactors_mul (by omega) (by omega),
            Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
        rw [← hab, ncard_quadRootSet_mul_of_coprime ha_pos hb_pos hcop, hab, homega_ab, pow_add,
          homega_a, pow_one]
        exact Nat.mul_le_mul (ncard_quadRootSet_prime_pow hp he) (ih b hb_lt hb_pos)
  )

private lemma latticeCovolume_m1ZeroLatticeReal {d2 : ℕ} (hd2 : 1 ≤ d2) (k : ℤ) :
    latticeCovolume (m1ZeroLatticeReal d2 k) = (d2 : ℝ) := by
  have hd2_pos : (0 : ℝ) < (d2 : ℝ) := Nat.cast_pos.mpr (by omega)
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 0, (k : ℝ) * x 0 + (d2 : ℝ) * x 1]
      invFun := fun y => ![y 0, (y 1 - (k : ℝ) * y 0) / (d2 : ℝ)]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x => by
        ext i; fin_cases i
        · simp
        · simp; rw [mul_div_cancel_left₀ _ hd2_pos.ne']
      right_inv := fun y => by
        ext i; fin_cases i
        · simp
        · simp; rw [mul_div_cancel₀ _ hd2_pos.ne']; ring }
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := (Pi.basisFun ℝ (Fin 2)).map e
  have hb0 : b 0 = ![1, (k : ℝ)] := by
    ext i; fin_cases i <;> simp [b, e]
  have hb1 : b 1 = ![0, (d2 : ℝ)] := by
    ext i; fin_cases i <;> simp [b, e]
  have hspan : m1ZeroLatticeReal d2 k = Submodule.span ℤ (Set.range b) := by
    apply le_antisymm
    · rintro w ⟨v, hv, rfl⟩
      have hmod : Int.ModEq (d2 : ℤ) (v 1) (k * v 0) := hv
      obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd.mp hmod.symm)
      have hv1 : v 1 = k * v 0 + (d2 : ℤ) * c := by linarith
      have hw : intVec2ToReal v = v 0 • b 0 + c • b 1 := by
        ext i
        fin_cases i
        · simp [intVec2ToReal, hb0, hb1, zsmul_eq_mul]
        · simp [intVec2ToReal, hb0, hb1, hv1]
          ring
      rw [hw]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro w ⟨i, rfl⟩
      fin_cases i
      · refine ⟨![1, k], ?_, ?_⟩
        · show Int.ModEq (d2 : ℤ) k (k * 1)
          rw [mul_one]
        · ext j; fin_cases j <;> simp [intVec2ToReal, hb0]
      · refine ⟨![0, (d2 : ℤ)], ?_, ?_⟩
        · show Int.ModEq (d2 : ℤ) (d2 : ℤ) (k * 0)
          rw [mul_zero]
          exact Int.modEq_zero_iff_dvd.mpr dvd_rfl
        · ext j; fin_cases j <;> simp [intVec2ToReal, hb1]
  rw [latticeCovolume, hspan,
    ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain b _),
    MeasureTheory.measureReal_def, ZSpan.volume_fundamentalDomain b,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  have hmdet : (Matrix.of b).det = (d2 : ℝ) := by
    rw [Matrix.det_fin_two]
    simp [hb0, hb1]
  rw [hmdet, abs_of_pos hd2_pos]

theorem m1_zero_recovery_and_lattice :
    (∀ D D' g g' : ℕ, 1 ≤ D → 1 ≤ D' → 1 ≤ g → 1 ≤ g' →
      D * g ^ 2 = D' * g' ^ 2 → IsNegFundDisc D → IsNegFundDisc D' →
      D = D' ∧ g = g') ∧
    ((∀ (B : ℝ) (t₁ t₂ : M1ZeroTuple),
        IsM1ZeroTuple B t₁ → IsM1ZeroTuple B t₂ →
        t₁.r2 = t₂.r2 → t₁.r3 = t₂.r3 → t₁.r4 = t₂.r4 →
        t₁.d' = t₂.d' → t₁.y2 = t₂.y2 → t₁.y3 = t₂.y3 →
        t₁.D = t₂.D ∧ t₁.g = t₂.g) ∧
      (∀ (B : ℝ), 2 ≤ B → ∀ (r2 r3 r4 : ℤ) (d' y2 y3 : ℕ) (σ : ℤ),
        (σ = 1 ∨ σ = -1) →
        ∀ (p₁ p₂ : Rank2Pair),
          (B ^ 4 ≤ (p₁.D : ℝ) ∧ (p₁.D : ℝ) < 2 * B ^ 4 ∧
            ∃ (dat : Rank2Datum p₁) (g : ℕ),
              1 ≤ dat.v1 ∧ dat.M1 = 0 ∧ dat.y2 = y2 ∧ dat.y3 = y3 ∧
              IsM1ZeroTuple B (M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p₁.D g) ∧
              dat.v1 = (g : ℤ) * r2 * r3 * r4 ∧
              dat.q2 = (g : ℤ) * r2 ^ 3 ∧ dat.q3 = (g : ℤ) * r3 ^ 3 ∧
              dat.q4 = (g : ℤ) * r4 ^ 3 ∧
              dat.n2 = σ * (d' : ℤ) * (g : ℤ) * r2 ∧
              dat.n3 = σ * (d' : ℤ) * (g : ℤ) * r3 ∧
              dat.n4 = σ * (d' : ℤ) * (g : ℤ) * r4) →
          (B ^ 4 ≤ (p₂.D : ℝ) ∧ (p₂.D : ℝ) < 2 * B ^ 4 ∧
            ∃ (dat : Rank2Datum p₂) (g : ℕ),
              1 ≤ dat.v1 ∧ dat.M1 = 0 ∧ dat.y2 = y2 ∧ dat.y3 = y3 ∧
              IsM1ZeroTuple B (M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p₂.D g) ∧
              dat.v1 = (g : ℤ) * r2 * r3 * r4 ∧
              dat.q2 = (g : ℤ) * r2 ^ 3 ∧ dat.q3 = (g : ℤ) * r3 ^ 3 ∧
              dat.q4 = (g : ℤ) * r4 ^ 3 ∧
              dat.n2 = σ * (d' : ℤ) * (g : ℤ) * r2 ∧
              dat.n3 = σ * (d' : ℤ) * (g : ℤ) * r3 ∧
              dat.n4 = σ * (d' : ℤ) * (g : ℤ) * r4) →
          p₁ = p₂) ∧
      (∀ (B : ℝ), 2 ≤ B → ∀ (r2 r3 r4 : ℤ) (d' y2 y3 : ℕ),
        Set.Finite {p : Rank2Pair |
          B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧
          ∃ (dat : Rank2Datum p) (g : ℕ) (σ : ℤ),
            (σ = 1 ∨ σ = -1) ∧
            1 ≤ dat.v1 ∧ dat.M1 = 0 ∧ dat.y2 = y2 ∧ dat.y3 = y3 ∧
            IsM1ZeroTuple B (M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p.D g) ∧
            dat.v1 = (g : ℤ) * r2 * r3 * r4 ∧
            dat.q2 = (g : ℤ) * r2 ^ 3 ∧ dat.q3 = (g : ℤ) * r3 ^ 3 ∧
            dat.q4 = (g : ℤ) * r4 ^ 3 ∧
            dat.n2 = σ * (d' : ℤ) * (g : ℤ) * r2 ∧
            dat.n3 = σ * (d' : ℤ) * (g : ℤ) * r3 ∧
            dat.n4 = σ * (d' : ℤ) * (g : ℤ) * r4} ∧
        Set.ncard {p : Rank2Pair |
          B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧
          ∃ (dat : Rank2Datum p) (g : ℕ) (σ : ℤ),
            (σ = 1 ∨ σ = -1) ∧
            1 ≤ dat.v1 ∧ dat.M1 = 0 ∧ dat.y2 = y2 ∧ dat.y3 = y3 ∧
            IsM1ZeroTuple B (M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p.D g) ∧
            dat.v1 = (g : ℤ) * r2 * r3 * r4 ∧
            dat.q2 = (g : ℤ) * r2 ^ 3 ∧ dat.q3 = (g : ℤ) * r3 ^ 3 ∧
            dat.q4 = (g : ℤ) * r4 ^ 3 ∧
            dat.n2 = σ * (d' : ℤ) * (g : ℤ) * r2 ∧
            dat.n3 = σ * (d' : ℤ) * (g : ℤ) * r3 ∧
            dat.n4 = σ * (d' : ℤ) * (g : ℤ) * r4} ≤ 2)) ∧
    (∀ (B : ℝ) (t : M1ZeroTuple), IsM1ZeroTuple B t →
      t.d' = t.h * t.gh * t.d2 ∧
      t.H0 = t.h * t.gh ^ 2 * t.d2 ^ 2 ∧
      Nat.gcd (Nat.gcd t.Z2'.natAbs t.Z3'.natAbs) t.d2 = 1 ∧
      (t.d2 : ℤ) ∣ quadFormQ t.Z2' t.Z3' ∧
      ¬ (2 ∣ t.d2) ∧
      ¬ (9 ∣ t.d2) ∧
      (∀ p : ℕ, p.Prime → p ∣ t.d2 → p % 3 ≠ 2) ∧
      Set.Finite {lam : ZMod t.d2 | lam ^ 2 + lam + 1 = 0} ∧
      Set.ncard {lam : ZMod t.d2 | lam ^ 2 + lam + 1 = 0} ≤ 2 ^ smallOmega t.d2 ∧
      ∃ lam : ZMod t.d2,
        lam ^ 2 + lam + 1 = 0 ∧
        ![t.Z2', t.Z3'] ∈ m1ZeroLattice t.d2 (lam.val : ℤ) ∧
        latticeCovolume (m1ZeroLatticeReal t.d2 (lam.val : ℤ)) = (t.d2 : ℝ)) := by
  refine ⟨fun D D' g g' h1 h2 h3 h4 h5 h6 h7 => neg_fund_disc_mul_sq_inj h1 h2 h3 h4 h5 h6 h7,
    ⟨m1ZeroTuple_unique_D_g,
     fun B hB r2 r3 r4 d' y2 y3 σ hσ _ _ hp₁ hp₂ =>
       rank2Pair_unique_of_sign hB r2 r3 r4 d' y2 y3 σ hσ hp₁ hp₂,
     ?_,⟩, ?_⟩
  · intro B hB r2 r3 r4 d' y2 y3
    let Ssign : ℤ → Set Rank2Pair := fun σ =>
      {p : Rank2Pair |
        B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧
        ∃ (dat : Rank2Datum p) (g : ℕ),
          1 ≤ dat.v1 ∧ dat.M1 = 0 ∧ dat.y2 = y2 ∧ dat.y3 = y3 ∧
          IsM1ZeroTuple B (M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p.D g) ∧
          dat.v1 = (g : ℤ) * r2 * r3 * r4 ∧
          dat.q2 = (g : ℤ) * r2 ^ 3 ∧ dat.q3 = (g : ℤ) * r3 ^ 3 ∧
          dat.q4 = (g : ℤ) * r4 ^ 3 ∧
          dat.n2 = σ * (d' : ℤ) * (g : ℤ) * r2 ∧
          dat.n3 = σ * (d' : ℤ) * (g : ℤ) * r3 ∧
          dat.n4 = σ * (d' : ℤ) * (g : ℤ) * r4}
    have hsub1 : (Ssign 1).Subsingleton := fun p₁ hp₁ p₂ hp₂ =>
      rank2Pair_unique_of_sign hB r2 r3 r4 d' y2 y3 1 (Or.inl rfl) hp₁ hp₂
    have hsub2 : (Ssign (-1)).Subsingleton := fun p₁ hp₁ p₂ hp₂ =>
      rank2Pair_unique_of_sign hB r2 r3 r4 d' y2 y3 (-1) (Or.inr rfl) hp₁ hp₂
    have hcard_le1 : ∀ s : Set Rank2Pair, s.Subsingleton → Set.ncard s ≤ 1 := by
      intro s hs
      rcases hs.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp
    have hunion : {p : Rank2Pair |
        B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧
        ∃ (dat : Rank2Datum p) (g : ℕ) (σ : ℤ),
          (σ = 1 ∨ σ = -1) ∧
          1 ≤ dat.v1 ∧ dat.M1 = 0 ∧ dat.y2 = y2 ∧ dat.y3 = y3 ∧
          IsM1ZeroTuple B (M1ZeroTuple.mk r2 r3 r4 d' y2 y3 p.D g) ∧
          dat.v1 = (g : ℤ) * r2 * r3 * r4 ∧
          dat.q2 = (g : ℤ) * r2 ^ 3 ∧ dat.q3 = (g : ℤ) * r3 ^ 3 ∧
          dat.q4 = (g : ℤ) * r4 ^ 3 ∧
          dat.n2 = σ * (d' : ℤ) * (g : ℤ) * r2 ∧
          dat.n3 = σ * (d' : ℤ) * (g : ℤ) * r3 ∧
          dat.n4 = σ * (d' : ℤ) * (g : ℤ) * r4} = Ssign 1 ∪ Ssign (-1) := by
      ext p
      constructor
      · rintro ⟨h1, h2, dat, g, σ, rfl | rfl, rest⟩
        · exact Or.inl ⟨h1, h2, dat, g, rest⟩
        · exact Or.inr ⟨h1, h2, dat, g, rest⟩
      · rintro (⟨h1, h2, dat, g, rest⟩ | ⟨h1, h2, dat, g, rest⟩)
        · exact ⟨h1, h2, dat, g, 1, Or.inl rfl, rest⟩
        · exact ⟨h1, h2, dat, g, -1, Or.inr rfl, rest⟩
    rw [hunion]
    refine ⟨hsub1.finite.union hsub2.finite, ?_⟩
    calc Set.ncard (Ssign 1 ∪ Ssign (-1))
        ≤ Set.ncard (Ssign 1) + Set.ncard (Ssign (-1)) := Set.ncard_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hcard_le1 _ hsub1) (hcard_le1 _ hsub2)
      _ = 2 := rfl
  · intro B t ht
    have hd'_pos : 1 ≤ t.d' := ht.d'_pos
    have hh_dvd_d' : t.h ∣ t.d' := Nat.gcd_dvd_right _ _
    have hh_dvd_y2 : t.h ∣ t.y2 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have hh_dvd_y3 : t.h ∣ t.y3 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have hd'_fac1 : t.h * t.d1 = t.d' := Nat.mul_div_cancel' hh_dvd_d'
    have hh_pos : 1 ≤ t.h := Nat.pos_of_dvd_of_pos hh_dvd_d' (by omega)
    have hd1_pos : 1 ≤ t.d1 := by
      by_contra h
      have : t.d1 = 0 := by omega
      rw [this, mul_zero] at hd'_fac1
      omega
    have hgh_dvd_h : t.gh ∣ t.h := Nat.gcd_dvd_left _ _
    have hgh_dvd_d1 : t.gh ∣ t.d1 := Nat.gcd_dvd_right _ _
    have hh_fac : t.gh * t.h1 = t.h := Nat.mul_div_cancel' hgh_dvd_h
    have hd1_fac : t.gh * t.d2 = t.d1 := Nat.mul_div_cancel' hgh_dvd_d1
    have hgh_pos : 1 ≤ t.gh := Nat.pos_of_dvd_of_pos hgh_dvd_d1 (by omega)
    have hd2_pos : 1 ≤ t.d2 := by
      by_contra h
      have : t.d2 = 0 := by omega
      rw [this, mul_zero] at hd1_fac
      omega
    have hd'_eq : t.d' = t.h * t.gh * t.d2 := by
      calc t.d' = t.h * t.d1 := hd'_fac1.symm
        _ = t.h * (t.gh * t.d2) := by rw [hd1_fac]
        _ = t.h * t.gh * t.d2 := by ring
    have hH0_eq : t.H0 = t.h * t.gh ^ 2 * t.d2 ^ 2 := by
      rw [M1ZeroTuple.H0, hd'_eq]
      have hsq : (t.h * t.gh * t.d2) ^ 2 = t.h * (t.h * t.gh ^ 2 * t.d2 ^ 2) := by ring
      rw [hsq, Nat.mul_div_cancel_left _ (by omega : 0 < t.h)]
    have hy2_fac : t.h * t.y2' = t.y2 := Nat.mul_div_cancel' hh_dvd_y2
    have hy3_fac : t.h * t.y3' = t.y3 := Nat.mul_div_cancel' hh_dvd_y3
    have hZ2'_eq : t.Z2' = t.r3 ^ 2 * t.r4 ^ 2 * (t.y2' : ℤ) := by
      rw [M1ZeroTuple.Z2', M1ZeroTuple.Z2, ← hy2_fac]
      have hmul : t.r3 ^ 2 * t.r4 ^ 2 * ((t.h * t.y2' : ℕ) : ℤ) =
          (t.h : ℤ) * (t.r3 ^ 2 * t.r4 ^ 2 * (t.y2' : ℤ)) := by push_cast; ring
      rw [hmul, Int.mul_ediv_cancel_left _ (by omega : (t.h : ℤ) ≠ 0)]
    have hZ3'_eq : t.Z3' = t.r2 ^ 2 * t.r4 ^ 2 * (t.y3' : ℤ) := by
      rw [M1ZeroTuple.Z3', M1ZeroTuple.Z3, ← hy3_fac]
      have hmul : t.r2 ^ 2 * t.r4 ^ 2 * ((t.h * t.y3' : ℕ) : ℤ) =
          (t.h : ℤ) * (t.r2 ^ 2 * t.r4 ^ 2 * (t.y3' : ℤ)) := by push_cast; ring
      rw [hmul, Int.mul_ediv_cancel_left _ (by omega : (t.h : ℤ) ≠ 0)]
    have hZ2_fac : t.Z2 = (t.h : ℤ) * t.Z2' := by
      rw [hZ2'_eq, M1ZeroTuple.Z2, ← hy2_fac]; push_cast; ring
    have hZ3_fac : t.Z3 = (t.h : ℤ) * t.Z3' := by
      rw [hZ3'_eq, M1ZeroTuple.Z3, ← hy3_fac]; push_cast; ring
    have hd2_dvd_d' : t.d2 ∣ t.d' := by
      rw [hd'_eq]; exact dvd_mul_left _ _
    have hgcd_y'_d1 : Nat.gcd (Nat.gcd t.y2' t.y3') t.d1 = 1 := by
      have h1 : t.h * Nat.gcd (Nat.gcd t.y2' t.y3') t.d1 = t.h := by
        calc t.h * Nat.gcd (Nat.gcd t.y2' t.y3') t.d1
            = Nat.gcd (Nat.gcd (t.h * t.y2') (t.h * t.y3')) (t.h * t.d1) := by
                rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
          _ = Nat.gcd (Nat.gcd t.y2 t.y3) t.d' := by rw [hy2_fac, hy3_fac, hd'_fac1]
          _ = t.h := rfl
      exact Nat.mul_left_cancel (by omega : 0 < t.h) (by simpa using h1)
    have hcop_d2_r : Nat.Coprime t.d2 (t.r2 * t.r3 * t.r4).natAbs :=
      ht.coprime_d'_r.coprime_dvd_left hd2_dvd_d'
    have hcop_d2_r2 : Nat.Coprime t.d2 t.r2.natAbs :=
      hcop_d2_r.coprime_dvd_right (by
        rw [Int.natAbs_mul, Int.natAbs_mul]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hcop_d2_r3 : Nat.Coprime t.d2 t.r3.natAbs :=
      hcop_d2_r.coprime_dvd_right (by
        rw [Int.natAbs_mul, Int.natAbs_mul]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have hcop_d2_r4 : Nat.Coprime t.d2 t.r4.natAbs :=
      hcop_d2_r.coprime_dvd_right (by
        rw [Int.natAbs_mul]; exact dvd_mul_left _ _)
    have hgcd_Z' : Nat.gcd (Nat.gcd t.Z2'.natAbs t.Z3'.natAbs) t.d2 = 1 := by
      by_contra hne
      set g := Nat.gcd (Nat.gcd t.Z2'.natAbs t.Z3'.natAbs) t.d2
      have hp : g.minFac.Prime := Nat.minFac_prime hne
      have hpd : g.minFac ∣ g := Nat.minFac_dvd g
      have hp_d2 : g.minFac ∣ t.d2 := hpd.trans (Nat.gcd_dvd_right _ _)
      have hp_Z2' : g.minFac ∣ t.Z2'.natAbs :=
        hpd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      have hp_Z3' : g.minFac ∣ t.Z3'.natAbs :=
        hpd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      have hp_nr2 : ¬ g.minFac ∣ t.r2.natAbs := fun h =>
        hp.not_dvd_one (hcop_d2_r2 ▸ Nat.dvd_gcd hp_d2 h)
      have hp_nr3 : ¬ g.minFac ∣ t.r3.natAbs := fun h =>
        hp.not_dvd_one (hcop_d2_r3 ▸ Nat.dvd_gcd hp_d2 h)
      have hp_nr4 : ¬ g.minFac ∣ t.r4.natAbs := fun h =>
        hp.not_dvd_one (hcop_d2_r4 ▸ Nat.dvd_gcd hp_d2 h)
      have hp_y2' : g.minFac ∣ t.y2' := by
        rw [hZ2'_eq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
          Int.natAbs_natCast] at hp_Z2'
        rcases hp.dvd_mul.mp hp_Z2' with h34 | hy
        · rcases hp.dvd_mul.mp h34 with h3 | h4
          · exact absurd (hp.dvd_of_dvd_pow h3) hp_nr3
          · exact absurd (hp.dvd_of_dvd_pow h4) hp_nr4
        · exact hy
      have hp_y3' : g.minFac ∣ t.y3' := by
        rw [hZ3'_eq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
          Int.natAbs_natCast] at hp_Z3'
        rcases hp.dvd_mul.mp hp_Z3' with h24 | hy
        · rcases hp.dvd_mul.mp h24 with h2 | h4
          · exact absurd (hp.dvd_of_dvd_pow h2) hp_nr2
          · exact absurd (hp.dvd_of_dvd_pow h4) hp_nr4
        · exact hy
      have hp_d1 : g.minFac ∣ t.d1 := hp_d2.trans (by rw [← hd1_fac]; exact dvd_mul_left _ _)
      have : g.minFac ∣ Nat.gcd (Nat.gcd t.y2' t.y3') t.d1 :=
        Nat.dvd_gcd (Nat.dvd_gcd hp_y2' hp_y3') hp_d1
      rw [hgcd_y'_d1] at this
      exact hp.not_dvd_one this
    have hd2_dvd_Q : (t.d2 : ℤ) ∣ quadFormQ t.Z2' t.Z3' := by
      have hd'_dvd_S2 : (t.d' : ℤ) ∣ t.S2 := (dvd_mul_right _ _).trans ht.dvd_S2
      have hS2_id : t.S2 = (t.d' : ℤ) ^ 2 * (t.Z2 + t.Z3) - quadFormQ t.Z2 t.Z3 := by
        simp only [M1ZeroTuple.S2, M1ZeroTuple.Z4, quadFormQ]; ring
      have hd'_dvd_Q : (t.d' : ℤ) ∣ quadFormQ t.Z2 t.Z3 := by
        have h1 : (t.d' : ℤ) ∣ (t.d' : ℤ) ^ 2 * (t.Z2 + t.Z3) := by
          rw [sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        have h2 : quadFormQ t.Z2 t.Z3 = (t.d' : ℤ) ^ 2 * (t.Z2 + t.Z3) - t.S2 := by linarith
        rw [h2]
        exact dvd_sub h1 hd'_dvd_S2
      have hQ_scale : quadFormQ t.Z2 t.Z3 = (t.h : ℤ) ^ 2 * quadFormQ t.Z2' t.Z3' := by
        simp only [quadFormQ, hZ2_fac, hZ3_fac]; ring
      rw [hQ_scale, hd'_eq] at hd'_dvd_Q
      have hrew : ((t.h : ℤ) * (t.gh : ℤ)) * (t.d2 : ℤ) ∣
          ((t.h : ℤ) * (t.gh : ℤ)) * ((t.h1 : ℤ) * quadFormQ t.Z2' t.Z3') := by
        convert hd'_dvd_Q using 1
        · push_cast; ring
        · have : (t.h : ℤ) = (t.gh : ℤ) * (t.h1 : ℤ) := by exact_mod_cast hh_fac.symm
          calc ((t.h : ℤ) * (t.gh : ℤ)) * ((t.h1 : ℤ) * quadFormQ t.Z2' t.Z3')
              = (t.h : ℤ) * ((t.gh : ℤ) * (t.h1 : ℤ)) * quadFormQ t.Z2' t.Z3' := by ring
            _ = (t.h : ℤ) ^ 2 * quadFormQ t.Z2' t.Z3' := by rw [← this]; ring
      have hd2_dvd_h1Q : (t.d2 : ℤ) ∣ (t.h1 : ℤ) * quadFormQ t.Z2' t.Z3' :=
        (mul_dvd_mul_iff_left (by positivity : (t.h : ℤ) * (t.gh : ℤ) ≠ 0)).mp hrew
      have hcop_h1_d2 : Nat.Coprime t.h1 t.d2 :=
        Nat.coprime_div_gcd_div_gcd (show 0 < t.gh from hgh_pos)
      have hiscop : IsCoprime (t.d2 : ℤ) (t.h1 : ℤ) :=
        (Int.isCoprime_iff_gcd_eq_one).mpr (by simpa [Nat.gcd_comm] using hcop_h1_d2.symm)
      exact hiscop.dvd_of_dvd_mul_left hd2_dvd_h1Q
    have hcop_Z2'_d2 : Nat.Coprime t.Z2'.natAbs t.d2 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set g := Nat.gcd t.Z2'.natAbs t.d2
      have hp : g.minFac.Prime := Nat.minFac_prime hne
      have hpd : g.minFac ∣ g := Nat.minFac_dvd g
      have hp_Z2' : g.minFac ∣ t.Z2'.natAbs := hpd.trans (Nat.gcd_dvd_left _ _)
      have hp_d2 : g.minFac ∣ t.d2 := hpd.trans (Nat.gcd_dvd_right _ _)
      have hp_Z2'_int : (g.minFac : ℤ) ∣ t.Z2' := Int.natCast_dvd.mpr hp_Z2'
      have hp_Q : (g.minFac : ℤ) ∣ quadFormQ t.Z2' t.Z3' :=
        (Int.natCast_dvd_natCast.mpr hp_d2).trans hd2_dvd_Q
      have hp_Z3'sq : (g.minFac : ℤ) ∣ t.Z3' ^ 2 := by
        have h : t.Z3' ^ 2 = quadFormQ t.Z2' t.Z3' - t.Z2' * (t.Z2' + t.Z3') := by
          simp only [quadFormQ]; ring
        rw [h]
        exact dvd_sub hp_Q (dvd_mul_of_dvd_left hp_Z2'_int _)
      have hp_Z3' : g.minFac ∣ t.Z3'.natAbs :=
        hp.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp hp_Z3'sq)
      have : g.minFac ∣ Nat.gcd (Nat.gcd t.Z2'.natAbs t.Z3'.natAbs) t.d2 :=
        Nat.dvd_gcd (Nat.dvd_gcd hp_Z2' hp_Z3') hp_d2
      rw [hgcd_Z'] at this
      exact hp.not_dvd_one this
    have : NeZero t.d2 := ⟨Nat.ne_of_gt hd2_pos⟩
    have hZ2'_nonneg : 0 ≤ t.Z2' := by rw [hZ2'_eq]; positivity
    have hZ2'_unit : IsUnit (t.Z2' : ZMod t.d2) := by
      have h : (t.Z2' : ZMod t.d2) = (t.Z2'.natAbs : ZMod t.d2) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hZ2'_nonneg]
      rw [h]
      exact (ZMod.isUnit_iff_coprime t.Z2'.natAbs t.d2).mpr hcop_Z2'_d2
    let u : (ZMod t.d2)ˣ := hZ2'_unit.unit
    have hu_val : (u : ZMod t.d2) = (t.Z2' : ZMod t.d2) := rfl
    let lam : ZMod t.d2 := (t.Z3' : ZMod t.d2) * ((u⁻¹ : (ZMod t.d2)ˣ) : ZMod t.d2)
    have hlam_mul : lam * (t.Z2' : ZMod t.d2) = (t.Z3' : ZMod t.d2) := by
      simp only [lam, ← hu_val, mul_assoc, Units.inv_mul, mul_one]
    have hlam_root : lam ^ 2 + lam + 1 = 0 := by
      have hQ0 : ((quadFormQ t.Z2' t.Z3' : ℤ) : ZMod t.d2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd2_dvd_Q
      have hmul : (lam ^ 2 + lam + 1) * (u : ZMod t.d2) ^ 2 = 0 := by
        calc (lam ^ 2 + lam + 1) * (u : ZMod t.d2) ^ 2
            = (lam * (u : ZMod t.d2)) ^ 2 + (lam * (u : ZMod t.d2)) * (u : ZMod t.d2) +
                (u : ZMod t.d2) ^ 2 := by ring
          _ = (t.Z3' : ZMod t.d2) ^ 2 + (t.Z3' : ZMod t.d2) * (t.Z2' : ZMod t.d2) +
                (t.Z2' : ZMod t.d2) ^ 2 := by rw [hu_val, hlam_mul]
          _ = ((quadFormQ t.Z2' t.Z3' : ℤ) : ZMod t.d2) := by simp [quadFormQ]; ring
          _ = 0 := hQ0
      exact (u.isUnit.pow 2).mul_right_cancel (by simpa using hmul)
    have hnot2 : ¬ 2 ∣ t.d2 := by
      intro hd
      have h0 := congrArg (ZMod.castHom hd (ZMod 2)) hlam_root
      simp only [map_add, map_pow, map_one, map_zero] at h0
      exact no_quad_root_zmod2 _ h0
    have hnot9 : ¬ 9 ∣ t.d2 := by
      intro hd
      have h0 := congrArg (ZMod.castHom hd (ZMod 9)) hlam_root
      simp only [map_add, map_pow, map_one, map_zero] at h0
      exact no_quad_root_zmod9 _ h0
    have hp_mod3 : ∀ p : ℕ, p.Prime → p ∣ t.d2 → p % 3 ≠ 2 := by
      intro p hp hd hmod
      have : Fact p.Prime := ⟨hp⟩
      let x : ZMod p := ZMod.castHom hd (ZMod p) lam
      have hx : x ^ 2 + x + 1 = 0 := by
        have h0 := congrArg (ZMod.castHom hd (ZMod p)) hlam_root
        simp only [map_add, map_pow, map_one, map_zero] at h0
        exact h0
      have hx_ne0 : x ≠ 0 := by
        intro h0; rw [h0] at hx; norm_num at hx
      have hx_ne1 : x ≠ 1 := by
        intro h1
        rw [h1] at hx
        have h3 : (3 : ZMod p) = 0 := by linear_combination hx
        have hd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
        have : p = 3 := (Nat.prime_three.eq_one_or_self_of_dvd p hd3).resolve_left hp.ne_one
        omega
      let vx : (ZMod p)ˣ := Units.mk0 x hx_ne0
      have hvx3 : vx ^ 3 = 1 := by
        apply Units.ext
        change x ^ 3 = 1
        linear_combination (x - 1) * hx
      have hvx_ne1 : vx ≠ 1 := fun h => hx_ne1 (congrArg Units.val h)
      have hord : orderOf vx = 3 := by
        have hdvd := orderOf_dvd_of_pow_eq_one hvx3
        exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left
          (fun h1 => hvx_ne1 (orderOf_eq_one_iff.mp h1))
      have hdvd_card : 3 ∣ Fintype.card (ZMod p)ˣ := by
        rw [← hord]; exact orderOf_dvd_card
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hdvd_card
      have := hp.two_le
      omega
    refine ⟨hd'_eq, hH0_eq, hgcd_Z', hd2_dvd_Q, hnot2, hnot9, hp_mod3,
      Set.toFinite _, ncard_quadRootSet_le t.d2 hd2_pos, lam, hlam_root, ?_,
      latticeCovolume_m1ZeroLatticeReal hd2_pos (lam.val : ℤ)⟩
    show Int.ModEq (t.d2 : ℤ) t.Z3' ((lam.val : ℤ) * t.Z2')
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hlam_mul]

end Cl3SecondMoment
end
