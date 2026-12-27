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
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.L1_unit_cube_roots
import Formal.Cl3SecondMoment.L3_2_quad
import Formal.Cl3SecondMoment.L5_5a
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma isUnit_intCast_zmod_of_coprime {m : ℕ} {x : ℤ}
    (h : Nat.Coprime x.natAbs m) : IsUnit (x : ZMod m) := by
  have h1 : IsUnit ((x.natAbs : ℕ) : ZMod m) :=
    (ZMod.isUnit_iff_coprime x.natAbs m).mpr h
  rcases Int.natAbs_eq x with hx | hx
  · rw [hx, Int.cast_natCast]; exact h1
  · rw [hx, Int.cast_neg, Int.cast_natCast]; exact h1.neg

private lemma isUnit_intCast_zmod_prime_pow {p k : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : ¬ ((p : ℤ) ∣ x)) : IsUnit (x : ZMod (p ^ k)) := by
  have hndvd : ¬ (p ∣ x.natAbs) := by
    intro h
    exact hx (Int.natCast_dvd.mpr h)
  have hcop : Nat.Coprime x.natAbs (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  exact isUnit_intCast_zmod_of_coprime hcop

private lemma zmod_castHom_eq_cast {m n : ℕ} [NeZero n] (h : m ∣ n) (x : ZMod n) :
    ZMod.castHom h (ZMod m) x = ZMod.cast x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.cast_natCast h]

private lemma nat_finset_prod_dvd_of_coprime {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {f : ι → ℕ} {n : ℕ}
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) :
    ∏ i ∈ s, f i ∣ n := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · refine Nat.Coprime.prod_right fun b hb => ?_
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    · exact hdvd a (Finset.mem_insert_self a s)
    · exact ih (fun i hi j hj hij =>
          hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))

private lemma exact_val_of_truncValNat_lt {p e : ℕ} (hp : p.Prime) {x : ℤ}
    (hlt : truncValNat p e x < e) :
    x ≠ 0 ∧ x.natAbs.factorization p = truncValNat p e x ∧
      (p : ℤ) ^ truncValNat p e x ∣ x ∧
      ¬ ((p : ℤ) ∣ x / (p : ℤ) ^ truncValNat p e x) := by
  have hx : x ≠ 0 := by
    intro h0
    subst h0
    simp at hlt
  rw [truncValNat_of_ne_zero hx] at hlt ⊢
  have hmin : min e (x.natAbs.factorization p) = x.natAbs.factorization p := by
    omega
  rw [hmin]
  refine ⟨hx, rfl, ?_, ?_⟩
  · have hnat : p ^ (x.natAbs.factorization p) ∣ x.natAbs := Nat.ordProj_dvd x.natAbs p
    simpa [Nat.cast_pow] using Int.natCast_dvd.mpr hnat
  · intro hdvd
    have hnat : p ^ (x.natAbs.factorization p) ∣ x.natAbs := Nat.ordProj_dvd x.natAbs p
    have hdvd0 : (p : ℤ) ^ (x.natAbs.factorization p) ∣ x := by
      simpa [Nat.cast_pow] using Int.natCast_dvd.mpr hnat
    rcases hdvd with ⟨r, hr⟩
    have hx_eq : x = (p : ℤ) ^ (x.natAbs.factorization p + 1) * r := by
      calc x = (p : ℤ) ^ (x.natAbs.factorization p) * (x / (p : ℤ) ^ (x.natAbs.factorization p)) :=
            (Int.mul_ediv_cancel' hdvd0).symm
        _ = (p : ℤ) ^ (x.natAbs.factorization p) * ((p : ℤ) * r) := by rw [hr]
        _ = (p : ℤ) ^ (x.natAbs.factorization p + 1) * r := by rw [pow_succ]; ring
    have hdvd1 : (p : ℤ) ^ (x.natAbs.factorization p + 1) ∣ x := ⟨r, hx_eq⟩
    have hnat1 : p ^ (x.natAbs.factorization p + 1) ∣ x.natAbs := by
      rw [← Int.natCast_dvd, Nat.cast_pow]
      exact hdvd1
    have hle := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)).mp hnat1
    omega

private lemma exists_sort_fin3 (f : Fin 3 → ℕ) :
    ∃ i0 i1 i2 : Fin 3,
      i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧ f i0 ≤ f i1 ∧ f i1 ≤ f i2 := by
  rcases le_total (f 0) (f 1) with h01 | h10
  · rcases le_total (f 1) (f 2) with h12 | h21
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
    · rcases le_total (f 0) (f 2) with h02 | h20
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, h21⟩
      · exact ⟨2, 0, 1, by decide, by decide, by decide, h20, h01⟩
  · rcases le_total (f 0) (f 2) with h02 | h20
    · exact ⟨1, 0, 2, by decide, by decide, by decide, h10, h02⟩
    · rcases le_total (f 1) (f 2) with h12 | h21
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, h20⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, h21, h10⟩

private lemma fin3_exhaust {i0 i1 i2 : Fin 3}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) (m : Fin 3) :
    m = i0 ∨ m = i1 ∨ m = i2 := by
  have h01' : i0.val ≠ i1.val := fun h => h01 (Fin.ext h)
  have h02' : i0.val ≠ i2.val := fun h => h02 (Fin.ext h)
  have h12' : i1.val ≠ i2.val := fun h => h12 (Fin.ext h)
  have hval : m.val = i0.val ∨ m.val = i1.val ∨ m.val = i2.val := by omega
  rcases hval with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private lemma median3_eq_mid_of_sort {g : Fin 3 → ℕ} {i0 i1 i2 : Fin 3}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (hg21 : g i2 ≤ g i1) (hg10 : g i1 ≤ g i0) :
    median3 (g 0) (g 1) (g 2) = g i1 := by
  unfold median3
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> simp_all

private lemma localType_cond2_fin3 {τ : LocalType} {p : ℕ} (h : τ.IsValid p)
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hlt : τ.a + 2 * τ.fF j < τ.e) :
    τ.bF j + τ.fF k + τ.fF l = τ.a + 2 * τ.fF j := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all only [ne_eq, not_true_eq_false, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, LocalType.bF_zero, LocalType.bF_one, LocalType.bF_two,
      LocalType.fF_zero, LocalType.fF_one, LocalType.fF_two]
  · exact h.cond2_2 (lt_of_le_of_lt (min_le_right _ _) hlt)
  · have := h.cond2_2 (lt_of_le_of_lt (min_le_right _ _) hlt); omega
  · exact h.cond2_3 (lt_of_le_of_lt (min_le_right _ _) hlt)
  · have := h.cond2_3 (lt_of_le_of_lt (min_le_right _ _) hlt); omega
  · exact h.cond2_4 (lt_of_le_of_lt (min_le_right _ _) hlt)
  · have := h.cond2_4 (lt_of_le_of_lt (min_le_right _ _) hlt); omega

private lemma not_dvd_FF_one_of_not_mem {S : BadPrimeSpec} {p : ℕ}
    (hp : p.Prime) (hpS : p ∉ S.primes) (i : Fin 3) :
    ¬ (p ∣ S.FF 1 i) := by
  rw [S.FF_eq, one_mul]
  intro hdvd
  rcases hp.prime.dvd_finsetProd_iff _ |>.mp hdvd with ⟨q, hq, hpq⟩
  have hpq' : p ∣ q := hp.dvd_of_dvd_pow hpq
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (S.prime_of_mem_primes hq)).mp hpq'
  exact hpS (hpeq ▸ hq)

private lemma not_mem_primes_of_mem_Mgood_of_fac_one
    {S : BadPrimeSpec} {M1 : ℤ} (hM1 : M1 ≠ 0) (hMbad : (S.Mbad : ℤ) ∣ M1)
    {p : ℕ} (hpG : p ∈ (S.Mgood M1).primeFactors) (hfac : M1.natAbs.factorization p = 1) :
    p ∉ S.primes := by
  intro hpS
  have hp : p.Prime := (Nat.mem_primeFactors.mp hpG).1
  have hpdvdG : p ∣ S.Mgood M1 := (Nat.mem_primeFactors.mp hpG).2.1
  have hMbad_nat : S.Mbad ∣ M1.natAbs := Int.natCast_dvd.mp hMbad
  have hmul : S.Mgood M1 * S.Mbad = M1.natAbs := Nat.div_mul_cancel hMbad_nat
  have hepos : 1 ≤ (S.tau p).e := (S.isCandidate_tau hpS).e_pos
  have hpdvdB : p ∣ S.Mbad := by
    refine dvd_trans (dvd_pow_self p (by omega : (S.tau p).e ≠ 0)) ?_
    exact Finset.dvd_prod_of_mem (fun q => q ^ (S.tau q).e) hpS
  have hp2 : p ^ 2 ∣ M1.natAbs := by
    rw [sq, ← hmul]
    exact mul_dvd_mul hpdvdG hpdvdB
  have hle := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hM1)).mp hp2
  omega

private lemma lattice_part {M : ℕ} (hM : 0 < M) :
    ∃ Λ : ZMod M × ZMod M → Submodule ℤ (Fin 3 → ℝ),
      ∀ lam : ZMod M × ZMod M,
        (∀ x : Fin 3 → ℝ,
          x ∈ Λ lam ↔
            ∃ u : Fin 3 → ℤ,
              (∀ i : Fin 3, x i = (u i : ℝ)) ∧
              (u 1 : ZMod M) = lam.1 * (u 0 : ZMod M) ∧
              (u 2 : ZMod M) = lam.2 * (u 0 : ZMod M)) ∧
        DiscreteTopology (Λ lam) ∧
        (∀ [DiscreteTopology (Λ lam)], IsZLattice ℝ (Λ lam)) ∧
        latticeCovolume (Λ lam) = (M : ℝ) ^ 2 ∧
        (∀ y : Fin 3 → ℝ,
          y ∈ dualLattice (Λ lam) ↔
            ∃ w : Fin 3 → ℤ,
              (∀ i : Fin 3, y i = (w i : ℝ) / (M : ℝ)) ∧
              (w 0 : ZMod M) + lam.1 * (w 1 : ZMod M) + lam.2 * (w 2 : ZMod M) = 0) := by
  have : NeZero M := ⟨hM.ne'⟩
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let linEquiv : ZMod M × ZMod M → (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := fun lam =>
    let l1 : ℝ := (lam.1.val : ℝ)
    let l2 : ℝ := (lam.2.val : ℝ)
    { toFun := fun c => ![c 0, l1 * c 0 + (M : ℝ) * c 1, l2 * c 0 + (M : ℝ) * c 2]
      map_add' := fun a b => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r a => by
        ext i; fin_cases i <;> simp <;> ring
      invFun := fun x => ![x 0, (x 1 - l1 * x 0) / (M : ℝ), (x 2 - l2 * x 0) / (M : ℝ)]
      left_inv := fun c => by
        ext i; fin_cases i <;> simp [hMR]
      right_inv := fun x => by
        ext i; fin_cases i <;> simp <;> field_simp <;> ring }
  let bas : ZMod M × ZMod M → Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := fun lam =>
    (Pi.basisFun ℝ (Fin 3)).map (linEquiv lam)
  let Λ : ZMod M × ZMod M → Submodule ℤ (Fin 3 → ℝ) := fun lam =>
    Submodule.span ℤ (Set.range (bas lam))
  refine ⟨Λ, fun lam => ?_⟩
  set l1 : ℤ := (lam.1.val : ℤ)
  set l2 : ℤ := (lam.2.val : ℤ)
  have hl1 : (l1 : ZMod M) = lam.1 := by
    simp [l1]
  have hl2 : (l2 : ZMod M) = lam.2 := by
    simp [l2]
  have hb0 : bas lam 0 = ![1, (l1 : ℝ), (l2 : ℝ)] := by
    ext i; fin_cases i <;> simp [bas, linEquiv, l1, l2]
  have hb1 : bas lam 1 = ![0, (M : ℝ), 0] := by
    ext i; fin_cases i <;> simp [bas, linEquiv]
  have hb2 : bas lam 2 = ![0, 0, (M : ℝ)] := by
    ext i; fin_cases i <;> simp [bas, linEquiv]
  let L0 : Submodule ℤ (Fin 3 → ℝ) :=
    { carrier := { x | ∃ u : Fin 3 → ℤ,
        (∀ i : Fin 3, x i = (u i : ℝ)) ∧
        (u 1 : ZMod M) = lam.1 * (u 0 : ZMod M) ∧
        (u 2 : ZMod M) = lam.2 * (u 0 : ZMod M) }
      zero_mem' := ⟨0, by simp, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨ua, hua, hua1, hua2⟩ ⟨ub, hub, hub1, hub2⟩
        refine ⟨ua + ub, fun i => by simp [hua i, hub i], ?_, ?_⟩
        · simp [hua1, hub1, mul_add]
        · simp [hua2, hub2, mul_add]
      smul_mem' := by
        rintro c a ⟨ua, hua, hua1, hua2⟩
        refine ⟨c • ua, fun i => by simp [hua i, zsmul_eq_mul], ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, hua1]; ring
        · simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, hua2]; ring }
  have hmem : ∀ x : Fin 3 → ℝ,
      x ∈ Λ lam ↔
        ∃ u : Fin 3 → ℤ,
          (∀ i : Fin 3, x i = (u i : ℝ)) ∧
          (u 1 : ZMod M) = lam.1 * (u 0 : ZMod M) ∧
          (u 2 : ZMod M) = lam.2 * (u 0 : ZMod M) := by
    intro x
    constructor
    · intro hx
      have hle : Λ lam ≤ L0 := by
        rw [show Λ lam = Submodule.span ℤ (Set.range (bas lam)) from rfl, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · refine ⟨![1, l1, l2], fun j => ?_, ?_, ?_⟩
          · fin_cases j <;> simp [hb0]
          · simp [hl1]
          · simp [hl2]
        · refine ⟨![0, (M : ℤ), 0], fun j => ?_, ?_, ?_⟩
          · fin_cases j <;> simp [hb1]
          · simp
          · simp
        · refine ⟨![0, 0, (M : ℤ)], fun j => ?_, ?_, ?_⟩
          · fin_cases j <;> simp [hb2]
          · simp
          · simp
      exact hle hx
    · rintro ⟨u, hxu, hu1, hu2⟩
      have hd1 : (M : ℤ) ∣ u 1 - l1 * u 0 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hl1, hu1, sub_self]
      have hd2 : (M : ℤ) ∣ u 2 - l2 * u 0 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hl2, hu2, sub_self]
      rcases hd1 with ⟨c1, hc1⟩
      rcases hd2 with ⟨c2, hc2⟩
      have hcomb : x = u 0 • bas lam 0 + c1 • bas lam 1 + c2 • bas lam 2 := by
        ext i
        rw [hxu i]
        fin_cases i
        · simp [hb0, hb1, hb2, zsmul_eq_mul]
        · have h1 : (u 1 : ℝ) = (l1 : ℝ) * (u 0 : ℝ) + (M : ℝ) * (c1 : ℝ) := by
            exact_mod_cast (show u 1 = l1 * u 0 + (M : ℤ) * c1 by linarith)
          simp [hb0, hb1, hb2, zsmul_eq_mul, h1]
          ring
        · have h2 : (u 2 : ℝ) = (l2 : ℝ) * (u 0 : ℝ) + (M : ℝ) * (c2 : ℝ) := by
            exact_mod_cast (show u 2 = l2 * u 0 + (M : ℤ) * c2 by linarith)
          simp [hb0, hb1, hb2, zsmul_eq_mul, h2]
          ring
      rw [hcomb]
      exact Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hdisc : DiscreteTopology (Λ lam) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hball : ({x} : Set (Λ lam)) = Metric.ball x 1 := by
      ext y
      simp only [Set.mem_singleton_iff, Metric.mem_ball]
      constructor
      · rintro rfl; simp
      · intro hlt
        rcases (hmem x.1).mp x.2 with ⟨ux, hux, _, _⟩
        rcases (hmem y.1).mp y.2 with ⟨uy, huy, _, _⟩
        apply Subtype.ext
        ext i
        have hi : dist (y.1 i) (x.1 i) < 1 := lt_of_le_of_lt (dist_le_pi_dist y.1 x.1 i) hlt
        rw [Real.dist_eq, huy i, hux i, ← Int.cast_sub, ← Int.cast_abs] at hi
        have habs : |uy i - ux i| < 1 := by exact_mod_cast hi
        have habs' := abs_lt.mp habs
        have heq : uy i = ux i := by omega
        rw [huy i, hux i, heq]
    rw [hball]
    exact Metric.isOpen_ball
  have hlat : ∀ [DiscreteTopology (Λ lam)], IsZLattice ℝ (Λ lam) := by
    intro _
    refine ⟨?_⟩
    rw [eq_top_iff, ← (bas lam).span_eq]
    exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)
  have hcov : latticeCovolume (Λ lam) = (M : ℝ) ^ 2 := by
    have : DiscreteTopology (Λ lam) := hdisc
    have : IsZLattice ℝ (Λ lam) := hlat
    unfold latticeCovolume
    have hfd := ZSpan.isAddFundamentalDomain (bas lam) MeasureTheory.volume
    rw [ZLattice.covolume_eq_measure_fundamentalDomain (Λ lam) MeasureTheory.volume hfd]
    change (MeasureTheory.volume (ZSpan.fundamentalDomain (bas lam))).toReal = (M : ℝ) ^ 2
    rw [ZSpan.volume_fundamentalDomain (bas lam)]
    have hdet : (Matrix.of (bas lam)).det = (M : ℝ) ^ 2 := by
      rw [Matrix.det_fin_three]
      simp [hb0, hb1, hb2]
      ring
    rw [hdet, abs_of_nonneg (sq_nonneg (M : ℝ)), ENNReal.toReal_ofReal (sq_nonneg (M : ℝ))]
  refine ⟨hmem, hdisc, hlat, hcov, ?_⟩
  intro y
  rw [mem_dualLattice]
  constructor
  · intro hy
    have h0mem : bas lam 0 ∈ Λ lam := Submodule.subset_span ⟨0, rfl⟩
    have h1mem : bas lam 1 ∈ Λ lam := Submodule.subset_span ⟨1, rfl⟩
    have h2mem : bas lam 2 ∈ Λ lam := Submodule.subset_span ⟨2, rfl⟩
    rcases hy (bas lam 0) h0mem with ⟨k0, hk0⟩
    rcases hy (bas lam 1) h1mem with ⟨w1, hw1⟩
    rcases hy (bas lam 2) h2mem with ⟨w2, hw2⟩
    have hy1 : y 1 * (M : ℝ) = (w1 : ℝ) := by
      simpa [dotProduct, Fin.sum_univ_three, hb1] using hw1
    have hy2 : y 2 * (M : ℝ) = (w2 : ℝ) := by
      simpa [dotProduct, Fin.sum_univ_three, hb2] using hw2
    have hy0 : y 0 + y 1 * (l1 : ℝ) + y 2 * (l2 : ℝ) = (k0 : ℝ) := by
      simpa [dotProduct, Fin.sum_univ_three, hb0] using hk0
    set w0 : ℤ := k0 * (M : ℤ) - l1 * w1 - l2 * w2
    refine ⟨![w0, w1, w2], ?_, ?_⟩
    · intro i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [eq_div_iff hMR]
        have : (w0 : ℝ) = (k0 : ℝ) * (M : ℝ) - (l1 : ℝ) * (w1 : ℝ) - (l2 : ℝ) * (w2 : ℝ) := by
          simp [w0]
        rw [this, ← hy1, ← hy2, ← hy0]
        ring
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact (eq_div_iff hMR).mpr hy1
      · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
        exact (eq_div_iff hMR).mpr hy2
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        w0, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hl1, hl2, ZMod.natCast_self]
      ring
  · rintro ⟨w, hyw, hwcong⟩ x hx
    rcases (hmem x).mp hx with ⟨u, hxu, hu1, hu2⟩
    have hd1 : (M : ℤ) ∣ u 1 - l1 * u 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hl1, hu1, sub_self]
    have hd2 : (M : ℤ) ∣ u 2 - l2 * u 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hl2, hu2, sub_self]
    have hdw : (M : ℤ) ∣ w 0 + l1 * w 1 + l2 * w 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hl1, hl2]; exact hwcong
    rcases hd1 with ⟨c1, hc1⟩
    rcases hd2 with ⟨c2, hc2⟩
    rcases hdw with ⟨k0, hk0⟩
    refine ⟨k0 * u 0 + w 1 * c1 + w 2 * c2, ?_⟩
    rw [dotProduct, Fin.sum_univ_three, hyw 0, hyw 1, hyw 2, hxu 0, hxu 1, hxu 2]
    have hu1' : (u 1 : ℝ) = (l1 : ℝ) * (u 0 : ℝ) + (M : ℝ) * (c1 : ℝ) := by
      exact_mod_cast (show u 1 = l1 * u 0 + (M : ℤ) * c1 by linarith)
    have hu2' : (u 2 : ℝ) = (l2 : ℝ) * (u 0 : ℝ) + (M : ℝ) * (c2 : ℝ) := by
      exact_mod_cast (show u 2 = l2 * u 0 + (M : ℤ) * c2 by linarith)
    have hdw' : (w 0 : ℝ) + (l1 : ℝ) * (w 1 : ℝ) + (l2 : ℝ) * (w 2 : ℝ) =
        (M : ℝ) * (k0 : ℝ) := by
      exact_mod_cast hk0
    rw [hu1', hu2']
    push_cast
    field_simp [hMR]
    linear_combination (u 0 : ℝ) * hdw'

private lemma bad_local_family
    (g0 : ℕ) (S : BadPrimeSpec) (v1 q2 q3 q4 : ℤ)
    (hex : ∃ (pair : Rank2Pair) (d : Rank2Datum pair), d.Realizes g0 S v1 q2 q3 q4)
    {p : ℕ} (hpS : p ∈ S.primes) (hk : 1 ≤ (S.tau p).eMid) :
    ∃ Lp : Finset (ZMod (p ^ (S.tau p).eMid) × ZMod (p ^ (S.tau p).eMid)),
      (∀ lp ∈ Lp, IsUnit lp.1 ∧ IsUnit lp.2) ∧
      Lp.card ≤ 3 ∧
      ∀ (pair : Rank2Pair) (d : Rank2Datum pair),
        d.Realizes g0 S v1 q2 q3 q4 →
          (∀ i : Fin 3, ¬ ((p : ℤ) ∣ d.uF i)) ∧
          ∃ lp ∈ Lp,
            lp.1 * (d.uF 0 : ZMod (p ^ (S.tau p).eMid)) = (d.uF 1 : ZMod (p ^ (S.tau p).eMid)) ∧
            lp.2 * (d.uF 0 : ZMod (p ^ (S.tau p).eMid)) = (d.uF 2 : ZMod (p ^ (S.tau p).eMid)) := by
  classical
  rcases hex with ⟨pair0, d0, hd0_real⟩
  have hp : p.Prime := S.prime_of_mem_primes hpS
  set τ := S.tau p
  set k := τ.eMid
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  have hM1_eq0 : d0.M1 = q2 * q3 * q4 - v1 ^ 3 := hd0_real.M1_eq
  rcases hd0_real with ⟨hd0_nd, _, hS0, hv10, hq20, hq30, hq40⟩
  have hSval : S.IsValid := by
    have := (bad_data_valid_and_local_factor d0 hd0_nd).1
    rwa [hS0] at this
  have hτval : τ.IsValid p := hSval p hpS
  have hp_bad0 : p ∈ d0.badPrimes := by
    rw [← d0.badPrimeSpec_primes, hS0]; exact hpS
  have hτ0 : τ = d0.localTypeAt p := by
    change S.tau p = _
    rw [← hS0, d0.badPrimeSpec_tau hp_bad0]
  set qVec : Fin 3 → ℤ := ![q2, q3, q4]
  have hqVec0 : ∀ i : Fin 3, d0.qF i = qVec i := by
    intro i; fin_cases i <;> simp [qVec, hq20, hq30, hq40]
  have he_eq : τ.e = (q2 * q3 * q4 - v1 ^ 3).natAbs.factorization p := by
    rw [hτ0, ← hM1_eq0]; rfl
  have ha_eq : τ.a = truncValNat p τ.e v1 := by
    rw [hτ0, ← hv10]; rfl
  have hb_eq : ∀ i : Fin 3, τ.bF i = truncValNat p τ.e (qVec i) := by
    intro i; rw [← hqVec0 i, hτ0]; fin_cases i <;> rfl
  rcases exists_sort_fin3 τ.fF with ⟨i0, i1, i2, h01, h02, h12, hf01, hf12⟩
  have heF_eq : ∀ i : Fin 3, τ.eF i = τ.e - τ.a - 2 * τ.fF i := by
    intro i; fin_cases i <;> rfl
  have hk_eq : k = τ.e - τ.a - 2 * τ.fF i1 := by
    have hg21 : τ.eF i2 ≤ τ.eF i1 := by rw [heF_eq, heF_eq]; omega
    have hg10 : τ.eF i1 ≤ τ.eF i0 := by rw [heF_eq, heF_eq]; omega
    have hmed := median3_eq_mid_of_sort h01 h02 h12 hg21 hg10
    change median3 τ.e2 τ.e3 τ.e4 = _
    rw [← LocalType.eF_zero, ← LocalType.eF_one, ← LocalType.eF_two, hmed, heF_eq]
  have ht1_eq : τ.a + 2 * τ.fF i1 + k = τ.e := by omega
  have ht1_lt : τ.a + 2 * τ.fF i1 < τ.e := by omega
  have ht0_lt : τ.a + 2 * τ.fF i0 < τ.e := by omega
  have hextra : τ.extra = 0 := by
    by_contra hne
    have hpos : 0 < τ.extra := Nat.pos_of_ne_zero hne
    have hall := hτval.extra_imp hpos
    have hfi1 : τ.fF i1 = τ.e := by
      fin_cases i1 <;> simp [hall]
    omega
  have hcond0 : τ.bF i0 + τ.fF i1 + τ.fF i2 = τ.a + 2 * τ.fF i0 :=
    localType_cond2_fin3 hτval h01 h02 h12 ht0_lt
  have hcond1 : τ.bF i1 + τ.fF i0 + τ.fF i2 = τ.a + 2 * τ.fF i1 :=
    localType_cond2_fin3 hτval h01.symm h12 h02 ht1_lt
  have ha_lt : τ.a < τ.e := by omega
  have hb0_lt : τ.bF i0 < τ.e := by omega
  have hb1_lt : τ.bF i1 < τ.e := by omega
  have hf_lt : ∀ m : Fin 3, τ.fF m < τ.e := by
    intro m
    rcases fin3_exhaust h01 h02 h12 m with rfl | rfl | rfl <;> omega
  have hv1_ex := exact_val_of_truncValNat_lt hp (by rwa [← ha_eq] : truncValNat p τ.e v1 < τ.e)
  have hq0_ex := exact_val_of_truncValNat_lt hp (by rwa [← hb_eq i0] : truncValNat p τ.e (qVec i0) < τ.e)
  have hq1_ex := exact_val_of_truncValNat_lt hp (by rwa [← hb_eq i1] : truncValNat p τ.e (qVec i1) < τ.e)
  rw [← ha_eq] at hv1_ex
  rw [← hb_eq i0] at hq0_ex
  rw [← hb_eq i1] at hq1_ex
  set v1s : ℤ := v1 / (p : ℤ) ^ τ.a
  set q0s : ℤ := qVec i0 / (p : ℤ) ^ τ.bF i0
  set q1s : ℤ := qVec i1 / (p : ℤ) ^ τ.bF i1
  have hv1u_is : IsUnit (v1s : ZMod (p ^ k)) := isUnit_intCast_zmod_prime_pow hp hv1_ex.2.2.2
  have hq0u_is : IsUnit (q0s : ZMod (p ^ k)) := isUnit_intCast_zmod_prime_pow hp hq0_ex.2.2.2
  have hq1u_is : IsUnit (q1s : ZMod (p ^ k)) := isUnit_intCast_zmod_prime_pow hp hq1_ex.2.2.2
  set v1u : (ZMod (p ^ k))ˣ := hv1u_is.unit
  set q0u : (ZMod (p ^ k))ˣ := hq0u_is.unit
  set q1u : (ZMod (p ^ k))ˣ := hq1u_is.unit
  let Fp : Fin 3 → ℕ := fun m =>
    ∏ q ∈ S.primes.erase p, q ^ ((S.tau q).fF m + (S.tau q).extra)
  have hFp_ndvd : ∀ m : Fin 3, ¬ ((p : ℤ) ∣ (Fp m : ℤ)) := by
    intro m hdvd
    have hnat : p ∣ Fp m := Int.natCast_dvd_natCast.mp hdvd
    rcases hp.prime.dvd_finsetProd_iff _ |>.mp hnat with ⟨q, hq, hpq⟩
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ S.primes := (Finset.mem_erase.mp hq).2
    have hpeq : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp (S.prime_of_mem_primes hq_mem)).mp (hp.dvd_of_dvd_pow hpq)
    exact hq_ne hpeq.symm
  let Fpu : Fin 3 → (ZMod (p ^ k))ˣ := fun m =>
    (isUnit_intCast_zmod_prime_pow hp (hFp_ndvd m)).unit
  let ratio : (ZMod (p ^ k))ˣ → Fin 3 → (ZMod (p ^ k))ˣ := fun lam m =>
    if m = i0 then 1
    else if m = i1 then lam
    else v1u * q0u⁻¹ * lam⁻¹
  let phi : (ZMod (p ^ k))ˣ → ZMod (p ^ k) × ZMod (p ^ k) := fun lam =>
    (((ratio lam 1 * (ratio lam 0)⁻¹ * Fpu 0 * (Fpu 1)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)),
     ((ratio lam 2 * (ratio lam 0)⁻¹ * Fpu 0 * (Fpu 2)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)))
  let U : (ZMod (p ^ k))ˣ := q1u * q0u⁻¹
  let roots : Finset (ZMod (p ^ k))ˣ := Finset.univ.filter (fun lam => lam ^ 3 = U)
  refine ⟨roots.image phi, ?_, ?_, ?_⟩
  · intro lp hlp
    rcases Finset.mem_image.mp hlp with ⟨lam, _, rfl⟩
    dsimp only [phi]
    exact ⟨Units.isUnit _, Units.isUnit _⟩
  · calc (roots.image phi).card ≤ roots.card := Finset.card_image_le
      _ = Fintype.card { x : (ZMod (p ^ k))ˣ // x ^ 3 = U } := (Fintype.card_subtype _).symm
      _ = Nat.card { x : (ZMod (p ^ k))ˣ // x ^ 3 = U } := (Nat.card_eq_fintype_card).symm
      _ ≤ 3 := (card_unit_cube_roots_prime_pow hp hk U).1
  · intro pair d hd_real
    have hM1_eq : d.M1 = q2 * q3 * q4 - v1 ^ 3 := hd_real.M1_eq
    rcases hd_real with ⟨hd_nd, hg0, hS, hv1, hq2, hq3, hq4⟩
    have hFF_dvd : ∀ m : Fin 3, (d.FF m : ℤ) ∣ d.nF m :=
      (bad_data_valid_and_local_factor d hd_nd).2.2.2.2.2.2.2.2.2.2.1
    have hp_bad : p ∈ d.badPrimes := by
      rw [← d.badPrimeSpec_primes, hS]; exact hpS
    have hτd : τ = d.localTypeAt p := by
      change S.tau p = _
      rw [← hS, d.badPrimeSpec_tau hp_bad]
    have hqVec : ∀ m : Fin 3, d.qF m = qVec m := by
      intro m; fin_cases m <;> simp [qVec, hq2, hq3, hq4]
    have hf_eq : ∀ m : Fin 3, τ.fF m = truncValNat p τ.e (d.nF m) := by
      intro m; rw [hτd]; fin_cases m <;> rfl
    have hn_ex : ∀ m : Fin 3,
        (p : ℤ) ^ τ.fF m ∣ d.nF m ∧ ¬ ((p : ℤ) ∣ d.nF m / (p : ℤ) ^ τ.fF m) := by
      intro m
      have hlt : truncValNat p τ.e (d.nF m) < τ.e := by
        rw [← hf_eq m]; exact hf_lt m
      have h := exact_val_of_truncValNat_lt hp hlt
      rw [← hf_eq m] at h
      exact ⟨h.2.2.1, h.2.2.2⟩
    let ns : Fin 3 → ℤ := fun m => d.nF m / (p : ℤ) ^ τ.fF m
    have hn_fac : ∀ m : Fin 3, d.nF m = (p : ℤ) ^ τ.fF m * ns m :=
      fun m => (Int.mul_ediv_cancel' (hn_ex m).1).symm
    have hns_eq_u : ∀ m : Fin 3, ns m = (g0 : ℤ) * (Fp m : ℤ) * d.uF m := by
      intro m
      have hFF_eq : d.FF m = g0 * (p ^ τ.fF m * Fp m) := by
        change d.badPrimeSpec.FF d.g0 m = _
        rw [hS, hg0, S.FF_eq, ← Finset.mul_prod_erase S.primes _ hpS]
        change g0 * (p ^ (τ.fF m + τ.extra) * Fp m) = _
        rw [hextra, add_zero]
      have h1 : (p : ℤ) ^ τ.fF m * ns m = (p : ℤ) ^ τ.fF m * ((g0 : ℤ) * (Fp m : ℤ) * d.uF m) := by
        calc (p : ℤ) ^ τ.fF m * ns m = d.nF m := (hn_fac m).symm
          _ = (d.FF m : ℤ) * d.uF m := (Int.mul_ediv_cancel' (hFF_dvd m)).symm
          _ = (p : ℤ) ^ τ.fF m * ((g0 : ℤ) * (Fp m : ℤ) * d.uF m) := by
            rw [hFF_eq]; push_cast; ring
      have hpow_ne : (p : ℤ) ^ τ.fF m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
      exact mul_left_cancel₀ hpow_ne h1
    have hu_ndvd : ∀ m : Fin 3, ¬ ((p : ℤ) ∣ d.uF m) := by
      intro m hdvd
      apply (hn_ex m).2
      rw [show d.nF m / (p : ℤ) ^ τ.fF m = ns m from rfl, hns_eq_u m]
      exact dvd_mul_of_dvd_right hdvd _
    have hg0_ndvd : ¬ ((p : ℤ) ∣ (g0 : ℤ)) := by
      intro hdvd
      apply (hn_ex 0).2
      rw [show d.nF 0 / (p : ℤ) ^ τ.fF 0 = ns 0 from rfl, hns_eq_u 0]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    refine ⟨hu_ndvd, ?_⟩
    let nmu : Fin 3 → (ZMod (p ^ k))ˣ := fun m =>
      (isUnit_intCast_zmod_prime_pow hp (hn_ex m).2).unit
    let g0u : (ZMod (p ^ k))ˣ := (isUnit_intCast_zmod_prime_pow hp hg0_ndvd).unit
    let uu : Fin 3 → (ZMod (p ^ k))ˣ := fun m =>
      (isUnit_intCast_zmod_prime_pow hp (hu_ndvd m)).unit
    have hnmu_eq : ∀ m : Fin 3, nmu m = g0u * Fpu m * uu m := by
      intro m
      ext
      simp only [nmu, g0u, Fpu, uu, Units.val_mul, IsUnit.unit_spec, Int.cast_natCast]
      have h := congrArg (Int.cast (R := ZMod (p ^ k))) (hns_eq_u m)
      push_cast at h
      exact h
    have hpe_M1 : (p : ℤ) ^ τ.e ∣ d.M1 := by
      have hnat : p ^ τ.e ∣ d.M1.natAbs := by
        rw [he_eq, ← hM1_eq]
        exact Nat.ordProj_dvd d.M1.natAbs p
      simpa [Nat.cast_pow] using Int.natCast_dvd.mpr hnat
    have hcong0 : q0u * nmu i1 * nmu i2 = v1u * nmu i0 ^ 2 := by
      have hquad := (datum_norm_and_quad_eq d i0 i1 i2 h01 h02 h12).2
      have hv1_fac : d.v1 = (p : ℤ) ^ τ.a * v1s := by
        rw [hv1]; exact (Int.mul_ediv_cancel' hv1_ex.2.2.1).symm
      have hq0_fac : d.qF i0 = (p : ℤ) ^ τ.bF i0 * q0s := by
        rw [hqVec i0]; exact (Int.mul_ediv_cancel' hq0_ex.2.2.1).symm
      have hlhs : d.qF i0 * d.nF i1 * d.nF i2 - d.v1 * d.nF i0 ^ 2 =
          (p : ℤ) ^ (τ.a + 2 * τ.fF i0) * (q0s * ns i1 * ns i2 - v1s * ns i0 ^ 2) := by
        rw [hq0_fac, hn_fac i1, hn_fac i2, hv1_fac, hn_fac i0]
        have h1 : (p : ℤ) ^ τ.bF i0 * q0s * ((p : ℤ) ^ τ.fF i1 * ns i1) *
            ((p : ℤ) ^ τ.fF i2 * ns i2) =
            (p : ℤ) ^ (τ.bF i0 + τ.fF i1 + τ.fF i2) * (q0s * ns i1 * ns i2) := by
          rw [pow_add, pow_add]; ring
        have h2 : (p : ℤ) ^ τ.a * v1s * ((p : ℤ) ^ τ.fF i0 * ns i0) ^ 2 =
            (p : ℤ) ^ (τ.a + 2 * τ.fF i0) * (v1s * ns i0 ^ 2) := by
          rw [pow_add, mul_pow, ← pow_mul, mul_comm (τ.fF i0) 2]; ring
        rw [h1, h2, hcond0]; ring
      have hdvd_full : (p : ℤ) ^ (τ.a + 2 * τ.fF i0 + k) ∣
          (p : ℤ) ^ (τ.a + 2 * τ.fF i0) * (q0s * ns i1 * ns i2 - v1s * ns i0 ^ 2) := by
        rw [← hlhs, hquad]
        refine dvd_trans (pow_dvd_pow (p : ℤ) (by omega : τ.a + 2 * τ.fF i0 + k ≤ τ.e)) ?_
        exact dvd_mul_of_dvd_right hpe_M1 _
      rw [pow_add] at hdvd_full
      have hpk_dvd : (p : ℤ) ^ k ∣ q0s * ns i1 * ns i2 - v1s * ns i0 ^ 2 :=
        (mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))).mp hdvd_full
      have hpk_dvd' : ((p ^ k : ℕ) : ℤ) ∣ q0s * ns i1 * ns i2 - v1s * ns i0 ^ 2 := by
        simpa [Nat.cast_pow] using hpk_dvd
      have hzero : ((q0s * ns i1 * ns i2 - v1s * ns i0 ^ 2 : ℤ) : ZMod (p ^ k)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpk_dvd'
      ext
      simp only [q0u, v1u, nmu, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      push_cast at hzero
      exact sub_eq_zero.mp hzero
    have hcong1 : q1u * nmu i0 * nmu i2 = v1u * nmu i1 ^ 2 := by
      have hquad := (datum_norm_and_quad_eq d i1 i0 i2 h01.symm h12 h02).2
      have hv1_fac : d.v1 = (p : ℤ) ^ τ.a * v1s := by
        rw [hv1]; exact (Int.mul_ediv_cancel' hv1_ex.2.2.1).symm
      have hq1_fac : d.qF i1 = (p : ℤ) ^ τ.bF i1 * q1s := by
        rw [hqVec i1]; exact (Int.mul_ediv_cancel' hq1_ex.2.2.1).symm
      have hlhs : d.qF i1 * d.nF i0 * d.nF i2 - d.v1 * d.nF i1 ^ 2 =
          (p : ℤ) ^ (τ.a + 2 * τ.fF i1) * (q1s * ns i0 * ns i2 - v1s * ns i1 ^ 2) := by
        rw [hq1_fac, hn_fac i0, hn_fac i2, hv1_fac, hn_fac i1]
        have h1 : (p : ℤ) ^ τ.bF i1 * q1s * ((p : ℤ) ^ τ.fF i0 * ns i0) *
            ((p : ℤ) ^ τ.fF i2 * ns i2) =
            (p : ℤ) ^ (τ.bF i1 + τ.fF i0 + τ.fF i2) * (q1s * ns i0 * ns i2) := by
          rw [pow_add, pow_add]; ring
        have h2 : (p : ℤ) ^ τ.a * v1s * ((p : ℤ) ^ τ.fF i1 * ns i1) ^ 2 =
            (p : ℤ) ^ (τ.a + 2 * τ.fF i1) * (v1s * ns i1 ^ 2) := by
          rw [pow_add, mul_pow, ← pow_mul, mul_comm (τ.fF i1) 2]; ring
        rw [h1, h2, hcond1]; ring
      have hdvd_full : (p : ℤ) ^ (τ.a + 2 * τ.fF i1 + k) ∣
          (p : ℤ) ^ (τ.a + 2 * τ.fF i1) * (q1s * ns i0 * ns i2 - v1s * ns i1 ^ 2) := by
        rw [← hlhs, hquad, ht1_eq]
        exact dvd_mul_of_dvd_right hpe_M1 _
      rw [pow_add] at hdvd_full
      have hpk_dvd : (p : ℤ) ^ k ∣ q1s * ns i0 * ns i2 - v1s * ns i1 ^ 2 :=
        (mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))).mp hdvd_full
      have hpk_dvd' : ((p ^ k : ℕ) : ℤ) ∣ q1s * ns i0 * ns i2 - v1s * ns i1 ^ 2 := by
        simpa [Nat.cast_pow] using hpk_dvd
      have hzero : ((q1s * ns i0 * ns i2 - v1s * ns i1 ^ 2 : ℤ) : ZMod (p ^ k)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpk_dvd'
      ext
      simp only [q1u, v1u, nmu, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      push_cast at hzero
      exact sub_eq_zero.mp hzero
    set lam := nmu i1 * (nmu i0)⁻¹
    set mu := nmu i2 * (nmu i0)⁻¹
    have hmu : mu = v1u * q0u⁻¹ * lam⁻¹ := by
      have h1 : q0u * lam * mu = v1u := by
        calc q0u * lam * mu = (q0u * nmu i1 * nmu i2) * (nmu i0 ^ 2)⁻¹ := by
              simp only [lam, mu, sq, mul_inv]; ac_rfl
          _ = (v1u * nmu i0 ^ 2) * (nmu i0 ^ 2)⁻¹ := by rw [hcong0]
          _ = v1u := mul_inv_cancel_right _ _
      calc mu = (q0u * lam)⁻¹ * (q0u * lam * mu) := (inv_mul_cancel_left _ _).symm
        _ = (q0u * lam)⁻¹ * v1u := by rw [h1]
        _ = v1u * q0u⁻¹ * lam⁻¹ := by rw [mul_inv]; ac_rfl
    have hlam3 : lam ^ 3 = U := by
      have h2 : q1u * mu = v1u * lam ^ 2 := by
        calc q1u * mu = q1u * nmu i2 * (nmu i0)⁻¹ := by simp only [mu]; ac_rfl
          _ = q1u * nmu i2 * (nmu i0)⁻¹ * (nmu i0 * (nmu i0)⁻¹) := by simp
          _ = (q1u * nmu i0 * nmu i2) * (nmu i0 ^ 2)⁻¹ := by simp only [sq, mul_inv]; ac_rfl
          _ = (v1u * nmu i1 ^ 2) * (nmu i0 ^ 2)⁻¹ := by rw [hcong1]
          _ = v1u * lam ^ 2 := by simp only [lam, mul_pow, inv_pow, mul_assoc]
      rw [hmu] at h2
      have h3 : v1u * lam ^ 3 = v1u * (q1u * q0u⁻¹) := by
        calc v1u * lam ^ 3 = (v1u * lam ^ 2) * lam := by rw [pow_succ, mul_assoc]
          _ = (q1u * (v1u * q0u⁻¹ * lam⁻¹)) * lam := by rw [← h2]
          _ = v1u * (q1u * q0u⁻¹) * (lam⁻¹ * lam) := by ac_rfl
          _ = v1u * (q1u * q0u⁻¹) := by simp
      exact mul_left_cancel h3
    have hratio : ∀ m : Fin 3, ratio lam m = nmu m * (nmu i0)⁻¹ := by
      intro m
      rcases fin3_exhaust h01 h02 h12 m with rfl | rfl | rfl
      · simp [ratio]
      · simp [ratio, h01.symm, lam]
      · simp [ratio, h02.symm, h12.symm, ← hmu, mu]
    have hmul_u : ∀ j : Fin 3,
        ratio lam j * (ratio lam 0)⁻¹ * Fpu 0 * (Fpu j)⁻¹ * uu 0 = uu j := by
      intro j
      rw [hratio j, hratio 0, hnmu_eq j, hnmu_eq 0]
      have h2 : (g0u * Fpu j * uu j * (nmu i0)⁻¹) * (g0u * Fpu 0 * uu 0 * (nmu i0)⁻¹)⁻¹ *
            Fpu 0 * (Fpu j)⁻¹ * uu 0 =
          (g0u * g0u⁻¹) * (Fpu j * (Fpu j)⁻¹) * (Fpu 0 * (Fpu 0)⁻¹) *
            (uu 0 * (uu 0)⁻¹) * ((nmu i0)⁻¹ * nmu i0) * uu j := by
        simp only [mul_inv, inv_inv]
        ext
        simp only [Units.val_mul]
        ring
      rw [h2]
      simp
    refine ⟨phi lam, Finset.mem_image.mpr ⟨lam, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam3⟩, rfl⟩, ?_, ?_⟩
    · have h := congrArg Units.val (hmul_u 1)
      simpa [phi, uu] using h
    · have h := congrArg Units.val (hmul_u 2)
      simpa [phi, uu] using h

private def IsGood1Cond (S : BadPrimeSpec) (v1 q2 q3 q4 : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ p ∉ S.primes ∧ 2 < p ∧
    (q2 * q3 * q4 - v1 ^ 3).natAbs.factorization p = 1 ∧
    ¬ ((p : ℤ) ∣ v1) ∧ ¬ ((p : ℤ) ∣ q2) ∧ ¬ ((p : ℤ) ∣ q3) ∧ ¬ ((p : ℤ) ∣ q4)

private def goodLocalSet (S : BadPrimeSpec) (v1 q2 q3 q4 : ℤ) (p : ℕ) :
    Finset (ZMod p × ZMod p) :=
  open scoped Classical in
  if h : IsGood1Cond S v1 q2 q3 q4 p then
    haveI : Fact p.Prime := ⟨h.1⟩
    (Finset.univ.filter (fun r : ZMod p =>
      IsUnit r ∧ r ^ 3 = (q3 : ZMod p) * (q2 : ZMod p) ^ 2)).image
      (fun r : ZMod p =>
        (r * (q2 : ZMod p)⁻¹ * (S.F2 1 : ZMod p) * (S.F3 1 : ZMod p)⁻¹,
         (v1 : ZMod p) * r⁻¹ * (S.F2 1 : ZMod p) * (S.F4 1 : ZMod p)⁻¹))
  else
    ∅

private lemma goodLocalSet_spec (S : BadPrimeSpec) (v1 q2 q3 q4 : ℤ) (p : ℕ) :
    (∀ lam_p ∈ goodLocalSet S v1 q2 q3 q4 p, IsUnit lam_p.1 ∧ IsUnit lam_p.2) ∧
    (goodLocalSet S v1 q2 q3 q4 p).card ≤ 3 ∧
    (IsGood1Cond S v1 q2 q3 q4 p →
      (∀ lam_p : ZMod p × ZMod p,
        lam_p ∈ goodLocalSet S v1 q2 q3 q4 p ↔
          ∃ r : ZMod p, IsUnit r ∧ r ^ 3 = (q3 : ZMod p) * (q2 : ZMod p) ^ 2 ∧
            lam_p.1 = r * (q2 : ZMod p)⁻¹ * (S.F2 1 : ZMod p) * (S.F3 1 : ZMod p)⁻¹ ∧
            lam_p.2 = (v1 : ZMod p) * r⁻¹ * (S.F2 1 : ZMod p) * (S.F4 1 : ZMod p)⁻¹) ∧
      (goodLocalSet S v1 q2 q3 q4 p).card =
        Nat.card { r : ZMod p // IsUnit r ∧ r ^ 3 = (q3 : ZMod p) * (q2 : ZMod p) ^ 2 }) := by
  classical
  by_cases h : IsGood1Cond S v1 q2 q3 q4 p
  · rcases h with ⟨hp, hpS, hp2, hfac, hv1, hq2, hq3, hq4⟩
    have hc : IsGood1Cond S v1 q2 q3 q4 p := ⟨hp, hpS, hp2, hfac, hv1, hq2, hq3, hq4⟩
    have : Fact p.Prime := ⟨hp⟩
    have hv1_ne : (v1 : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hv1
    have hq2_ne : (q2 : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hq2
    have hq3_ne : (q3 : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hq3
    have hF2_ne : (S.F2 1 : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact not_dvd_FF_one_of_not_mem hp hpS 0
    have hF3_ne : (S.F3 1 : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact not_dvd_FF_one_of_not_mem hp hpS 1
    have hF4_ne : (S.F4 1 : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact not_dvd_FF_one_of_not_mem hp hpS 2
    let f : ZMod p → ZMod p × ZMod p := fun r =>
      (r * (q2 : ZMod p)⁻¹ * (S.F2 1 : ZMod p) * (S.F3 1 : ZMod p)⁻¹,
       (v1 : ZMod p) * r⁻¹ * (S.F2 1 : ZMod p) * (S.F4 1 : ZMod p)⁻¹)
    let R : Finset (ZMod p) := Finset.univ.filter (fun r : ZMod p =>
      IsUnit r ∧ r ^ 3 = (q3 : ZMod p) * (q2 : ZMod p) ^ 2)
    have hset : goodLocalSet S v1 q2 q3 q4 p = R.image f := by
      unfold goodLocalSet
      rw [dif_pos hc]
    have hf_inj : Function.Injective f := by
      intro r1 r2 heq
      have h1 : (f r1).1 = (f r2).1 := congrArg Prod.fst heq
      simp only [f] at h1
      have h1' := mul_right_cancel₀ (inv_ne_zero hF3_ne) h1
      have h2' := mul_right_cancel₀ hF2_ne h1'
      exact mul_right_cancel₀ (inv_ne_zero hq2_ne) h2'
    have hcard_eq : (goodLocalSet S v1 q2 q3 q4 p).card =
        Nat.card { r : ZMod p // IsUnit r ∧ r ^ 3 = (q3 : ZMod p) * (q2 : ZMod p) ^ 2 } := by
      rw [hset, Finset.card_image_of_injective R hf_inj, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
    have hcard_le : (goodLocalSet S v1 q2 q3 q4 p).card ≤ 3 := by
      rw [hcard_eq]
      let U : (ZMod p)ˣ := Units.mk0 ((q3 : ZMod p) * (q2 : ZMod p) ^ 2)
        (mul_ne_zero hq3_ne (pow_ne_zero 2 hq2_ne))
      let e1 : ZMod p ≃+* ZMod (p ^ 1) := ZMod.ringEquivCongr (pow_one p).symm
      let U1 : (ZMod (p ^ 1))ˣ := Units.map e1.toMonoidHom U
      let eqv : { r : ZMod p // IsUnit r ∧ r ^ 3 = (q3 : ZMod p) * (q2 : ZMod p) ^ 2 } ≃
          { x : (ZMod (p ^ 1))ˣ // x ^ 3 = U1 } :=
        { toFun := fun r => ⟨Units.map e1.toMonoidHom r.2.1.unit, by
            ext
            simp only [U1, U, Units.val_pow_eq_pow_val, Units.coe_map,
              Units.val_mk0, ← map_pow, IsUnit.unit_spec, r.2.2]⟩
          invFun := fun x => ⟨e1.symm (x.1 : ZMod (p ^ 1)),
            ⟨(Units.map e1.symm.toMonoidHom x.1).isUnit, by
              have hx := congrArg (fun u : (ZMod (p ^ 1))ˣ => e1.symm (u : ZMod (p ^ 1))) x.2
              simpa [U1, U] using hx⟩⟩
          left_inv := fun r => by
            ext
            simp [IsUnit.unit_spec]
          right_inv := fun x => by
            ext
            simp [IsUnit.unit_spec] }
      rw [Nat.card_congr eqv]
      exact (card_unit_cube_roots_prime_pow hp (le_refl 1) U1).1
    refine ⟨?_, hcard_le, fun _ => ⟨?_, hcard_eq⟩⟩
    · intro lam_p hlp
      rw [hset] at hlp
      rcases Finset.mem_image.mp hlp with ⟨r, hr, rfl⟩
      have hr_ne : r ≠ 0 := (Finset.mem_filter.mp hr).2.1.ne_zero
      constructor <;> apply isUnit_iff_ne_zero.mpr
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hr_ne (inv_ne_zero hq2_ne)) hF2_ne)
          (inv_ne_zero hF3_ne)
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hv1_ne (inv_ne_zero hr_ne)) hF2_ne)
          (inv_ne_zero hF4_ne)
    · intro lam_p
      rw [hset, Finset.mem_image]
      constructor
      · rintro ⟨r, hr, hfr⟩
        have hr' := (Finset.mem_filter.mp hr).2
        exact ⟨r, hr'.1, hr'.2, (congrArg Prod.fst hfr).symm, (congrArg Prod.snd hfr).symm⟩
      · rintro ⟨r, hru, hr3, h1, h2⟩
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru, hr3⟩, Prod.ext h1.symm h2.symm⟩
  · have hset : goodLocalSet S v1 q2 q3 q4 p = ∅ := by
      unfold goodLocalSet
      rw [dif_neg h]
    rw [hset]
    exact ⟨by simp, by simp, fun hc => absurd hc h⟩

private lemma good_datum_prop
    {g0 : ℕ} {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (hMbad : (S.Mbad : ℤ) ∣ q2 * q3 * q4 - v1 ^ 3)
    {pair : Rank2Pair} {d : Rank2Datum pair}
    (hd_real : d.Realizes g0 S v1 q2 q3 q4)
    {p : ℕ} (hpG : p ∈ (S.Mgood (q2 * q3 * q4 - v1 ^ 3)).primeFactors) :
    d.IsGood1Prime p ∧
    IsGood1Cond S v1 q2 q3 q4 p ∧
    (∀ i : Fin 3, ¬ ((p : ℤ) ∣ d.uF i)) ∧
    IsUnit (d.n2 : ZMod p) ∧ IsUnit (d.n3 : ZMod p) ∧ IsUnit (d.n4 : ZMod p) ∧
    let r : ZMod p := (q2 : ZMod p) * (d.n3 : ZMod p) * (d.n2 : ZMod p)⁻¹
    IsUnit r ∧
    r ^ 3 = (q3 : ZMod p) * (q2 : ZMod p) ^ 2 ∧
    (r * (q2 : ZMod p)⁻¹ * (S.F2 1 : ZMod p) * (S.F3 1 : ZMod p)⁻¹) * (d.uF 0 : ZMod p) =
      (d.uF 1 : ZMod p) ∧
    ((v1 : ZMod p) * r⁻¹ * (S.F2 1 : ZMod p) * (S.F4 1 : ZMod p)⁻¹) * (d.uF 0 : ZMod p) =
      (d.uF 2 : ZMod p) := by
  have hM1_eq : d.M1 = q2 * q3 * q4 - v1 ^ 3 := hd_real.M1_eq
  rcases hd_real with ⟨hd_nd, hg0, hS, hv1, hq2, hq3, hq4⟩
  have hL5 := bad_data_valid_and_local_factor d hd_nd
  have hg_good : ∀ q : ℕ, q.Prime → q ∣ d.Mgood → d.g.factorization q = 0 := hL5.2.2.1
  have hMgood_cop : Nat.Coprime d.Mgood d.Mbad := hL5.2.2.2.2.1
  have hFF_dvd : ∀ i : Fin 3, (d.FF i : ℤ) ∣ d.nF i := hL5.2.2.2.2.2.2.2.2.2.2.1
  have hMgood_eq : d.Mgood = S.Mgood (q2 * q3 * q4 - v1 ^ 3) := by
    change d.badPrimeSpec.Mgood d.M1 = _
    rw [hS, hM1_eq]
  have hMbad_eq : d.Mbad = S.Mbad := by
    change d.badPrimeSpec.Mbad = _; rw [hS]
  have hp : p.Prime := (Nat.mem_primeFactors.mp hpG).1
  have hpdvdG : p ∣ d.Mgood := by
    rw [hMgood_eq]; exact (Nat.mem_primeFactors.mp hpG).2.1
  have hp_notS : p ∉ S.primes := by
    intro hpS
    have hepos : 1 ≤ (S.tau p).e := (S.isCandidate_tau hpS).e_pos
    have hpdvdB : p ∣ d.Mbad := by
      rw [hMbad_eq]
      exact dvd_trans (dvd_pow_self p (by omega : (S.tau p).e ≠ 0))
        (Finset.dvd_prod_of_mem (fun q => q ^ (S.tau q).e) hpS)
    have h1 : p ∣ 1 := by
      have := Nat.dvd_gcd hpdvdG hpdvdB
      rwa [hMgood_cop.gcd_eq_one] at this
    exact hp.not_dvd_one h1
  have hpdvdM1 : p ∣ d.M1.natAbs := by
    have hMbad_nat : S.Mbad ∣ (q2 * q3 * q4 - v1 ^ 3).natAbs := Int.natCast_dvd.mp hMbad
    have hmul : d.Mgood * S.Mbad = d.M1.natAbs := by
      rw [hMgood_eq, hM1_eq]; exact Nat.div_mul_cancel hMbad_nat
    rw [← hmul]; exact dvd_mul_of_dvd_left hpdvdG _
  have hgood1 : d.IsGood1Prime p := by
    by_contra hng
    have hmem_bad : p ∈ d.badPrimes := by
      rw [d.mem_badPrimes_iff hd_nd.2.1]
      exact ⟨hp, Int.natCast_dvd.mpr hpdvdM1, hng⟩
    rw [← d.badPrimeSpec_primes, hS] at hmem_bad
    exact hp_notS hmem_bad
  rcases (d.isGood1Prime_iff p).mp hgood1 with ⟨_, hp2, hM1ne, hfac, hv1p, hq2p, hq3p, hq4p⟩
  have hcond : IsGood1Cond S v1 q2 q3 q4 p := by
    refine ⟨hp, hp_notS, hp2, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [← hM1_eq]
    · rwa [← hv1]
    · rwa [← hq2]
    · rwa [← hq3]
    · rwa [← hq4]
  have : Fact p.Prime := ⟨hp⟩
  have hv1_ne : (v1 : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ← hv1]; exact hv1p
  have hq2_ne : (q2 : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ← hq2]; exact hq2p
  have hquad_mod : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
      (d.qF j : ZMod p) * (d.nF k : ZMod p) * (d.nF l : ZMod p) =
        (v1 : ZMod p) * (d.nF j : ZMod p) ^ 2 := by
    intro j k l hjk hjl hkl
    have hq := (datum_norm_and_quad_eq d j k l hjk hjl hkl).2
    have hpd : (p : ℤ) ∣ d.qF j * d.nF k * d.nF l - d.v1 * d.nF j ^ 2 := by
      rw [hq]; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpdvdM1) _
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpd
    push_cast at hz
    rw [hv1] at hz
    exact sub_eq_zero.mp hz
  have hn_ne : ∀ i : Fin 3, (d.nF i : ZMod p) ≠ 0 := by
    have hkill : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        (d.nF k : ZMod p) = 0 → (d.nF j : ZMod p) = 0 := by
      intro j k l hjk hjl hkl hk0
      have h := hquad_mod j k l hjk hjl hkl
      rw [hk0, mul_zero, zero_mul] at h
      have hsq : (d.nF j : ZMod p) ^ 2 = 0 :=
        (mul_eq_zero.mp h.symm).resolve_left hv1_ne
      exact sq_eq_zero_iff.mp hsq
    have hg0fac : d.g.factorization p = 0 := hg_good p hp hpdvdG
    have hg_ne : d.g ≠ 0 := by
      intro h0
      have h20 : d.n2.natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left h0
      have : d.n2 = 0 := Int.natAbs_eq_zero.mp h20
      exact hd_nd.2.2 (by simp [this])
    have hp_ndvd_g : ¬ (p ∣ d.g) := by
      intro hd
      have hle : 1 ≤ d.g.factorization p := by
        have := (hp.pow_dvd_iff_le_factorization hg_ne).mp (by simpa using hd : p ^ 1 ∣ d.g)
        exact this
      omega
    intro i hi0
    have hall : ∀ j : Fin 3, (d.nF j : ZMod p) = 0 := by
      intro j
      fin_cases i <;> fin_cases j
      · exact hi0
      · exact hkill 1 0 2 (by decide) (by decide) (by decide) hi0
      · exact hkill 2 0 1 (by decide) (by decide) (by decide) hi0
      · exact hkill 0 1 2 (by decide) (by decide) (by decide) hi0
      · exact hi0
      · exact hkill 2 1 0 (by decide) (by decide) (by decide) hi0
      · exact hkill 0 2 1 (by decide) (by decide) (by decide) hi0
      · exact hkill 1 2 0 (by decide) (by decide) (by decide) hi0
      · exact hi0
    have hd2 : p ∣ d.n2.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hall 0))
    have hd3 : p ∣ d.n3.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hall 1))
    have hd4 : p ∣ d.n4.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hall 2))
    exact hp_ndvd_g (Nat.dvd_gcd hd2 (Nat.dvd_gcd hd3 hd4))
  have hn_eq_FF : ∀ i : Fin 3,
      (d.nF i : ZMod p) = (g0 : ZMod p) * (S.FF 1 i : ZMod p) * (d.uF i : ZMod p) := by
    intro i
    have h1 : d.nF i = (d.FF i : ℤ) * d.uF i := (Int.mul_ediv_cancel' (hFF_dvd i)).symm
    have h2 : d.FF i = g0 * S.FF 1 i := by
      change d.badPrimeSpec.FF d.g0 i = _
      rw [hS, hg0, S.FF_eq, S.FF_eq, one_mul]
    rw [h1, h2]
    push_cast
    rfl
  have hu_ndvd : ∀ i : Fin 3, ¬ ((p : ℤ) ∣ d.uF i) := by
    intro i hd
    have h0 : (d.uF i : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    apply hn_ne i
    rw [hn_eq_FF i, h0, mul_zero]
  have hg0_ne : (g0 : ZMod p) ≠ 0 := by
    intro h0
    apply hn_ne 0
    rw [hn_eq_FF 0, h0, zero_mul, zero_mul]
  have hF2_ne : (S.F2 1 : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact not_dvd_FF_one_of_not_mem hp hp_notS 0
  have hF3_ne : (S.F3 1 : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact not_dvd_FF_one_of_not_mem hp hp_notS 1
  have hF4_ne : (S.F4 1 : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact not_dvd_FF_one_of_not_mem hp hp_notS 2
  have hn2_ne : (d.n2 : ZMod p) ≠ 0 := hn_ne 0
  have hn3_ne : (d.n3 : ZMod p) ≠ 0 := hn_ne 1
  have hn4_ne : (d.n4 : ZMod p) ≠ 0 := hn_ne 2
  have hq012 : (q2 : ZMod p) * (d.n3 : ZMod p) * (d.n4 : ZMod p) =
      (v1 : ZMod p) * (d.n2 : ZMod p) ^ 2 := by
    have := hquad_mod 0 1 2 (by decide) (by decide) (by decide)
    simpa [hq2] using this
  have hq102 : (q3 : ZMod p) * (d.n2 : ZMod p) * (d.n4 : ZMod p) =
      (v1 : ZMod p) * (d.n3 : ZMod p) ^ 2 := by
    have := hquad_mod 1 0 2 (by decide) (by decide) (by decide)
    simpa [hq3] using this
  refine ⟨hgood1, hcond, hu_ndvd, isUnit_iff_ne_zero.mpr hn2_ne, isUnit_iff_ne_zero.mpr hn3_ne,
    isUnit_iff_ne_zero.mpr hn4_ne, ?_⟩
  dsimp only
  have hr_ne : (q2 : ZMod p) * (d.n3 : ZMod p) * (d.n2 : ZMod p)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq2_ne hn3_ne) (inv_ne_zero hn2_ne)
  refine ⟨isUnit_iff_ne_zero.mpr hr_ne, ?_, ?_, ?_⟩
  · have hstep : (v1 : ZMod p) * ((q2 : ZMod p) * (d.n3 : ZMod p)) ^ 3 =
        (v1 : ZMod p) * ((q3 : ZMod p) * (q2 : ZMod p) ^ 2 * (d.n2 : ZMod p) ^ 3) := by
      have h1 : (q2 : ZMod p) * (d.n3 : ZMod p) * ((v1 : ZMod p) * (d.n3 : ZMod p) ^ 2) =
          (q3 : ZMod p) * (d.n2 : ZMod p) * ((v1 : ZMod p) * (d.n2 : ZMod p) ^ 2) := by
        rw [← hq102, ← hq012]; ring
      linear_combination (q2 : ZMod p) ^ 2 * h1
    have hstep' := mul_left_cancel₀ hv1_ne hstep
    rw [mul_pow, inv_pow, hstep', mul_inv_cancel_right₀ (pow_ne_zero 3 hn2_ne)]
  · have hu0_eq : (d.n2 : ZMod p) = (g0 : ZMod p) * (S.F2 1 : ZMod p) * (d.uF 0 : ZMod p) :=
      hn_eq_FF 0
    have hu1_eq : (d.n3 : ZMod p) = (g0 : ZMod p) * (S.F3 1 : ZMod p) * (d.uF 1 : ZMod p) :=
      hn_eq_FF 1
    field_simp [hq2_ne, hn2_ne, hF3_ne]
    rw [hu0_eq, hu1_eq]
    ring
  · have hu0_eq : (d.n2 : ZMod p) = (g0 : ZMod p) * (S.F2 1 : ZMod p) * (d.uF 0 : ZMod p) :=
      hn_eq_FF 0
    have hu2_eq : (d.n4 : ZMod p) = (g0 : ZMod p) * (S.F4 1 : ZMod p) * (d.uF 2 : ZMod p) :=
      hn_eq_FF 2
    field_simp [hq2_ne, hn2_ne, hn3_ne, hF4_ne]
    apply mul_left_cancel₀ hg0_ne
    calc (g0 : ZMod p) *
            ((v1 : ZMod p) * (d.n2 : ZMod p) * (S.F2 1 : ZMod p) * (d.uF 0 : ZMod p))
        = (v1 : ZMod p) * (d.n2 : ZMod p) *
            ((g0 : ZMod p) * (S.F2 1 : ZMod p) * (d.uF 0 : ZMod p)) := by ring
      _ = (v1 : ZMod p) * (d.n2 : ZMod p) ^ 2 := by rw [← hu0_eq]; ring
      _ = (q2 : ZMod p) * (d.n3 : ZMod p) * (d.n4 : ZMod p) := hq012.symm
      _ = (g0 : ZMod p) *
            ((q2 : ZMod p) * (d.n3 : ZMod p) * (S.F4 1 : ZMod p) * (d.uF 2 : ZMod p)) := by
          rw [hu2_eq]; ring

theorem base_congruence_lattices
    (g0 : ℕ) (S : BadPrimeSpec) (v1 q2 q3 q4 : ℤ)
    (hv1 : 1 ≤ v1)
    (hM1 : q2 * q3 * q4 - v1 ^ 3 ≠ 0)
    (hMbad : (S.Mbad : ℤ) ∣ q2 * q3 * q4 - v1 ^ 3) :
    ∃ (fam : Finset (ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) ×
          ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3))))
      (Λ : ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) ×
          ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) → Submodule ℤ (Fin 3 → ℝ))
      (localGood : ∀ p : ℕ, Finset (ZMod p × ZMod p))
      (localBad : ∀ p : ℕ, Finset (ZMod (p ^ (S.tau p).eMid) × ZMod (p ^ (S.tau p).eMid))),
      (∀ lam ∈ fam, IsUnit lam.1 ∧ IsUnit lam.2) ∧
      fam.card ≤ 3 ^ smallOmega (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) ∧
      (∀ lam : ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) ×
          ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3)),
        lam ∈ fam ↔
          (∀ p ∈ (S.Mgood (q2 * q3 * q4 - v1 ^ 3)).primeFactors,
            ((ZMod.cast lam.1 : ZMod p), (ZMod.cast lam.2 : ZMod p)) ∈ localGood p) ∧
          (∀ p ∈ S.primes, 1 ≤ (S.tau p).eMid →
            ((ZMod.cast lam.1 : ZMod (p ^ (S.tau p).eMid)),
             (ZMod.cast lam.2 : ZMod (p ^ (S.tau p).eMid))) ∈ localBad p)) ∧
      fam.card =
        (∏ p ∈ (S.Mgood (q2 * q3 * q4 - v1 ^ 3)).primeFactors, (localGood p).card) *
        (∏ p ∈ S.primes.filter (fun p => 1 ≤ (S.tau p).eMid), (localBad p).card) ∧
      (∀ p ∈ (S.Mgood (q2 * q3 * q4 - v1 ^ 3)).primeFactors,
        ∀ lam_p ∈ localGood p, IsUnit lam_p.1 ∧ IsUnit lam_p.2) ∧
      (∀ p ∈ (S.Mgood (q2 * q3 * q4 - v1 ^ 3)).primeFactors, (localGood p).card ≤ 3) ∧
      (∀ p ∈ (S.Mgood (q2 * q3 * q4 - v1 ^ 3)).primeFactors,
        2 < p → (q2 * q3 * q4 - v1 ^ 3).natAbs.factorization p = 1 →
        ¬ ((p : ℤ) ∣ v1) → ¬ ((p : ℤ) ∣ q2) → ¬ ((p : ℤ) ∣ q3) → ¬ ((p : ℤ) ∣ q4) →
        (∀ lam_p : ZMod p × ZMod p,
          lam_p ∈ localGood p ↔
            ∃ r : ZMod p, IsUnit r ∧ r ^ 3 = (q3 : ZMod p) * (q2 : ZMod p) ^ 2 ∧
              lam_p.1 = r * (q2 : ZMod p)⁻¹ * (S.F2 1 : ZMod p) * (S.F3 1 : ZMod p)⁻¹ ∧
              lam_p.2 = (v1 : ZMod p) * r⁻¹ * (S.F2 1 : ZMod p) * (S.F4 1 : ZMod p)⁻¹) ∧
        (localGood p).card =
          Nat.card { r : ZMod p // IsUnit r ∧ r ^ 3 = (q3 : ZMod p) * (q2 : ZMod p) ^ 2 }) ∧
      (∀ p ∈ S.primes, 1 ≤ (S.tau p).eMid →
        (∀ lam_p ∈ localBad p, IsUnit lam_p.1 ∧ IsUnit lam_p.2) ∧
        (localBad p).card ≤ 3) ∧
      (∀ (pair : Rank2Pair) (d : Rank2Datum pair),
        d.Realizes g0 S v1 q2 q3 q4 →
          ∃ lam ∈ fam,
            (fun i : Fin 3 => (d.uF i : ℝ)) ∈ Λ lam ∧
            (∀ i : Fin 3, IsUnit (d.uF i : ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3)))) ∧
            ∀ p ∈ (S.Mgood (q2 * q3 * q4 - v1 ^ 3)).primeFactors,
              d.IsGood1Prime p ∧
              IsUnit (d.n2 : ZMod p) ∧ IsUnit (d.n3 : ZMod p) ∧ IsUnit (d.n4 : ZMod p) ∧
              ∃ r : ZMod p,
                r = (q2 : ZMod p) * (d.n3 : ZMod p) * (d.n2 : ZMod p)⁻¹ ∧
                IsUnit r ∧
                r ^ 3 = (q3 : ZMod p) * (q2 : ZMod p) ^ 2 ∧
                (ZMod.cast lam.1 : ZMod p) =
                  r * (q2 : ZMod p)⁻¹ * (S.F2 1 : ZMod p) * (S.F3 1 : ZMod p)⁻¹ ∧
                (ZMod.cast lam.2 : ZMod p) =
                  (v1 : ZMod p) * r⁻¹ * (S.F2 1 : ZMod p) * (S.F4 1 : ZMod p)⁻¹) ∧
      (∀ lam : ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) ×
          ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3)),
        (∀ x : Fin 3 → ℝ,
          x ∈ Λ lam ↔
            ∃ u : Fin 3 → ℤ,
              (∀ i : Fin 3, x i = (u i : ℝ)) ∧
              (u 1 : ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3))) =
                lam.1 * (u 0 : ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3))) ∧
              (u 2 : ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3))) =
                lam.2 * (u 0 : ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3)))) ∧
        DiscreteTopology (Λ lam) ∧
        (∀ [DiscreteTopology (Λ lam)], IsZLattice ℝ (Λ lam)) ∧
        latticeCovolume (Λ lam) = (S.Mmid (q2 * q3 * q4 - v1 ^ 3) : ℝ) ^ 2 ∧
        (∀ y : Fin 3 → ℝ,
          y ∈ dualLattice (Λ lam) ↔
            ∃ w : Fin 3 → ℤ,
              (∀ i : Fin 3, y i = (w i : ℝ) / (S.Mmid (q2 * q3 * q4 - v1 ^ 3) : ℝ)) ∧
              (w 0 : ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3))) +
                lam.1 * (w 1 : ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3))) +
                lam.2 * (w 2 : ZMod (S.Mmid (q2 * q3 * q4 - v1 ^ 3))) = 0)) := by
  classical
  set M1 : ℤ := q2 * q3 * q4 - v1 ^ 3
  set Mgood : ℕ := S.Mgood M1
  set Mmid : ℕ := S.Mmid M1
  have hMbad_nat : S.Mbad ∣ M1.natAbs := Int.natCast_dvd.mp hMbad
  have hMgood_mul : Mgood * S.Mbad = M1.natAbs := Nat.div_mul_cancel hMbad_nat
  have hMgood_ne : Mgood ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hMgood_mul
    exact hM1 (Int.natAbs_eq_zero.mp hMgood_mul.symm)
  have hMmid_ne : Mmid ≠ 0 := by
    refine mul_ne_zero hMgood_ne ?_
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (S.prime_of_mem_primes hp).ne_zero
  have hMmid_pos : 0 < Mmid := Nat.pos_of_ne_zero hMmid_ne
  have : NeZero Mmid := ⟨hMmid_ne⟩
  rcases lattice_part hMmid_pos with ⟨Λ, hΛ⟩
  let localGood : ∀ p : ℕ, Finset (ZMod p × ZMod p) := goodLocalSet S v1 q2 q3 q4
  have hGood_u : ∀ p ∈ Mgood.primeFactors,
      ∀ lam_p ∈ localGood p, IsUnit lam_p.1 ∧ IsUnit lam_p.2 :=
    fun p _ => (goodLocalSet_spec S v1 q2 q3 q4 p).1
  have hGood_card : ∀ p ∈ Mgood.primeFactors, (localGood p).card ≤ 3 :=
    fun p _ => (goodLocalSet_spec S v1 q2 q3 q4 p).2.1
  have hGood_exact : ∀ p ∈ Mgood.primeFactors,
      2 < p → M1.natAbs.factorization p = 1 →
      ¬ ((p : ℤ) ∣ v1) → ¬ ((p : ℤ) ∣ q2) → ¬ ((p : ℤ) ∣ q3) → ¬ ((p : ℤ) ∣ q4) →
      (∀ lam_p : ZMod p × ZMod p,
        lam_p ∈ localGood p ↔
          ∃ r : ZMod p, IsUnit r ∧ r ^ 3 = (q3 : ZMod p) * (q2 : ZMod p) ^ 2 ∧
            lam_p.1 = r * (q2 : ZMod p)⁻¹ * (S.F2 1 : ZMod p) * (S.F3 1 : ZMod p)⁻¹ ∧
            lam_p.2 = (v1 : ZMod p) * r⁻¹ * (S.F2 1 : ZMod p) * (S.F4 1 : ZMod p)⁻¹) ∧
      (localGood p).card =
        Nat.card { r : ZMod p // IsUnit r ∧ r ^ 3 = (q3 : ZMod p) * (q2 : ZMod p) ^ 2 } := by
    intro p hpG hp2 hfac hv1p hq2p hq3p hq4p
    have hp : p.Prime := (Nat.mem_primeFactors.mp hpG).1
    have hpS : p ∉ S.primes := not_mem_primes_of_mem_Mgood_of_fac_one hM1 hMbad hpG hfac
    exact (goodLocalSet_spec S v1 q2 q3 q4 p).2.2 ⟨hp, hpS, hp2, hfac, hv1p, hq2p, hq3p, hq4p⟩
  by_cases hallG : ∀ p ∈ Mgood.primeFactors, IsGood1Cond S v1 q2 q3 q4 p
  · let sG : Finset ℕ := Mgood.primeFactors
    let sB : Finset ℕ := S.primes.filter (fun p => 1 ≤ (S.tau p).eMid)
    have hdisj : Disjoint sG sB := by
      rw [Finset.disjoint_left]
      intro p hpG hpB
      exact (hallG p hpG).2.1 (Finset.mem_filter.mp hpB).1
    have hMgood_prod : Mgood = ∏ p ∈ sG, p := by
      have hfac1 : ∀ p ∈ sG, Mgood.factorization p = 1 := by
        intro p hpG
        have hp : p.Prime := (Nat.mem_primeFactors.mp hpG).1
        have hge : 1 ≤ Mgood.factorization p := by
          have := (Nat.mem_primeFactors.mp hpG).2.1
          exact (hp.pow_dvd_iff_le_factorization hMgood_ne).mp (by simpa using this : p ^ 1 ∣ Mgood)
        have hle : Mgood.factorization p ≤ M1.natAbs.factorization p := by
          have hd : Mgood ∣ M1.natAbs := ⟨S.Mbad, hMgood_mul.symm⟩
          exact (Nat.factorization_le_iff_dvd hMgood_ne (Int.natAbs_ne_zero.mpr hM1)).mpr hd p
        have heq1 : M1.natAbs.factorization p = 1 := (hallG p hpG).2.2.2.1
        omega
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hMgood_ne]
      rw [Finsupp.prod]
      have hsupp : Mgood.factorization.support = sG := Nat.support_factorization Mgood
      rw [hsupp]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [hfac1 p hp, pow_one]
    have hB_prod : ∏ p ∈ S.primes, p ^ (S.tau p).eMid = ∏ p ∈ sB, p ^ (S.tau p).eMid := by
      symm
      apply Finset.prod_filter_of_ne
      intro p _ hne
      by_contra hlt
      have h0 : (S.tau p).eMid = 0 := by omega
      simp [h0] at hne
    have hMmid_prod : Mmid = (∏ p ∈ sG, p) * (∏ p ∈ sB, p ^ (S.tau p).eMid) := by
      change Mgood * ∏ p ∈ S.primes, p ^ (S.tau p).eMid = _
      rw [hMgood_prod, hB_prod]
    have hprime_G : ∀ p : sG, p.1.Prime := fun p => (Nat.mem_primeFactors.mp p.2).1
    have hprime_B : ∀ p : sB, p.1.Prime :=
      fun p => S.prime_of_mem_primes (Finset.mem_filter.mp p.2).1
    have hdvd_G : ∀ p : sG, p.1 ∣ Mmid := fun p => by
      rw [hMmid_prod]
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun q => q) p.2) _
    have hdvd_B : ∀ p : sB, p.1 ^ (S.tau p.1).eMid ∣ Mmid := fun p => by
      rw [hMmid_prod]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q ^ (S.tau q).eMid) p.2) _
    have : ∀ p : sG, NeZero p.1 := fun p => ⟨(hprime_G p).ne_zero⟩
    have : ∀ p : sB, NeZero (p.1 ^ (S.tau p.1).eMid) :=
      fun p => ⟨pow_ne_zero _ (hprime_B p).ne_zero⟩
    let crtHom : ZMod Mmid →+*
        (∀ p : sG, ZMod p.1) × (∀ p : sB, ZMod (p.1 ^ (S.tau p.1).eMid)) :=
      RingHom.prod
        (Pi.ringHom (fun p : sG => ZMod.castHom (hdvd_G p) (ZMod p.1)))
        (Pi.ringHom (fun p : sB => ZMod.castHom (hdvd_B p) (ZMod (p.1 ^ (S.tau p.1).eMid))))
    have hcrt_inj : Function.Injective crtHom := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hG_dvd : ∀ p ∈ sG, p ∣ x.val := by
        intro p hp
        have hx1 : ZMod.castHom (hdvd_G ⟨p, hp⟩) (ZMod p) x = 0 :=
          congrFun (congrArg Prod.fst hx) ⟨p, hp⟩
        rw [← ZMod.natCast_zmod_val x, map_natCast] at hx1
        exact (ZMod.natCast_eq_zero_iff x.val p).mp hx1
      have hB_dvd : ∀ p ∈ sB, p ^ (S.tau p).eMid ∣ x.val := by
        intro p hp
        have hx2 : ZMod.castHom (hdvd_B ⟨p, hp⟩) (ZMod (p ^ (S.tau p).eMid)) x = 0 :=
          congrFun (congrArg Prod.snd hx) ⟨p, hp⟩
        rw [← ZMod.natCast_zmod_val x, map_natCast] at hx2
        exact (ZMod.natCast_eq_zero_iff x.val (p ^ (S.tau p).eMid)).mp hx2
      have hG_prod_dvd : ∏ p ∈ sG, p ∣ x.val :=
        nat_finset_prod_dvd_of_coprime
          (fun p hp q hq hpq =>
            (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
              (Nat.mem_primeFactors.mp hq).1).mpr hpq)
          hG_dvd
      have hB_prod_dvd : ∏ p ∈ sB, p ^ (S.tau p).eMid ∣ x.val :=
        nat_finset_prod_dvd_of_coprime
          (fun p hp q hq hpq =>
            ((Nat.coprime_primes (S.prime_of_mem_primes (Finset.mem_filter.mp hp).1)
              (S.prime_of_mem_primes (Finset.mem_filter.mp hq).1)).mpr hpq).pow _ _)
          hB_dvd
      have hGB_cop : Nat.Coprime (∏ p ∈ sG, p) (∏ p ∈ sB, p ^ (S.tau p).eMid) := by
        refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
        have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hdisj hp (heq ▸ hq)
        exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
          (S.prime_of_mem_primes (Finset.mem_filter.mp hq).1)).mpr hne).pow_right _
      have hM_dvd : Mmid ∣ x.val :=
        dvd_trans (dvd_of_eq hMmid_prod) (hGB_cop.mul_dvd_of_dvd_of_dvd hG_prod_dvd hB_prod_dvd)
      rw [← ZMod.natCast_zmod_val x]
      exact (ZMod.natCast_eq_zero_iff x.val Mmid).mpr hM_dvd
    have hcrt_bij : Function.Bijective crtHom := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hcrt_inj, ?_⟩
      rw [ZMod.card, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
      have h1 : ∏ p : sG, Fintype.card (ZMod p.1) = ∏ p ∈ sG, p := by
        simp_rw [ZMod.card]
        exact Finset.prod_coe_sort sG (fun p => p)
      have h2 : ∏ p : sB, Fintype.card (ZMod (p.1 ^ (S.tau p.1).eMid)) =
          ∏ p ∈ sB, p ^ (S.tau p).eMid := by
        simp_rw [ZMod.card]
        exact Finset.prod_coe_sort sB (fun p => p ^ (S.tau p).eMid)
      rw [h1, h2, ← hMmid_prod]
    let crtEquiv := RingEquiv.ofBijective crtHom hcrt_bij
    have hcrt_G : ∀ (x : ZMod Mmid) (p : sG), (crtEquiv x).1 p = ZMod.cast x :=
      fun x p => zmod_castHom_eq_cast (hdvd_G p) x
    have hcrt_B : ∀ (x : ZMod Mmid) (p : sB), (crtEquiv x).2 p = ZMod.cast x :=
      fun x p => zmod_castHom_eq_cast (hdvd_B p) x
    let localBad : ∀ p : ℕ, Finset (ZMod (p ^ (S.tau p).eMid) × ZMod (p ^ (S.tau p).eMid)) :=
      fun p =>
        if h : (∃ (pair : Rank2Pair) (d : Rank2Datum pair), d.Realizes g0 S v1 q2 q3 q4) ∧
            p ∈ S.primes ∧ 1 ≤ (S.tau p).eMid then
          (bad_local_family g0 S v1 q2 q3 q4 h.1 h.2.1 h.2.2).choose
        else
          ∅
    have hBad_spec : ∀ p ∈ S.primes, 1 ≤ (S.tau p).eMid →
        (∀ lam_p ∈ localBad p, IsUnit lam_p.1 ∧ IsUnit lam_p.2) ∧
        (localBad p).card ≤ 3 := by
      intro p hpS hk
      by_cases hex : ∃ (pair : Rank2Pair) (d : Rank2Datum pair), d.Realizes g0 S v1 q2 q3 q4
      · have hspec := (bad_local_family g0 S v1 q2 q3 q4 hex hpS hk).choose_spec
        have heq : localBad p = (bad_local_family g0 S v1 q2 q3 q4 hex hpS hk).choose := by
          dsimp only [localBad]
          rw [dif_pos ⟨hex, hpS, hk⟩]
        rw [heq]
        exact ⟨hspec.1, hspec.2.1⟩
      · have heq : localBad p = ∅ := by
          dsimp only [localBad]
          rw [dif_neg (fun h => hex h.1)]
        rw [heq]
        simp
    have hBad_real : ∀ {pair : Rank2Pair} {d : Rank2Datum pair},
        d.Realizes g0 S v1 q2 q3 q4 →
        ∀ p ∈ S.primes, 1 ≤ (S.tau p).eMid →
          (∀ i : Fin 3, ¬ ((p : ℤ) ∣ d.uF i)) ∧
          ∃ lp ∈ localBad p,
            lp.1 * (d.uF 0 : ZMod (p ^ (S.tau p).eMid)) = (d.uF 1 : ZMod (p ^ (S.tau p).eMid)) ∧
            lp.2 * (d.uF 0 : ZMod (p ^ (S.tau p).eMid)) = (d.uF 2 : ZMod (p ^ (S.tau p).eMid)) := by
      intro pair d hd_real p hpS hk
      have hex : ∃ (pair : Rank2Pair) (d : Rank2Datum pair), d.Realizes g0 S v1 q2 q3 q4 :=
        ⟨pair, d, hd_real⟩
      have hspec := (bad_local_family g0 S v1 q2 q3 q4 hex hpS hk).choose_spec
      have heq : localBad p = (bad_local_family g0 S v1 q2 q3 q4 hex hpS hk).choose := by
        dsimp only [localBad]
        rw [dif_pos ⟨hex, hpS, hk⟩]
      rw [heq]
      exact hspec.2.2 pair d hd_real
    let fam : Finset (ZMod Mmid × ZMod Mmid) :=
      Finset.univ.filter (fun lam =>
        (∀ p ∈ sG, ((ZMod.cast lam.1 : ZMod p), (ZMod.cast lam.2 : ZMod p)) ∈ localGood p) ∧
        (∀ p ∈ sB, ((ZMod.cast lam.1 : ZMod (p ^ (S.tau p).eMid)),
                    (ZMod.cast lam.2 : ZMod (p ^ (S.tau p).eMid))) ∈ localBad p))
    have hfam_mem : ∀ lam : ZMod Mmid × ZMod Mmid,
        lam ∈ fam ↔
          (∀ p ∈ Mgood.primeFactors,
            ((ZMod.cast lam.1 : ZMod p), (ZMod.cast lam.2 : ZMod p)) ∈ localGood p) ∧
          (∀ p ∈ S.primes, 1 ≤ (S.tau p).eMid →
            ((ZMod.cast lam.1 : ZMod (p ^ (S.tau p).eMid)),
             (ZMod.cast lam.2 : ZMod (p ^ (S.tau p).eMid))) ∈ localBad p) := by
      intro lam
      simp only [fam, sG, sB, Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
    have hfam_units : ∀ lam ∈ fam, IsUnit lam.1 ∧ IsUnit lam.2 := by
      intro lam hlam
      rcases (hfam_mem lam).mp hlam with ⟨hG, hB⟩
      have h1 : IsUnit (crtEquiv lam.1) := by
        rw [Prod.isUnit_iff, Pi.isUnit_iff, Pi.isUnit_iff]
        refine ⟨fun p => ?_, fun p => ?_⟩
        · rw [hcrt_G]
          exact (hGood_u p.1 p.2 _ (hG p.1 p.2)).1
        · rw [hcrt_B]
          have hp := Finset.mem_filter.mp p.2
          exact ((hBad_spec p.1 hp.1 hp.2).1 _ (hB p.1 hp.1 hp.2)).1
      have h2 : IsUnit (crtEquiv lam.2) := by
        rw [Prod.isUnit_iff, Pi.isUnit_iff, Pi.isUnit_iff]
        refine ⟨fun p => ?_, fun p => ?_⟩
        · rw [hcrt_G]
          exact (hGood_u p.1 p.2 _ (hG p.1 p.2)).2
        · rw [hcrt_B]
          have hp := Finset.mem_filter.mp p.2
          exact ((hBad_spec p.1 hp.1 hp.2).1 _ (hB p.1 hp.1 hp.2)).2
      exact ⟨by simpa using h1.map crtEquiv.symm, by simpa using h2.map crtEquiv.symm⟩
    have hfam_card : fam.card =
        (∏ p ∈ sG, (localGood p).card) * (∏ p ∈ sB, (localBad p).card) := by
      let pairEquiv : (ZMod Mmid × ZMod Mmid) ≃
          (∀ p : sG, ZMod p.1 × ZMod p.1) ×
          (∀ p : sB, ZMod (p.1 ^ (S.tau p.1).eMid) × ZMod (p.1 ^ (S.tau p.1).eMid)) :=
        { toFun := fun lam =>
            (fun p => ((crtEquiv lam.1).1 p, (crtEquiv lam.2).1 p),
             fun p => ((crtEquiv lam.1).2 p, (crtEquiv lam.2).2 p))
          invFun := fun z =>
            (crtEquiv.symm (fun p => (z.1 p).1, fun p => (z.2 p).1),
             crtEquiv.symm (fun p => (z.1 p).2, fun p => (z.2 p).2))
          left_inv := fun lam => by
            apply Prod.ext <;> simp
          right_inv := fun z => by
            apply Prod.ext <;> funext p <;> apply Prod.ext <;> simp }
      let tgt : Finset ((∀ p : sG, ZMod p.1 × ZMod p.1) ×
          (∀ p : sB, ZMod (p.1 ^ (S.tau p.1).eMid) × ZMod (p.1 ^ (S.tau p.1).eMid))) :=
        (Fintype.piFinset (fun p : sG => localGood p.1)) ×ˢ
        (Fintype.piFinset (fun p : sB => localBad p.1))
      have hmap : fam.map pairEquiv.toEmbedding = tgt := by
        ext z
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, tgt, Finset.mem_product,
          Fintype.mem_piFinset]
        constructor
        · rintro ⟨lam, hlam, rfl⟩
          rcases (Finset.mem_filter.mp hlam).2 with ⟨hG, hB⟩
          refine ⟨fun p => ?_, fun p => ?_⟩
          · show ((crtEquiv lam.1).1 p, (crtEquiv lam.2).1 p) ∈ localGood p.1
            rw [hcrt_G, hcrt_G]
            exact hG p.1 p.2
          · show ((crtEquiv lam.1).2 p, (crtEquiv lam.2).2 p) ∈ localBad p.1
            rw [hcrt_B, hcrt_B]
            exact hB p.1 p.2
        · rintro ⟨hzG, hzB⟩
          refine ⟨pairEquiv.symm z, ?_, pairEquiv.apply_symm_apply z⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun p hp => ?_, fun p hp => ?_⟩
          · have h1 := hcrt_G (pairEquiv.symm z).1 ⟨p, hp⟩
            have h2 := hcrt_G (pairEquiv.symm z).2 ⟨p, hp⟩
            rw [← h1, ← h2]
            have hz : pairEquiv (pairEquiv.symm z) = z := pairEquiv.apply_symm_apply z
            have hzp := congrFun (congrArg Prod.fst hz) ⟨p, hp⟩
            simpa [pairEquiv] using hzp.symm ▸ hzG ⟨p, hp⟩
          · have h1 := hcrt_B (pairEquiv.symm z).1 ⟨p, hp⟩
            have h2 := hcrt_B (pairEquiv.symm z).2 ⟨p, hp⟩
            rw [← h1, ← h2]
            have hz : pairEquiv (pairEquiv.symm z) = z := pairEquiv.apply_symm_apply z
            have hzp := congrFun (congrArg Prod.snd hz) ⟨p, hp⟩
            simpa [pairEquiv] using hzp.symm ▸ hzB ⟨p, hp⟩
      rw [← Finset.card_map pairEquiv.toEmbedding, hmap, Finset.card_product,
          Fintype.card_piFinset, Fintype.card_piFinset,
          Finset.prod_coe_sort sG (fun p => (localGood p).card),
          Finset.prod_coe_sort sB (fun p => (localBad p).card)]
    have hMmid_pf : Mmid.primeFactors = sG ∪ sB := by
      ext p
      rw [Nat.mem_primeFactors, Finset.mem_union]
      constructor
      · rintro ⟨hp, hpdvd, _⟩
        rw [hMmid_prod] at hpdvd
        rcases hp.dvd_mul.mp hpdvd with hG | hB
        · left
          rcases hp.prime.dvd_finsetProd_iff _ |>.mp hG with ⟨q, hq, hpq⟩
          have hpeq : p = q :=
            (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp hq).1).mp hpq
          exact hpeq ▸ hq
        · right
          rcases hp.prime.dvd_finsetProd_iff _ |>.mp hB with ⟨q, hq, hpq⟩
          have hq' := Finset.mem_filter.mp hq
          have hpeq : p = q :=
            (Nat.prime_dvd_prime_iff_eq hp (S.prime_of_mem_primes hq'.1)).mp
              (hp.dvd_of_dvd_pow hpq)
          exact hpeq ▸ hq
      · rintro (hpG | hpB)
        · exact ⟨(Nat.mem_primeFactors.mp hpG).1, hdvd_G ⟨p, hpG⟩, hMmid_ne⟩
        · have hp' := Finset.mem_filter.mp hpB
          refine ⟨S.prime_of_mem_primes hp'.1, ?_, hMmid_ne⟩
          exact dvd_trans (dvd_pow_self p (by omega : (S.tau p).eMid ≠ 0)) (hdvd_B ⟨p, hpB⟩)
    have hfam_card_le : fam.card ≤ 3 ^ smallOmega Mmid := by
      rw [hfam_card]
      calc (∏ p ∈ sG, (localGood p).card) * (∏ p ∈ sB, (localBad p).card)
          ≤ (∏ _p ∈ sG, 3) * (∏ _p ∈ sB, 3) :=
            mul_le_mul' (Finset.prod_le_prod' fun p hp => hGood_card p hp)
              (Finset.prod_le_prod' fun p hp =>
                (hBad_spec p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).2)
        _ = 3 ^ sG.card * 3 ^ sB.card := by simp
        _ = 3 ^ (sG.card + sB.card) := (pow_add 3 _ _).symm
        _ = 3 ^ (sG ∪ sB).card := by rw [Finset.card_union_of_disjoint hdisj]
        _ = 3 ^ smallOmega Mmid := by rw [← hMmid_pf]; rfl
    refine ⟨fam, Λ, localGood, localBad, hfam_units, hfam_card_le, hfam_mem, hfam_card,
      hGood_u, hGood_card, hGood_exact, hBad_spec, ?_, hΛ⟩
    intro pair d hd_real
    have hu_unit : ∀ i : Fin 3, IsUnit (d.uF i : ZMod Mmid) := by
      intro i
      apply isUnit_intCast_zmod_of_coprime
      refine Nat.coprime_of_dvd fun p hp hpu hpM => ?_
      have hpf : p ∈ Mmid.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpM, hMmid_ne⟩
      rw [hMmid_pf, Finset.mem_union] at hpf
      rcases hpf with hpG | hpB
      · exact (good_datum_prop hMbad hd_real hpG).2.2.1 i (Int.natCast_dvd.mpr hpu)
      · have hp' := Finset.mem_filter.mp hpB
        exact (hBad_real hd_real p hp'.1 hp'.2).1 i (Int.natCast_dvd.mpr hpu)
    let u0u : (ZMod Mmid)ˣ := (hu_unit 0).unit
    let lam : ZMod Mmid × ZMod Mmid :=
      ((d.uF 1 : ZMod Mmid) * ((u0u⁻¹ : (ZMod Mmid)ˣ) : ZMod Mmid),
       (d.uF 2 : ZMod Mmid) * ((u0u⁻¹ : (ZMod Mmid)ˣ) : ZMod Mmid))
    have hlam1 : lam.1 * (d.uF 0 : ZMod Mmid) = (d.uF 1 : ZMod Mmid) := by
      change (d.uF 1 : ZMod Mmid) * ((u0u⁻¹ : (ZMod Mmid)ˣ) : ZMod Mmid) * (u0u : ZMod Mmid) = _
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    have hlam2 : lam.2 * (d.uF 0 : ZMod Mmid) = (d.uF 2 : ZMod Mmid) := by
      change (d.uF 2 : ZMod Mmid) * ((u0u⁻¹ : (ZMod Mmid)ˣ) : ZMod Mmid) * (u0u : ZMod Mmid) = _
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    have hcast_eq1 : ∀ {m : ℕ} (hm : m ∣ Mmid),
        (ZMod.cast lam.1 : ZMod m) * (d.uF 0 : ZMod m) = (d.uF 1 : ZMod m) := by
      intro m hm
      have h := congrArg (ZMod.castHom hm (ZMod m)) hlam1
      rw [map_mul, map_intCast, map_intCast, zmod_castHom_eq_cast hm] at h
      exact h
    have hcast_eq2 : ∀ {m : ℕ} (hm : m ∣ Mmid),
        (ZMod.cast lam.2 : ZMod m) * (d.uF 0 : ZMod m) = (d.uF 2 : ZMod m) := by
      intro m hm
      have h := congrArg (ZMod.castHom hm (ZMod m)) hlam2
      rw [map_mul, map_intCast, map_intCast, zmod_castHom_eq_cast hm] at h
      exact h
    have hgood_res : ∀ p ∈ Mgood.primeFactors,
        d.IsGood1Prime p ∧
        IsUnit (d.n2 : ZMod p) ∧ IsUnit (d.n3 : ZMod p) ∧ IsUnit (d.n4 : ZMod p) ∧
        ∃ r : ZMod p,
          r = (q2 : ZMod p) * (d.n3 : ZMod p) * (d.n2 : ZMod p)⁻¹ ∧
          IsUnit r ∧
          r ^ 3 = (q3 : ZMod p) * (q2 : ZMod p) ^ 2 ∧
          (ZMod.cast lam.1 : ZMod p) =
            r * (q2 : ZMod p)⁻¹ * (S.F2 1 : ZMod p) * (S.F3 1 : ZMod p)⁻¹ ∧
          (ZMod.cast lam.2 : ZMod p) =
            (v1 : ZMod p) * r⁻¹ * (S.F2 1 : ZMod p) * (S.F4 1 : ZMod p)⁻¹ := by
      intro p hpG
      rcases good_datum_prop hMbad hd_real hpG with
        ⟨hgp, _, hundvd, hn2u, hn3u, hn4u, hru, hr3, heq1, heq2⟩
      have hp : p.Prime := (Nat.mem_primeFactors.mp hpG).1
      have : Fact p.Prime := ⟨hp⟩
      have hu0_ne : (d.uF 0 : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hundvd 0
      refine ⟨hgp, hn2u, hn3u, hn4u,
        (q2 : ZMod p) * (d.n3 : ZMod p) * (d.n2 : ZMod p)⁻¹, rfl, hru, hr3, ?_, ?_⟩
      · exact mul_right_cancel₀ hu0_ne ((hcast_eq1 (hdvd_G ⟨p, hpG⟩)).trans heq1.symm)
      · exact mul_right_cancel₀ hu0_ne ((hcast_eq2 (hdvd_G ⟨p, hpG⟩)).trans heq2.symm)
    have hlam_mem : lam ∈ fam := by
      rw [hfam_mem]
      refine ⟨fun p hpG => ?_, fun p hpS hk => ?_⟩
      · rcases hgood_res p hpG with ⟨_, _, _, _, r, _, hru, hr3, hl1, hl2⟩
        have hcond := (good_datum_prop hMbad hd_real hpG).2.1
        exact ((goodLocalSet_spec S v1 q2 q3 q4 p).2.2 hcond).1 _ |>.mpr
          ⟨r, hru, hr3, hl1, hl2⟩
      · rcases hBad_real hd_real p hpS hk with ⟨hundvd, lp, hlp, hlp1, hlp2⟩
        have hp : p.Prime := S.prime_of_mem_primes hpS
        have hpB : p ∈ sB := Finset.mem_filter.mpr ⟨hpS, hk⟩
        have hu0_u : IsUnit (d.uF 0 : ZMod (p ^ (S.tau p).eMid)) :=
          isUnit_intCast_zmod_prime_pow hp (hundvd 0)
        have h1 : (ZMod.cast lam.1 : ZMod (p ^ (S.tau p).eMid)) = lp.1 :=
          hu0_u.mul_right_cancel ((hcast_eq1 (hdvd_B ⟨p, hpB⟩)).trans hlp1.symm)
        have h2 : (ZMod.cast lam.2 : ZMod (p ^ (S.tau p).eMid)) = lp.2 :=
          hu0_u.mul_right_cancel ((hcast_eq2 (hdvd_B ⟨p, hpB⟩)).trans hlp2.symm)
        rw [h1, h2]
        exact hlp
    have hu_mem : (fun i : Fin 3 => (d.uF i : ℝ)) ∈ Λ lam :=
      ((hΛ lam).1 _).mpr ⟨d.uF, fun _ => rfl, hlam1.symm, hlam2.symm⟩
    exact ⟨lam, hlam_mem, hu_mem, hu_unit, hgood_res⟩
  · push_neg at hallG
    rcases hallG with ⟨p0, hp0, hp0_not⟩
    have hp0_empty : localGood p0 = ∅ := by
      unfold localGood goodLocalSet
      rw [dif_neg hp0_not]
    refine ⟨∅, Λ, localGood, fun _ => ∅, ?_, ?_, ?_, ?_,
      hGood_u, hGood_card, hGood_exact, ?_, ?_, hΛ⟩
    · simp
    · simp
    · intro lam
      simp only [Finset.notMem_empty, false_iff, not_and]
      intro hG
      exact absurd (hG p0 hp0) (by simp [hp0_empty])
    · simp only [Finset.card_empty]
      symm
      rw [Finset.prod_eq_zero hp0 (by simp [hp0_empty]), zero_mul]
    · intro p _ _
      simp
    · intro pair d hd_real
      exact absurd (good_datum_prop hMbad hd_real hp0).2.1 hp0_not

end Cl3SecondMoment
end
