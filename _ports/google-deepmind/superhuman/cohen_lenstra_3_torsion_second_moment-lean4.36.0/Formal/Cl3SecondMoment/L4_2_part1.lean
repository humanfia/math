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
import Formal.Cl3SecondMoment.D_m1_zero_quartic
import Formal.Cl3SecondMoment.L1_divisor_bound
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.L2_1a
import Formal.Cl3SecondMoment.L2_1c
import Formal.Cl3SecondMoment.L4_2_step1
import Formal.Cl3SecondMoment.L4_2_recovery_lat
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma two_pow_smallOmega_le_tau (m : ℕ) (hm : 1 ≤ m) :
    2 ^ smallOmega m ≤ tau m := by
  unfold smallOmega tau
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun S => ∏ p ∈ S, p) ?_ ?_
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_powerset] at hS
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨dvd_trans ?_ (Nat.prod_primeFactors_dvd m), by omega⟩
    exact Finset.prod_dvd_prod_of_subset S m.primeFactors (fun p => p) hS
  · intro S₁ hS₁ S₂ hS₂ hEq
    dsimp only at hEq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    ext p
    constructor
    · intro hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hS₁ hp)
      have hdvd : p ∣ ∏ q ∈ S₂, q := by
        rw [← hEq]
        exact Finset.dvd_prod_of_mem (fun q => q) hp
      obtain ⟨q, hqS₂, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff (fun q => q)).mp hdvd
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hS₂ hqS₂)
      have : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact this ▸ hqS₂
    · intro hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hS₂ hp)
      have hdvd : p ∣ ∏ q ∈ S₁, q := by
        rw [hEq]
        exact Finset.dvd_prod_of_mem (fun q => q) hp
      obtain ⟨q, hqS₁, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff (fun q => q)).mp hdvd
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hS₁ hqS₁)
      have : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact this ▸ hqS₁

private lemma tau_mono_of_dvd {a b : ℕ} (hb : 1 ≤ b) (hab : a ∣ b) :
    tau a ≤ tau b := by
  unfold tau
  exact Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hab)

private lemma d2_mul_eq {d' h : ℕ} (hhdvd : h ∣ d') :
    h * Nat.gcd h (d' / h) * ((d' / h) / Nat.gcd h (d' / h)) = d' := by
  rw [mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), Nat.mul_div_cancel' hhdvd]

private lemma d2_dvd_d' {d' h : ℕ} (hhdvd : h ∣ d') :
    (d' / h) / Nat.gcd h (d' / h) ∣ d' :=
  ⟨h * Nat.gcd h (d' / h), by rw [mul_comm, d2_mul_eq hhdvd]⟩

private lemma natAbs_le_of_abs_le {a b : ℤ} (h : |a| ≤ |b|) : a.natAbs ≤ b.natAbs := by
  have h1 : (a.natAbs : ℤ) ≤ (b.natAbs : ℤ) := by
    rwa [Int.natCast_natAbs, Int.natCast_natAbs]
  exact Int.ofNat_le.mp h1

private lemma one_le_natAbs_of_one_le_abs {a : ℤ} (h : 1 ≤ |a|) : 1 ≤ a.natAbs := by
  have h1 : (1 : ℤ) ≤ (a.natAbs : ℤ) := by
    rwa [Int.natCast_natAbs]
  exact Int.ofNat_le.mp h1

private lemma int_abs_cast_real (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private lemma int_sq_cast_real (z : ℤ) : (z : ℝ) ^ 2 = (z.natAbs : ℝ) ^ 2 := by
  rw [← sq_abs, int_abs_cast_real]

private lemma log_le_rpow_div (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith

private lemma sum_rpow_neg_gt_le (α Y : ℝ) (hα : 1 < α) (hY : 1 ≤ Y) (N : ℕ) :
    (∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Y < (m : ℝ)), (m : ℝ) ^ (-α)) ≤
      (α / (α - 1)) * Y ^ (1 - α) := by
  have h3 := harmonic_and_power_sum_bounds.2.2.1 α hα
  have hsumm : Summable (fun m : {n : ℕ // Y < (n : ℝ)} => (m.1 : ℝ) ^ (-α)) :=
    h3.1.subtype _
  let t : Finset {n : ℕ // Y < (n : ℝ)} := (Finset.Icc 1 N).subtype (fun n : ℕ => Y < (n : ℝ))
  have hsum_eq :
      (∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Y < (m : ℝ)), (m : ℝ) ^ (-α)) =
        ∑ m ∈ t, (m.1 : ℝ) ^ (-α) := by
    refine Finset.sum_bij (fun m hm => ⟨m, (Finset.mem_filter.mp hm).2⟩) ?_ ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_subtype.mpr (Finset.mem_filter.mp hm).1
    · intro m₁ _ m₂ _ hEq
      exact congrArg Subtype.val hEq
    · intro b hb
      exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hb, b.2⟩, rfl⟩
    · intro m _; rfl
  rw [hsum_eq]
  calc ∑ m ∈ t, (m.1 : ℝ) ^ (-α)
      ≤ ∑' (m : {n : ℕ // Y < (n : ℝ)}), (m.1 : ℝ) ^ (-α) :=
        hsumm.sum_le_tsum t (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m.1) _)
    _ ≤ (α / (α - 1)) * Y ^ (1 - α) := h3.2 Y hY

private lemma sum_rpow_neg_le (α : ℝ) (hα : 1 < α) (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-α)) ≤ 1 + α / (α - 1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty]
    have hα1 : 0 < α - 1 := by linarith
    positivity
  · have hsplit : Finset.Icc 1 N =
        insert 1 ((Finset.Icc 1 N).filter (fun m : ℕ => (1 : ℝ) < (m : ℝ))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro ⟨h1, hN'⟩
        rcases eq_or_lt_of_le h1 with rfl | hgt
        · exact Or.inl rfl
        · refine Or.inr ⟨⟨h1, hN'⟩, ?_⟩
          exact_mod_cast hgt
      · rintro (rfl | ⟨h, _⟩)
        · exact ⟨le_rfl, by omega⟩
        · exact h
    have hnotmem : (1 : ℕ) ∉ (Finset.Icc 1 N).filter (fun m : ℕ => (1 : ℝ) < (m : ℝ)) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have h1pow : ((1 : ℕ) : ℝ) ^ (-α) = 1 := by simp
    rw [h1pow]
    have htail := sum_rpow_neg_gt_le α 1 hα le_rfl N
    simp only [Real.one_rpow, mul_one] at htail
    linarith

private lemma sum_inv_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  have h := (harmonic_and_power_sum_bounds.1 (N : ℝ) (by exact_mod_cast hN)).2
  rwa [Nat.floor_natCast] at h

private lemma sum_inv_sqrt_le (X : ℝ) :
    (∑ m ∈ Finset.Icc 1 (Nat.floor X), (1 : ℝ) / Real.sqrt (m : ℝ)) ≤ 2 * Real.sqrt X := by
  by_cases hX1 : 1 ≤ X
  · have h := harmonic_and_power_sum_bounds.2.1 X hX1
    convert h using 2 with m
    rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg (Nat.cast_nonneg m)]
  · push Not at hX1
    have hfl : Nat.floor X = 0 := Nat.floor_eq_zero.mpr hX1
    rw [hfl]
    simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty]
    positivity

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ y ∈ t a ∪ s.biUnion t, f y
        ≤ ∑ y ∈ t a, f y + ∑ y ∈ s.biUnion t, f y :=
          sum_union_le_of_nonneg hf
      _ ≤ ∑ y ∈ t a, f y + ∑ x ∈ s, ∑ y ∈ t x, f y := by linarith

private lemma sum_image_le_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) (f : β → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ s.image g, f y ≤ ∑ x ∈ s, f (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

private lemma finite_and_ncard_biUnion_le {α β : Type*}
    (I : Finset α) (F : α → Set β) (hfin : ∀ x ∈ I, (F x).Finite) :
    (⋃ x ∈ (I : Set α), F x).Finite ∧
      ((⋃ x ∈ (I : Set α), F x).ncard : ℝ) ≤ ∑ x ∈ I, ((F x).ncard : ℝ) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfin_a : (F a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_s : ∀ x ∈ s, (F x).Finite :=
      fun x hx => hfin x (Finset.mem_insert_of_mem hx)
    obtain ⟨hUs_fin, hUs_card⟩ := ih hfin_s
    have hEq : (⋃ x ∈ ((insert a s : Finset α) : Set α), F x) =
        F a ∪ ⋃ x ∈ (s : Set α), F x := by
      simp [Finset.coe_insert]
    rw [hEq, Finset.sum_insert ha]
    refine ⟨hfin_a.union hUs_fin, ?_⟩
    have hle : (F a ∪ ⋃ x ∈ (s : Set α), F x).ncard ≤
        (F a).ncard + (⋃ x ∈ (s : Set α), F x).ncard := Set.ncard_union_le _ _
    have hleR : ((F a ∪ ⋃ x ∈ (s : Set α), F x).ncard : ℝ) ≤
        ((F a).ncard : ℝ) + ((⋃ x ∈ (s : Set α), F x).ncard : ℝ) := by exact_mod_cast hle
    linarith

private lemma finite_and_ncard_le_sum_of_subset_biUnion {α β : Type*}
    (I : Finset α) (F : α → Set β) (S : Set β)
    (hsub : S ⊆ ⋃ x ∈ (I : Set α), F x) (hfin : ∀ x ∈ I, (F x).Finite) :
    S.Finite ∧ (S.ncard : ℝ) ≤ ∑ x ∈ I, ((F x).ncard : ℝ) := by
  obtain ⟨hU_fin, hU_card⟩ := finite_and_ncard_biUnion_le I F hfin
  refine ⟨hU_fin.subset hsub, ?_⟩
  have hle : S.ncard ≤ (⋃ x ∈ (I : Set α), F x).ncard := Set.ncard_le_ncard hsub hU_fin
  have hleR : (S.ncard : ℝ) ≤ ((⋃ x ∈ (I : Set α), F x).ncard : ℝ) := by exact_mod_cast hle
  linarith

private lemma mem_m1ZeroLattice_iff (d2 : ℕ) (k : ℤ) (v : Fin 2 → ℤ) :
    v ∈ m1ZeroLattice d2 k ↔ Int.ModEq (d2 : ℤ) (v 1) (k * v 0) :=
  Iff.rfl

private lemma discreteTopology_m1ZeroLatticeReal (d2 : ℕ) (k : ℤ) :
    DiscreteTopology (m1ZeroLatticeReal d2 k) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hball : Metric.ball x 1 = {x} := by
    ext y
    simp only [Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · intro hdist
      apply Subtype.ext
      rcases x.2 with ⟨vx, _, hvx⟩
      rcases y.2 with ⟨vy, _, hvy⟩
      ext i
      have hcoord : dist (y.1 i) (x.1 i) < 1 :=
        lt_of_le_of_lt (dist_le_pi_dist y.1 x.1 i) hdist
      rw [Real.dist_eq, ← hvx, ← hvy] at hcoord
      change |((vy i : ℝ) - (vx i : ℝ))| < 1 at hcoord
      have hsub : |((vy i - vx i : ℤ) : ℝ)| < 1 := by push_cast; exact hcoord
      rw [int_abs_cast_real] at hsub
      have h0 : (vy i - vx i).natAbs = 0 := by
        have : (vy i - vx i).natAbs < 1 := by exact_mod_cast hsub
        omega
      have heq : vy i = vx i := by omega
      rw [← hvx, ← hvy]
      change (vy i : ℝ) = (vx i : ℝ)
      rw [heq]
    · rintro rfl
      simp
  rw [← hball]
  exact Metric.isOpen_ball

private lemma isZLattice_m1ZeroLatticeReal (d2 : ℕ) (hd2 : 1 ≤ d2) (k : ℤ) :
    @IsZLattice ℝ _ _ _ _ (m1ZeroLatticeReal d2 k) (discreteTopology_m1ZeroLatticeReal d2 k) := by
  let : DiscreteTopology (m1ZeroLatticeReal d2 k) := discreteTopology_m1ZeroLatticeReal d2 k
  refine ⟨?_⟩
  rw [eq_top_iff]
  intro x _
  have hv1 : (![(1 : ℝ), (k : ℝ)] : Fin 2 → ℝ) ∈ (m1ZeroLatticeReal d2 k : Set (Fin 2 → ℝ)) := by
    refine ⟨![1, k], ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_m1ZeroLattice_iff]
      simp
    · ext i; fin_cases i <;> simp [intVec2ToReal]
  have hv2 : (![(0 : ℝ), (d2 : ℝ)] : Fin 2 → ℝ) ∈ (m1ZeroLatticeReal d2 k : Set (Fin 2 → ℝ)) := by
    refine ⟨![0, (d2 : ℤ)], ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_m1ZeroLattice_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero]
      exact Int.modEq_zero_iff_dvd.mpr dvd_rfl
    · ext i; fin_cases i <;> simp [intVec2ToReal]
  have hd2_ne : (d2 : ℝ) ≠ 0 := by positivity
  have hx_eq : x = x 0 • ![(1 : ℝ), (k : ℝ)] +
      ((x 1 - (k : ℝ) * x 0) / (d2 : ℝ)) • ![(0 : ℝ), (d2 : ℝ)] := by
    ext i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hd2_ne]
      ring
  rw [hx_eq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span hv1))
    (Submodule.smul_mem _ _ (Submodule.subset_span hv2))

private def symmRect (U2 U3 : ℝ) : Set (Fin 2 → ℝ) :=
  Set.univ.pi ![Set.Icc (-U2) U2, Set.Icc (-U3) U3]

private lemma mem_symmRect_iff {U2 U3 : ℝ} {x : Fin 2 → ℝ} :
    x ∈ symmRect U2 U3 ↔ x 0 ∈ Set.Icc (-U2) U2 ∧ x 1 ∈ Set.Icc (-U3) U3 := by
  simp [symmRect, Fin.forall_fin_two]

private lemma isSymmConvexBody_symmRect {U2 U3 : ℝ} (hU2 : 0 < U2) (hU3 : 0 < U3) :
    IsSymmConvexBody (symmRect U2 U3) where
  isCompact := isCompact_univ_pi (fun i => by fin_cases i <;> exact isCompact_Icc)
  convex := convex_pi (fun i _ => by fin_cases i <;> exact convex_Icc _ _)
  symm := by
    intro x hx
    rw [mem_symmRect_iff] at hx ⊢
    rcases hx with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  interior_nonempty := by
    refine ⟨0, mem_interior.mpr ⟨Set.univ.pi ![Set.Ioo (-U2) U2, Set.Ioo (-U3) U3], ?_, ?_, ?_⟩⟩
    · intro x hx i _
      fin_cases i
      · exact Set.Ioo_subset_Icc_self (hx 0 trivial)
      · exact Set.Ioo_subset_Icc_self (hx 1 trivial)
    · exact isOpen_set_pi Set.finite_univ (fun i _ => by fin_cases i <;> exact isOpen_Ioo)
    · simp [Fin.forall_fin_two, hU2, hU3]

private lemma volume_symmRect {U2 U3 : ℝ} (hU2 : 0 < U2) (hU3 : 0 < U3) :
    (MeasureTheory.volume (symmRect U2 U3)).toReal = 4 * U2 * U3 := by
  rw [symmRect, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.volume_Icc,
    sub_neg_eq_add]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma succMinima_m1ZeroLattice_ge (d2 : ℕ) (hd2 : 1 ≤ d2)
    (lam : ZMod d2) (hlam : lam ^ 2 + lam + 1 = 0)
    {U2 U3 : ℝ} (hU2 : 0 < U2) (hU3 : 0 < U3) :
    Real.sqrt (d2 : ℝ) / (Real.sqrt 3 * max U2 U3) ≤
      succMinima (m1ZeroLatticeReal d2 (lam.val : ℤ)) (symmRect U2 U3) 1 := by
  have : NeZero d2 := ⟨by omega⟩
  unfold succMinima
  apply le_csInf
  · -- Nonempty
    let r : ℝ := (d2 : ℝ) / U3 + 1
    have hr : 0 < r := by positivity
    refine ⟨r, hr, ?_⟩
    have hvL : (![(0 : ℝ), (d2 : ℝ)] : Fin 2 → ℝ) ∈
        (m1ZeroLatticeReal d2 (lam.val : ℤ) : Set (Fin 2 → ℝ)) := by
      refine ⟨![0, (d2 : ℤ)], ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_m1ZeroLattice_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero]
        exact Int.modEq_zero_iff_dvd.mpr dvd_rfl
      · ext i; fin_cases i <;> simp [intVec2ToReal]
    have hvK : (![(0 : ℝ), (d2 : ℝ)] : Fin 2 → ℝ) ∈
        (fun x : Fin 2 → ℝ => r • x) '' symmRect U2 U3 := by
      refine ⟨![0, (d2 : ℝ) / r], ?_, ?_⟩
      · rw [mem_symmRect_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc]
        refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩
        · have : 0 ≤ (d2 : ℝ) / r := by positivity
          linarith
        · rw [div_le_iff₀ hr]
          have h1 : (d2 : ℝ) ≤ (d2 : ℝ) + U3 := by linarith
          have h2 : ((d2 : ℝ) / U3 + 1) * U3 = (d2 : ℝ) + U3 := by field_simp [hU3.ne']
          change (d2 : ℝ) ≤ U3 * ((d2 : ℝ) / U3 + 1)
          linarith
      · ext i
        fin_cases i
        · simp
        · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact mul_div_cancel₀ _ hr.ne'
    have hv_mem : (![(0 : ℝ), (d2 : ℝ)] : Fin 2 → ℝ) ∈
        Submodule.span ℝ ((m1ZeroLatticeReal d2 (lam.val : ℤ) : Set (Fin 2 → ℝ)) ∩
          ((fun x : Fin 2 → ℝ => r • x) '' symmRect U2 U3)) :=
      Submodule.subset_span ⟨hvL, hvK⟩
    have hv_ne : (![(0 : ℝ), (d2 : ℝ)] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have h1 := congrFun h0 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at h1
      have : (0 : ℝ) < (d2 : ℝ) := by positivity
      linarith
    have hpos : 0 < Module.finrank ℝ
        (Submodule.span ℝ ((m1ZeroLatticeReal d2 (lam.val : ℤ) : Set (Fin 2 → ℝ)) ∩
          ((fun x : Fin 2 → ℝ => r • x) '' symmRect U2 U3))) := by
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hv_mem⟩, by
        intro h0
        exact hv_ne (congrArg Subtype.val h0)⟩
    omega
  · -- Lower bound
    intro r ⟨hr, hrank⟩
    have hne_bot : Submodule.span ℝ
        ((m1ZeroLatticeReal d2 (lam.val : ℤ) : Set (Fin 2 → ℝ)) ∩
          ((fun x : Fin 2 → ℝ => r • x) '' symmRect U2 U3)) ≠ ⊥ := by
      intro hbot
      rw [hbot] at hrank
      have hzero : Module.finrank ℝ (⊥ : Submodule ℝ (Fin 2 → ℝ)) = 0 := finrank_bot ℝ (Fin 2 → ℝ)
      omega
    have hex : ∃ w ∈ (m1ZeroLatticeReal d2 (lam.val : ℤ) : Set (Fin 2 → ℝ)) ∩
        ((fun x : Fin 2 → ℝ => r • x) '' symmRect U2 U3), w ≠ 0 := by
      by_contra h
      push Not at h
      exact hne_bot (Submodule.span_eq_bot.mpr h)
    obtain ⟨w, ⟨hwL, hwK⟩, hw_ne⟩ := hex
    rcases hwL with ⟨v, hvL, rfl⟩
    rcases hwK with ⟨x, hxK, hrx⟩
    set X : ℤ := v 0
    set Y : ℤ := v 1
    have hXY_ne : X ≠ 0 ∨ Y ≠ 0 := by
      by_contra h
      push Not at h
      apply hw_ne
      ext i
      fin_cases i
      · simp [intVec2ToReal, X, h.1]
      · simp [intVec2ToReal, Y, h.2]
    have hQ_pos : 0 < quadFormQ X Y := by
      have h4 : 4 * quadFormQ X Y = (2 * X + Y) ^ 2 + 3 * Y ^ 2 := by
        unfold quadFormQ; ring
      by_contra hle
      push Not at hle
      have hY0 : Y = 0 := by nlinarith
      have hX0 : X = 0 := by nlinarith
      exact hXY_ne.elim (fun h => h hX0) (fun h => h hY0)
    have hQ_dvd : (d2 : ℤ) ∣ quadFormQ X Y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hmod : Int.ModEq (d2 : ℤ) Y ((lam.val : ℤ) * X) := hvL
      have hzmod : (Y : ZMod d2) = lam * (X : ZMod d2) := by
        have h1 := (ZMod.intCast_eq_intCast_iff Y ((lam.val : ℤ) * X) d2).mpr hmod
        push_cast at h1
        simpa [ZMod.natCast_zmod_val] using h1
      unfold quadFormQ
      push_cast
      rw [hzmod]
      calc (X : ZMod d2) ^ 2 + (X : ZMod d2) * (lam * (X : ZMod d2)) + (lam * (X : ZMod d2)) ^ 2
          = (X : ZMod d2) ^ 2 * (lam ^ 2 + lam + 1) := by ring
        _ = 0 := by rw [hlam, mul_zero]
    have hd2_le_Q : (d2 : ℤ) ≤ quadFormQ X Y := Int.le_of_dvd hQ_pos hQ_dvd
    have hd2_le_QR : (d2 : ℝ) ≤ (X : ℝ) ^ 2 + (X : ℝ) * (Y : ℝ) + (Y : ℝ) ^ 2 := by
      have : ((d2 : ℤ) : ℝ) ≤ (quadFormQ X Y : ℝ) := by exact_mod_cast hd2_le_Q
      simpa [quadFormQ] using this
    rw [mem_symmRect_iff] at hxK
    let M : ℝ := r * max U2 U3
    have hM_pos : 0 < M := mul_pos hr (lt_max_of_lt_left hU2)
    have hX_abs : |(X : ℝ)| ≤ M := by
      have h0 : r * x 0 = (X : ℝ) := congrFun hrx 0
      rw [← h0, abs_mul, abs_of_pos hr]
      have hx0 : |x 0| ≤ U2 := abs_le.mpr hxK.1
      exact mul_le_mul_of_nonneg_left (le_trans hx0 (le_max_left U2 U3)) hr.le
    have hY_abs : |(Y : ℝ)| ≤ M := by
      have h1 : r * x 1 = (Y : ℝ) := congrFun hrx 1
      rw [← h1, abs_mul, abs_of_pos hr]
      have hx1 : |x 1| ≤ U3 := abs_le.mpr hxK.2
      exact mul_le_mul_of_nonneg_left (le_trans hx1 (le_max_right U2 U3)) hr.le
    have hX2 : (X : ℝ) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (X : ℝ)]) hX_abs
    have hY2 : (Y : ℝ) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (Y : ℝ)]) hY_abs
    have hXY : (X : ℝ) * (Y : ℝ) ≤ M ^ 2 := by
      calc (X : ℝ) * (Y : ℝ)
          ≤ |(X : ℝ) * (Y : ℝ)| := le_abs_self _
        _ = |(X : ℝ)| * |(Y : ℝ)| := abs_mul _ _
        _ ≤ M * M := mul_le_mul hX_abs hY_abs (abs_nonneg _) hM_pos.le
        _ = M ^ 2 := by ring
    have hd2_le_3M2 : (d2 : ℝ) ≤ 3 * M ^ 2 := by linarith
    have hsqrt : Real.sqrt (d2 : ℝ) ≤ Real.sqrt 3 * M := by
      calc Real.sqrt (d2 : ℝ)
          ≤ Real.sqrt (3 * M ^ 2) := Real.sqrt_le_sqrt hd2_le_3M2
        _ = Real.sqrt 3 * Real.sqrt (M ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 3 * M := by rw [Real.sqrt_sq hM_pos.le]
    have hden_pos : 0 < Real.sqrt 3 * max U2 U3 :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (lt_max_of_lt_left hU2)
    rw [div_le_iff₀ hden_pos]
    calc Real.sqrt (d2 : ℝ)
        ≤ Real.sqrt 3 * (r * max U2 U3) := hsqrt
      _ = r * (Real.sqrt 3 * max U2 U3) := by ring

private lemma card_m1ZeroLattice_inter_rect (d2 : ℕ) (hd2 : 1 ≤ d2)
    (lam : ZMod d2) (hlam : lam ^ 2 + lam + 1 = 0)
    (hlcov : latticeCovolume (m1ZeroLatticeReal d2 (lam.val : ℤ)) = (d2 : ℝ))
    {U2 U3 : ℝ} (hU2 : 0 < U2) (hU3 : 0 < U3) :
    ((m1ZeroLatticeReal d2 (lam.val : ℤ) : Set (Fin 2 → ℝ)) ∩ symmRect U2 U3).Finite ∧
      (((m1ZeroLatticeReal d2 (lam.val : ℤ) : Set (Fin 2 → ℝ)) ∩ symmRect U2 U3).ncard : ℝ) ≤
        1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ) := by
  let : DiscreteTopology (m1ZeroLatticeReal d2 (lam.val : ℤ)) :=
    discreteTopology_m1ZeroLatticeReal d2 (lam.val : ℤ)
  let : IsZLattice ℝ (m1ZeroLatticeReal d2 (lam.val : ℤ)) :=
    isZLattice_m1ZeroLatticeReal d2 hd2 (lam.val : ℤ)
  have hK := isSymmConvexBody_symmRect hU2 hU3
  have hmain := card_lattice_inter_body_2d (m1ZeroLatticeReal d2 (lam.val : ℤ)) (symmRect U2 U3) hK
  refine ⟨hmain.1, ?_⟩
  have hnu := succMinima_m1ZeroLattice_ge d2 hd2 lam hlam hU2 hU3
  have hvol := volume_symmRect hU2 hU3
  have hnu_lb_pos : 0 < Real.sqrt (d2 : ℝ) / (Real.sqrt 3 * max U2 U3) := by
    have hd2pos : (0 : ℝ) < (d2 : ℝ) := by positivity
    have hmax : 0 < max U2 U3 := lt_max_of_lt_left hU2
    positivity
  have hdiv_nu : 2 / succMinima (m1ZeroLatticeReal d2 (lam.val : ℤ)) (symmRect U2 U3) 1 ≤
      4 * max U2 U3 / Real.sqrt (d2 : ℝ) := by
    have h1 : 2 / succMinima (m1ZeroLatticeReal d2 (lam.val : ℤ)) (symmRect U2 U3) 1 ≤
        2 / (Real.sqrt (d2 : ℝ) / (Real.sqrt 3 * max U2 U3)) :=
      div_le_div_of_nonneg_left (by norm_num) hnu_lb_pos hnu
    have h2 : 2 / (Real.sqrt (d2 : ℝ) / (Real.sqrt 3 * max U2 U3)) =
        2 * Real.sqrt 3 * max U2 U3 / Real.sqrt (d2 : ℝ) := by
      rw [div_div_eq_mul_div]; ring
    have hsqrt3 : Real.sqrt 3 ≤ 2 := by
      have : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have h3 : 2 * Real.sqrt 3 * max U2 U3 / Real.sqrt (d2 : ℝ) ≤
        4 * max U2 U3 / Real.sqrt (d2 : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hmax : 0 ≤ max U2 U3 := le_trans hU2.le (le_max_left U2 U3)
      nlinarith
    linarith
  have hvol_term : (25 / 2 : ℝ) *
      ((MeasureTheory.volume (symmRect U2 U3)).toReal /
        latticeCovolume (m1ZeroLatticeReal d2 (lam.val : ℤ))) =
      50 * U2 * U3 / (d2 : ℝ) := by
    rw [hvol, hlcov]
    ring
  linarith [hmain.2]

private lemma sorted_tuple_d'_lt {B : ℝ} {t : M1ZeroTuple} (ht : IsSortedM1ZeroTuple B t)
    (hB : 0 < B) :
    (t.d' : ℝ) < 2 * (t.r2.natAbs : ℝ) * (t.r3.natAbs : ℝ) * B := by
  obtain ⟨y4, hy4_gt, hy4_lt, hZ4, _⟩ := ht.1.exists_y4
  have hsum : (t.d' : ℤ) ^ 2 =
      t.r3 ^ 2 * t.r4 ^ 2 * (t.y2 : ℤ) +
      t.r2 ^ 2 * t.r4 ^ 2 * (t.y3 : ℤ) +
      t.r2 ^ 2 * t.r3 ^ 2 * (y4 : ℤ) := by
    have hZ4def : t.Z4 = (t.d' : ℤ) ^ 2 - t.Z2 - t.Z3 := rfl
    unfold M1ZeroTuple.Z2 M1ZeroTuple.Z3 at hZ4def
    linarith
  have hsumR : (t.d' : ℝ) ^ 2 =
      (t.r3.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 * (t.y2 : ℝ) +
      (t.r2.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 * (t.y3 : ℝ) +
      (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * (y4 : ℝ) := by
    have hcast : ((t.d' : ℤ) ^ 2 : ℝ) =
        ((t.r3 ^ 2 * t.r4 ^ 2 * (t.y2 : ℤ) +
          t.r2 ^ 2 * t.r4 ^ 2 * (t.y3 : ℤ) +
          t.r2 ^ 2 * t.r3 ^ 2 * (y4 : ℤ) : ℤ) : ℝ) := by exact_mod_cast hsum
    push_cast at hcast
    rw [int_sq_cast_real t.r2, int_sq_cast_real t.r3, int_sq_cast_real t.r4] at hcast
    linarith
  have hr43 : (t.r4.natAbs : ℝ) ≤ (t.r3.natAbs : ℝ) := by
    exact_mod_cast natAbs_le_of_abs_le ht.2.1
  have hr32 : (t.r3.natAbs : ℝ) ≤ (t.r2.natAbs : ℝ) := by
    exact_mod_cast natAbs_le_of_abs_le ht.2.2
  have hr42 : (t.r4.natAbs : ℝ) ≤ (t.r2.natAbs : ℝ) := le_trans hr43 hr32
  have hr2pos : (0 : ℝ) < (t.r2.natAbs : ℝ) := by
    have : 1 ≤ t.r2.natAbs := one_le_natAbs_of_one_le_abs ht.1.r2_abs_ge_one
    positivity
  have hr3pos : (0 : ℝ) < (t.r3.natAbs : ℝ) := by
    have : 1 ≤ t.r3.natAbs := one_le_natAbs_of_one_le_abs ht.1.r3_abs_ge_one
    positivity
  have h1 : (t.r3.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 * (t.y2 : ℝ) <
      (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * B ^ 2 := by
    have hmul : (t.r3.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 ≤
        (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 := by
      rw [mul_comm ((t.r3.natAbs : ℝ) ^ 2)]
      gcongr
    calc (t.r3.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 * (t.y2 : ℝ)
        ≤ (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * (t.y2 : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
      _ < (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * B ^ 2 :=
          mul_lt_mul_of_pos_left ht.1.y2_lt (by positivity)
  have h2 : (t.r2.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 * (t.y3 : ℝ) <
      (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * B ^ 2 := by
    have hmul : (t.r2.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 ≤
        (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 := by
      gcongr
    calc (t.r2.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 * (t.y3 : ℝ)
        ≤ (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * (t.y3 : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
      _ < (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * B ^ 2 :=
          mul_lt_mul_of_pos_left ht.1.y3_lt (by positivity)
  have h3 : (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * (y4 : ℝ) <
      (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * B ^ 2 :=
    mul_lt_mul_of_pos_left hy4_lt (by positivity)
  have hlt3 : (t.d' : ℝ) ^ 2 < 3 * ((t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * B ^ 2) := by
    linarith
  have hprod_pos : 0 < (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * B ^ 2 := by positivity
  have hsq : (t.d' : ℝ) ^ 2 < (2 * (t.r2.natAbs : ℝ) * (t.r3.natAbs : ℝ) * B) ^ 2 := by
    have : (2 * (t.r2.natAbs : ℝ) * (t.r3.natAbs : ℝ) * B) ^ 2 =
        4 * ((t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * B ^ 2) := by ring
    linarith
  by_contra hle
  push Not at hle
  have hpow : (2 * (t.r2.natAbs : ℝ) * (t.r3.natAbs : ℝ) * B) ^ 2 ≤ (t.d' : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  linarith

private lemma tuple_h_props {B : ℝ} {t : M1ZeroTuple} (ht : IsM1ZeroTuple B t) :
    1 ≤ t.h ∧ t.h ∣ t.d' ∧ t.h ∣ t.y2 ∧ t.h ∣ t.y3 ∧
    t.Z2' = t.r3 ^ 2 * t.r4 ^ 2 * (t.y2' : ℤ) ∧
    t.Z3' = t.r2 ^ 2 * t.r4 ^ 2 * (t.y3' : ℤ) := by
  have hdvd_d' : t.h ∣ t.d' := Nat.gcd_dvd_right _ _
  have hdvd_y2 : t.h ∣ t.y2 := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hdvd_y3 : t.h ∣ t.y3 := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hh_pos : 1 ≤ t.h := Nat.pos_of_dvd_of_pos hdvd_d' ht.d'_pos
  have hh_ne : (t.h : ℤ) ≠ 0 := by omega
  have hZ2' : t.Z2' = t.r3 ^ 2 * t.r4 ^ 2 * (t.y2' : ℤ) := by
    unfold M1ZeroTuple.Z2' M1ZeroTuple.Z2 M1ZeroTuple.y2'
    have hy2eq : (t.y2 : ℤ) = (t.y2 / t.h : ℕ) * (t.h : ℤ) := by
      have := Nat.div_mul_cancel hdvd_y2
      exact_mod_cast this.symm
    rw [hy2eq, ← mul_assoc]
    exact Int.mul_ediv_cancel _ hh_ne
  have hZ3' : t.Z3' = t.r2 ^ 2 * t.r4 ^ 2 * (t.y3' : ℤ) := by
    unfold M1ZeroTuple.Z3' M1ZeroTuple.Z3 M1ZeroTuple.y3'
    have hy3eq : (t.y3 : ℤ) = (t.y3 / t.h : ℕ) * (t.h : ℤ) := by
      have := Nat.div_mul_cancel hdvd_y3
      exact_mod_cast this.symm
    rw [hy3eq, ← mul_assoc]
    exact Int.mul_ediv_cancel _ hh_ne
  exact ⟨hh_pos, hdvd_d', hdvd_y2, hdvd_y3, hZ2', hZ3'⟩

private lemma tuple_y'_bounds {B : ℝ} {t : M1ZeroTuple} (ht : IsM1ZeroTuple B t) :
    (t.y2' : ℝ) ≤ min (B ^ 2) ((t.d' : ℝ) ^ 2 / ((t.r3.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2)) / (t.h : ℝ) ∧
    (t.y3' : ℝ) ≤ min (B ^ 2) ((t.d' : ℝ) ^ 2 / ((t.r2.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2)) / (t.h : ℝ) := by
  obtain ⟨hh_pos, _, hdvd_y2, hdvd_y3, _, _⟩ := tuple_h_props ht
  obtain ⟨y4, hy4_gt, _, hZ4, _⟩ := ht.exists_y4
  have hhR : (0 : ℝ) < (t.h : ℝ) := by positivity
  have hy2eq : (t.y2 : ℝ) = (t.h : ℝ) * (t.y2' : ℝ) := by
    have : t.h * t.y2' = t.y2 := Nat.mul_div_cancel' hdvd_y2
    exact_mod_cast this.symm
  have hy3eq : (t.y3 : ℝ) = (t.h : ℝ) * (t.y3' : ℝ) := by
    have : t.h * t.y3' = t.y3 := Nat.mul_div_cancel' hdvd_y3
    exact_mod_cast this.symm
  have hr2pos : (0 : ℝ) < (t.r2.natAbs : ℝ) := by
    have : 1 ≤ t.r2.natAbs := one_le_natAbs_of_one_le_abs ht.r2_abs_ge_one
    positivity
  have hr3pos : (0 : ℝ) < (t.r3.natAbs : ℝ) := by
    have : 1 ≤ t.r3.natAbs := one_le_natAbs_of_one_le_abs ht.r3_abs_ge_one
    positivity
  have hr4pos : (0 : ℝ) < (t.r4.natAbs : ℝ) := by
    have : 1 ≤ t.r4.natAbs := one_le_natAbs_of_one_le_abs ht.r4_abs_ge_one
    positivity
  have hsum : (t.d' : ℤ) ^ 2 =
      t.r3 ^ 2 * t.r4 ^ 2 * (t.y2 : ℤ) +
      t.r2 ^ 2 * t.r4 ^ 2 * (t.y3 : ℤ) +
      t.r2 ^ 2 * t.r3 ^ 2 * (y4 : ℤ) := by
    have hZ4def : t.Z4 = (t.d' : ℤ) ^ 2 - t.Z2 - t.Z3 := rfl
    unfold M1ZeroTuple.Z2 M1ZeroTuple.Z3 at hZ4def
    linarith
  have hsumR : (t.d' : ℝ) ^ 2 =
      (t.r3.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 * (t.y2 : ℝ) +
      (t.r2.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 * (t.y3 : ℝ) +
      (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * (y4 : ℝ) := by
    have hcast : ((t.d' : ℤ) ^ 2 : ℝ) =
        ((t.r3 ^ 2 * t.r4 ^ 2 * (t.y2 : ℤ) +
          t.r2 ^ 2 * t.r4 ^ 2 * (t.y3 : ℤ) +
          t.r2 ^ 2 * t.r3 ^ 2 * (y4 : ℤ) : ℤ) : ℝ) := by exact_mod_cast hsum
    push_cast at hcast
    rw [int_sq_cast_real t.r2, int_sq_cast_real t.r3, int_sq_cast_real t.r4] at hcast
    linarith
  have hZ2_le : (t.r3.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 * (t.y2 : ℝ) ≤ (t.d' : ℝ) ^ 2 := by
    have hnonneg2 : 0 ≤ (t.r2.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 * (t.y3 : ℝ) := by positivity
    have hnonneg3 : 0 ≤ (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * (y4 : ℝ) := by positivity
    linarith
  have hZ3_le : (t.r2.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 * (t.y3 : ℝ) ≤ (t.d' : ℝ) ^ 2 := by
    have hnonneg1 : 0 ≤ (t.r3.natAbs : ℝ) ^ 2 * (t.r4.natAbs : ℝ) ^ 2 * (t.y2 : ℝ) := by positivity
    have hnonneg3 : 0 ≤ (t.r2.natAbs : ℝ) ^ 2 * (t.r3.natAbs : ℝ) ^ 2 * (y4 : ℝ) := by positivity
    linarith
  constructor
  · rw [le_div_iff₀ hhR, mul_comm, ← hy2eq, le_min_iff]
    refine ⟨ht.y2_lt.le, ?_⟩
    rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ hhR, mul_comm, ← hy3eq, le_min_iff]
    refine ⟨ht.y3_lt.le, ?_⟩
    rw [le_div_iff₀ (by positivity)]
    linarith

private lemma tuple_y'_diff_dvd {B : ℝ} {t t0 : M1ZeroTuple}
    (ht : IsM1ZeroTuple B t) (ht0 : IsM1ZeroTuple B t0)
    (hr2 : t.r2 = t0.r2) (hr3 : t.r3 = t0.r3) (hr4 : t.r4 = t0.r4)
    (hd' : t.d' = t0.d') (hh : t.h = t0.h) :
    t0.r2 ^ 2 ∣ ((t.y2' : ℤ) - (t0.y2' : ℤ)) ∧
    t0.r3 ^ 2 ∣ ((t.y3' : ℤ) - (t0.y3' : ℤ)) := by
  obtain ⟨y4, _, _, hZ4, _⟩ := ht.exists_y4
  obtain ⟨y40, _, _, hZ40, _⟩ := ht0.exists_y4
  have hhd' : t0.h ∣ t0.d' := (tuple_h_props ht0).2.1
  have hsum_t : (t0.d' : ℤ) ^ 2 =
      t0.r3 ^ 2 * t0.r4 ^ 2 * (t0.h : ℤ) * (t.y2' : ℤ) +
      t0.r2 ^ 2 * t0.r4 ^ 2 * (t0.h : ℤ) * (t.y3' : ℤ) +
      t0.r2 ^ 2 * t0.r3 ^ 2 * (y4 : ℤ) := by
    have h1' : t.Z4 = (t.d' : ℤ) ^ 2 - t.Z2 - t.Z3 := rfl
    unfold M1ZeroTuple.Z2 M1ZeroTuple.Z3 at h1'
    have hy2 : (t.y2 : ℤ) = (t0.h : ℤ) * (t.y2' : ℤ) := by
      have hm : t.h * t.y2' = t.y2 := Nat.mul_div_cancel' (tuple_h_props ht).2.2.1
      rw [hh] at hm; exact_mod_cast hm.symm
    have hy3 : (t.y3 : ℤ) = (t0.h : ℤ) * (t.y3' : ℤ) := by
      have hm : t.h * t.y3' = t.y3 := Nat.mul_div_cancel' (tuple_h_props ht).2.2.2.1
      rw [hh] at hm; exact_mod_cast hm.symm
    rw [hr2, hr3, hr4, hd'] at h1'
    rw [hr2, hr3] at hZ4
    rw [hy2, hy3] at h1'; linarith
  have hsum_0 : (t0.d' : ℤ) ^ 2 =
      t0.r3 ^ 2 * t0.r4 ^ 2 * (t0.h : ℤ) * (t0.y2' : ℤ) +
      t0.r2 ^ 2 * t0.r4 ^ 2 * (t0.h : ℤ) * (t0.y3' : ℤ) +
      t0.r2 ^ 2 * t0.r3 ^ 2 * (y40 : ℤ) := by
    have h1' : t0.Z4 = (t0.d' : ℤ) ^ 2 - t0.Z2 - t0.Z3 := rfl
    unfold M1ZeroTuple.Z2 M1ZeroTuple.Z3 at h1'
    have hy2 : (t0.y2 : ℤ) = (t0.h : ℤ) * (t0.y2' : ℤ) := by
      have hm : t0.h * t0.y2' = t0.y2 := Nat.mul_div_cancel' (tuple_h_props ht0).2.2.1
      exact_mod_cast hm.symm
    have hy3 : (t0.y3 : ℤ) = (t0.h : ℤ) * (t0.y3' : ℤ) := by
      have hm : t0.h * t0.y3' = t0.y3 := Nat.mul_div_cancel' (tuple_h_props ht0).2.2.2.1
      exact_mod_cast hm.symm
    rw [hy2, hy3] at h1'; linarith
  have hcop_hr : Nat.Coprime t0.h (t0.r2 * t0.r3 * t0.r4).natAbs :=
    ht0.coprime_d'_r.coprime_dvd_left hhd'
  have hcop_r2_h : Nat.Coprime t0.r2.natAbs t0.h := by
    have hdvd : t0.r2.natAbs ∣ (t0.r2 * t0.r3 * t0.r4).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (hcop_hr.coprime_dvd_right hdvd).symm
  have hcop_r3_h : Nat.Coprime t0.r3.natAbs t0.h := by
    have hdvd : t0.r3.natAbs ∣ (t0.r2 * t0.r3 * t0.r4).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact (hcop_hr.coprime_dvd_right hdvd).symm
  constructor
  · have hdvd1 : t0.r2 ^ 2 ∣
        t0.r3 ^ 2 * t0.r4 ^ 2 * (t0.h : ℤ) * ((t.y2' : ℤ) - (t0.y2' : ℤ)) :=
      ⟨-(t0.r4 ^ 2 * (t0.h : ℤ) * ((t.y3' : ℤ) - (t0.y3' : ℤ)) +
        t0.r3 ^ 2 * ((y4 : ℤ) - (y40 : ℤ))), by linarith⟩
    have hdvd_nat := Int.natAbs_dvd_natAbs.mpr hdvd1
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at hdvd_nat
    have hcop_all : Nat.Coprime (t0.r2.natAbs ^ 2)
        (t0.r3.natAbs ^ 2 * t0.r4.natAbs ^ 2 * t0.h) :=
      ((ht0.coprime_r2_r3.pow_right 2).mul_right (ht0.coprime_r2_r4.pow_right 2)
        |>.mul_right hcop_r2_h).pow_left 2
    have hdvd2 := hcop_all.dvd_of_dvd_mul_left hdvd_nat
    rw [← Int.natAbs_pow] at hdvd2
    exact Int.natAbs_dvd_natAbs.mp hdvd2
  · have hdvd1 : t0.r3 ^ 2 ∣
        t0.r2 ^ 2 * t0.r4 ^ 2 * (t0.h : ℤ) * ((t.y3' : ℤ) - (t0.y3' : ℤ)) :=
      ⟨-(t0.r4 ^ 2 * (t0.h : ℤ) * ((t.y2' : ℤ) - (t0.y2' : ℤ)) +
        t0.r2 ^ 2 * ((y4 : ℤ) - (y40 : ℤ))), by linarith⟩
    have hdvd_nat := Int.natAbs_dvd_natAbs.mpr hdvd1
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at hdvd_nat
    have hcop_all : Nat.Coprime (t0.r3.natAbs ^ 2)
        (t0.r2.natAbs ^ 2 * t0.r4.natAbs ^ 2 * t0.h) :=
      ((ht0.coprime_r2_r3.symm.pow_right 2).mul_right (ht0.coprime_r3_r4.pow_right 2)
        |>.mul_right hcop_r3_h).pow_left 2
    have hdvd2 := hcop_all.dvd_of_dvd_mul_left hdvd_nat
    rw [← Int.natAbs_pow] at hdvd2
    exact Int.natAbs_dvd_natAbs.mp hdvd2

set_option maxHeartbeats 400000 in
private lemma fiber_bound_fixed_r_d'_h (B : ℝ) (hB : 1 ≤ B)
    (r2 r3 r4 : ℤ) (d' h : ℕ) (hd' : 1 ≤ d') (hh : 1 ≤ h) (hhd' : h ∣ d')
    (hr2 : 1 ≤ r2.natAbs) (hr3 : 1 ≤ r3.natAbs) (hr4 : 1 ≤ r4.natAbs) :
    let d1 := d' / h
    let gh := Nat.gcd h d1
    let d2 := d1 / gh
    let U2 := min (B ^ 2) ((d' : ℝ) ^ 2 / ((r3.natAbs : ℝ) ^ 2 * (r4.natAbs : ℝ) ^ 2)) /
      ((h : ℝ) * (r2.natAbs : ℝ) ^ 2)
    let U3 := min (B ^ 2) ((d' : ℝ) ^ 2 / ((r2.natAbs : ℝ) ^ 2 * (r4.natAbs : ℝ) ^ 2)) /
      ((h : ℝ) * (r3.natAbs : ℝ) ^ 2)
    let S := {t : M1ZeroTuple | IsM1ZeroTuple B t ∧
      t.r2 = r2 ∧ t.r3 = r3 ∧ t.r4 = r4 ∧ t.d' = d' ∧ t.h = h}
    S.Finite ∧
      (S.ncard : ℝ) ≤ (tau d2 : ℝ) * (1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ)) := by
  intro d1 gh d2 U2 U3 S
  have hd1_pos : 1 ≤ d1 := Nat.div_pos (Nat.le_of_dvd (by omega) hhd') (by omega)
  have hgh_dvd : gh ∣ d1 := Nat.gcd_dvd_right h d1
  have hgh_pos : 1 ≤ gh := Nat.pos_of_dvd_of_pos hgh_dvd (by omega)
  have hd2_pos : 1 ≤ d2 := Nat.div_pos (Nat.le_of_dvd (by omega) hgh_dvd) (by omega)
  have hd2_dvd : d2 ∣ d' := d2_dvd_d' hhd'
  have hU2_pos : 0 < U2 := by
    have hB2 : 0 < B ^ 2 := by positivity
    have hd'2 : 0 < (d' : ℝ) ^ 2 / ((r3.natAbs : ℝ) ^ 2 * (r4.natAbs : ℝ) ^ 2) := by positivity
    have hmin : 0 < min (B ^ 2) ((d' : ℝ) ^ 2 / ((r3.natAbs : ℝ) ^ 2 * (r4.natAbs : ℝ) ^ 2)) :=
      lt_min hB2 hd'2
    positivity
  have hU3_pos : 0 < U3 := by
    have hB2 : 0 < B ^ 2 := by positivity
    have hd'2 : 0 < (d' : ℝ) ^ 2 / ((r2.natAbs : ℝ) ^ 2 * (r4.natAbs : ℝ) ^ 2) := by positivity
    have hmin : 0 < min (B ^ 2) ((d' : ℝ) ^ 2 / ((r2.natAbs : ℝ) ^ 2 * (r4.natAbs : ℝ) ^ 2)) :=
      lt_min hB2 hd'2
    positivity
  by_cases hS_empty : S = ∅
  · rw [hS_empty]
    refine ⟨Set.finite_empty, ?_⟩
    simp only [Set.ncard_empty, Nat.cast_zero]
    have hmax : 0 ≤ max U2 U3 := le_trans hU2_pos.le (le_max_left _ _)
    positivity
  · obtain ⟨t_ex, ht_ex⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
    have hrec_ex := m1_zero_recovery_and_lattice.2.2 B t_ex ht_ex.1
    have hd2_eq_ex : t_ex.d2 = d2 := by
      unfold M1ZeroTuple.d2 M1ZeroTuple.gh M1ZeroTuple.d1
      rw [ht_ex.2.2.2.2.1, ht_ex.2.2.2.2.2]
    let LamSet : Set (ZMod d2) := {lam : ZMod d2 | lam ^ 2 + lam + 1 = 0}
    have hLam_fin : LamSet.Finite := by
      have := hrec_ex.2.2.2.2.2.2.2.1
      rwa [hd2_eq_ex] at this
    have hLam_card : LamSet.ncard ≤ tau d2 := by
      have h1 : LamSet.ncard ≤ 2 ^ smallOmega d2 := by
        have := hrec_ex.2.2.2.2.2.2.2.2.1
        rwa [hd2_eq_ex] at this
      exact le_trans h1 (two_pow_smallOmega_le_tau d2 hd2_pos)
    let LamFin : Finset (ZMod d2) := hLam_fin.toFinset
    let F : ZMod d2 → Set M1ZeroTuple := fun lam =>
      {t ∈ S | ![t.Z2', t.Z3'] ∈ m1ZeroLattice d2 (lam.val : ℤ) ∧
        latticeCovolume (m1ZeroLatticeReal d2 (lam.val : ℤ)) = (d2 : ℝ)}
    have hsub : S ⊆ ⋃ lam ∈ (LamFin : Set (ZMod d2)), F lam := by
      intro t ht
      have hrec := m1_zero_recovery_and_lattice.2.2 B t ht.1
      have hd2_eq : t.d2 = d2 := by
        unfold M1ZeroTuple.d2 M1ZeroTuple.gh M1ZeroTuple.d1
        rw [ht.2.2.2.2.1, ht.2.2.2.2.2]
      have hex : ∃ lam : ZMod d2, lam ^ 2 + lam + 1 = 0 ∧
          ![t.Z2', t.Z3'] ∈ m1ZeroLattice d2 (lam.val : ℤ) ∧
          latticeCovolume (m1ZeroLatticeReal d2 (lam.val : ℤ)) = (d2 : ℝ) := by
        have h0 := hrec.2.2.2.2.2.2.2.2.2
        rw [hd2_eq] at h0
        exact h0
      obtain ⟨lam, hlam_eq, hmem, hlcov⟩ := hex
      refine Set.mem_iUnion₂.mpr ⟨lam, ?_, ⟨ht, hmem, hlcov⟩⟩
      exact hLam_fin.mem_toFinset.mpr hlam_eq
    have hF_bound : ∀ lam ∈ LamFin, (F lam).Finite ∧
        ((F lam).ncard : ℝ) ≤ 1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ) := by
      intro lam hlam_mem
      have hlam : lam ^ 2 + lam + 1 = 0 := hLam_fin.mem_toFinset.mp hlam_mem
      by_cases hFe : F lam = ∅
      · rw [hFe]
        refine ⟨Set.finite_empty, ?_⟩
        simp only [Set.ncard_empty, Nat.cast_zero]
        have hmax : 0 ≤ max U2 U3 := le_trans hU2_pos.le (le_max_left _ _)
        positivity
      · obtain ⟨t0, ht0⟩ := Set.nonempty_iff_ne_empty.mpr hFe
        have hlcov : latticeCovolume (m1ZeroLatticeReal d2 (lam.val : ℤ)) = (d2 : ℝ) := ht0.2.2
        have hlat := card_m1ZeroLattice_inter_rect d2 hd2_pos lam hlam hlcov hU2_pos hU3_pos
        let φ : M1ZeroTuple → (Fin 2 → ℝ) := fun t =>
          ![((((t.y2' : ℤ) - (t0.y2' : ℤ)) / r2 ^ 2 : ℤ) : ℝ),
            ((((t.y3' : ℤ) - (t0.y3' : ℤ)) / r3 ^ 2 : ℤ) : ℝ)]
        have hdvd_diff : ∀ t ∈ F lam,
            r2 ^ 2 ∣ ((t.y2' : ℤ) - (t0.y2' : ℤ)) ∧
            r3 ^ 2 ∣ ((t.y3' : ℤ) - (t0.y3' : ℤ)) := by
          intro t ht
          have hd := tuple_y'_diff_dvd ht.1.1 ht0.1.1
            (ht.1.2.1.trans ht0.1.2.1.symm)
            (ht.1.2.2.1.trans ht0.1.2.2.1.symm)
            (ht.1.2.2.2.1.trans ht0.1.2.2.2.1.symm)
            (ht.1.2.2.2.2.1.trans ht0.1.2.2.2.2.1.symm)
            (ht.1.2.2.2.2.2.trans ht0.1.2.2.2.2.2.symm)
          rwa [ht0.1.2.1, ht0.1.2.2.1] at hd
        have hmaps : Set.MapsTo φ (F lam)
            ((m1ZeroLatticeReal d2 (lam.val : ℤ) : Set (Fin 2 → ℝ)) ∩ symmRect U2 U3) := by
          intro t ht
          obtain ⟨ht1, htr2, htr3, htr4, htd', hth⟩ := ht.1
          obtain ⟨ht01, ht0r2, ht0r3, ht0r4, ht0d', ht0h⟩ := ht0.1
          obtain ⟨_, _, _, _, hZ2't, hZ3't⟩ := tuple_h_props ht1
          obtain ⟨_, _, _, _, hZ2'0, hZ3'0⟩ := tuple_h_props ht01
          obtain ⟨hr2_dvd, hr3_dvd⟩ := hdvd_diff t ht
          have hcopd'r : Nat.Coprime d' (r2 * r3 * r4).natAbs := by
            have := ht1.coprime_d'_r; rwa [htd', htr2, htr3, htr4] at this
          set X : ℤ := ((t.y2' : ℤ) - (t0.y2' : ℤ)) / r2 ^ 2
          set Y : ℤ := ((t.y3' : ℤ) - (t0.y3' : ℤ)) / r3 ^ 2
          have hX_eq : r2 ^ 2 * X = (t.y2' : ℤ) - (t0.y2' : ℤ) := Int.mul_ediv_cancel' hr2_dvd
          have hY_eq : r3 ^ 2 * Y = (t.y3' : ℤ) - (t0.y3' : ℤ) := Int.mul_ediv_cancel' hr3_dvd
          constructor
          · refine ⟨![X, Y], ?_, ?_⟩
            · rw [SetLike.mem_coe, mem_m1ZeroLattice_iff]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              have hdiff := (m1ZeroLattice d2 (lam.val : ℤ)).sub_mem ht.2.1 ht0.2.1
              rw [mem_m1ZeroLattice_iff] at hdiff
              simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one] at hdiff
              have hZ2_diff : t.Z2' - t0.Z2' = (r2 * r3 * r4) ^ 2 * X := by
                rw [hZ2't, hZ2'0, htr3, htr4, ht0r3, ht0r4]
                calc r3 ^ 2 * r4 ^ 2 * (t.y2' : ℤ) - r3 ^ 2 * r4 ^ 2 * (t0.y2' : ℤ)
                    = r3 ^ 2 * r4 ^ 2 * ((t.y2' : ℤ) - (t0.y2' : ℤ)) := by ring
                  _ = r3 ^ 2 * r4 ^ 2 * (r2 ^ 2 * X) := by rw [← hX_eq]
                  _ = (r2 * r3 * r4) ^ 2 * X := by ring
              have hZ3_diff : t.Z3' - t0.Z3' = (r2 * r3 * r4) ^ 2 * Y := by
                rw [hZ3't, hZ3'0, htr2, htr4, ht0r2, ht0r4]
                calc r2 ^ 2 * r4 ^ 2 * (t.y3' : ℤ) - r2 ^ 2 * r4 ^ 2 * (t0.y3' : ℤ)
                    = r2 ^ 2 * r4 ^ 2 * ((t.y3' : ℤ) - (t0.y3' : ℤ)) := by ring
                  _ = r2 ^ 2 * r4 ^ 2 * (r3 ^ 2 * Y) := by rw [← hY_eq]
                  _ = (r2 * r3 * r4) ^ 2 * Y := by ring
              rw [hZ2_diff, hZ3_diff] at hdiff
              have hdvd_prod : (d2 : ℤ) ∣ (r2 * r3 * r4) ^ 2 * ((lam.val : ℤ) * X - Y) := by
                have := Int.modEq_iff_dvd.mp hdiff
                convert this using 1; ring
              have hdvd_nat := Int.natAbs_dvd_natAbs.mpr hdvd_prod
              rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow] at hdvd_nat
              have hcop_d2 : Nat.Coprime d2 ((r2 * r3 * r4).natAbs ^ 2) :=
                (hcopd'r.coprime_dvd_left hd2_dvd).pow_right 2
              have hdvd_sub := hcop_d2.dvd_of_dvd_mul_left hdvd_nat
              have hdvd_int : (d2 : ℤ) ∣ (lam.val : ℤ) * X - Y := by
                simpa using Int.natAbs_dvd_natAbs.mp hdvd_sub
              exact Int.modEq_iff_dvd.mpr hdvd_int
            · ext i; fin_cases i <;> simp [intVec2ToReal, φ, X, Y]
          · have hφ0 : φ t 0 = (X : ℝ) := rfl
            have hφ1 : φ t 1 = (Y : ℝ) := rfl
            rw [mem_symmRect_iff, hφ0, hφ1]
            have hbt := tuple_y'_bounds ht1
            have hb0 := tuple_y'_bounds ht01
            rw [htr2, htr3, htr4, htd', hth] at hbt
            rw [ht0r2, ht0r3, ht0r4, ht0d', ht0h] at hb0
            have hr2_pos : (0 : ℝ) < (r2.natAbs : ℝ) ^ 2 := by positivity
            have hr3_pos : (0 : ℝ) < (r3.natAbs : ℝ) ^ 2 := by positivity
            have hXR : (r2.natAbs : ℝ) ^ 2 * (X : ℝ) = (t.y2' : ℝ) - (t0.y2' : ℝ) := by
              have : ((r2 ^ 2 * X : ℤ) : ℝ) = (((t.y2' : ℤ) - (t0.y2' : ℤ) : ℤ) : ℝ) := by
                exact_mod_cast hX_eq
              push_cast at this
              rwa [int_sq_cast_real r2] at this
            have hYR : (r3.natAbs : ℝ) ^ 2 * (Y : ℝ) = (t.y3' : ℝ) - (t0.y3' : ℝ) := by
              have : ((r3 ^ 2 * Y : ℤ) : ℝ) = (((t.y3' : ℤ) - (t0.y3' : ℤ) : ℤ) : ℝ) := by
                exact_mod_cast hY_eq
              push_cast at this
              rwa [int_sq_cast_real r3] at this
            have hU2_eq : (r2.natAbs : ℝ) ^ 2 * U2 =
                min (B ^ 2) ((d' : ℝ) ^ 2 / ((r3.natAbs : ℝ) ^ 2 * (r4.natAbs : ℝ) ^ 2)) / (h : ℝ) := by
              dsimp only [U2]
              have hr2ne : (r2.natAbs : ℝ) ^ 2 ≠ 0 := hr2_pos.ne'
              have hhne : (h : ℝ) ≠ 0 := by positivity
              field_simp [hr2ne, hhne]
            have hU3_eq : (r3.natAbs : ℝ) ^ 2 * U3 =
                min (B ^ 2) ((d' : ℝ) ^ 2 / ((r2.natAbs : ℝ) ^ 2 * (r4.natAbs : ℝ) ^ 2)) / (h : ℝ) := by
              dsimp only [U3]
              have hr3ne : (r3.natAbs : ℝ) ^ 2 ≠ 0 := hr3_pos.ne'
              have hhne : (h : ℝ) ≠ 0 := by positivity
              field_simp [hr3ne, hhne]
            have hy2t_nn : (0 : ℝ) ≤ (t.y2' : ℝ) := Nat.cast_nonneg _
            have hy20_nn : (0 : ℝ) ≤ (t0.y2' : ℝ) := Nat.cast_nonneg _
            have hy3t_nn : (0 : ℝ) ≤ (t.y3' : ℝ) := Nat.cast_nonneg _
            have hy30_nn : (0 : ℝ) ≤ (t0.y3' : ℝ) := Nat.cast_nonneg _
            have hX_lb : -U2 ≤ (X : ℝ) := by
              refine le_of_mul_le_mul_left ?_ hr2_pos
              rw [mul_neg]
              linarith [hXR, hU2_eq, hb0.1, hy2t_nn]
            have hX_ub : (X : ℝ) ≤ U2 := by
              refine le_of_mul_le_mul_left ?_ hr2_pos
              linarith [hXR, hU2_eq, hbt.1, hy20_nn]
            have hY_lb : -U3 ≤ (Y : ℝ) := by
              refine le_of_mul_le_mul_left ?_ hr3_pos
              rw [mul_neg]
              linarith [hYR, hU3_eq, hb0.2, hy3t_nn]
            have hY_ub : (Y : ℝ) ≤ U3 := by
              refine le_of_mul_le_mul_left ?_ hr3_pos
              linarith [hYR, hU3_eq, hbt.2, hy30_nn]
            exact ⟨⟨hX_lb, hX_ub⟩, ⟨hY_lb, hY_ub⟩⟩
        have hinj : Set.InjOn φ (F lam) := by
          intro t1 ht1 t2 ht2 hEq
          have h0 : ((((t1.y2' : ℤ) - (t0.y2' : ℤ)) / r2 ^ 2 : ℤ) : ℝ) =
              ((((t2.y2' : ℤ) - (t0.y2' : ℤ)) / r2 ^ 2 : ℤ) : ℝ) := congrFun hEq 0
          have h1 : ((((t1.y3' : ℤ) - (t0.y3' : ℤ)) / r3 ^ 2 : ℤ) : ℝ) =
              ((((t2.y3' : ℤ) - (t0.y3' : ℤ)) / r3 ^ 2 : ℤ) : ℝ) := congrFun hEq 1
          have hXeq : (((t1.y2' : ℤ) - (t0.y2' : ℤ)) / r2 ^ 2) =
              (((t2.y2' : ℤ) - (t0.y2' : ℤ)) / r2 ^ 2) := Int.cast_injective h0
          have hYeq : (((t1.y3' : ℤ) - (t0.y3' : ℤ)) / r3 ^ 2) =
              (((t2.y3' : ℤ) - (t0.y3' : ℤ)) / r3 ^ 2) := Int.cast_injective h1
          have hd1' := hdvd_diff t1 ht1
          have hd2' := hdvd_diff t2 ht2
          have hy2'_eq : t1.y2' = t2.y2' := by
            have hmul := congrArg (fun z => r2 ^ 2 * z) hXeq
            rw [Int.mul_ediv_cancel' hd1'.1, Int.mul_ediv_cancel' hd2'.1] at hmul
            omega
          have hy3'_eq : t1.y3' = t2.y3' := by
            have hmul := congrArg (fun z => r3 ^ 2 * z) hYeq
            rw [Int.mul_ediv_cancel' hd1'.2, Int.mul_ediv_cancel' hd2'.2] at hmul
            omega
          have hy2_eq : t1.y2 = t2.y2 := by
            have h1' : t1.h * t1.y2' = t1.y2 := Nat.mul_div_cancel' (tuple_h_props ht1.1.1).2.2.1
            have h2' : t2.h * t2.y2' = t2.y2 := Nat.mul_div_cancel' (tuple_h_props ht2.1.1).2.2.1
            rw [ht1.1.2.2.2.2.2] at h1'
            rw [ht2.1.2.2.2.2.2] at h2'
            rw [← h1', ← h2', hy2'_eq]
          have hy3_eq : t1.y3 = t2.y3 := by
            have h1' : t1.h * t1.y3' = t1.y3 := Nat.mul_div_cancel' (tuple_h_props ht1.1.1).2.2.2.1
            have h2' : t2.h * t2.y3' = t2.y3 := Nat.mul_div_cancel' (tuple_h_props ht2.1.1).2.2.2.1
            rw [ht1.1.2.2.2.2.2] at h1'
            rw [ht2.1.2.2.2.2.2] at h2'
            rw [← h1', ← h2', hy3'_eq]
          have hDg := m1_zero_recovery_and_lattice.2.1.1 B t1 t2 ht1.1.1 ht2.1.1
            (ht1.1.2.1.trans ht2.1.2.1.symm)
            (ht1.1.2.2.1.trans ht2.1.2.2.1.symm)
            (ht1.1.2.2.2.1.trans ht2.1.2.2.2.1.symm)
            (ht1.1.2.2.2.2.1.trans ht2.1.2.2.2.2.1.symm)
            hy2_eq hy3_eq
          exact M1ZeroTuple.ext
            (ht1.1.2.1.trans ht2.1.2.1.symm)
            (ht1.1.2.2.1.trans ht2.1.2.2.1.symm)
            (ht1.1.2.2.2.1.trans ht2.1.2.2.2.1.symm)
            (ht1.1.2.2.2.2.1.trans ht2.1.2.2.2.2.1.symm)
            hy2_eq hy3_eq hDg.1 hDg.2
        have hF_fin : (F lam).Finite :=
          (hlat.1.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj
        have hF_card : (F lam).ncard ≤
            ((m1ZeroLatticeReal d2 (lam.val : ℤ) : Set (Fin 2 → ℝ)) ∩ symmRect U2 U3).ncard := by
          rw [← hinj.ncard_image]
          exact Set.ncard_le_ncard (Set.image_subset_iff.mpr hmaps) hlat.1
        refine ⟨hF_fin, ?_⟩
        have hF_cardR : ((F lam).ncard : ℝ) ≤
            (((m1ZeroLatticeReal d2 (lam.val : ℤ) : Set (Fin 2 → ℝ)) ∩ symmRect U2 U3).ncard : ℝ) := by
          exact_mod_cast hF_card
        linarith [hlat.2]
    obtain ⟨hS_fin, hS_card⟩ := finite_and_ncard_le_sum_of_subset_biUnion LamFin F S hsub
      (fun lam hlam => (hF_bound lam hlam).1)
    refine ⟨hS_fin, ?_⟩
    have hsum_le : (∑ lam ∈ LamFin, ((F lam).ncard : ℝ)) ≤
        ∑ _lam ∈ LamFin, (1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ)) :=
      Finset.sum_le_sum (fun lam hlam => (hF_bound lam hlam).2)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hLamFin_card : (LamFin.card : ℝ) ≤ (tau d2 : ℝ) := by
      have h1 : LamFin.card = LamSet.ncard := by
        rw [Set.ncard_eq_toFinset_card LamSet hLam_fin]
      rw [h1]
      exact_mod_cast hLam_card
    have hnonneg : 0 ≤ 1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ) := by
      have hmax : 0 ≤ max U2 U3 := le_trans hU2_pos.le (le_max_left _ _)
      positivity
    calc (S.ncard : ℝ)
        ≤ ∑ lam ∈ LamFin, ((F lam).ncard : ℝ) := hS_card
      _ ≤ (LamFin.card : ℝ) * (1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ)) := hsum_le
      _ ≤ (tau d2 : ℝ) * (1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hLamFin_card hnonneg

private lemma fiber_bound_fixed_abs_d'_h (B : ℝ) (hB : 1 ≤ B)
    (a2 a3 a4 d' h : ℕ) (hd' : 1 ≤ d') (hh : 1 ≤ h) (hhd' : h ∣ d')
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) :
    let d1 := d' / h
    let gh := Nat.gcd h d1
    let d2 := d1 / gh
    let U2 := min (B ^ 2) ((d' : ℝ) ^ 2 / ((a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) /
      ((h : ℝ) * (a2 : ℝ) ^ 2)
    let U3 := min (B ^ 2) ((d' : ℝ) ^ 2 / ((a2 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) /
      ((h : ℝ) * (a3 : ℝ) ^ 2)
    let S := {t : M1ZeroTuple | IsM1ZeroTuple B t ∧
      t.r2.natAbs = a2 ∧ t.r3.natAbs = a3 ∧ t.r4.natAbs = a4 ∧ t.d' = d' ∧ t.h = h}
    S.Finite ∧
      (S.ncard : ℝ) ≤ 8 * (tau d2 : ℝ) *
        (1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ)) := by
  intro d1 gh d2 U2 U3 S
  let s2 : Finset ℤ := {(a2 : ℤ), -(a2 : ℤ)}
  let s3 : Finset ℤ := {(a3 : ℤ), -(a3 : ℤ)}
  let s4 : Finset ℤ := {(a4 : ℤ), -(a4 : ℤ)}
  let signs : Finset (ℤ × ℤ × ℤ) := s2 ×ˢ (s3 ×ˢ s4)
  let F : (ℤ × ℤ × ℤ) → Set M1ZeroTuple := fun r =>
    {t : M1ZeroTuple | IsM1ZeroTuple B t ∧
      t.r2 = r.1 ∧ t.r3 = r.2.1 ∧ t.r4 = r.2.2 ∧ t.d' = d' ∧ t.h = h}
  have hsub : S ⊆ ⋃ r ∈ (signs : Set (ℤ × ℤ × ℤ)), F r := by
    intro t ht
    refine Set.mem_iUnion₂.mpr ⟨(t.r2, t.r3, t.r4), ?_, ⟨ht.1, rfl, rfl, rfl, ht.2.2.2.2.1, ht.2.2.2.2.2⟩⟩
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product]
    have hm2 : t.r2 ∈ s2 := by
      simp only [s2, Finset.mem_insert, Finset.mem_singleton]
      rw [← ht.2.1]
      exact Int.natAbs_eq t.r2
    have hm3 : t.r3 ∈ s3 := by
      simp only [s3, Finset.mem_insert, Finset.mem_singleton]
      rw [← ht.2.2.1]
      exact Int.natAbs_eq t.r3
    have hm4 : t.r4 ∈ s4 := by
      simp only [s4, Finset.mem_insert, Finset.mem_singleton]
      rw [← ht.2.2.2.1]
      exact Int.natAbs_eq t.r4
    exact ⟨hm2, hm3, hm4⟩
  have hF_bound : ∀ r ∈ signs, (F r).Finite ∧
      ((F r).ncard : ℝ) ≤ (tau d2 : ℝ) *
        (1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ)) := by
    intro ⟨r2, r3, r4⟩ hr
    simp only [signs, s2, s3, s4, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at hr
    have hr2abs : r2.natAbs = a2 := by rcases hr.1 with rfl | rfl <;> simp
    have hr3abs : r3.natAbs = a3 := by rcases hr.2.1 with rfl | rfl <;> simp
    have hr4abs : r4.natAbs = a4 := by rcases hr.2.2 with rfl | rfl <;> simp
    have hfb := fiber_bound_fixed_r_d'_h B hB r2 r3 r4 d' h hd' hh hhd'
      (hr2abs.symm ▸ ha2) (hr3abs.symm ▸ ha3) (hr4abs.symm ▸ ha4)
    simpa only [hr2abs, hr3abs, hr4abs] using hfb
  obtain ⟨hS_fin, hS_card⟩ := finite_and_ncard_le_sum_of_subset_biUnion signs F S hsub
    (fun r hr => (hF_bound r hr).1)
  refine ⟨hS_fin, ?_⟩
  have hcard_signs : (signs.card : ℝ) ≤ 8 := by
    have h2 : s2.card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
    have h3 : s3.card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
    have h4 : s4.card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
    have hprod : signs.card = s2.card * (s3.card * s4.card) := by
      simp [signs, Finset.card_product]
    have hle : signs.card ≤ 8 := by
      rw [hprod]
      calc s2.card * (s3.card * s4.card) ≤ 2 * (2 * 2) :=
            Nat.mul_le_mul h2 (Nat.mul_le_mul h3 h4)
        _ = 8 := by norm_num
    exact_mod_cast hle
  have hsum_le : (∑ r ∈ signs, ((F r).ncard : ℝ)) ≤
      (signs.card : ℝ) * ((tau d2 : ℝ) *
        (1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ))) := by
    calc (∑ r ∈ signs, ((F r).ncard : ℝ))
        ≤ ∑ _r ∈ signs, ((tau d2 : ℝ) *
            (1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ))) :=
          Finset.sum_le_sum (fun r hr => (hF_bound r hr).2)
      _ = (signs.card : ℝ) * ((tau d2 : ℝ) *
            (1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hU2_nonneg : 0 ≤ U2 := by
    have h1 : 0 ≤ min (B ^ 2) ((d' : ℝ) ^ 2 / ((a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) :=
      le_min (by positivity) (by positivity)
    positivity
  have hU3_nonneg : 0 ≤ U3 := by
    have h1 : 0 ≤ min (B ^ 2) ((d' : ℝ) ^ 2 / ((a2 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) :=
      le_min (by positivity) (by positivity)
    positivity
  have hnonneg : 0 ≤ (tau d2 : ℝ) *
      (1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ)) := by
    have hmax : 0 ≤ max U2 U3 := le_trans hU2_nonneg (le_max_left _ _)
    positivity
  calc (S.ncard : ℝ)
      ≤ ∑ r ∈ signs, ((F r).ncard : ℝ) := hS_card
    _ ≤ (signs.card : ℝ) * ((tau d2 : ℝ) *
          (1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ))) := hsum_le
    _ ≤ 8 * ((tau d2 : ℝ) *
          (1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_signs hnonneg
    _ = 8 * (tau d2 : ℝ) *
          (1 + 4 * max U2 U3 / Real.sqrt (d2 : ℝ) + 50 * U2 * U3 / (d2 : ℝ)) := by ring

private lemma sum_d'_h_le_sum_h_gh_d2 (Dmax Hmax : ℕ) (hDH : Dmax ≤ Hmax)
    (P : ℕ → Prop) [DecidablePred P]
    (M : ℕ → ℕ → ℕ)
    (hM : ∀ h gh d2, 1 ≤ h → 1 ≤ gh → 1 ≤ d2 → h * gh * d2 ≤ Dmax → d2 ≤ M h gh)
    (f : ℕ → ℕ → ℕ → ℝ) (hf : ∀ h gh d2, 0 ≤ f h gh d2) :
    (∑ d' ∈ Finset.Icc 1 Dmax, ∑ h ∈ d'.divisors.filter P,
        f h (Nat.gcd h (d' / h)) ((d' / h) / Nat.gcd h (d' / h))) ≤
      ∑ h ∈ (Finset.Icc 1 Hmax).filter P, ∑ gh ∈ h.divisors, ∑ d2 ∈ Finset.Icc 1 (M h gh),
        f h gh d2 := by
  let L : Finset (Σ _d' : ℕ, ℕ) := (Finset.Icc 1 Dmax).sigma (fun d' => d'.divisors.filter P)
  let R : Finset (Σ _h : ℕ, Σ _gh : ℕ, ℕ) :=
    ((Finset.Icc 1 Hmax).filter P).sigma (fun h => h.divisors.sigma (fun gh => Finset.Icc 1 (M h gh)))
  let g : (Σ _d' : ℕ, ℕ) → (Σ _h : ℕ, Σ _gh : ℕ, ℕ) :=
    fun x => ⟨x.2, ⟨Nat.gcd x.2 (x.1 / x.2), (x.1 / x.2) / Nat.gcd x.2 (x.1 / x.2)⟩⟩
  let F : (Σ _h : ℕ, Σ _gh : ℕ, ℕ) → ℝ := fun y => f y.1 y.2.1 y.2.2
  have hLHS : (∑ d' ∈ Finset.Icc 1 Dmax, ∑ h ∈ d'.divisors.filter P,
      f h (Nat.gcd h (d' / h)) ((d' / h) / Nat.gcd h (d' / h))) = ∑ x ∈ L, F (g x) := by
    rw [Finset.sum_sigma]
  have hRHS : (∑ h ∈ (Finset.Icc 1 Hmax).filter P, ∑ gh ∈ h.divisors,
      ∑ d2 ∈ Finset.Icc 1 (M h gh), f h gh d2) = ∑ y ∈ R, F y := by
    simp only [R, F, Finset.sum_sigma]
  rw [hLHS, hRHS]
  have hsub : L.image g ⊆ R := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨d', h⟩, hxL, rfl⟩
    simp only [L, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hxL
    rcases hxL with ⟨⟨hd'1, hd'max⟩, ⟨hhdvd, _⟩, hPh⟩
    have hh_pos : 1 ≤ h := Nat.pos_of_dvd_of_pos hhdvd (by omega)
    have hh_le : h ≤ Dmax := le_trans (Nat.le_of_dvd (by omega) hhdvd) hd'max
    have hd1_pos : 1 ≤ d' / h := Nat.div_pos (Nat.le_of_dvd (by omega) hhdvd) (by omega)
    have hgh_dvd_h : Nat.gcd h (d' / h) ∣ h := Nat.gcd_dvd_left _ _
    have hgh_dvd_d1 : Nat.gcd h (d' / h) ∣ d' / h := Nat.gcd_dvd_right _ _
    have hgh_pos : 1 ≤ Nat.gcd h (d' / h) := Nat.pos_of_dvd_of_pos hgh_dvd_d1 (by omega)
    have hd2_pos : 1 ≤ (d' / h) / Nat.gcd h (d' / h) :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hgh_dvd_d1) (by omega)
    have hprod : h * Nat.gcd h (d' / h) * ((d' / h) / Nat.gcd h (d' / h)) = d' := d2_mul_eq hhdvd
    simp only [R, g, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨⟨⟨hh_pos, le_trans hh_le hDH⟩, hPh⟩, ⟨hgh_dvd_h, by omega⟩,
      ⟨hd2_pos, hM _ _ _ hh_pos hgh_pos hd2_pos (by omega)⟩⟩
  have hinj : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y := by
    intro ⟨d'₁, h₁⟩ hx1 ⟨d'₂, h₂⟩ hx2 hEq
    simp only [L, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      Nat.mem_divisors] at hx1 hx2
    have hprod1 : h₁ * Nat.gcd h₁ (d'₁ / h₁) * ((d'₁ / h₁) / Nat.gcd h₁ (d'₁ / h₁)) = d'₁ :=
      d2_mul_eq hx1.2.1.1
    have hprod2 : h₂ * Nat.gcd h₂ (d'₂ / h₂) * ((d'₂ / h₂) / Nat.gcd h₂ (d'₂ / h₂)) = d'₂ :=
      d2_mul_eq hx2.2.1.1
    have hh_eq : h₁ = h₂ := congrArg Sigma.fst hEq
    have hgh_eq : Nat.gcd h₁ (d'₁ / h₁) = Nat.gcd h₂ (d'₂ / h₂) :=
      congrArg (fun z : Σ _h : ℕ, Σ _gh : ℕ, ℕ => z.2.1) hEq
    have hd2_eq : (d'₁ / h₁) / Nat.gcd h₁ (d'₁ / h₁) = (d'₂ / h₂) / Nat.gcd h₂ (d'₂ / h₂) :=
      congrArg (fun z : Σ _h : ℕ, Σ _gh : ℕ, ℕ => z.2.2) hEq
    have hd'_eq : d'₁ = d'₂ := by
      calc d'₁ = h₁ * Nat.gcd h₁ (d'₁ / h₁) * ((d'₁ / h₁) / Nat.gcd h₁ (d'₁ / h₁)) := hprod1.symm
        _ = h₂ * Nat.gcd h₂ (d'₂ / h₂) * ((d'₂ / h₂) / Nat.gcd h₂ (d'₂ / h₂)) := by
            rw [hd2_eq, hgh_eq, hh_eq]
        _ = d'₂ := hprod2
    subst hh_eq; subst hd'_eq; rfl
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hf y.1 y.2.1 y.2.2)

private lemma log_cube_bound (B : ℝ) (hB : 1 ≤ B) :
    (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2 * (1 + Real.log (2 * B)) ≤
      (20000 : ℝ) ^ 3 * B ^ ((1 : ℝ) / 3000) := by
  have hBpos : 0 < B := by linarith
  have hlogB : Real.log B ≤ 9000 * B ^ ((1 : ℝ) / 9000) := by
    have h := log_le_rpow_div B ((1 : ℝ) / 9000) hBpos (by norm_num)
    linarith
  have hB_rpow_ge1 : 1 ≤ B ^ ((1 : ℝ) / 9000) := Real.one_le_rpow hB (by norm_num)
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h1 : 1 + Real.log (4 * B ^ ((5 : ℝ) / 3)) ≤ 20000 * B ^ ((1 : ℝ) / 9000) := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hBpos _).ne', Real.log_rpow hBpos]
    linarith
  have h2 : 1 + Real.log (2 * B) ≤ 20000 * B ^ ((1 : ℝ) / 9000) := by
    rw [Real.log_mul (by norm_num) hBpos.ne']
    linarith
  have h1nn : 0 ≤ 1 + Real.log (4 * B ^ ((5 : ℝ) / 3)) := by
    have hge1 : 1 ≤ 4 * B ^ ((5 : ℝ) / 3) := by
      have := Real.one_le_rpow hB (by norm_num : (0 : ℝ) ≤ 5 / 3); linarith
    linarith [Real.log_nonneg hge1]
  have h2nn : 0 ≤ 1 + Real.log (2 * B) := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * B)]
  have hpow3 : (B ^ ((1 : ℝ) / 9000)) ^ 3 = B ^ ((1 : ℝ) / 3000) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]
    norm_num
  calc (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2 * (1 + Real.log (2 * B))
      ≤ (20000 * B ^ ((1 : ℝ) / 9000)) ^ 2 * (20000 * B ^ ((1 : ℝ) / 9000)) :=
        mul_le_mul (pow_le_pow_left₀ h1nn h1 2) h2 h2nn (by positivity)
    _ = (20000 : ℝ) ^ 3 * (B ^ ((1 : ℝ) / 9000)) ^ 3 := by ring
    _ = (20000 : ℝ) ^ 3 * B ^ ((1 : ℝ) / 3000) := by rw [hpow3]

private lemma two_mul_r2_r3_B_le (B : ℝ) (hB : 1 ≤ B) {a2 a3 : ℕ}
    (ha2 : a2 ≤ Nat.floor ((2 * B) ^ ((1 : ℝ) / 3)))
    (ha3 : a3 ≤ Nat.floor ((2 * B) ^ ((1 : ℝ) / 3))) :
    2 * (a2 : ℝ) * (a3 : ℝ) * B ≤ 4 * B ^ ((5 : ℝ) / 3) := by
  have hBpos : 0 < B := by linarith
  have h2Bnn : 0 ≤ (2 * B) ^ ((1 : ℝ) / 3) := by positivity
  have ha2R : (a2 : ℝ) ≤ (2 * B) ^ ((1 : ℝ) / 3) :=
    le_trans (by exact_mod_cast ha2) (Nat.floor_le h2Bnn)
  have ha3R : (a3 : ℝ) ≤ (2 * B) ^ ((1 : ℝ) / 3) :=
    le_trans (by exact_mod_cast ha3) (Nat.floor_le h2Bnn)
  have hmul : (2 * B) ^ ((1 : ℝ) / 3) * (2 * B) ^ ((1 : ℝ) / 3) = (2 * B) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have h2pow : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
    calc (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  calc 2 * (a2 : ℝ) * (a3 : ℝ) * B
      ≤ 2 * (2 * B) ^ ((1 : ℝ) / 3) * (2 * B) ^ ((1 : ℝ) / 3) * B := by
        have h1 : (a2 : ℝ) * (a3 : ℝ) ≤ (2 * B) ^ ((1 : ℝ) / 3) * (2 * B) ^ ((1 : ℝ) / 3) :=
          mul_le_mul ha2R ha3R (Nat.cast_nonneg _) h2Bnn
        nlinarith
    _ = 2 * ((2 * B) ^ ((1 : ℝ) / 3) * (2 * B) ^ ((1 : ℝ) / 3)) * B := by ring
    _ = 2 * (2 * B) ^ ((2 : ℝ) / 3) * B := by rw [hmul]
    _ = 2 * ((2 : ℝ) ^ ((2 : ℝ) / 3) * B ^ ((2 : ℝ) / 3)) * B := by
        rw [Real.mul_rpow (by norm_num) hBpos.le]
    _ ≤ 2 * (2 * B ^ ((2 : ℝ) / 3)) * B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2pow (by positivity)) (by norm_num)) hBpos.le
    _ = 4 * (B ^ ((2 : ℝ) / 3) * B ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = 4 * B ^ ((5 : ℝ) / 3) := by
        rw [← Real.rpow_add hBpos]
        norm_num

set_option maxHeartbeats 800000 in
theorem m1_zero_part1 :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, (10 : ℝ) ^ 10 ≤ B →
      Set.Finite
        {t : M1ZeroTuple |
          IsSortedM1ZeroTuple B t ∧
            (B ^ ((1 : ℝ) / 100) < |((t.r2 * t.r3 * t.r4 : ℤ) : ℝ)| ∨
              (t.d' : ℝ) ≤ B ^ ((98 : ℝ) / 100) ∨
              B ^ ((1 : ℝ) / 100) < (t.h : ℝ))} ∧
      (Set.ncard
        {t : M1ZeroTuple |
          IsSortedM1ZeroTuple B t ∧
            (B ^ ((1 : ℝ) / 100) < |((t.r2 * t.r3 * t.r4 : ℤ) : ℝ)| ∨
              (t.d' : ℝ) ≤ B ^ ((98 : ℝ) / 100) ∨
              B ^ ((1 : ℝ) / 100) < (t.h : ℝ))} : ℝ) ≤
        C * B ^ ((3997 : ℝ) / 1000) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := tau_le_const_mul_rpow ((1 : ℝ) / 200) (by norm_num)
  let C_t1 : ℝ := 8 * 1024 * C0 ^ 2
  let C_t2 : ℝ := 32 * 4 * 4 * 5 * 16 * C0 ^ 2
  let C_t3a : ℝ := 400 * 4 * C0 * 2 * (20000 : ℝ) ^ 3
  let C_t3b : ℝ := 400 * 3 * C0 * 3 * (20000 : ℝ) ^ 3
  let C_t3c : ℝ := 400 * 27 * C0 ^ 2
  refine ⟨C_t1 + C_t2 + C_t3a + C_t3b + C_t3c, by positivity, ?_⟩
  intro B hB10
  have hB : 1 ≤ B := le_trans (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ 10) hB10
  have hBpos : 0 < B := by linarith
  let R : ℕ := Nat.floor ((2 * B) ^ ((1 : ℝ) / 3))
  let D_top : ℕ := Nat.floor (4 * B ^ ((5 : ℝ) / 3))
  have hR_le : (R : ℝ) ≤ (2 * B) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hR_le2 : (R : ℝ) ≤ 2 * B ^ ((1 : ℝ) / 3) := by
    calc (R : ℝ) ≤ (2 * B) ^ ((1 : ℝ) / 3) := hR_le
      _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) :=
          Real.mul_rpow (by norm_num) hBpos.le
      _ ≤ 2 * B ^ ((1 : ℝ) / 3) := by
          have h2 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
            calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hR_ge1 : 1 ≤ R := by
    rw [Nat.one_le_floor_iff]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hDtop_ge1 : 1 ≤ 4 * B ^ ((5 : ℝ) / 3) := by
    have := Real.one_le_rpow hB (by norm_num : (0 : ℝ) ≤ 5 / 3)
    linarith
  have htau_top : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 4 * B ^ ((5 : ℝ) / 3) →
      (tau m : ℝ) ≤ 4 * C0 * B ^ ((1 : ℝ) / 120) := by
    intro m hm1 hmle
    have h1 := hC0 m hm1
    have h2 : (m : ℝ) ^ ((1 : ℝ) / 200) ≤ (4 * B ^ ((5 : ℝ) / 3)) ^ ((1 : ℝ) / 200) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) hmle (by norm_num)
    have h3 : (4 * B ^ ((5 : ℝ) / 3)) ^ ((1 : ℝ) / 200) =
        (4 : ℝ) ^ ((1 : ℝ) / 200) * B ^ ((1 : ℝ) / 120) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hBpos.le]
      norm_num
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 200) ≤ 4 := by
      calc (4 : ℝ) ^ ((1 : ℝ) / 200) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := Real.rpow_one 4
    calc (tau m : ℝ) ≤ C0 * (m : ℝ) ^ ((1 : ℝ) / 200) := h1
      _ ≤ C0 * ((4 * B ^ ((5 : ℝ) / 3)) ^ ((1 : ℝ) / 200)) :=
          mul_le_mul_of_nonneg_left h2 hC0_pos.le
      _ = C0 * ((4 : ℝ) ^ ((1 : ℝ) / 200) * B ^ ((1 : ℝ) / 120)) := by rw [h3]
      _ ≤ C0 * (4 * B ^ ((1 : ℝ) / 120)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) hC0_pos.le
      _ = 4 * C0 * B ^ ((1 : ℝ) / 120) := by ring
  -- Index sets
  let idxAll : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 R).biUnion fun a2 =>
    (Finset.Icc 1 a2).biUnion fun a3 =>
    (Finset.Icc 1 a3).biUnion fun a4 =>
    (Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B))).biUnion fun d' =>
    d'.divisors.image fun h => (a2, a3, a4, d', h)
  let idx3a : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    ((Finset.Icc 1 R).filter (fun a2 : ℕ => B ^ ((1 : ℝ) / 300) < (a2 : ℝ))).biUnion fun a2 =>
    (Finset.Icc 1 a2).biUnion fun a3 =>
    (Finset.Icc 1 a3).biUnion fun a4 =>
    (Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B))).biUnion fun d' =>
    d'.divisors.image fun h => (a2, a3, a4, d', h)
  let idx3b : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 R).biUnion fun a2 =>
    (Finset.Icc 1 a2).biUnion fun a3 =>
    (Finset.Icc 1 a3).biUnion fun a4 =>
    (Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B))).biUnion fun d' =>
    (d'.divisors.filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ))).image fun h =>
      (a2, a3, a4, d', h)
  let idx3c : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 R).biUnion fun a2 =>
    (Finset.Icc 1 a2).biUnion fun a3 =>
    (Finset.Icc 1 a3).biUnion fun a4 =>
    (Finset.Icc 1 (Nat.floor (B ^ ((98 : ℝ) / 100)))).biUnion fun d' =>
    d'.divisors.image fun h => (a2, a3, a4, d', h)
  let idxPart1 : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) := idx3a ∪ idx3b ∪ idx3c
  have hidx_sub : idxPart1 ⊆ idxAll := by
    intro x hx
    simp only [idxPart1, Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · simp only [idx3a, idxAll, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hx ⊢
      rcases hx with ⟨a2, ⟨ha2, _⟩, a3, ha3, a4, ha4, d', hd', h, hh, rfl⟩
      exact ⟨a2, ha2, a3, ha3, a4, ha4, d', hd', h, hh, rfl⟩
    · simp only [idx3b, idxAll, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hx ⊢
      rcases hx with ⟨a2, ha2, a3, ha3, a4, ha4, d', hd', h, ⟨hh, _⟩, rfl⟩
      exact ⟨a2, ha2, a3, ha3, a4, ha4, d', hd', h, hh, rfl⟩
    · simp only [idx3c, idxAll, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hx ⊢
      rcases hx with ⟨a2, ha2, a3, ha3, a4, ha4, d', ⟨hd'1, hd'le⟩, h, hh, rfl⟩
      refine ⟨a2, ha2, a3, ha3, a4, ha4, d', ⟨hd'1, ?_⟩, h, hh, rfl⟩
      refine le_trans hd'le (Nat.floor_mono ?_)
      have hB98 : B ^ ((98 : ℝ) / 100) ≤ B := by
        calc B ^ ((98 : ℝ) / 100) ≤ B ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
          _ = B := Real.rpow_one B
      have ha2_1 : (1 : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast ha2.1
      have ha3_1 : (1 : ℝ) ≤ (a3 : ℝ) := by exact_mod_cast ha3.1
      have ha23 : (1 : ℝ) ≤ (a2 : ℝ) * (a3 : ℝ) := one_le_mul_of_one_le_of_one_le ha2_1 ha3_1
      calc B ^ ((98 : ℝ) / 100) ≤ B := hB98
        _ ≤ 2 * ((a2 : ℝ) * (a3 : ℝ)) * B := by nlinarith
        _ = 2 * (a2 : ℝ) * (a3 : ℝ) * B := by ring
  -- Target set and fiber cover
  let Target : Set M1ZeroTuple :=
    {t : M1ZeroTuple |
      IsSortedM1ZeroTuple B t ∧
        (B ^ ((1 : ℝ) / 100) < |((t.r2 * t.r3 * t.r4 : ℤ) : ℝ)| ∨
          (t.d' : ℝ) ≤ B ^ ((98 : ℝ) / 100) ∨
          B ^ ((1 : ℝ) / 100) < (t.h : ℝ))}
  let Fib : (ℕ × ℕ × ℕ × ℕ × ℕ) → Set M1ZeroTuple := fun x =>
    {t : M1ZeroTuple | IsM1ZeroTuple B t ∧
      t.r2.natAbs = x.1 ∧ t.r3.natAbs = x.2.1 ∧ t.r4.natAbs = x.2.2.1 ∧
      t.d' = x.2.2.2.1 ∧ t.h = x.2.2.2.2}
  have hTarget_sub : Target ⊆ ⋃ x ∈ (idxPart1 : Set (ℕ × ℕ × ℕ × ℕ × ℕ)), Fib x := by
    intro t ht
    refine Set.mem_iUnion₂.mpr ⟨(t.r2.natAbs, t.r3.natAbs, t.r4.natAbs, t.d', t.h), ?_,
      ⟨ht.1.1, rfl, rfl, rfl, rfl, rfl⟩⟩
    have ha2_ge : 1 ≤ t.r2.natAbs := one_le_natAbs_of_one_le_abs ht.1.1.r2_abs_ge_one
    have ha3_ge : 1 ≤ t.r3.natAbs := one_le_natAbs_of_one_le_abs ht.1.1.r3_abs_ge_one
    have ha4_ge : 1 ≤ t.r4.natAbs := one_le_natAbs_of_one_le_abs ht.1.1.r4_abs_ge_one
    have ha43 : t.r4.natAbs ≤ t.r3.natAbs := natAbs_le_of_abs_le ht.1.2.1
    have ha32 : t.r3.natAbs ≤ t.r2.natAbs := natAbs_le_of_abs_le ht.1.2.2
    have ha2_le : t.r2.natAbs ≤ R := by
      refine Nat.le_floor ?_
      have := ht.1.1.r2_abs_lt
      rw [int_abs_cast_real] at this
      exact this.le
    have hd'_lt : (t.d' : ℝ) < 2 * (t.r2.natAbs : ℝ) * (t.r3.natAbs : ℝ) * B :=
      sorted_tuple_d'_lt ht.1 hBpos
    have hd'_le : t.d' ≤ Nat.floor (2 * (t.r2.natAbs : ℝ) * (t.r3.natAbs : ℝ) * B) :=
      Nat.le_floor hd'_lt.le
    have hhd' : t.h ∈ t.d'.divisors :=
      Nat.mem_divisors.mpr ⟨(tuple_h_props ht.1.1).2.1, by have := ht.1.1.d'_pos; omega⟩
    rw [Finset.mem_coe]
    rcases ht.2 with hcase1 | hcase2 | hcase3
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      simp only [idx3a, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      have ha2_gt : B ^ ((1 : ℝ) / 300) < (t.r2.natAbs : ℝ) := by
        have hprod_eq : |((t.r2 * t.r3 * t.r4 : ℤ) : ℝ)| =
            (t.r2.natAbs : ℝ) * (t.r3.natAbs : ℝ) * (t.r4.natAbs : ℝ) := by
          push_cast
          rw [abs_mul, abs_mul, int_abs_cast_real, int_abs_cast_real, int_abs_cast_real]
        have hcube : B ^ ((1 : ℝ) / 100) < (t.r2.natAbs : ℝ) ^ 3 := by
          rw [hprod_eq] at hcase1
          have h32 : (t.r3.natAbs : ℝ) ≤ (t.r2.natAbs : ℝ) := by exact_mod_cast ha32
          have h42 : (t.r4.natAbs : ℝ) ≤ (t.r2.natAbs : ℝ) := by exact_mod_cast (le_trans ha43 ha32)
          have hmul : (t.r2.natAbs : ℝ) * (t.r3.natAbs : ℝ) * (t.r4.natAbs : ℝ) ≤
              (t.r2.natAbs : ℝ) ^ 3 := by
            have : (t.r3.natAbs : ℝ) * (t.r4.natAbs : ℝ) ≤ (t.r2.natAbs : ℝ) * (t.r2.natAbs : ℝ) :=
              mul_le_mul h32 h42 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            calc (t.r2.natAbs : ℝ) * (t.r3.natAbs : ℝ) * (t.r4.natAbs : ℝ)
                = (t.r2.natAbs : ℝ) * ((t.r3.natAbs : ℝ) * (t.r4.natAbs : ℝ)) := by ring
              _ ≤ (t.r2.natAbs : ℝ) * ((t.r2.natAbs : ℝ) * (t.r2.natAbs : ℝ)) :=
                  mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
              _ = (t.r2.natAbs : ℝ) ^ 3 := by ring
          linarith
        by_contra hle
        push Not at hle
        have hcube_le : (t.r2.natAbs : ℝ) ^ 3 ≤ (B ^ ((1 : ℝ) / 300)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hle 3
        have hpow3 : (B ^ ((1 : ℝ) / 300)) ^ 3 = B ^ ((1 : ℝ) / 100) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; norm_num
        linarith
      exact ⟨t.r2.natAbs, ⟨⟨ha2_ge, ha2_le⟩, ha2_gt⟩, t.r3.natAbs, ⟨ha3_ge, ha32⟩,
        t.r4.natAbs, ⟨ha4_ge, ha43⟩, t.d', ⟨ht.1.1.d'_pos, hd'_le⟩, t.h, hhd', rfl⟩
    · apply Finset.mem_union_right
      simp only [idx3c, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
      exact ⟨t.r2.natAbs, ⟨ha2_ge, ha2_le⟩, t.r3.natAbs, ⟨ha3_ge, ha32⟩,
        t.r4.natAbs, ⟨ha4_ge, ha43⟩, t.d', ⟨ht.1.1.d'_pos, Nat.le_floor hcase2⟩, t.h, hhd', rfl⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      simp only [idx3b, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      exact ⟨t.r2.natAbs, ⟨ha2_ge, ha2_le⟩, t.r3.natAbs, ⟨ha3_ge, ha32⟩,
        t.r4.natAbs, ⟨ha4_ge, ha43⟩, t.d', ⟨ht.1.1.d'_pos, hd'_le⟩, t.h, ⟨hhd', hcase3⟩, rfl⟩
  -- Define per-index fiber bound components
  let d2of : ℕ → ℕ → ℕ := fun d' h => (d' / h) / Nat.gcd h (d' / h)
  let U2of : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun x =>
    min (B ^ 2) ((x.2.2.2.1 : ℝ) ^ 2 / ((x.2.1 : ℝ) ^ 2 * (x.2.2.1 : ℝ) ^ 2)) /
      ((x.2.2.2.2 : ℝ) * (x.1 : ℝ) ^ 2)
  let U3of : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun x =>
    min (B ^ 2) ((x.2.2.2.1 : ℝ) ^ 2 / ((x.1 : ℝ) ^ 2 * (x.2.2.1 : ℝ) ^ 2)) /
      ((x.2.2.2.2 : ℝ) * (x.2.1 : ℝ) ^ 2)
  let T1 : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℝ := fun x =>
    8 * (tau (d2of x.2.2.2.1 x.2.2.2.2) : ℝ)
  let T2 : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℝ := fun x =>
    32 * (tau (d2of x.2.2.2.1 x.2.2.2.2) : ℝ) *
      max (U2of x) (U3of x) / Real.sqrt (d2of x.2.2.2.1 x.2.2.2.2 : ℝ)
  let T3 : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℝ := fun x =>
    400 * (tau (d2of x.2.2.2.1 x.2.2.2.2) : ℝ) *
      (U2of x) * (U3of x) / (d2of x.2.2.2.1 x.2.2.2.2 : ℝ)
  have hT1_nn : ∀ x, 0 ≤ T1 x := fun x => by positivity
  have hU_nn : ∀ x, 0 ≤ U2of x ∧ 0 ≤ U3of x := fun x => by
    constructor
    · have : 0 ≤ min (B ^ 2) ((x.2.2.2.1 : ℝ) ^ 2 / ((x.2.1 : ℝ) ^ 2 * (x.2.2.1 : ℝ) ^ 2)) :=
        le_min (by positivity) (by positivity)
      positivity
    · have : 0 ≤ min (B ^ 2) ((x.2.2.2.1 : ℝ) ^ 2 / ((x.1 : ℝ) ^ 2 * (x.2.2.1 : ℝ) ^ 2)) :=
        le_min (by positivity) (by positivity)
      positivity
  have hT2_nn : ∀ x, 0 ≤ T2 x := fun x => by
    have hmax : 0 ≤ max (U2of x) (U3of x) := le_trans (hU_nn x).1 (le_max_left _ _)
    positivity
  have hT3_nn : ∀ x, 0 ≤ T3 x := fun x => by
    have ⟨h1, h2⟩ := hU_nn x
    positivity
  have hFib_bound : ∀ x ∈ idxAll, (Fib x).Finite ∧
      ((Fib x).ncard : ℝ) ≤ T1 x + T2 x + T3 x := by
    intro x hx
    simp only [idxAll, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Nat.mem_divisors] at hx
    rcases hx with ⟨a2, ⟨ha2_1, _⟩, a3, ⟨ha3_1, _⟩, a4, ⟨ha4_1, _⟩, d', ⟨hd'_1, _⟩,
      h, ⟨hhdvd, _⟩, rfl⟩
    have hh_1 : 1 ≤ h := Nat.pos_of_dvd_of_pos hhdvd (by omega)
    have hfb := fiber_bound_fixed_abs_d'_h B hB a2 a3 a4 d' h hd'_1 hh_1 hhdvd ha2_1 ha3_1 ha4_1
    refine ⟨hfb.1, ?_⟩
    have heq : 8 * (tau (d2of d' h) : ℝ) *
        (1 + 4 * max (U2of (a2, a3, a4, d', h)) (U3of (a2, a3, a4, d', h)) /
            Real.sqrt (d2of d' h : ℝ) +
          50 * U2of (a2, a3, a4, d', h) * U3of (a2, a3, a4, d', h) / (d2of d' h : ℝ)) =
        T1 (a2, a3, a4, d', h) + T2 (a2, a3, a4, d', h) + T3 (a2, a3, a4, d', h) := by
      dsimp only [T1, T2, T3]
      ring
    linarith [hfb.2]
  obtain ⟨hTarget_fin, hTarget_card⟩ := finite_and_ncard_le_sum_of_subset_biUnion idxPart1 Fib Target
    hTarget_sub (fun x hx => (hFib_bound x (hidx_sub hx)).1)
  refine ⟨hTarget_fin, ?_⟩
  have hcard_split : (Target.ncard : ℝ) ≤
      (∑ x ∈ idxAll, T1 x) + (∑ x ∈ idxAll, T2 x) +
      (∑ x ∈ idx3a, T3 x) + (∑ x ∈ idx3b, T3 x) + (∑ x ∈ idx3c, T3 x) := by
    have h1 : (∑ x ∈ idxPart1, ((Fib x).ncard : ℝ)) ≤
        ∑ x ∈ idxPart1, (T1 x + T2 x + T3 x) :=
      Finset.sum_le_sum (fun x hx => (hFib_bound x (hidx_sub hx)).2)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have hT1_le : ∑ x ∈ idxPart1, T1 x ≤ ∑ x ∈ idxAll, T1 x :=
      Finset.sum_le_sum_of_subset_of_nonneg hidx_sub (fun x _ _ => hT1_nn x)
    have hT2_le : ∑ x ∈ idxPart1, T2 x ≤ ∑ x ∈ idxAll, T2 x :=
      Finset.sum_le_sum_of_subset_of_nonneg hidx_sub (fun x _ _ => hT2_nn x)
    have hT3_le : ∑ x ∈ idxPart1, T3 x ≤
        (∑ x ∈ idx3a, T3 x) + (∑ x ∈ idx3b, T3 x) + (∑ x ∈ idx3c, T3 x) := by
      dsimp only [idxPart1]
      calc ∑ x ∈ (idx3a ∪ idx3b) ∪ idx3c, T3 x
          ≤ ∑ x ∈ idx3a ∪ idx3b, T3 x + ∑ x ∈ idx3c, T3 x :=
            sum_union_le_of_nonneg hT3_nn
        _ ≤ (∑ x ∈ idx3a, T3 x + ∑ x ∈ idx3b, T3 x) + ∑ x ∈ idx3c, T3 x := by
            linarith [sum_union_le_of_nonneg (s := idx3a) (t := idx3b) hT3_nn]
    linarith
  -- Bound 1: Constant term T1 over idxAll
  have hBound_T1 : ∑ x ∈ idxAll, T1 x ≤ C_t1 * B ^ ((3997 : ℝ) / 1000) := by
    have hstep : ∑ x ∈ idxAll, T1 x ≤
        ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
        ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
        ∑ h ∈ d'.divisors, T1 (a2, a3, a4, d', h) := by
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT1_nn) (Finset.sum_le_sum fun a2 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT1_nn) (Finset.sum_le_sum fun a3 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT1_nn) (Finset.sum_le_sum fun a4 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT1_nn) (Finset.sum_le_sum fun d' _ => ?_)
      exact sum_image_le_sum _ _ _ hT1_nn
    have hinner : ∀ a2 ∈ Finset.Icc 1 R, ∀ a3 ∈ Finset.Icc 1 a2, ∀ a4 ∈ Finset.Icc 1 a3,
        ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
        ∑ h ∈ d'.divisors, T1 (a2, a3, a4, d', h) ≤
          8 * (16 * C0 ^ 2 * B ^ ((1 : ℝ) / 60)) * (2 * (a2 : ℝ) * (a3 : ℝ) * B) := by
      intro a2 ha2 a3 ha3 a4 _
      rw [Finset.mem_Icc] at ha2 ha3
      have hterm : ∀ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
          ∑ h ∈ d'.divisors, T1 (a2, a3, a4, d', h) ≤ 8 * (16 * C0 ^ 2 * B ^ ((1 : ℝ) / 60)) := by
        intro d' hd'
        rw [Finset.mem_Icc] at hd'
        have hd'_leR : (d' : ℝ) ≤ 4 * B ^ ((5 : ℝ) / 3) := by
          calc (d' : ℝ) ≤ 2 * (a2 : ℝ) * (a3 : ℝ) * B :=
                le_trans (by exact_mod_cast hd'.2) (Nat.floor_le (by positivity))
            _ ≤ 4 * B ^ ((5 : ℝ) / 3) :=
                two_mul_r2_r3_B_le B hB ha2.2 (le_trans ha3.2 ha2.2)
        have htau_d' : (tau d' : ℝ) ≤ 4 * C0 * B ^ ((1 : ℝ) / 120) := htau_top d' hd'.1 hd'_leR
        have hsum_h : ∑ h ∈ d'.divisors, T1 (a2, a3, a4, d', h) ≤ 8 * (tau d' : ℝ) ^ 2 := by
          calc ∑ h ∈ d'.divisors, T1 (a2, a3, a4, d', h)
              ≤ ∑ _h ∈ d'.divisors, (8 * (tau d' : ℝ)) := by
                refine Finset.sum_le_sum fun h hh => ?_
                have hhdvd : h ∣ d' := (Nat.mem_divisors.mp hh).1
                have hd2_dvd : d2of d' h ∣ d' := d2_dvd_d' hhdvd
                have htm : (tau (d2of d' h) : ℝ) ≤ (tau d' : ℝ) := by
                  exact_mod_cast tau_mono_of_dvd hd'.1 hd2_dvd
                dsimp only [T1]; linarith
            _ = (tau d' : ℝ) * (8 * (tau d' : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; rfl
            _ = 8 * (tau d' : ℝ) ^ 2 := by ring
        have hsq : (tau d' : ℝ) ^ 2 ≤ 16 * C0 ^ 2 * B ^ ((1 : ℝ) / 60) := by
          have hsq1 : (tau d' : ℝ) ^ 2 ≤ (4 * C0 * B ^ ((1 : ℝ) / 120)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) htau_d' 2
          have hpow : (B ^ ((1 : ℝ) / 120)) ^ 2 = B ^ ((1 : ℝ) / 60) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; norm_num
          calc (tau d' : ℝ) ^ 2 ≤ (4 * C0 * B ^ ((1 : ℝ) / 120)) ^ 2 := hsq1
            _ = 16 * C0 ^ 2 * (B ^ ((1 : ℝ) / 120)) ^ 2 := by ring
            _ = 16 * C0 ^ 2 * B ^ ((1 : ℝ) / 60) := by rw [hpow]
        linarith
      calc ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
            ∑ h ∈ d'.divisors, T1 (a2, a3, a4, d', h)
          ≤ ∑ _d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
              (8 * (16 * C0 ^ 2 * B ^ ((1 : ℝ) / 60))) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B))).card : ℝ) *
              (8 * (16 * C0 ^ 2 * B ^ ((1 : ℝ) / 60))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (a2 : ℝ) * (a3 : ℝ) * B) * (8 * (16 * C0 ^ 2 * B ^ ((1 : ℝ) / 60))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [Nat.card_Icc]
            simpa using Nat.floor_le (by positivity : 0 ≤ 2 * (a2 : ℝ) * (a3 : ℝ) * B)
        _ = 8 * (16 * C0 ^ 2 * B ^ ((1 : ℝ) / 60)) * (2 * (a2 : ℝ) * (a3 : ℝ) * B) := by ring
    have houter : ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
        (2 * (a2 : ℝ) * (a3 : ℝ) * B) ≤ 2 * B * (R : ℝ) ^ 5 := by
      have ha4s : ∀ a2 ∈ Finset.Icc 1 R, ∀ a3 ∈ Finset.Icc 1 a2,
          ∑ _a4 ∈ Finset.Icc 1 a3, (2 * (a2 : ℝ) * (a3 : ℝ) * B) ≤ 2 * B * (R : ℝ) ^ 3 := by
        intro a2 ha2 a3 ha3
        rw [Finset.mem_Icc] at ha2 ha3
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        simp only [add_tsub_cancel_right]
        have ha2R : (a2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast ha2.2
        have ha3R : (a3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_trans ha3.2 ha2.2)
        have hmul : (a3 : ℝ) * (a2 : ℝ) * (a3 : ℝ) ≤ (R : ℝ) ^ 3 := by
          have h1 : (a3 : ℝ) * (a2 : ℝ) ≤ (R : ℝ) * (R : ℝ) :=
            mul_le_mul ha3R ha2R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have h2 : (a3 : ℝ) * (a2 : ℝ) * (a3 : ℝ) ≤ (R : ℝ) * (R : ℝ) * (R : ℝ) :=
            mul_le_mul h1 ha3R (Nat.cast_nonneg _) (by positivity)
          linarith [show (R : ℝ) * (R : ℝ) * (R : ℝ) = (R : ℝ) ^ 3 by ring]
        calc (a3 : ℝ) * (2 * (a2 : ℝ) * (a3 : ℝ) * B)
            = 2 * B * ((a3 : ℝ) * (a2 : ℝ) * (a3 : ℝ)) := by ring
          _ ≤ 2 * B * (R : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hmul (by positivity)
      calc ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3,
              (2 * (a2 : ℝ) * (a3 : ℝ) * B)
          ≤ ∑ a2 ∈ Finset.Icc 1 R, ∑ _a3 ∈ Finset.Icc 1 a2, (2 * B * (R : ℝ) ^ 3) :=
            Finset.sum_le_sum fun a2 ha2 => Finset.sum_le_sum fun a3 ha3 => ha4s a2 ha2 a3 ha3
        _ ≤ ∑ _a2 ∈ Finset.Icc 1 R, ((R : ℝ) * (2 * B * (R : ℝ) ^ 3)) := by
            refine Finset.sum_le_sum fun a2 ha2 => ?_
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            simp only [add_tsub_cancel_right]
            have ha2R : (a2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha2).2
            exact mul_le_mul_of_nonneg_right ha2R (by positivity)
        _ = (R : ℝ) * ((R : ℝ) * (2 * B * (R : ℝ) ^ 3)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
        _ = 2 * B * (R : ℝ) ^ 5 := by ring
    have hR5 : (R : ℝ) ^ 5 ≤ 32 * B ^ ((5 : ℝ) / 3) := by
      have h1 : (R : ℝ) ^ 5 ≤ (2 * B ^ ((1 : ℝ) / 3)) ^ 5 :=
        pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le2 5
      have h2 : (B ^ ((1 : ℝ) / 3)) ^ 5 = B ^ ((5 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; norm_num
      calc (R : ℝ) ^ 5 ≤ (2 * B ^ ((1 : ℝ) / 3)) ^ 5 := h1
        _ = 32 * (B ^ ((1 : ℝ) / 3)) ^ 5 := by ring
        _ = 32 * B ^ ((5 : ℝ) / 3) := by rw [h2]
    have hBexp : B ^ ((1 : ℝ) / 60) * B * B ^ ((5 : ℝ) / 3) ≤ B ^ ((3997 : ℝ) / 1000) := by
      have h1 : B ^ ((1 : ℝ) / 60) * B * B ^ ((5 : ℝ) / 3) = B ^ ((161 : ℝ) / 60) := by
        calc B ^ ((1 : ℝ) / 60) * B * B ^ ((5 : ℝ) / 3)
            = B ^ ((1 : ℝ) / 60) * B ^ (1 : ℝ) * B ^ ((5 : ℝ) / 3) := by rw [Real.rpow_one]
          _ = B ^ ((1 : ℝ) / 60 + 1) * B ^ ((5 : ℝ) / 3) := by rw [← Real.rpow_add hBpos]
          _ = B ^ ((1 : ℝ) / 60 + 1 + 5 / 3) := by rw [← Real.rpow_add hBpos]
          _ = B ^ ((161 : ℝ) / 60) := by norm_num
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
    calc ∑ x ∈ idxAll, T1 x
        ≤ ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
            (8 * (16 * C0 ^ 2 * B ^ ((1 : ℝ) / 60)) * (2 * (a2 : ℝ) * (a3 : ℝ) * B)) := by
          refine le_trans hstep ?_
          exact Finset.sum_le_sum fun a2 ha2 => Finset.sum_le_sum fun a3 ha3 =>
            Finset.sum_le_sum fun a4 ha4 => hinner a2 ha2 a3 ha3 a4 ha4
      _ = (8 * (16 * C0 ^ 2 * B ^ ((1 : ℝ) / 60))) *
            ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
              (2 * (a2 : ℝ) * (a3 : ℝ) * B) := by
          simp only [← Finset.mul_sum]
      _ ≤ (8 * (16 * C0 ^ 2 * B ^ ((1 : ℝ) / 60))) * (2 * B * (R : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left houter (by positivity)
      _ ≤ (8 * (16 * C0 ^ 2 * B ^ ((1 : ℝ) / 60))) * (2 * B * (32 * B ^ ((5 : ℝ) / 3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR5 (by positivity)) (by positivity)
      _ = C_t1 * (B ^ ((1 : ℝ) / 60) * B * B ^ ((5 : ℝ) / 3)) := by dsimp only [C_t1]; ring
      _ ≤ C_t1 * B ^ ((3997 : ℝ) / 1000) := mul_le_mul_of_nonneg_left hBexp (by positivity)
  -- Bound 2: Boundary term T2 over idxAll
  have hBound_T2 : ∑ x ∈ idxAll, T2 x ≤ C_t2 * B ^ ((3997 : ℝ) / 1000) := by
    have hstep : ∑ x ∈ idxAll, T2 x ≤
        ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
        ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
        ∑ h ∈ d'.divisors, T2 (a2, a3, a4, d', h) := by
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT2_nn) (Finset.sum_le_sum fun a2 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT2_nn) (Finset.sum_le_sum fun a3 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT2_nn) (Finset.sum_le_sum fun a4 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT2_nn) (Finset.sum_le_sum fun d' _ => ?_)
      exact sum_image_le_sum _ _ _ hT2_nn
    have hinner : ∀ a2 ∈ Finset.Icc 1 R, ∀ a3 ∈ Finset.Icc 1 a2, ∀ a4 ∈ Finset.Icc 1 a3,
        ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
        ∑ h ∈ d'.divisors, T2 (a2, a3, a4, d', h) ≤
          32 * (4 * C0 * B ^ ((1 : ℝ) / 120)) * (4 * Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B)) *
          (B ^ 2 / (a3 : ℝ) ^ 2) * (5 * C0) := by
      intro a2 ha2 a3 ha3 a4 _
      rw [Finset.mem_Icc] at ha2 ha3
      have ha32 : (a3 : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast ha3.2
      have ha3pos : (0 : ℝ) < (a3 : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha2pos : (0 : ℝ) < (a2 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hDmax_le : Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B) ≤ D_top :=
        Nat.floor_mono (two_mul_r2_r3_B_le B hB ha2.2 (le_trans ha3.2 ha2.2))
      let f2 : ℕ → ℕ → ℕ → ℝ := fun h _gh d2 =>
        32 * (4 * C0 * B ^ ((1 : ℝ) / 120)) * (B ^ 2 / ((h : ℝ) * (a3 : ℝ) ^ 2)) *
          (1 / Real.sqrt (d2 : ℝ))
      have hpt : ∀ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
          ∀ h ∈ d'.divisors,
          T2 (a2, a3, a4, d', h) ≤ f2 h (Nat.gcd h (d' / h)) (d2of d' h) := by
        intro d' hd' h hh
        rw [Finset.mem_Icc] at hd'
        have hhdvd : h ∣ d' := (Nat.mem_divisors.mp hh).1
        have hhpos : (0 : ℝ) < (h : ℝ) := by
          have := Nat.pos_of_dvd_of_pos hhdvd (by omega); positivity
        have hd2_pos : 1 ≤ d2of d' h := by
          have hd1 := Nat.div_pos (Nat.le_of_dvd (by omega) hhdvd) (Nat.pos_of_dvd_of_pos hhdvd (by omega))
          exact Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_right _ _))
            (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hd1)
        have hd2_le : (d2of d' h : ℝ) ≤ 4 * B ^ ((5 : ℝ) / 3) := by
          have hd2_dvd : d2of d' h ∣ d' := d2_dvd_d' hhdvd
          have hd2_led' : (d2of d' h : ℝ) ≤ (d' : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (by omega) hd2_dvd
          calc (d2of d' h : ℝ) ≤ (d' : ℝ) := hd2_led'
            _ ≤ 2 * (a2 : ℝ) * (a3 : ℝ) * B :=
                le_trans (by exact_mod_cast hd'.2) (Nat.floor_le (by positivity))
            _ ≤ 4 * B ^ ((5 : ℝ) / 3) :=
                two_mul_r2_r3_B_le B hB ha2.2 (le_trans ha3.2 ha2.2)
        have htau : (tau (d2of d' h) : ℝ) ≤ 4 * C0 * B ^ ((1 : ℝ) / 120) :=
          htau_top _ hd2_pos hd2_le
        have hmaxU : max (U2of (a2, a3, a4, d', h)) (U3of (a2, a3, a4, d', h)) ≤
            B ^ 2 / ((h : ℝ) * (a3 : ℝ) ^ 2) := by
          apply max_le
          · calc U2of (a2, a3, a4, d', h)
                ≤ B ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2) :=
                  div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
              _ ≤ B ^ 2 / ((h : ℝ) * (a3 : ℝ) ^ 2) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha3pos.le ha32 2) hhpos.le)
          · exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        dsimp only [T2, f2]
        have hmax_nn : 0 ≤ max (U2of (a2, a3, a4, d', h)) (U3of (a2, a3, a4, d', h)) :=
          le_trans (hU_nn _).1 (le_max_left _ _)
        have hprod : (tau (d2of d' h) : ℝ) * max (U2of (a2, a3, a4, d', h)) (U3of (a2, a3, a4, d', h)) ≤
            (4 * C0 * B ^ ((1 : ℝ) / 120)) * (B ^ 2 / ((h : ℝ) * (a3 : ℝ) ^ 2)) :=
          mul_le_mul htau hmaxU hmax_nn (by positivity)
        have hdiv : 32 * (tau (d2of d' h) : ℝ) *
            max (U2of (a2, a3, a4, d', h)) (U3of (a2, a3, a4, d', h)) /
              Real.sqrt (d2of d' h : ℝ) ≤
            32 * (4 * C0 * B ^ ((1 : ℝ) / 120)) * (B ^ 2 / ((h : ℝ) * (a3 : ℝ) ^ 2)) /
              Real.sqrt (d2of d' h : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
          rw [mul_assoc 32, mul_assoc 32]
          exact mul_le_mul_of_nonneg_left hprod (by norm_num)
        simpa [div_eq_mul_inv, mul_assoc] using hdiv
      have hreparam := sum_d'_h_le_sum_h_gh_d2
        (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)) D_top hDmax_le
        (fun _ => True)
        (fun h gh => Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B / ((h : ℝ) * (gh : ℝ))))
        (fun h gh d2 hh1 hgh1 _ hprod => by
          refine Nat.le_floor ?_
          rw [le_div_iff₀ (by positivity)]
          have hle1 : (d2 : ℝ) * ((h : ℝ) * (gh : ℝ)) = ((h * gh * d2 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hle1]
          exact le_trans (by exact_mod_cast hprod) (Nat.floor_le (by positivity)))
        f2 (fun h gh d2 => by dsimp only [f2]; positivity)
      have hsum_d2 : ∀ h ∈ (Finset.Icc 1 D_top).filter (fun _ => True), ∀ gh ∈ h.divisors,
          ∑ d2 ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B / ((h : ℝ) * (gh : ℝ)))),
            f2 h gh d2 ≤
          32 * (4 * C0 * B ^ ((1 : ℝ) / 120)) * (4 * Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B)) *
          (B ^ 2 / (a3 : ℝ) ^ 2) * ((h : ℝ) ^ (-(3 / 2 : ℝ))) := by
        intro h hh gh hgh
        have hh1 : 1 ≤ h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1
        have hgh1 : 1 ≤ gh := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hgh).1 (by omega)
        have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
        have hgh_ge1 : (1 : ℝ) ≤ (gh : ℝ) := by exact_mod_cast hgh1
        dsimp only [f2]
        rw [← Finset.mul_sum]
        have hsq := sum_inv_sqrt_le (2 * (a2 : ℝ) * (a3 : ℝ) * B / ((h : ℝ) * (gh : ℝ)))
        have hsq2 : 2 * Real.sqrt (2 * (a2 : ℝ) * (a3 : ℝ) * B / ((h : ℝ) * (gh : ℝ))) ≤
            4 * Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B) / Real.sqrt (h : ℝ) := by
          have hle_in1 : 2 * (a2 : ℝ) * (a3 : ℝ) * B / ((h : ℝ) * (gh : ℝ)) ≤
              2 * (a2 : ℝ) * (a3 : ℝ) * B / (h : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hhpos (le_mul_of_one_le_right hhpos.le hgh_ge1)
          have hle_in2 : 2 * (a2 : ℝ) * (a3 : ℝ) * B / (h : ℝ) ≤
              4 * ((a2 : ℝ) * (a3 : ℝ) * B) / (h : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith [mul_pos (mul_pos ha2pos ha3pos) hBpos]) hhpos.le
          have hs1 : Real.sqrt (2 * (a2 : ℝ) * (a3 : ℝ) * B / ((h : ℝ) * (gh : ℝ))) ≤
              Real.sqrt (4 * ((a2 : ℝ) * (a3 : ℝ) * B) / (h : ℝ)) :=
            Real.sqrt_le_sqrt (le_trans hle_in1 hle_in2)
          have hs2 : Real.sqrt (4 * ((a2 : ℝ) * (a3 : ℝ) * B) / (h : ℝ)) =
              2 * Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B) / Real.sqrt (h : ℝ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          calc 2 * Real.sqrt (2 * (a2 : ℝ) * (a3 : ℝ) * B / ((h : ℝ) * (gh : ℝ)))
              ≤ 2 * (2 * Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B) / Real.sqrt (h : ℝ)) := by
                rw [← hs2]; linarith
            _ = 4 * Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B) / Real.sqrt (h : ℝ) := by ring
        have hpow_h : (1 / (h : ℝ)) * (1 / Real.sqrt (h : ℝ)) = (h : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, one_div, one_div, ← Real.rpow_neg_one, ← Real.rpow_neg hhpos.le,
            ← Real.rpow_add hhpos]
          norm_num
        calc 32 * (4 * C0 * B ^ ((1 : ℝ) / 120)) * (B ^ 2 / ((h : ℝ) * (a3 : ℝ) ^ 2)) *
              ∑ d2 ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B / ((h : ℝ) * (gh : ℝ)))),
                1 / Real.sqrt (d2 : ℝ)
            ≤ 32 * (4 * C0 * B ^ ((1 : ℝ) / 120)) * (B ^ 2 / ((h : ℝ) * (a3 : ℝ) ^ 2)) *
                (4 * Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B) / Real.sqrt (h : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_trans hsq hsq2) (by positivity)
          _ = 32 * (4 * C0 * B ^ ((1 : ℝ) / 120)) * (4 * Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B)) *
                (B ^ 2 / (a3 : ℝ) ^ 2) * ((1 / (h : ℝ)) * (1 / Real.sqrt (h : ℝ))) := by ring
          _ = 32 * (4 * C0 * B ^ ((1 : ℝ) / 120)) * (4 * Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B)) *
                (B ^ 2 / (a3 : ℝ) ^ 2) * ((h : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [hpow_h]
      have hsum_h : ∑ h ∈ (Finset.Icc 1 D_top).filter (fun _ => True),
          (tau h : ℝ) * (h : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 5 * C0 := by
        rw [Finset.filter_true]
        calc ∑ h ∈ Finset.Icc 1 D_top, (tau h : ℝ) * (h : ℝ) ^ (-(3 / 2 : ℝ))
            ≤ ∑ h ∈ Finset.Icc 1 D_top, C0 * (h : ℝ) ^ (-(299 / 200 : ℝ)) := by
              refine Finset.sum_le_sum fun h hh => ?_
              have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
              have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
              calc (tau h : ℝ) * (h : ℝ) ^ (-(3 / 2 : ℝ))
                  ≤ (C0 * (h : ℝ) ^ ((1 : ℝ) / 200)) * (h : ℝ) ^ (-(3 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_right (hC0 h hh1) (Real.rpow_nonneg hhpos.le _)
                _ = C0 * ((h : ℝ) ^ ((1 : ℝ) / 200) * (h : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
                _ = C0 * (h : ℝ) ^ (-(299 / 200 : ℝ)) := by
                    rw [← Real.rpow_add hhpos]; norm_num
          _ = C0 * ∑ h ∈ Finset.Icc 1 D_top, (h : ℝ) ^ (-(299 / 200 : ℝ)) := by
              rw [← Finset.mul_sum]
          _ ≤ C0 * (1 + (299 / 200 : ℝ) / ((299 / 200 : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left (sum_rpow_neg_le (299 / 200) (by norm_num) D_top) hC0_pos.le
          _ ≤ 5 * C0 := by norm_num; linarith
      calc ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
            ∑ h ∈ d'.divisors, T2 (a2, a3, a4, d', h)
          ≤ ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
            ∑ h ∈ d'.divisors.filter (fun _ => True),
              f2 h (Nat.gcd h (d' / h)) (d2of d' h) := by
            refine Finset.sum_le_sum fun d' hd' => ?_
            rw [Finset.filter_true]
            exact Finset.sum_le_sum fun h hh => hpt d' hd' h hh
        _ ≤ ∑ h ∈ (Finset.Icc 1 D_top).filter (fun _ => True), ∑ gh ∈ h.divisors,
            ∑ d2 ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B / ((h : ℝ) * (gh : ℝ)))),
              f2 h gh d2 := hreparam
        _ ≤ ∑ h ∈ (Finset.Icc 1 D_top).filter (fun _ => True), ∑ _gh ∈ h.divisors,
              (32 * (4 * C0 * B ^ ((1 : ℝ) / 120)) * (4 * Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B)) *
                (B ^ 2 / (a3 : ℝ) ^ 2) * (h : ℝ) ^ (-(3 / 2 : ℝ))) :=
            Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun gh hgh => hsum_d2 h hh gh hgh
        _ = (32 * (4 * C0 * B ^ ((1 : ℝ) / 120)) * (4 * Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B)) *
              (B ^ 2 / (a3 : ℝ) ^ 2)) *
            ∑ h ∈ (Finset.Icc 1 D_top).filter (fun _ => True),
              (tau h : ℝ) * (h : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]; unfold tau; ring
        _ ≤ (32 * (4 * C0 * B ^ ((1 : ℝ) / 120)) * (4 * Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B)) *
              (B ^ 2 / (a3 : ℝ) ^ 2)) * (5 * C0) :=
            mul_le_mul_of_nonneg_left hsum_h (by positivity)
    -- Outer sum over a2, a3, a4 for Boundary Term
    have houter2 : ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3,
        (Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B) * (B ^ 2 / (a3 : ℝ) ^ 2)) ≤
        B ^ ((5 : ℝ) / 2) * (R : ℝ) ^ ((5 : ℝ) / 2) := by
      have ha4s : ∀ a2 ∈ Finset.Icc 1 R, ∀ a3 ∈ Finset.Icc 1 a2,
          ∑ _a4 ∈ Finset.Icc 1 a3, (Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B) * (B ^ 2 / (a3 : ℝ) ^ 2)) ≤
            B ^ ((5 : ℝ) / 2) * Real.sqrt (R : ℝ) := by
        intro a2 ha2 a3 ha3
        rw [Finset.mem_Icc] at ha2 ha3
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        simp only [add_tsub_cancel_right]
        have ha3pos : (0 : ℝ) < (a3 : ℝ) := Nat.cast_pos.mpr (by omega)
        have ha3_ge1 : (1 : ℝ) ≤ Real.sqrt (a3 : ℝ) := by
          have : (1 : ℝ) ≤ (a3 : ℝ) := by exact_mod_cast ha3.1
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (a3 : ℝ) := Real.sqrt_le_sqrt this
        have ha2R : Real.sqrt (a2 : ℝ) ≤ Real.sqrt (R : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast ha2.2)
        have hsqrt_prod : Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B) =
            Real.sqrt (a2 : ℝ) * Real.sqrt (a3 : ℝ) * Real.sqrt B := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        have hB52 : Real.sqrt B * B ^ 2 = B ^ ((5 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast B 2, ← Real.rpow_add hBpos]
          norm_num
        have hsqa3 : Real.sqrt (a3 : ℝ) * Real.sqrt (a3 : ℝ) = (a3 : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        have hsimp : (a3 : ℝ) * (Real.sqrt (a2 : ℝ) * Real.sqrt (a3 : ℝ) * Real.sqrt B *
            (B ^ 2 / (a3 : ℝ) ^ 2)) =
            B ^ ((5 : ℝ) / 2) * (Real.sqrt (a2 : ℝ) / Real.sqrt (a3 : ℝ)) := by
          rw [← hB52, show (a3 : ℝ) ^ 2 = (a3 : ℝ) * (Real.sqrt (a3 : ℝ) * Real.sqrt (a3 : ℝ)) by
            rw [hsqa3]; ring]
          have hsqne : Real.sqrt (a3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha3pos).ne'
          field_simp [ha3pos.ne', hsqne]
        rw [hsqrt_prod, hsimp]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc Real.sqrt (a2 : ℝ) / Real.sqrt (a3 : ℝ)
            ≤ Real.sqrt (a2 : ℝ) / 1 :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) ha3_ge1
          _ = Real.sqrt (a2 : ℝ) := div_one _
          _ ≤ Real.sqrt (R : ℝ) := ha2R
      calc ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3,
              (Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B) * (B ^ 2 / (a3 : ℝ) ^ 2))
          ≤ ∑ a2 ∈ Finset.Icc 1 R, ∑ _a3 ∈ Finset.Icc 1 a2, (B ^ ((5 : ℝ) / 2) * Real.sqrt (R : ℝ)) :=
            Finset.sum_le_sum fun a2 ha2 => Finset.sum_le_sum fun a3 ha3 => ha4s a2 ha2 a3 ha3
        _ ≤ ∑ _a2 ∈ Finset.Icc 1 R, ((R : ℝ) * (B ^ ((5 : ℝ) / 2) * Real.sqrt (R : ℝ))) := by
            refine Finset.sum_le_sum fun a2 ha2 => ?_
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp only [add_tsub_cancel_right]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp ha2).2) (by positivity)
        _ = (R : ℝ) * ((R : ℝ) * (B ^ ((5 : ℝ) / 2) * Real.sqrt (R : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
        _ = B ^ ((5 : ℝ) / 2) * (R : ℝ) ^ ((5 : ℝ) / 2) := by
            have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
            have hR52 : (R : ℝ) * ((R : ℝ) * Real.sqrt (R : ℝ)) = (R : ℝ) ^ ((5 : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow]
              calc (R : ℝ) * ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 2))
                  = (R : ℝ) ^ (1 : ℝ) * ((R : ℝ) ^ (1 : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 2)) := by
                    rw [Real.rpow_one]
                _ = (R : ℝ) ^ (1 : ℝ) * (R : ℝ) ^ ((1 : ℝ) + 1 / 2) := by rw [← Real.rpow_add hRpos]
                _ = (R : ℝ) ^ ((1 : ℝ) + (1 + 1 / 2)) := by rw [← Real.rpow_add hRpos]
                _ = (R : ℝ) ^ ((5 : ℝ) / 2) := by norm_num
            rw [← hR52]; ring
    have hR52_le : (R : ℝ) ^ ((5 : ℝ) / 2) ≤ 16 * B ^ ((5 : ℝ) / 6) := by
      have h1 : (R : ℝ) ^ ((5 : ℝ) / 2) ≤ (2 * B ^ ((1 : ℝ) / 3)) ^ ((5 : ℝ) / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg R) hR_le2 (by norm_num)
      have h2 : (2 * B ^ ((1 : ℝ) / 3)) ^ ((5 : ℝ) / 2) =
          (2 : ℝ) ^ ((5 : ℝ) / 2) * B ^ ((5 : ℝ) / 6) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hBpos.le]
        norm_num
      have h3 : (2 : ℝ) ^ ((5 : ℝ) / 2) ≤ 16 := by
        calc (2 : ℝ) ^ ((5 : ℝ) / 2) ≤ (2 : ℝ) ^ (4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 16 := by norm_num
      calc (R : ℝ) ^ ((5 : ℝ) / 2)
          ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) * B ^ ((5 : ℝ) / 6) := by rwa [← h2]
        _ ≤ 16 * B ^ ((5 : ℝ) / 6) := mul_le_mul_of_nonneg_right h3 (by positivity)
    have hBexp2 : B ^ ((1 : ℝ) / 120) * B ^ ((5 : ℝ) / 2) * B ^ ((5 : ℝ) / 6) ≤
        B ^ ((3997 : ℝ) / 1000) := by
      have h1 : B ^ ((1 : ℝ) / 120) * B ^ ((5 : ℝ) / 2) * B ^ ((5 : ℝ) / 6) =
          B ^ ((401 : ℝ) / 120) := by
        rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
    calc ∑ x ∈ idxAll, T2 x
        ≤ ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
            (32 * (4 * C0 * B ^ ((1 : ℝ) / 120)) * (4 * Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B)) *
              (B ^ 2 / (a3 : ℝ) ^ 2) * (5 * C0)) := by
          refine le_trans hstep ?_
          exact Finset.sum_le_sum fun a2 ha2 => Finset.sum_le_sum fun a3 ha3 =>
            Finset.sum_le_sum fun a4 ha4 => hinner a2 ha2 a3 ha3 a4 ha4
      _ = (32 * 4 * 4 * C0 ^ 2 * 5 * B ^ ((1 : ℝ) / 120)) *
            ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3,
              (Real.sqrt ((a2 : ℝ) * (a3 : ℝ) * B) * (B ^ 2 / (a3 : ℝ) ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a3 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a4 _ => ?_; ring
      _ ≤ (32 * 4 * 4 * C0 ^ 2 * 5 * B ^ ((1 : ℝ) / 120)) *
            (B ^ ((5 : ℝ) / 2) * (R : ℝ) ^ ((5 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left houter2 (by positivity)
      _ ≤ (32 * 4 * 4 * C0 ^ 2 * 5 * B ^ ((1 : ℝ) / 120)) *
            (B ^ ((5 : ℝ) / 2) * (16 * B ^ ((5 : ℝ) / 6))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR52_le (by positivity)) (by positivity)
      _ = C_t2 * (B ^ ((1 : ℝ) / 120) * B ^ ((5 : ℝ) / 2) * B ^ ((5 : ℝ) / 6)) := by
          dsimp only [C_t2]; ring
      _ ≤ C_t2 * B ^ ((3997 : ℝ) / 1000) := mul_le_mul_of_nonneg_left hBexp2 (by positivity)
  -- Shared bound on ∑_{d2 ≤ D_top} tau(d2)/d2
  have htau_div : ∑ d2 ∈ Finset.Icc 1 D_top, (tau d2 : ℝ) / (d2 : ℝ) ≤
      (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2 :=
    (harmonic_and_power_sum_bounds.2.2.2 (4 * B ^ ((5 : ℝ) / 3)) hDtop_ge1).2
  -- Bound 3a: Main term T3 over idx3a (large r2*r3*r4, so a2 > B^(1/300))
  have hBound_T3a : ∑ x ∈ idx3a, T3 x ≤ C_t3a * B ^ ((3997 : ℝ) / 1000) := by
    have hstep : ∑ x ∈ idx3a, T3 x ≤
        ∑ a2 ∈ (Finset.Icc 1 R).filter (fun a2 : ℕ => B ^ ((1 : ℝ) / 300) < (a2 : ℝ)),
        ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
        ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
        ∑ h ∈ d'.divisors, T3 (a2, a3, a4, d', h) := by
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT3_nn) (Finset.sum_le_sum fun a2 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT3_nn) (Finset.sum_le_sum fun a3 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT3_nn) (Finset.sum_le_sum fun a4 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT3_nn) (Finset.sum_le_sum fun d' _ => ?_)
      exact sum_image_le_sum _ _ _ hT3_nn
    have hsum_h3a : ∑ h ∈ Finset.Icc 1 D_top, (tau h : ℝ) / (h : ℝ) ^ 2 ≤ 4 * C0 := by
      calc ∑ h ∈ Finset.Icc 1 D_top, (tau h : ℝ) / (h : ℝ) ^ 2
          ≤ ∑ h ∈ Finset.Icc 1 D_top, C0 * (h : ℝ) ^ (-(399 / 200 : ℝ)) := by
            refine Finset.sum_le_sum fun h hh => ?_
            have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
            have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
            calc (tau h : ℝ) / (h : ℝ) ^ 2
                ≤ (C0 * (h : ℝ) ^ ((1 : ℝ) / 200)) / (h : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_right (hC0 h hh1) (by positivity)
              _ = C0 * ((h : ℝ) ^ ((1 : ℝ) / 200) * (h : ℝ) ^ (-(2 : ℝ))) := by
                  rw [div_eq_mul_inv, Real.rpow_neg hhpos.le, Real.rpow_two]; ring
              _ = C0 * (h : ℝ) ^ (-(399 / 200 : ℝ)) := by
                  rw [← Real.rpow_add hhpos]; norm_num
        _ = C0 * ∑ h ∈ Finset.Icc 1 D_top, (h : ℝ) ^ (-(399 / 200 : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ C0 * (1 + (399 / 200 : ℝ) / ((399 / 200 : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_le (399 / 200) (by norm_num) D_top) hC0_pos.le
        _ ≤ 4 * C0 := by norm_num; linarith
    have hinner3a : ∀ a2 ∈ (Finset.Icc 1 R).filter (fun a2 : ℕ => B ^ ((1 : ℝ) / 300) < (a2 : ℝ)),
        ∀ a3 ∈ Finset.Icc 1 a2, ∀ a4 ∈ Finset.Icc 1 a3,
        ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
        ∑ h ∈ d'.divisors, T3 (a2, a3, a4, d', h) ≤
          400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) * (4 * C0) *
          (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2 := by
      intro a2 ha2 a3 ha3 a4 _
      have ha2' := Finset.mem_Icc.mp (Finset.mem_filter.mp ha2).1
      rw [Finset.mem_Icc] at ha3
      have hDmax_le : Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B) ≤ D_top :=
        Nat.floor_mono (two_mul_r2_r3_B_le B hB ha2'.2 (le_trans ha3.2 ha2'.2))
      let f3 : ℕ → ℕ → ℕ → ℝ := fun h _gh d2 =>
        400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) * (1 / (h : ℝ) ^ 2) *
          ((tau d2 : ℝ) / (d2 : ℝ))
      have hpt : ∀ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
          ∀ h ∈ d'.divisors, T3 (a2, a3, a4, d', h) ≤ f3 h (Nat.gcd h (d' / h)) (d2of d' h) := by
        intro d' _ h _
        have hU2 : U2of (a2, a3, a4, d', h) ≤ B ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        have hU3 : U3of (a2, a3, a4, d', h) ≤ B ^ 2 / ((h : ℝ) * (a3 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        have hUprod : U2of (a2, a3, a4, d', h) * U3of (a2, a3, a4, d', h) ≤
            B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2) * (1 / (h : ℝ) ^ 2) := by
          calc U2of (a2, a3, a4, d', h) * U3of (a2, a3, a4, d', h)
              ≤ (B ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2)) * (B ^ 2 / ((h : ℝ) * (a3 : ℝ) ^ 2)) :=
                mul_le_mul hU2 hU3 (hU_nn _).2 (by positivity)
            _ = B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2) * (1 / (h : ℝ) ^ 2) := by ring
        dsimp only [T3, f3]
        have h1 : 400 * (tau (d2of d' h) : ℝ) * U2of (a2, a3, a4, d', h) *
            U3of (a2, a3, a4, d', h) / (d2of d' h : ℝ) =
            400 * (U2of (a2, a3, a4, d', h) * U3of (a2, a3, a4, d', h)) *
              ((tau (d2of d' h) : ℝ) / (d2of d' h : ℝ)) := by ring
        rw [h1]
        have h2 : 400 * (U2of (a2, a3, a4, d', h) * U3of (a2, a3, a4, d', h)) ≤
            400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2) * (1 / (h : ℝ) ^ 2)) := by linarith
        calc 400 * (U2of (a2, a3, a4, d', h) * U3of (a2, a3, a4, d', h)) *
              ((tau (d2of d' h) : ℝ) / (d2of d' h : ℝ))
            ≤ 400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2) * (1 / (h : ℝ) ^ 2)) *
              ((tau (d2of d' h) : ℝ) / (d2of d' h : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) * (1 / (h : ℝ) ^ 2) *
              ((tau (d2of d' h) : ℝ) / (d2of d' h : ℝ)) := by ring
      have hreparam := sum_d'_h_le_sum_h_gh_d2
        (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)) D_top hDmax_le
        (fun _ => True) (fun _ _ => D_top)
        (fun h gh d2 hh1 hgh1 _ hprod => by
          have : d2 ≤ h * gh * d2 := by
            calc d2 = 1 * 1 * d2 := by ring
              _ ≤ h * gh * d2 := Nat.mul_le_mul_right d2 (Nat.mul_le_mul hh1 hgh1)
          exact le_trans this (le_trans hprod hDmax_le))
        f3 (fun h gh d2 => by dsimp only [f3]; positivity)
      have htriple : ∑ h ∈ Finset.Icc 1 D_top, ∑ gh ∈ h.divisors, ∑ d2 ∈ Finset.Icc 1 D_top,
          f3 h gh d2 =
          400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) *
          ((∑ h ∈ Finset.Icc 1 D_top, (tau h : ℝ) / (h : ℝ) ^ 2) *
            (∑ d2 ∈ Finset.Icc 1 D_top, (tau d2 : ℝ) / (d2 : ℝ))) := by
        have h1 : ∀ h, ∑ gh ∈ h.divisors, ∑ d2 ∈ Finset.Icc 1 D_top, f3 h gh d2 =
            400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) * ((tau h : ℝ) / (h : ℝ) ^ 2) *
              (∑ d2 ∈ Finset.Icc 1 D_top, (tau d2 : ℝ) / (d2 : ℝ)) := by
          intro h
          dsimp only [f3]
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          unfold tau; ring
        simp_rw [h1]
        rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      calc ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
            ∑ h ∈ d'.divisors, T3 (a2, a3, a4, d', h)
          ≤ ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
            ∑ h ∈ d'.divisors.filter (fun _ => True),
              f3 h (Nat.gcd h (d' / h)) (d2of d' h) := by
            refine Finset.sum_le_sum fun d' hd' => ?_
            rw [Finset.filter_true]
            exact Finset.sum_le_sum fun h hh => hpt d' hd' h hh
        _ ≤ ∑ h ∈ (Finset.Icc 1 D_top).filter (fun _ => True), ∑ gh ∈ h.divisors,
            ∑ d2 ∈ Finset.Icc 1 D_top, f3 h gh d2 := hreparam
        _ = 400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) *
            ((∑ h ∈ Finset.Icc 1 D_top, (tau h : ℝ) / (h : ℝ) ^ 2) *
              (∑ d2 ∈ Finset.Icc 1 D_top, (tau d2 : ℝ) / (d2 : ℝ))) := by
            rw [Finset.filter_true]; exact htriple
        _ ≤ 400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) *
            ((4 * C0) * (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hsum_h3a htau_div
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) * (4 * C0) *
            (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2 := by ring
    -- Outer sum over a2 > B^(1/300), a3 ≤ a2, a4 ≤ a3
    have houter3a :
        ∑ a2 ∈ (Finset.Icc 1 R).filter (fun a2 : ℕ => B ^ ((1 : ℝ) / 300) < (a2 : ℝ)),
        ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3,
          (1 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) ≤
        (1 + Real.log (2 * B)) * (2 * B ^ (-(1 / 300 : ℝ))) := by
      have ha3_bound : ∀ a2 ∈ (Finset.Icc 1 R).filter (fun a2 : ℕ => B ^ ((1 : ℝ) / 300) < (a2 : ℝ)),
          ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3, (1 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) ≤
            (1 + Real.log (2 * B)) * (a2 : ℝ) ^ (-(2 : ℝ)) := by
        intro a2 ha2
        have ha2' := Finset.mem_Icc.mp (Finset.mem_filter.mp ha2).1
        have ha2pos : (0 : ℝ) < (a2 : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep1 : ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3,
            (1 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) =
            (1 / (a2 : ℝ) ^ 2) * ∑ a3 ∈ Finset.Icc 1 a2, (1 : ℝ) / (a3 : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a3 ha3 => ?_
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp only [add_tsub_cancel_right]
          have ha3pos : (0 : ℝ) < (a3 : ℝ) := by
            have := (Finset.mem_Icc.mp ha3).1; positivity
          field_simp [ha2pos.ne', ha3pos.ne']
        rw [hstep1]
        have hharm : ∑ a3 ∈ Finset.Icc 1 a2, (1 : ℝ) / (a3 : ℝ) ≤ 1 + Real.log (2 * B) := by
          calc ∑ a3 ∈ Finset.Icc 1 a2, (1 : ℝ) / (a3 : ℝ)
              ≤ 1 + Real.log (a2 : ℝ) := sum_inv_le a2 ha2'.1
            _ ≤ 1 + Real.log (2 * B) := by
                have ha2le : (a2 : ℝ) ≤ 2 * B := by
                  calc (a2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast ha2'.2
                    _ ≤ (2 * B) ^ ((1 : ℝ) / 3) := hR_le
                    _ ≤ (2 * B) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                    _ = 2 * B := Real.rpow_one _
                linarith [Real.log_le_log ha2pos ha2le]
        have hrp : 1 / (a2 : ℝ) ^ 2 = (a2 : ℝ) ^ (-(2 : ℝ)) := by
          rw [one_div, Real.rpow_neg ha2pos.le, Real.rpow_two]
        rw [hrp]
        have : 0 ≤ (a2 : ℝ) ^ (-(2 : ℝ)) := by positivity
        nlinarith
      have htail : ∑ a2 ∈ (Finset.Icc 1 R).filter (fun a2 : ℕ => B ^ ((1 : ℝ) / 300) < (a2 : ℝ)),
          (a2 : ℝ) ^ (-(2 : ℝ)) ≤ 2 * B ^ (-(1 / 300 : ℝ)) := by
        have h := sum_rpow_neg_gt_le 2 (B ^ ((1 : ℝ) / 300)) (by norm_num)
          (Real.one_le_rpow hB (by norm_num)) R
        have heq : ((2 : ℝ) / (2 - 1)) * (B ^ ((1 : ℝ) / 300)) ^ (1 - (2 : ℝ)) =
            2 * B ^ (-(1 / 300 : ℝ)) := by
          rw [← Real.rpow_mul hBpos.le]; norm_num
        linarith
      calc ∑ a2 ∈ (Finset.Icc 1 R).filter (fun a2 : ℕ => B ^ ((1 : ℝ) / 300) < (a2 : ℝ)),
            ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3, (1 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2))
          ≤ ∑ a2 ∈ (Finset.Icc 1 R).filter (fun a2 : ℕ => B ^ ((1 : ℝ) / 300) < (a2 : ℝ)),
              ((1 + Real.log (2 * B)) * (a2 : ℝ) ^ (-(2 : ℝ))) :=
            Finset.sum_le_sum ha3_bound
        _ = (1 + Real.log (2 * B)) *
            ∑ a2 ∈ (Finset.Icc 1 R).filter (fun a2 : ℕ => B ^ ((1 : ℝ) / 300) < (a2 : ℝ)),
              (a2 : ℝ) ^ (-(2 : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ (1 + Real.log (2 * B)) * (2 * B ^ (-(1 / 300 : ℝ))) :=
            mul_le_mul_of_nonneg_left htail (by linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * B)])
    have hBexp3a : B ^ 4 * B ^ (-(1 / 300 : ℝ)) * B ^ ((1 : ℝ) / 3000) =
        B ^ ((3997 : ℝ) / 1000) := by
      rw [← Real.rpow_natCast B 4, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
      norm_num
    calc ∑ x ∈ idx3a, T3 x
        ≤ ∑ a2 ∈ (Finset.Icc 1 R).filter (fun a2 : ℕ => B ^ ((1 : ℝ) / 300) < (a2 : ℝ)),
            ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
              (400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) * (4 * C0) *
                (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2) := by
          refine le_trans hstep ?_
          exact Finset.sum_le_sum fun a2 ha2 => Finset.sum_le_sum fun a3 ha3 =>
            Finset.sum_le_sum fun a4 ha4 => hinner3a a2 ha2 a3 ha3 a4 ha4
      _ = (400 * B ^ 4 * (4 * C0) * (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2) *
            ∑ a2 ∈ (Finset.Icc 1 R).filter (fun a2 : ℕ => B ^ ((1 : ℝ) / 300) < (a2 : ℝ)),
            ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3,
              (1 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a3 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a4 _ => ?_; ring
      _ ≤ (400 * B ^ 4 * (4 * C0) * (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2) *
            ((1 + Real.log (2 * B)) * (2 * B ^ (-(1 / 300 : ℝ)))) :=
          mul_le_mul_of_nonneg_left houter3a (by positivity)
      _ = (400 * 4 * C0 * 2) * (B ^ 4 * B ^ (-(1 / 300 : ℝ))) *
            ((1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2 * (1 + Real.log (2 * B))) := by ring
      _ ≤ (400 * 4 * C0 * 2) * (B ^ 4 * B ^ (-(1 / 300 : ℝ))) *
            ((20000 : ℝ) ^ 3 * B ^ ((1 : ℝ) / 3000)) :=
          mul_le_mul_of_nonneg_left (log_cube_bound B hB) (by positivity)
      _ = C_t3a * (B ^ 4 * B ^ (-(1 / 300 : ℝ)) * B ^ ((1 : ℝ) / 3000)) := by
          dsimp only [C_t3a]; ring
      _ = C_t3a * B ^ ((3997 : ℝ) / 1000) := by rw [hBexp3a]
  -- Bound 3b: Main term T3 over idx3b (large h > B^(1/100))
  have hBound_T3b : ∑ x ∈ idx3b, T3 x ≤ C_t3b * B ^ ((3997 : ℝ) / 1000) := by
    have hstep : ∑ x ∈ idx3b, T3 x ≤
        ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
        ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
        ∑ h ∈ d'.divisors.filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)),
          T3 (a2, a3, a4, d', h) := by
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT3_nn) (Finset.sum_le_sum fun a2 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT3_nn) (Finset.sum_le_sum fun a3 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT3_nn) (Finset.sum_le_sum fun a4 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT3_nn) (Finset.sum_le_sum fun d' _ => ?_)
      exact sum_image_le_sum _ _ _ hT3_nn
    have hsum_h3b : ∑ h ∈ (Finset.Icc 1 D_top).filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)),
        (tau h : ℝ) / (h : ℝ) ^ 2 ≤ 3 * C0 * B ^ (-(199 / 20000 : ℝ)) := by
      calc ∑ h ∈ (Finset.Icc 1 D_top).filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)),
            (tau h : ℝ) / (h : ℝ) ^ 2
          ≤ ∑ h ∈ (Finset.Icc 1 D_top).filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)),
              C0 * (h : ℝ) ^ (-(399 / 200 : ℝ)) := by
            refine Finset.sum_le_sum fun h hh => ?_
            have hh1 : 1 ≤ h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1
            have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
            calc (tau h : ℝ) / (h : ℝ) ^ 2
                ≤ (C0 * (h : ℝ) ^ ((1 : ℝ) / 200)) / (h : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_right (hC0 h hh1) (by positivity)
              _ = C0 * ((h : ℝ) ^ ((1 : ℝ) / 200) * (h : ℝ) ^ (-(2 : ℝ))) := by
                  rw [div_eq_mul_inv, Real.rpow_neg hhpos.le, Real.rpow_two]; ring
              _ = C0 * (h : ℝ) ^ (-(399 / 200 : ℝ)) := by
                  rw [← Real.rpow_add hhpos]; norm_num
        _ = C0 * ∑ h ∈ (Finset.Icc 1 D_top).filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)),
              (h : ℝ) ^ (-(399 / 200 : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ C0 * (((399 / 200 : ℝ) / ((399 / 200 : ℝ) - 1)) *
              (B ^ ((1 : ℝ) / 100)) ^ (1 - (399 / 200 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (sum_rpow_neg_gt_le (399 / 200) (B ^ ((1 : ℝ) / 100)) (by norm_num)
                (Real.one_le_rpow hB (by norm_num)) D_top) hC0_pos.le
        _ = C0 * ((399 / 199 : ℝ) * B ^ (-(199 / 20000 : ℝ))) := by
            rw [← Real.rpow_mul hBpos.le]; norm_num
        _ ≤ 3 * C0 * B ^ (-(199 / 20000 : ℝ)) := by
            have : 0 ≤ C0 * B ^ (-(199 / 20000 : ℝ)) := by positivity
            nlinarith
    have hinner3b : ∀ a2 ∈ Finset.Icc 1 R, ∀ a3 ∈ Finset.Icc 1 a2, ∀ a4 ∈ Finset.Icc 1 a3,
        ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
        ∑ h ∈ d'.divisors.filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)),
          T3 (a2, a3, a4, d', h) ≤
          400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) * (3 * C0 * B ^ (-(199 / 20000 : ℝ))) *
          (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2 := by
      intro a2 ha2 a3 ha3 a4 _
      rw [Finset.mem_Icc] at ha2 ha3
      have hDmax_le : Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B) ≤ D_top :=
        Nat.floor_mono (two_mul_r2_r3_B_le B hB ha2.2 (le_trans ha3.2 ha2.2))
      let f3 : ℕ → ℕ → ℕ → ℝ := fun h _gh d2 =>
        400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) * (1 / (h : ℝ) ^ 2) *
          ((tau d2 : ℝ) / (d2 : ℝ))
      have hpt : ∀ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
          ∀ h ∈ d'.divisors.filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)),
          T3 (a2, a3, a4, d', h) ≤ f3 h (Nat.gcd h (d' / h)) (d2of d' h) := by
        intro d' _ h _
        have hU2 : U2of (a2, a3, a4, d', h) ≤ B ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        have hU3 : U3of (a2, a3, a4, d', h) ≤ B ^ 2 / ((h : ℝ) * (a3 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        have hUprod : U2of (a2, a3, a4, d', h) * U3of (a2, a3, a4, d', h) ≤
            B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2) * (1 / (h : ℝ) ^ 2) := by
          calc U2of (a2, a3, a4, d', h) * U3of (a2, a3, a4, d', h)
              ≤ (B ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2)) * (B ^ 2 / ((h : ℝ) * (a3 : ℝ) ^ 2)) :=
                mul_le_mul hU2 hU3 (hU_nn _).2 (by positivity)
            _ = B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2) * (1 / (h : ℝ) ^ 2) := by ring
        dsimp only [T3, f3]
        have h1 : 400 * (tau (d2of d' h) : ℝ) * U2of (a2, a3, a4, d', h) *
            U3of (a2, a3, a4, d', h) / (d2of d' h : ℝ) =
            400 * (U2of (a2, a3, a4, d', h) * U3of (a2, a3, a4, d', h)) *
              ((tau (d2of d' h) : ℝ) / (d2of d' h : ℝ)) := by ring
        rw [h1]
        have h2 : 400 * (U2of (a2, a3, a4, d', h) * U3of (a2, a3, a4, d', h)) ≤
            400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2) * (1 / (h : ℝ) ^ 2)) := by linarith
        calc 400 * (U2of (a2, a3, a4, d', h) * U3of (a2, a3, a4, d', h)) *
              ((tau (d2of d' h) : ℝ) / (d2of d' h : ℝ))
            ≤ 400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2) * (1 / (h : ℝ) ^ 2)) *
              ((tau (d2of d' h) : ℝ) / (d2of d' h : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) * (1 / (h : ℝ) ^ 2) *
              ((tau (d2of d' h) : ℝ) / (d2of d' h : ℝ)) := by ring
      have hreparam := sum_d'_h_le_sum_h_gh_d2
        (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)) D_top hDmax_le
        (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)) (fun _ _ => D_top)
        (fun h gh d2 hh1 hgh1 _ hprod => by
          have : d2 ≤ h * gh * d2 := by
            calc d2 = 1 * 1 * d2 := by ring
              _ ≤ h * gh * d2 := Nat.mul_le_mul_right d2 (Nat.mul_le_mul hh1 hgh1)
          exact le_trans this (le_trans hprod hDmax_le))
        f3 (fun h gh d2 => by dsimp only [f3]; positivity)
      have htriple :
          ∑ h ∈ (Finset.Icc 1 D_top).filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)),
          ∑ gh ∈ h.divisors, ∑ d2 ∈ Finset.Icc 1 D_top, f3 h gh d2 =
          400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) *
          ((∑ h ∈ (Finset.Icc 1 D_top).filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)),
              (tau h : ℝ) / (h : ℝ) ^ 2) *
            (∑ d2 ∈ Finset.Icc 1 D_top, (tau d2 : ℝ) / (d2 : ℝ))) := by
        have h1 : ∀ h, ∑ gh ∈ h.divisors, ∑ d2 ∈ Finset.Icc 1 D_top, f3 h gh d2 =
            400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) * ((tau h : ℝ) / (h : ℝ) ^ 2) *
              (∑ d2 ∈ Finset.Icc 1 D_top, (tau d2 : ℝ) / (d2 : ℝ)) := by
          intro h
          dsimp only [f3]
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          unfold tau; ring
        simp_rw [h1]
        rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      calc ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
            ∑ h ∈ d'.divisors.filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)),
              T3 (a2, a3, a4, d', h)
          ≤ ∑ d' ∈ Finset.Icc 1 (Nat.floor (2 * (a2 : ℝ) * (a3 : ℝ) * B)),
            ∑ h ∈ d'.divisors.filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)),
              f3 h (Nat.gcd h (d' / h)) (d2of d' h) :=
            Finset.sum_le_sum fun d' hd' => Finset.sum_le_sum fun h hh => hpt d' hd' h hh
        _ ≤ ∑ h ∈ (Finset.Icc 1 D_top).filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)),
            ∑ gh ∈ h.divisors, ∑ d2 ∈ Finset.Icc 1 D_top, f3 h gh d2 := hreparam
        _ = 400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) *
            ((∑ h ∈ (Finset.Icc 1 D_top).filter (fun h : ℕ => B ^ ((1 : ℝ) / 100) < (h : ℝ)),
                (tau h : ℝ) / (h : ℝ) ^ 2) *
              (∑ d2 ∈ Finset.Icc 1 D_top, (tau d2 : ℝ) / (d2 : ℝ))) := htriple
        _ ≤ 400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) *
            ((3 * C0 * B ^ (-(199 / 20000 : ℝ))) *
              (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hsum_h3b htau_div
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) * (3 * C0 * B ^ (-(199 / 20000 : ℝ))) *
            (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2 := by ring
    have houter3b :
        ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3,
          (1 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) ≤
        (1 + Real.log (2 * B)) * 3 := by
      have ha3_bound : ∀ a2 ∈ Finset.Icc 1 R,
          ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3, (1 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) ≤
            (1 + Real.log (2 * B)) * (a2 : ℝ) ^ (-(2 : ℝ)) := by
        intro a2 ha2
        rw [Finset.mem_Icc] at ha2
        have ha2pos : (0 : ℝ) < (a2 : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep1 : ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3,
            (1 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) =
            (1 / (a2 : ℝ) ^ 2) * ∑ a3 ∈ Finset.Icc 1 a2, (1 : ℝ) / (a3 : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a3 ha3 => ?_
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp only [add_tsub_cancel_right]
          have ha3pos : (0 : ℝ) < (a3 : ℝ) := by
            have := (Finset.mem_Icc.mp ha3).1; positivity
          field_simp [ha2pos.ne', ha3pos.ne']
        rw [hstep1]
        have hharm : ∑ a3 ∈ Finset.Icc 1 a2, (1 : ℝ) / (a3 : ℝ) ≤ 1 + Real.log (2 * B) := by
          calc ∑ a3 ∈ Finset.Icc 1 a2, (1 : ℝ) / (a3 : ℝ)
              ≤ 1 + Real.log (a2 : ℝ) := sum_inv_le a2 ha2.1
            _ ≤ 1 + Real.log (2 * B) := by
                have ha2le : (a2 : ℝ) ≤ 2 * B := by
                  calc (a2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast ha2.2
                    _ ≤ (2 * B) ^ ((1 : ℝ) / 3) := hR_le
                    _ ≤ (2 * B) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                    _ = 2 * B := Real.rpow_one _
                linarith [Real.log_le_log ha2pos ha2le]
        have hrp : 1 / (a2 : ℝ) ^ 2 = (a2 : ℝ) ^ (-(2 : ℝ)) := by
          rw [one_div, Real.rpow_neg ha2pos.le, Real.rpow_two]
        rw [hrp]
        have : 0 ≤ (a2 : ℝ) ^ (-(2 : ℝ)) := by positivity
        nlinarith
      calc ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3,
              (1 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2))
          ≤ ∑ a2 ∈ Finset.Icc 1 R, ((1 + Real.log (2 * B)) * (a2 : ℝ) ^ (-(2 : ℝ))) :=
            Finset.sum_le_sum ha3_bound
        _ = (1 + Real.log (2 * B)) * ∑ a2 ∈ Finset.Icc 1 R, (a2 : ℝ) ^ (-(2 : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 + Real.log (2 * B)) * (1 + (2 : ℝ) / (2 - 1)) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_le 2 (by norm_num) R)
              (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * B)])
        _ = (1 + Real.log (2 * B)) * 3 := by norm_num
    have hBexp3b : B ^ 4 * B ^ (-(199 / 20000 : ℝ)) * B ^ ((1 : ℝ) / 3000) ≤
        B ^ ((3997 : ℝ) / 1000) := by
      have h1 : B ^ 4 * B ^ (-(199 / 20000 : ℝ)) * B ^ ((1 : ℝ) / 3000) =
          B ^ ((239423 : ℝ) / 60000) := by
        rw [← Real.rpow_natCast B 4, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
        norm_num
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
    calc ∑ x ∈ idx3b, T3 x
        ≤ ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
            (400 * (B ^ 4 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) * (3 * C0 * B ^ (-(199 / 20000 : ℝ))) *
              (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2) := by
          refine le_trans hstep ?_
          exact Finset.sum_le_sum fun a2 ha2 => Finset.sum_le_sum fun a3 ha3 =>
            Finset.sum_le_sum fun a4 ha4 => hinner3b a2 ha2 a3 ha3 a4 ha4
      _ = (400 * B ^ 4 * (3 * C0 * B ^ (-(199 / 20000 : ℝ))) *
            (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2) *
            ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ _a4 ∈ Finset.Icc 1 a3,
              (1 / ((a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a3 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a4 _ => ?_; ring
      _ ≤ (400 * B ^ 4 * (3 * C0 * B ^ (-(199 / 20000 : ℝ))) *
            (1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2) * ((1 + Real.log (2 * B)) * 3) :=
          mul_le_mul_of_nonneg_left houter3b (by positivity)
      _ = (400 * 3 * C0 * 3) * (B ^ 4 * B ^ (-(199 / 20000 : ℝ))) *
            ((1 + Real.log (4 * B ^ ((5 : ℝ) / 3))) ^ 2 * (1 + Real.log (2 * B))) := by ring
      _ ≤ (400 * 3 * C0 * 3) * (B ^ 4 * B ^ (-(199 / 20000 : ℝ))) *
            ((20000 : ℝ) ^ 3 * B ^ ((1 : ℝ) / 3000)) :=
          mul_le_mul_of_nonneg_left (log_cube_bound B hB) (by positivity)
      _ = C_t3b * (B ^ 4 * B ^ (-(199 / 20000 : ℝ)) * B ^ ((1 : ℝ) / 3000)) := by
          dsimp only [C_t3b]; ring
      _ ≤ C_t3b * B ^ ((3997 : ℝ) / 1000) := mul_le_mul_of_nonneg_left hBexp3b (by positivity)
  -- Bound 3c: Main term T3 over idx3c (small d' ≤ B^(98/100))
  have hBound_T3c : ∑ x ∈ idx3c, T3 x ≤ C_t3c * B ^ ((3997 : ℝ) / 1000) := by
    have hstep : ∑ x ∈ idx3c, T3 x ≤
        ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
        ∑ d' ∈ Finset.Icc 1 (Nat.floor (B ^ ((98 : ℝ) / 100))),
        ∑ h ∈ d'.divisors, T3 (a2, a3, a4, d', h) := by
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT3_nn) (Finset.sum_le_sum fun a2 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT3_nn) (Finset.sum_le_sum fun a3 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT3_nn) (Finset.sum_le_sum fun a4 _ => ?_)
      refine le_trans (sum_biUnion_le_sum_sum _ _ _ hT3_nn) (Finset.sum_le_sum fun d' _ => ?_)
      exact sum_image_le_sum _ _ _ hT3_nn
    have hinner3c : ∀ a2 ∈ Finset.Icc 1 R, ∀ a3 ∈ Finset.Icc 1 a2, ∀ a4 ∈ Finset.Icc 1 a3,
        ∑ d' ∈ Finset.Icc 1 (Nat.floor (B ^ ((98 : ℝ) / 100))),
        ∑ h ∈ d'.divisors, T3 (a2, a3, a4, d', h) ≤
          400 * C0 ^ 2 * B ^ ((393 : ℝ) / 100) *
          ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ))) := by
      intro a2 ha2 a3 ha3 a4 ha4
      rw [Finset.mem_Icc] at ha2 ha3 ha4
      have ha2pos : (0 : ℝ) < (a2 : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha3pos : (0 : ℝ) < (a3 : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha4pos : (0 : ℝ) < (a4 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hterm_d' : ∀ d' ∈ Finset.Icc 1 (Nat.floor (B ^ ((98 : ℝ) / 100))),
          ∑ h ∈ d'.divisors, T3 (a2, a3, a4, d', h) ≤
            400 * C0 ^ 2 * B ^ ((295 : ℝ) / 100) *
            ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ))) := by
        intro d' hd'
        rw [Finset.mem_Icc] at hd'
        have hd'_le : (d' : ℝ) ≤ B ^ ((98 : ℝ) / 100) :=
          le_trans (by exact_mod_cast hd'.2) (Nat.floor_le (by positivity))
        have hterm_h : ∀ h ∈ d'.divisors, T3 (a2, a3, a4, d', h) ≤
            400 * (tau d' : ℝ) * (d' : ℝ) ^ 3 *
            ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ))) := by
          intro h hh
          have hhdvd : h ∣ d' := (Nat.mem_divisors.mp hh).1
          have hhpos : 1 ≤ h := Nat.pos_of_dvd_of_pos hhdvd (by omega)
          have hd1pos : 1 ≤ d' / h := Nat.div_pos (Nat.le_of_dvd (by omega) hhdvd) (by omega)
          have hgh_dvd_h : Nat.gcd h (d' / h) ∣ h := Nat.gcd_dvd_left _ _
          have hgh_dvd_d1 : Nat.gcd h (d' / h) ∣ d' / h := Nat.gcd_dvd_right _ _
          have hd2_pos : 1 ≤ d2of d' h :=
            Nat.div_pos (Nat.le_of_dvd hd1pos hgh_dvd_d1) (Nat.pos_of_dvd_of_pos hgh_dvd_d1 hd1pos)
          have hprod_d' : (d' : ℝ) = (h : ℝ) * (Nat.gcd h (d' / h) : ℝ) * (d2of d' h : ℝ) := by
            have : h * Nat.gcd h (d' / h) * d2of d' h = d' := d2_mul_eq hhdvd
            exact_mod_cast this.symm
          have hgh_le_h : (Nat.gcd h (d' / h) : ℝ) ≤ (h : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (by omega) hgh_dvd_h
          have hd2_dvd : d2of d' h ∣ d' := d2_dvd_d' hhdvd
          have htau_le : (tau (d2of d' h) : ℝ) ≤ (tau d' : ℝ) := by
            exact_mod_cast tau_mono_of_dvd hd'.1 hd2_dvd
          have hU2 : U2of (a2, a3, a4, d', h) ≤
              (d' : ℝ) ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2) := by
            dsimp only [U2of]
            calc min (B ^ 2) ((d' : ℝ) ^ 2 / ((a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) / ((h : ℝ) * (a2 : ℝ) ^ 2)
                ≤ ((d' : ℝ) ^ 2 / ((a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) / ((h : ℝ) * (a2 : ℝ) ^ 2) :=
                  div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
              _ = (d' : ℝ) ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2) := by ring
          have hU3 : U3of (a2, a3, a4, d', h) ≤
              (d' : ℝ) ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2) := by
            dsimp only [U3of]
            calc min (B ^ 2) ((d' : ℝ) ^ 2 / ((a2 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) / ((h : ℝ) * (a3 : ℝ) ^ 2)
                ≤ ((d' : ℝ) ^ 2 / ((a2 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) / ((h : ℝ) * (a3 : ℝ) ^ 2) :=
                  div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
              _ = (d' : ℝ) ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2) := by ring
          have hd'4_le : (d' : ℝ) ^ 4 / ((h : ℝ) ^ 2 * (d2of d' h : ℝ)) ≤ (d' : ℝ) ^ 3 := by
            have hhR : (h : ℝ) ≠ 0 := by positivity
            have hd2R : (d2of d' h : ℝ) ≠ 0 := by positivity
            have hstep' : (d' : ℝ) ^ 4 / ((h : ℝ) ^ 2 * (d2of d' h : ℝ)) =
                (d' : ℝ) ^ 3 * ((Nat.gcd h (d' / h) : ℝ) / (h : ℝ)) := by
              have h4 : (d' : ℝ) ^ 4 =
                  (d' : ℝ) ^ 3 * ((h : ℝ) * (Nat.gcd h (d' / h) : ℝ) * (d2of d' h : ℝ)) := by
                rw [← hprod_d']; ring
              rw [h4]
              field_simp [hhR, hd2R]
            rw [hstep']
            have hfrac : (Nat.gcd h (d' / h) : ℝ) / (h : ℝ) ≤ 1 :=
              (div_le_one (by positivity)).mpr hgh_le_h
            have : 0 ≤ (d' : ℝ) ^ 3 := by positivity
            nlinarith
          have ha_pow : 1 / ((a2 : ℝ) ^ 4 * (a3 : ℝ) ^ 4 * (a4 : ℝ) ^ 4) =
              (a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ)) := by
            rw [Real.rpow_neg ha2pos.le, Real.rpow_neg ha3pos.le, Real.rpow_neg ha4pos.le,
              show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
              one_div, mul_inv, mul_inv]
          dsimp only [T3]
          calc 400 * (tau (d2of d' h) : ℝ) * U2of (a2, a3, a4, d', h) *
                U3of (a2, a3, a4, d', h) / (d2of d' h : ℝ)
              ≤ 400 * (tau d' : ℝ) *
                  ((d' : ℝ) ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) *
                  ((d' : ℝ) ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) /
                  (d2of d' h : ℝ) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                have hmul1 : U2of (a2, a3, a4, d', h) * U3of (a2, a3, a4, d', h) ≤
                    ((d' : ℝ) ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) *
                    ((d' : ℝ) ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) :=
                  mul_le_mul hU2 hU3 (hU_nn _).2 (by positivity)
                have hmul2 := mul_le_mul htau_le hmul1
                  (mul_nonneg (hU_nn _).1 (hU_nn _).2) (Nat.cast_nonneg _)
                calc 400 * (tau (d2of d' h) : ℝ) * U2of (a2, a3, a4, d', h) *
                      U3of (a2, a3, a4, d', h)
                    = 400 * ((tau (d2of d' h) : ℝ) *
                        (U2of (a2, a3, a4, d', h) * U3of (a2, a3, a4, d', h))) := by ring
                  _ ≤ 400 * ((tau d' : ℝ) *
                        (((d' : ℝ) ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) *
                         ((d' : ℝ) ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)))) :=
                      mul_le_mul_of_nonneg_left hmul2 (by norm_num)
                  _ = 400 * (tau d' : ℝ) *
                        ((d' : ℝ) ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) *
                        ((d' : ℝ) ^ 2 / ((h : ℝ) * (a2 : ℝ) ^ 2 * (a3 : ℝ) ^ 2 * (a4 : ℝ) ^ 2)) := by ring
            _ = 400 * (tau d' : ℝ) * ((d' : ℝ) ^ 4 / ((h : ℝ) ^ 2 * (d2of d' h : ℝ))) *
                  (1 / ((a2 : ℝ) ^ 4 * (a3 : ℝ) ^ 4 * (a4 : ℝ) ^ 4)) := by ring
            _ ≤ 400 * (tau d' : ℝ) * (d' : ℝ) ^ 3 *
                  (1 / ((a2 : ℝ) ^ 4 * (a3 : ℝ) ^ 4 * (a4 : ℝ) ^ 4)) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hd'4_le (by positivity)
            _ = 400 * (tau d' : ℝ) * (d' : ℝ) ^ 3 *
                  ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ))) := by
                rw [ha_pow]
        have htau_sq : (tau d' : ℝ) ^ 2 ≤ C0 ^ 2 * B ^ ((1 : ℝ) / 100) := by
          have h1 := hC0 d' hd'.1
          have h2 : (d' : ℝ) ^ ((1 : ℝ) / 200) ≤ B ^ ((1 : ℝ) / 200) := by
            calc (d' : ℝ) ^ ((1 : ℝ) / 200) ≤ (B ^ ((98 : ℝ) / 100)) ^ ((1 : ℝ) / 200) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hd'_le (by norm_num)
              _ = B ^ ((98 : ℝ) / 20000) := by rw [← Real.rpow_mul hBpos.le]; norm_num
              _ ≤ B ^ ((1 : ℝ) / 200) := Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
          have h3 : (tau d' : ℝ) ≤ C0 * B ^ ((1 : ℝ) / 200) :=
            le_trans h1 (mul_le_mul_of_nonneg_left h2 hC0_pos.le)
          have hsq : (tau d' : ℝ) ^ 2 ≤ (C0 * B ^ ((1 : ℝ) / 200)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
          have hpow : (B ^ ((1 : ℝ) / 200)) ^ 2 = B ^ ((1 : ℝ) / 100) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; norm_num
          calc (tau d' : ℝ) ^ 2 ≤ (C0 * B ^ ((1 : ℝ) / 200)) ^ 2 := hsq
            _ = C0 ^ 2 * (B ^ ((1 : ℝ) / 200)) ^ 2 := by ring
            _ = C0 ^ 2 * B ^ ((1 : ℝ) / 100) := by rw [hpow]
        have hd'3 : (d' : ℝ) ^ 3 ≤ B ^ ((294 : ℝ) / 100) := by
          calc (d' : ℝ) ^ 3 ≤ (B ^ ((98 : ℝ) / 100)) ^ 3 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hd'_le 3
            _ = B ^ ((294 : ℝ) / 100) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; norm_num
        have hB295 : B ^ ((1 : ℝ) / 100) * B ^ ((294 : ℝ) / 100) = B ^ ((295 : ℝ) / 100) := by
          rw [← Real.rpow_add hBpos]; norm_num
        calc ∑ h ∈ d'.divisors, T3 (a2, a3, a4, d', h)
            ≤ ∑ _h ∈ d'.divisors, (400 * (tau d' : ℝ) * (d' : ℝ) ^ 3 *
                ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ)))) :=
              Finset.sum_le_sum hterm_h
          _ = 400 * ((tau d' : ℝ) ^ 2 * (d' : ℝ) ^ 3) *
                ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]; unfold tau; ring
          _ ≤ 400 * ((C0 ^ 2 * B ^ ((1 : ℝ) / 100)) * B ^ ((294 : ℝ) / 100)) *
                ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul htau_sq hd'3 (by positivity) (by positivity)
          _ = 400 * C0 ^ 2 * B ^ ((295 : ℝ) / 100) *
                ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ))) := by
              rw [mul_assoc (C0 ^ 2), hB295]; ring
      have hB393 : B ^ ((98 : ℝ) / 100) * B ^ ((295 : ℝ) / 100) = B ^ ((393 : ℝ) / 100) := by
        rw [← Real.rpow_add hBpos]; norm_num
      calc ∑ d' ∈ Finset.Icc 1 (Nat.floor (B ^ ((98 : ℝ) / 100))),
            ∑ h ∈ d'.divisors, T3 (a2, a3, a4, d', h)
          ≤ ∑ _d' ∈ Finset.Icc 1 (Nat.floor (B ^ ((98 : ℝ) / 100))),
              (400 * C0 ^ 2 * B ^ ((295 : ℝ) / 100) *
                ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ)))) :=
            Finset.sum_le_sum hterm_d'
        _ = ((Nat.floor (B ^ ((98 : ℝ) / 100)) : ℕ) : ℝ) *
              (400 * C0 ^ 2 * B ^ ((295 : ℝ) / 100) *
                ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
        _ ≤ B ^ ((98 : ℝ) / 100) * (400 * C0 ^ 2 * B ^ ((295 : ℝ) / 100) *
              ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ)))) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
        _ = 400 * C0 ^ 2 * B ^ ((393 : ℝ) / 100) *
              ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ))) := by
            calc B ^ ((98 : ℝ) / 100) * (400 * C0 ^ 2 * B ^ ((295 : ℝ) / 100) *
                  ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ))))
                = 400 * C0 ^ 2 * (B ^ ((98 : ℝ) / 100) * B ^ ((295 : ℝ) / 100)) *
                  ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ))) := by ring
              _ = 400 * C0 ^ 2 * B ^ ((393 : ℝ) / 100) *
                  ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ))) := by
                rw [hB393]
    have hsum4 : ∑ m ∈ Finset.Icc 1 R, (m : ℝ) ^ (-(4 : ℝ)) ≤ 3 := by
      have h := sum_rpow_neg_le 4 (by norm_num) R
      linarith
    have houter3c :
        ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
          ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ))) ≤ 27 := by
      have ha4s : ∀ a2 ∈ Finset.Icc 1 R, ∀ a3 ∈ Finset.Icc 1 a2,
          ∑ a4 ∈ Finset.Icc 1 a3, (a4 : ℝ) ^ (-(4 : ℝ)) ≤ 3 := fun a2 ha2 a3 ha3 =>
        le_trans (sum_rpow_neg_le 4 (by norm_num) a3) (by norm_num)
      have ha3s : ∀ a2 ∈ Finset.Icc 1 R,
          ∑ a3 ∈ Finset.Icc 1 a2, (a3 : ℝ) ^ (-(4 : ℝ)) ≤ 3 := fun a2 _ =>
        le_trans (sum_rpow_neg_le 4 (by norm_num) a2) (by norm_num)
      calc ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
              ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ)))
          = ∑ a2 ∈ Finset.Icc 1 R, (a2 : ℝ) ^ (-(4 : ℝ)) *
              ∑ a3 ∈ Finset.Icc 1 a2, (a3 : ℝ) ^ (-(4 : ℝ)) *
              ∑ a4 ∈ Finset.Icc 1 a3, (a4 : ℝ) ^ (-(4 : ℝ)) := by
            refine Finset.sum_congr rfl fun a2 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a3 _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a4 _ => ?_; ring
        _ ≤ ∑ a2 ∈ Finset.Icc 1 R, (a2 : ℝ) ^ (-(4 : ℝ)) *
              ∑ a3 ∈ Finset.Icc 1 a2, (a3 : ℝ) ^ (-(4 : ℝ)) * 3 := by
            refine Finset.sum_le_sum fun a2 ha2 => mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum fun a3 ha3 =>
              mul_le_mul_of_nonneg_left (ha4s a2 ha2 a3 ha3) (by positivity)
        _ ≤ ∑ a2 ∈ Finset.Icc 1 R, (a2 : ℝ) ^ (-(4 : ℝ)) * (3 * 3) := by
            refine Finset.sum_le_sum fun a2 ha2 => mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (ha3s a2 ha2) (by norm_num)
        _ = (∑ a2 ∈ Finset.Icc 1 R, (a2 : ℝ) ^ (-(4 : ℝ))) * 9 := by
            rw [← Finset.sum_mul]; ring
        _ ≤ 3 * 9 := mul_le_mul_of_nonneg_right hsum4 (by norm_num)
        _ = 27 := by norm_num
    have hBexp3c : B ^ ((393 : ℝ) / 100) ≤ B ^ ((3997 : ℝ) / 1000) :=
      Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
    calc ∑ x ∈ idx3c, T3 x
        ≤ ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
            (400 * C0 ^ 2 * B ^ ((393 : ℝ) / 100) *
              ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ)))) := by
          refine le_trans hstep ?_
          exact Finset.sum_le_sum fun a2 ha2 => Finset.sum_le_sum fun a3 ha3 =>
            Finset.sum_le_sum fun a4 ha4 => hinner3c a2 ha2 a3 ha3 a4 ha4
      _ = (400 * C0 ^ 2 * B ^ ((393 : ℝ) / 100)) *
            ∑ a2 ∈ Finset.Icc 1 R, ∑ a3 ∈ Finset.Icc 1 a2, ∑ a4 ∈ Finset.Icc 1 a3,
              ((a2 : ℝ) ^ (-(4 : ℝ)) * (a3 : ℝ) ^ (-(4 : ℝ)) * (a4 : ℝ) ^ (-(4 : ℝ))) := by
          simp only [← Finset.mul_sum]
      _ ≤ (400 * C0 ^ 2 * B ^ ((393 : ℝ) / 100)) * 27 :=
          mul_le_mul_of_nonneg_left houter3c (by positivity)
      _ = C_t3c * B ^ ((393 : ℝ) / 100) := by dsimp only [C_t3c]; ring
      _ ≤ C_t3c * B ^ ((3997 : ℝ) / 1000) := mul_le_mul_of_nonneg_left hBexp3c (by positivity)
  calc (Target.ncard : ℝ)
      ≤ (∑ x ∈ idxAll, T1 x) + (∑ x ∈ idxAll, T2 x) +
        (∑ x ∈ idx3a, T3 x) + (∑ x ∈ idx3b, T3 x) + (∑ x ∈ idx3c, T3 x) := hcard_split
    _ ≤ C_t1 * B ^ ((3997 : ℝ) / 1000) + C_t2 * B ^ ((3997 : ℝ) / 1000) +
        C_t3a * B ^ ((3997 : ℝ) / 1000) + C_t3b * B ^ ((3997 : ℝ) / 1000) +
        C_t3c * B ^ ((3997 : ℝ) / 1000) := by linarith
    _ = (C_t1 + C_t2 + C_t3a + C_t3b + C_t3c) * B ^ ((3997 : ℝ) / 1000) := by ring

end Cl3SecondMoment
end
