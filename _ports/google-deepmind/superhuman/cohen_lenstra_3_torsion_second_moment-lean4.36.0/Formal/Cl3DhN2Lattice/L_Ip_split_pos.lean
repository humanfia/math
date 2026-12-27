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
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.L_padic_linear_measure
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.L_norm_fiber_general
import Formal.Cl3DhN2Lattice.L_norm_fiber_b
import Formal.Cl3DhN2Lattice.L_sigma_fiber_bij
import Formal.Cl3DhN2Lattice.L_sigma_integral_red
import Formal.Cl3DhN2Lattice.D_syzygy

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private def padicUnitShell (p r : ℕ) [Fact p.Prime] : Set (PadicInt p) :=
  Set.range (fun u : (PadicInt p)ˣ => (p : PadicInt p) ^ r * (u : PadicInt p))

private lemma mem_padicUnitShell_iff (p r : ℕ) [Fact p.Prime] (x : PadicInt p) :
    x ∈ padicUnitShell p r ↔
      ∃ u : (PadicInt p)ˣ, x = (p : PadicInt p) ^ r * (u : PadicInt p) := by
  simp only [padicUnitShell, Set.mem_range, eq_comm]

private lemma padicInt_norm_pow_mul_unit (p n : ℕ) [Fact p.Prime] (u : (PadicInt p)ˣ) :
    ‖(p : PadicInt p) ^ n * (u : PadicInt p)‖ = (p : ℝ) ^ (-(n : ℤ)) := by
  rw [norm_mul, norm_pow, PadicInt.norm_p, PadicInt.norm_units, mul_one,
    zpow_neg, zpow_natCast, inv_pow]

private lemma padicInt_pow_mul_unit_ne_zero (p n : ℕ) [Fact p.Prime] (u : (PadicInt p)ˣ) :
    (p : PadicInt p) ^ n * (u : PadicInt p) ≠ 0 := by
  intro h
  have hnorm := padicInt_norm_pow_mul_unit p n u
  rw [h, norm_zero] at hnorm
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact (zpow_pos hp _).ne hnorm

private lemma padicInt_pow_mul_unit_mul (p n m : ℕ) [Fact p.Prime]
    (u v : (PadicInt p)ˣ) :
    ((p : PadicInt p) ^ n * (u : PadicInt p)) * ((p : PadicInt p) ^ m * (v : PadicInt p)) =
      (p : PadicInt p) ^ (n + m) * ((u * v : (PadicInt p)ˣ) : PadicInt p) := by
  rw [pow_add, Units.val_mul, mul_mul_mul_comm]

private lemma padicInt_pow_mul_unit_sq (p n : ℕ) [Fact p.Prime] (u : (PadicInt p)ˣ) :
    ((p : PadicInt p) ^ n * (u : PadicInt p)) ^ 2 =
      (p : PadicInt p) ^ (2 * n) * ((u ^ 2 : (PadicInt p)ˣ) : PadicInt p) := by
  rw [mul_pow, ← pow_mul, mul_comm n 2, Units.val_pow_eq_pow_val]

private lemma padicInt_pow_mul_unit_inj (p n m : ℕ) [Fact p.Prime]
    (u v : (PadicInt p)ˣ)
    (h : (p : PadicInt p) ^ n * (u : PadicInt p) = (p : PadicInt p) ^ m * (v : PadicInt p)) :
    n = m := by
  have hnorm : (p : ℝ) ^ (-(n : ℤ)) = (p : ℝ) ^ (-(m : ℤ)) := by
    rw [← padicInt_norm_pow_mul_unit p n u, ← padicInt_norm_pow_mul_unit p m v, h]
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (p : ℝ) ≠ 1 := by
    exact_mod_cast (Fact.out : p.Prime).ne_one
  have hinj := zpow_right_injective₀ hp0 hp1 hnorm
  omega

private lemma padicInt_exists_pow_mul_unit (p : ℕ) [Fact p.Prime]
    {x : PadicInt p} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : (PadicInt p)ˣ), x = (p : PadicInt p) ^ n * (u : PadicInt p) := by
  obtain ⟨n, u, h⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx (PadicInt.irreducible_p)
  exact ⟨n, u, by rw [h, mul_comm]⟩

private lemma padicInt_pow_mul_unit_dvd_iff (p n m : ℕ) [Fact p.Prime]
    (u v : (PadicInt p)ˣ) :
    ((p : PadicInt p) ^ n * (u : PadicInt p) ∣ (p : PadicInt p) ^ m * (v : PadicInt p)) ↔
      n ≤ m := by
  constructor
  · rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hw
      exact padicInt_pow_mul_unit_ne_zero p m v hw
    obtain ⟨r, s, rfl⟩ := padicInt_exists_pow_mul_unit p hw0
    have heq : (p : PadicInt p) ^ m * (v : PadicInt p) =
        (p : PadicInt p) ^ (n + r) * ((u * s : (PadicInt p)ˣ) : PadicInt p) :=
      hw.trans (padicInt_pow_mul_unit_mul p n r u s)
    have hm := padicInt_pow_mul_unit_inj p m (n + r) v (u * s) heq
    omega
  · intro hnm
    refine ⟨(p : PadicInt p) ^ (m - n) * ((u⁻¹ * v : (PadicInt p)ˣ) : PadicInt p), ?_⟩
    rw [padicInt_pow_mul_unit_mul, Nat.add_sub_cancel' hnm, mul_inv_cancel_left]

private lemma padicInt_p_dvd_pow_mul_unit_iff (p n : ℕ) [Fact p.Prime] (u : (PadicInt p)ˣ) :
    ((p : PadicInt p) ∣ (p : PadicInt p) ^ n * (u : PadicInt p)) ↔ 1 ≤ n := by
  simpa using padicInt_pow_mul_unit_dvd_iff p 1 n 1 u

private lemma padicInt_not_p_dvd_of_mul_eq (p n m : ℕ) [Fact p.Prime]
    (u v : (PadicInt p)ˣ) {w : PadicInt p}
    (hw : ((p : PadicInt p) ^ n * (u : PadicInt p)) * w =
      (p : PadicInt p) ^ m * (v : PadicInt p)) :
    ¬ ((p : PadicInt p) ∣ w) ↔ n = m := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hw
    exact padicInt_pow_mul_unit_ne_zero p m v hw.symm
  obtain ⟨r, s, rfl⟩ := padicInt_exists_pow_mul_unit p hw0
  have heq : (p : PadicInt p) ^ (n + r) * ((u * s : (PadicInt p)ˣ) : PadicInt p) =
      (p : PadicInt p) ^ m * (v : PadicInt p) :=
    (padicInt_pow_mul_unit_mul p n r u s).symm.trans hw
  have hnr := padicInt_pow_mul_unit_inj p (n + r) m (u * s) v heq
  rw [padicInt_p_dvd_pow_mul_unit_iff p r s]
  omega

private lemma padicUnitShell_eq_norm_eq (p r : ℕ) [Fact p.Prime] :
    padicUnitShell p r = {x : PadicInt p | ‖x‖ = (p : ℝ) ^ (-(r : ℤ))} := by
  ext x
  rw [mem_padicUnitShell_iff]
  change (∃ u : (PadicInt p)ˣ, x = (p : PadicInt p) ^ r * (u : PadicInt p)) ↔
    ‖x‖ = (p : ℝ) ^ (-(r : ℤ))
  constructor
  · rintro ⟨u, rfl⟩
    exact padicInt_norm_pow_mul_unit p r u
  · intro hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx
      have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      exact (zpow_pos hp _).ne hx
    obtain ⟨n, u, rfl⟩ := padicInt_exists_pow_mul_unit p hx0
    rw [padicInt_norm_pow_mul_unit p n u] at hx
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).ne_one
    have hnr : -(n : ℤ) = -(r : ℤ) := zpow_right_injective₀ hp0 hp1 hx
    have : n = r := by omega
    subst this
    exact ⟨u, rfl⟩

private lemma measurableSet_padicUnitShell (p r : ℕ) [Fact p.Prime] :
    MeasurableSet (padicUnitShell p r) := by
  rw [padicUnitShell_eq_norm_eq]
  exact (isClosed_eq continuous_norm continuous_const).measurableSet

private lemma padicUnitShell_disjoint (p : ℕ) [Fact p.Prime] {r₁ r₂ : ℕ} (h : r₁ ≠ r₂) :
    Disjoint (padicUnitShell p r₁) (padicUnitShell p r₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_padicUnitShell_iff] at hx₁ hx₂
  obtain ⟨u₁, rfl⟩ := hx₁
  obtain ⟨u₂, heq⟩ := hx₂
  exact h (padicInt_pow_mul_unit_inj p r₁ r₂ u₁ u₂ heq)

private lemma padicMeas_padicUnitShell (p r : ℕ) [Fact p.Prime] :
    padicMeas p (padicUnitShell p r) = ((p : ENNReal) ^ r)⁻¹ * (1 - (p : ENNReal)⁻¹) :=
  (padicMeas_linear_image p 1 le_rfl).1.2 r

private lemma padicMeas_singleton_zero (p : ℕ) [Fact p.Prime] :
    padicMeas p ({0} : Set (PadicInt p)) = 0 := by
  have hunion : ({0} : Set (PadicInt p))ᶜ = ⋃ r : ℕ, padicUnitShell p r := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, mem_padicUnitShell_iff]
    constructor
    · intro hx
      exact padicInt_exists_pow_mul_unit p hx
    · rintro ⟨r, u, rfl⟩
      exact padicInt_pow_mul_unit_ne_zero p r u
  have hcompl : padicMeas p ({0} : Set (PadicInt p))ᶜ = 1 := by
    rw [hunion, MeasureTheory.measure_iUnion
      (fun r₁ r₂ h => padicUnitShell_disjoint p h)
      (fun r => measurableSet_padicUnitShell p r)]
    have htsum : (∑' r : ℕ, padicMeas p (padicUnitShell p r)) =
        ∑' r : ℕ, ((p : ENNReal)⁻¹) ^ r * (1 - (p : ENNReal)⁻¹) := by
      congr 1
      funext r
      rw [padicMeas_padicUnitShell p, ENNReal.inv_pow]
    rw [htsum, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    have hp_ge2 : (2 : ENNReal) ≤ (p : ENNReal) := by
      exact_mod_cast (Fact.out : p.Prime).two_le
    have hinv_lt1 : (p : ENNReal)⁻¹ < 1 := by
      rw [ENNReal.inv_lt_one]
      exact lt_of_lt_of_le (by norm_num) hp_ge2
    have hsub_ne0 : (1 - (p : ENNReal)⁻¹) ≠ 0 :=
      (tsub_pos_of_lt hinv_lt1).ne'
    have hsub_ne_top : (1 - (p : ENNReal)⁻¹) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    exact ENNReal.inv_mul_cancel hsub_ne0 hsub_ne_top
  have hsum : padicMeas p ({0} : Set (PadicInt p)) +
      padicMeas p ({0} : Set (PadicInt p))ᶜ = 1 := by
    rw [MeasureTheory.measure_add_measure_compl (measurableSet_singleton 0),
      MeasureTheory.measure_univ]
  rw [hcompl, add_comm] at hsum
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hsum.trans (add_zero 1).symm)

private lemma padicMeas_singleton (p : ℕ) [Fact p.Prime] (c : PadicInt p) :
    padicMeas p ({c} : Set (PadicInt p)) = 0 := by
  have hpre : ({c} : Set (PadicInt p)) = (fun x : PadicInt p => -c + x) ⁻¹' {0} := by
    ext x
    simp
  rw [hpre, MeasureTheory.measure_preimage_add, padicMeas_singleton_zero]

private lemma padicInt_p_dvd_iff_not_mem_unitShell_zero (p : ℕ) [Fact p.Prime] (x : PadicInt p) :
    (p : PadicInt p) ∣ x ↔ x ∉ padicUnitShell p 0 := by
  rw [mem_padicUnitShell_iff]
  by_cases hx : x = 0
  · subst hx
    simp only [dvd_zero, true_iff, not_exists]
    intro u h
    exact padicInt_pow_mul_unit_ne_zero p 0 u h.symm
  · obtain ⟨n, u, rfl⟩ := padicInt_exists_pow_mul_unit p hx
    rw [padicInt_p_dvd_pow_mul_unit_iff]
    constructor
    · rintro hn ⟨v, hv⟩
      have := padicInt_pow_mul_unit_inj p n 0 u v hv
      omega
    · intro h
      by_contra hn
      have hn0 : n = 0 := by omega
      subst hn0
      exact h ⟨u, rfl⟩

private lemma padicMeas_p_dvd (p : ℕ) [Fact p.Prime] :
    padicMeas p {x : PadicInt p | (p : PadicInt p) ∣ x} = (p : ENNReal)⁻¹ := by
  have heq : {x : PadicInt p | (p : PadicInt p) ∣ x} = (padicUnitShell p 0)ᶜ := by
    ext x
    exact padicInt_p_dvd_iff_not_mem_unitShell_zero p x
  rw [heq, MeasureTheory.measure_compl (measurableSet_padicUnitShell p 0)
    (MeasureTheory.measure_ne_top _ _), MeasureTheory.measure_univ,
    padicMeas_padicUnitShell p 0, pow_zero, inv_one, one_mul]
  have hle : (p : ENNReal)⁻¹ ≤ 1 := by
    rw [ENNReal.inv_le_one]
    exact_mod_cast (Fact.out : p.Prime).one_le
  exact ENNReal.sub_sub_cancel ENNReal.one_ne_top hle

private lemma split_mem_localFundDisc (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadSplit p D) : D ∈ localFundDisc p := by
  unfold IsLocalQuadSplit at hD
  unfold localFundDisc
  split_ifs at hD ⊢ with hp2
  · obtain ⟨m, rfl⟩ := hD
    left
    refine ⟨1 + 2 * m, ?_⟩
    ring
  · intro hdvd
    exact hD.1 (dvd_trans (dvd_pow_self _ (by decide)) hdvd)

private lemma split_not_p_dvd (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadSplit p D) : ¬ ((p : PadicInt p) ∣ D) := by
  unfold IsLocalQuadSplit at hD
  split_ifs at hD with hp2
  · subst hp2
    obtain ⟨m, rfl⟩ := hD
    intro hdvd
    have h1 : ((2 : ℕ) : PadicInt 2) ∣ (1 : PadicInt 2) := by
      have : (1 : PadicInt 2) = (7 + 8 * m) - 2 * (3 + 4 * m) := by ring
      rw [this]
      exact dvd_sub hdvd ⟨3 + 4 * m, by push_cast; ring⟩
    have hnorm := padicInt_p_dvd_pow_mul_unit_iff 2 0 1
    simp only [pow_zero, Units.val_one, mul_one] at hnorm
    exact absurd (hnorm.mp h1) (by omega)
  · exact hD.1

private lemma p_dvd_localY0 (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    (p : PadicInt p) ∣ localY0 p k := by
  unfold localY0
  split_ifs with hp2
  · subst hp2
    simpa using dvd_pow_self (2 : PadicInt 2) (by omega : k ≠ 0)
  · exact dvd_mul_of_dvd_right (dvd_pow_self (p : PadicInt p) (by omega : k ≠ 0)) _

private lemma localOrderConj_eq_star (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (z : localMaxOrder p D) : localOrderConj p D z = star z := by
  ext <;> simp [localOrderConj]

private lemma normFiberMeas_congr_on_norm (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (M : PadicInt p) (S₁ S₂ : Set (localMaxOrder p D))
    (h : ∀ α : localMaxOrder p D, localOrderNorm p D α = M → (α ∈ S₁ ↔ α ∈ S₂)) :
    normFiberMeas p D M S₁ = normFiberMeas p D M S₂ := by
  have hnorm_eq := (localOrder_mem_iff p D hD).1.2.2.2.2.2.1
  unfold normFiberMeas
  congr 1
  funext y₁
  congr 1
  funext x₁
  have hiff :
      (localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ∧
        (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ S₁ ∧
        localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p)) ↔
      (localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ∧
        (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ S₂ ∧
        localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p)) := by
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h1, hN⟩
      have hN' : localOrderNorm p D ⟨x₁, y₁⟩ = M := by
        apply Subtype.ext
        simpa [localOrderNorm] using (hnorm_eq x₁ y₁).symm.trans hN
      exact ⟨(h ⟨x₁, y₁⟩ hN').mp h1, hN⟩
    · rintro ⟨h2, hN⟩
      have hN' : localOrderNorm p D ⟨x₁, y₁⟩ = M := by
        apply Subtype.ext
        simpa [localOrderNorm] using (hnorm_eq x₁ y₁).symm.trans hN
      exact ⟨(h ⟨x₁, y₁⟩ hN').mpr h2, hN⟩
  by_cases hc :
      localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ∧
        (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ S₁ ∧
        localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p)
  · rw [if_pos hc, if_pos (hiff.mp hc)]
  · rw [if_neg hc, if_neg (mt hiff.mpr hc)]

private lemma normFiberMeas_empty (p : ℕ) [Fact p.Prime] (D M : PadicInt p) :
    normFiberMeas p D M ∅ = 0 := by
  simp [normFiberMeas]

private lemma normFiberMeas_union_two (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (M : PadicInt p)
    (T₁ T₂ : Set (localMaxOrder p D))
    (hT₁ : MeasurableSet T₁) (hT₂ : MeasurableSet T₂) (hdisj : Disjoint T₁ T₂) :
    normFiberMeas p D M (T₁ ∪ T₂) =
      normFiberMeas p D M T₁ + normFiberMeas p D M T₂ := by
  have hgen := normFiberMeas_eq_congruence p D hD Set.univ
    (by rw [Set.preimage_univ]; exact isCompact_univ)
    (by rw [Set.preimage_univ]; exact isOpen_univ)
    (fun u => by
      ext α
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) • α, by
        rw [← mul_smul, Units.mul_inv, one_smul]⟩)
  have hadd := hgen.2.2.2.2 M 2 ![T₁, T₂]
    (fun i => by fin_cases i <;> assumption)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hij)
  have hunion : (⋃ i : Fin 2, ![T₁, T₂] i) = T₁ ∪ T₂ := by
    ext x
    simp [Fin.exists_fin_two]
  rw [hunion, Fin.sum_univ_two] at hadd
  exact hadd

private def splitShell {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (θ : localMaxOrder p D ≃ₐ[PadicInt p] PadicInt p × PadicInt p) (j₁ j₂ : ℕ) :
    Set (localMaxOrder p D) :=
  (θ : localMaxOrder p D → PadicInt p × PadicInt p) ⁻¹'
    (padicUnitShell p j₁ ×ˢ padicUnitShell p j₂)

private lemma mem_splitShell_iff {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (θ : localMaxOrder p D ≃ₐ[PadicInt p] PadicInt p × PadicInt p) (j₁ j₂ : ℕ)
    (α : localMaxOrder p D) :
    α ∈ splitShell θ j₁ j₂ ↔
      (θ α).1 ∈ padicUnitShell p j₁ ∧ (θ α).2 ∈ padicUnitShell p j₂ :=
  Iff.rfl

private lemma splitShell_eq_prod {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (θ : localMaxOrder p D ≃ₐ[PadicInt p] PadicInt p × PadicInt p) (j₁ j₂ : ℕ) :
    splitShell θ j₁ j₂ =
      (θ : localMaxOrder p D → PadicInt p × PadicInt p) ⁻¹'
        (Set.prod
          {x : PadicInt p | ∃ u : (PadicInt p)ˣ,
            x = (p : PadicInt p) ^ j₁ * (u : PadicInt p)}
          {x : PadicInt p | ∃ u : (PadicInt p)ˣ,
            x = (p : PadicInt p) ^ j₂ * (u : PadicInt p)}) := by
  ext α
  simp only [mem_splitShell_iff, mem_padicUnitShell_iff, Set.mem_preimage]
  rfl

private lemma theta_p_dvd_iff {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (θ : localMaxOrder p D ≃ₐ[PadicInt p] PadicInt p × PadicInt p)
    (w : localMaxOrder p D) :
    (p : localMaxOrder p D) ∣ w ↔
      (p : PadicInt p) ∣ (θ w).1 ∧ (p : PadicInt p) ∣ (θ w).2 := by
  constructor
  · rintro ⟨ξ, rfl⟩
    have hmap : θ ((p : localMaxOrder p D) * ξ) =
        ((p : PadicInt p) * (θ ξ).1, (p : PadicInt p) * (θ ξ).2) := by
      rw [map_mul, map_natCast]
      rfl
    rw [hmap]
    exact ⟨⟨(θ ξ).1, rfl⟩, ⟨(θ ξ).2, rfl⟩⟩
  · rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    refine ⟨θ.symm (c₁, c₂), θ.injective ?_⟩
    rw [map_mul, map_natCast, AlgEquiv.apply_symm_apply]
    exact Prod.ext hc₁ hc₂

private lemma exists_smul_eq_iff_val {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (θ : localMaxOrder p D ≃ₐ[PadicInt p] PadicInt p × PadicInt p)
    (c : PadicInt p) (rhs : localMaxOrder p D)
    {m n₁ n₂ : ℕ} {uc u₁ u₂ : (PadicInt p)ˣ}
    (hc : c = (p : PadicInt p) ^ m * (uc : PadicInt p))
    (hr₁ : (θ rhs).1 = (p : PadicInt p) ^ n₁ * (u₁ : PadicInt p))
    (hr₂ : (θ rhs).2 = (p : PadicInt p) ^ n₂ * (u₂ : PadicInt p)) :
    (∃ w : localMaxOrder p D, c • w = rhs) ↔ (m ≤ n₁ ∧ m ≤ n₂) := by
  constructor
  · rintro ⟨w, hw⟩
    have hmap := congr_arg θ hw
    rw [map_smul] at hmap
    have hd1 : c ∣ (θ rhs).1 := ⟨(θ w).1, (congr_arg Prod.fst hmap).symm⟩
    have hd2 : c ∣ (θ rhs).2 := ⟨(θ w).2, (congr_arg Prod.snd hmap).symm⟩
    rw [hc, hr₁, padicInt_pow_mul_unit_dvd_iff] at hd1
    rw [hc, hr₂, padicInt_pow_mul_unit_dvd_iff] at hd2
    exact ⟨hd1, hd2⟩
  · rintro ⟨h1, h2⟩
    have hd1 : c ∣ (θ rhs).1 := by rw [hc, hr₁, padicInt_pow_mul_unit_dvd_iff]; exact h1
    have hd2 : c ∣ (θ rhs).2 := by rw [hc, hr₂, padicInt_pow_mul_unit_dvd_iff]; exact h2
    obtain ⟨c₁, hc₁⟩ := hd1
    obtain ⟨c₂, hc₂⟩ := hd2
    refine ⟨θ.symm (c₁, c₂), θ.injective ?_⟩
    rw [map_smul, AlgEquiv.apply_symm_apply]
    exact Prod.ext hc₁.symm hc₂.symm

private lemma exists_smul_eq_not_p_dvd_iff_val {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (θ : localMaxOrder p D ≃ₐ[PadicInt p] PadicInt p × PadicInt p)
    (c : PadicInt p) (rhs : localMaxOrder p D)
    {m n₁ n₂ : ℕ} {uc u₁ u₂ : (PadicInt p)ˣ}
    (hc : c = (p : PadicInt p) ^ m * (uc : PadicInt p))
    (hr₁ : (θ rhs).1 = (p : PadicInt p) ^ n₁ * (u₁ : PadicInt p))
    (hr₂ : (θ rhs).2 = (p : PadicInt p) ^ n₂ * (u₂ : PadicInt p)) :
    (∃ w : localMaxOrder p D, c • w = rhs ∧ ¬ ((p : localMaxOrder p D) ∣ w)) ↔
      (m ≤ n₁ ∧ m ≤ n₂ ∧ (n₁ = m ∨ n₂ = m)) := by
  constructor
  · rintro ⟨w, hw, hndvd⟩
    have hmap := congr_arg θ hw
    rw [map_smul] at hmap
    have hfst : c * (θ w).1 = (θ rhs).1 := congr_arg Prod.fst hmap
    have hsnd : c * (θ w).2 = (θ rhs).2 := congr_arg Prod.snd hmap
    have hd1 : m ≤ n₁ := by
      rw [← padicInt_pow_mul_unit_dvd_iff p m n₁ uc u₁, ← hc, ← hr₁]
      exact ⟨(θ w).1, hfst.symm⟩
    have hd2 : m ≤ n₂ := by
      rw [← padicInt_pow_mul_unit_dvd_iff p m n₂ uc u₂, ← hc, ← hr₂]
      exact ⟨(θ w).2, hsnd.symm⟩
    rw [theta_p_dvd_iff θ, not_and_or] at hndvd
    refine ⟨hd1, hd2, ?_⟩
    rcases hndvd with hnd1 | hnd2
    · left
      rw [hc, hr₁] at hfst
      exact ((padicInt_not_p_dvd_of_mul_eq p m n₁ uc u₁ hfst).mp hnd1).symm
    · right
      rw [hc, hr₂] at hsnd
      exact ((padicInt_not_p_dvd_of_mul_eq p m n₂ uc u₂ hsnd).mp hnd2).symm
  · rintro ⟨h1, h2, heq⟩
    have hd1 : c ∣ (θ rhs).1 := by rw [hc, hr₁, padicInt_pow_mul_unit_dvd_iff]; exact h1
    have hd2 : c ∣ (θ rhs).2 := by rw [hc, hr₂, padicInt_pow_mul_unit_dvd_iff]; exact h2
    obtain ⟨c₁, hc₁⟩ := hd1
    obtain ⟨c₂, hc₂⟩ := hd2
    refine ⟨θ.symm (c₁, c₂), θ.injective ?_, ?_⟩
    · rw [map_smul, AlgEquiv.apply_symm_apply]
      exact Prod.ext hc₁.symm hc₂.symm
    · rw [theta_p_dvd_iff θ, AlgEquiv.apply_symm_apply, not_and_or]
      rcases heq with heq1 | heq2
      · left
        have hc1' : ((p : PadicInt p) ^ m * (uc : PadicInt p)) * c₁ =
            (p : PadicInt p) ^ n₁ * (u₁ : PadicInt p) := by
          rw [← hc, ← hr₁, hc₁]
        exact (padicInt_not_p_dvd_of_mul_eq p m n₁ uc u₁ hc1').mpr heq1.symm
      · right
        have hc2' : ((p : PadicInt p) ^ m * (uc : PadicInt p)) * c₂ =
            (p : PadicInt p) ^ n₂ * (u₂ : PadicInt p) := by
          rw [← hc, ← hr₂, hc₂]
        exact (padicInt_not_p_dvd_of_mul_eq p m n₂ uc u₂ hc2').mpr heq2.symm

private lemma mem_localFiberSet_iff_val {p k : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hk : 1 ≤ k) (hD_ndvd : ¬ ((p : PadicInt p) ∣ D))
    (θ : localMaxOrder p D ≃ₐ[PadicInt p] PadicInt p × PadicInt p)
    (hstar : ∀ w : localMaxOrder p D, θ (star w) = ((θ w).2, (θ w).1))
    (γ α₁ : localMaxOrder p D) (y z : PadicInt p)
    {g₁ g₂ a b j₁ j₂ : ℕ} {uγ₁ uγ₂ uy uz ut₁ ut₂ : (PadicInt p)ˣ}
    (hγ₁ : (θ γ).1 = (p : PadicInt p) ^ g₁ * (uγ₁ : PadicInt p))
    (hγ₂ : (θ γ).2 = (p : PadicInt p) ^ g₂ * (uγ₂ : PadicInt p))
    (hy : y = (p : PadicInt p) ^ a * (uy : PadicInt p))
    (hz : z = (p : PadicInt p) ^ b * (uz : PadicInt p))
    (ht₁ : (θ α₁).1 = (p : PadicInt p) ^ j₁ * (ut₁ : PadicInt p))
    (ht₂ : (θ α₁).2 = (p : PadicInt p) ^ j₂ * (ut₂ : PadicInt p)) :
    α₁ ∈ localFiberSet p k D γ y z ↔
      (a ≤ j₂ + g₁ ∧ a ≤ j₁ + g₂ ∧
       b ≤ j₁ + g₁ ∧ b ≤ j₂ + g₂ ∧ (j₁ + g₁ = b ∨ j₂ + g₂ = b) ∧
       2 * a ≤ j₂ + 2 * g₁ ∧ 2 * a ≤ j₁ + 2 * g₂ ∧
       (j₂ + 2 * g₁ = 2 * a ∨ j₁ + 2 * g₂ = 2 * a)) := by
  have hconj : θ (localOrderConj p D α₁) = ((θ α₁).2, (θ α₁).1) := by
    rw [localOrderConj_eq_star, hstar]
  have h1 : (∃ α₂ : localMaxOrder p D, y • α₂ = localOrderConj p D α₁ * γ) ↔
      (a ≤ j₂ + g₁ ∧ a ≤ j₁ + g₂) :=
    exists_smul_eq_iff_val θ y (localOrderConj p D α₁ * γ) hy
      (by
        rw [map_mul, hconj]
        change (θ α₁).2 * (θ γ).1 = _
        rw [ht₂, hγ₁, padicInt_pow_mul_unit_mul])
      (by
        rw [map_mul, hconj]
        change (θ α₁).1 * (θ γ).2 = _
        rw [ht₁, hγ₂, padicInt_pow_mul_unit_mul])
  have h2 : (∃ β₁ : localMaxOrder p D,
      z • β₁ = α₁ * γ ∧ ¬ ((p : localMaxOrder p D) ∣ β₁)) ↔
      (b ≤ j₁ + g₁ ∧ b ≤ j₂ + g₂ ∧ (j₁ + g₁ = b ∨ j₂ + g₂ = b)) :=
    exists_smul_eq_not_p_dvd_iff_val θ z (α₁ * γ) hz
      (by
        rw [map_mul]
        change (θ α₁).1 * (θ γ).1 = _
        rw [ht₁, hγ₁, padicInt_pow_mul_unit_mul])
      (by
        rw [map_mul]
        change (θ α₁).2 * (θ γ).2 = _
        rw [ht₂, hγ₂, padicInt_pow_mul_unit_mul])
  have hysq : y ^ 2 = (p : PadicInt p) ^ (2 * a) * ((uy ^ 2 : (PadicInt p)ˣ) : PadicInt p) := by
    rw [hy]; exact padicInt_pow_mul_unit_sq p a uy
  have h3 : (∃ β₂ : localMaxOrder p D,
      (y ^ 2) • β₂ = localOrderConj p D α₁ * γ ^ 2 ∧ ¬ ((p : localMaxOrder p D) ∣ β₂)) ↔
      (2 * a ≤ j₂ + 2 * g₁ ∧ 2 * a ≤ j₁ + 2 * g₂ ∧
        (j₂ + 2 * g₁ = 2 * a ∨ j₁ + 2 * g₂ = 2 * a)) :=
    exists_smul_eq_not_p_dvd_iff_val θ (y ^ 2) (localOrderConj p D α₁ * γ ^ 2) hysq
      (by
        rw [map_mul, map_pow, hconj]
        change (θ α₁).2 * (θ γ).1 ^ 2 = _
        rw [ht₂, hγ₁, padicInt_pow_mul_unit_sq, padicInt_pow_mul_unit_mul])
      (by
        rw [map_mul, map_pow, hconj]
        change (θ α₁).1 * (θ γ).2 ^ 2 = _
        rw [ht₁, hγ₂, padicInt_pow_mul_unit_sq, padicInt_pow_mul_unit_mul])
  have hfib : α₁ ∈ localFiberSet p k D γ y z ↔
      (∃ α₂ : localMaxOrder p D, y • α₂ = localOrderConj p D α₁ * γ) ∧
      (∃ β₁ : localMaxOrder p D, z • β₁ = α₁ * γ ∧ ¬ ((p : localMaxOrder p D) ∣ β₁)) ∧
      (∃ β₂ : localMaxOrder p D,
        (y ^ 2) • β₂ = localOrderConj p D α₁ * γ ^ 2 ∧ ¬ ((p : localMaxOrder p D) ∣ β₂)) := by
    constructor
    · rintro ⟨α₂, β₁, β₂, e1, e2, e3, e4⟩
      obtain ⟨hb1, hb2⟩ := (e4 hk).2 hD_ndvd
      exact ⟨⟨α₂, e1⟩, ⟨β₁, e2, hb1⟩, ⟨β₂, e3, hb2⟩⟩
    · rintro ⟨⟨α₂, e1⟩, ⟨β₁, e2, hb1⟩, ⟨β₂, e3, hb2⟩⟩
      exact ⟨α₂, β₁, β₂, e1, e2, e3, fun _ =>
        ⟨fun hd => absurd hd hD_ndvd, fun _ => ⟨hb1, hb2⟩⟩⟩
  rw [hfib, h1, h2, h3]
  exact ⟨fun ⟨⟨c1, c2⟩, ⟨c3, c4, c5⟩, ⟨c6, c7, c8⟩⟩ => ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩,
    fun ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ => ⟨⟨c1, c2⟩, ⟨c3, c4, c5⟩, ⟨c6, c7, c8⟩⟩⟩

private lemma setLIntegral_eq_of_eq_zero_diff {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {S T : Set α} (hST : S ⊆ T)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    {f : α → ENNReal} (hf : ∀ x ∈ T, x ∉ S → f x = 0) :
    MeasureTheory.lintegral (μ.restrict T) f =
      MeasureTheory.lintegral (μ.restrict S) f := by
  rw [← MeasureTheory.lintegral_indicator hT, ← MeasureTheory.lintegral_indicator hS]
  congr 1
  funext x
  by_cases hxS : x ∈ S
  · rw [Set.indicator_of_mem (hST hxS), Set.indicator_of_mem hxS]
  · by_cases hxT : x ∈ T
    · rw [Set.indicator_of_mem hxT, Set.indicator_of_notMem hxS, hf x hxT hxS]
    · rw [Set.indicator_of_notMem hxT, Set.indicator_of_notMem hxS]

private lemma shell_contribution_eq (p a : ℕ) [Fact p.Prime] (c : ENNReal) :
    ((p : ENNReal) ^ a * c) * padicMeas p (padicUnitShell p a) =
      c * (1 - (p : ENNReal)⁻¹) := by
  rw [padicMeas_padicUnitShell p a]
  have hp0 : (p : ENNReal) ^ a ≠ 0 :=
    pow_ne_zero a (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hpt : (p : ENNReal) ^ a ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  calc
    ((p : ENNReal) ^ a * c) * (((p : ENNReal) ^ a)⁻¹ * (1 - (p : ENNReal)⁻¹))
        = ((p : ENNReal) ^ a * ((p : ENNReal) ^ a)⁻¹) * (c * (1 - (p : ENNReal)⁻¹)) := by
          ring
    _ = 1 * (c * (1 - (p : ENNReal)⁻¹)) := by rw [ENNReal.mul_inv_cancel hp0 hpt]
    _ = c * (1 - (p : ENNReal)⁻¹) := one_mul _

private lemma ofReal_inv_norm_pow_mul_unit (p a : ℕ) [Fact p.Prime] (u : (PadicInt p)ˣ) :
    ENNReal.ofReal (1 / ‖(p : PadicInt p) ^ a * (u : PadicInt p)‖) = (p : ENNReal) ^ a := by
  rw [padicInt_norm_pow_mul_unit p a u, zpow_neg, zpow_natCast, one_div, inv_inv,
    ENNReal.ofReal_pow (Nat.cast_nonneg p), ENNReal.ofReal_natCast]

private lemma measurableSet_nonzero_dvd (p : ℕ) [Fact p.Prime] {N : PadicInt p} (hN : N ≠ 0) :
    MeasurableSet {y : PadicInt p | y ≠ 0 ∧ y ∣ N} := by
  obtain ⟨G, uN, rfl⟩ := padicInt_exists_pow_mul_unit p hN
  have heq : {y : PadicInt p | y ≠ 0 ∧ y ∣ (p : PadicInt p) ^ G * (uN : PadicInt p)} =
      {y : PadicInt p | y ≠ 0 ∧ ‖(p : PadicInt p) ^ G * (uN : PadicInt p)‖ ≤ ‖y‖} := by
    ext y
    change (y ≠ 0 ∧ y ∣ _) ↔ (y ≠ 0 ∧ _ ≤ ‖y‖)
    refine and_congr_right fun hy0 => ?_
    obtain ⟨a, uy, rfl⟩ := padicInt_exists_pow_mul_unit p hy0
    rw [padicInt_pow_mul_unit_dvd_iff, padicInt_norm_pow_mul_unit, padicInt_norm_pow_mul_unit]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [zpow_le_zpow_iff_right₀ hp1]
    omega
  rw [heq]
  exact isOpen_ne.measurableSet.inter (isClosed_le continuous_const continuous_norm).measurableSet

theorem Ip_split_pos_eq (p k : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hk : 1 ≤ k) (hD : IsLocalQuadSplit p D) :
    localIpENN p k D = ENNReal.ofReal ((1 - (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹ ^ 2)) ∧
      localIp p k D = (1 - (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹ ^ 2) := by
  have hD_fund : D ∈ localFundDisc p := split_mem_localFundDisc p D hD
  have hD_ndvd : ¬ ((p : PadicInt p) ∣ D) := split_not_p_dvd p D hD
  have hy0_dvd : (p : PadicInt p) ∣ localY0 p k := p_dvd_localY0 p k hk
  obtain ⟨⟨θ, Θ, hmp_θ, _, hstar, hnorm_θ, _, _, _, _, _⟩, hshell_meas⟩ :=
    normFiberMeas_split hD
  have hnorm_alg := (localOrder_mem_iff p D hD_fund).1.2.2.2.2.2.1
  have hnorm_eq : ∀ w : localMaxOrder p D, localOrderNorm p D w = (θ w).1 * (θ w).2 := by
    intro w
    apply Subtype.ext
    have h1 : localQuadNorm (localOrderToAlg p D w) =
        ((localOrderNorm p D w : PadicInt p) : Padic p) := by
      rcases w with ⟨x₁, y₁⟩
      exact hnorm_alg x₁ y₁
    have h2 : localQuadNorm (localOrderToAlg p D w) =
        (((θ w).1 * (θ w).2 : PadicInt p) : Padic p) := by
      rw [hnorm_θ w, PadicInt.coe_mul]
    exact h1.symm.trans h2
  have hmeas_shell : ∀ j₁ j₂ : ℕ, MeasurableSet (splitShell θ j₁ j₂) := fun j₁ j₂ =>
    hmp_θ.measurable ((measurableSet_padicUnitShell p j₁).prod (measurableSet_padicUnitShell p j₂))
  have hnormFiber_shell : ∀ (j₁ j₂ : ℕ) (M : PadicInt p),
      M ≠ 0 → ‖M‖ = (p : ℝ) ^ (-((j₁ + j₂ : ℕ) : ℤ)) →
      normFiberMeas p D M (splitShell θ j₁ j₂) = 1 - (p : ENNReal)⁻¹ := by
    intro j₁ j₂ M hM hMnorm
    exact (hshell_meas θ j₁ j₂ (splitShell θ j₁ j₂) (splitShell_eq_prod θ j₁ j₂) M hM).1 hMnorm
  let ω₁ : PadicInt p := (θ ⟨0, 1⟩).1
  let ω₂ : PadicInt p := (θ ⟨0, 1⟩).2
  let y₀ : PadicInt p := localY0 p k
  have hθ_gamma : ∀ x₀ : PadicInt p,
      θ (localGamma p k D x₀) = (x₀ + y₀ * ω₁, x₀ + y₀ * ω₂) := by
    intro x₀
    have hdecomp : localGamma p k D x₀ =
        algebraMap (PadicInt p) (localMaxOrder p D) x₀ +
          y₀ • (⟨0, 1⟩ : localMaxOrder p D) := by
      ext <;> simp [localGamma, y₀]
    rw [hdecomp, map_add, AlgEquiv.commutes, map_smul]
    rfl
  have hN_gamma : ∀ x₀ : PadicInt p,
      localOrderNorm p D (localGamma p k D x₀) = (x₀ + y₀ * ω₁) * (x₀ + y₀ * ω₂) := by
    intro x₀
    rw [hnorm_eq, hθ_gamma]
  -- Helper: given x₀ with N(γ) ≠ 0 and valuations g₁, g₂, analyze the inner fiber measure
  have hinner_val : ∀ (x₀ y z : PadicInt p) {g₁ g₂ a b : ℕ} {uγ₁ uγ₂ uy uz : (PadicInt p)ˣ},
      (θ (localGamma p k D x₀)).1 = (p : PadicInt p) ^ g₁ * (uγ₁ : PadicInt p) →
      (θ (localGamma p k D x₀)).2 = (p : PadicInt p) ^ g₂ * (uγ₂ : PadicInt p) →
      y = (p : PadicInt p) ^ a * (uy : PadicInt p) →
      z = (p : PadicInt p) ^ b * (uz : PadicInt p) →
      localOrderNorm p D (localGamma p k D x₀) = y * z →
      (a + b = g₁ + g₂) ∧
      (∀ α₁ : localMaxOrder p D, localOrderNorm p D α₁ = y ^ 2 * z →
        ∃ (j₁ j₂ : ℕ) (ut₁ ut₂ : (PadicInt p)ˣ),
          (θ α₁).1 = (p : PadicInt p) ^ j₁ * (ut₁ : PadicInt p) ∧
          (θ α₁).2 = (p : PadicInt p) ^ j₂ * (ut₂ : PadicInt p) ∧
          j₁ + j₂ = 2 * a + b ∧
          (α₁ ∈ localFiberSet p k D (localGamma p k D x₀) y z ↔
            (a ≤ j₂ + g₁ ∧ a ≤ j₁ + g₂ ∧
             b ≤ j₁ + g₁ ∧ b ≤ j₂ + g₂ ∧ (j₁ + g₁ = b ∨ j₂ + g₂ = b) ∧
             2 * a ≤ j₂ + 2 * g₁ ∧ 2 * a ≤ j₁ + 2 * g₂ ∧
             (j₂ + 2 * g₁ = 2 * a ∨ j₁ + 2 * g₂ = 2 * a)))) := by
    intro x₀ y z g₁ g₂ a b uγ₁ uγ₂ uy uz hγ₁ hγ₂ hy hz hNyz
    have hab : a + b = g₁ + g₂ := by
      have heq : (p : PadicInt p) ^ (a + b) * ((uy * uz : (PadicInt p)ˣ) : PadicInt p) =
          (p : PadicInt p) ^ (g₁ + g₂) * ((uγ₁ * uγ₂ : (PadicInt p)ˣ) : PadicInt p) := by
        rw [← padicInt_pow_mul_unit_mul, ← padicInt_pow_mul_unit_mul,
          ← hy, ← hz, ← hγ₁, ← hγ₂, ← hnorm_eq, hNyz]
      exact padicInt_pow_mul_unit_inj p (a + b) (g₁ + g₂) (uy * uz) (uγ₁ * uγ₂) heq
    refine ⟨hab, fun α₁ hNα => ?_⟩
    have hM_eq : y ^ 2 * z =
        (p : PadicInt p) ^ (2 * a + b) * ((uy ^ 2 * uz : (PadicInt p)ˣ) : PadicInt p) := by
      rw [hy, hz, padicInt_pow_mul_unit_sq, padicInt_pow_mul_unit_mul]
    have hM_ne0 : y ^ 2 * z ≠ 0 := by
      rw [hM_eq]
      exact padicInt_pow_mul_unit_ne_zero p (2 * a + b) (uy ^ 2 * uz)
    have hprod_ne0 : (θ α₁).1 * (θ α₁).2 ≠ 0 := by
      rw [← hnorm_eq, hNα]
      exact hM_ne0
    obtain ⟨j₁, ut₁, ht₁⟩ := padicInt_exists_pow_mul_unit p (left_ne_zero_of_mul hprod_ne0)
    obtain ⟨j₂, ut₂, ht₂⟩ := padicInt_exists_pow_mul_unit p (right_ne_zero_of_mul hprod_ne0)
    have hj : j₁ + j₂ = 2 * a + b := by
      have heq : (p : PadicInt p) ^ (j₁ + j₂) * ((ut₁ * ut₂ : (PadicInt p)ˣ) : PadicInt p) =
          (p : PadicInt p) ^ (2 * a + b) * ((uy ^ 2 * uz : (PadicInt p)ˣ) : PadicInt p) := by
        rw [← padicInt_pow_mul_unit_mul, ← ht₁, ← ht₂, ← hnorm_eq, hNα, hM_eq]
      exact padicInt_pow_mul_unit_inj p (j₁ + j₂) (2 * a + b) (ut₁ * ut₂) (uy ^ 2 * uz) heq
    exact ⟨j₁, j₂, ut₁, ut₂, ht₁, ht₂, hj,
      mem_localFiberSet_iff_val hk hD_ndvd θ hstar (localGamma p k D x₀) α₁ y z
        hγ₁ hγ₂ hy hz ht₁ ht₂⟩
  -- Define the inner integral function matching localIpENN
  let innerFn : PadicInt p → ENNReal := fun x₀ =>
    open Classical in
    let γ : localMaxOrder p D := localGamma p k D x₀
    let Nγ : PadicInt p := localOrderNorm p D γ
    MeasureTheory.lintegral
      ((padicMeas p).restrict {y : PadicInt p | y ≠ 0 ∧ y ∣ Nγ})
      (fun y : PadicInt p =>
        if h : ∃ z : PadicInt p, Nγ = y * z then
          let z : PadicInt p := Classical.choose h
          ENNReal.ofReal (1 / ‖y‖) *
            normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D γ y z)
        else
          0)
  -- Case 1: x₀ ∈ padicUnitShell p 0 (i.e. p ∤ x₀)
  have hcase1 : ∀ x₀ ∈ padicUnitShell p 0,
      localOrderNorm p D (localGamma p k D x₀) ≠ 0 ∧
      innerFn x₀ = (1 - (p : ENNReal)⁻¹) * (1 - (p : ENNReal)⁻¹) := by
    intro x₀ hx₀
    have hndvd_x₀ : ¬ ((p : PadicInt p) ∣ x₀) := by
      rwa [padicInt_p_dvd_iff_not_mem_unitShell_zero, not_not]
    have hndvd1 : ¬ ((p : PadicInt p) ∣ (θ (localGamma p k D x₀)).1) := by
      rw [hθ_gamma]
      intro h
      exact hndvd_x₀ ((dvd_add_left (dvd_mul_of_dvd_left hy0_dvd ω₁)).mp h)
    have hndvd2 : ¬ ((p : PadicInt p) ∣ (θ (localGamma p k D x₀)).2) := by
      rw [hθ_gamma]
      intro h
      exact hndvd_x₀ ((dvd_add_left (dvd_mul_of_dvd_left hy0_dvd ω₂)).mp h)
    rw [padicInt_p_dvd_iff_not_mem_unitShell_zero, not_not, mem_padicUnitShell_iff] at hndvd1 hndvd2
    obtain ⟨uγ₁, hγ₁⟩ := hndvd1
    obtain ⟨uγ₂, hγ₂⟩ := hndvd2
    have hNγ_ne0 : localOrderNorm p D (localGamma p k D x₀) ≠ 0 := by
      rw [hnorm_eq, hγ₁, hγ₂]
      exact mul_ne_zero (padicInt_pow_mul_unit_ne_zero p 0 uγ₁)
        (padicInt_pow_mul_unit_ne_zero p 0 uγ₂)
    refine ⟨hNγ_ne0, ?_⟩
    have hset_eq : {y : PadicInt p | y ≠ 0 ∧ y ∣ localOrderNorm p D (localGamma p k D x₀)} =
        padicUnitShell p 0 := by
      ext y
      rw [mem_padicUnitShell_iff]
      change (y ≠ 0 ∧ y ∣ _) ↔ ∃ u : (PadicInt p)ˣ, y = (p : PadicInt p) ^ 0 * (u : PadicInt p)
      have hN_unit : localOrderNorm p D (localGamma p k D x₀) =
          (p : PadicInt p) ^ 0 * ((uγ₁ * uγ₂ : (PadicInt p)ˣ) : PadicInt p) := by
        rw [hnorm_eq, hγ₁, hγ₂, padicInt_pow_mul_unit_mul]
      constructor
      · rintro ⟨hy0, hdvd⟩
        obtain ⟨a, uy, rfl⟩ := padicInt_exists_pow_mul_unit p hy0
        rw [hN_unit, padicInt_pow_mul_unit_dvd_iff] at hdvd
        have ha0 : a = 0 := by omega
        subst ha0
        exact ⟨uy, rfl⟩
      · rintro ⟨uy, rfl⟩
        refine ⟨padicInt_pow_mul_unit_ne_zero p 0 uy, ?_⟩
        rw [hN_unit, padicInt_pow_mul_unit_dvd_iff]
    dsimp only [innerFn]
    rw [hset_eq]
    have hcongr : ∀ y ∈ padicUnitShell p 0,
        (open Classical in
          if h : ∃ z : PadicInt p, localOrderNorm p D (localGamma p k D x₀) = y * z then
            let z : PadicInt p := Classical.choose h
            ENNReal.ofReal (1 / ‖y‖) *
              normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D (localGamma p k D x₀) y z)
          else 0) = (p : ENNReal) ^ 0 * (1 - (p : ENNReal)⁻¹) := by
      intro y hy_mem
      have hy_dvd : ∃ z : PadicInt p, localOrderNorm p D (localGamma p k D x₀) = y * z :=
        (hset_eq.symm ▸ hy_mem).2
      rw [dif_pos hy_dvd]
      dsimp only
      set z : PadicInt p := Classical.choose hy_dvd
      have hz_eq : localOrderNorm p D (localGamma p k D x₀) = y * z :=
        Classical.choose_spec hy_dvd
      have hz0 : z ≠ 0 := fun h => by rw [h, mul_zero] at hz_eq; exact hNγ_ne0 hz_eq
      rw [mem_padicUnitShell_iff] at hy_mem
      obtain ⟨uy, hy_eq⟩ := hy_mem
      obtain ⟨b, uz, hz_u⟩ := padicInt_exists_pow_mul_unit p hz0
      obtain ⟨hab, hα⟩ := hinner_val x₀ y z hγ₁ hγ₂ hy_eq hz_u hz_eq
      have hb0 : b = 0 := by omega
      have hz_u0 : z = (p : PadicInt p) ^ 0 * (uz : PadicInt p) := by rw [← hb0]; exact hz_u
      have hfib_eq : normFiberMeas p D (y ^ 2 * z)
          (localFiberSet p k D (localGamma p k D x₀) y z) =
          normFiberMeas p D (y ^ 2 * z) (splitShell θ 0 0) := by
        apply normFiberMeas_congr_on_norm p D hD_fund
        intro α₁ hNα
        obtain ⟨j₁, j₂, ut₁, ut₂, ht₁, ht₂, hj, hiff⟩ := hα α₁ hNα
        rw [hiff, mem_splitShell_iff, mem_padicUnitShell_iff, mem_padicUnitShell_iff]
        have hj1 : j₁ = 0 := by omega
        have hj2 : j₂ = 0 := by omega
        exact ⟨fun _ => ⟨⟨ut₁, by rw [← hj1]; exact ht₁⟩, ⟨ut₂, by rw [← hj2]; exact ht₂⟩⟩,
          fun _ => by omega⟩
      have hM_eq : y ^ 2 * z =
          (p : PadicInt p) ^ (0 + 0) * ((uy ^ 2 * uz : (PadicInt p)ˣ) : PadicInt p) := by
        rw [hy_eq, hz_u0, padicInt_pow_mul_unit_sq, padicInt_pow_mul_unit_mul]
      rw [hfib_eq, hnormFiber_shell 0 0 (y ^ 2 * z)
        (by rw [hM_eq]; exact padicInt_pow_mul_unit_ne_zero p 0 (uy ^ 2 * uz))
        (by rw [hM_eq]; exact padicInt_norm_pow_mul_unit p 0 (uy ^ 2 * uz)),
        hy_eq, ofReal_inv_norm_pow_mul_unit]
    rw [MeasureTheory.setLIntegral_congr_fun (measurableSet_padicUnitShell p 0) hcongr,
      MeasureTheory.setLIntegral_const, shell_contribution_eq]
  -- Case 2: p ∣ x₀ and N(γ) ≠ 0
  have hcase2 : ∀ x₀ : PadicInt p, (p : PadicInt p) ∣ x₀ →
      localOrderNorm p D (localGamma p k D x₀) ≠ 0 →
      innerFn x₀ = 2 * ((1 - (p : ENNReal)⁻¹) * (1 - (p : ENNReal)⁻¹)) := by
    intro x₀ hx₀_dvd hNγ_ne0
    have hprod_ne0 : (θ (localGamma p k D x₀)).1 * (θ (localGamma p k D x₀)).2 ≠ 0 := by
      rwa [← hnorm_eq]
    obtain ⟨g₁, uγ₁, hγ₁⟩ := padicInt_exists_pow_mul_unit p (left_ne_zero_of_mul hprod_ne0)
    obtain ⟨g₂, uγ₂, hγ₂⟩ := padicInt_exists_pow_mul_unit p (right_ne_zero_of_mul hprod_ne0)
    have hg₁ : 1 ≤ g₁ := by
      rw [← padicInt_p_dvd_pow_mul_unit_iff p g₁ uγ₁, ← hγ₁, hθ_gamma]
      exact dvd_add hx₀_dvd (dvd_mul_of_dvd_left hy0_dvd ω₁)
    have hg₂ : 1 ≤ g₂ := by
      rw [← padicInt_p_dvd_pow_mul_unit_iff p g₂ uγ₂, ← hγ₂, hθ_gamma]
      exact dvd_add hx₀_dvd (dvd_mul_of_dvd_left hy0_dvd ω₂)
    have hNγ_fac : localOrderNorm p D (localGamma p k D x₀) =
        (p : PadicInt p) ^ (g₁ + g₂) * ((uγ₁ * uγ₂ : (PadicInt p)ˣ) : PadicInt p) := by
      rw [hnorm_eq, hγ₁, hγ₂, padicInt_pow_mul_unit_mul]
    have hsub_of_le : ∀ r : ℕ, r ≤ g₁ + g₂ →
        padicUnitShell p r ⊆
          {y : PadicInt p | y ≠ 0 ∧ y ∣ localOrderNorm p D (localGamma p k D x₀)} := by
      intro r hr y hy
      rw [mem_padicUnitShell_iff] at hy
      obtain ⟨uy, rfl⟩ := hy
      refine ⟨padicInt_pow_mul_unit_ne_zero p r uy, ?_⟩
      rw [hNγ_fac, padicInt_pow_mul_unit_dvd_iff]
      exact hr
    have hT_meas : MeasurableSet
        {y : PadicInt p | y ≠ 0 ∧ y ∣ localOrderNorm p D (localGamma p k D x₀)} :=
      measurableSet_nonzero_dvd p hNγ_ne0
    let yIntegrand : PadicInt p → ENNReal := fun y =>
      open Classical in
      if h : ∃ z : PadicInt p, localOrderNorm p D (localGamma p k D x₀) = y * z then
        let z : PadicInt p := Classical.choose h
        ENNReal.ofReal (1 / ‖y‖) *
          normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D (localGamma p k D x₀) y z)
      else 0
    have hyIntegrand_zero : ∀ y : PadicInt p, y ≠ 0 →
        y ∣ localOrderNorm p D (localGamma p k D x₀) →
        y ∉ padicUnitShell p g₁ → y ∉ padicUnitShell p g₂ → yIntegrand y = 0 := by
      intro y hy0 hy_dvd hng1 hng2
      have hy_dvd' : ∃ z : PadicInt p, localOrderNorm p D (localGamma p k D x₀) = y * z :=
        hy_dvd
      dsimp only [yIntegrand]
      rw [dif_pos hy_dvd']
      set z : PadicInt p := Classical.choose hy_dvd'
      have hz_eq : localOrderNorm p D (localGamma p k D x₀) = y * z :=
        Classical.choose_spec hy_dvd'
      have hz0 : z ≠ 0 := fun h => by rw [h, mul_zero] at hz_eq; exact hNγ_ne0 hz_eq
      obtain ⟨a, uy, hy_u⟩ := padicInt_exists_pow_mul_unit p hy0
      obtain ⟨b, uz, hz_u⟩ := padicInt_exists_pow_mul_unit p hz0
      have ha_ne1 : a ≠ g₁ := fun h => hng1 (by rw [mem_padicUnitShell_iff, ← h]; exact ⟨uy, hy_u⟩)
      have ha_ne2 : a ≠ g₂ := fun h => hng2 (by rw [mem_padicUnitShell_iff, ← h]; exact ⟨uy, hy_u⟩)
      obtain ⟨hab, hα⟩ := hinner_val x₀ y z hγ₁ hγ₂ hy_u hz_u hz_eq
      have hfib_empty : normFiberMeas p D (y ^ 2 * z)
          (localFiberSet p k D (localGamma p k D x₀) y z) =
          normFiberMeas p D (y ^ 2 * z) ∅ := by
        apply normFiberMeas_congr_on_norm p D hD_fund
        intro α₁ hNα
        obtain ⟨j₁, j₂, _, _, _, _, hj, hiff⟩ := hα α₁ hNα
        rw [hiff]
        simp only [Set.mem_empty_iff_false, iff_false]
        omega
      rw [hfib_empty, normFiberMeas_empty, mul_zero]
    by_cases hgg : g₁ = g₂
    · -- Subcase 2a: g₁ = g₂
      have hred : innerFn x₀ =
          MeasureTheory.lintegral ((padicMeas p).restrict (padicUnitShell p g₁)) yIntegrand :=
        setLIntegral_eq_of_eq_zero_diff (hsub_of_le g₁ (by omega))
          (measurableSet_padicUnitShell p g₁) hT_meas
          (fun y hy hny => hyIntegrand_zero y hy.1 hy.2 hny (by rw [← hgg]; exact hny))
      have hval_on : ∀ y ∈ padicUnitShell p g₁,
          yIntegrand y = (p : ENNReal) ^ g₁ * (2 * (1 - (p : ENNReal)⁻¹)) := by
        intro y hy_mem
        have hy_dvd : ∃ z : PadicInt p, localOrderNorm p D (localGamma p k D x₀) = y * z :=
          (hsub_of_le g₁ (by omega) hy_mem).2
        dsimp only [yIntegrand]
        rw [dif_pos hy_dvd]
        set z : PadicInt p := Classical.choose hy_dvd
        have hz_eq : localOrderNorm p D (localGamma p k D x₀) = y * z :=
          Classical.choose_spec hy_dvd
        have hz0 : z ≠ 0 := fun h => by rw [h, mul_zero] at hz_eq; exact hNγ_ne0 hz_eq
        rw [mem_padicUnitShell_iff] at hy_mem
        obtain ⟨uy, hy_u⟩ := hy_mem
        obtain ⟨b, uz, hz_u⟩ := padicInt_exists_pow_mul_unit p hz0
        obtain ⟨hab, hα⟩ := hinner_val x₀ y z hγ₁ hγ₂ hy_u hz_u hz_eq
        have hb : b = g₁ := by omega
        have hz_ug : z = (p : PadicInt p) ^ g₁ * (uz : PadicInt p) := by rw [← hb]; exact hz_u
        have hfib_eq : normFiberMeas p D (y ^ 2 * z)
            (localFiberSet p k D (localGamma p k D x₀) y z) =
            normFiberMeas p D (y ^ 2 * z)
              (splitShell θ (3 * g₁) 0 ∪ splitShell θ 0 (3 * g₁)) := by
          apply normFiberMeas_congr_on_norm p D hD_fund
          intro α₁ hNα
          obtain ⟨j₁, j₂, ut₁, ut₂, ht₁, ht₂, hj, hiff⟩ := hα α₁ hNα
          rw [hiff]
          simp only [Set.mem_union, mem_splitShell_iff, mem_padicUnitShell_iff]
          constructor
          · intro hc
            have hcases : (j₁ = 3 * g₁ ∧ j₂ = 0) ∨ (j₁ = 0 ∧ j₂ = 3 * g₁) := by omega
            rcases hcases with ⟨ej1, ej2⟩ | ⟨ej1, ej2⟩
            · left; exact ⟨⟨ut₁, by rw [← ej1]; exact ht₁⟩, ⟨ut₂, by rw [← ej2]; exact ht₂⟩⟩
            · right; exact ⟨⟨ut₁, by rw [← ej1]; exact ht₁⟩, ⟨ut₂, by rw [← ej2]; exact ht₂⟩⟩
          · rintro (⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ | ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩)
            · have e1 := padicInt_pow_mul_unit_inj p j₁ (3 * g₁) ut₁ v₁ (ht₁.symm.trans hv₁)
              have e2 := padicInt_pow_mul_unit_inj p j₂ 0 ut₂ v₂ (ht₂.symm.trans hv₂)
              omega
            · have e1 := padicInt_pow_mul_unit_inj p j₁ 0 ut₁ v₁ (ht₁.symm.trans hv₁)
              have e2 := padicInt_pow_mul_unit_inj p j₂ (3 * g₁) ut₂ v₂ (ht₂.symm.trans hv₂)
              omega
        have hdisj : Disjoint (splitShell θ (3 * g₁) 0) (splitShell θ 0 (3 * g₁)) := by
          rw [Set.disjoint_left]
          intro α h1 h2
          exact (Set.disjoint_left.mp (padicUnitShell_disjoint p (by omega : 3 * g₁ ≠ 0)))
            h1.1 h2.1
        have hM_eq : y ^ 2 * z =
            (p : PadicInt p) ^ (3 * g₁) * ((uy ^ 2 * uz : (PadicInt p)ˣ) : PadicInt p) := by
          rw [hy_u, hz_ug, padicInt_pow_mul_unit_sq, padicInt_pow_mul_unit_mul,
            show 2 * g₁ + g₁ = 3 * g₁ by omega]
        have hM_ne0 : y ^ 2 * z ≠ 0 := by
          rw [hM_eq]; exact padicInt_pow_mul_unit_ne_zero p (3 * g₁) (uy ^ 2 * uz)
        have hM_norm : ‖y ^ 2 * z‖ = (p : ℝ) ^ (-((3 * g₁ : ℕ) : ℤ)) := by
          rw [hM_eq]; exact padicInt_norm_pow_mul_unit p (3 * g₁) (uy ^ 2 * uz)
        rw [hfib_eq, normFiberMeas_union_two p D hD_fund _ _ _
          (hmeas_shell (3 * g₁) 0) (hmeas_shell 0 (3 * g₁)) hdisj,
          hnormFiber_shell (3 * g₁) 0 _ hM_ne0 (by simpa using hM_norm),
          hnormFiber_shell 0 (3 * g₁) _ hM_ne0 (by simpa using hM_norm),
          ← two_mul, hy_u, ofReal_inv_norm_pow_mul_unit]
      rw [hred, MeasureTheory.setLIntegral_congr_fun (measurableSet_padicUnitShell p g₁) hval_on,
        MeasureTheory.setLIntegral_const, shell_contribution_eq, mul_assoc]
    · -- Subcase 2b: g₁ ≠ g₂
      have hS_sub : padicUnitShell p g₁ ∪ padicUnitShell p g₂ ⊆
          {y : PadicInt p | y ≠ 0 ∧ y ∣ localOrderNorm p D (localGamma p k D x₀)} :=
        Set.union_subset (hsub_of_le g₁ (by omega)) (hsub_of_le g₂ (by omega))
      have hred : innerFn x₀ =
          MeasureTheory.lintegral
            ((padicMeas p).restrict (padicUnitShell p g₁ ∪ padicUnitShell p g₂)) yIntegrand :=
        setLIntegral_eq_of_eq_zero_diff hS_sub
          ((measurableSet_padicUnitShell p g₁).union (measurableSet_padicUnitShell p g₂))
          hT_meas
          (fun y hy hny => by
            rw [Set.mem_union, not_or] at hny
            exact hyIntegrand_zero y hy.1 hy.2 hny.1 hny.2)
      have hval1 : ∀ y ∈ padicUnitShell p g₁,
          yIntegrand y = (p : ENNReal) ^ g₁ * (1 - (p : ENNReal)⁻¹) := by
        intro y hy_mem
        have hy_dvd : ∃ z : PadicInt p, localOrderNorm p D (localGamma p k D x₀) = y * z :=
          (hsub_of_le g₁ (by omega) hy_mem).2
        dsimp only [yIntegrand]
        rw [dif_pos hy_dvd]
        set z : PadicInt p := Classical.choose hy_dvd
        have hz_eq : localOrderNorm p D (localGamma p k D x₀) = y * z :=
          Classical.choose_spec hy_dvd
        have hz0 : z ≠ 0 := fun h => by rw [h, mul_zero] at hz_eq; exact hNγ_ne0 hz_eq
        rw [mem_padicUnitShell_iff] at hy_mem
        obtain ⟨uy, hy_u⟩ := hy_mem
        obtain ⟨b, uz, hz_u⟩ := padicInt_exists_pow_mul_unit p hz0
        obtain ⟨hab, hα⟩ := hinner_val x₀ y z hγ₁ hγ₂ hy_u hz_u hz_eq
        have hb : b = g₂ := by omega
        have hz_ug : z = (p : PadicInt p) ^ g₂ * (uz : PadicInt p) := by rw [← hb]; exact hz_u
        have hfib_eq : normFiberMeas p D (y ^ 2 * z)
            (localFiberSet p k D (localGamma p k D x₀) y z) =
            normFiberMeas p D (y ^ 2 * z) (splitShell θ (2 * g₁ + g₂) 0) := by
          apply normFiberMeas_congr_on_norm p D hD_fund
          intro α₁ hNα
          obtain ⟨j₁, j₂, ut₁, ut₂, ht₁, ht₂, hj, hiff⟩ := hα α₁ hNα
          rw [hiff, mem_splitShell_iff, mem_padicUnitShell_iff, mem_padicUnitShell_iff]
          constructor
          · intro hc
            have hj1 : j₁ = 2 * g₁ + g₂ := by omega
            have hj2 : j₂ = 0 := by omega
            exact ⟨⟨ut₁, by rw [← hj1]; exact ht₁⟩, ⟨ut₂, by rw [← hj2]; exact ht₂⟩⟩
          · rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
            have e1 := padicInt_pow_mul_unit_inj p j₁ (2 * g₁ + g₂) ut₁ v₁ (ht₁.symm.trans hv₁)
            have e2 := padicInt_pow_mul_unit_inj p j₂ 0 ut₂ v₂ (ht₂.symm.trans hv₂)
            omega
        have hM_eq : y ^ 2 * z =
            (p : PadicInt p) ^ (2 * g₁ + g₂) * ((uy ^ 2 * uz : (PadicInt p)ˣ) : PadicInt p) := by
          rw [hy_u, hz_ug, padicInt_pow_mul_unit_sq, padicInt_pow_mul_unit_mul]
        rw [hfib_eq, hnormFiber_shell (2 * g₁ + g₂) 0 _
          (by rw [hM_eq]; exact padicInt_pow_mul_unit_ne_zero p (2 * g₁ + g₂) (uy ^ 2 * uz))
          (by rw [hM_eq, add_zero]; exact padicInt_norm_pow_mul_unit p (2 * g₁ + g₂) (uy ^ 2 * uz)),
          hy_u, ofReal_inv_norm_pow_mul_unit]
      have hval2 : ∀ y ∈ padicUnitShell p g₂,
          yIntegrand y = (p : ENNReal) ^ g₂ * (1 - (p : ENNReal)⁻¹) := by
        intro y hy_mem
        have hy_dvd : ∃ z : PadicInt p, localOrderNorm p D (localGamma p k D x₀) = y * z :=
          (hsub_of_le g₂ (by omega) hy_mem).2
        dsimp only [yIntegrand]
        rw [dif_pos hy_dvd]
        set z : PadicInt p := Classical.choose hy_dvd
        have hz_eq : localOrderNorm p D (localGamma p k D x₀) = y * z :=
          Classical.choose_spec hy_dvd
        have hz0 : z ≠ 0 := fun h => by rw [h, mul_zero] at hz_eq; exact hNγ_ne0 hz_eq
        rw [mem_padicUnitShell_iff] at hy_mem
        obtain ⟨uy, hy_u⟩ := hy_mem
        obtain ⟨b, uz, hz_u⟩ := padicInt_exists_pow_mul_unit p hz0
        obtain ⟨hab, hα⟩ := hinner_val x₀ y z hγ₁ hγ₂ hy_u hz_u hz_eq
        have hb : b = g₁ := by omega
        have hz_ug : z = (p : PadicInt p) ^ g₁ * (uz : PadicInt p) := by rw [← hb]; exact hz_u
        have hfib_eq : normFiberMeas p D (y ^ 2 * z)
            (localFiberSet p k D (localGamma p k D x₀) y z) =
            normFiberMeas p D (y ^ 2 * z) (splitShell θ 0 (g₁ + 2 * g₂)) := by
          apply normFiberMeas_congr_on_norm p D hD_fund
          intro α₁ hNα
          obtain ⟨j₁, j₂, ut₁, ut₂, ht₁, ht₂, hj, hiff⟩ := hα α₁ hNα
          rw [hiff, mem_splitShell_iff, mem_padicUnitShell_iff, mem_padicUnitShell_iff]
          constructor
          · intro hc
            have hj1 : j₁ = 0 := by omega
            have hj2 : j₂ = g₁ + 2 * g₂ := by omega
            exact ⟨⟨ut₁, by rw [← hj1]; exact ht₁⟩, ⟨ut₂, by rw [← hj2]; exact ht₂⟩⟩
          · rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
            have e1 := padicInt_pow_mul_unit_inj p j₁ 0 ut₁ v₁ (ht₁.symm.trans hv₁)
            have e2 := padicInt_pow_mul_unit_inj p j₂ (g₁ + 2 * g₂) ut₂ v₂ (ht₂.symm.trans hv₂)
            omega
        have hM_eq : y ^ 2 * z =
            (p : PadicInt p) ^ (g₁ + 2 * g₂) * ((uy ^ 2 * uz : (PadicInt p)ˣ) : PadicInt p) := by
          rw [hy_u, hz_ug, padicInt_pow_mul_unit_sq, padicInt_pow_mul_unit_mul,
            add_comm (2 * g₂) g₁]
        rw [hfib_eq, hnormFiber_shell 0 (g₁ + 2 * g₂) _
          (by rw [hM_eq]; exact padicInt_pow_mul_unit_ne_zero p (g₁ + 2 * g₂) (uy ^ 2 * uz))
          (by rw [hM_eq, zero_add]; exact padicInt_norm_pow_mul_unit p (g₁ + 2 * g₂) (uy ^ 2 * uz)),
          hy_u, ofReal_inv_norm_pow_mul_unit]
      rw [hred, MeasureTheory.Measure.restrict_union (padicUnitShell_disjoint p hgg)
          (measurableSet_padicUnitShell p g₂),
        MeasureTheory.lintegral_add_measure,
        MeasureTheory.setLIntegral_congr_fun (measurableSet_padicUnitShell p g₁) hval1,
        MeasureTheory.setLIntegral_congr_fun (measurableSet_padicUnitShell p g₂) hval2,
        MeasureTheory.setLIntegral_const, MeasureTheory.setLIntegral_const,
        shell_contribution_eq, shell_contribution_eq, two_mul]
  -- Evaluate the outer integral over x₀
  let A₀ : Set (PadicInt p) := padicUnitShell p 0
  let A₁ : Set (PadicInt p) :=
    {x₀ : PadicInt p | (p : PadicInt p) ∣ x₀ ∧ localOrderNorm p D (localGamma p k D x₀) ≠ 0}
  have hA₀_meas : MeasurableSet A₀ := measurableSet_padicUnitShell p 0
  have hA₁_eq : A₁ = {x₀ : PadicInt p | (p : PadicInt p) ∣ x₀} \
      ({-(y₀ * ω₁), -(y₀ * ω₂)} : Set (PadicInt p)) := by
    ext x₀
    change ((p : PadicInt p) ∣ x₀ ∧ localOrderNorm p D (localGamma p k D x₀) ≠ 0) ↔
      ((p : PadicInt p) ∣ x₀ ∧ x₀ ∉ ({-(y₀ * ω₁), -(y₀ * ω₂)} : Set (PadicInt p)))
    refine and_congr_right fun _ => ?_
    rw [hN_gamma, ne_eq, mul_eq_zero]
    simp [add_eq_zero_iff_eq_neg]
  have hpdvd_meas : MeasurableSet {x₀ : PadicInt p | (p : PadicInt p) ∣ x₀} := by
    have : {x₀ : PadicInt p | (p : PadicInt p) ∣ x₀} = (padicUnitShell p 0)ᶜ := by
      ext x₀; exact padicInt_p_dvd_iff_not_mem_unitShell_zero p x₀
    rw [this]
    exact (measurableSet_padicUnitShell p 0).compl
  have hroots_meas : MeasurableSet ({-(y₀ * ω₁), -(y₀ * ω₂)} : Set (PadicInt p)) :=
    (measurableSet_singleton _).insert _
  have hA₁_meas : MeasurableSet A₁ := by
    rw [hA₁_eq]
    exact hpdvd_meas.diff hroots_meas
  have hroots_null : padicMeas p ({-(y₀ * ω₁), -(y₀ * ω₂)} : Set (PadicInt p)) = 0 := by
    refine le_antisymm ?_ zero_le
    calc
      padicMeas p ({-(y₀ * ω₁), -(y₀ * ω₂)} : Set (PadicInt p))
          = padicMeas p ({-(y₀ * ω₁)} ∪ {-(y₀ * ω₂)}) := by rw [Set.insert_eq]
      _ ≤ padicMeas p {-(y₀ * ω₁)} + padicMeas p {-(y₀ * ω₂)} :=
          MeasureTheory.measure_union_le _ _
      _ = 0 := by rw [padicMeas_singleton, padicMeas_singleton, add_zero]
  have hA₁_meas_val : padicMeas p A₁ = (p : ENNReal)⁻¹ := by
    rw [hA₁_eq, MeasureTheory.measure_sdiff_null hroots_null, padicMeas_p_dvd p]
  have hA₀_meas_val : padicMeas p A₀ = 1 - (p : ENNReal)⁻¹ := by
    rw [padicMeas_padicUnitShell p 0, pow_zero, inv_one, one_mul]
  have houter_union : {x₀ : PadicInt p | localOrderNorm p D (localGamma p k D x₀) ≠ 0} =
      A₀ ∪ A₁ := by
    ext x₀
    change localOrderNorm p D (localGamma p k D x₀) ≠ 0 ↔
      x₀ ∈ padicUnitShell p 0 ∨
        ((p : PadicInt p) ∣ x₀ ∧ localOrderNorm p D (localGamma p k D x₀) ≠ 0)
    by_cases hx₀ : x₀ ∈ padicUnitShell p 0
    · simp only [hx₀, true_or, iff_true]
      exact (hcase1 x₀ hx₀).1
    · have hdvd : (p : PadicInt p) ∣ x₀ :=
        (padicInt_p_dvd_iff_not_mem_unitShell_zero p x₀).mpr hx₀
      simp [hx₀, hdvd]
  have hA_disj : Disjoint A₀ A₁ := by
    rw [Set.disjoint_left]
    intro x₀ h0 h1
    exact ((padicInt_p_dvd_iff_not_mem_unitShell_zero p x₀).mp h1.1) h0
  have hIp_enn : localIpENN p k D =
      ((1 - (p : ENNReal)⁻¹) * (1 - (p : ENNReal)⁻¹)) * (1 - (p : ENNReal)⁻¹) +
        (2 * ((1 - (p : ENNReal)⁻¹) * (1 - (p : ENNReal)⁻¹))) * (p : ENNReal)⁻¹ := by
    change MeasureTheory.lintegral
        ((padicMeas p).restrict {x₀ : PadicInt p | localOrderNorm p D (localGamma p k D x₀) ≠ 0})
        innerFn = _
    rw [houter_union, MeasureTheory.Measure.restrict_union hA_disj hA₁_meas,
      MeasureTheory.lintegral_add_measure,
      MeasureTheory.setLIntegral_congr_fun hA₀_meas (fun x₀ hx₀ => (hcase1 x₀ hx₀).2),
      MeasureTheory.setLIntegral_congr_fun hA₁_meas (fun x₀ hx₀ => hcase2 x₀ hx₀.1 hx₀.2),
      MeasureTheory.setLIntegral_const, MeasureTheory.setLIntegral_const,
      hA₀_meas_val, hA₁_meas_val]
  -- Convert ENNReal expression to ENNReal.ofReal
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hq_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hq_le1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h1mq_nonneg : (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by linarith
  have hq_enn : (p : ENNReal)⁻¹ = ENNReal.ofReal (p : ℝ)⁻¹ := by
    rw [← ENNReal.ofReal_natCast p, ENNReal.ofReal_inv_of_pos hp_pos]
  have h1mq_enn : 1 - (p : ENNReal)⁻¹ = ENNReal.ofReal (1 - (p : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_one, hq_enn, ← ENNReal.ofReal_sub 1 hq_nonneg]
  have hfinal_enn : localIpENN p k D =
      ENNReal.ofReal ((1 - (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹ ^ 2)) := by
    rw [hIp_enn, h1mq_enn, hq_enn]
    have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
    rw [h2,
      ← ENNReal.ofReal_mul h1mq_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg h1mq_nonneg h1mq_nonneg),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (mul_nonneg h1mq_nonneg h1mq_nonneg)),
      ← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg h1mq_nonneg h1mq_nonneg) h1mq_nonneg)
        (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1mq_nonneg h1mq_nonneg)) hq_nonneg)]
    congr 1
    ring
  refine ⟨hfinal_enn, ?_⟩
  rw [localIp, hfinal_enn, ENNReal.toReal_ofReal]
  have h1mq2_nonneg : (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ ^ 2 := by nlinarith
  exact mul_nonneg h1mq_nonneg h1mq2_nonneg

end Cl3DhN2Lattice
end
