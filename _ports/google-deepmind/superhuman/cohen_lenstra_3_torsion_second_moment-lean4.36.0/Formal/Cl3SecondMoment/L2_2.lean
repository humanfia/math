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
import Formal.Cl3SecondMoment.L2_succ_minima_attained
import Formal.Cl3SecondMoment.L2_minkowski_second
import Formal.Cl3SecondMoment.L2_cross_polytope_vol
import Formal.Cl3SecondMoment.L2_2a
import Formal.Cl3SecondMoment.L2_2b
import Formal.Cl3SecondMoment.L2_2c

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma zsmul_eq_rsmul (k : ℤ) (v : Fin 3 → ℝ) : k • v = (k : ℝ) • v := by
  ext j
  simp

private lemma natAbs_cast_eq_abs (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  rcases Int.natAbs_eq n with h | h
  · conv_rhs => rw [h]
    simp
  · conv_rhs => rw [h]
    simp

private lemma int_div_mod_fin (z : ℤ) {I : ℕ} (hI : 1 ≤ I) :
    ∃ (c : ℤ) (a : Fin I), (I : ℤ) * c + (a.1 : ℤ) = z := by
  by_cases hz : 0 ≤ z
  · let n : ℕ := z.toNat
    have hn : (n : ℤ) = z := Int.toNat_of_nonneg hz
    have hdm : I * (n / I) + n % I = n := Nat.div_add_mod n I
    refine ⟨(n / I : ℕ), ⟨n % I, Nat.mod_lt n (by omega)⟩, ?_⟩
    rw [← hn]
    exact_mod_cast hdm
  · push Not at hz
    let n : ℕ := (-z).toNat
    have hn : (n : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have hdm : I * (n / I) + n % I = n := Nat.div_add_mod n I
    have hmod_lt : n % I < I := Nat.mod_lt n (by omega)
    by_cases hm : n % I = 0
    · refine ⟨-((n / I : ℕ) : ℤ), ⟨0, by omega⟩, ?_⟩
      have hdmZ : (I : ℤ) * (n / I : ℕ) = (n : ℤ) := by
        have : I * (n / I) = n := by omega
        exact_mod_cast this
      simp only [Nat.cast_zero, add_zero]
      linarith
    · refine ⟨-((n / I + 1 : ℕ) : ℤ), ⟨I - n % I, by omega⟩, ?_⟩
      have hdmZ : (I : ℤ) * (n / I : ℕ) + (n % I : ℕ) = (n : ℤ) := by exact_mod_cast hdm
      have hsub : ((I - n % I : ℕ) : ℤ) = (I : ℤ) - (n % I : ℕ) := by omega
      rw [hsub]
      push_cast
      linarith

private lemma combine_bound_case3_Q1 {C V : ℝ}
    (hC : (61000000 : ℝ) ≤ C) (hV : 0 ≤ V) :
    216 * (279936 * V) ≤ C * (1 + V) := by
  nlinarith

private lemma combine_bound_case3_Q7 {C₀ C A B : ℝ}
    (hC₀ : 0 < C₀) (hC : 2400000 * C₀ ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    216 * (C₀ * (A + 10800 * B)) ≤ C * (A + B) := by
  nlinarith

private lemma det_map_intCast {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (M.map (Int.castRingHom R)).det = (M.det : R) := by
  simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (Int.castRingHom R) M).symm

private lemma det_of_linearIndependent_ne_zero {b : Fin 3 → (Fin 3 → ℝ)}
    (hb : LinearIndependent ℝ b) :
    (Matrix.of b).det ≠ 0 := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v j => ∑ i : Fin 3, v i * b i j
      map_add' := fun v w => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hsum : ∑ i : Fin 3, v i • b i = 0 := by
      ext j
      simpa [L, Finset.sum_apply] using congrFun hv j
    ext i
    exact Fintype.linearIndependent_iff.mp hb v hsum i
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => e.symm (Pi.single i 1) j
  have hmul : A * Matrix.of b = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : L (e.symm (Pi.single i 1)) = Pi.single i 1 := e.apply_symm_apply _
    have h2 := congrFun h1 k
    simpa [A, L, Pi.single_apply, eq_comm] using h2
  intro hdet0
  have h1 : (A * Matrix.of b).det = 1 := by rw [hmul, Matrix.det_one]
  rw [Matrix.det_mul, hdet0, mul_zero] at h1
  exact zero_ne_one h1

private lemma latticeCovolume_eq_abs_det
    (Λ : Submodule ℤ (Fin 3 → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (f : Module.Basis (Fin 3) ℤ Λ) :
    latticeCovolume Λ = |Matrix.det (Matrix.of (fun i : Fin 3 => (f i : Fin 3 → ℝ)))| := by
  rw [latticeCovolume, ZLattice.covolume_eq_det Λ f]
  simp [Function.comp_def]

private lemma prim_vecs_on_line_eq_or_neg
    {v : Fin 3 → ℝ}
    {u u' : Fin 3 → ℤ} (hu : IsPrimVec u) (hu' : IsPrimVec u')
    (hu_mem : (fun i => (u i : ℝ)) ∈ Submodule.span ℝ ({v} : Set (Fin 3 → ℝ)))
    (hu'_mem : (fun i => (u' i : ℝ)) ∈ Submodule.span ℝ ({v} : Set (Fin 3 → ℝ))) :
    u' = u ∨ u' = -u := by
  rcases Submodule.mem_span_singleton.mp hu_mem with ⟨t, ht⟩
  rcases Submodule.mem_span_singleton.mp hu'_mem with ⟨t', ht'⟩
  have hu_ne : u ≠ 0 := by
    intro h0
    have : Finset.gcd Finset.univ (fun i : Fin 3 => (u i).natAbs) = 0 := by
      rw [Finset.gcd_eq_zero_iff]
      intro i _
      simp [h0]
    rw [IsPrimVec, this] at hu
    exact zero_ne_one hu
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, u i₀ ≠ 0 := Function.ne_iff.mp hu_ne
  have hcross : ∀ j : Fin 3, u i₀ * u' j = u' i₀ * u j := by
    intro j
    have h1 : (u i₀ : ℝ) = t * v i₀ := by
      simpa using (congrFun ht i₀).symm
    have h2 : (u' j : ℝ) = t' * v j := by
      simpa using (congrFun ht' j).symm
    have h3 : (u' i₀ : ℝ) = t' * v i₀ := by
      simpa using (congrFun ht' i₀).symm
    have h4 : (u j : ℝ) = t * v j := by
      simpa using (congrFun ht j).symm
    have hr : ((u i₀ * u' j : ℤ) : ℝ) = ((u' i₀ * u j : ℤ) : ℝ) := by
      push_cast
      rw [h1, h2, h3, h4]
      ring
    exact Int.cast_injective hr
  have hcross_abs : ∀ j : Fin 3, (u i₀).natAbs * (u' j).natAbs = (u' i₀).natAbs * (u j).natAbs := by
    intro j
    have := congrArg Int.natAbs (hcross j)
    simpa [Int.natAbs_mul] using this
  let g := Nat.gcd (u i₀).natAbs (u' i₀).natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hi₀)
  let p := (u i₀).natAbs / g
  let q := (u' i₀).natAbs / g
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hp_eq : g * p = (u i₀).natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hq_eq : g * q = (u' i₀).natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hpq : ∀ j : Fin 3, p * (u' j).natAbs = q * (u j).natAbs := by
    intro j
    have h := hcross_abs j
    rw [← hp_eq, ← hq_eq, mul_assoc, mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left hg_pos h
  have hp_dvd : p ∣ 1 := by
    rw [← hu]
    apply Finset.dvd_gcd
    intro j _
    exact hcop.dvd_of_dvd_mul_left ⟨(u' j).natAbs, (hpq j).symm⟩
  have hq_dvd : q ∣ 1 := by
    rw [← hu']
    apply Finset.dvd_gcd
    intro j _
    exact hcop.symm.dvd_of_dvd_mul_left ⟨(u j).natAbs, hpq j⟩
  have hp1 : p = 1 := Nat.dvd_one.mp hp_dvd
  have hq1 : q = 1 := Nat.dvd_one.mp hq_dvd
  have habs_eq : (u' i₀).natAbs = (u i₀).natAbs := by
    rw [← hq_eq, ← hp_eq, hp1, hq1]
  rcases Int.natAbs_eq_natAbs_iff.mp habs_eq with hpos | hneg
  · left
    ext j
    have h := hcross j
    rw [hpos] at h
    exact mul_left_cancel₀ hi₀ h
  · right
    ext j
    have h := hcross j
    rw [hneg] at h
    have h' : u i₀ * u' j = u i₀ * (-u j) := by linarith
    simpa using mul_left_cancel₀ hi₀ h'

private lemma succMinima_le_of_finrank
    (Λ : Submodule ℤ (Fin 3 → ℝ)) (K : Set (Fin 3 → ℝ))
    {i : ℕ} {r : ℝ} (hr : 0 < r)
    (hdim : i ≤ Module.finrank ℝ
      (Submodule.span ℝ ((Λ : Set (Fin 3 → ℝ)) ∩ ((fun x : Fin 3 → ℝ => r • x) '' K)))) :
    succMinima Λ K i ≤ r :=
  csInf_le ⟨0, fun _ ht => le_of_lt ht.1⟩ ⟨hr, hdim⟩

private lemma mem_smul_body_of_gauge_le
    {K : Set (Fin 3 → ℝ)}
    (hK_eq : K = { x : Fin 3 → ℝ | gaugeNorm K x ≤ 1 })
    (hg_smul : ∀ (c : ℝ) (x : Fin 3 → ℝ), gaugeNorm K (c • x) = |c| * gaugeNorm K x)
    {r : ℝ} (hr : 0 < r) {x : Fin 3 → ℝ} (hx : gaugeNorm K x ≤ r) :
    x ∈ (fun y : Fin 3 → ℝ => r • y) '' K := by
  refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ (ne_of_gt hr) x⟩
  rw [hK_eq]
  change gaugeNorm K (r⁻¹ • x) ≤ 1
  rw [hg_smul, abs_of_pos (inv_pos.mpr hr)]
  exact (inv_mul_le_iff₀ hr).mpr (by linarith)

private lemma linearIndependent_pair_of_not_mem_span
    {v w : Fin 3 → ℝ} (hv : v ≠ 0) (hw : w ∉ Submodule.span ℝ ({v} : Set (Fin 3 → ℝ))) :
    LinearIndependent ℝ ![v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • v + g 1 • w = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    have hw_eq : w = (-(g 1)⁻¹ * g 0) • v := by
      have h' : g 1 • w = (-g 0) • v := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hsum
      have := congrArg (fun z : Fin 3 → ℝ => (g 1)⁻¹ • z) h'
      simpa [smul_smul, inv_mul_cancel₀ h1, mul_neg, neg_mul] using this
    exact hw (Submodule.mem_span_singleton.mpr ⟨-(g 1)⁻¹ * g 0, hw_eq.symm⟩)
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right hv
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

private lemma linearIndependent_triple_of_not_mem_span
    {b : Fin 3 → (Fin 3 → ℝ)} (hb : LinearIndependent ℝ b)
    {x : Fin 3 → ℝ} (hx : x ∉ Submodule.span ℝ ({b 0, b 1} : Set (Fin 3 → ℝ))) :
    LinearIndependent ℝ ![b 0, b 1, x] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • b 0 + g 1 • b 1 + g 2 • x = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hg
  have hg2 : g 2 = 0 := by
    by_contra h2
    have hx_eq : x = ((g 2)⁻¹ * -g 0) • b 0 + ((g 2)⁻¹ * -g 1) • b 1 := by
      have h' : g 2 • x = -(g 0 • b 0 + g 1 • b 1) :=
        eq_neg_of_add_eq_zero_right hsum
      have := congrArg (fun z : Fin 3 → ℝ => (g 2)⁻¹ • z) h'
      simp only [smul_smul, inv_mul_cancel₀ h2, one_smul, smul_add, neg_add, ← neg_smul] at this
      exact this
    have hmem : x ∈ Submodule.span ℝ ({b 0, b 1} : Set (Fin 3 → ℝ)) := by
      rw [hx_eq]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    exact hx hmem
  have h01 : g 0 • b 0 + g 1 • b 1 + (0 : ℝ) • b 2 = 0 := by
    simpa [hg2] using hsum
  have hind := Fintype.linearIndependent_iff.mp hb ![g 0, g 1, 0] (by
    simpa [Fin.sum_univ_three, add_assoc] using h01)
  intro i
  fin_cases i
  · simpa using hind 0
  · simpa using hind 1
  · exact hg2

private lemma mem_span_b0_of_gt_one_succMinima_two
    (Λ : Submodule ℤ (Fin 3 → ℝ)) (K : Set (Fin 3 → ℝ))
    (hK_eq : K = { x : Fin 3 → ℝ | gaugeNorm K x ≤ 1 })
    (b : Fin 3 → (Fin 3 → ℝ)) (hb_mem : ∀ i, b i ∈ Λ) (hb_indep : LinearIndependent ℝ b)
    (hb_att : ∀ i, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1))
    (hν2 : 1 < succMinima Λ K 2)
    {x : Fin 3 → ℝ} (hxΛ : x ∈ Λ) (hxK : x ∈ K) :
    x ∈ Submodule.span ℝ ({b 0} : Set (Fin 3 → ℝ)) := by
  by_cases hν1 : 1 < succMinima Λ K 1
  · have hx0 : x = 0 := by
      by_contra hne
      have hx_mem : x ∈ (Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => (1 : ℝ) • y) '' K) :=
        ⟨hxΛ, ⟨x, hxK, one_smul ℝ x⟩⟩
      have hle : Submodule.span ℝ ({x} : Set (Fin 3 → ℝ)) ≤
          Submodule.span ℝ ((Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => (1 : ℝ) • y) '' K)) :=
        Submodule.span_mono (Set.singleton_subset_iff.mpr hx_mem)
      have hdim : 1 ≤ Module.finrank ℝ
          (Submodule.span ℝ ((Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => (1 : ℝ) • y) '' K))) := by
        calc 1 = Module.finrank ℝ (Submodule.span ℝ ({x} : Set (Fin 3 → ℝ))) :=
              (finrank_span_singleton hne).symm
          _ ≤ _ := Submodule.finrank_mono hle
      have := succMinima_le_of_finrank Λ K (by norm_num : (0 : ℝ) < 1) hdim
      linarith
    rw [hx0]
    exact Submodule.zero_mem _
  · push Not at hν1
    by_contra hx_not
    have hb0_K : b 0 ∈ K := by
      rw [hK_eq]
      change gaugeNorm K (b 0) ≤ 1
      rw [hb_att 0]
      simpa using hν1
    have hind : LinearIndependent ℝ ![b 0, x] :=
      linearIndependent_pair_of_not_mem_span (hb_indep.ne_zero 0) hx_not
    have hrange : Set.range (![b 0, x] : Fin 2 → (Fin 3 → ℝ)) ⊆
        (Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => (1 : ℝ) • y) '' K) := by
      rintro y ⟨i, rfl⟩
      fin_cases i
      · exact ⟨hb_mem 0, ⟨b 0, hb0_K, one_smul ℝ _⟩⟩
      · exact ⟨hxΛ, ⟨x, hxK, one_smul ℝ _⟩⟩
    have hdim : 2 ≤ Module.finrank ℝ
        (Submodule.span ℝ ((Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => (1 : ℝ) • y) '' K))) := by
      calc 2 = Fintype.card (Fin 2) := by simp
        _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (![b 0, x] : Fin 2 → (Fin 3 → ℝ)))) :=
            (finrank_span_eq_card hind).symm
        _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono hrange)
    have := succMinima_le_of_finrank Λ K (by norm_num : (0 : ℝ) < 1) hdim
    linarith

private lemma mem_span_b0_b1_of_gt_one_succMinima_three
    (Λ : Submodule ℤ (Fin 3 → ℝ)) (K : Set (Fin 3 → ℝ))
    (hK_eq : K = { x : Fin 3 → ℝ | gaugeNorm K x ≤ 1 })
    (b : Fin 3 → (Fin 3 → ℝ)) (hb_mem : ∀ i, b i ∈ Λ) (hb_indep : LinearIndependent ℝ b)
    (hb_att : ∀ i, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1))
    (hν12 : succMinima Λ K 1 ≤ succMinima Λ K 2)
    (hν2 : succMinima Λ K 2 ≤ 1) (hν3 : 1 < succMinima Λ K 3)
    {x : Fin 3 → ℝ} (hxΛ : x ∈ Λ) (hxK : x ∈ K) :
    x ∈ Submodule.span ℝ ({b 0, b 1} : Set (Fin 3 → ℝ)) := by
  by_contra hx_not
  have hb0_K : b 0 ∈ K := by
    rw [hK_eq]
    change gaugeNorm K (b 0) ≤ 1
    rw [hb_att 0]
    simp only [Fin.val_zero, zero_add]
    linarith
  have hb1_K : b 1 ∈ K := by
    rw [hK_eq]
    change gaugeNorm K (b 1) ≤ 1
    rw [hb_att 1]
    simpa using hν2
  have hind : LinearIndependent ℝ ![b 0, b 1, x] :=
    linearIndependent_triple_of_not_mem_span hb_indep hx_not
  have hrange : Set.range (![b 0, b 1, x] : Fin 3 → (Fin 3 → ℝ)) ⊆
      (Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => (1 : ℝ) • y) '' K) := by
    rintro y ⟨i, rfl⟩
    fin_cases i
    · exact ⟨hb_mem 0, ⟨b 0, hb0_K, one_smul ℝ _⟩⟩
    · exact ⟨hb_mem 1, ⟨b 1, hb1_K, one_smul ℝ _⟩⟩
    · exact ⟨hxΛ, ⟨x, hxK, one_smul ℝ _⟩⟩
  have hdim : 3 ≤ Module.finrank ℝ
      (Submodule.span ℝ ((Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => (1 : ℝ) • y) '' K))) := by
    calc 3 = Fintype.card (Fin 3) := by simp
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (![b 0, b 1, x] : Fin 3 → (Fin 3 → ℝ)))) :=
          (finrank_span_eq_card hind).symm
      _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono hrange)
  have := succMinima_le_of_finrank Λ K (by norm_num : (0 : ℝ) < 1) hdim
  linarith

private lemma succMinima_two_le_gauge_of_not_mem_span
    (Λ : Submodule ℤ (Fin 3 → ℝ)) (K : Set (Fin 3 → ℝ))
    (hK_eq : K = { x : Fin 3 → ℝ | gaugeNorm K x ≤ 1 })
    (hg_zero : ∀ x : Fin 3 → ℝ, gaugeNorm K x = 0 ↔ x = 0)
    (hg_nonneg : ∀ x : Fin 3 → ℝ, 0 ≤ gaugeNorm K x)
    (hg_smul : ∀ (c : ℝ) (x : Fin 3 → ℝ), gaugeNorm K (c • x) = |c| * gaugeNorm K x)
    (b : Fin 3 → (Fin 3 → ℝ)) (hb_mem : ∀ i, b i ∈ Λ) (hb_indep : LinearIndependent ℝ b)
    (hb_att : ∀ i, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1))
    (hν1_pos : 0 < succMinima Λ K 1)
    (hν12 : succMinima Λ K 1 ≤ succMinima Λ K 2)
    {x : Fin 3 → ℝ} (hxΛ : x ∈ Λ) (hx_not : x ∉ Submodule.span ℝ ({b 0} : Set (Fin 3 → ℝ))) :
    succMinima Λ K 2 ≤ gaugeNorm K x := by
  by_contra hlt
  push Not at hlt
  have hx_ne : x ≠ 0 := fun h0 => hx_not (h0 ▸ Submodule.zero_mem _)
  have hgx_pos : 0 < gaugeNorm K x :=
    lt_of_le_of_ne (hg_nonneg x) (Ne.symm (mt (hg_zero x).mp hx_ne))
  by_cases heq : succMinima Λ K 1 = succMinima Λ K 2
  · have hx_mem : x ∈ (Λ : Set (Fin 3 → ℝ)) ∩
        ((fun y : Fin 3 → ℝ => (gaugeNorm K x) • y) '' K) :=
      ⟨hxΛ, mem_smul_body_of_gauge_le hK_eq hg_smul hgx_pos le_rfl⟩
    have hdim : 1 ≤ Module.finrank ℝ
        (Submodule.span ℝ ((Λ : Set (Fin 3 → ℝ)) ∩
          ((fun y : Fin 3 → ℝ => (gaugeNorm K x) • y) '' K))) := by
      calc 1 = Module.finrank ℝ (Submodule.span ℝ ({x} : Set (Fin 3 → ℝ))) :=
            (finrank_span_singleton hx_ne).symm
        _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (Set.singleton_subset_iff.mpr hx_mem))
    have := succMinima_le_of_finrank Λ K hgx_pos hdim
    linarith
  · have hν1_lt : succMinima Λ K 1 < succMinima Λ K 2 := lt_of_le_of_ne hν12 heq
    let r := max (succMinima Λ K 1) (gaugeNorm K x)
    have hr_pos : 0 < r := lt_of_lt_of_le hν1_pos (le_max_left _ _)
    have hr_lt : r < succMinima Λ K 2 := max_lt hν1_lt hlt
    have hind : LinearIndependent ℝ ![b 0, x] :=
      linearIndependent_pair_of_not_mem_span (hb_indep.ne_zero 0) hx_not
    have hrange : Set.range (![b 0, x] : Fin 2 → (Fin 3 → ℝ)) ⊆
        (Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => r • y) '' K) := by
      rintro y ⟨i, rfl⟩
      fin_cases i
      · refine ⟨hb_mem 0, mem_smul_body_of_gauge_le hK_eq hg_smul hr_pos ?_⟩
        change gaugeNorm K (b 0) ≤ max (succMinima Λ K 1) (gaugeNorm K x)
        rw [hb_att 0]
        simp only [Fin.val_zero, zero_add]
        exact le_max_left _ _
      · refine ⟨hxΛ, mem_smul_body_of_gauge_le hK_eq hg_smul hr_pos ?_⟩
        change gaugeNorm K x ≤ max (succMinima Λ K 1) (gaugeNorm K x)
        exact le_max_right _ _
    have hdim : 2 ≤ Module.finrank ℝ
        (Submodule.span ℝ ((Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => r • y) '' K))) := by
      calc 2 = Fintype.card (Fin 2) := by simp
        _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (![b 0, x] : Fin 2 → (Fin 3 → ℝ)))) :=
            (finrank_span_eq_card hind).symm
        _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono hrange)
    have := succMinima_le_of_finrank Λ K hr_pos hdim
    linarith

private lemma cross_polytope_le_vol
    {K : Set (Fin 3 → ℝ)} (hK : IsSymmConvexBody K)
    (hK_eq : K = { x : Fin 3 → ℝ | gaugeNorm K x ≤ 1 })
    (hvol_lt : MeasureTheory.volume K < ⊤)
    (v₁ v₂ v₃ : Fin 3 → ℝ)
    (h1 : gaugeNorm K v₁ ≤ 1) (h2 : gaugeNorm K v₂ ≤ 1) (h3 : gaugeNorm K v₃ ≤ 1) :
    (4 : ℝ) / 3 * |Matrix.det (Matrix.of ![v₁, v₂, v₃])| ≤ (MeasureTheory.volume K).toReal := by
  have hv1 : v₁ ∈ K := by rw [hK_eq]; exact h1
  have hv2 : v₂ ∈ K := by rw [hK_eq]; exact h2
  have hv3 : v₃ ∈ K := by rw [hK_eq]; exact h3
  have hsub : convexHull ℝ ({v₁, -v₁, v₂, -v₂, v₃, -v₃} : Set (Fin 3 → ℝ)) ⊆ K := by
    apply convexHull_min _ hK.convex
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv1
    · exact hK.symm v₁ hv1
    · exact hv2
    · exact hK.symm v₂ hv2
    · exact hv3
    · exact hK.symm v₃ hv3
  have hmeas : MeasureTheory.volume (convexHull ℝ ({v₁, -v₁, v₂, -v₂, v₃, -v₃} : Set (Fin 3 → ℝ))) ≤
      MeasureTheory.volume K := MeasureTheory.measure_mono hsub
  rw [cross_polytope_vol.2 v₁ v₂ v₃] at hmeas
  have htoReal := ENNReal.toReal_mono (ne_of_lt hvol_lt) hmeas
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal

private lemma mvPoly_homog_eval_smul
    {R : Type*} [CommSemiring R] {n d : ℕ}
    {P : MvPolynomial (Fin n) R} (hP : P.IsHomogeneous d) (c : R) (x : Fin n → R) :
    MvPolynomial.eval (fun i => c * x i) P = c ^ d * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hdeg : ∑ i : Fin n, s i = d := by
    have := hP (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have hprod : ∏ i : Fin n, (c * x i) ^ s i = c ^ d * ∏ i : Fin n, (x i) ^ s i := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private lemma mvPoly_eval_bind₁ {R : Type*} [CommSemiring R] {σ τ : Type*}
    (g : σ → MvPolynomial τ R) (x : τ → R) (P : MvPolynomial σ R) :
    MvPolynomial.eval x (MvPolynomial.bind₁ g P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma mvPoly_eval_map {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : Type*}
    (f : R →+* S) (u : σ → R) (P : MvPolynomial σ R) :
    MvPolynomial.eval (fun i => f (u i)) (MvPolynomial.map f P) = f (MvPolynomial.eval u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma root_count_after_linear_change
    (p : ℕ) [Fact (Nat.Prime p)]
    (Fp : MvPolynomial (Fin 3) ℤ) (d : ℕ)
    (hd : d = 2 ∨ d = 4 ∨ d = 6) (hFp_hom : Fp.IsHomogeneous d)
    (hFp_ne : MvPolynomial.map (Int.castRingHom (ZMod p)) Fp ≠ 0)
    (hFp_no_lin : ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
      L.totalDegree = 1 →
      ¬ L ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
        (MvPolynomial.map (Int.castRingHom (ZMod p)) Fp))
    (A_int : Matrix (Fin 3) (Fin 3) ℤ) (hA_det : (A_int.det : ZMod p) ≠ 0)
    (I : ℕ) (hI_ne : (I : ZMod p) ≠ 0) (a₁ : ℕ)
    (x₂_int x₃_int : ℤ) (hnot_dvd : ¬ (p ∣ Int.gcd x₂_int x₃_int))
    (S_sub : Finset (ℤ × ℤ × ℤ))
    (hS_eval : ∀ c ∈ S_sub, ∃ u : Fin 3 → ℤ,
      (p : ℤ) ∣ MvPolynomial.eval u Fp ∧
      ∀ i : Fin 3, (I : ℤ) * u i =
        ∑ j : Fin 3, A_int i j * ![(I : ℤ) * c.1 + (a₁ : ℤ), x₂_int, x₃_int] j) :
    (S_sub.image (fun c => (c.1 : ZMod p))).card ≤ 6 := by
  let Fmod : MvPolynomial (Fin 3) (ZMod p) := MvPolynomial.map (Int.castRingHom (ZMod p)) Fp
  have hFmod_hom : Fmod.IsHomogeneous d := hFp_hom.map (Int.castRingHom (ZMod p))
  have hd_pos : 1 ≤ d := by omega
  have hFmod_no_lin : ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
      L ≠ 0 → L.IsHomogeneous 1 →
      ¬ L ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) Fmod := by
    intro L hL_ne hL_hom
    exact hFp_no_lin L (hL_hom.totalDegree hL_ne)
  let A_p : Matrix (Fin 3) (Fin 3) (ZMod p) := A_int.map (Int.castRingHom (ZMod p))
  have hAp_det : A_p.det ≠ 0 := by
    rw [det_map_intCast]
    exact hA_det
  have hAp_unit : IsUnit A_p :=
    (Matrix.isUnit_iff_isUnit_det A_p).mpr (isUnit_iff_ne_zero.mpr hAp_det)
  let A : Matrix.GeneralLinearGroup (Fin 3) (ZMod p) := hAp_unit.unit
  have hA_val : A.val = A_p := hAp_unit.unit_spec
  have h1 := (ternary_no_lin_factor_roots p Fmod d hFp_ne hFmod_hom hd_pos hFmod_no_lin).1 A
  let FA : MvPolynomial (Fin 3) (ZMod p) :=
    MvPolynomial.bind₁
      (fun i : Fin 3 =>
        ∑ j : Fin 3, MvPolynomial.C (A.val i j) *
          (MvPolynomial.X j : MvPolynomial (Fin 3) (ZMod p))) Fmod
  have h2 := (ternary_no_lin_factor_roots p FA d h1.1 h1.2.1 hd_pos h1.2.2).2.1
  let x₂ : ZMod p := (x₂_int : ZMod p)
  let x₃ : ZMod p := (x₃_int : ZMod p)
  have hx₂₃ : (x₂, x₃) ≠ (0, 0) := by
    intro heq
    have hx2 : (x₂_int : ZMod p) = 0 := congrArg Prod.fst heq
    have hx3 : (x₃_int : ZMod p) = 0 := congrArg Prod.snd heq
    have hd2 : (p : ℤ) ∣ x₂_int := (ZMod.intCast_zmod_eq_zero_iff_dvd x₂_int p).mp hx2
    have hd3 : (p : ℤ) ∣ x₃_int := (ZMod.intCast_zmod_eq_zero_iff_dvd x₃_int p).mp hx3
    have hn2 : p ∣ x₂_int.natAbs := Int.ofNat_dvd_left.mp hd2
    have hn3 : p ∣ x₃_int.natAbs := Int.ofNat_dvd_left.mp hd3
    exact hnot_dvd (Nat.dvd_gcd hn2 hn3)
  have hcard_roots : (Finset.filter (fun x₁ : ZMod p => MvPolynomial.eval ![x₁, x₂, x₃] FA = 0)
      Finset.univ).card ≤ d := (h2 x₂ x₃ hx₂₃).2.2
  let g : ZMod p → ZMod p := fun t => (I : ZMod p) * t + (a₁ : ZMod p)
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ h
    have h' : (I : ZMod p) * t₁ = (I : ZMod p) * t₂ := add_right_cancel h
    exact mul_left_cancel₀ hI_ne h'
  have hsub : (S_sub.image (fun c => (c.1 : ZMod p))).image g ⊆
      Finset.filter (fun x₁ : ZMod p => MvPolynomial.eval ![x₁, x₂, x₃] FA = 0) Finset.univ := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨t, ht, rfl⟩
    rw [Finset.mem_image] at ht
    rcases ht with ⟨c, hc, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hS_eval c hc with ⟨u, hu_dvd, hu_eq⟩
    have hvec : ∀ i : Fin 3,
        ∑ j : Fin 3, A.val i j * ![g (c.1 : ZMod p), x₂, x₃] j =
          (I : ZMod p) * (u i : ZMod p) := by
      intro i
      have hcast := congrArg (Int.castRingHom (ZMod p)) (hu_eq i)
      simp only [map_mul, map_sum, Int.coe_castRingHom, Int.cast_natCast] at hcast
      rw [hcast]
      apply Finset.sum_congr rfl
      intro j _
      rw [hA_val]
      fin_cases j <;> simp [A_p, g, x₂, x₃]
    have heval_FA : MvPolynomial.eval ![g (c.1 : ZMod p), x₂, x₃] FA =
        MvPolynomial.eval (fun i : Fin 3 => (I : ZMod p) * (u i : ZMod p)) Fmod := by
      dsimp only [FA]
      rw [mvPoly_eval_bind₁]
      refine congrArg (fun v => MvPolynomial.eval v Fmod) (funext fun i => ?_)
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact hvec i
    rw [heval_FA, mvPoly_homog_eval_smul hFmod_hom (I : ZMod p) (fun i => (u i : ZMod p))]
    have hFu0 : MvPolynomial.eval (fun i : Fin 3 => (u i : ZMod p)) Fmod = 0 := by
      have heval_map : MvPolynomial.eval (fun i : Fin 3 => (u i : ZMod p)) Fmod =
          (Int.castRingHom (ZMod p)) (MvPolynomial.eval u Fp) :=
        mvPoly_eval_map (Int.castRingHom (ZMod p)) u Fp
      rw [heval_map, Int.coe_castRingHom]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hu_dvd
    rw [hFu0, mul_zero]
  calc (S_sub.image (fun c => (c.1 : ZMod p))).card
      = ((S_sub.image (fun c => (c.1 : ZMod p))).image g).card :=
        (Finset.card_image_of_injective _ hg_inj).symm
    _ ≤ (Finset.filter (fun x₁ : ZMod p => MvPolynomial.eval ![x₁, x₂, x₃] FA = 0)
        Finset.univ).card := Finset.card_le_card hsub
    _ ≤ d := hcard_roots
    _ ≤ 6 := by omega

private def intBox (B : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊B⌋) ⌊B⌋

private lemma mem_intBox_of_abs_le {c : ℤ} {B : ℝ} (h : |(c : ℝ)| ≤ B) :
    c ∈ intBox B := by
  rw [intBox, Finset.mem_Icc]
  have h1 : (c : ℝ) ≤ B := (abs_le.mp h).2
  have h2 : (-c : ℝ) ≤ B := by linarith [(abs_le.mp h).1]
  have hf1 : c ≤ ⌊B⌋ := Int.le_floor.mpr h1
  have hf2 : -c ≤ ⌊B⌋ := Int.le_floor.mpr (by exact_mod_cast h2)
  omega

private lemma abs_le_of_mem_intBox {c : ℤ} {B : ℝ} (h : c ∈ intBox B) :
    |(c : ℝ)| ≤ B := by
  rw [intBox, Finset.mem_Icc] at h
  rw [abs_le]
  have hfl : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
  constructor
  · have : (-⌊B⌋ : ℝ) ≤ (c : ℝ) := by exact_mod_cast h.1
    linarith
  · have : (c : ℝ) ≤ (⌊B⌋ : ℝ) := by exact_mod_cast h.2
    linarith

private lemma card_intBox_le {B : ℝ} (hB : 0 ≤ B) :
    ((intBox B).card : ℝ) ≤ 2 * B + 1 := by
  have hfl_nonneg : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have hcard : (intBox B).card = (2 * ⌊B⌋ + 1).toNat := by
    simp only [intBox, Int.card_Icc]
    congr 1
    ring
  rw [hcard]
  have hcast : (((2 * ⌊B⌋ + 1).toNat : ℕ) : ℝ) = (2 * ⌊B⌋ + 1 : ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hcast]
  push_cast
  have hfl : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
  linarith

private lemma card_prim_case1
    (Λ : Submodule ℤ (Fin 3 → ℝ)) (K : Set (Fin 3 → ℝ))
    (hK_eq : K = { x : Fin 3 → ℝ | gaugeNorm K x ≤ 1 })
    (b : Fin 3 → (Fin 3 → ℝ)) (hb_mem : ∀ i, b i ∈ Λ) (hb_indep : LinearIndependent ℝ b)
    (hb_att : ∀ i, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1))
    (hν2_gt : 1 < succMinima Λ K 2)
    (Q : ℕ) (F : ℕ → MvPolynomial (Fin 3) ℤ) :
    Set.ncard { u : Fin 3 → ℤ |
      (fun i => (u i : ℝ)) ∈ Λ ∧
      (fun i => (u i : ℝ)) ∈ K ∧
      IsPrimVec u ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ Q → (p : ℤ) ∣ MvPolynomial.eval u (F p) } ≤ 2 := by
  set U := { u : Fin 3 → ℤ |
    (fun i => (u i : ℝ)) ∈ Λ ∧
    (fun i => (u i : ℝ)) ∈ K ∧
    IsPrimVec u ∧
    ∀ p : ℕ, Nat.Prime p → p ∣ Q → (p : ℤ) ∣ MvPolynomial.eval u (F p) }
  by_cases hU_emp : U = ∅
  · simp [hU_emp]
  · obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr hU_emp
    have hsub : U ⊆ (({u₀, -u₀} : Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℤ)) := by
      intro u hu
      have h1 : (fun i => (u₀ i : ℝ)) ∈ Submodule.span ℝ ({b 0} : Set (Fin 3 → ℝ)) :=
        mem_span_b0_of_gt_one_succMinima_two Λ K hK_eq b hb_mem hb_indep hb_att hν2_gt
          hu₀.1 hu₀.2.1
      have h2 : (fun i => (u i : ℝ)) ∈ Submodule.span ℝ ({b 0} : Set (Fin 3 → ℝ)) :=
        mem_span_b0_of_gt_one_succMinima_two Λ K hK_eq b hb_mem hb_indep hb_att hν2_gt
          hu.1 hu.2.1
      rcases prim_vecs_on_line_eq_or_neg hu₀.2.2.1 hu.2.2.1 h1 h2 with
        rfl | rfl
      · simp
      · simp
    calc Set.ncard U ≤ Set.ncard (({u₀, -u₀} : Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℤ)) :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ({u₀, -u₀} : Finset (Fin 3 → ℤ)).card := Set.ncard_coe_finset _
      _ ≤ 2 := Finset.card_le_two

private lemma card_prim_case2
    (Λ : Submodule ℤ (Fin 3 → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : Set (Fin 3 → ℝ))
    (hK_eq : K = { x : Fin 3 → ℝ | gaugeNorm K x ≤ 1 })
    (hg_nonneg : ∀ x : Fin 3 → ℝ, 0 ≤ gaugeNorm K x)
    (hg_zero : ∀ x : Fin 3 → ℝ, gaugeNorm K x = 0 ↔ x = 0)
    (hg_smul : ∀ (c : ℝ) (x : Fin 3 → ℝ), gaugeNorm K (c • x) = |c| * gaugeNorm K x)
    (hg_add : ∀ x y : Fin 3 → ℝ, gaugeNorm K (x + y) ≤ gaugeNorm K x + gaugeNorm K y)
    (hvol_toReal_pos : 0 < (MeasureTheory.volume K).toReal)
    (hcov_pos : 0 < latticeCovolume Λ)
    (hdual_pos : 0 < dualFirstMin Λ K)
    (b : Fin 3 → (Fin 3 → ℝ)) (hb_mem : ∀ i, b i ∈ Λ) (hb_indep : LinearIndependent ℝ b)
    (hb_att : ∀ i, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1))
    (hν1_pos : 0 < succMinima Λ K 1)
    (hν12 : succMinima Λ K 1 ≤ succMinima Λ K 2)
    (hν2_le : succMinima Λ K 2 ≤ 1)
    (hν3_gt : 1 < succMinima Λ K 3)
    (f : Module.Basis (Fin 3) ℤ Λ)
    (f₂ : Module.Basis (Fin 2) ℤ
      ↥(Λ ⊓ (Submodule.span ℝ ({b 0, b 1} : Set (Fin 3 → ℝ))).restrictScalars ℤ))
    (hf2_0 : (f₂ 0 : Fin 3 → ℝ) = (f 0 : Fin 3 → ℝ))
    (hf2_1 : (f₂ 1 : Fin 3 → ℝ) = (f 1 : Fin 3 → ℝ))
    (hf0_eq : (f 0 : Fin 3 → ℝ) = b 0)
    (hf0_norm : gaugeNorm K (f 0 : Fin 3 → ℝ) = succMinima Λ K 1)
    (hf1_norm : gaugeNorm K (f 1 : Fin 3 → ℝ) = succMinima Λ K 2)
    (hdual_le : dualFirstMin Λ K ≤
      (3 / 4 : ℝ) *
        (succMinima Λ K 1 * succMinima Λ K 2 * (MeasureTheory.volume K).toReal /
          latticeCovolume Λ))
    (f_int : Fin 3 → (Fin 3 → ℤ))
    (hf_int_spec : ∀ i : Fin 3, (f i : Fin 3 → ℝ) = fun j => (f_int i j : ℝ))
    (Q : ℕ) (hQ_cases : Q = 1 ∨ 7 ≤ Q) (hQ_sqf : Squarefree Q)
    (hQ_primes : ∀ p : ℕ, Nat.Prime p → p ∣ Q → 7 ≤ p)
    (hMf_det_ne : ∀ p : ℕ, Nat.Prime p → p ∣ Q → ((Matrix.of f_int).det : ZMod p) ≠ 0)
    (F : ℕ → MvPolynomial (Fin 3) ℤ)
    (hF : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ∣ Q →
      (∃ d : ℕ, (d = 2 ∨ d = 4 ∨ d = 6) ∧ MvPolynomial.IsHomogeneous (F p) d) ∧
      MvPolynomial.map (Int.castRingHom (ZMod p)) (F p) ≠ 0 ∧
      ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
        L.totalDegree = 1 →
        ¬ L ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (F p)))
    (C₀ C : ℝ) (hC₀_pos : 0 < C₀) (hC_ge1 : (54 : ℝ) ≤ C) (hC_ge2 : 5 * C₀ ≤ C)
    (hC₀ : ∀ (Q : ℕ), 7 ≤ Q → Squarefree Q → (∀ p : ℕ, p.Prime → p ∣ Q → 7 ≤ p) →
      ∀ (I : ℕ), 1 ≤ I → I ≤ 6 →
      ∀ (a₁ a₂ a₃ : ℕ), a₁ < I → a₂ < I → a₃ < I →
      ∀ (C₁ C₂ C₃ : ℝ), 2 ≤ C₂ → C₂ ≤ C₁ → 0 ≤ C₃ → C₃ ≤ C₂ →
        (24 ≤ C₂ ∨ (I = 1 ∧ a₂ = 0 ∧ a₃ = 0 ∧ C₃ = 0)) →
      ∀ (S : Finset (ℤ × ℤ × ℤ)),
        (∀ c ∈ S, |(c.1 : ℝ)| ≤ C₁ ∧ |(c.2.1 : ℝ)| ≤ C₂ ∧ |(c.2.2 : ℝ)| ≤ C₃) →
        (∀ p : ℕ, p.Prime → p ∣ Q → ∀ c₂ c₃ : ℤ,
          ¬ (p ∣ Int.gcd ((I : ℤ) * c₂ + (a₂ : ℤ)) ((I : ℤ) * c₃ + (a₃ : ℤ))) →
          ((S.filter (fun c => c.2.1 = c₂ ∧ c.2.2 = c₃)).image
            (fun c => (c.1 : ZMod p))).card ≤ 6) →
        (S.filter (fun c =>
          (I : ℤ) * c.2.1 + (a₂ : ℤ) = 0 ∧ (I : ℤ) * c.2.2 + (a₃ : ℤ) = 0)).card ≤ 2 →
        (S.card : ℝ) ≤
          C₀ * ((Q : ℝ) ^ 2 +
            (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * C₁ * C₂ * (C₃ + 1))) :
    (Set.ncard { u : Fin 3 → ℤ |
        (fun i => (u i : ℝ)) ∈ Λ ∧
        (fun i => (u i : ℝ)) ∈ K ∧
        IsPrimVec u ∧
        ∀ p : ℕ, Nat.Prime p → p ∣ Q → (p : ℤ) ∣ MvPolynomial.eval u (F p) } : ℝ) ≤
      C * ((Q : ℝ) ^ 2 + (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) *
        ((MeasureTheory.volume K).toReal / (latticeCovolume Λ * dualFirstMin Λ K))) := by
  classical
  set ν₁ : ℝ := succMinima Λ K 1
  set ν₂ : ℝ := succMinima Λ K 2
  have hν2_pos : 0 < ν₂ := lt_of_lt_of_le hν1_pos hν12
  set U : Set (Fin 3 → ℤ) :=
    { u : Fin 3 → ℤ |
      (fun i => (u i : ℝ)) ∈ Λ ∧
      (fun i => (u i : ℝ)) ∈ K ∧
      IsPrimVec u ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ Q → (p : ℤ) ∣ MvPolynomial.eval u (F p) }
  have hΛ2_sub : ∀ x ∈ Λ, x ∈ K →
      x ∈ Λ ⊓ (Submodule.span ℝ ({b 0, b 1} : Set (Fin 3 → ℝ))).restrictScalars ℤ :=
    fun x hxΛ hxK => ⟨hxΛ, mem_span_b0_b1_of_gt_one_succMinima_three Λ K hK_eq b hb_mem hb_indep
      hb_att hν12 hν2_le hν3_gt hxΛ hxK⟩
  have hf01_indep : LinearIndependent ℝ ![(f 0 : Fin 3 → ℝ), (f 1 : Fin 3 → ℝ)] := by
    have hfb := (Module.Basis.ofZLatticeBasis ℝ Λ f).linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 • (f 0 : Fin 3 → ℝ) + g 1 • (f 1 : Fin 3 → ℝ) + (0 : ℝ) • (f 2 : Fin 3 → ℝ) = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hlin := Fintype.linearIndependent_iff.mp hfb ![g 0, g 1, 0] (by
      simpa [Fin.sum_univ_three, add_assoc, Module.Basis.ofZLatticeBasis_apply] using h0)
    intro i
    fin_cases i
    · simpa using hlin 0
    · simpa using hlin 1
  have hf1_not_span : ∀ k : ℤ,
      (k : ℝ) • (f 0 : Fin 3 → ℝ) + (f 1 : Fin 3 → ℝ) ∉
        Submodule.span ℝ ({b 0} : Set (Fin 3 → ℝ)) := by
    intro k hmem
    rw [← hf0_eq] at hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨t, ht⟩
    have hzero : ((k : ℝ) - t) • (f 0 : Fin 3 → ℝ) + (1 : ℝ) • (f 1 : Fin 3 → ℝ) = 0 := by
      rw [sub_smul, one_smul, sub_eq_add_neg]
      have : (k : ℝ) • (f 0 : Fin 3 → ℝ) + (f 1 : Fin 3 → ℝ) + -(t • (f 0 : Fin 3 → ℝ)) = 0 := by
        rw [ht, add_neg_cancel]
      rw [add_right_comm]
      exact this
    have h1 := Fintype.linearIndependent_iff.mp hf01_indep ![(k : ℝ) - t, 1] (by
      simpa [Fin.sum_univ_two] using hzero) 1
    norm_num at h1
  set C₁ : ℝ := 3 / ν₁
  set C₂ : ℝ := 2 / ν₂
  have hC₂_ge2 : 2 ≤ C₂ := (le_div_iff₀ hν2_pos).mpr (by linarith)
  have hC₂_le_C₁ : C₂ ≤ C₁ := (div_le_div_iff₀ hν2_pos hν1_pos).mpr (by nlinarith)
  have hbox_bound : ∀ c₁ c₂ : ℤ,
      (c₁ : ℝ) • (f 0 : Fin 3 → ℝ) + (c₂ : ℝ) • (f 1 : Fin 3 → ℝ) ∈ K →
      |(c₁ : ℝ)| ≤ C₁ ∧ |(c₂ : ℝ)| ≤ C₂ := by
    intro c₁ c₂ hmemK
    have hg_u : gaugeNorm K ((c₁ : ℝ) • (f 0 : Fin 3 → ℝ) + (c₂ : ℝ) • (f 1 : Fin 3 → ℝ)) ≤ 1 := by
      rw [hK_eq] at hmemK
      exact hmemK
    have hc₂_le : |(c₂ : ℝ)| ≤ C₂ := by
      by_cases hc20 : c₂ = 0
      · simp [hc20, C₂]; positivity
      · have hc2_ne : (c₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc20
        let k : ℤ := round ((c₁ : ℝ) / (c₂ : ℝ))
        have hk_mem_Λ : (k : ℝ) • (f 0 : Fin 3 → ℝ) + (f 1 : Fin 3 → ℝ) ∈ Λ := by
          have h1 : k • (f 0 : Fin 3 → ℝ) ∈ Λ := Λ.smul_mem k (f 0).2
          rw [zsmul_eq_rsmul] at h1
          exact Λ.add_mem h1 (f 1).2
        have hge_ν2 : ν₂ ≤ gaugeNorm K ((k : ℝ) • (f 0 : Fin 3 → ℝ) + (f 1 : Fin 3 → ℝ)) :=
          succMinima_two_le_gauge_of_not_mem_span Λ K hK_eq hg_zero hg_nonneg hg_smul
            b hb_mem hb_indep hb_att hν1_pos hν12 hk_mem_Λ (hf1_not_span k)
        have hdecomp : (k : ℝ) • (f 0 : Fin 3 → ℝ) + (f 1 : Fin 3 → ℝ) =
            (c₂ : ℝ)⁻¹ • ((c₁ : ℝ) • (f 0 : Fin 3 → ℝ) + (c₂ : ℝ) • (f 1 : Fin 3 → ℝ)) +
            ((k : ℝ) - (c₁ : ℝ) / (c₂ : ℝ)) • (f 0 : Fin 3 → ℝ) := by
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hc2_ne]
          ring
        have htri : gaugeNorm K ((k : ℝ) • (f 0 : Fin 3 → ℝ) + (f 1 : Fin 3 → ℝ)) ≤
            |(c₂ : ℝ)|⁻¹ + (1 / 2 : ℝ) * ν₂ := by
          rw [hdecomp]
          calc gaugeNorm K _ ≤
                gaugeNorm K ((c₂ : ℝ)⁻¹ • ((c₁ : ℝ) • (f 0 : Fin 3 → ℝ) + (c₂ : ℝ) • (f 1 : Fin 3 → ℝ))) +
                gaugeNorm K (((k : ℝ) - (c₁ : ℝ) / (c₂ : ℝ)) • (f 0 : Fin 3 → ℝ)) := hg_add _ _
            _ = |(c₂ : ℝ)⁻¹| * gaugeNorm K ((c₁ : ℝ) • (f 0 : Fin 3 → ℝ) + (c₂ : ℝ) • (f 1 : Fin 3 → ℝ)) +
                |(k : ℝ) - (c₁ : ℝ) / (c₂ : ℝ)| * gaugeNorm K (f 0 : Fin 3 → ℝ) := by
                rw [hg_smul, hg_smul]
            _ ≤ |(c₂ : ℝ)|⁻¹ * 1 + (1 / 2 : ℝ) * ν₁ := by
                rw [abs_inv, hf0_norm]
                have habs_rnd : |(k : ℝ) - (c₁ : ℝ) / (c₂ : ℝ)| ≤ 1 / 2 := by
                  rw [abs_sub_comm]
                  exact abs_sub_round ((c₁ : ℝ) / (c₂ : ℝ))
                gcongr
            _ ≤ |(c₂ : ℝ)|⁻¹ + (1 / 2 : ℝ) * ν₂ := by linarith
        have hhalf : (1 / 2 : ℝ) * ν₂ ≤ |(c₂ : ℝ)|⁻¹ := by linarith
        have habs_pos : 0 < |(c₂ : ℝ)| := abs_pos.mpr hc2_ne
        rw [le_inv_comm₀ (by positivity) habs_pos] at hhalf
        calc |(c₂ : ℝ)| ≤ ((1 / 2 : ℝ) * ν₂)⁻¹ := hhalf
          _ = 2 / ν₂ := by field_simp
    have hc₁_le : |(c₁ : ℝ)| ≤ C₁ := by
      have h1 : (c₁ : ℝ) • (f 0 : Fin 3 → ℝ) =
          ((c₁ : ℝ) • (f 0 : Fin 3 → ℝ) + (c₂ : ℝ) • (f 1 : Fin 3 → ℝ)) +
          (-(c₂ : ℝ)) • (f 1 : Fin 3 → ℝ) := by
        ext j; simp
      have hmul : |(c₁ : ℝ)| * ν₁ ≤ 3 := by
        calc |(c₁ : ℝ)| * ν₁
            = gaugeNorm K ((c₁ : ℝ) • (f 0 : Fin 3 → ℝ)) := by rw [hg_smul, hf0_norm]
          _ ≤ gaugeNorm K ((c₁ : ℝ) • (f 0 : Fin 3 → ℝ) + (c₂ : ℝ) • (f 1 : Fin 3 → ℝ)) +
              gaugeNorm K ((-(c₂ : ℝ)) • (f 1 : Fin 3 → ℝ)) := by
              conv_lhs => rw [h1]
              exact hg_add _ _
          _ = gaugeNorm K ((c₁ : ℝ) • (f 0 : Fin 3 → ℝ) + (c₂ : ℝ) • (f 1 : Fin 3 → ℝ)) +
              |(c₂ : ℝ)| * ν₂ := by rw [hg_smul, abs_neg, hf1_norm]
          _ ≤ 1 + (2 / ν₂) * ν₂ := by gcongr
          _ = 3 := by rw [div_mul_cancel₀ _ (ne_of_gt hν2_pos)]; norm_num
      exact (le_div_iff₀ hν1_pos).mpr hmul
    exact ⟨hc₁_le, hc₂_le⟩
  let B_box : Finset (ℤ × ℤ × ℤ) := (intBox C₁) ×ˢ ((intBox C₂) ×ˢ {(0 : ℤ)})
  let u_of_c : ℤ × ℤ × ℤ → (Fin 3 → ℤ) := fun c => c.1 • f_int 0 + c.2.1 • f_int 1
  let S : Finset (ℤ × ℤ × ℤ) := B_box.filter (fun c => u_of_c c ∈ U)
  have hU_sub : U ⊆ (S.image u_of_c : Set (Fin 3 → ℤ)) := by
    intro u hu
    have hxΛ2 := hΛ2_sub (fun i => (u i : ℝ)) hu.1 hu.2.1
    let repr := f₂.repr ⟨(fun i => (u i : ℝ)), hxΛ2⟩
    let c₁ : ℤ := repr 0
    let c₂ : ℤ := repr 1
    have hlin : (fun i => (u i : ℝ)) =
        (c₁ : ℝ) • (f 0 : Fin 3 → ℝ) + (c₂ : ℝ) • (f 1 : Fin 3 → ℝ) := by
      have hsum := f₂.sum_repr ⟨(fun i => (u i : ℝ)), hxΛ2⟩
      have hval : (fun i => (u i : ℝ)) =
          ((∑ j : Fin 2, repr j • f₂ j :
            ↥(Λ ⊓ (Submodule.span ℝ ({b 0, b 1} : Set (Fin 3 → ℝ))).restrictScalars ℤ)) :
            Fin 3 → ℝ) := by
        rw [hsum]
      rw [hval, Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul,
        hf2_0, hf2_1, zsmul_eq_rsmul, zsmul_eq_rsmul]
    have hu_eq : u_of_c (c₁, c₂, 0) = u := by
      ext j
      have h := congrFun hlin j
      have hr : ((u_of_c (c₁, c₂, 0) j : ℤ) : ℝ) = (u j : ℝ) := by
        simp only [u_of_c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
        rw [h]
        simp [hf_int_spec 0, hf_int_spec 1]
      exact Int.cast_injective hr
    have hbounds := hbox_bound c₁ c₂ (hlin ▸ hu.2.1)
    have hc_mem_box : (c₁, c₂, (0 : ℤ)) ∈ B_box := by
      simp [B_box, mem_intBox_of_abs_le hbounds.1, mem_intBox_of_abs_le hbounds.2]
    have hc_mem_S : (c₁, c₂, (0 : ℤ)) ∈ S := by
      rw [Finset.mem_filter]
      exact ⟨hc_mem_box, hu_eq.symm ▸ hu⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(c₁, c₂, 0), hc_mem_S, hu_eq⟩)
  have hU_le_S : (Set.ncard U : ℝ) ≤ (S.card : ℝ) := by
    have h1 : Set.ncard U ≤ S.card := by
      calc Set.ncard U ≤ Set.ncard ((S.image u_of_c : Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℤ)) :=
            Set.ncard_le_ncard hU_sub (Finset.finite_toSet _)
        _ = (S.image u_of_c).card := Set.ncard_coe_finset _
        _ ≤ S.card := Finset.card_image_le
    exact_mod_cast h1
  have hinv_ν12 : 1 / (ν₁ * ν₂) ≤
      (3 / 4 : ℝ) * ((MeasureTheory.volume K).toReal / (latticeCovolume Λ * dualFirstMin Λ K)) := by
    have hmul : dualFirstMin Λ K * latticeCovolume Λ ≤
        (3 / 4 : ℝ) * (ν₁ * ν₂ * (MeasureTheory.volume K).toReal) := by
      have h1 := mul_le_mul_of_nonneg_right hdual_le (le_of_lt hcov_pos)
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hcov_pos)] at h1
      exact h1
    rw [div_le_iff₀ (by positivity)]
    have h2 : latticeCovolume Λ * dualFirstMin Λ K ≤
        (3 / 4 : ℝ) * (MeasureTheory.volume K).toReal * (ν₁ * ν₂) := by linarith
    calc (1 : ℝ) ≤ ((3 / 4 : ℝ) * (MeasureTheory.volume K).toReal * (ν₁ * ν₂)) /
          (latticeCovolume Λ * dualFirstMin Λ K) := (one_le_div (by positivity)).mpr h2
      _ = (3 / 4 : ℝ) * ((MeasureTheory.volume K).toReal / (latticeCovolume Λ * dualFirstMin Λ K)) *
          (ν₁ * ν₂) := by ring
  rcases hQ_cases with rfl | hQ7
  · have hS_le : (S.card : ℝ) ≤ (2 * C₁ + 1) * (2 * C₂ + 1) := by
      have h1 : S.card ≤ B_box.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (B_box.card : ℝ) = ((intBox C₁).card : ℝ) * ((intBox C₂).card : ℝ) := by
        simp [B_box]
      calc (S.card : ℝ) ≤ (B_box.card : ℝ) := by exact_mod_cast h1
        _ = ((intBox C₁).card : ℝ) * ((intBox C₂).card : ℝ) := h2
        _ ≤ (2 * C₁ + 1) * (2 * C₂ + 1) :=
            mul_le_mul (card_intBox_le (by positivity)) (card_intBox_le (by positivity))
              (Nat.cast_nonneg _) (by positivity)
    have hbox_le : (2 * C₁ + 1) * (2 * C₂ + 1) ≤ 54 * (1 / (ν₁ * ν₂)) := by
      have h1 : 2 * C₁ + 1 ≤ 3 * C₁ := by linarith
      have h2 : 2 * C₂ + 1 ≤ 3 * C₂ := by linarith
      calc (2 * C₁ + 1) * (2 * C₂ + 1) ≤ (3 * C₁) * (3 * C₂) := by gcongr
        _ = 54 * (1 / (ν₁ * ν₂)) := by simp only [C₁, C₂]; ring
    have hsmall : smallOmega 1 = 0 := by simp [smallOmega]
    rw [hsmall]
    simp only [Nat.cast_one, one_pow, pow_zero, Real.one_rpow, mul_one, one_mul]
    have hvol_nonneg : 0 ≤ (MeasureTheory.volume K).toReal / (latticeCovolume Λ * dualFirstMin Λ K) := by
      positivity
    calc (Set.ncard U : ℝ) ≤ (S.card : ℝ) := hU_le_S
      _ ≤ (2 * C₁ + 1) * (2 * C₂ + 1) := hS_le
      _ ≤ 54 * (1 / (ν₁ * ν₂)) := hbox_le
      _ ≤ 54 * ((3 / 4 : ℝ) * ((MeasureTheory.volume K).toReal /
          (latticeCovolume Λ * dualFirstMin Λ K))) := by gcongr
      _ ≤ C * (1 + (MeasureTheory.volume K).toReal / (latticeCovolume Λ * dualFirstMin Λ K)) := by
          nlinarith
  · have hS_box : ∀ c ∈ S, |(c.1 : ℝ)| ≤ C₁ ∧ |(c.2.1 : ℝ)| ≤ C₂ ∧ |(c.2.2 : ℝ)| ≤ (0 : ℝ) := by
      intro c hc
      have hmem := (Finset.mem_filter.mp hc).1
      simp only [B_box, Finset.mem_product, Finset.mem_singleton] at hmem
      refine ⟨abs_le_of_mem_intBox hmem.1, abs_le_of_mem_intBox hmem.2.1, ?_⟩
      simp [hmem.2.2]
    let M_f : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of f_int
    have hS_cong : ∀ p : ℕ, p.Prime → p ∣ Q → ∀ c₂ c₃ : ℤ,
        ¬ (p ∣ Int.gcd ((1 : ℤ) * c₂ + (0 : ℤ)) ((1 : ℤ) * c₃ + (0 : ℤ))) →
        ((S.filter (fun c => c.2.1 = c₂ ∧ c.2.2 = c₃)).image
          (fun c => (c.1 : ZMod p))).card ≤ 6 := by
      intro p hp hpQ c₂ c₃ hnot
      have : Fact (Nat.Prime p) := ⟨hp⟩
      rcases hF p hpQ with ⟨⟨d, hd, hFp_hom⟩, hFp_ne, hFp_no_lin⟩
      have hnot' : ¬ (p ∣ Int.gcd c₂ c₃) := by simpa using hnot
      have hdet_trans : (M_f.transpose.det : ZMod p) ≠ 0 := by
        rw [Matrix.det_transpose]
        exact hMf_det_ne p hp hpQ
      have h1_ne : ((1 : ℕ) : ZMod p) ≠ 0 := by simp
      apply root_count_after_linear_change p (F p) d hd hFp_hom hFp_ne hFp_no_lin
        M_f.transpose hdet_trans 1 h1_ne 0 c₂ c₃ hnot'
      intro c hc
      rw [Finset.mem_filter] at hc
      have hc_S := hc.1
      have hc2_eq : c.2.1 = c₂ := hc.2.1
      have hc3_eq : c.2.2 = c₃ := hc.2.2
      have hc_box := (Finset.mem_filter.mp hc_S).1
      simp only [B_box, Finset.mem_product, Finset.mem_singleton] at hc_box
      have hc3_zero : c₃ = 0 := hc3_eq ▸ hc_box.2.2
      refine ⟨u_of_c c, (Finset.mem_filter.mp hc_S).2.2.2.2 p hp hpQ, ?_⟩
      intro i
      rw [Fin.sum_univ_three]
      simp only [Matrix.transpose_apply, M_f, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Nat.cast_one, one_mul, Nat.cast_zero, add_zero,
        hc3_zero, mul_zero]
      simp only [u_of_c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc2_eq]
      ring
    have hS_zero : (S.filter (fun c =>
        (1 : ℤ) * c.2.1 + (0 : ℤ) = 0 ∧ (1 : ℤ) * c.2.2 + (0 : ℤ) = 0)).card ≤ 2 := by
      have hsub : S.filter (fun c =>
          (1 : ℤ) * c.2.1 + (0 : ℤ) = 0 ∧ (1 : ℤ) * c.2.2 + (0 : ℤ) = 0) ⊆
          {(1, 0, 0), (-1, 0, 0)} := by
        intro c hc
        rw [Finset.mem_filter] at hc
        have hc2 : c.2.1 = 0 := by linarith [hc.2.1]
        have hc3 : c.2.2 = 0 := by linarith [hc.2.2]
        have hprim : IsPrimVec (u_of_c c) := (Finset.mem_filter.mp hc.1).2.2.2.1
        have hdvd : c.1.natAbs ∣ 1 := by
          rw [← hprim]
          apply Finset.dvd_gcd
          intro i _
          simp only [u_of_c, Pi.add_apply, Pi.smul_apply, hc2, smul_eq_mul, zero_mul, add_zero,
            Int.natAbs_mul]
          exact dvd_mul_right _ _
        have habs1 : c.1.natAbs = 1 := Nat.dvd_one.mp hdvd
        rcases Int.natAbs_eq_iff.mp habs1 with hc1 | hc1
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          left; exact Prod.ext hc1 (Prod.ext hc2 hc3)
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          right; exact Prod.ext hc1 (Prod.ext hc2 hc3)
      calc (S.filter _).card ≤ ({((1 : ℤ), (0 : ℤ), (0 : ℤ)), (-1, 0, 0)} : Finset _).card :=
            Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    have hbound := hC₀ Q hQ7 hQ_sqf hQ_primes 1 (by omega) (by omega) 0 0 0
      (by omega) (by omega) (by omega) C₁ C₂ 0 hC₂_ge2 hC₂_le_C₁ le_rfl
      (by linarith) (Or.inr ⟨rfl, rfl, rfl, rfl⟩) S hS_box hS_cong hS_zero
    have hC123 : C₁ * C₂ * ((0 : ℝ) + 1) ≤
        (9 / 2 : ℝ) * ((MeasureTheory.volume K).toReal / (latticeCovolume Λ * dualFirstMin Λ K)) := by
      have h1 : C₁ * C₂ * ((0 : ℝ) + 1) = 6 * (1 / (ν₁ * ν₂)) := by
        simp only [C₁, C₂]; ring
      rw [h1]
      calc 6 * (1 / (ν₁ * ν₂)) ≤
            6 * ((3 / 4 : ℝ) * ((MeasureTheory.volume K).toReal /
              (latticeCovolume Λ * dualFirstMin Λ K))) := by gcongr
        _ = (9 / 2 : ℝ) * ((MeasureTheory.volume K).toReal /
              (latticeCovolume Λ * dualFirstMin Λ K)) := by ring
    have hrpow_eq : (-(1 / 4 : ℝ)) = (-1 / 4 : ℝ) := by ring
    rw [hrpow_eq] at hbound
    have hfactor_nonneg : 0 ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) := by positivity
    have hterm_nonneg : 0 ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) *
        ((MeasureTheory.volume K).toReal / (latticeCovolume Λ * dualFirstMin Λ K)) := by positivity
    have hQ2_nonneg : 0 ≤ (Q : ℝ) ^ 2 := by positivity
    calc (Set.ncard U : ℝ) ≤ (S.card : ℝ) := hU_le_S
      _ ≤ C₀ * ((Q : ℝ) ^ 2 +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) * C₁ * C₂ * ((0 : ℝ) + 1)) := hbound
      _ = C₀ * ((Q : ℝ) ^ 2 +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) * (C₁ * C₂ * ((0 : ℝ) + 1))) := by ring
      _ ≤ C₀ * ((Q : ℝ) ^ 2 +
          (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) *
            ((9 / 2 : ℝ) * ((MeasureTheory.volume K).toReal /
              (latticeCovolume Λ * dualFirstMin Λ K)))) := by gcongr
      _ ≤ C * ((Q : ℝ) ^ 2 + (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) *
          ((MeasureTheory.volume K).toReal / (latticeCovolume Λ * dualFirstMin Λ K))) := by
          nlinarith

private lemma case3_coord_bounds
    (Λ : Submodule ℤ (Fin 3 → ℝ)) (K : Set (Fin 3 → ℝ))
    (hK : IsSymmConvexBody K)
    (hK_eq : K = { x : Fin 3 → ℝ | gaugeNorm K x ≤ 1 })
    (hg_smul : ∀ (c : ℝ) (x : Fin 3 → ℝ), gaugeNorm K (c • x) = |c| * gaugeNorm K x)
    (hg_add : ∀ x y : Fin 3 → ℝ, gaugeNorm K (x + y) ≤ gaugeNorm K x + gaugeNorm K y)
    (hvol_lt : MeasureTheory.volume K < ⊤)
    (hcov_pos : 0 < latticeCovolume Λ)
    (b : Fin 3 → (Fin 3 → ℝ)) (b_int : Fin 3 → (Fin 3 → ℤ))
    (hb_int_spec : ∀ i : Fin 3, b i = fun j => (b_int i j : ℝ))
    (hb_att : ∀ i, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1))
    (hν1_pos : 0 < succMinima Λ K 1)
    (hν12 : succMinima Λ K 1 ≤ succMinima Λ K 2)
    (hν23 : succMinima Λ K 2 ≤ succMinima Λ K 3)
    (hν3_le : succMinima Λ K 3 ≤ 1)
    (hmink : succMinima Λ K 1 * succMinima Λ K 2 * succMinima Λ K 3 *
      (MeasureTheory.volume K).toReal ≤ 8 * latticeCovolume Λ)
    (I : ℕ) (hI_pos : 1 ≤ I)
    (hdet_Mb_real : |Matrix.det (Matrix.of ![b 0, b 1, b 2])| = (I : ℝ) * latticeCovolume Λ)
    (a₁ a₂ a₃ : Fin I) (c₁ c₂ c₃ : ℤ) (u : Fin 3 → ℤ)
    (huK : (fun k => (u k : ℝ)) ∈ K)
    (hu_eq : ∀ k : Fin 3, (I : ℤ) * u k =
      ((I : ℤ) * c₁ + (a₁.1 : ℤ)) * b_int 0 k +
      ((I : ℤ) * c₂ + (a₂.1 : ℤ)) * b_int 1 k +
      ((I : ℤ) * c₃ + (a₃.1 : ℤ)) * b_int 2 k) :
    |(c₁ : ℝ)| ≤ 24 / succMinima Λ K 1 ∧
    |(c₂ : ℝ)| ≤ 24 / succMinima Λ K 2 ∧
    |(c₃ : ℝ)| ≤ 24 / succMinima Λ K 3 := by
  set ν₁ : ℝ := succMinima Λ K 1
  set ν₂ : ℝ := succMinima Λ K 2
  set ν₃ : ℝ := succMinima Λ K 3
  have hν2_pos : 0 < ν₂ := lt_of_lt_of_le hν1_pos hν12
  have hν3_pos : 0 < ν₃ := lt_of_lt_of_le hν2_pos hν23
  let uR : Fin 3 → ℝ := fun k => (u k : ℝ)
  let r₀ : Fin 3 → ℝ := (I : ℝ)⁻¹ •
    ((a₁.1 : ℝ) • b 0 + (a₂.1 : ℝ) • b 1 + (a₃.1 : ℝ) • b 2)
  have hI_posR : (0 : ℝ) < (I : ℝ) := by exact_mod_cast hI_pos
  have hr₀_norm : gaugeNorm K r₀ ≤ 3 := by
    have ha1 : (a₁.1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast le_of_lt a₁.2
    have ha2 : (a₂.1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast le_of_lt a₂.2
    have ha3 : (a₃.1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast le_of_lt a₃.2
    calc gaugeNorm K r₀
        = |(I : ℝ)⁻¹| * gaugeNorm K ((a₁.1 : ℝ) • b 0 + (a₂.1 : ℝ) • b 1 + (a₃.1 : ℝ) • b 2) :=
          hg_smul _ _
      _ ≤ (I : ℝ)⁻¹ * (gaugeNorm K ((a₁.1 : ℝ) • b 0) + gaugeNorm K ((a₂.1 : ℝ) • b 1) +
            gaugeNorm K ((a₃.1 : ℝ) • b 2)) := by
          rw [abs_of_pos (inv_pos.mpr hI_posR)]
          gcongr
          exact le_trans (hg_add _ _) (by gcongr; exact hg_add _ _)
      _ = (I : ℝ)⁻¹ * ((a₁.1 : ℝ) * ν₁ + (a₂.1 : ℝ) * ν₂ + (a₃.1 : ℝ) * ν₃) := by
          rw [hg_smul, hg_smul, hg_smul, hb_att 0, hb_att 1, hb_att 2,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (Nat.cast_nonneg _)]
          simp [ν₁, ν₂, ν₃]
      _ ≤ (I : ℝ)⁻¹ * ((I : ℝ) * 1 + (I : ℝ) * 1 + (I : ℝ) * 1) := by
          gcongr
          · linarith
          · linarith
      _ = 3 := by field_simp [ne_of_gt hI_posR]; norm_num
  let diff : Fin 3 → ℝ := (c₁ : ℝ) • b 0 + (c₂ : ℝ) • b 1 + (c₃ : ℝ) • b 2
  have hdiff_eq : diff = uR + (-1 : ℝ) • r₀ := by
    ext k
    have hk := congrArg (Int.cast : ℤ → ℝ) (hu_eq k)
    push_cast at hk
    simp only [diff, uR, r₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb_int_spec]
    field_simp [ne_of_gt hI_posR]
    linarith
  have hdiff_norm : gaugeNorm K diff ≤ 4 := by
    rw [hdiff_eq]
    calc gaugeNorm K (uR + (-1 : ℝ) • r₀)
        ≤ gaugeNorm K uR + gaugeNorm K ((-1 : ℝ) • r₀) := hg_add _ _
      _ = gaugeNorm K uR + gaugeNorm K r₀ := by rw [hg_smul]; simp
      _ ≤ 1 + 3 := by
          have hu1 : gaugeNorm K uR ≤ 1 := by rw [hK_eq] at huK; exact huK
          linarith
      _ = 4 := by norm_num
  have hv_diff : gaugeNorm K ((1 / 4 : ℝ) • diff) ≤ 1 := by
    rw [hg_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  have hv_b0 : gaugeNorm K (ν₁⁻¹ • b 0) ≤ 1 := by
    rw [hg_smul, hb_att 0, abs_of_pos (inv_pos.mpr hν1_pos)]
    simp [ν₁, inv_mul_cancel₀ (ne_of_gt hν1_pos)]
  have hv_b1 : gaugeNorm K (ν₂⁻¹ • b 1) ≤ 1 := by
    rw [hg_smul, hb_att 1, abs_of_pos (inv_pos.mpr hν2_pos)]
    simp [ν₂, inv_mul_cancel₀ (ne_of_gt hν2_pos)]
  have hv_b2 : gaugeNorm K (ν₃⁻¹ • b 2) ≤ 1 := by
    rw [hg_smul, hb_att 2, abs_of_pos (inv_pos.mpr hν3_pos)]
    simp [ν₃, inv_mul_cancel₀ (ne_of_gt hν3_pos)]
  have hvol_le : (MeasureTheory.volume K).toReal ≤ 8 * ((I : ℝ) * latticeCovolume Λ) / (ν₁ * ν₂ * ν₃) := by
    have hI_ge1 : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI_pos
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hc₁_le : |(c₁ : ℝ)| ≤ 24 / ν₁ := by
    have hvol := cross_polytope_le_vol hK hK_eq hvol_lt ((1 / 4 : ℝ) • diff) (ν₂⁻¹ • b 1)
      (ν₃⁻¹ • b 2) hv_diff hv_b1 hv_b2
    let D : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![(1 / 4 : ℝ) * c₁, (1 / 4 : ℝ) * c₂, (1 / 4 : ℝ) * c₃],
        ![0, ν₂⁻¹, 0], ![0, 0, ν₃⁻¹]]
    have hmat : Matrix.of ![(1 / 4 : ℝ) • diff, ν₂⁻¹ • b 1, ν₃⁻¹ • b 2] =
        D * Matrix.of ![b 0, b 1, b 2] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i
      · simp [D, diff]; ring
      · simp [D, diff]
      · simp [D, diff]
    have hD_det : D.det = (1 / 4 : ℝ) * (c₁ : ℝ) * ν₂⁻¹ * ν₃⁻¹ := by
      rw [Matrix.det_fin_three]
      simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hmat, Matrix.det_mul, hD_det, abs_mul, hdet_Mb_real] at hvol
    have habsD : |(1 / 4 : ℝ) * (c₁ : ℝ) * ν₂⁻¹ * ν₃⁻¹| =
        (1 / 4 : ℝ) * |(c₁ : ℝ)| * ν₂⁻¹ * ν₃⁻¹ := by
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        abs_of_pos (inv_pos.mpr hν2_pos), abs_of_pos (inv_pos.mpr hν3_pos)]
    rw [habsD] at hvol
    have hcomb : (1 / 3 : ℝ) * |(c₁ : ℝ)| * ((I : ℝ) * latticeCovolume Λ / (ν₂ * ν₃)) ≤
        (8 / ν₁) * ((I : ℝ) * latticeCovolume Λ / (ν₂ * ν₃)) := by
      calc (1 / 3 : ℝ) * |(c₁ : ℝ)| * ((I : ℝ) * latticeCovolume Λ / (ν₂ * ν₃))
          = (4 / 3 : ℝ) * ((1 / 4 : ℝ) * |(c₁ : ℝ)| * ν₂⁻¹ * ν₃⁻¹ * ((I : ℝ) * latticeCovolume Λ)) := by
            field_simp [ne_of_gt hν2_pos, ne_of_gt hν3_pos]
        _ ≤ (MeasureTheory.volume K).toReal := hvol
        _ ≤ 8 * ((I : ℝ) * latticeCovolume Λ) / (ν₁ * ν₂ * ν₃) := hvol_le
        _ = (8 / ν₁) * ((I : ℝ) * latticeCovolume Λ / (ν₂ * ν₃)) := by
            field_simp [ne_of_gt hν1_pos, ne_of_gt hν2_pos, ne_of_gt hν3_pos]
    have h3 := le_of_mul_le_mul_right hcomb (by positivity : 0 < (I : ℝ) * latticeCovolume Λ / (ν₂ * ν₃))
    have h4 : 24 / ν₁ = 3 * (8 / ν₁) := by ring
    linarith
  have hc₂_le : |(c₂ : ℝ)| ≤ 24 / ν₂ := by
    have hvol := cross_polytope_le_vol hK hK_eq hvol_lt (ν₁⁻¹ • b 0) ((1 / 4 : ℝ) • diff)
      (ν₃⁻¹ • b 2) hv_b0 hv_diff hv_b2
    let D : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![ν₁⁻¹, 0, 0],
        ![(1 / 4 : ℝ) * c₁, (1 / 4 : ℝ) * c₂, (1 / 4 : ℝ) * c₃],
        ![0, 0, ν₃⁻¹]]
    have hmat : Matrix.of ![ν₁⁻¹ • b 0, (1 / 4 : ℝ) • diff, ν₃⁻¹ • b 2] =
        D * Matrix.of ![b 0, b 1, b 2] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i
      · simp [D, diff]
      · simp [D, diff]; ring
      · simp [D, diff]
    have hD_det : D.det = (1 / 4 : ℝ) * (c₂ : ℝ) * ν₁⁻¹ * ν₃⁻¹ := by
      rw [Matrix.det_fin_three]
      simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hmat, Matrix.det_mul, hD_det, abs_mul, hdet_Mb_real] at hvol
    have habsD : |(1 / 4 : ℝ) * (c₂ : ℝ) * ν₁⁻¹ * ν₃⁻¹| =
        (1 / 4 : ℝ) * |(c₂ : ℝ)| * ν₁⁻¹ * ν₃⁻¹ := by
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        abs_of_pos (inv_pos.mpr hν1_pos), abs_of_pos (inv_pos.mpr hν3_pos)]
    rw [habsD] at hvol
    have hcomb : (1 / 3 : ℝ) * |(c₂ : ℝ)| * ((I : ℝ) * latticeCovolume Λ / (ν₁ * ν₃)) ≤
        (8 / ν₂) * ((I : ℝ) * latticeCovolume Λ / (ν₁ * ν₃)) := by
      calc (1 / 3 : ℝ) * |(c₂ : ℝ)| * ((I : ℝ) * latticeCovolume Λ / (ν₁ * ν₃))
          = (4 / 3 : ℝ) * ((1 / 4 : ℝ) * |(c₂ : ℝ)| * ν₁⁻¹ * ν₃⁻¹ * ((I : ℝ) * latticeCovolume Λ)) := by
            field_simp [ne_of_gt hν1_pos, ne_of_gt hν3_pos]
        _ ≤ (MeasureTheory.volume K).toReal := hvol
        _ ≤ 8 * ((I : ℝ) * latticeCovolume Λ) / (ν₁ * ν₂ * ν₃) := hvol_le
        _ = (8 / ν₂) * ((I : ℝ) * latticeCovolume Λ / (ν₁ * ν₃)) := by
            field_simp [ne_of_gt hν1_pos, ne_of_gt hν2_pos, ne_of_gt hν3_pos]
    have h3 := le_of_mul_le_mul_right hcomb (by positivity : 0 < (I : ℝ) * latticeCovolume Λ / (ν₁ * ν₃))
    have h4 : 24 / ν₂ = 3 * (8 / ν₂) := by ring
    linarith
  have hc₃_le : |(c₃ : ℝ)| ≤ 24 / ν₃ := by
    have hvol := cross_polytope_le_vol hK hK_eq hvol_lt (ν₁⁻¹ • b 0) (ν₂⁻¹ • b 1)
      ((1 / 4 : ℝ) • diff) hv_b0 hv_b1 hv_diff
    let D : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![ν₁⁻¹, 0, 0],
        ![0, ν₂⁻¹, 0],
        ![(1 / 4 : ℝ) * c₁, (1 / 4 : ℝ) * c₂, (1 / 4 : ℝ) * c₃]]
    have hmat : Matrix.of ![ν₁⁻¹ • b 0, ν₂⁻¹ • b 1, (1 / 4 : ℝ) • diff] =
        D * Matrix.of ![b 0, b 1, b 2] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i
      · simp [D, diff]
      · simp [D, diff]
      · simp [D, diff]; ring
    have hD_det : D.det = (1 / 4 : ℝ) * (c₃ : ℝ) * ν₁⁻¹ * ν₂⁻¹ := by
      rw [Matrix.det_fin_three]
      simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hmat, Matrix.det_mul, hD_det, abs_mul, hdet_Mb_real] at hvol
    have habsD : |(1 / 4 : ℝ) * (c₃ : ℝ) * ν₁⁻¹ * ν₂⁻¹| =
        (1 / 4 : ℝ) * |(c₃ : ℝ)| * ν₁⁻¹ * ν₂⁻¹ := by
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        abs_of_pos (inv_pos.mpr hν1_pos), abs_of_pos (inv_pos.mpr hν2_pos)]
    rw [habsD] at hvol
    have hcomb : (1 / 3 : ℝ) * |(c₃ : ℝ)| * ((I : ℝ) * latticeCovolume Λ / (ν₁ * ν₂)) ≤
        (8 / ν₃) * ((I : ℝ) * latticeCovolume Λ / (ν₁ * ν₂)) := by
      calc (1 / 3 : ℝ) * |(c₃ : ℝ)| * ((I : ℝ) * latticeCovolume Λ / (ν₁ * ν₂))
          = (4 / 3 : ℝ) * ((1 / 4 : ℝ) * |(c₃ : ℝ)| * ν₁⁻¹ * ν₂⁻¹ * ((I : ℝ) * latticeCovolume Λ)) := by
            field_simp [ne_of_gt hν1_pos, ne_of_gt hν2_pos]
        _ ≤ (MeasureTheory.volume K).toReal := hvol
        _ ≤ 8 * ((I : ℝ) * latticeCovolume Λ) / (ν₁ * ν₂ * ν₃) := hvol_le
        _ = (8 / ν₃) * ((I : ℝ) * latticeCovolume Λ / (ν₁ * ν₂)) := by
            field_simp [ne_of_gt hν1_pos, ne_of_gt hν2_pos, ne_of_gt hν3_pos]
    have h3 := le_of_mul_le_mul_right hcomb (by positivity : 0 < (I : ℝ) * latticeCovolume Λ / (ν₁ * ν₂))
    have h4 : 24 / ν₃ = 3 * (8 / ν₃) := by ring
    linarith
  exact ⟨hc₁_le, hc₂_le, hc₃_le⟩

set_option maxHeartbeats 400000 in
private lemma card_prim_case3
    (Λ : Submodule ℤ (Fin 3 → ℝ))
    (K : Set (Fin 3 → ℝ)) (hK : IsSymmConvexBody K)
    (hK_eq : K = { x : Fin 3 → ℝ | gaugeNorm K x ≤ 1 })
    (hg_smul : ∀ (c : ℝ) (x : Fin 3 → ℝ), gaugeNorm K (c • x) = |c| * gaugeNorm K x)
    (hg_add : ∀ x y : Fin 3 → ℝ, gaugeNorm K (x + y) ≤ gaugeNorm K x + gaugeNorm K y)
    (hvol_lt : MeasureTheory.volume K < ⊤)
    (hcov_pos : 0 < latticeCovolume Λ)
    (b : Fin 3 → (Fin 3 → ℝ)) (hb_mem : ∀ i, b i ∈ Λ) (hb_indep : LinearIndependent ℝ b)
    (hb_att : ∀ i, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1))
    (hν1_pos : 0 < succMinima Λ K 1)
    (hν12 : succMinima Λ K 1 ≤ succMinima Λ K 2)
    (hν23 : succMinima Λ K 2 ≤ succMinima Λ K 3)
    (hν3_le : succMinima Λ K 3 ≤ 1)
    (hmink : succMinima Λ K 1 * succMinima Λ K 2 * succMinima Λ K 3 *
      (MeasureTheory.volume K).toReal ≤ 8 * latticeCovolume Λ)
    (f : Module.Basis (Fin 3) ℤ Λ)
    (f_int b_int : Fin 3 → (Fin 3 → ℤ))
    (hf_int_spec : ∀ i : Fin 3, (f i : Fin 3 → ℝ) = fun j => (f_int i j : ℝ))
    (hb_int_spec : ∀ i : Fin 3, b i = fun j => (b_int i j : ℝ))
    (hcov_eq_Mf : latticeCovolume Λ = ((Matrix.of f_int).det.natAbs : ℝ))
    (Q : ℕ) (hQ_cases : Q = 1 ∨ 7 ≤ Q) (hQ_sqf : Squarefree Q)
    (hQ_primes : ∀ p : ℕ, Nat.Prime p → p ∣ Q → 7 ≤ p)
    (hMf_det_ne : ∀ p : ℕ, Nat.Prime p → p ∣ Q → ((Matrix.of f_int).det : ZMod p) ≠ 0)
    (F : ℕ → MvPolynomial (Fin 3) ℤ)
    (hF : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ∣ Q →
      (∃ d : ℕ, (d = 2 ∨ d = 4 ∨ d = 6) ∧ MvPolynomial.IsHomogeneous (F p) d) ∧
      MvPolynomial.map (Int.castRingHom (ZMod p)) (F p) ≠ 0 ∧
      ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
        L.totalDegree = 1 →
        ¬ L ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (F p)))
    (C₀ C : ℝ) (hC₀_pos : 0 < C₀) (hC_ge1 : (61000000 : ℝ) ≤ C) (hC_ge2 : 2400000 * C₀ ≤ C)
    (hC₀ : ∀ (Q : ℕ), 7 ≤ Q → Squarefree Q → (∀ p : ℕ, p.Prime → p ∣ Q → 7 ≤ p) →
      ∀ (I : ℕ), 1 ≤ I → I ≤ 6 →
      ∀ (a₁ a₂ a₃ : ℕ), a₁ < I → a₂ < I → a₃ < I →
      ∀ (C₁ C₂ C₃ : ℝ), 2 ≤ C₂ → C₂ ≤ C₁ → 0 ≤ C₃ → C₃ ≤ C₂ →
        (24 ≤ C₂ ∨ (I = 1 ∧ a₂ = 0 ∧ a₃ = 0 ∧ C₃ = 0)) →
      ∀ (S : Finset (ℤ × ℤ × ℤ)),
        (∀ c ∈ S, |(c.1 : ℝ)| ≤ C₁ ∧ |(c.2.1 : ℝ)| ≤ C₂ ∧ |(c.2.2 : ℝ)| ≤ C₃) →
        (∀ p : ℕ, p.Prime → p ∣ Q → ∀ c₂ c₃ : ℤ,
          ¬ (p ∣ Int.gcd ((I : ℤ) * c₂ + (a₂ : ℤ)) ((I : ℤ) * c₃ + (a₃ : ℤ))) →
          ((S.filter (fun c => c.2.1 = c₂ ∧ c.2.2 = c₃)).image
            (fun c => (c.1 : ZMod p))).card ≤ 6) →
        (S.filter (fun c =>
          (I : ℤ) * c.2.1 + (a₂ : ℤ) = 0 ∧ (I : ℤ) * c.2.2 + (a₃ : ℤ) = 0)).card ≤ 2 →
        (S.card : ℝ) ≤
          C₀ * ((Q : ℝ) ^ 2 +
            (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * C₁ * C₂ * (C₃ + 1))) :
    (Set.ncard { u : Fin 3 → ℤ |
        (fun i => (u i : ℝ)) ∈ Λ ∧
        (fun i => (u i : ℝ)) ∈ K ∧
        IsPrimVec u ∧
        ∀ p : ℕ, Nat.Prime p → p ∣ Q → (p : ℤ) ∣ MvPolynomial.eval u (F p) } : ℝ) ≤
      C * ((Q : ℝ) ^ 2 + (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) *
        ((MeasureTheory.volume K).toReal / latticeCovolume Λ)) := by
  classical
  set ν₁ : ℝ := succMinima Λ K 1
  set ν₂ : ℝ := succMinima Λ K 2
  set ν₃ : ℝ := succMinima Λ K 3
  have hν2_pos : 0 < ν₂ := lt_of_lt_of_le hν1_pos hν12
  have hν3_pos : 0 < ν₃ := lt_of_lt_of_le hν2_pos hν23
  set U : Set (Fin 3 → ℤ) :=
    { u : Fin 3 → ℤ |
      (fun i => (u i : ℝ)) ∈ Λ ∧
      (fun i => (u i : ℝ)) ∈ K ∧
      IsPrimVec u ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ Q → (p : ℤ) ∣ MvPolynomial.eval u (F p) }
  let M_f : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of f_int
  let M_b : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of b_int
  let T : Matrix (Fin 3) (Fin 3) ℤ := fun i j => f.repr ⟨b i, hb_mem i⟩ j
  have hMb_eq : M_b = T * M_f := by
    ext i k
    have hsum := f.sum_repr ⟨b i, hb_mem i⟩
    have hval : b i = ∑ j : Fin 3, (T i j : ℝ) • (f j : Fin 3 → ℝ) := by
      have h1 : b i = ((∑ j : Fin 3, T i j • f j : Λ) : Fin 3 → ℝ) := by
        rw [show (∑ j : Fin 3, T i j • f j : Λ) = ⟨b i, hb_mem i⟩ from hsum]
      rw [h1, AddSubmonoidClass.coe_finsetSum]
      apply Finset.sum_congr rfl
      intro j _
      rw [SetLike.val_smul, zsmul_eq_rsmul]
    have hk := congrFun hval k
    have hr : ((M_b i k : ℤ) : ℝ) = (((T * M_f) i k : ℤ) : ℝ) := by
      simp only [M_b, Matrix.of_apply, Matrix.mul_apply, M_f, Int.cast_sum, Int.cast_mul]
      have hbi : (b_int i k : ℝ) = b i k := by simp [hb_int_spec i]
      rw [hbi, hk]
      simp [Finset.sum_apply, hf_int_spec]
    exact Int.cast_injective hr
  have hMb_det_eq : M_b.det = T.det * M_f.det := by
    rw [hMb_eq, Matrix.det_mul]
  have hMb_det_ne_zero : M_b.det ≠ 0 := by
    intro h0
    have hmat : Matrix.of b = M_b.map (Int.castRingHom ℝ) := by
      ext i j; simp [M_b, hb_int_spec i]
    have hdet_real : (Matrix.of b).det = 0 := by
      rw [hmat, det_map_intCast, h0, Int.cast_zero]
    exact det_of_linearIndependent_ne_zero hb_indep hdet_real
  have hT_det_ne_zero : T.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hMb_det_eq
    exact hMb_det_ne_zero hMb_det_eq
  set I : ℕ := T.det.natAbs
  have hI_pos : 1 ≤ I := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hT_det_ne_zero)
  have hdet_Mb_real : |Matrix.det (Matrix.of ![b 0, b 1, b 2])| = (I : ℝ) * latticeCovolume Λ := by
    have hmat : Matrix.of ![b 0, b 1, b 2] = M_b.map (Int.castRingHom ℝ) := by
      ext i j
      fin_cases i <;> simp [M_b, hb_int_spec]
    rw [hmat, det_map_intCast, hMb_det_eq, Int.cast_mul, abs_mul,
      ← natAbs_cast_eq_abs, ← natAbs_cast_eq_abs, hcov_eq_Mf]
  have hcross_vol : (4 : ℝ) / 3 * ((I : ℝ) * latticeCovolume Λ / (ν₁ * ν₂ * ν₃)) ≤
      (MeasureTheory.volume K).toReal := by
    let v₁ : Fin 3 → ℝ := ν₁⁻¹ • b 0
    let v₂ : Fin 3 → ℝ := ν₂⁻¹ • b 1
    let v₃ : Fin 3 → ℝ := ν₃⁻¹ • b 2
    have hv1 : gaugeNorm K v₁ ≤ 1 := by
      rw [hg_smul, hb_att 0, abs_of_pos (inv_pos.mpr hν1_pos)]
      simp [ν₁, inv_mul_cancel₀ (ne_of_gt hν1_pos)]
    have hv2 : gaugeNorm K v₂ ≤ 1 := by
      rw [hg_smul, hb_att 1, abs_of_pos (inv_pos.mpr hν2_pos)]
      simp [ν₂, inv_mul_cancel₀ (ne_of_gt hν2_pos)]
    have hv3 : gaugeNorm K v₃ ≤ 1 := by
      rw [hg_smul, hb_att 2, abs_of_pos (inv_pos.mpr hν3_pos)]
      simp [ν₃, inv_mul_cancel₀ (ne_of_gt hν3_pos)]
    have hvol := cross_polytope_le_vol hK hK_eq hvol_lt v₁ v₂ v₃ hv1 hv2 hv3
    let D : Matrix (Fin 3) (Fin 3) ℝ := ![![ν₁⁻¹, 0, 0], ![0, ν₂⁻¹, 0], ![0, 0, ν₃⁻¹]]
    have hmat : Matrix.of ![v₁, v₂, v₃] = D * Matrix.of ![b 0, b 1, b 2] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [D, v₁, v₂, v₃]
    have hD_det : D.det = (ν₁ * ν₂ * ν₃)⁻¹ := by
      rw [Matrix.det_fin_three]
      simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_inv]
      ring
    rw [hmat, Matrix.det_mul, hD_det, abs_mul,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < ν₁ * ν₂ * ν₃)), hdet_Mb_real] at hvol
    simpa [div_eq_inv_mul] using hvol
  have hI_le6 : I ≤ 6 := by
    have h2 : (MeasureTheory.volume K).toReal ≤ 8 * latticeCovolume Λ / (ν₁ * ν₂ * ν₃) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h1 : (4 : ℝ) / 3 * (I : ℝ) * (latticeCovolume Λ / (ν₁ * ν₂ * ν₃)) ≤
        8 * (latticeCovolume Λ / (ν₁ * ν₂ * ν₃)) := by
      calc (4 : ℝ) / 3 * (I : ℝ) * (latticeCovolume Λ / (ν₁ * ν₂ * ν₃))
          = (4 : ℝ) / 3 * ((I : ℝ) * latticeCovolume Λ / (ν₁ * ν₂ * ν₃)) := by ring
        _ ≤ (MeasureTheory.volume K).toReal := hcross_vol
        _ ≤ 8 * latticeCovolume Λ / (ν₁ * ν₂ * ν₃) := h2
        _ = 8 * (latticeCovolume Λ / (ν₁ * ν₂ * ν₃)) := by ring
    have h3 : (4 : ℝ) / 3 * (I : ℝ) ≤ 8 :=
      le_of_mul_le_mul_right h1 (by positivity : 0 < latticeCovolume Λ / (ν₁ * ν₂ * ν₃))
    have h4 : (I : ℝ) ≤ 6 := by linarith
    exact_mod_cast h4
  have hinv_ν123 : 1 / (ν₁ * ν₂ * ν₃) ≤
      (3 / 4 : ℝ) * ((MeasureTheory.volume K).toReal / latticeCovolume Λ) := by
    have hI_ge1 : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI_pos
    have h1 : (4 : ℝ) / 3 * (latticeCovolume Λ / (ν₁ * ν₂ * ν₃)) ≤ (MeasureTheory.volume K).toReal := by
      have hcov_le : latticeCovolume Λ ≤ (I : ℝ) * latticeCovolume Λ := by nlinarith
      calc (4 : ℝ) / 3 * (latticeCovolume Λ / (ν₁ * ν₂ * ν₃))
          ≤ (4 : ℝ) / 3 * ((I : ℝ) * latticeCovolume Λ / (ν₁ * ν₂ * ν₃)) := by gcongr
        _ ≤ (MeasureTheory.volume K).toReal := hcross_vol
    rw [div_le_iff₀ (by positivity)]
    have h2 : (4 / 3 : ℝ) * latticeCovolume Λ ≤ (MeasureTheory.volume K).toReal * (ν₁ * ν₂ * ν₃) := by
      have := (div_le_iff₀ (by positivity)).mp (show latticeCovolume Λ / (ν₁ * ν₂ * ν₃) ≤
        (3 / 4 : ℝ) * (MeasureTheory.volume K).toReal by linarith)
      linarith
    calc (1 : ℝ) ≤ ((3 / 4 : ℝ) * (MeasureTheory.volume K).toReal * (ν₁ * ν₂ * ν₃)) / latticeCovolume Λ :=
          (one_le_div hcov_pos).mpr (by linarith)
      _ = (3 / 4 : ℝ) * ((MeasureTheory.volume K).toReal / latticeCovolume Λ) * (ν₁ * ν₂ * ν₃) := by
          ring
  let s_sgn : ℤ := if 0 < T.det then 1 else -1
  have hs_Tdet : s_sgn * T.det = (I : ℤ) := by
    dsimp only [s_sgn, I]
    split_ifs with h
    · rw [one_mul, Int.natAbs_of_nonneg (le_of_lt h)]
    · push Not at h
      have hlt : T.det < 0 := lt_of_le_of_ne h hT_det_ne_zero
      rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)]
  have hI_smul_mem : ∀ u : Fin 3 → ℤ, (fun i => (u i : ℝ)) ∈ Λ →
      ∃ w : Fin 3 → ℤ, ∀ k : Fin 3, (I : ℤ) * u k = ∑ i : Fin 3, w i * b_int i k := by
    intro u huΛ
    let y : Fin 3 → ℤ := fun j => f.repr ⟨(fun i => (u i : ℝ)), huΛ⟩ j
    have hu_eq_y : ∀ k : Fin 3, u k = ∑ j : Fin 3, y j * f_int j k := by
      intro k
      have hsum := f.sum_repr ⟨(fun i => (u i : ℝ)), huΛ⟩
      have hval : (fun i => (u i : ℝ)) = ∑ j : Fin 3, (y j : ℝ) • (f j : Fin 3 → ℝ) := by
        have h1 : (fun i => (u i : ℝ)) = ((∑ j : Fin 3, y j • f j : Λ) : Fin 3 → ℝ) := by
          rw [show (∑ j : Fin 3, y j • f j : Λ) = ⟨(fun i => (u i : ℝ)), huΛ⟩ from hsum]
        rw [h1, AddSubmonoidClass.coe_finsetSum]
        apply Finset.sum_congr rfl
        intro j _
        rw [SetLike.val_smul, zsmul_eq_rsmul]
      have hk := congrFun hval k
      have hr : (u k : ℝ) = ((∑ j : Fin 3, y j * f_int j k : ℤ) : ℝ) := by
        rw [hk]; simp [Finset.sum_apply, hf_int_spec]
      exact Int.cast_injective hr
    let w : Fin 3 → ℤ := fun i => s_sgn * ∑ r : Fin 3, y r * T.adjugate r i
    refine ⟨w, fun k => ?_⟩
    calc (I : ℤ) * u k
        = (s_sgn * T.det) * ∑ j : Fin 3, y j * f_int j k := by rw [← hs_Tdet, hu_eq_y k]
      _ = s_sgn * ∑ j : Fin 3, (T.det * y j) * f_int j k := by
          rw [mul_assoc, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = s_sgn * ∑ j : Fin 3, (∑ r : Fin 3, y r * (T.adjugate * T) r j) * f_int j k := by
          congr 1; apply Finset.sum_congr rfl; intro j _
          rw [Matrix.adjugate_mul]
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
      _ = s_sgn * ∑ j : Fin 3, (∑ r : Fin 3, y r * ∑ i : Fin 3, T.adjugate r i * T i j) * f_int j k := by
          simp only [Matrix.mul_apply]
      _ = ∑ i : Fin 3, (s_sgn * ∑ r : Fin 3, y r * T.adjugate r i) *
            (∑ j : Fin 3, T i j * f_int j k) := by
          simp only [Fin.sum_univ_three]
          ring
      _ = ∑ i : Fin 3, w i * b_int i k := by
          apply Finset.sum_congr rfl; intro i _
          have hb_ik : b_int i k = ∑ j : Fin 3, T i j * f_int j k := by
            have := congrFun (congrFun hMb_eq i) k
            simpa [M_b, M_f, Matrix.mul_apply] using this
          rw [← hb_ik]
  set C₁ : ℝ := 24 / ν₁
  set C₂ : ℝ := 24 / ν₂
  set C₃ : ℝ := 24 / ν₃
  have hC₃_ge24 : 24 ≤ C₃ := (le_div_iff₀ hν3_pos).mpr (by linarith)
  have hC₃_le_C₂ : C₃ ≤ C₂ := (div_le_div_iff₀ hν3_pos hν2_pos).mpr (by nlinarith)
  have hC₂_le_C₁ : C₂ ≤ C₁ := (div_le_div_iff₀ hν2_pos hν1_pos).mpr (by nlinarith)
  let B_box : Finset (ℤ × ℤ × ℤ) := (intBox C₁) ×ˢ ((intBox C₂) ×ˢ (intBox C₃))
  let v_ac : (Fin I × Fin I × Fin I) → (ℤ × ℤ × ℤ) → (Fin 3 → ℤ) :=
    fun a c k =>
      ((I : ℤ) * c.1 + (a.1.1 : ℤ)) * b_int 0 k +
      ((I : ℤ) * c.2.1 + (a.2.1.1 : ℤ)) * b_int 1 k +
      ((I : ℤ) * c.2.2 + (a.2.2.1 : ℤ)) * b_int 2 k
  let u_ac : (Fin I × Fin I × Fin I) → (ℤ × ℤ × ℤ) → (Fin 3 → ℤ) :=
    fun a c k => v_ac a c k / (I : ℤ)
  let S_a : (Fin I × Fin I × Fin I) → Finset (ℤ × ℤ × ℤ) :=
    fun a => B_box.filter (fun c => (∀ k : Fin 3, (I : ℤ) ∣ v_ac a c k) ∧ u_ac a c ∈ U)
  let bigU : Finset (Fin 3 → ℤ) :=
    Finset.univ.biUnion (fun a : Fin I × Fin I × Fin I => (S_a a).image (u_ac a))
  have hU_sub_big : U ⊆ (bigU : Set (Fin 3 → ℤ)) := by
    intro u hu
    rcases hI_smul_mem u hu.1 with ⟨w, hw⟩
    have hI_posZ : (0 : ℤ) < (I : ℤ) := by exact_mod_cast hI_pos
    obtain ⟨c₁, a₁, hw0⟩ := int_div_mod_fin (w 0) hI_pos
    obtain ⟨c₂, a₂, hw1⟩ := int_div_mod_fin (w 1) hI_pos
    obtain ⟨c₃, a₃, hw2⟩ := int_div_mod_fin (w 2) hI_pos
    let a : Fin I × Fin I × Fin I := (a₁, a₂, a₃)
    let c : ℤ × ℤ × ℤ := (c₁, c₂, c₃)
    have hv_eq : ∀ k : Fin 3, (I : ℤ) * u k = v_ac a c k := by
      intro k
      simp only [v_ac, a, c, hw0, hw1, hw2]
      simpa [Fin.sum_univ_three, add_assoc] using hw k
    have hdvd_v : ∀ k : Fin 3, (I : ℤ) ∣ v_ac a c k := fun k => ⟨u k, (hv_eq k).symm⟩
    have hu_eq : u_ac a c = u := by
      ext k
      simp only [u_ac, ← hv_eq k]
      exact Int.mul_ediv_cancel_left (u k) (ne_of_gt hI_posZ)
    have hbounds := case3_coord_bounds Λ K hK hK_eq hg_smul hg_add hvol_lt hcov_pos
      b b_int hb_int_spec hb_att hν1_pos hν12 hν23 hν3_le hmink I hI_pos hdet_Mb_real
      a₁ a₂ a₃ c₁ c₂ c₃ u hu.2.1 hv_eq
    have hc_box : c ∈ B_box := by
      simp only [B_box, Finset.mem_product, c]
      exact ⟨mem_intBox_of_abs_le hbounds.1, mem_intBox_of_abs_le hbounds.2.1,
        mem_intBox_of_abs_le hbounds.2.2⟩
    have hc_Sa : c ∈ S_a a := by
      rw [Finset.mem_filter]
      exact ⟨hc_box, hdvd_v, hu_eq.symm ▸ hu⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ⟨c, hc_Sa, hu_eq⟩⟩
  have hU_le_sum : (Set.ncard U : ℝ) ≤ ∑ a : Fin I × Fin I × Fin I, ((S_a a).card : ℝ) := by
    have h1 : Set.ncard U ≤ ∑ a : Fin I × Fin I × Fin I, (S_a a).card := by
      calc Set.ncard U ≤ Set.ncard (bigU : Set (Fin 3 → ℤ)) :=
            Set.ncard_le_ncard hU_sub_big (Finset.finite_toSet _)
        _ = bigU.card := Set.ncard_coe_finset _
        _ ≤ ∑ a : Fin I × Fin I × Fin I, ((S_a a).image (u_ac a)).card := Finset.card_biUnion_le
        _ ≤ ∑ a : Fin I × Fin I × Fin I, (S_a a).card :=
            Finset.sum_le_sum (fun a _ => Finset.card_image_le)
    exact_mod_cast h1
  have hcard_idx : (Fintype.card (Fin I × Fin I × Fin I) : ℝ) ≤ 216 := by
    have h1 : Fintype.card (Fin I × Fin I × Fin I) = I * (I * I) := by simp
    rw [h1]
    have hI6 : (I : ℝ) ≤ 6 := by exact_mod_cast hI_le6
    push_cast
    nlinarith
  rcases hQ_cases with rfl | hQ7
  · have hSa_le : ∀ a : Fin I × Fin I × Fin I,
        ((S_a a).card : ℝ) ≤ (2 * C₁ + 1) * (2 * C₂ + 1) * (2 * C₃ + 1) := by
      intro a
      have h1 : (S_a a).card ≤ B_box.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (B_box.card : ℝ) =
          ((intBox C₁).card : ℝ) * ((intBox C₂).card : ℝ) * ((intBox C₃).card : ℝ) := by
        simp [B_box, mul_assoc]
      have h12 : ((intBox C₁).card : ℝ) * ((intBox C₂).card : ℝ) ≤ (2 * C₁ + 1) * (2 * C₂ + 1) :=
        mul_le_mul (card_intBox_le (by positivity)) (card_intBox_le (by positivity))
          (Nat.cast_nonneg _) (by positivity)
      calc ((S_a a).card : ℝ) ≤ (B_box.card : ℝ) := by exact_mod_cast h1
        _ = ((intBox C₁).card : ℝ) * ((intBox C₂).card : ℝ) * ((intBox C₃).card : ℝ) := h2
        _ ≤ (2 * C₁ + 1) * (2 * C₂ + 1) * (2 * C₃ + 1) :=
            mul_le_mul h12 (card_intBox_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
    have hbox_le : (2 * C₁ + 1) * (2 * C₂ + 1) * (2 * C₃ + 1) ≤
        279936 * ((MeasureTheory.volume K).toReal / latticeCovolume Λ) := by
      have h1 : 2 * C₁ + 1 ≤ 3 * C₁ := by linarith
      have h2 : 2 * C₂ + 1 ≤ 3 * C₂ := by linarith
      have h3 : 2 * C₃ + 1 ≤ 3 * C₃ := by linarith
      calc (2 * C₁ + 1) * (2 * C₂ + 1) * (2 * C₃ + 1)
          ≤ (3 * C₁) * (3 * C₂) * (3 * C₃) := by gcongr
        _ = 373248 * (1 / (ν₁ * ν₂ * ν₃)) := by simp only [C₁, C₂, C₃]; ring
        _ ≤ 373248 * ((3 / 4 : ℝ) * ((MeasureTheory.volume K).toReal / latticeCovolume Λ)) := by
            gcongr
        _ = 279936 * ((MeasureTheory.volume K).toReal / latticeCovolume Λ) := by ring
    have hsmall : smallOmega 1 = 0 := by simp [smallOmega]
    rw [hsmall]
    simp only [Nat.cast_one, one_pow, pow_zero, Real.one_rpow, mul_one, one_mul]
    have hvol_nn : 0 ≤ (MeasureTheory.volume K).toReal / latticeCovolume Λ := by positivity
    calc (Set.ncard U : ℝ)
        ≤ ∑ a : Fin I × Fin I × Fin I, ((S_a a).card : ℝ) := hU_le_sum
      _ ≤ ∑ _a : Fin I × Fin I × Fin I,
            (279936 * ((MeasureTheory.volume K).toReal / latticeCovolume Λ)) :=
          Finset.sum_le_sum (fun a _ => le_trans (hSa_le a) hbox_le)
      _ = (Fintype.card (Fin I × Fin I × Fin I) : ℝ) *
            (279936 * ((MeasureTheory.volume K).toReal / latticeCovolume Λ)) := by simp
      _ ≤ 216 * (279936 * ((MeasureTheory.volume K).toReal / latticeCovolume Λ)) := by gcongr
      _ ≤ C * (1 + (MeasureTheory.volume K).toReal / latticeCovolume Λ) :=
          combine_bound_case3_Q1 hC_ge1 hvol_nn
  · have hC123 : C₁ * C₂ * (C₃ + 1) ≤
        10800 * ((MeasureTheory.volume K).toReal / latticeCovolume Λ) := by
      have h3 : C₃ + 1 ≤ 25 / ν₃ := by
        have h1 : 1 ≤ 1 / ν₃ := (one_le_div hν3_pos).mpr hν3_le
        have h25 : 25 / ν₃ = 24 / ν₃ + 1 / ν₃ := by ring
        simp only [C₃]; linarith
      calc C₁ * C₂ * (C₃ + 1) ≤ (24 / ν₁) * (24 / ν₂) * (25 / ν₃) := by gcongr
        _ = 14400 * (1 / (ν₁ * ν₂ * ν₃)) := by ring
        _ ≤ 14400 * ((3 / 4 : ℝ) * ((MeasureTheory.volume K).toReal / latticeCovolume Λ)) := by
            gcongr
        _ = 10800 * ((MeasureTheory.volume K).toReal / latticeCovolume Λ) := by ring
    have hSa_bound : ∀ a : Fin I × Fin I × Fin I,
        ((S_a a).card : ℝ) ≤
          C₀ * ((Q : ℝ) ^ 2 +
            (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) * (C₁ * C₂ * (C₃ + 1))) := by
      intro a
      have hSa_box : ∀ c ∈ S_a a, |(c.1 : ℝ)| ≤ C₁ ∧ |(c.2.1 : ℝ)| ≤ C₂ ∧ |(c.2.2 : ℝ)| ≤ C₃ := by
        intro c hc
        have hmem := (Finset.mem_filter.mp hc).1
        simp only [B_box, Finset.mem_product] at hmem
        exact ⟨abs_le_of_mem_intBox hmem.1, abs_le_of_mem_intBox hmem.2.1,
          abs_le_of_mem_intBox hmem.2.2⟩
      have hSa_cong : ∀ p : ℕ, p.Prime → p ∣ Q → ∀ c₂ c₃ : ℤ,
          ¬ (p ∣ Int.gcd ((I : ℤ) * c₂ + (a.2.1.1 : ℤ)) ((I : ℤ) * c₃ + (a.2.2.1 : ℤ))) →
          (((S_a a).filter (fun c => c.2.1 = c₂ ∧ c.2.2 = c₃)).image
            (fun c => (c.1 : ZMod p))).card ≤ 6 := by
        intro p hp hpQ c₂ c₃ hnot
        have : Fact (Nat.Prime p) := ⟨hp⟩
        rcases hF p hpQ with ⟨⟨d, hd, hFp_hom⟩, hFp_ne, hFp_no_lin⟩
        have hp7 : 7 ≤ p := hQ_primes p hp hpQ
        have hI_ne_p : (I : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ I := (ZMod.natCast_eq_zero_iff I p).mp h0
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        have hT_det_ne_p : (T.det : ZMod p) ≠ 0 := by
          intro h0
          have hdvd_int : (p : ℤ) ∣ T.det := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
          have hdvd_nat : p ∣ I := Int.ofNat_dvd_left.mp hdvd_int
          have hle := Nat.le_of_dvd (by omega) hdvd_nat
          omega
        have hMb_det_ne_p : (M_b.transpose.det : ZMod p) ≠ 0 := by
          rw [Matrix.det_transpose, hMb_det_eq, Int.cast_mul]
          exact mul_ne_zero hT_det_ne_p (hMf_det_ne p hp hpQ)
        apply root_count_after_linear_change p (F p) d hd hFp_hom hFp_ne hFp_no_lin
          M_b.transpose hMb_det_ne_p I hI_ne_p a.1.1
          ((I : ℤ) * c₂ + (a.2.1.1 : ℤ)) ((I : ℤ) * c₃ + (a.2.2.1 : ℤ)) hnot
        intro c hc
        rw [Finset.mem_filter] at hc
        have hc_Sa := hc.1
        have hc2_eq : c.2.1 = c₂ := hc.2.1
        have hc3_eq : c.2.2 = c₃ := hc.2.2
        have hdvd_v := (Finset.mem_filter.mp hc_Sa).2.1
        have hu_mem := (Finset.mem_filter.mp hc_Sa).2.2
        refine ⟨u_ac a c, hu_mem.2.2.2 p hp hpQ, ?_⟩
        intro i
        have hI_mul : (I : ℤ) * u_ac a c i = v_ac a c i := Int.mul_ediv_cancel' (hdvd_v i)
        rw [hI_mul, Fin.sum_univ_three]
        simp only [v_ac, hc2_eq, hc3_eq, Matrix.transpose_apply,
          M_b, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      have hSa_zero : ((S_a a).filter (fun c =>
          (I : ℤ) * c.2.1 + (a.2.1.1 : ℤ) = 0 ∧ (I : ℤ) * c.2.2 + (a.2.2.1 : ℤ) = 0)).card ≤ 2 := by
        let F_filt := (S_a a).filter (fun c =>
          (I : ℤ) * c.2.1 + (a.2.1.1 : ℤ) = 0 ∧ (I : ℤ) * c.2.2 + (a.2.2.1 : ℤ) = 0)
        have hinj : Set.InjOn (u_ac a) (F_filt : Set (ℤ × ℤ × ℤ)) := by
          intro c₁ hc₁ c₂ hc₂ heq
          have hc1_Sa := (Finset.mem_filter.mp hc₁).1
          have hc2_Sa := (Finset.mem_filter.mp hc₂).1
          have hd1 := (Finset.mem_filter.mp hc1_Sa).2.1
          have hd2 := (Finset.mem_filter.mp hc2_Sa).2.1
          have hv_eq : ∀ k : Fin 3, v_ac a c₁ k = v_ac a c₂ k := by
            intro k
            have h1 : (I : ℤ) * u_ac a c₁ k = v_ac a c₁ k := Int.mul_ediv_cancel' (hd1 k)
            have h2 : (I : ℤ) * u_ac a c₂ k = v_ac a c₂ k := Int.mul_ediv_cancel' (hd2 k)
            rw [← h1, ← h2, heq]
          have hlin : ((I : ℝ) * ((c₁.1 - c₂.1 : ℤ) : ℝ)) • b 0 +
              ((I : ℝ) * ((c₁.2.1 - c₂.2.1 : ℤ) : ℝ)) • b 1 +
              ((I : ℝ) * ((c₁.2.2 - c₂.2.2 : ℤ) : ℝ)) • b 2 = 0 := by
            ext k
            have hk := congrArg (Int.cast : ℤ → ℝ) (hv_eq k)
            simp only [v_ac, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hk
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
              hb_int_spec, Int.cast_sub]
            linarith
          have hcoef := Fintype.linearIndependent_iff.mp hb_indep
            ![(I : ℝ) * ((c₁.1 - c₂.1 : ℤ) : ℝ),
              (I : ℝ) * ((c₁.2.1 - c₂.2.1 : ℤ) : ℝ),
              (I : ℝ) * ((c₁.2.2 - c₂.2.2 : ℤ) : ℝ)]
            (by simpa [Fin.sum_univ_three, add_assoc] using hlin)
          have h0 : c₁.1 = c₂.1 := by
            have h := hcoef 0
            simp at h
            exact Int.cast_injective (sub_eq_zero.mp (h.resolve_left (by omega)))
          have h1 : c₁.2.1 = c₂.2.1 := by
            have h := hcoef 1
            simp at h
            exact Int.cast_injective (sub_eq_zero.mp (h.resolve_left (by omega)))
          have h2 : c₁.2.2 = c₂.2.2 := by
            have h := hcoef 2
            simp at h
            exact Int.cast_injective (sub_eq_zero.mp (h.resolve_left (by omega)))
          exact Prod.ext h0 (Prod.ext h1 h2)
        rw [← Finset.card_image_of_injOn hinj]
        by_cases hemp : (F_filt.image (u_ac a)) = ∅
        · simp [hemp]
        · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hmem_line : ∀ u ∈ F_filt.image (u_ac a),
              IsPrimVec u ∧ (fun k => (u k : ℝ)) ∈ Submodule.span ℝ ({b 0} : Set (Fin 3 → ℝ)) := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
            rw [Finset.mem_filter] at hc
            have hc_Sa := hc.1
            have hz2 : (I : ℤ) * c.2.1 + (a.2.1.1 : ℤ) = 0 := hc.2.1
            have hz3 : (I : ℤ) * c.2.2 + (a.2.2.1 : ℤ) = 0 := hc.2.2
            have hd := (Finset.mem_filter.mp hc_Sa).2.1
            have hu_U := (Finset.mem_filter.mp hc_Sa).2.2
            refine ⟨hu_U.2.2.1, Submodule.mem_span_singleton.mpr ?_⟩
            refine ⟨(((I : ℤ) * c.1 + (a.1.1 : ℤ) : ℤ) : ℝ) / (I : ℝ), ?_⟩
            ext k
            have hI_mul : (I : ℤ) * u_ac a c k = v_ac a c k := Int.mul_ediv_cancel' (hd k)
            have hk := congrArg (Int.cast : ℤ → ℝ) hI_mul
            simp only [v_ac, hz2, hz3, zero_mul, add_zero, Int.cast_mul, Int.cast_natCast] at hk
            have hI_neR : (I : ℝ) ≠ 0 := by positivity
            simp only [Pi.smul_apply, smul_eq_mul, hb_int_spec]
            field_simp [hI_neR]
            linarith
          have hu₀_props := hmem_line u₀ hu₀
          have hsub : F_filt.image (u_ac a) ⊆ {u₀, -u₀} := by
            intro u hu
            have hu_props := hmem_line u hu
            rcases prim_vecs_on_line_eq_or_neg
              hu₀_props.1 hu_props.1 hu₀_props.2 hu_props.2 with rfl | rfl
            · simp
            · simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hbnd := hC₀ Q hQ7 hQ_sqf hQ_primes I hI_pos hI_le6 a.1.1 a.2.1.1 a.2.2.1
        a.1.2 a.2.1.2 a.2.2.2 C₁ C₂ C₃ (by linarith) hC₂_le_C₁ (by positivity) hC₃_le_C₂
        (Or.inl (by linarith)) (S_a a) hSa_box hSa_cong hSa_zero
      have hrpow_eq : (-(1 / 4 : ℝ)) = (-1 / 4 : ℝ) := by ring
      rw [hrpow_eq] at hbnd
      exact le_trans hbnd (le_of_eq (by ring))
    have hfactor_nn : 0 ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) := by positivity
    have hterm_nn : 0 ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) *
        ((MeasureTheory.volume K).toReal / latticeCovolume Λ) := by positivity
    have hQ2_nn : 0 ≤ (Q : ℝ) ^ 2 := by positivity
    calc (Set.ncard U : ℝ)
        ≤ ∑ a : Fin I × Fin I × Fin I, ((S_a a).card : ℝ) := hU_le_sum
      _ ≤ ∑ _a : Fin I × Fin I × Fin I,
            (C₀ * ((Q : ℝ) ^ 2 +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) * (C₁ * C₂ * (C₃ + 1)))) :=
          Finset.sum_le_sum (fun a _ => hSa_bound a)
      _ = (Fintype.card (Fin I × Fin I × Fin I) : ℝ) *
            (C₀ * ((Q : ℝ) ^ 2 +
              (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) * (C₁ * C₂ * (C₃ + 1)))) := by simp
      _ ≤ 216 * (C₀ * ((Q : ℝ) ^ 2 +
            (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) *
              (10800 * ((MeasureTheory.volume K).toReal / latticeCovolume Λ)))) := by gcongr
      _ = 216 * (C₀ * ((Q : ℝ) ^ 2 +
            10800 * ((7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) *
              ((MeasureTheory.volume K).toReal / latticeCovolume Λ)))) := by ring
      _ ≤ C * ((Q : ℝ) ^ 2 + (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) *
            ((MeasureTheory.volume K).toReal / latticeCovolume Λ)) :=
          combine_bound_case3_Q7 hC₀_pos hC_ge2 hQ2_nn hterm_nn

theorem card_prim_lattice_nl_3d :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Λ : Submodule ℤ (Fin 3 → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
        (∀ x ∈ Λ, ∃ u : Fin 3 → ℤ, x = fun i => (u i : ℝ)) →
        ∀ (K : Set (Fin 3 → ℝ)), IsSymmConvexBody K →
        ∀ (Q : ℕ), 1 ≤ Q → Squarefree Q →
          (∀ p : ℕ, Nat.Prime p → p ∣ Q → 7 ≤ p) →
          Nat.Coprime Q (Nat.floor (latticeCovolume Λ)) →
        ∀ (F : ℕ → MvPolynomial (Fin 3) ℤ),
          (∀ (p : ℕ) [Fact (Nat.Prime p)], p ∣ Q →
            (∃ d : ℕ, (d = 2 ∨ d = 4 ∨ d = 6) ∧ MvPolynomial.IsHomogeneous (F p) d) ∧
            MvPolynomial.map (Int.castRingHom (ZMod p)) (F p) ≠ 0 ∧
            ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
              L.totalDegree = 1 →
              ¬ L ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
                (MvPolynomial.map (Int.castRingHom (ZMod p)) (F p))) →
          (Set.ncard { u : Fin 3 → ℤ |
              (fun i => (u i : ℝ)) ∈ Λ ∧
              (fun i => (u i : ℝ)) ∈ K ∧
              IsPrimVec u ∧
              ∀ p : ℕ, Nat.Prime p → p ∣ Q → (p : ℤ) ∣ MvPolynomial.eval u (F p) } : ℝ) ≤
            C * ((Q : ℝ) ^ 2 + (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) *
              ((if succMinima Λ K 2 ≤ 1 ∧ 1 < succMinima Λ K 3 then
                  (MeasureTheory.volume K).toReal / (latticeCovolume Λ * dualFirstMin Λ K)
                else 0) +
               (if succMinima Λ K 3 ≤ 1 then
                  (MeasureTheory.volume K).toReal / latticeCovolume Λ
                else 0))) := by
  classical
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := coset_nl_count_bound
  refine ⟨max 61000000 (2400000 * C₀), by positivity, ?_⟩
  intro Λ _ _ hΛ_int K hK Q hQ_pos hQ_sqf hQ_primes hQ_cop F hF
  set C : ℝ := max 61000000 (2400000 * C₀)
  have hC_ge1 : (61000000 : ℝ) ≤ C := le_max_left _ _
  have hC_ge2 : 2400000 * C₀ ≤ C := le_max_right _ _
  obtain ⟨hK_props, hsucc_props, hdual_props⟩ :=
    exists_basis_attaining_succMinima Λ K (by omega : 1 ≤ 3) hK
  rcases hK_props with
    ⟨_, ⟨hg_nonneg, hg_zero, hg_smul, hg_add⟩, _, hK_eq, _, _, hvol_pos, hvol_lt⟩
  rcases hsucc_props with ⟨hν1_pos, hν_mono, b, hb_indep, hb_mem, hb_att⟩
  rcases hdual_props with ⟨_, _, hdual_pos, _⟩
  have hν12 : succMinima Λ K 1 ≤ succMinima Λ K 2 :=
    hν_mono 1 2 (by omega) (by omega) (by omega)
  have hν23 : succMinima Λ K 2 ≤ succMinima Λ K 3 :=
    hν_mono 2 3 (by omega) (by omega) (by omega)
  have hν2_pos : 0 < succMinima Λ K 2 := lt_of_lt_of_le hν1_pos hν12
  have hν3_pos : 0 < succMinima Λ K 3 := lt_of_lt_of_le hν2_pos hν23
  have hvol_toReal_pos : 0 < (MeasureTheory.volume K).toReal :=
    ENNReal.toReal_pos (ne_of_gt hvol_pos) (ne_of_lt hvol_lt)
  have hmink : succMinima Λ K 1 * succMinima Λ K 2 * succMinima Λ K 3 *
      (MeasureTheory.volume K).toReal ≤ 8 * latticeCovolume Λ := by
    have h := minkowski_second_upper Λ K (by omega : 1 ≤ 3) hK
    norm_num [Fin.prod_univ_three] at h
    linarith
  have hcov_pos : 0 < latticeCovolume Λ := by
    have hprod_pos : 0 < succMinima Λ K 1 * succMinima Λ K 2 * succMinima Λ K 3 *
        (MeasureTheory.volume K).toReal := by positivity
    linarith
  have hQ_cases : Q = 1 ∨ 7 ≤ Q := by
    by_cases h1 : Q = 1
    · left; exact h1
    · right
      have hp : Q.minFac.Prime := Nat.minFac_prime h1
      have hdvd : Q.minFac ∣ Q := Nat.minFac_dvd Q
      exact le_trans (hQ_primes Q.minFac hp hdvd) (Nat.le_of_dvd (by omega) hdvd)
  rcases dual_first_min_le_3d Λ K hK b hb_mem hb_indep hb_att with
    ⟨⟨f, f₂, hf2_0, hf2_1, hf0_eq, hf0_norm, hf1_norm⟩, hdual_le⟩
  let f_int : Fin 3 → (Fin 3 → ℤ) := fun i => (hΛ_int (f i : Fin 3 → ℝ) (f i).2).choose
  have hf_int_spec : ∀ i : Fin 3, (f i : Fin 3 → ℝ) = fun j => (f_int i j : ℝ) :=
    fun i => (hΛ_int (f i : Fin 3 → ℝ) (f i).2).choose_spec
  let b_int : Fin 3 → (Fin 3 → ℤ) := fun i => (hΛ_int (b i) (hb_mem i)).choose
  have hb_int_spec : ∀ i : Fin 3, b i = fun j => (b_int i j : ℝ) :=
    fun i => (hΛ_int (b i) (hb_mem i)).choose_spec
  have hcov_eq_Mf : latticeCovolume Λ = ((Matrix.of f_int).det.natAbs : ℝ) := by
    rw [latticeCovolume_eq_abs_det Λ f]
    have hmat : Matrix.of (fun i : Fin 3 => (f i : Fin 3 → ℝ)) =
        (Matrix.of f_int).map (Int.castRingHom ℝ) := by
      ext i j; simp [hf_int_spec i]
    rw [hmat, det_map_intCast, ← natAbs_cast_eq_abs]
  have hfloor_cov : Nat.floor (latticeCovolume Λ) = (Matrix.of f_int).det.natAbs := by
    rw [hcov_eq_Mf, Nat.floor_natCast]
  have hQ_cop_Mf : Nat.Coprime Q (Matrix.of f_int).det.natAbs := by
    rwa [← hfloor_cov]
  have hMf_det_ne : ∀ p : ℕ, Nat.Prime p → p ∣ Q → ((Matrix.of f_int).det : ZMod p) ≠ 0 := by
    intro p hp hpQ heq
    have hdvd_int : (p : ℤ) ∣ (Matrix.of f_int).det :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp heq
    have hdvd_nat : p ∣ (Matrix.of f_int).det.natAbs := Int.ofNat_dvd_left.mp hdvd_int
    have hcop_p : p ∣ Nat.gcd Q (Matrix.of f_int).det.natAbs := Nat.dvd_gcd hpQ hdvd_nat
    rw [hQ_cop_Mf.gcd_eq_one] at hcop_p
    exact hp.not_dvd_one hcop_p
  by_cases hν2_gt : 1 < succMinima Λ K 2
  · have hif1 : ¬ (succMinima Λ K 2 ≤ 1 ∧ 1 < succMinima Λ K 3) := by intro h; linarith [h.1]
    have hif2 : ¬ (succMinima Λ K 3 ≤ 1) := by linarith
    rw [if_neg hif1, if_neg hif2, add_zero, mul_zero, add_zero]
    have hU_real : (Set.ncard { u : Fin 3 → ℤ |
        (fun i => (u i : ℝ)) ∈ Λ ∧
        (fun i => (u i : ℝ)) ∈ K ∧
        IsPrimVec u ∧
        ∀ p : ℕ, Nat.Prime p → p ∣ Q → (p : ℤ) ∣ MvPolynomial.eval u (F p) } : ℝ) ≤ 2 := by
      exact_mod_cast card_prim_case1 Λ K hK_eq b hb_mem hb_indep hb_att hν2_gt Q F
    have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
      nlinarith
    nlinarith
  · push Not at hν2_gt
    by_cases hν3_gt : 1 < succMinima Λ K 3
    · have hif1 : succMinima Λ K 2 ≤ 1 ∧ 1 < succMinima Λ K 3 := ⟨hν2_gt, hν3_gt⟩
      have hif2 : ¬ (succMinima Λ K 3 ≤ 1) := by linarith
      rw [if_pos hif1, if_neg hif2, add_zero]
      exact card_prim_case2 Λ K hK_eq hg_nonneg hg_zero hg_smul hg_add hvol_toReal_pos
        hcov_pos hdual_pos b hb_mem hb_indep hb_att hν1_pos hν12 hν2_gt hν3_gt
        f f₂ hf2_0 hf2_1 hf0_eq hf0_norm hf1_norm hdual_le f_int hf_int_spec
        Q hQ_cases hQ_sqf hQ_primes hMf_det_ne F hF C₀ C hC₀_pos
        (by linarith) (by linarith) hC₀
    · push Not at hν3_gt
      have hif1 : ¬ (succMinima Λ K 2 ≤ 1 ∧ 1 < succMinima Λ K 3) := by intro h; linarith [h.2]
      rw [if_neg hif1, if_pos hν3_gt, zero_add]
      exact card_prim_case3 Λ K hK hK_eq hg_smul hg_add hvol_lt hcov_pos
        b hb_mem hb_indep hb_att hν1_pos hν12 hν23 hν3_gt hmink
        f f_int b_int hf_int_spec hb_int_spec hcov_eq_Mf
        Q hQ_cases hQ_sqf hQ_primes hMf_det_ne F hF C₀ C hC₀_pos hC_ge1 hC_ge2 hC₀

end Cl3SecondMoment
end
