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
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.L2_succ_minima_attained
import Formal.Cl3SecondMoment.L2_cross_polytope_vol
import Formal.Cl3SecondMoment.L2_basis_2d

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma finrank_add_quotient_of_free {M : Type*} [AddCommGroup M]
    [Module.Finite ℤ M] [Module.Free ℤ M]
    (N : Submodule ℤ M) [Module.Free ℤ (M ⧸ N)] :
    Module.finrank ℤ N + Module.finrank ℤ (M ⧸ N) = Module.finrank ℤ M := by
  have : Module.Finite ℤ (M ⧸ N) := Module.Finite.of_surjective N.mkQ N.mkQ_surjective
  let q := Module.Free.chooseBasis ℤ (M ⧸ N)
  choose lift hlift using fun i => N.mkQ_surjective (q i)
  let s : (M ⧸ N) →ₗ[ℤ] M := q.constr ℤ lift
  have hs : ∀ y : M ⧸ N, N.mkQ (s y) = y := by
    have hcomp : N.mkQ.comp s = LinearMap.id := by
      apply q.ext
      intro i
      simp [s, hlift]
    intro y
    exact LinearMap.congr_fun hcomp y
  let e : (↥N × (M ⧸ N)) ≃ₗ[ℤ] M :=
    { toFun := fun p => (p.1 : M) + s p.2
      map_add' := fun p₁ p₂ => by simp [map_add]; abel
      map_smul' := fun c p => by simp [smul_add, map_smul]
      invFun := fun m =>
        (⟨m - s (N.mkQ m), by
          rw [← Submodule.Quotient.mk_eq_zero]
          change N.mkQ (m - s (N.mkQ m)) = 0
          rw [map_sub, hs, sub_self]⟩, N.mkQ m)
      left_inv := fun ⟨⟨n, hn⟩, y⟩ => by
        have hmk : N.mkQ (n + s y) = y := by
          rw [map_add, hs]
          have : N.mkQ n = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hn
          rw [this, zero_add]
        apply Prod.ext
        · apply Subtype.ext
          simp [hmk]
        · exact hmk
      right_inv := fun m => by simp }
  rw [← e.finrank_eq, Module.finrank_prod]

private lemma quotient_torsionFree_of_saturated {M : Type*} [AddCommGroup M]
    (N : Submodule ℤ M) (hsat : ∀ (n : ℤ) (x : M), n ≠ 0 → n • x ∈ N → x ∈ N) :
    Module.IsTorsionFree ℤ (M ⧸ N) := by
  refine ⟨fun {n} hn => ?_⟩
  have hn0 : n ≠ 0 := fun h0 => zero_ne_one (hn.left (by simp [h0] : n * 0 = n * 1))
  intro y₁ y₂ h
  induction y₁ using Quotient.inductionOn' with | h x₁ =>
  induction y₂ using Quotient.inductionOn' with | h x₂ =>
  change N.mkQ (n • x₁) = N.mkQ (n • x₂) at h
  change N.mkQ x₁ = N.mkQ x₂
  rw [← sub_eq_zero, ← map_sub] at h ⊢
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h ⊢
  rw [← smul_sub] at h
  exact hsat n (x₁ - x₂) hn0 h

private lemma exists_quotient_gen_of_finrank_one {M : Type*} [AddCommGroup M]
    [Module.Finite ℤ M] (N : Submodule ℤ M) [Module.Free ℤ (M ⧸ N)]
    (h1 : Module.finrank ℤ (M ⧸ N) = 1) :
    ∃ g : M, (∀ x : M, ∃ c : ℤ, x - c • g ∈ N) ∧ (∀ c : ℤ, c • g ∈ N → c = 0) := by
  have : Module.Finite ℤ (M ⧸ N) := Module.Finite.of_surjective N.mkQ N.mkQ_surjective
  let q : Module.Basis (Fin 1) ℤ (M ⧸ N) := (Module.finBasis ℤ (M ⧸ N)).reindex (finCongr h1)
  obtain ⟨g, hg⟩ := N.mkQ_surjective (q 0)
  refine ⟨g, fun x => ?_, fun c hc => ?_⟩
  · refine ⟨q.repr (N.mkQ x) 0, ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero]
    change N.mkQ (x - q.repr (N.mkQ x) 0 • g) = 0
    rw [map_sub, map_smul, hg, sub_eq_zero]
    have hsum := (q.sum_repr (N.mkQ x)).symm
    simpa [Fin.sum_univ_one] using hsum
  · have h0 : c • q 0 = 0 := by
      rw [← hg, ← map_smul]
      exact (Submodule.Quotient.mk_eq_zero N).mpr hc
    have hsum : ∑ i : Fin 1, (fun _ => c) i • q i = 0 := by simpa [Fin.sum_univ_one] using h0
    exact Fintype.linearIndependent_iff.mp q.linearIndependent (fun _ => c) hsum 0

private lemma finrank_span_singleton_int {M : Type*} [AddCommGroup M]
    (v : M) (hv : ∀ c : ℤ, c • v = 0 → c = 0) :
    Module.finrank ℤ (Submodule.span ℤ ({v} : Set M)) = 1 := by
  let w : Fin 1 → ↥(Submodule.span ℤ ({v} : Set M)) :=
    fun _ => ⟨v, Submodule.subset_span rfl⟩
  have hind : LinearIndependent ℤ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Subsingleton.elim i 0]
    simp only [Fin.sum_univ_one, w] at hc
    exact hv (c 0) (by simpa using congr_arg Subtype.val hc)
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    rintro ⟨x, hx⟩ _
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    have hw0 : w 0 ∈ Submodule.span ℤ (Set.range w) :=
      Submodule.subset_span ⟨0, rfl⟩
    exact Submodule.smul_mem _ c hw0
  let b : Module.Basis (Fin 1) ℤ (Submodule.span ℤ ({v} : Set M)) :=
    Module.Basis.mk hind hspan
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

private lemma submodule_finite_int {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    (N : Submodule ℤ M) : Module.Finite ℤ ↥N := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian N
  let g : { x // x ∈ s } → ↥N := fun x => ⟨x.1, hs ▸ Submodule.subset_span x.2⟩
  let t : Finset ↥N := s.attach.image g
  refine ⟨⟨t, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  have hsub : Submodule.span ℤ (s : Set M) ≤
      (Submodule.span ℤ (t : Set ↥N)).map N.subtype := by
    rw [Submodule.span_le]
    intro y hy
    refine ⟨g ⟨y, hy⟩, Submodule.subset_span ?_, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
  rcases hsub (hs.symm ▸ hx) with ⟨y, hy, hyx⟩
  have : y = ⟨x, hx⟩ := Subtype.ext hyx
  rwa [← this]

private lemma gaugeNorm_ge_succMinima_one
    (Λ : Submodule ℤ (Fin 3 → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : Set (Fin 3 → ℝ)) (hK : IsSymmConvexBody K)
    {x : Fin 3 → ℝ} (hxΛ : x ∈ Λ) (hxne : x ≠ 0) :
    succMinima Λ K 1 ≤ gaugeNorm K x := by
  have hmain := exists_basis_attaining_succMinima Λ K (by norm_num) hK
  rcases hmain with ⟨⟨_, ⟨hg_nonneg, hg_zero, hg_smul, _⟩, _, hK_eq, _, _, _, _⟩, _, _⟩
  set r := gaugeNorm K x
  have hr_pos : 0 < r := lt_of_le_of_ne (hg_nonneg x) (Ne.symm (mt (hg_zero x).mp hxne))
  apply csInf_le
  · exact ⟨0, fun s hs => le_of_lt hs.1⟩
  · refine ⟨hr_pos, ?_⟩
    have hx_in : x ∈ (Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => r • y) '' K) := by
      refine ⟨hxΛ, r⁻¹ • x, ?_, smul_inv_smul₀ hr_pos.ne' x⟩
      rw [hK_eq]
      show gaugeNorm K (r⁻¹ • x) ≤ 1
      rw [hg_smul, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    have hle : Submodule.span ℝ ({x} : Set (Fin 3 → ℝ)) ≤
        Submodule.span ℝ ((Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => r • y) '' K)) :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr hx_in)
    calc (1 : ℕ) = Module.finrank ℝ (Submodule.span ℝ ({x} : Set (Fin 3 → ℝ))) :=
          (finrank_span_singleton hxne).symm
      _ ≤ _ := Submodule.finrank_mono hle

private lemma gaugeNorm_ge_succMinima_two
    (Λ : Submodule ℤ (Fin 3 → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : Set (Fin 3 → ℝ)) (hK : IsSymmConvexBody K)
    {b0 : Fin 3 → ℝ} (hb0_mem : b0 ∈ Λ) (hb0_ne : b0 ≠ 0)
    (hb0_norm : gaugeNorm K b0 = succMinima Λ K 1)
    {x : Fin 3 → ℝ} (hxΛ : x ∈ Λ) (hxind : ∀ c : ℝ, x ≠ c • b0) :
    succMinima Λ K 2 ≤ gaugeNorm K x := by
  have hmain := exists_basis_attaining_succMinima Λ K (by norm_num) hK
  rcases hmain with ⟨⟨_, ⟨_, _, hg_smul, _⟩, _, hK_eq, _, _, _, _⟩, ⟨hν1_pos, _, _⟩, _⟩
  have hxne : x ≠ 0 := by simpa using hxind 0
  set r := gaugeNorm K x
  have hν1_le_r : succMinima Λ K 1 ≤ r := gaugeNorm_ge_succMinima_one Λ K hK hxΛ hxne
  have hr_pos : 0 < r := lt_of_lt_of_le hν1_pos hν1_le_r
  apply csInf_le
  · exact ⟨0, fun s hs => le_of_lt hs.1⟩
  · refine ⟨hr_pos, ?_⟩
    have hb0_in : b0 ∈ (Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => r • y) '' K) := by
      refine ⟨hb0_mem, r⁻¹ • b0, ?_, smul_inv_smul₀ hr_pos.ne' b0⟩
      rw [hK_eq]
      show gaugeNorm K (r⁻¹ • b0) ≤ 1
      rw [hg_smul, abs_of_pos (inv_pos.mpr hr_pos), hb0_norm, inv_mul_le_iff₀ hr_pos, mul_one]
      exact hν1_le_r
    have hx_in : x ∈ (Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => r • y) '' K) := by
      refine ⟨hxΛ, r⁻¹ • x, ?_, smul_inv_smul₀ hr_pos.ne' x⟩
      rw [hK_eq]
      show gaugeNorm K (r⁻¹ • x) ≤ 1
      rw [hg_smul, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    have hpair_indep : LinearIndependent ℝ ![b0, x] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hc
      have hc1 : c 1 = 0 := by
        by_contra h1
        apply hxind (-(c 1)⁻¹ * c 0)
        have h' : c 1 • x = -(c 0 • b0) := eq_neg_of_add_eq_zero_right hc
        calc x = (c 1)⁻¹ • (c 1 • x) := (inv_smul_smul₀ h1 x).symm
          _ = (c 1)⁻¹ • -(c 0 • b0) := by rw [h']
          _ = (-(c 1)⁻¹ * c 0) • b0 := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
      have hc0 : c 0 = 0 := by
        rw [hc1, zero_smul, add_zero, smul_eq_zero] at hc
        exact hc.resolve_right hb0_ne
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
    have hle : Submodule.span ℝ (Set.range ![b0, x]) ≤
        Submodule.span ℝ ((Λ : Set (Fin 3 → ℝ)) ∩ ((fun y : Fin 3 → ℝ => r • y) '' K)) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hb0_in
      · exact hx_in
    calc (2 : ℕ) = Fintype.card (Fin 2) := rfl
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range ![b0, x])) :=
          (finrank_span_eq_card hpair_indep).symm
      _ ≤ _ := Submodule.finrank_mono hle

private lemma first_min_primitive
    (Λ : Submodule ℤ (Fin 3 → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : Set (Fin 3 → ℝ)) (hK : IsSymmConvexBody K)
    {b0 : Fin 3 → ℝ} (hb0_mem : b0 ∈ Λ)
    (hb0_norm : gaugeNorm K b0 = succMinima Λ K 1)
    {n k : ℤ} {x : Fin 3 → ℝ} (hxΛ : x ∈ Λ) (hn : n ≠ 0) (hnk : n • x = k • b0) :
    ∃ q : ℤ, x = q • b0 := by
  have hmain := exists_basis_attaining_succMinima Λ K (by norm_num) hK
  rcases hmain with ⟨⟨_, ⟨_, hg_zero, hg_smul, _⟩, _, _, _, _, _, _⟩, ⟨hν1_pos, _, _⟩, _⟩
  set ν₁ : ℝ := succMinima Λ K 1
  set d : ℤ := (Int.gcd n k : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left k hn)
  let w : Fin 3 → ℝ := Int.gcdA n k • b0 + Int.gcdB n k • x
  have hw_mem : w ∈ Λ := Λ.add_mem (Λ.smul_mem _ hb0_mem) (Λ.smul_mem _ hxΛ)
  have hnw : n • w = d • b0 := by
    have hbez : d = n * Int.gcdA n k + k * Int.gcdB n k := Int.gcd_eq_gcd_ab n k
    calc n • w = (n * Int.gcdA n k) • b0 + (n * Int.gcdB n k) • x := by
          simp only [w, smul_add, mul_smul]
      _ = (n * Int.gcdA n k) • b0 + Int.gcdB n k • (n • x) := by
          congr 1
          rw [mul_comm n (Int.gcdB n k), mul_smul]
      _ = (n * Int.gcdA n k) • b0 + (k * Int.gcdB n k) • b0 := by
          rw [hnk, smul_smul, mul_comm (Int.gcdB n k) k]
      _ = (n * Int.gcdA n k + k * Int.gcdB n k) • b0 := (add_smul _ _ _).symm
      _ = d • b0 := by rw [← hbez]
  have hnorm_eq : |(n : ℝ)| * gaugeNorm K w = (d : ℝ) * ν₁ := by
    have h1 : gaugeNorm K ((n : ℝ) • w) = gaugeNorm K ((d : ℝ) • b0) := by
      simpa only [← Int.cast_smul_eq_zsmul ℝ] using congr_arg (gaugeNorm K) hnw
    rw [hg_smul, hg_smul, hb0_norm, abs_of_pos (Int.cast_pos.mpr hd_pos)] at h1
    exact h1
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, (hg_zero 0).mpr rfl, mul_zero] at hnorm_eq
    exact (mul_pos (Int.cast_pos.mpr hd_pos) hν1_pos).ne hnorm_eq
  have hw_ge : ν₁ ≤ gaugeNorm K w := gaugeNorm_ge_succMinima_one Λ K hK hw_mem hw_ne
  have hn_le_d : |(n : ℝ)| ≤ (d : ℝ) := by
    nlinarith [abs_nonneg (n : ℝ)]
  have hn_abs_le : n.natAbs ≤ Int.gcd n k := by
    have hcast : ((n.natAbs : ℤ) : ℝ) ≤ ((Int.gcd n k : ℤ) : ℝ) := by
      simpa [d, Int.cast_abs] using hn_le_d
    exact_mod_cast hcast
  have hd_dvd_n : Int.gcd n k ∣ n.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_left n k)
  have hnat_eq : n.natAbs = Int.gcd n k :=
    Nat.le_antisymm hn_abs_le (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd_dvd_n)
  have hn_dvd_k : n ∣ k := by
    rw [← Int.natAbs_dvd_natAbs, hnat_eq]
    simpa using Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_right n k)
  obtain ⟨q, rfl⟩ := hn_dvd_k
  refine ⟨q, ?_⟩
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hEqR : (n : ℝ) • x = (n : ℝ) • ((q : ℝ) • b0) := by
    have := hnk
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_mul, mul_smul] at this
    exact this
  have := smul_right_injective (Fin 3 → ℝ) hnR hEqR
  rwa [Int.cast_smul_eq_zsmul ℝ] at this

private lemma dual_first_min_le_of_zbasis_3d
    (Λ : Submodule ℤ (Fin 3 → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : Set (Fin 3 → ℝ)) (hK : IsSymmConvexBody K)
    (f : Module.Basis (Fin 3) ℤ Λ)
    (hf0_norm : gaugeNorm K (f 0 : Fin 3 → ℝ) = succMinima Λ K 1)
    (hf1_norm : gaugeNorm K (f 1 : Fin 3 → ℝ) = succMinima Λ K 2) :
    dualFirstMin Λ K ≤
      (3 / 4 : ℝ) *
        (succMinima Λ K 1 * succMinima Λ K 2 * (MeasureTheory.volume K).toReal /
          latticeCovolume Λ) := by
  have hmain := exists_basis_attaining_succMinima Λ K (by norm_num) hK
  rcases hmain with ⟨⟨h0_int, ⟨_, _, hg_smul, _⟩, _, hK_eq, _, _, _, hvol_lt_top⟩,
    ⟨hν1_pos, hν_mono, _⟩, _⟩
  set ν₁ : ℝ := succMinima Λ K 1
  set ν₂ : ℝ := succMinima Λ K 2
  have hν2_pos : 0 < ν₂ :=
    lt_of_lt_of_le hν1_pos (hν_mono 1 2 (by norm_num) (by norm_num) (by norm_num))
  have h0_mem : (0 : Fin 3 → ℝ) ∈ K := interior_subset h0_int
  let fR : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := f.ofZLatticeBasis ℝ
  have hfR_apply : ∀ i : Fin 3, fR i = (f i : Fin 3 → ℝ) := fun i => by
    simp [fR]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i : Fin 3 => fR i)
  have hcov_eq : latticeCovolume Λ = |M.det| := by
    rw [latticeCovolume, ZLattice.covolume_eq_det Λ f]
    congr 2
    ext i j
    exact (congr_fun (hfR_apply i) j).symm
  have hM_det_ne : M.det ≠ 0 := by
    let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i k => fR.repr (Pi.single i 1) k)
    have hNM : N * M = 1 := by
      ext i j
      have h := congr_fun (fR.sum_repr (Pi.single i (1 : ℝ))) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      change ∑ k : Fin 3, fR.repr (Pi.single i (1 : ℝ)) k * fR k j = if i = j then 1 else 0
      rw [h, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hdet : N.det * M.det = 1 := by
      rw [← Matrix.det_mul, hNM, Matrix.det_one]
    exact right_ne_zero_of_mul_eq_one hdet
  have hcov_pos : 0 < latticeCovolume Λ := by
    rw [hcov_eq]
    exact abs_pos.mpr hM_det_ne
  let y : Fin 3 → ℝ := fun j => fR.repr (Pi.single j 1) 2
  have hdot_y : ∀ x : Fin 3 → ℝ, dotProduct y x = fR.repr x 2 := by
    intro x
    have hx : x = ∑ j : Fin 3, x j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    conv_rhs => rw [hx]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, y]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hy_mem : y ∈ dualLattice Λ := by
    rw [mem_dualLattice]
    intro u hu
    refine ⟨f.repr ⟨u, hu⟩ 2, ?_⟩
    rw [hdot_y]
    have hu_eq : u = ∑ i : Fin 3, (f.repr ⟨u, hu⟩ i : ℝ) • fR i := by
      have hsum : (⟨u, hu⟩ : Λ) = ∑ i : Fin 3, f.repr ⟨u, hu⟩ i • f i :=
        (f.sum_repr ⟨u, hu⟩).symm
      have hval := congr_arg Subtype.val hsum
      rw [AddSubmonoidClass.coe_finsetSum] at hval
      refine hval.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [SetLike.val_smul, ← hfR_apply, ← Int.cast_smul_eq_zsmul ℝ]
    conv_lhs => rw [hu_eq]
    simp [map_sum, map_smul, Finsupp.single_apply]
  have hy_ne : y ≠ 0 := by
    intro hy0
    have h1 : dotProduct y (fR 2) = 1 := by
      rw [hdot_y, fR.repr_self, Finsupp.single_eq_same]
    rw [hy0, zero_dotProduct] at h1
    norm_num at h1
  have hdual_le : dualFirstMin Λ K ≤ dualNorm K y := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨z, _, rfl⟩
      exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)
    · exact ⟨y, ⟨hy_mem, hy_ne⟩, rfl⟩
  refine hdual_le.trans ?_
  apply csSup_le
  · exact ⟨|dotProduct y 0|, 0, h0_mem, rfl⟩
  rintro _ ⟨x, hxK, rfl⟩
  let v₁ : Fin 3 → ℝ := ν₁⁻¹ • fR 0
  let v₂ : Fin 3 → ℝ := ν₂⁻¹ • fR 1
  have hv₁_K : v₁ ∈ K := by
    rw [hK_eq]
    show gaugeNorm K (ν₁⁻¹ • fR 0) ≤ 1
    rw [hg_smul, abs_of_pos (inv_pos.mpr hν1_pos), hfR_apply, hf0_norm,
      inv_mul_cancel₀ hν1_pos.ne']
  have hv₂_K : v₂ ∈ K := by
    rw [hK_eq]
    show gaugeNorm K (ν₂⁻¹ • fR 1) ≤ 1
    rw [hg_smul, abs_of_pos (inv_pos.mpr hν2_pos), hfR_apply, hf1_norm,
      inv_mul_cancel₀ hν2_pos.ne']
  have hsub_K : convexHull ℝ ({v₁, -v₁, v₂, -v₂, x, -x} : Set (Fin 3 → ℝ)) ⊆ K := by
    refine convexHull_min ?_ hK.convex
    intro z hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv₁_K
    · exact hK.symm v₁ hv₁_K
    · exact hv₂_K
    · exact hK.symm v₂ hv₂_K
    · exact hxK
    · exact hK.symm x hxK
  have hvol_ineq : (4 : ℝ) / 3 * |Matrix.det (Matrix.of ![v₁, v₂, x])| ≤
      (MeasureTheory.volume K).toReal := by
    have hm : MeasureTheory.volume (convexHull ℝ ({v₁, -v₁, v₂, -v₂, x, -x} : Set (Fin 3 → ℝ))) ≤
        MeasureTheory.volume K :=
      MeasureTheory.measure_mono hsub_K
    rw [cross_polytope_vol.2 v₁ v₂ x] at hm
    exact (ENNReal.ofReal_le_iff_le_toReal hvol_lt_top.ne).mp hm
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![ν₁⁻¹, 0, 0], ![0, ν₂⁻¹, 0], ![fR.repr x 0, fR.repr x 1, fR.repr x 2]]
  have hmat_eq : Matrix.of ![v₁, v₂, x] = T * M := by
    ext i j
    fin_cases i
    · simp [T, M, v₁, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [T, M, v₂, Matrix.mul_apply, Fin.sum_univ_three]
    · have hxsum := congr_fun (fR.sum_repr x).symm j
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxsum
      simp [T, M, Matrix.mul_apply, Fin.sum_univ_three, hxsum]
  have hT_det : T.det = ν₁⁻¹ * ν₂⁻¹ * dotProduct y x := by
    rw [hdot_y]
    simp only [T, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hdet_abs : |Matrix.det (Matrix.of ![v₁, v₂, x])| =
      ν₁⁻¹ * ν₂⁻¹ * |dotProduct y x| * latticeCovolume Λ := by
    rw [hmat_eq, Matrix.det_mul, hT_det, hcov_eq, abs_mul, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hν1_pos), abs_of_pos (inv_pos.mpr hν2_pos)]
  rw [hdet_abs] at hvol_ineq
  have hfinal : |dotProduct y x| * latticeCovolume Λ ≤
      (3 / 4 : ℝ) * (ν₁ * ν₂ * (MeasureTheory.volume K).toReal) := by
    have hmul := mul_le_mul_of_nonneg_left hvol_ineq
      (show (0 : ℝ) ≤ (3 / 4 : ℝ) * (ν₁ * ν₂) by positivity)
    have h1ne : ν₁ ≠ 0 := hν1_pos.ne'
    have h2ne : ν₂ ≠ 0 := hν2_pos.ne'
    have hlhs : (3 / 4 : ℝ) * (ν₁ * ν₂) *
        ((4 : ℝ) / 3 * (ν₁⁻¹ * ν₂⁻¹ * |dotProduct y x| * latticeCovolume Λ)) =
        |dotProduct y x| * latticeCovolume Λ := by
      field_simp
    linarith
  rw [mul_div_assoc', le_div_iff₀ hcov_pos]
  exact hfinal

theorem dual_first_min_le_3d
    (Λ : Submodule ℤ (Fin 3 → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : Set (Fin 3 → ℝ)) (hK : IsSymmConvexBody K)
    (b : Fin 3 → (Fin 3 → ℝ))
    (hb_mem : ∀ i : Fin 3, b i ∈ Λ)
    (hb_indep : LinearIndependent ℝ b)
    (hb_att : ∀ i : Fin 3, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1)) :
    (∃ (f : Module.Basis (Fin 3) ℤ Λ)
        (f₂ : Module.Basis (Fin 2) ℤ
          ↥(Λ ⊓ (Submodule.span ℝ ({b 0, b 1} : Set (Fin 3 → ℝ))).restrictScalars ℤ)),
      (f₂ 0 : Fin 3 → ℝ) = (f 0 : Fin 3 → ℝ) ∧
      (f₂ 1 : Fin 3 → ℝ) = (f 1 : Fin 3 → ℝ) ∧
      (f 0 : Fin 3 → ℝ) = b 0 ∧
      gaugeNorm K (f 0 : Fin 3 → ℝ) = succMinima Λ K 1 ∧
      gaugeNorm K (f 1 : Fin 3 → ℝ) = succMinima Λ K 2) ∧
    dualFirstMin Λ K ≤
      (3 / 4 : ℝ) *
        (succMinima Λ K 1 * succMinima Λ K 2 * (MeasureTheory.volume K).toReal /
          latticeCovolume Λ) := by
  have hmain := exists_basis_attaining_succMinima Λ K (by norm_num) hK
  rcases hmain with ⟨⟨_, ⟨_, _, hg_smul, hg_add⟩, _, _, _, _, _, _⟩,
    ⟨hν1_pos, hν_mono, _⟩, _⟩
  set ν₁ : ℝ := succMinima Λ K 1
  set ν₂ : ℝ := succMinima Λ K 2
  have hν12 : ν₁ ≤ ν₂ := hν_mono 1 2 (by norm_num) (by norm_num) (by norm_num)
  have hb0_norm : gaugeNorm K (b 0) = ν₁ := hb_att 0
  have hb1_norm : gaugeNorm K (b 1) = ν₂ := hb_att 1
  have hb0_ne : b 0 ≠ 0 := hb_indep.ne_zero 0
  -- Sublattice Λ₂ = Λ ∩ span_ℝ(b 0, b 1)
  let V₂ : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ ({b 0, b 1} : Set (Fin 3 → ℝ))
  let Λ₂ : Submodule ℤ (Fin 3 → ℝ) := Λ ⊓ V₂.restrictScalars ℤ
  have hb0_Λ₂ : b 0 ∈ Λ₂ := ⟨hb_mem 0, Submodule.subset_span (by simp)⟩
  have hb1_Λ₂ : b 1 ∈ Λ₂ := ⟨hb_mem 1, Submodule.subset_span (by simp)⟩
  let Λ₂' : Submodule ℤ Λ := (V₂.restrictScalars ℤ).comap Λ.subtype
  have hΛ_rank : Module.finrank ℤ Λ = 3 := by
    let bR : Module.Basis (Fin (Module.finrank ℤ Λ)) ℝ (Fin 3 → ℝ) :=
      (Module.finBasis ℤ Λ).ofZLatticeBasis ℝ
    have h := Module.finrank_eq_card_basis bR
    rw [Module.finrank_fin_fun, Fintype.card_fin] at h
    exact h.symm
  have : Module.IsTorsionFree ℤ (Λ ⧸ Λ₂') := by
    apply quotient_torsionFree_of_saturated
    intro n x hn hnx
    change (n • x : Λ).1 ∈ V₂ at hnx
    change (x : Fin 3 → ℝ) ∈ V₂
    have hnx' : (n : ℝ) • (x : Fin 3 → ℝ) ∈ V₂ := by
      simpa only [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ] using hnx
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have := V₂.smul_mem (n : ℝ)⁻¹ hnx'
    rwa [inv_smul_smul₀ hnR] at this
  have : Module.Finite ℤ (Λ ⧸ Λ₂') := Module.Finite.of_surjective Λ₂'.mkQ Λ₂'.mkQ_surjective
  have : Module.Free ℤ (Λ ⧸ Λ₂') := Module.free_of_finite_type_torsion_free'
  let eΛ₂ : ↥Λ₂ ≃ₗ[ℤ] ↥Λ₂' :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Module.Finite ℤ ↥Λ₂' := submodule_finite_int Λ₂'
  have : Module.Finite ℤ ↥Λ₂ := Module.Finite.equiv eΛ₂.symm
  have : Module.Free ℤ ↥Λ₂ := Module.free_of_finite_type_torsion_free'
  have hΛ₂_ge2 : 2 ≤ Module.finrank ℤ Λ₂ := by
    let u : Fin 2 → ↥Λ₂ := ![⟨b 0, hb0_Λ₂⟩, ⟨b 1, hb1_Λ₂⟩]
    have hu : LinearIndependent ℤ u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval := congr_arg Subtype.val hc
      simp only [Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ZeroMemClass.coe_zero, Submodule.coe_add, SetLike.val_smul,
        ← Int.cast_smul_eq_zsmul ℝ] at hval
      have h3 : ∑ i : Fin 3, ![(c 0 : ℝ), (c 1 : ℝ), 0] i • b i = 0 := by
        simpa [Fin.sum_univ_three] using hval
      have hall := Fintype.linearIndependent_iff.mp hb_indep _ h3
      intro i
      fin_cases i
      · have h0 := hall 0
        simp only [Matrix.cons_val_zero] at h0
        exact Int.cast_eq_zero.mp h0
      · have h1 := hall 1
        simp only [Matrix.cons_val_one] at h1
        exact Int.cast_eq_zero.mp h1
    exact hu.fintype_card_le_finrank
  have hQ3_ge1 : 1 ≤ Module.finrank ℤ (Λ ⧸ Λ₂') := by
    by_contra hlt
    have h0 : Module.finrank ℤ (Λ ⧸ Λ₂') = 0 := by omega
    have hsub : Subsingleton (Λ ⧸ Λ₂') := by
      let q := (Module.finBasis ℤ (Λ ⧸ Λ₂')).reindex (finCongr h0)
      exact ⟨fun x y => by
        rw [← q.sum_repr x, ← q.sum_repr y]
        simp⟩
    have hmem : (⟨b 2, hb_mem 2⟩ : Λ) ∈ Λ₂' := by
      rw [← Submodule.Quotient.mk_eq_zero]
      exact Subsingleton.elim _ _
    have hb2_V₂ : b 2 ∈ V₂ := hmem
    rw [Submodule.mem_span_pair] at hb2_V₂
    obtain ⟨α, β, hαβ⟩ := hb2_V₂
    have h3 : ∑ i : Fin 3, ![α, β, -1] i • b i = 0 := by
      simp [Fin.sum_univ_three, hαβ]
    have h2 := Fintype.linearIndependent_iff.mp hb_indep _ h3 2
    simp at h2
  have hsum3 : Module.finrank ℤ Λ₂ + Module.finrank ℤ (Λ ⧸ Λ₂') = 3 := by
    rw [eΛ₂.finrank_eq, finrank_add_quotient_of_free Λ₂', hΛ_rank]
  have hΛ₂_rank : Module.finrank ℤ Λ₂ = 2 := by omega
  have hQ3_rank : Module.finrank ℤ (Λ ⧸ Λ₂') = 1 := by omega
  -- Split Λ₂ by L₁ = ℤ ∙ b 0
  let b0_Λ₂ : ↥Λ₂ := ⟨b 0, hb0_Λ₂⟩
  let b1_Λ₂ : ↥Λ₂ := ⟨b 1, hb1_Λ₂⟩
  let L₁ : Submodule ℤ ↥Λ₂ := Submodule.span ℤ ({b0_Λ₂} : Set ↥Λ₂)
  have : Module.IsTorsionFree ℤ (↥Λ₂ ⧸ L₁) := by
    apply quotient_torsionFree_of_saturated
    intro n x hn hnx
    rw [Submodule.mem_span_singleton] at hnx ⊢
    obtain ⟨k, hk⟩ := hnx
    have hk' : n • (x : Fin 3 → ℝ) = k • b 0 := by
      have := congr_arg Subtype.val hk.symm
      simpa [b0_Λ₂] using this
    obtain ⟨q, hq⟩ := first_min_primitive Λ K hK (hb_mem 0) hb0_norm x.2.1 hn hk'
    exact ⟨q, Subtype.ext (by simpa [b0_Λ₂] using hq.symm)⟩
  have : Module.Finite ℤ (↥Λ₂ ⧸ L₁) := Module.Finite.of_surjective L₁.mkQ L₁.mkQ_surjective
  have : Module.Free ℤ (↥Λ₂ ⧸ L₁) := Module.free_of_finite_type_torsion_free'
  have hL1_rank : Module.finrank ℤ L₁ = 1 := by
    apply finrank_span_singleton_int b0_Λ₂
    intro c hc
    have hval := congr_arg Subtype.val hc
    simp only [b0_Λ₂, SetLike.val_smul, ZeroMemClass.coe_zero, ← Int.cast_smul_eq_zsmul ℝ,
      smul_eq_zero] at hval
    exact Int.cast_eq_zero.mp (hval.resolve_right hb0_ne)
  have hQ2_rank : Module.finrank ℤ (↥Λ₂ ⧸ L₁) = 1 := by
    have hsum2 := finrank_add_quotient_of_free L₁
    omega
  obtain ⟨e₂_raw, he₂_span, he₂_ind⟩ := exists_quotient_gen_of_finrank_one L₁ hQ2_rank
  -- Express b 1 = p • b 0 + q • e₂ with q ≥ 1
  obtain ⟨q_raw, hq_raw⟩ := he₂_span b1_Λ₂
  rw [Submodule.mem_span_singleton] at hq_raw
  obtain ⟨p, hp⟩ := hq_raw
  have hb1_eq_raw : b1_Λ₂ = p • b0_Λ₂ + q_raw • e₂_raw := by
    calc b1_Λ₂ = (b1_Λ₂ - q_raw • e₂_raw) + q_raw • e₂_raw := (sub_add_cancel _ _).symm
      _ = p • b0_Λ₂ + q_raw • e₂_raw := by rw [hp]
  have hq_ne : q_raw ≠ 0 := by
    intro hq0
    rw [hq0, zero_smul, add_zero] at hb1_eq_raw
    have hval := congr_arg Subtype.val hb1_eq_raw
    simp only [b1_Λ₂, b0_Λ₂, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ] at hval
    have h3 : ∑ i : Fin 3, ![(p : ℝ), -1, 0] i • b i = 0 := by
      simp [Fin.sum_univ_three, hval]
    have h1 := Fintype.linearIndependent_iff.mp hb_indep _ h3 1
    simp at h1
  let e₂ : ↥Λ₂ := if 0 < q_raw then e₂_raw else -e₂_raw
  let q : ℤ := if 0 < q_raw then q_raw else -q_raw
  have hq_pos : 1 ≤ q := by
    dsimp only [q]
    split_ifs <;> omega
  have hb1_eq : b1_Λ₂ = p • b0_Λ₂ + q • e₂ := by
    dsimp only [e₂, q]
    split_ifs
    · exact hb1_eq_raw
    · simpa [neg_smul, smul_neg] using hb1_eq_raw
  have he₂_span' : ∀ x : ↥Λ₂, ∃ c : ℤ, x - c • e₂ ∈ L₁ := by
    intro x
    obtain ⟨c, hc⟩ := he₂_span x
    dsimp only [e₂]
    split_ifs
    · exact ⟨c, hc⟩
    · exact ⟨-c, by simpa [neg_smul, smul_neg] using hc⟩
  have he₂_ind' : ∀ c : ℤ, c • e₂ ∈ L₁ → c = 0 := by
    intro c hc
    dsimp only [e₂] at hc
    split_ifs at hc
    · exact he₂_ind c hc
    · have := he₂_ind (-c) (by simpa [neg_smul, smul_neg] using hc)
      omega
  -- Euclidean division p = q * m + r with 0 ≤ r < q gives 1 + r ≤ q
  let m : ℤ := p / q
  let r : ℤ := p % q
  have hdiv : q * m + r = p := by
    have := Int.emod_add_mul_ediv p q
    dsimp only [m, r]
    linarith
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg p (by omega)
  have hr_bound : 1 + r ≤ q := by
    have hr_lt : r < q := Int.emod_lt_of_pos p (by omega)
    omega
  let f₂_1 : ↥Λ₂ := e₂ + m • b0_Λ₂
  have hb1_f21 : b 1 = q • (f₂_1 : Fin 3 → ℝ) + r • b 0 := by
    have hsub : b1_Λ₂ = q • f₂_1 + r • b0_Λ₂ := by
      rw [hb1_eq]
      dsimp only [f₂_1]
      rw [smul_add, smul_smul, add_assoc, ← add_smul, hdiv, add_comm]
    simpa [b1_Λ₂, b0_Λ₂] using congr_arg Subtype.val hsub
  have hf21_norm_le : gaugeNorm K (f₂_1 : Fin 3 → ℝ) ≤ ν₂ := by
    have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hrR_nonneg : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_nonneg
    have hf21_eq : (f₂_1 : Fin 3 → ℝ) = (q : ℝ)⁻¹ • (b 1 + (-r : ℝ) • b 0) := by
      have h1 : (q : ℝ) • (f₂_1 : Fin 3 → ℝ) = b 1 + (-r : ℝ) • b 0 := by
        have := hb1_f21
        rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ] at this
        rw [this, neg_smul, add_assoc, add_neg_cancel, add_zero]
      rw [← h1, inv_smul_smul₀ hqR_pos.ne']
    rw [hf21_eq, hg_smul, abs_of_pos (inv_pos.mpr hqR_pos)]
    have htri : gaugeNorm K (b 1 + (-r : ℝ) • b 0) ≤ ν₂ + (r : ℝ) * ν₁ := by
      calc gaugeNorm K (b 1 + (-r : ℝ) • b 0)
          ≤ gaugeNorm K (b 1) + gaugeNorm K ((-r : ℝ) • b 0) := hg_add _ _
        _ = ν₂ + (r : ℝ) * ν₁ := by
            rw [hb1_norm, hg_smul, abs_neg, abs_of_nonneg hrR_nonneg, hb0_norm]
    have h1r : (1 : ℝ) + (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_bound
    have hν2_nonneg : 0 ≤ ν₂ := le_of_lt (lt_of_lt_of_le hν1_pos hν12)
    calc (q : ℝ)⁻¹ * gaugeNorm K (b 1 + (-r : ℝ) • b 0)
        ≤ (q : ℝ)⁻¹ * (ν₂ + (r : ℝ) * ν₁) := by gcongr
      _ ≤ (q : ℝ)⁻¹ * (ν₂ + (r : ℝ) * ν₂) := by gcongr
      _ = (q : ℝ)⁻¹ * ((1 + (r : ℝ)) * ν₂) := by ring
      _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * ν₂) := by gcongr
      _ = ν₂ := inv_mul_cancel_left₀ hqR_pos.ne' ν₂
  have hf21_norm_ge : ν₂ ≤ gaugeNorm K (f₂_1 : Fin 3 → ℝ) := by
    apply gaugeNorm_ge_succMinima_two Λ K hK (hb_mem 0) hb0_ne hb0_norm f₂_1.2.1
    intro c hc
    have h1 : b 1 = ((q : ℝ) * c + (r : ℝ)) • b 0 := by
      have := hb1_f21
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, hc, smul_smul, ← add_smul] at this
      exact this
    have h3 : ∑ i : Fin 3, ![(q : ℝ) * c + (r : ℝ), -1, 0] i • b i = 0 := by
      simp [Fin.sum_univ_three, h1]
    have hbad := Fintype.linearIndependent_iff.mp hb_indep _ h3 1
    simp at hbad
  have hf21_norm : gaugeNorm K (f₂_1 : Fin 3 → ℝ) = ν₂ :=
    le_antisymm hf21_norm_le hf21_norm_ge
  -- Form Basis (Fin 2) ℤ Λ₂
  let v₂ : Fin 2 → ↥Λ₂ := ![b0_Λ₂, f₂_1]
  have hv₂_ind : LinearIndependent ℤ v₂ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_two, v₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, f₂_1, smul_add, smul_smul] at hc
    have hc1_mem : c 1 • e₂ ∈ L₁ := by
      have h : c 1 • e₂ = -(c 0 + c 1 * m) • b0_Λ₂ := by
        rw [neg_smul, add_smul]
        exact eq_neg_of_add_eq_zero_right (by rw [← hc]; abel)
      rw [h]
      exact Submodule.smul_mem L₁ _ (Submodule.subset_span rfl)
    have hc1 : c 1 = 0 := he₂_ind' (c 1) hc1_mem
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, zero_mul, zero_smul, add_zero, add_zero] at hc
      have hval := congr_arg Subtype.val hc
      simp only [b0_Λ₂, SetLike.val_smul, ZeroMemClass.coe_zero, ← Int.cast_smul_eq_zsmul ℝ,
        smul_eq_zero] at hval
      exact Int.cast_eq_zero.mp (hval.resolve_right hb0_ne)
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  have hv₂_span : ⊤ ≤ Submodule.span ℤ (Set.range v₂) := by
    intro x _
    obtain ⟨c₁, hc₁⟩ := he₂_span' x
    rw [Submodule.mem_span_singleton] at hc₁
    obtain ⟨c₀, hc₀⟩ := hc₁
    have hx : x = (c₀ - c₁ * m) • v₂ 0 + c₁ • v₂ 1 := by
      simp only [v₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, f₂_1,
        smul_add, smul_smul, sub_smul]
      calc x = (x - c₁ • e₂) + c₁ • e₂ := (sub_add_cancel _ _).symm
        _ = c₀ • b0_Λ₂ + c₁ • e₂ := by rw [hc₀]
        _ = c₀ • b0_Λ₂ - (c₁ * m) • b0_Λ₂ + (c₁ • e₂ + (c₁ * m) • b0_Λ₂) := by abel
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let f₂ : Module.Basis (Fin 2) ℤ ↥Λ₂ := Module.Basis.mk hv₂_ind hv₂_span
  -- Extend f₂ to a Z-basis f of Λ
  obtain ⟨f₃, hf₃_span, hf₃_ind⟩ := exists_quotient_gen_of_finrank_one Λ₂' hQ3_rank
  let v₃ : Fin 3 → ↥Λ :=
    ![⟨(f₂ 0 : Fin 3 → ℝ), (f₂ 0).2.1⟩, ⟨(f₂ 1 : Fin 3 → ℝ), (f₂ 1).2.1⟩, f₃]
  have hv₃_ind : LinearIndependent ℤ v₃ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three, v₃, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
    have hc2_mem : c 2 • f₃ ∈ Λ₂' := by
      have h : c 2 • f₃ = -(c 0 • ⟨(f₂ 0 : Fin 3 → ℝ), (f₂ 0).2.1⟩ +
          c 1 • ⟨(f₂ 1 : Fin 3 → ℝ), (f₂ 1).2.1⟩) :=
        eq_neg_of_add_eq_zero_right hc
      rw [h]
      exact Λ₂'.neg_mem (Λ₂'.add_mem (Λ₂'.smul_mem _ (f₂ 0).2.2) (Λ₂'.smul_mem _ (f₂ 1).2.2))
    have hc2 : c 2 = 0 := hf₃_ind (c 2) hc2_mem
    rw [hc2, zero_smul, add_zero] at hc
    have h2 : c 0 • f₂ 0 + c 1 • f₂ 1 = 0 := by
      apply Subtype.ext
      simpa using congr_arg Subtype.val hc
    have hsum2 : ∑ i : Fin 2, ![c 0, c 1] i • f₂ i = 0 := by simpa [Fin.sum_univ_two] using h2
    have hall2 := Fintype.linearIndependent_iff.mp f₂.linearIndependent _ hsum2
    intro i
    fin_cases i
    · exact hall2 0
    · exact hall2 1
    · exact hc2
  have hv₃_span : ⊤ ≤ Submodule.span ℤ (Set.range v₃) := by
    intro x _
    obtain ⟨c₂, hc₂⟩ := hf₃_span x
    let y : ↥Λ₂ := ⟨(x - c₂ • f₃ : Λ).1, (x - c₂ • f₃ : Λ).2, hc₂⟩
    have hy : y = f₂.repr y 0 • f₂ 0 + f₂.repr y 1 • f₂ 1 := by
      have h := (f₂.sum_repr y).symm
      rw [Fin.sum_univ_two] at h
      exact h
    have hx : x = f₂.repr y 0 • v₃ 0 + f₂.repr y 1 • v₃ 1 + c₂ • v₃ 2 := by
      apply Subtype.ext
      have hy' := congr_arg Subtype.val hy
      have : (x : Fin 3 → ℝ) = y.1 + (c₂ • f₃ : Λ).1 := by
        simp [y]
      rw [this, hy']
      simp [v₃]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  let f : Module.Basis (Fin 3) ℤ ↥Λ := Module.Basis.mk hv₃_ind hv₃_span
  have hf_coe : ∀ i : Fin 3, f i = v₃ i := congr_fun (Module.Basis.coe_mk hv₃_ind hv₃_span)
  have hf₂_coe : ∀ i : Fin 2, f₂ i = v₂ i := congr_fun (Module.Basis.coe_mk hv₂_ind hv₂_span)
  have hf0_eq_f20 : (f₂ 0 : Fin 3 → ℝ) = (f 0 : Fin 3 → ℝ) := by rw [hf_coe 0]; rfl
  have hf1_eq_f21 : (f₂ 1 : Fin 3 → ℝ) = (f 1 : Fin 3 → ℝ) := by rw [hf_coe 1]; rfl
  have hf0_eq_b0 : (f 0 : Fin 3 → ℝ) = b 0 := by rw [← hf0_eq_f20, hf₂_coe 0]; rfl
  have hf1_eq_f21' : (f 1 : Fin 3 → ℝ) = (f₂_1 : Fin 3 → ℝ) := by rw [← hf1_eq_f21, hf₂_coe 1]; rfl
  have hf0_norm : gaugeNorm K (f 0 : Fin 3 → ℝ) = ν₁ := by rw [hf0_eq_b0, hb0_norm]
  have hf1_norm : gaugeNorm K (f 1 : Fin 3 → ℝ) = ν₂ := by rw [hf1_eq_f21', hf21_norm]
  exact ⟨⟨f, f₂, hf0_eq_f20, hf1_eq_f21, hf0_eq_b0, hf0_norm, hf1_norm⟩,
    dual_first_min_le_of_zbasis_3d Λ K hK f hf0_norm hf1_norm⟩

end Cl3SecondMoment
end
