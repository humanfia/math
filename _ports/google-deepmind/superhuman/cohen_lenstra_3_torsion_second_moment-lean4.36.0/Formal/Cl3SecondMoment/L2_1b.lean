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
import Formal.Cl3SecondMoment.L2_basis_2d

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma finset_gcd_zero {α : Type*} [DecidableEq α] (s : Finset α) :
    s.gcd (fun _ => (0 : ℕ)) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s _ ih => simp [Finset.gcd_insert, ih]

private lemma finset_gcd_mul_left {α : Type*} [DecidableEq α] (s : Finset α) (a : ℕ) (f : α → ℕ) :
    s.gcd (fun i => a * f i) = a * s.gcd f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s _ ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, ih]
    exact Nat.gcd_mul_left a (f x) (s.gcd f)

private lemma isPrimVec_ne_zero {d : ℕ} {u : Fin d → ℤ} (hu : IsPrimVec u) : u ≠ 0 := by
  intro h
  subst h
  unfold IsPrimVec at hu
  have h0 : (Finset.univ : Finset (Fin d)).gcd (fun i => ((0 : Fin d → ℤ) i).natAbs) = 0 := by
    simpa using finset_gcd_zero (Finset.univ : Finset (Fin d))
  omega

private lemma eq_or_eq_neg_of_isPrimVec_collinear {d : ℕ} {u v : Fin d → ℤ}
    (hu : IsPrimVec u) (hv : IsPrimVec v)
    (hcol : ∃ c : ℝ, (fun i => (v i : ℝ)) = c • (fun i => (u i : ℝ))) :
    v = u ∨ v = -u := by
  have hu_ne : u ≠ 0 := isPrimVec_ne_zero hu
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, u i₀ ≠ 0 := Function.ne_iff.mp hu_ne
  obtain ⟨c, hc⟩ := hcol
  have hcross : ∀ i : Fin d, v i * u i₀ = v i₀ * u i := fun i => by
    have h1 : (v i : ℝ) = c * (u i : ℝ) := congr_fun hc i
    have h2 : (v i₀ : ℝ) = c * (u i₀ : ℝ) := congr_fun hc i₀
    have h3 : ((v i * u i₀ : ℤ) : ℝ) = ((v i₀ * u i : ℤ) : ℝ) := by
      push_cast
      rw [h1, h2]
      ring
    exact_mod_cast h3
  have habs : ∀ i : Fin d, (u i₀).natAbs * (v i).natAbs = (v i₀).natAbs * (u i).natAbs :=
    fun i => by
      calc (u i₀).natAbs * (v i).natAbs
          = (v i * u i₀).natAbs := by rw [Int.natAbs_mul, mul_comm]
        _ = (v i₀ * u i).natAbs := by rw [hcross i]
        _ = (v i₀).natAbs * (u i).natAbs := Int.natAbs_mul _ _
  have hgcd_eq : (u i₀).natAbs = (v i₀).natAbs := by
    have hL : Finset.univ.gcd (fun i : Fin d => (u i₀).natAbs * (v i).natAbs) = (u i₀).natAbs := by
      rw [finset_gcd_mul_left, hv, mul_one]
    have hR : Finset.univ.gcd (fun i : Fin d => (v i₀).natAbs * (u i).natAbs) = (v i₀).natAbs := by
      rw [finset_gcd_mul_left, hu, mul_one]
    rw [← hL, ← hR]
    congr 1
    ext i
    exact habs i
  rcases Int.natAbs_eq_natAbs_iff.mp hgcd_eq.symm with h | h
  · left
    ext i
    apply mul_right_cancel₀ hi₀
    rw [hcross i, h, mul_comm]
  · right
    ext i
    apply mul_right_cancel₀ hi₀
    rw [hcross i, h]
    simp [mul_comm]

theorem card_prim_lattice_inter_body_2d
    (L : Submodule ℤ (Fin 2 → ℝ)) (K : Set (Fin 2 → ℝ))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (hK : IsSymmConvexBody K)
    (hL : ∀ v ∈ L, ∃ x : Fin 2 → ℤ, v = fun i => (x i : ℝ)) :
    Set.Finite
      { x : Fin 2 → ℤ | (fun i => (x i : ℝ)) ∈ L ∧ (fun i => (x i : ℝ)) ∈ K ∧ IsPrimVec x } ∧
    (Set.ncard
      { x : Fin 2 → ℤ | (fun i => (x i : ℝ)) ∈ L ∧ (fun i => (x i : ℝ)) ∈ K ∧ IsPrimVec x } : ℝ) ≤
      2 + (25 / 2 : ℝ) * ((MeasureTheory.volume K).toReal / latticeCovolume L) := by
  let _ := hL
  let emb : (Fin 2 → ℤ) → (Fin 2 → ℝ) := fun x i => (x i : ℝ)
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    ext i
    exact Int.cast_injective (congr_fun hxy i)
  let S : Set (Fin 2 → ℤ) := { x : Fin 2 → ℤ | emb x ∈ L ∧ emb x ∈ K ∧ IsPrimVec x }
  change Set.Finite S ∧ (Set.ncard S : ℝ) ≤
    2 + (25 / 2 : ℝ) * ((MeasureTheory.volume K).toReal / latticeCovolume L)
  have hcov_pos : 0 < latticeCovolume L := ZLattice.covolume_pos L MeasureTheory.volume
  have hratio_nonneg : 0 ≤ (MeasureTheory.volume K).toReal / latticeCovolume L :=
    div_nonneg ENNReal.toReal_nonneg hcov_pos.le
  by_cases hν₂ : 1 < succMinima L K 2
  · by_cases hS_empty : S = ∅
    · refine ⟨by simp [hS_empty], ?_⟩
      simp only [hS_empty, Set.ncard_empty, Nat.cast_zero]
      linarith
    · obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
      let M : Submodule ℝ (Fin 2 → ℝ) :=
        Submodule.span ℝ ((L : Set (Fin 2 → ℝ)) ∩ ((fun x : Fin 2 → ℝ => (1 : ℝ) • x) '' K))
      have hM_le : Module.finrank ℝ M ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ Module.finrank ℝ M := by omega
        have hbdd : BddBelow { r : ℝ | 0 < r ∧ 2 ≤ Module.finrank ℝ
            (Submodule.span ℝ ((L : Set (Fin 2 → ℝ)) ∩ ((fun x : Fin 2 → ℝ => r • x) '' K))) } :=
          ⟨0, fun r hr => le_of_lt hr.1⟩
        have hle1 : succMinima L K 2 ≤ 1 := csInf_le hbdd ⟨by norm_num, h2⟩
        linarith
      have hmemM : ∀ x ∈ S, emb x ∈ M := fun x hx =>
        Submodule.subset_span ⟨hx.1, ⟨emb x, hx.2.1, one_smul ℝ (emb x)⟩⟩
      have hu_ne : emb u ≠ 0 := by
        intro h0
        apply isPrimVec_ne_zero hu.2.2
        apply hemb_inj
        ext i
        simpa [emb] using congr_fun h0 i
      have hspan_le : Submodule.span ℝ {emb u} ≤ M :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hmemM u hu))
      have hspan_eq : Submodule.span ℝ {emb u} = M :=
        Submodule.eq_of_le_of_finrank_eq hspan_le
          (le_antisymm (Submodule.finrank_mono hspan_le)
            (by rw [finrank_span_singleton hu_ne]; exact hM_le))
      have hS_sub : S ⊆ ({u, -u} : Set (Fin 2 → ℤ)) := by
        intro v hv
        have hvM : emb v ∈ Submodule.span ℝ {emb u} := hspan_eq ▸ hmemM v hv
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvM
        exact eq_or_eq_neg_of_isPrimVec_collinear hu.2.2 hv.2.2 ⟨c, hc.symm⟩
      have hpair_fin : ({u, -u} : Set (Fin 2 → ℤ)).Finite := Set.toFinite _
      have hS_fin : S.Finite := hpair_fin.subset hS_sub
      have hS_card : S.ncard ≤ 2 := by
        calc S.ncard
            ≤ ({u, -u} : Set (Fin 2 → ℤ)).ncard := Set.ncard_le_ncard hS_sub hpair_fin
          _ ≤ ({-u} : Set (Fin 2 → ℤ)).ncard + 1 := Set.ncard_insert_le u {-u}
          _ = 2 := by simp
      refine ⟨hS_fin, ?_⟩
      have hS_card_real : (S.ncard : ℝ) ≤ 2 := by exact_mod_cast hS_card
      linarith
  · have hν₂' : succMinima L K 2 ≤ 1 := not_lt.mp hν₂
    obtain ⟨hK_props, hν_props, _⟩ := exists_basis_attaining_succMinima L K (by omega : 1 ≤ 2) hK
    rcases hK_props with ⟨_, ⟨_, _, hgn_smul, hgn_add⟩, _, hK_eq, _, _, _, hvol_lt_top⟩
    rcases hν_props with ⟨hν₁_pos, hν_mono, _⟩
    have hν₁_le_ν₂ : succMinima L K 1 ≤ succMinima L K 2 :=
      hν_mono 1 2 (by omega) (by omega) (by omega)
    have hν₁_le : succMinima L K 1 ≤ 1 := hν₁_le_ν₂.trans hν₂'
    obtain ⟨b, hb0, hb1⟩ := exists_zbasis_attaining_succMinima_2d L K hK
    let bℝ : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := b.ofZLatticeBasis ℝ
    have hbℝ_apply : ∀ i : Fin 2, bℝ i = (b i : Fin 2 → ℝ) := fun i => by
      simp [bℝ, Module.Basis.ofZLatticeBasis_apply]
    let F₀ : Set (Fin 2 → ℝ) := ZSpan.fundamentalDomain bℝ
    have hF₀_fd : MeasureTheory.IsAddFundamentalDomain L F₀ MeasureTheory.volume := by
      have hspan : Submodule.span ℤ (Set.range bℝ) = L := b.ofZLatticeBasis_span ℝ
      rw [← hspan]
      exact ZSpan.isAddFundamentalDomain bℝ MeasureTheory.volume
    have hcov_eq : latticeCovolume L = (MeasureTheory.volume F₀).toReal :=
      ZLattice.covolume_eq_measure_fundamentalDomain L MeasureTheory.volume hF₀_fd
    let shift : Fin 2 → ℝ := -((1 / 2 : ℝ) • (bℝ 0 + bℝ 1))
    let P : Set (Fin 2 → ℝ) := (fun z => -shift + z) ⁻¹' F₀
    have hshift_repr : ∀ i : Fin 2, bℝ.repr shift i = -(1 / 2 : ℝ) := by
      intro i
      simp only [shift, map_neg, map_smul, map_add, Finsupp.coe_neg, Finsupp.coe_smul,
        Finsupp.coe_add, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      fin_cases i <;> simp
    have hP_repr : ∀ p ∈ P, ∀ i : Fin 2, -1 / 2 ≤ bℝ.repr p i ∧ bℝ.repr p i < 1 / 2 := by
      intro p hp i
      have hy : -shift + p ∈ F₀ := hp
      rw [ZSpan.mem_fundamentalDomain] at hy
      have hyi : bℝ.repr (-shift + p) i ∈ Set.Ico (0 : ℝ) 1 := hy i
      have hrep : bℝ.repr (-shift + p) i = -bℝ.repr shift i + bℝ.repr p i := by
        simp [map_add, map_neg]
      rw [hrep, hshift_repr i] at hyi
      constructor <;> linarith [hyi.1, hyi.2]
    have hP_sub_K : P ⊆ K := by
      intro p hp
      rw [hK_eq]
      change gaugeNorm K p ≤ 1
      have hp0 : |bℝ.repr p 0| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [(hP_repr p hp 0).1], by linarith [(hP_repr p hp 0).2]⟩
      have hp1 : |bℝ.repr p 1| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [(hP_repr p hp 1).1], by linarith [(hP_repr p hp 1).2]⟩
      have hp_sum : p = (bℝ.repr p 0) • bℝ 0 + (bℝ.repr p 1) • bℝ 1 := by
        have h := (bℝ.sum_repr p).symm
        rw [Fin.sum_univ_two] at h
        exact h
      calc gaugeNorm K p
          = gaugeNorm K ((bℝ.repr p 0) • bℝ 0 + (bℝ.repr p 1) • bℝ 1) := by rw [← hp_sum]
        _ ≤ gaugeNorm K ((bℝ.repr p 0) • bℝ 0) + gaugeNorm K ((bℝ.repr p 1) • bℝ 1) :=
            hgn_add _ _
        _ = |bℝ.repr p 0| * gaugeNorm K (bℝ 0) + |bℝ.repr p 1| * gaugeNorm K (bℝ 1) := by
            rw [hgn_smul, hgn_smul]
        _ = |bℝ.repr p 0| * succMinima L K 1 + |bℝ.repr p 1| * succMinima L K 2 := by
            rw [hbℝ_apply 0, hbℝ_apply 1, hb0, hb1]
        _ ≤ (1 / 2) * 1 + (1 / 2) * 1 := by
            nlinarith [abs_nonneg (bℝ.repr p 0), abs_nonneg (bℝ.repr p 1)]
        _ = 1 := by norm_num
    let T : (Fin 2 → ℤ) → Set (Fin 2 → ℝ) := fun x => (fun z => -emb x + z) ⁻¹' P
    let f2 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := (2 : ℝ) • LinearMap.id
    have hT_sub : ∀ x ∈ S, T x ⊆ f2 '' K := by
      intro x hx z hz
      have hp : -emb x + z ∈ P := hz
      have hx_gn : gaugeNorm K (emb x) ≤ 1 := by
        have hxK : emb x ∈ K := hx.2.1
        rw [hK_eq] at hxK
        exact hxK
      have hp_gn : gaugeNorm K (-emb x + z) ≤ 1 := by
        have hpK : -emb x + z ∈ K := hP_sub_K hp
        rw [hK_eq] at hpK
        exact hpK
      have hhalf_mem : (2⁻¹ : ℝ) • z ∈ K := by
        rw [hK_eq]
        change gaugeNorm K ((2⁻¹ : ℝ) • z) ≤ 1
        rw [hgn_smul]
        have hz_eq : z = emb x + (-emb x + z) := by abel
        have hsum : gaugeNorm K z ≤ 2 := by
          rw [hz_eq]
          linarith [hgn_add (emb x) (-emb x + z)]
        have h2inv : |(2⁻¹ : ℝ)| = 1 / 2 := by norm_num
        rw [h2inv]
        linarith
      refine ⟨(2⁻¹ : ℝ) • z, hhalf_mem, ?_⟩
      simp [f2, smul_smul]
    have hdisj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (T x) (T y) := by
      intro x hx y hy hxy
      rw [Set.disjoint_left]
      intro z hzx hzy
      have hp₁ : -emb x + z ∈ P := hzx
      have hp₂ : -emb y + z ∈ P := hzy
      have hdiff : emb x - emb y = (-emb y + z) - (-emb x + z) := by abel
      let w : L := ⟨emb x - emb y, L.sub_mem hx.1 hy.1⟩
      have hw_coe : emb x - emb y = (b.repr w 0 : ℝ) • bℝ 0 + (b.repr w 1 : ℝ) • bℝ 1 := by
        have h1 : w = b.repr w 0 • b 0 + b.repr w 1 • b 1 := by
          have h := (b.sum_repr w).symm
          rw [Fin.sum_univ_two] at h
          exact h
        have h2 : (w : Fin 2 → ℝ) = ((b.repr w 0 • b 0 + b.repr w 1 • b 1 : L) : Fin 2 → ℝ) :=
          congr_arg Subtype.val h1
        change (w : Fin 2 → ℝ) = _
        rw [h2, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, hbℝ_apply 0, hbℝ_apply 1]
        ext k
        simp [zsmul_eq_mul]
      have hw_zero : ∀ i : Fin 2, b.repr w i = 0 := by
        intro i
        have h1 : bℝ.repr (emb x - emb y) i = (b.repr w i : ℝ) := by
          rw [hw_coe, map_add, map_smul, map_smul]
          fin_cases i <;> simp
        have h2 : bℝ.repr (emb x - emb y) i =
            bℝ.repr (-emb y + z) i - bℝ.repr (-emb x + z) i := by
          rw [hdiff, map_sub, Finsupp.coe_sub, Pi.sub_apply]
        have hlt1 : (-1 : ℝ) < (b.repr w i : ℝ) := by
          linarith [(hP_repr (-emb x + z) hp₁ i).2, (hP_repr (-emb y + z) hp₂ i).1]
        have hlt2 : (b.repr w i : ℝ) < 1 := by
          linarith [(hP_repr (-emb x + z) hp₁ i).1, (hP_repr (-emb y + z) hp₂ i).2]
        have hlt1' : (-1 : ℤ) < b.repr w i := by exact_mod_cast hlt1
        have hlt2' : b.repr w i < 1 := by exact_mod_cast hlt2
        omega
      have hw0 : w = 0 := b.repr.injective (by ext i; simp [hw_zero i])
      have hsub0 : emb x - emb y = 0 := congr_arg Subtype.val hw0
      exact hxy (hemb_inj (sub_eq_zero.mp hsub0))
    have hF₀_meas : MeasurableSet F₀ := by
      have hEq : F₀ = ⋂ i : Fin 2, (bℝ.coord i) ⁻¹' Set.Ico (0 : ℝ) 1 := by
        ext y
        simp [F₀, ZSpan.mem_fundamentalDomain, Module.Basis.coord_apply]
      rw [hEq]
      exact MeasurableSet.iInter fun i =>
        measurableSet_Ico.preimage (bℝ.coord i).continuous_of_finiteDimensional.measurable
    have hP_meas : MeasurableSet P := hF₀_meas.preimage (measurable_const_add (-shift))
    have hvol_P_eq : MeasureTheory.volume P = MeasureTheory.volume F₀ :=
      MeasureTheory.measure_preimage_add MeasureTheory.volume (-shift) F₀
    have hvol_F₀_lt_top : MeasureTheory.volume F₀ < ⊤ := by
      rw [← hvol_P_eq]
      exact lt_of_le_of_lt (MeasureTheory.measure_mono hP_sub_K) hvol_lt_top
    have hvol_P : MeasureTheory.volume P = ENNReal.ofReal (latticeCovolume L) := by
      rw [hvol_P_eq, hcov_eq, ENNReal.ofReal_toReal hvol_F₀_lt_top.ne]
    have hvol_2K : MeasureTheory.volume (f2 '' K) =
        ENNReal.ofReal 4 * MeasureTheory.volume K := by
      rw [MeasureTheory.Measure.addHaar_image_linearMap]
      have hdet : f2.det = 4 := by
        simp [f2, LinearMap.det_smul]
        norm_num
      rw [hdet]
      norm_num
    have hA_bound : ∀ A : Finset (Fin 2 → ℤ), (A : Set (Fin 2 → ℤ)) ⊆ S →
        (A.card : ℝ) ≤ 4 * ((MeasureTheory.volume K).toReal / latticeCovolume L) := by
      intro A hAS
      have hpd : (A : Set (Fin 2 → ℤ)).PairwiseDisjoint T :=
        fun x hx y hy hxy => hdisj x (hAS hx) y (hAS hy) hxy
      have hmeas : ∀ x ∈ A, MeasurableSet (T x) := fun x _ =>
        hP_meas.preimage (measurable_const_add (-emb x))
      have hunion_sub : (⋃ x ∈ A, T x) ⊆ f2 '' K := by
        intro z hz
        simp only [Set.mem_iUnion] at hz
        rcases hz with ⟨x, hxA, hzx⟩
        exact hT_sub x (hAS hxA) hzx
      have hle_enn : ENNReal.ofReal ((A.card : ℝ) * latticeCovolume L) ≤
          ENNReal.ofReal (4 * (MeasureTheory.volume K).toReal) := by
        calc ENNReal.ofReal ((A.card : ℝ) * latticeCovolume L)
            = ENNReal.ofReal (A.card : ℝ) * ENNReal.ofReal (latticeCovolume L) :=
              ENNReal.ofReal_mul (Nat.cast_nonneg _)
          _ = (A.card : ENNReal) * MeasureTheory.volume P := by
              rw [hvol_P, ENNReal.ofReal_natCast]
          _ = ∑ x ∈ A, MeasureTheory.volume (T x) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              refine Finset.sum_congr rfl fun x _ => ?_
              exact (MeasureTheory.measure_preimage_add MeasureTheory.volume (-emb x) P).symm
          _ = MeasureTheory.volume (⋃ x ∈ A, T x) :=
              (MeasureTheory.measure_biUnion_finset hpd hmeas).symm
          _ ≤ MeasureTheory.volume (f2 '' K) := MeasureTheory.measure_mono hunion_sub
          _ = ENNReal.ofReal 4 * MeasureTheory.volume K := hvol_2K
          _ = ENNReal.ofReal 4 * ENNReal.ofReal (MeasureTheory.volume K).toReal := by
              rw [ENNReal.ofReal_toReal hvol_lt_top.ne]
          _ = ENNReal.ofReal (4 * (MeasureTheory.volume K).toReal) :=
              (ENNReal.ofReal_mul (by norm_num)).symm
      have hle_real : (A.card : ℝ) * latticeCovolume L ≤ 4 * (MeasureTheory.volume K).toReal :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)).mp hle_enn
      have hdiv : (A.card : ℝ) ≤ 4 * (MeasureTheory.volume K).toReal / latticeCovolume L :=
        (le_div_iff₀ hcov_pos).mpr hle_real
      linarith [show 4 * ((MeasureTheory.volume K).toReal / latticeCovolume L) =
        4 * (MeasureTheory.volume K).toReal / latticeCovolume L by ring]
    have hS_fin : S.Finite := by
      by_contra hinf
      have hinf' : S.Infinite := hinf
      let N : ℕ := Nat.floor (4 * ((MeasureTheory.volume K).toReal / latticeCovolume L)) + 1
      obtain ⟨A, hAS, hAcard⟩ := hinf'.exists_subset_card_eq N
      have h1 := hA_bound A hAS
      rw [hAcard] at h1
      have h2 : 4 * ((MeasureTheory.volume K).toReal / latticeCovolume L) < (N : ℝ) := by
        simpa [N] using Nat.lt_floor_add_one (4 * ((MeasureTheory.volume K).toReal / latticeCovolume L))
      linarith
    refine ⟨hS_fin, ?_⟩
    have hcard_le : (S.ncard : ℝ) ≤ 4 * ((MeasureTheory.volume K).toReal / latticeCovolume L) := by
      rw [Set.ncard_eq_toFinset_card S hS_fin]
      exact hA_bound hS_fin.toFinset (by simp)
    linarith

end Cl3SecondMoment
end
