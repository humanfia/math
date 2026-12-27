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
import Formal.Cl3SecondMoment.L2_minkowski_second
import Formal.Cl3SecondMoment.L2_cross_polytope_vol
import Formal.Cl3SecondMoment.L2_basis_2d

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma int_mem_Icc_floor_of_abs_le {c : ℤ} {r : ℝ} (hc : |(c : ℝ)| ≤ r) :
    c ∈ Finset.Icc (-(⌊r⌋₊ : ℤ)) (⌊r⌋₊ : ℤ) := by
  have hnat : (c.natAbs : ℝ) ≤ r := by
    rcases Int.natAbs_eq c with h | h
    · rw [h] at hc; simpa using hc
    · rw [h] at hc; simpa using hc
  have hle : c.natAbs ≤ ⌊r⌋₊ := Nat.le_floor hnat
  rw [Finset.mem_Icc]
  omega

private lemma card_Icc_neg_nat (m : ℕ) :
    (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
  rw [Int.card_Icc]
  omega

private lemma cross_polytope_area_le {K : Set (Fin 2 → ℝ)} (hK : IsSymmConvexBody K)
    (hvol_ne_top : MeasureTheory.volume K ≠ ⊤)
    {v₁ v₂ : Fin 2 → ℝ} (hv₁ : v₁ ∈ K) (hv₂ : v₂ ∈ K) :
    2 * |Matrix.det (Matrix.of ![v₁, v₂])| ≤ (MeasureTheory.volume K).toReal := by
  have hsub : convexHull ℝ ({v₁, -v₁, v₂, -v₂} : Set (Fin 2 → ℝ)) ⊆ K := by
    apply convexHull_min _ hK.convex
    rintro x (rfl | rfl | rfl | rfl)
    · exact hv₁
    · exact hK.symm v₁ hv₁
    · exact hv₂
    · exact hK.symm v₂ hv₂
  have hle : MeasureTheory.volume (convexHull ℝ ({v₁, -v₁, v₂, -v₂} : Set (Fin 2 → ℝ))) ≤
      MeasureTheory.volume K :=
    MeasureTheory.measure_mono hsub
  rw [cross_polytope_vol.1 v₁ v₂] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal hvol_ne_top).mp hle

private lemma finrank_span_inter_lt_of_one_lt_succMinima
    (L : Submodule ℤ (Fin 2 → ℝ)) (K : Set (Fin 2 → ℝ)) (i : ℕ)
    (hi : 1 < succMinima L K i) :
    Module.finrank ℝ (Submodule.span ℝ ((L : Set (Fin 2 → ℝ)) ∩ K)) < i := by
  by_contra h
  push Not at h
  have hmem : (1 : ℝ) ∈ { r : ℝ | 0 < r ∧ i ≤ Module.finrank ℝ
      (Submodule.span ℝ ((L : Set (Fin 2 → ℝ)) ∩ ((fun x : Fin 2 → ℝ => r • x) '' K))) } := by
    refine ⟨by norm_num, ?_⟩
    have hK1 : (fun x : Fin 2 → ℝ => (1 : ℝ) • x) '' K = K := by
      ext x; simp
    rw [hK1]
    exact h
  have hbdd : BddBelow { r : ℝ | 0 < r ∧ i ≤ Module.finrank ℝ
      (Submodule.span ℝ ((L : Set (Fin 2 → ℝ)) ∩ ((fun x : Fin 2 → ℝ => r • x) '' K))) } :=
    ⟨0, fun r hr => hr.1.le⟩
  have hle : succMinima L K i ≤ 1 := csInf_le hbdd hmem
  linarith

theorem card_lattice_inter_body_2d
    (L : Submodule ℤ (Fin 2 → ℝ)) (K : Set (Fin 2 → ℝ))
    [DiscreteTopology L] [IsZLattice ℝ L] (hK : IsSymmConvexBody K) :
    ((L : Set (Fin 2 → ℝ)) ∩ K).Finite ∧
      (((L : Set (Fin 2 → ℝ)) ∩ K).ncard : ℝ) ≤
        1 + 2 / succMinima L K 1 +
          (25 / 2 : ℝ) * ((MeasureTheory.volume K).toReal / latticeCovolume L) := by
  set ν₁ : ℝ := succMinima L K 1
  set ν₂ : ℝ := succMinima L K 2
  set D : ℝ := latticeCovolume L
  set areaK : ℝ := (MeasureTheory.volume K).toReal
  -- Unpack properties of gaugeNorm, K, and successive minima
  obtain ⟨⟨_, ⟨_, _, hgauge_smul, _⟩, _, hK_eq, _, _, _, hvol_lt_top⟩,
    ⟨hν₁_pos, hν_mono, _⟩, _⟩ :=
    exists_basis_attaining_succMinima L K (by decide : 1 ≤ 2) hK
  have hν₁₂ : ν₁ ≤ ν₂ := hν_mono 1 2 (by decide) (by decide) (by decide)
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le hν₁_pos hν₁₂
  have hD_pos : 0 < D := ZLattice.covolume_pos L MeasureTheory.volume
  have hareaK_nonneg : 0 ≤ areaK := ENNReal.toReal_nonneg
  have hvol_ne_top : MeasureTheory.volume K ≠ ⊤ := hvol_lt_top.ne
  have hmemK_iff : ∀ x : Fin 2 → ℝ, x ∈ K ↔ gaugeNorm K x ≤ 1 :=
    fun x => Set.ext_iff.mp hK_eq x
  -- Obtain a ℤ-basis of L attaining (ν₁, ν₂)
  obtain ⟨b, hb0, hb1⟩ := exists_zbasis_attaining_succMinima_2d L K hK
  set bR : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := b.ofZLatticeBasis ℝ
  set f₁ : Fin 2 → ℝ := (b 0 : Fin 2 → ℝ)
  set f₂ : Fin 2 → ℝ := (b 1 : Fin 2 → ℝ)
  have hbRi : ∀ i : Fin 2, bR i = (b i : Fin 2 → ℝ) :=
    fun i => Module.Basis.ofZLatticeBasis_apply ℝ L b i
  have hbR0 : bR 0 = f₁ := hbRi 0
  have hbR1 : bR 1 = f₂ := hbRi 1
  -- Coordinate representation for elements of L
  have hrepr : ∀ x : Fin 2 → ℝ, x ∈ (L : Set (Fin 2 → ℝ)) →
      ∃ c₁ c₂ : ℤ, x = (c₁ : ℝ) • f₁ + (c₂ : ℝ) • f₂ := by
    intro x hxL
    let y : L := ⟨x, hxL⟩
    refine ⟨b.repr y 0, b.repr y 1, ?_⟩
    have hy : b.repr y 0 • b 0 + b.repr y 1 • b 1 = y := by
      have hsum := b.sum_repr y
      rw [Fin.sum_univ_two] at hsum
      exact hsum
    have hy_coe := congrArg (Subtype.val : L → Fin 2 → ℝ) hy
    simpa [y, f₁, f₂, Int.cast_smul_eq_zsmul] using hy_coe.symm
  -- Relate latticeCovolume L to |det(f₁, f₂)|
  have hD_eq : D = |Matrix.det (Matrix.of ![f₁, f₂])| := by
    have hmat : Matrix.of bR = Matrix.of ![f₁, f₂] := by
      ext i j
      fin_cases i
      · simp [hbR0]
      · simp [hbR1]
    have hspan : Submodule.span ℤ (Set.range bR) = L := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [hbRi i]
        exact (b i).2
      · intro x hx
        obtain ⟨c₁, c₂, rfl⟩ := hrepr x hx
        rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, hbR0⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, hbR1⟩))
    have hfund_eq : ∀ (M₁ M₂ : Submodule ℤ (Fin 2 → ℝ)), M₁ = M₂ →
        MeasureTheory.IsAddFundamentalDomain M₁ (ZSpan.fundamentalDomain bR) MeasureTheory.volume →
        MeasureTheory.IsAddFundamentalDomain M₂ (ZSpan.fundamentalDomain bR) MeasureTheory.volume := by
      rintro _ _ rfl h; exact h
    have hfund : MeasureTheory.IsAddFundamentalDomain L (ZSpan.fundamentalDomain bR)
        MeasureTheory.volume :=
      hfund_eq _ _ hspan (ZSpan.isAddFundamentalDomain bR MeasureTheory.volume)
    have hcov : D = (MeasureTheory.volume (ZSpan.fundamentalDomain bR)).toReal :=
      ZLattice.covolume_eq_measure_fundamentalDomain L MeasureTheory.volume hfund
    rw [hcov]
    simp [ZSpan.volume_fundamentalDomain, hmat]
  -- Scaled basis vectors lie in K
  have hf₁_scaled : ν₁⁻¹ • f₁ ∈ K := by
    rw [hmemK_iff]
    have h1 : gaugeNorm K (ν₁⁻¹ • f₁) = 1 := by
      rw [hgauge_smul, hb0, abs_of_pos (inv_pos.mpr hν₁_pos), inv_mul_cancel₀ hν₁_pos.ne']
    linarith
  have hf₂_scaled : ν₂⁻¹ • f₂ ∈ K := by
    rw [hmemK_iff]
    have h1 : gaugeNorm K (ν₂⁻¹ • f₂) = 1 := by
      rw [hgauge_smul, hb1, abs_of_pos (inv_pos.mpr hν₂_pos), inv_mul_cancel₀ hν₂_pos.ne']
    linarith
  -- Minkowski's second theorem for d = 2
  have hmink : ν₁ * ν₂ * areaK ≤ 4 * D := by
    have h := minkowski_second_upper L K (by decide : 1 ≤ 2) hK
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one] at h
    norm_num at h
    linarith
  -- Unconditional coordinate bounds |c₁| ≤ 2 / ν₁ and |c₂| ≤ 2 / ν₂ for x ∈ L ∩ K
  have hcoord_bound : ∀ c₁ c₂ : ℤ, (c₁ : ℝ) • f₁ + (c₂ : ℝ) • f₂ ∈ K →
      |(c₁ : ℝ)| ≤ 2 / ν₁ ∧ |(c₂ : ℝ)| ≤ 2 / ν₂ := by
    intro c₁ c₂ hxK
    constructor
    · have harea := cross_polytope_area_le hK hvol_ne_top hxK hf₂_scaled
      have hdet : Matrix.det (Matrix.of ![(c₁ : ℝ) • f₁ + (c₂ : ℝ) • f₂, ν₂⁻¹ • f₂]) =
          (c₁ : ℝ) * ν₂⁻¹ * Matrix.det (Matrix.of ![f₁, f₂]) := by
        simp [Matrix.det_fin_two]
        ring
      rw [hdet, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν₂_pos), ← hD_eq] at harea
      have h1 : (ν₁ * ν₂) * (2 * (|(c₁ : ℝ)| * ν₂⁻¹ * D)) ≤ (ν₁ * ν₂) * areaK :=
        mul_le_mul_of_nonneg_left harea (by positivity)
      have h2 : (ν₁ * ν₂) * (2 * (|(c₁ : ℝ)| * ν₂⁻¹ * D)) = 2 * D * (|(c₁ : ℝ)| * ν₁) := by
        calc (ν₁ * ν₂) * (2 * (|(c₁ : ℝ)| * ν₂⁻¹ * D))
            = 2 * D * (|(c₁ : ℝ)| * ν₁) * (ν₂ * ν₂⁻¹) := by ring
          _ = 2 * D * (|(c₁ : ℝ)| * ν₁) := by rw [mul_inv_cancel₀ hν₂_pos.ne', mul_one]
      rw [le_div_iff₀ hν₁_pos]
      nlinarith
    · have harea := cross_polytope_area_le hK hvol_ne_top hf₁_scaled hxK
      have hdet : Matrix.det (Matrix.of ![ν₁⁻¹ • f₁, (c₁ : ℝ) • f₁ + (c₂ : ℝ) • f₂]) =
          ν₁⁻¹ * (c₂ : ℝ) * Matrix.det (Matrix.of ![f₁, f₂]) := by
        simp [Matrix.det_fin_two]
        ring
      rw [hdet, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν₁_pos), ← hD_eq] at harea
      have h1 : (ν₁ * ν₂) * (2 * (ν₁⁻¹ * |(c₂ : ℝ)| * D)) ≤ (ν₁ * ν₂) * areaK :=
        mul_le_mul_of_nonneg_left harea (by positivity)
      have h2 : (ν₁ * ν₂) * (2 * (ν₁⁻¹ * |(c₂ : ℝ)| * D)) = 2 * D * (|(c₂ : ℝ)| * ν₂) := by
        calc (ν₁ * ν₂) * (2 * (ν₁⁻¹ * |(c₂ : ℝ)| * D))
            = 2 * D * (|(c₂ : ℝ)| * ν₂) * (ν₁ * ν₁⁻¹) := by ring
          _ = 2 * D * (|(c₂ : ℝ)| * ν₂) := by rw [mul_inv_cancel₀ hν₁_pos.ne', mul_one]
      rw [le_div_iff₀ hν₂_pos]
      nlinarith
  -- Finite box covering L ∩ K (used both for finiteness and for Case 3)
  let m₁ : ℕ := ⌊2 / ν₁⌋₊
  let m₂ : ℕ := ⌊2 / ν₂⌋₊
  let box : Finset (ℤ × ℤ) :=
    Finset.Icc (-(m₁ : ℤ)) (m₁ : ℤ) ×ˢ Finset.Icc (-(m₂ : ℤ)) (m₂ : ℤ)
  let φ : ℤ × ℤ → (Fin 2 → ℝ) := fun p => (p.1 : ℝ) • f₁ + (p.2 : ℝ) • f₂
  have hsub_box : ((L : Set (Fin 2 → ℝ)) ∩ K) ⊆ φ '' (box : Set (ℤ × ℤ)) := by
    intro x ⟨hxL, hxK⟩
    obtain ⟨c₁, c₂, rfl⟩ := hrepr x hxL
    obtain ⟨hc₁, hc₂⟩ := hcoord_bound c₁ c₂ hxK
    exact ⟨(c₁, c₂), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨int_mem_Icc_floor_of_abs_le hc₁, int_mem_Icc_floor_of_abs_le hc₂⟩), rfl⟩
  have hfin : ((L : Set (Fin 2 → ℝ)) ∩ K).Finite :=
    (box.finite_toSet.image φ).subset hsub_box
  refine ⟨hfin, ?_⟩
  have hterm2_nonneg : 0 ≤ 2 / ν₁ := by positivity
  have hterm3_nonneg : 0 ≤ (25 / 2 : ℝ) * (areaK / D) := by positivity
  -- Split into the three cases: ν₁ > 1, ν₁ ≤ 1 < ν₂, and ν₂ ≤ 1
  by_cases hcase1 : 1 < ν₁
  · -- Case 1: ν₁ > 1, so L ∩ K ⊆ {0}
    have hfr := finrank_span_inter_lt_of_one_lt_succMinima L K 1 hcase1
    have hbot : Submodule.span ℝ ((L : Set (Fin 2 → ℝ)) ∩ K) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp hfr)
    have hsub0 : ((L : Set (Fin 2 → ℝ)) ∩ K) ⊆ ({0} : Set (Fin 2 → ℝ)) := by
      intro x hx
      have : x ∈ Submodule.span ℝ ((L : Set (Fin 2 → ℝ)) ∩ K) := Submodule.subset_span hx
      rw [hbot, Submodule.mem_bot] at this
      exact this
    have hcard : ((L : Set (Fin 2 → ℝ)) ∩ K).ncard ≤ 1 := by
      calc ((L : Set (Fin 2 → ℝ)) ∩ K).ncard
          ≤ ({0} : Set (Fin 2 → ℝ)).ncard := Set.ncard_le_ncard hsub0 (Set.finite_singleton 0)
        _ = 1 := Set.ncard_singleton 0
    have hcardR : (((L : Set (Fin 2 → ℝ)) ∩ K).ncard : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith
  · push Not at hcase1
    by_cases hcase2 : 1 < ν₂
    · -- Case 2: ν₁ ≤ 1 < ν₂, so L ∩ K ⊆ ℤ • f₁
      have hfr := finrank_span_inter_lt_of_one_lt_succMinima L K 2 hcase2
      have hf₁_mem : f₁ ∈ (L : Set (Fin 2 → ℝ)) ∩ K := by
        refine ⟨(b 0).2, ?_⟩
        rw [hmemK_iff, hb0]
        exact hcase1
      let m : ℕ := ⌊1 / ν₁⌋₊
      let seg : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
      let ψ : ℤ → (Fin 2 → ℝ) := fun c => (c : ℝ) • f₁
      have hsub_seg : ((L : Set (Fin 2 → ℝ)) ∩ K) ⊆ ψ '' (seg : Set ℤ) := by
        intro x ⟨hxL, hxK⟩
        obtain ⟨c₁, c₂, rfl⟩ := hrepr x hxL
        have hc₂_zero : c₂ = 0 := by
          by_contra hc₂_ne
          have hc₂R_ne : (c₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc₂_ne
          set W : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ ((L : Set (Fin 2 → ℝ)) ∩ K)
          have hf₁W : f₁ ∈ W := Submodule.subset_span hf₁_mem
          have hxW : (c₁ : ℝ) • f₁ + (c₂ : ℝ) • f₂ ∈ W := Submodule.subset_span ⟨hxL, hxK⟩
          have hf₂W : f₂ ∈ W := by
            have hsubW : (c₂ : ℝ) • f₂ ∈ W := by
              have := W.sub_mem hxW (W.smul_mem (c₁ : ℝ) hf₁W)
              simpa using this
            have := W.smul_mem (c₂ : ℝ)⁻¹ hsubW
            simpa [inv_smul_smul₀ hc₂R_ne] using this
          have hW_top : W = ⊤ := by
            rw [eq_top_iff, ← bR.span_eq, Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            fin_cases i
            · simpa [hbR0] using hf₁W
            · simpa [hbR1] using hf₂W
          have hfrW : Module.finrank ℝ W = 2 := by
            rw [hW_top]
            exact Submodule.topEquiv.finrank_eq.trans (Module.finrank_fin_fun ℝ)
          omega
        subst hc₂_zero
        simp only [Int.cast_zero, zero_smul, add_zero] at hxK ⊢
        have hc₁_le : |(c₁ : ℝ)| ≤ 1 / ν₁ := by
          rw [hmemK_iff, hgauge_smul, hb0] at hxK
          rw [le_div_iff₀ hν₁_pos]
          exact hxK
        exact ⟨c₁, Finset.mem_coe.mpr (int_mem_Icc_floor_of_abs_le hc₁_le), rfl⟩
      have hcard : ((L : Set (Fin 2 → ℝ)) ∩ K).ncard ≤ 2 * m + 1 := by
        calc ((L : Set (Fin 2 → ℝ)) ∩ K).ncard
            ≤ (ψ '' (seg : Set ℤ)).ncard :=
              Set.ncard_le_ncard hsub_seg (seg.finite_toSet.image ψ)
          _ ≤ (seg : Set ℤ).ncard := Set.ncard_image_le seg.finite_toSet
          _ = seg.card := Set.ncard_coe_finset _
          _ = 2 * m + 1 := card_Icc_neg_nat m
      have hm_le : (m : ℝ) ≤ 1 / ν₁ := Nat.floor_le (by positivity)
      have hcardR : (((L : Set (Fin 2 → ℝ)) ∩ K).ncard : ℝ) ≤ 2 * (m : ℝ) + 1 := by
        exact_mod_cast hcard
      linarith [show 2 * (1 / ν₁) = 2 / ν₁ by ring]
    · -- Case 3: ν₂ ≤ 1 (hence ν₁ ≤ ν₂ ≤ 1)
      push Not at hcase2
      have harea12 := cross_polytope_area_le hK hvol_ne_top hf₁_scaled hf₂_scaled
      have hdet12 : Matrix.det (Matrix.of ![ν₁⁻¹ • f₁, ν₂⁻¹ • f₂]) =
          ν₁⁻¹ * ν₂⁻¹ * Matrix.det (Matrix.of ![f₁, f₂]) := by
        simp [Matrix.det_fin_two]
        ring
      rw [hdet12, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν₁_pos),
        abs_of_pos (inv_pos.mpr hν₂_pos), ← hD_eq] at harea12
      have hinv_prod : (ν₁ * ν₂)⁻¹ ≤ areaK / (2 * D) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * D)]
        have heq : (ν₁ * ν₂)⁻¹ * (2 * D) = 2 * (ν₁⁻¹ * ν₂⁻¹ * D) := by
          rw [mul_inv]; ring
        linarith
      have hcard : ((L : Set (Fin 2 → ℝ)) ∩ K).ncard ≤ (2 * m₁ + 1) * (2 * m₂ + 1) := by
        calc ((L : Set (Fin 2 → ℝ)) ∩ K).ncard
            ≤ (φ '' (box : Set (ℤ × ℤ))).ncard :=
              Set.ncard_le_ncard hsub_box (box.finite_toSet.image φ)
          _ ≤ (box : Set (ℤ × ℤ)).ncard := Set.ncard_image_le box.finite_toSet
          _ = box.card := Set.ncard_coe_finset _
          _ = (Finset.Icc (-(m₁ : ℤ)) (m₁ : ℤ)).card *
                (Finset.Icc (-(m₂ : ℤ)) (m₂ : ℤ)).card := Finset.card_product _ _
          _ = (2 * m₁ + 1) * (2 * m₂ + 1) := by rw [card_Icc_neg_nat m₁, card_Icc_neg_nat m₂]
      have hm₁_le : (m₁ : ℝ) ≤ 2 / ν₁ := Nat.floor_le (by positivity)
      have hm₂_le : (m₂ : ℝ) ≤ 2 / ν₂ := Nat.floor_le (by positivity)
      have h1_le_inv1 : 1 ≤ 1 / ν₁ := by rw [le_div_iff₀ hν₁_pos]; linarith
      have h1_le_inv2 : 1 ≤ 1 / ν₂ := by rw [le_div_iff₀ hν₂_pos]; linarith
      have hb₁ : (2 * (m₁ : ℝ) + 1) ≤ 5 / ν₁ := by
        linarith [show 2 * (2 / ν₁) + 1 / ν₁ = 5 / ν₁ by ring]
      have hb₂ : (2 * (m₂ : ℝ) + 1) ≤ 5 / ν₂ := by
        linarith [show 2 * (2 / ν₂) + 1 / ν₂ = 5 / ν₂ by ring]
      have hcardR : (((L : Set (Fin 2 → ℝ)) ∩ K).ncard : ℝ) ≤
          (2 * (m₁ : ℝ) + 1) * (2 * (m₂ : ℝ) + 1) := by
        exact_mod_cast hcard
      have hprod_le : (2 * (m₁ : ℝ) + 1) * (2 * (m₂ : ℝ) + 1) ≤ (5 / ν₁) * (5 / ν₂) :=
        mul_le_mul hb₁ hb₂ (by positivity) (by positivity)
      have h55 : (5 / ν₁) * (5 / ν₂) = 25 * (ν₁ * ν₂)⁻¹ := by
        rw [div_mul_div_comm, div_eq_mul_inv]
        norm_num
      have h25 : 25 * (ν₁ * ν₂)⁻¹ ≤ (25 / 2 : ℝ) * (areaK / D) := by
        have : 25 * (areaK / (2 * D)) = (25 / 2 : ℝ) * (areaK / D) := by ring
        linarith
      linarith

end Cl3SecondMoment
end
