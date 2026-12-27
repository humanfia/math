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
import Formal.Cl3SecondMoment.L2_minkowski_second_step

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

theorem minkowski_second_upper {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (K : Set (Fin d → ℝ))
    (hd : 1 ≤ d) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hK : IsSymmConvexBody K) :
    (∏ i : Fin d, succMinima Λ K ((i : ℕ) + 1)) * (MeasureTheory.volume K).toReal ≤
      (2 : ℝ) ^ d * latticeCovolume Λ := by
  obtain ⟨⟨_, _, _, _, _, hvol_eq, _, _⟩, ⟨hν1_pos, hν_mono, b, hb_indep, hb_mem, hb_norm⟩, _⟩ :=
    exists_basis_attaining_succMinima Λ K hd hK
  have hν_pos : ∀ k : ℕ, 1 ≤ k → k ≤ d → 0 < succMinima Λ K k :=
    fun k hk1 hkd => lt_of_lt_of_le hν1_pos (hν_mono 1 k le_rfl hk1 hkd)
  haveI : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  haveI : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  let bℤ := Module.Free.chooseBasis ℤ Λ
  let bℝ := bℤ.ofZLatticeBasis ℝ Λ
  let F : Set (Fin d → ℝ) := ZSpan.fundamentalDomain bℝ
  have hF_span : Submodule.span ℤ (Set.range bℝ) = Λ := bℤ.ofZLatticeBasis_span ℝ Λ
  have hF : MeasureTheory.IsAddFundamentalDomain Λ.toAddSubgroup F MeasureTheory.volume := by
    rw [← hF_span]
    exact ZSpan.isAddFundamentalDomain bℝ MeasureTheory.volume
  have hF_lt_top : MeasureTheory.volume F < ⊤ :=
    (ZSpan.fundamentalDomain_isBounded bℝ).measure_lt_top
  have hF_covol : (MeasureTheory.volume F).toReal = latticeCovolume Λ :=
    (ZLattice.covolume_eq_measure_fundamentalDomain Λ MeasureTheory.volume hF).symm
  let Kopen : Set (Fin d → ℝ) := {x : Fin d → ℝ | gaugeNorm K x < 1}
  let μ : ℕ → ℝ := fun k =>
    (MeasureTheory.volume
      (F ∩ Set.image2 (fun x y : Fin d → ℝ => x + y)
        ((fun x : Fin d → ℝ => (succMinima Λ K k / 2) • x) '' Kopen)
        (Λ : Set (Fin d → ℝ)))).toReal
  have ⟨hμ_base, hμ_step⟩ :=
    torus_measure_scaling_step hd Λ F hF K hK b hb_mem hb_indep hb_norm
  have hμ_ind : ∀ m : ℕ, m < d →
      (∏ i ∈ Finset.range m, (succMinima Λ K (i + 1) / 2)) *
        (succMinima Λ K (m + 1) / 2) ^ (d - m) * (MeasureTheory.volume Kopen).toReal ≤
        μ (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.prod_empty, one_mul, zero_add, Nat.sub_zero]
      exact le_of_eq hμ_base.symm
    | succ m ih =>
      intro hmd
      have hih := ih (by omega)
      have hstep := hμ_step (m + 1 + 1) (by omega) (by omega)
      have hsub0 : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub1 : d - (m + 1 + 1) + 1 = d - (m + 1) := by omega
      have hsub2 : d - m = (d - (m + 1)) + 1 := by omega
      rw [hsub0, hsub1] at hstep
      have hνm_pos : 0 < succMinima Λ K (m + 1) := hν_pos (m + 1) (by omega) (by omega)
      have hνm1_pos : 0 < succMinima Λ K (m + 1 + 1) :=
        hν_pos (m + 1 + 1) (by omega) (by omega)
      have hratio_nonneg :
          0 ≤ (succMinima Λ K (m + 1 + 1) / succMinima Λ K (m + 1)) ^ (d - (m + 1)) := by
        positivity
      have h1 := mul_le_mul_of_nonneg_left hih hratio_nonneg
      refine le_trans ?_ (le_trans h1 hstep)
      apply le_of_eq
      rw [Finset.prod_range_succ, hsub2, pow_succ]
      have hmul :
          (succMinima Λ K (m + 1 + 1) / succMinima Λ K (m + 1)) ^ (d - (m + 1)) *
            (succMinima Λ K (m + 1) / 2) ^ (d - (m + 1)) =
          (succMinima Λ K (m + 1 + 1) / 2) ^ (d - (m + 1)) := by
        rw [← mul_pow]
        congr 1
        have hne : succMinima Λ K (m + 1) ≠ 0 := ne_of_gt hνm_pos
        field_simp
      calc
        (∏ x ∈ Finset.range m, succMinima Λ K (x + 1) / 2) *
            (succMinima Λ K (m + 1) / 2) *
            (succMinima Λ K (m + 1 + 1) / 2) ^ (d - (m + 1)) *
            (MeasureTheory.volume Kopen).toReal
            = (∏ x ∈ Finset.range m, succMinima Λ K (x + 1) / 2) *
                (succMinima Λ K (m + 1) / 2) *
                ((succMinima Λ K (m + 1 + 1) / succMinima Λ K (m + 1)) ^ (d - (m + 1)) *
                  (succMinima Λ K (m + 1) / 2) ^ (d - (m + 1))) *
                (MeasureTheory.volume Kopen).toReal := by rw [hmul]
        _ = (succMinima Λ K (m + 1 + 1) / succMinima Λ K (m + 1)) ^ (d - (m + 1)) *
              ((∏ x ∈ Finset.range m, succMinima Λ K (x + 1) / 2) *
                ((succMinima Λ K (m + 1) / 2) ^ (d - (m + 1)) * (succMinima Λ K (m + 1) / 2)) *
                (MeasureTheory.volume Kopen).toReal) := by ring
  have hfinal := hμ_ind (d - 1) (by omega)
  have hd_sub : d - (d - 1) = 1 := by omega
  have hd_add : d - 1 + 1 = d := by omega
  rw [hd_sub, pow_one, ← Finset.prod_range_succ, hd_add] at hfinal
  rw [← Fin.prod_univ_eq_prod_range (fun i => succMinima Λ K (i + 1) / 2) d] at hfinal
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin] at hfinal
  change ((∏ i : Fin d, succMinima Λ K ((i : ℕ) + 1)) / (2 : ℝ) ^ d) *
      (MeasureTheory.volume Kopen).toReal ≤ μ d at hfinal
  rw [hvol_eq] at hfinal
  have hμ_le_covol : μ d ≤ latticeCovolume Λ := by
    calc μ d
        ≤ (MeasureTheory.volume F).toReal :=
          ENNReal.toReal_mono (ne_of_lt hF_lt_top)
            (MeasureTheory.measure_mono Set.inter_subset_left)
      _ = latticeCovolume Λ := hF_covol
  have hcomb :
      ((∏ i : Fin d, succMinima Λ K ((i : ℕ) + 1)) / (2 : ℝ) ^ d) *
        (MeasureTheory.volume K).toReal ≤ latticeCovolume Λ :=
    le_trans hfinal hμ_le_covol
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h2pos] at hcomb
  linarith

end Cl3SecondMoment
end
