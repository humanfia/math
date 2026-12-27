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
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.L_padic_linear_measure

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma padicPi_norm_add_le_max {p d : ℕ} [Fact p.Prime]
    (u v : Fin d → PadicInt p) : ‖u + v‖ ≤ max ‖u‖ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg u))).2 fun i => ?_
  exact (IsUltrametricDist.norm_add_le_max (u i) (v i)).trans
    (max_le_max (norm_le_pi_norm u i) (norm_le_pi_norm v i))

private lemma padicPi_norm_add_eq_left {p d : ℕ} [Fact p.Prime]
    (u v : Fin d → PadicInt p) (hv : ‖v‖ < ‖u‖) : ‖u + v‖ = ‖u‖ := by
  apply le_antisymm
  · exact (padicPi_norm_add_le_max u v).trans (max_le le_rfl hv.le)
  · have h : ‖u‖ ≤ max ‖u + v‖ ‖v‖ := by
      calc ‖u‖ = ‖(u + v) + (-v)‖ := by rw [add_neg_cancel_right]
        _ ≤ max ‖u + v‖ ‖-v‖ := padicPi_norm_add_le_max (u + v) (-v)
        _ = max ‖u + v‖ ‖v‖ := by rw [norm_neg]
    rcases le_max_iff.mp h with h1 | h2
    · exact h1
    · exact absurd h2 (not_le_of_gt hv)

private lemma padicPi_range_coset_eq_closedBall (p d : ℕ) [Fact p.Prime]
    (a : Fin d → PadicInt p) (N : ℕ) :
    Set.range (fun x : Fin d → PadicInt p => a + (p : PadicInt p) ^ N • x) =
      Metric.closedBall a (((p : ℝ) ^ N)⁻¹) := by
  ext y
  rw [Metric.mem_closedBall, dist_eq_norm,
    pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ ((p : ℝ) ^ N)⁻¹)]
  constructor
  · rintro ⟨x, rfl⟩ i
    have hpow : ‖(p : PadicInt p) ^ N * x i‖ ≤ (p : ℝ) ^ (-(N : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ N).2
        (Ideal.mem_span_singleton.2 ⟨x i, rfl⟩)
    simpa [zpow_neg, zpow_natCast] using hpow
  · intro hy
    have hcoord : ∀ i : Fin d, ∃ xi : PadicInt p, y i - a i = (p : PadicInt p) ^ N * xi := by
      intro i
      have hi : ‖y i - a i‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
        simpa [zpow_neg, zpow_natCast] using hy i
      exact Ideal.mem_span_singleton.1
        ((PadicInt.norm_le_pow_iff_mem_span_pow (y i - a i) N).1 hi)
    choose x hx using hcoord
    refine ⟨x, ?_⟩
    ext i
    simp [← hx i]

private lemma padicPi_range_eq_closedBall (p d r : ℕ) [Fact p.Prime] :
    Set.range (fun x : Fin d → PadicInt p => (p : PadicInt p) ^ r • x) =
      Metric.closedBall 0 (((p : ℝ) ^ r)⁻¹) := by
  simpa using padicPi_range_coset_eq_closedBall p d 0 r

private lemma padicPi_closedBall_subset_of_mem {p d : ℕ} [Fact p.Prime]
    {a b z : Fin d → PadicInt p} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (hz₁ : z ∈ Metric.closedBall a r₁) (hz₂ : z ∈ Metric.closedBall b r₂) :
    Metric.closedBall a r₁ ⊆ Metric.closedBall b r₂ := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hz₁ hz₂ hw ⊢
  have h1 : ‖w - z‖ ≤ r₁ := by
    have : w - z = (w - a) + (-(z - a)) := by abel
    rw [this]
    refine (padicPi_norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    exact max_le hw hz₁
  have : w - b = (w - z) + (z - b) := by abel
  rw [this]
  exact (padicPi_norm_add_le_max _ _).trans (max_le (h1.trans hr) hz₂)

theorem padic_perturbation_measurePreserving
    (p d r : ℕ) [Fact p.Prime] (hd : 1 ≤ d)
    (g : (Fin d → PadicInt p) → (Fin d → PadicInt p))
    (hg0 : g 0 = 0)
    (hglip : ∀ h₁ ∈ Set.range (fun x : Fin d → PadicInt p => (p : PadicInt p) ^ r • x),
      ∀ h₂ ∈ Set.range (fun x : Fin d → PadicInt p => (p : PadicInt p) ^ r • x),
      ‖g h₁ - g h₂‖ ≤ (p : ℝ)⁻¹ * ‖h₁ - h₂‖) :
    Set.BijOn (fun h => h + g h)
      (Set.range (fun x : Fin d → PadicInt p => (p : PadicInt p) ^ r • x))
      (Set.range (fun x : Fin d → PadicInt p => (p : PadicInt p) ^ r • x)) ∧
    (∀ h₁ ∈ Set.range (fun x : Fin d → PadicInt p => (p : PadicInt p) ^ r • x),
      ∀ h₂ ∈ Set.range (fun x : Fin d → PadicInt p => (p : PadicInt p) ^ r • x),
      ‖(h₁ + g h₁) - (h₂ + g h₂)‖ = ‖h₁ - h₂‖) ∧
    (∀ E ⊆ Set.range (fun x : Fin d → PadicInt p => (p : PadicInt p) ^ r • x),
      MeasurableSet E →
      padicMeasPi p d ((fun h => h + g h) '' E) = padicMeasPi p d E) := by
  let B : Set (Fin d → PadicInt p) :=
    Set.range (fun x : Fin d → PadicInt p => (p : PadicInt p) ^ r • x)
  let f : (Fin d → PadicInt p) → (Fin d → PadicInt p) := fun h => h + g h
  have hB_eq : B = Metric.closedBall 0 (((p : ℝ) ^ r)⁻¹) :=
    padicPi_range_eq_closedBall p d r
  have h0B : (0 : Fin d → PadicInt p) ∈ B := ⟨0, by simp⟩
  have hp_gt : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := by
    nlinarith [mul_inv_cancel₀ hp_pos.ne']
  -- Step 1: f is an isometry on B
  have hiso : ∀ h₁ ∈ B, ∀ h₂ ∈ B, ‖f h₁ - f h₂‖ = ‖h₁ - h₂‖ := by
    intro h₁ hh₁ h₂ hh₂
    by_cases heq : h₁ = h₂
    · subst heq; simp
    · have hpos : 0 < ‖h₁ - h₂‖ := norm_pos_iff.2 (sub_ne_zero.2 heq)
      have hlt : ‖g h₁ - g h₂‖ < ‖h₁ - h₂‖ := by
        calc ‖g h₁ - g h₂‖ ≤ (p : ℝ)⁻¹ * ‖h₁ - h₂‖ := hglip h₁ hh₁ h₂ hh₂
          _ < 1 * ‖h₁ - h₂‖ := mul_lt_mul_of_pos_right hpinv_lt hpos
          _ = ‖h₁ - h₂‖ := one_mul _
      have hrew : f h₁ - f h₂ = (h₁ - h₂) + (g h₁ - g h₂) := by
        dsimp only [f]; abel
      rw [hrew]
      exact padicPi_norm_add_eq_left _ _ hlt
  -- Step 2: f maps B into B and is injective on B
  have hmaps : Set.MapsTo f B B := by
    intro h hh
    have hf0 : f 0 = 0 := by simp [f, hg0]
    have hnorm : ‖f h‖ = ‖h‖ := by
      simpa [hf0] using hiso h hh 0 h0B
    rw [hB_eq, Metric.mem_closedBall, dist_zero_right] at hh ⊢
    rw [hnorm]
    exact hh
  have hinj : Set.InjOn f B := by
    intro h₁ hh₁ h₂ hh₂ heq
    have h0 : ‖h₁ - h₂‖ = 0 := by
      rw [← hiso h₁ hh₁ h₂ hh₂, heq, sub_self, norm_zero]
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  -- Step 3: f is surjective onto B via Banach fixed-point theorem
  have hsurj : Set.SurjOn f B B := by
    intro y hy
    have hT_mem : ∀ h ∈ B, y - g h ∈ B := by
      intro h hh
      have hgh : ‖g h‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
        have h1 := hglip h hh 0 h0B
        rw [hg0, sub_zero, sub_zero] at h1
        have hh' : ‖h‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
          simpa [hB_eq, Metric.mem_closedBall, dist_zero_right] using hh
        calc ‖g h‖ ≤ (p : ℝ)⁻¹ * ‖h‖ := h1
          _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hpinv_lt.le (norm_nonneg h)
          _ = ‖h‖ := one_mul _
          _ ≤ ((p : ℝ) ^ r)⁻¹ := hh'
      have hy' : ‖y‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
        simpa [hB_eq, Metric.mem_closedBall, dist_zero_right] using hy
      rw [hB_eq, Metric.mem_closedBall, dist_zero_right, sub_eq_add_neg]
      exact (padicPi_norm_add_le_max y (-g h)).trans (by rw [norm_neg]; exact max_le hy' hgh)
    let T : B → B := fun h => ⟨y - g h.1, hT_mem h.1 h.2⟩
    let K : NNReal := ⟨(p : ℝ)⁻¹, by positivity⟩
    have hK : K < 1 := NNReal.coe_lt_coe.1 hpinv_lt
    have hT_lip : LipschitzWith K T := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro h₁ h₂
      change dist (y - g h₁.1) (y - g h₂.1) ≤ (p : ℝ)⁻¹ * dist h₁.1 h₂.1
      rw [dist_eq_norm, dist_eq_norm]
      have hrew : (y - g h₁.1) - (y - g h₂.1) = -(g h₁.1 - g h₂.1) := by abel
      rw [hrew, norm_neg]
      exact hglip h₁.1 h₁.2 h₂.1 h₂.2
    have hcontract : ContractingWith K T := ⟨hK, hT_lip⟩
    have : CompleteSpace B := by
      have hclosed : IsClosed B := by
        rw [hB_eq]
        exact Metric.isClosed_closedBall
      exact hclosed.completeSpace_coe
    obtain ⟨hfix, hhfix, -⟩ := hcontract.exists_fixedPoint ⟨0, h0B⟩ (edist_ne_top _ _)
    refine ⟨hfix.1, hfix.2, ?_⟩
    have hval : y - g hfix.1 = hfix.1 := congrArg Subtype.val hhfix
    exact (sub_eq_iff_eq_add.1 hval).symm
  -- Step 4: Extend f by the identity outside B to a global surjective isometry Φ
  refine ⟨⟨hmaps, hinj, hsurj⟩, hiso, ?_⟩
  classical
  let F : (Fin d → PadicInt p) → (Fin d → PadicInt p) := fun x => if x ∈ B then f x else x
  have hF_iso : Isometry F := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · simp only [F, if_pos hx, if_pos hy]
      exact hiso x hx y hy
    · simp only [F, if_pos hx, if_neg hy]
      have hx_le : ‖x‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
        simpa [hB_eq, Metric.mem_closedBall, dist_zero_right] using hx
      have hfx_le : ‖f x‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
        simpa [hB_eq, Metric.mem_closedBall, dist_zero_right] using hmaps hx
      have hy_gt : ((p : ℝ) ^ r)⁻¹ < ‖y‖ := by
        simpa [hB_eq, Metric.mem_closedBall, dist_zero_right] using hy
      have h1 : ‖f x - y‖ = ‖y‖ := by
        have hrew : f x - y = (-y) + f x := by abel
        rw [hrew, padicPi_norm_add_eq_left (-y) (f x) (by rw [norm_neg]; linarith), norm_neg]
      have h2 : ‖x - y‖ = ‖y‖ := by
        have hrew : x - y = (-y) + x := by abel
        rw [hrew, padicPi_norm_add_eq_left (-y) x (by rw [norm_neg]; linarith), norm_neg]
      rw [h1, h2]
    · simp only [F, if_neg hx, if_pos hy]
      have hy_le : ‖y‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
        simpa [hB_eq, Metric.mem_closedBall, dist_zero_right] using hy
      have hfy_le : ‖f y‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
        simpa [hB_eq, Metric.mem_closedBall, dist_zero_right] using hmaps hy
      have hx_gt : ((p : ℝ) ^ r)⁻¹ < ‖x‖ := by
        simpa [hB_eq, Metric.mem_closedBall, dist_zero_right] using hx
      have h1 : ‖x - f y‖ = ‖x‖ := by
        rw [sub_eq_add_neg, padicPi_norm_add_eq_left x (-f y) (by rw [norm_neg]; linarith)]
      have h2 : ‖x - y‖ = ‖x‖ := by
        rw [sub_eq_add_neg, padicPi_norm_add_eq_left x (-y) (by rw [norm_neg]; linarith)]
      rw [h1, h2]
    · simp only [F, if_neg hx, if_neg hy]
  have hF_surj : Function.Surjective F := by
    intro y
    by_cases hy : y ∈ B
    · obtain ⟨x, hx, rfl⟩ := hsurj hy
      exact ⟨x, if_pos hx⟩
    · exact ⟨y, if_neg hy⟩
  let Φ : (Fin d → PadicInt p) ≃ᵢ (Fin d → PadicInt p) :=
    ⟨Equiv.ofBijective F ⟨hF_iso.injective, hF_surj⟩, hF_iso⟩
  -- Step 5: Show Φ preserves padicMeasPi using the π-system of closed p-adic balls
  let μ := padicMeasPi p d
  let C : Set (Set (Fin d → PadicInt p)) :=
    {s | ∃ (a : Fin d → PadicInt p) (N : ℕ), s = Metric.closedBall a (((p : ℝ) ^ N)⁻¹)}
  have hC_pi : IsPiSystem C := by
    rintro s₁ ⟨a₁, N₁, rfl⟩ s₂ ⟨a₂, N₂, rfl⟩ ⟨z, hz₁, hz₂⟩
    rcases le_total (((p : ℝ) ^ N₁)⁻¹) (((p : ℝ) ^ N₂)⁻¹) with hle | hle
    · rw [Set.inter_eq_left.2 (padicPi_closedBall_subset_of_mem hle hz₁ hz₂)]
      exact ⟨a₁, N₁, rfl⟩
    · rw [Set.inter_eq_right.2 (padicPi_closedBall_subset_of_mem hle hz₂ hz₁)]
      exact ⟨a₂, N₂, rfl⟩
  have hC_gen : (inferInstance : MeasurableSpace (Fin d → PadicInt p)) =
      MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := Fin d → PadicInt p)]
      refine MeasurableSpace.generateFrom_le fun U (hU : IsOpen U) => ?_
      obtain ⟨D, hD_count, hD_dense⟩ :=
        TopologicalSpace.exists_countable_dense (Fin d → PadicInt p)
      have hU_eq : U = ⋃ q ∈ D, ⋃ (N : ℕ)
          (_ : Metric.closedBall q (((p : ℝ) ^ N)⁻¹) ⊆ U),
          Metric.closedBall q (((p : ℝ) ^ N)⁻¹) := by
        ext x
        simp only [Set.mem_iUnion, exists_prop]
        constructor
        · intro hx
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
          obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hpinv_lt
          have hN' : ((p : ℝ) ^ N)⁻¹ < ε := by simpa [inv_pow] using hN
          have hcb_sub : Metric.closedBall x (((p : ℝ) ^ N)⁻¹) ⊆ U :=
            (Metric.closedBall_subset_ball hN').trans hball
          have hcb_open : IsOpen (Metric.closedBall x (((p : ℝ) ^ N)⁻¹)) := by
            rw [← padicPi_range_coset_eq_closedBall]
            exact ((padicMeas_linear_image p d hd).1.1 x N).2.1
          have hcb_ne : (Metric.closedBall x (((p : ℝ) ^ N)⁻¹)).Nonempty :=
            ⟨x, Metric.mem_closedBall_self (by positivity)⟩
          obtain ⟨q, hq_cb, hq_D⟩ := hD_dense.inter_open_nonempty _ hcb_open hcb_ne
          have hcb_eq : Metric.closedBall q (((p : ℝ) ^ N)⁻¹) =
              Metric.closedBall x (((p : ℝ) ^ N)⁻¹) := by
            apply Set.Subset.antisymm
            · exact padicPi_closedBall_subset_of_mem le_rfl
                (Metric.mem_closedBall_self (by positivity)) hq_cb
            · exact padicPi_closedBall_subset_of_mem le_rfl
                hq_cb (Metric.mem_closedBall_self (by positivity))
          refine ⟨q, hq_D, N, ?_, ?_⟩
          · rw [hcb_eq]; exact hcb_sub
          · rw [hcb_eq]; exact Metric.mem_closedBall_self (by positivity)
        · rintro ⟨q, -, N, hsub, hx⟩
          exact hsub hx
      rw [hU_eq]
      refine MeasurableSet.biUnion hD_count fun q _ => ?_
      refine MeasurableSet.iUnion fun N => ?_
      refine MeasurableSet.iUnion fun _ => ?_
      exact MeasurableSpace.measurableSet_generateFrom ⟨q, N, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨a, N, rfl⟩
      exact measurableSet_closedBall
  have hmap_eq : μ.map Φ = μ := by
    symm
    refine MeasureTheory.ext_of_generate_finite C hC_gen hC_pi ?_ ?_
    · rintro s ⟨a, N, rfl⟩
      rw [MeasureTheory.Measure.map_apply Φ.continuous.measurable measurableSet_closedBall]
      have hpre : Φ ⁻¹' Metric.closedBall a (((p : ℝ) ^ N)⁻¹) =
          Metric.closedBall (Φ.symm a) (((p : ℝ) ^ N)⁻¹) := by
        ext x
        simp only [Set.mem_preimage, Metric.mem_closedBall]
        rw [← Φ.dist_eq x (Φ.symm a), Φ.apply_symm_apply]
      rw [hpre, ← padicPi_range_coset_eq_closedBall, ← padicPi_range_coset_eq_closedBall]
      dsimp only [μ]
      rw [((padicMeas_linear_image p d hd).1.1 a N).2.2,
          ((padicMeas_linear_image p d hd).1.1 (Φ.symm a) N).2.2]
    · rw [MeasureTheory.Measure.map_apply Φ.continuous.measurable MeasurableSet.univ,
          Set.preimage_univ]
  -- Step 6: Conclude for every measurable E ⊆ B
  intro E hEB hE
  have himg_eq : f '' E = Φ '' E := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by change F x = f x; exact if_pos (show x ∈ B from hEB hx)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by change f x = F x; exact (if_pos (show x ∈ B from hEB hx)).symm⟩
  have himg_pre : Φ '' E = Φ.symm ⁻¹' E := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩
  have himg_meas : MeasurableSet (Φ '' E) := by
    rw [himg_pre]
    exact hE.preimage Φ.symm.continuous.measurable
  change μ (f '' E) = μ E
  calc μ (f '' E) = μ (Φ '' E) := by rw [himg_eq]
    _ = (μ.map Φ) (Φ '' E) := by rw [hmap_eq]
    _ = μ (Φ ⁻¹' (Φ '' E)) :=
      MeasureTheory.Measure.map_apply Φ.continuous.measurable himg_meas
    _ = μ E := by rw [Set.preimage_image_eq E Φ.injective]

end Cl3DhN2Lattice
end
