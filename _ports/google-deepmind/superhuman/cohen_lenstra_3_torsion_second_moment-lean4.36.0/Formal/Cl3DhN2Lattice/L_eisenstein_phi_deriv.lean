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
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.L_psi_props

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem eisenstein_phi_H_bounds
    (Φ : ℝ × ℝ → ℝ)
    (hΦ : ∀ w α : ℝ,
      Φ (w, α) = if w = 0 ∧ α = 0 then 0 else psi ((w ^ 2 + α ^ 2)⁻¹))
    (H : ℝ → ℝ)
    (hH : ∀ α : ℝ,
      H α = MeasureTheory.integral MeasureTheory.volume (fun w : ℝ => Φ (w, α))) :
    (ContDiff ℝ (⊤ : ENat) Φ ∧
      (∀ w α : ℝ, ¬ ((1 / 2 : ℝ) ≤ w ^ 2 + α ^ 2 ∧ w ^ 2 + α ^ 2 ≤ 2) → Φ (w, α) = 0) ∧
      (∀ w α : ℝ, Real.sqrt 2 ≤ |w| ∨ Real.sqrt 2 ≤ |α| → Φ (w, α) = 0)) ∧
    (∃ K₁ : ℝ, 0 < K₁ ∧
      ∀ w α : ℝ, |iteratedDeriv 3 (fun w' : ℝ => Φ (w', α)) w| ≤ K₁) ∧
    (ContDiff ℝ 1 H ∧
      (∀ α : ℝ, 0 ≤ H α) ∧
      (∀ α : ℝ, Real.sqrt 2 ≤ |α| → H α = 0) ∧
      ENNReal.ofReal (H 0) +
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume
            (Set.Icc (0 : ℝ) (Real.sqrt 2)))
          (fun α : ℝ => ENNReal.ofReal |deriv H α|) < ⊤) := by
  set_option maxHeartbeats 0 in
  exact by
    have hpsi_smooth : ContDiff ℝ (⊤ : ENat) psi := psi_integral_eq.1.1
    have hpsi_nonneg : ∀ u : ℝ, 0 ≤ psi u := psi_integral_eq.1.2
    have hpsi_tsupp : tsupport psi ⊆ Set.Icc (3 / 4 : ℝ) (7 / 4) := psi_integral_eq.2.1.1
    have hpsi_eq_zero : ∀ u : ℝ, ¬ ((3 / 4 : ℝ) ≤ u ∧ u ≤ 7 / 4) → psi u = 0 := by
      intro u hu
      by_contra hne
      exact hu (hpsi_tsupp (subset_tsupport psi hne))
    have hpsi_zero : psi 0 = 0 := hpsi_eq_zero 0 (by norm_num)
    have hΦ_eq : ∀ p : ℝ × ℝ, Φ p = psi ((p.1 ^ 2 + p.2 ^ 2)⁻¹) := by
      intro p
      rw [hΦ p.1 p.2]
      split_ifs with h
      · rcases h with ⟨h1, h2⟩
        simp [h1, h2, hpsi_zero]
      · rfl
    have hΦ_nonneg : ∀ w α : ℝ, 0 ≤ Φ (w, α) := by
      intro w α
      rw [hΦ_eq (w, α)]
      exact hpsi_nonneg _
    have hΦ_supp_tight :
        ∀ w α : ℝ, ¬ ((4 / 7 : ℝ) ≤ w ^ 2 + α ^ 2 ∧ w ^ 2 + α ^ 2 ≤ 4 / 3) → Φ (w, α) = 0 := by
      intro w α hnot
      rw [hΦ_eq (w, α)]
      apply hpsi_eq_zero
      rintro ⟨hlo, hhi⟩
      apply hnot
      have hpos : 0 < w ^ 2 + α ^ 2 := by
        by_contra hle
        have hle' : w ^ 2 + α ^ 2 ≤ 0 := le_of_not_gt hle
        have hzero : w ^ 2 + α ^ 2 = 0 := le_antisymm hle' (by positivity)
        rw [hzero, inv_zero] at hlo
        linarith
      have hmul : (w ^ 2 + α ^ 2)⁻¹ * (w ^ 2 + α ^ 2) = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
      constructor <;> nlinarith
    have hΦ_supp :
        ∀ w α : ℝ, ¬ ((1 / 2 : ℝ) ≤ w ^ 2 + α ^ 2 ∧ w ^ 2 + α ^ 2 ≤ 2) → Φ (w, α) = 0 := by
      intro w α hnot
      apply hΦ_supp_tight w α
      rintro ⟨h1, h2⟩
      apply hnot
      constructor <;> linarith
    have h_gt_four_thirds :
        ∀ w α : ℝ, Real.sqrt 2 ≤ |w| ∨ Real.sqrt 2 ≤ |α| → 4 / 3 < w ^ 2 + α ^ 2 := by
      intro w α hor
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      rcases hor with hw | hα
      · have hw2 : 2 ≤ w ^ 2 := by nlinarith [sq_abs w]
        nlinarith [sq_nonneg α]
      · have hα2 : 2 ≤ α ^ 2 := by nlinarith [sq_abs α]
        nlinarith [sq_nonneg w]
    have hΦ_supp_box :
        ∀ w α : ℝ, Real.sqrt 2 ≤ |w| ∨ Real.sqrt 2 ≤ |α| → Φ (w, α) = 0 := by
      intro w α hor
      have hgt := h_gt_four_thirds w α hor
      exact hΦ_supp_tight w α (fun h => by linarith [h.2])
    have hΦ_smooth : ContDiff ℝ (⊤ : ENat) Φ := by
      rw [contDiff_iff_contDiffAt]
      intro p
      by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 4 / 7
      · have h_open : IsOpen {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 4 / 7} :=
          isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
        have h_ev : Φ =ᶠ[nhds p] (fun _ => (0 : ℝ)) := by
          filter_upwards [h_open.mem_nhds hp] with q hq
          exact hΦ_supp_tight q.1 q.2
            (fun h => by linarith [h.1, show q.1 ^ 2 + q.2 ^ 2 < 4 / 7 from hq])
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h_ev
      · have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by linarith
        have hg : ContDiffAt ℝ (⊤ : ENat) (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) p :=
          ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt
        have hinv : ContDiffAt ℝ (⊤ : ENat) (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2)⁻¹) p :=
          hg.inv (ne_of_gt hpos)
        have hcomp : ContDiffAt ℝ (⊤ : ENat) (fun q : ℝ × ℝ => psi ((q.1 ^ 2 + q.2 ^ 2)⁻¹)) p :=
          hpsi_smooth.contDiffAt.comp p hinv
        exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall hΦ_eq)
    have hU_open : IsOpen {q : ℝ × ℝ | 4 / 3 < q.1 ^ 2 + q.2 ^ 2} :=
      isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    have h_dir_smooth :
        ∀ (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ), ContDiff ℝ (⊤ : ENat) f →
          ContDiff ℝ (⊤ : ENat) (fun p => (fderiv ℝ f p) v) := by
      intro f v hf
      have hmn : ((⊤ : ENat) : WithTop ℕ∞) + 1 ≤ ((⊤ : ENat) : WithTop ℕ∞) := by
        rw [← WithTop.coe_one, ← WithTop.coe_add]
        simp
      exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right hmn)
    have h_dir_zero_U :
        ∀ (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ),
          (∀ q : ℝ × ℝ, 4 / 3 < q.1 ^ 2 + q.2 ^ 2 → f q = 0) →
          (∀ q : ℝ × ℝ, 4 / 3 < q.1 ^ 2 + q.2 ^ 2 → (fderiv ℝ f q) v = 0) := by
      intro f v hf q hq
      have h_ev : f =ᶠ[nhds q] (fun _ => (0 : ℝ)) := by
        filter_upwards [hU_open.mem_nhds hq] with r hr
        exact hf r hr
      rw [h_ev.fderiv_eq]
      simp
    have h_slice_w :
        ∀ (f : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ENat) f →
          ∀ w α : ℝ, HasDerivAt (fun w' : ℝ => f (w', α)) ((fderiv ℝ f (w, α)) (1, 0)) w := by
      intro f hf w α
      have hdf : DifferentiableAt ℝ f (w, α) := (hf.differentiable (by simp)) (w, α)
      have hγ : HasDerivAt (fun w' : ℝ => (w', α)) (1, 0) w := by
        have h1 : HasDerivAt (fun w' : ℝ => (w', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) w :=
          (ContinuousLinearMap.inl ℝ ℝ ℝ).hasDerivAt
        have h2 : HasDerivAt (fun _ : ℝ => ((0 : ℝ), α)) ((0 : ℝ), (0 : ℝ)) w :=
          hasDerivAt_const w ((0 : ℝ), α)
        have h3 : HasDerivAt (fun w' : ℝ => (w', (0 : ℝ)) + ((0 : ℝ), α))
            (((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ))) w := h1.add h2
        have hfn : (fun w' : ℝ => (w', (0 : ℝ)) + ((0 : ℝ), α)) = (fun w' : ℝ => (w', α)) := by
          funext w'
          exact Prod.ext (add_zero w') (zero_add α)
        have hpt : ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ)) = (1, 0) :=
          Prod.ext (add_zero 1) (add_zero 0)
        rwa [hfn, hpt] at h3
      exact hdf.hasFDerivAt.comp_hasDerivAt w hγ
    have h_slice_α :
        ∀ (f : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ENat) f →
          ∀ w α : ℝ, HasDerivAt (fun α' : ℝ => f (w, α')) ((fderiv ℝ f (w, α)) (0, 1)) α := by
      intro f hf w α
      have hdf : DifferentiableAt ℝ f (w, α) := (hf.differentiable (by simp)) (w, α)
      have hγ : HasDerivAt (fun α' : ℝ => (w, α')) (0, 1) α := by
        have h1 : HasDerivAt (fun α' : ℝ => ((0 : ℝ), α')) ((0 : ℝ), (1 : ℝ)) α :=
          (ContinuousLinearMap.inr ℝ ℝ ℝ).hasDerivAt
        have h2 : HasDerivAt (fun _ : ℝ => (w, (0 : ℝ))) ((0 : ℝ), (0 : ℝ)) α :=
          hasDerivAt_const α (w, (0 : ℝ))
        have h3 : HasDerivAt (fun α' : ℝ => ((0 : ℝ), α') + (w, (0 : ℝ)))
            (((0 : ℝ), (1 : ℝ)) + ((0 : ℝ), (0 : ℝ))) α := h1.add h2
        have hfn : (fun α' : ℝ => ((0 : ℝ), α') + (w, (0 : ℝ))) = (fun α' : ℝ => (w, α')) := by
          funext α'
          exact Prod.ext (zero_add w) (add_zero α')
        have hpt : ((0 : ℝ), (1 : ℝ)) + ((0 : ℝ), (0 : ℝ)) = (0, 1) :=
          Prod.ext (add_zero 0) (add_zero 1)
        rwa [hfn, hpt] at h3
      exact hdf.hasFDerivAt.comp_hasDerivAt α hγ
    have h_unif_bound :
        ∀ g : ℝ × ℝ → ℝ, Continuous g →
          (∀ q : ℝ × ℝ, 4 / 3 < q.1 ^ 2 + q.2 ^ 2 → g q = 0) →
          ∃ K : ℝ, 0 < K ∧ ∀ w α : ℝ, |g (w, α)| ≤ K := by
      intro g hg_cont hg_zero
      let box : Set (ℝ × ℝ) :=
        Set.Icc (-Real.sqrt 2) (Real.sqrt 2) ×ˢ Set.Icc (-Real.sqrt 2) (Real.sqrt 2)
      have hbox_compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
      obtain ⟨M, hM⟩ := (hbox_compact.image (continuous_abs.comp hg_cont)).bddAbove
      refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun w α => ?_⟩
      by_cases hmem : (w, α) ∈ box
      · exact le_trans (hM ⟨(w, α), hmem, rfl⟩) (le_max_left M 1)
      · have hor : Real.sqrt 2 ≤ |w| ∨ Real.sqrt 2 ≤ |α| := by
          simp only [box, Set.mem_prod, Set.mem_Icc, ← abs_le, not_and_or, not_le] at hmem
          rcases hmem with hw | hα
          · exact Or.inl (le_of_lt hw)
          · exact Or.inr (le_of_lt hα)
        rw [hg_zero (w, α) (h_gt_four_thirds w α hor), abs_zero]
        exact le_of_lt (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
    have hΦ_zero_U : ∀ q : ℝ × ℝ, 4 / 3 < q.1 ^ 2 + q.2 ^ 2 → Φ q = 0 :=
      fun q hq => hΦ_supp_tight q.1 q.2 (fun h => by linarith [h.2])
    let Φ₁ : ℝ × ℝ → ℝ := fun p => (fderiv ℝ Φ p) (1, 0)
    have hΦ₁_smooth : ContDiff ℝ (⊤ : ENat) Φ₁ := h_dir_smooth Φ (1, 0) hΦ_smooth
    have hΦ₁_zero_U : ∀ q : ℝ × ℝ, 4 / 3 < q.1 ^ 2 + q.2 ^ 2 → Φ₁ q = 0 :=
      h_dir_zero_U Φ (1, 0) hΦ_zero_U
    let Φ₂ : ℝ × ℝ → ℝ := fun p => (fderiv ℝ Φ₁ p) (1, 0)
    have hΦ₂_smooth : ContDiff ℝ (⊤ : ENat) Φ₂ := h_dir_smooth Φ₁ (1, 0) hΦ₁_smooth
    have hΦ₂_zero_U : ∀ q : ℝ × ℝ, 4 / 3 < q.1 ^ 2 + q.2 ^ 2 → Φ₂ q = 0 :=
      h_dir_zero_U Φ₁ (1, 0) hΦ₁_zero_U
    let Φ₃ : ℝ × ℝ → ℝ := fun p => (fderiv ℝ Φ₂ p) (1, 0)
    have hΦ₃_smooth : ContDiff ℝ (⊤ : ENat) Φ₃ := h_dir_smooth Φ₂ (1, 0) hΦ₂_smooth
    have hΦ₃_zero_U : ∀ q : ℝ × ℝ, 4 / 3 < q.1 ^ 2 + q.2 ^ 2 → Φ₃ q = 0 :=
      h_dir_zero_U Φ₂ (1, 0) hΦ₂_zero_U
    have h_iter3 : ∀ w α : ℝ, iteratedDeriv 3 (fun w' : ℝ => Φ (w', α)) w = Φ₃ (w, α) := by
      intro w α
      have hd1 : deriv (fun w' : ℝ => Φ (w', α)) = fun w' : ℝ => Φ₁ (w', α) :=
        funext fun w' => (h_slice_w Φ hΦ_smooth w' α).deriv
      have hd2 : deriv (fun w' : ℝ => Φ₁ (w', α)) = fun w' : ℝ => Φ₂ (w', α) :=
        funext fun w' => (h_slice_w Φ₁ hΦ₁_smooth w' α).deriv
      have hd3 : deriv (fun w' : ℝ => Φ₂ (w', α)) = fun w' : ℝ => Φ₃ (w', α) :=
        funext fun w' => (h_slice_w Φ₂ hΦ₂_smooth w' α).deriv
      have hfun : iteratedDeriv 3 (fun w' : ℝ => Φ (w', α)) = fun w' : ℝ => Φ₃ (w', α) := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
            show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
            show (1 : ℕ) = 0 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero]
        simp only [hd1, hd2, hd3]
      exact congr_fun hfun w
    obtain ⟨K₁, hK₁_pos, hK₁_bound⟩ := h_unif_bound Φ₃ hΦ₃_smooth.continuous hΦ₃_zero_U
    let Ψ : ℝ × ℝ → ℝ := fun p => (fderiv ℝ Φ p) (0, 1)
    have hΨ_smooth : ContDiff ℝ (⊤ : ENat) Ψ := h_dir_smooth Φ (0, 1) hΦ_smooth
    have hΨ_zero_U : ∀ q : ℝ × ℝ, 4 / 3 < q.1 ^ 2 + q.2 ^ 2 → Ψ q = 0 :=
      h_dir_zero_U Φ (0, 1) hΦ_zero_U
    obtain ⟨K₂, hK₂_pos, hK₂_bound⟩ := h_unif_bound Ψ hΨ_smooth.continuous hΨ_zero_U
    let bound : ℝ → ℝ := (Set.Icc (-Real.sqrt 2) (Real.sqrt 2)).indicator (fun _ => K₂)
    have hbound_int : MeasureTheory.Integrable bound MeasureTheory.volume :=
      (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
    have hΨ_le_bound : ∀ w α : ℝ, ‖Ψ (w, α)‖ ≤ bound w := by
      intro w α
      rw [Real.norm_eq_abs]
      by_cases hw : w ∈ Set.Icc (-Real.sqrt 2) (Real.sqrt 2)
      · simp only [bound, Set.indicator_apply, if_pos hw]
        exact hK₂_bound w α
      · simp only [bound, Set.indicator_apply, if_neg hw]
        have hw_abs : Real.sqrt 2 ≤ |w| := by
          rw [Set.mem_Icc, ← abs_le, not_le] at hw
          exact le_of_lt hw
        rw [hΨ_zero_U (w, α) (h_gt_four_thirds w α (Or.inl hw_abs)), abs_zero]
    have hΦ_slice_int :
        ∀ α : ℝ, MeasureTheory.Integrable (fun w : ℝ => Φ (w, α)) MeasureTheory.volume := by
      intro α
      have hcont : Continuous (fun w : ℝ => Φ (w, α)) :=
        hΦ_smooth.continuous.comp (continuous_id.prodMk continuous_const)
      have hsupp : HasCompactSupport (fun w : ℝ => Φ (w, α)) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (K := Set.Icc (-Real.sqrt 2) (Real.sqrt 2)) isCompact_Icc ?_
        intro w hw
        rw [Function.mem_support] at hw
        rw [Set.mem_Icc, ← abs_le]
        by_contra hnot
        exact hw (hΦ_supp_box w α (Or.inl (le_of_not_ge hnot)))
      exact hcont.integrable_of_hasCompactSupport hsupp
    let H' : ℝ → ℝ := fun α => MeasureTheory.integral MeasureTheory.volume (fun w : ℝ => Ψ (w, α))
    have hH_deriv : ∀ α₀ : ℝ, HasDerivAt H (H' α₀) α₀ := by
      intro α₀
      have h_eq : H = fun α => MeasureTheory.integral MeasureTheory.volume (fun w : ℝ => Φ (w, α)) :=
        funext hH
      rw [h_eq]
      have h_dom :
          MeasureTheory.Integrable (fun w : ℝ => Ψ (w, α₀)) MeasureTheory.volume ∧
            HasDerivAt
              (fun α : ℝ => MeasureTheory.integral MeasureTheory.volume (fun w : ℝ => Φ (w, α)))
              (MeasureTheory.integral MeasureTheory.volume (fun w : ℝ => Ψ (w, α₀))) α₀ :=
        hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := MeasureTheory.volume) (s := Set.univ) (x₀ := α₀)
          (F := fun (x : ℝ) (w : ℝ) => Φ (w, x))
          (F' := fun (x : ℝ) (w : ℝ) => Ψ (w, x))
          (bound := bound)
          Filter.univ_mem
          (Filter.Eventually.of_forall fun α =>
            (show Continuous (fun w : ℝ => Φ (w, α)) from
              hΦ_smooth.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
          (hΦ_slice_int α₀)
          (show Continuous (fun w : ℝ => Ψ (w, α₀)) from
            hΨ_smooth.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun w α _ => hΨ_le_bound w α)
          hbound_int
          (Filter.Eventually.of_forall fun w α _ => h_slice_α Φ hΦ_smooth w α)
      exact h_dom.2
    have hH'_cont : Continuous H' := by
      exact MeasureTheory.continuous_of_dominated (μ := MeasureTheory.volume) (bound := bound)
        (F := fun (x : ℝ) (a : ℝ) => Ψ (a, x))
        (fun α =>
          (show Continuous (fun w : ℝ => Ψ (w, α)) from
            hΨ_smooth.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        (fun α => Filter.Eventually.of_forall fun w => hΨ_le_bound w α)
        hbound_int
        (Filter.Eventually.of_forall fun w =>
          hΨ_smooth.continuous.comp (continuous_const.prodMk continuous_id))
    have hH_diff : Differentiable ℝ H := fun α => (hH_deriv α).differentiableAt
    have hderiv_H_eq : deriv H = H' := funext fun α => (hH_deriv α).deriv
    have hH_c1 : ContDiff ℝ 1 H := by
      rw [contDiff_one_iff_deriv]
      exact ⟨hH_diff, hderiv_H_eq.symm ▸ hH'_cont⟩
    have hH_nonneg : ∀ α : ℝ, 0 ≤ H α := by
      intro α
      rw [hH α]
      exact MeasureTheory.integral_nonneg (fun w => hΦ_nonneg w α)
    have hH_zero : ∀ α : ℝ, Real.sqrt 2 ≤ |α| → H α = 0 := by
      intro α hα
      rw [hH α]
      have h0 : (fun w : ℝ => Φ (w, α)) = fun _ => (0 : ℝ) :=
        funext fun w => hΦ_supp_box w α (Or.inr hα)
      rw [h0, MeasureTheory.integral_zero]
    have hH_var_lt_top :
        ENNReal.ofReal (H 0) +
          MeasureTheory.lintegral
            (MeasureTheory.Measure.restrict MeasureTheory.volume
              (Set.Icc (0 : ℝ) (Real.sqrt 2)))
            (fun α : ℝ => ENNReal.ofReal |deriv H α|) < ⊤ := by
      let B : ℝ := MeasureTheory.integral MeasureTheory.volume bound
      have hB_nonneg : 0 ≤ B :=
        MeasureTheory.integral_nonneg fun w =>
          show (0 : ℝ) ≤ bound w from le_trans (norm_nonneg (Ψ (w, 0))) (hΨ_le_bound w 0)
      have hderiv_le_B : ∀ α : ℝ, |deriv H α| ≤ B := by
        intro α
        rw [hderiv_H_eq]
        have hΨ_int : MeasureTheory.Integrable (fun w : ℝ => Ψ (w, α)) MeasureTheory.volume :=
          hbound_int.mono'
            (show Continuous (fun w : ℝ => Ψ (w, α)) from
              hΨ_smooth.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun w => hΨ_le_bound w α)
        calc |H' α|
            = ‖MeasureTheory.integral MeasureTheory.volume (fun w : ℝ => Ψ (w, α))‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ MeasureTheory.integral MeasureTheory.volume (fun w : ℝ => ‖Ψ (w, α)‖) :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ MeasureTheory.integral MeasureTheory.volume bound :=
              MeasureTheory.integral_mono hΨ_int.norm hbound_int (fun w => hΨ_le_bound w α)
      let μ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) (Real.sqrt 2))
      have h_lint :
          MeasureTheory.lintegral μ (fun α : ℝ => ENNReal.ofReal |deriv H α|) ≤
            ENNReal.ofReal (B * (Real.sqrt 2 - 0)) := by
        calc MeasureTheory.lintegral μ (fun α : ℝ => ENNReal.ofReal |deriv H α|)
            ≤ MeasureTheory.lintegral μ (fun _ : ℝ => ENNReal.ofReal B) :=
              MeasureTheory.lintegral_mono fun α => ENNReal.ofReal_le_ofReal (hderiv_le_B α)
          _ = ENNReal.ofReal B * μ Set.univ := MeasureTheory.lintegral_const _
          _ = ENNReal.ofReal B * ENNReal.ofReal (Real.sqrt 2 - 0) := by
              rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]
          _ = ENNReal.ofReal (B * (Real.sqrt 2 - 0)) := (ENNReal.ofReal_mul hB_nonneg).symm
      have h_sum_le :
          ENNReal.ofReal (H 0) +
            MeasureTheory.lintegral μ (fun α : ℝ => ENNReal.ofReal |deriv H α|) ≤
            ENNReal.ofReal (H 0 + B * (Real.sqrt 2 - 0)) := by
        calc ENNReal.ofReal (H 0) +
              MeasureTheory.lintegral μ (fun α : ℝ => ENNReal.ofReal |deriv H α|)
            ≤ ENNReal.ofReal (H 0) + ENNReal.ofReal (B * (Real.sqrt 2 - 0)) :=
              add_le_add le_rfl h_lint
          _ = ENNReal.ofReal (H 0 + B * (Real.sqrt 2 - 0)) :=
              (ENNReal.ofReal_add (hH_nonneg 0)
                (mul_nonneg hB_nonneg (sub_nonneg.mpr (Real.sqrt_nonneg 2)))).symm
      exact lt_of_le_of_lt h_sum_le ENNReal.ofReal_lt_top
    refine ⟨⟨hΦ_smooth, hΦ_supp, hΦ_supp_box⟩, ⟨K₁, hK₁_pos, fun w α => ?_⟩,
      ⟨hH_c1, hH_nonneg, hH_zero, hH_var_lt_top⟩⟩
    rw [h_iter3 w α]
    exact hK₁_bound w α

end Cl3DhN2Lattice
end
