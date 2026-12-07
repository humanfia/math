import Submission.Obl.SphereFlow__PIC2__shifted_cone_step.Euler
import Submission.Obl.SphereFlow__PIC2__shifted_cone_step.Bounds

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__PIC2__shifted_cone_step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cutoff_invariant [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) (f : E → E) (e : E) (heV : e ∈ V)
    (L : E →L[ℝ] ℝ) (hf : LocallyLipschitz f)
    (hhom : ∀ (r : ℝ) (x : E), f (r • x) = r ^ 2 • f x)
    {c : ℝ} (hc : 0 < c) :
    ∃ N : ℝ, 1 < N ∧ ∀ (C : Set E), IsClosed C →
      (∀ r : ℝ, 0 < r → ∀ x, r • x ∈ C ↔ x ∈ C) →
      ∀ τ : ℝ, 0 < τ →
      (∀ x ∈ C, ‖x‖ = 1 → ∀ t ∈ Ioc 0 τ, ∀ y ∈ V,
        ‖y - (x + t • f x)‖ ≤ c * t → y ∈ C) →
      ∀ h : ℝ, 0 < h → ∀ F : Set E, F ⊆ V → Invariant f F →
      (∀ x ∈ F, L x ≤ N * h → x + (2 * h) • e ∈ C) →
      Invariant f (F ∩ {x | x + (2 * h) • e ∈ C}) := by
  obtain ⟨M, hM, hlarge⟩ := large_shift_margin f hf hhom e hc
  obtain ⟨N, hN, hcut⟩ := scalar_cutoff L e hM
  refine ⟨N, hN, ?_⟩
  intro C hclosed hC τ hτ he h hh F hFV hF hlow R T hR0 hR t ht
  have hRF : ∀ u ∈ Icc 0 T, R u ∈ F := hF R T hR0.1 hR
  refine ⟨hRF t ht, ?_⟩
  let Z : ℝ → E := fun u => R u + (2 * h) • e
  have hZV : ∀ u ∈ Icc 0 T, Z u ∈ V :=
    fun u hu => V.add_mem (hFV (hRF u hu)) (V.smul_mem _ heV)
  have hZd (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt Z (f (R u)) (Icc 0 T) u := (hR u hu).add_const _
  have hcont : ContinuousOn Z (Icc 0 T) := fun u hu => (hZd u hu).continuousWithinAt
  have hcl : IsClosed ({u | Z u ∈ C} ∩ Icc 0 T) := by
    simpa only [Set.preimage, inter_comm] using hcont.preimage_isClosed_of_isClosed isClosed_Icc hclosed
  have hm : Icc 0 T ⊆ {u | Z u ∈ C} := by
    apply hcl.Icc_subset_of_forall_mem_nhdsWithin hR0.2
    rintro u ⟨hum, hu⟩
    by_cases hlowu : L (R u) < N * h
    · have hright := (derivWithin_Icc_right (hR u ⟨hu.1, hu.2.le⟩) hu).Ioi_of_Ici
      have hlt : ∀ᶠ v in 𝓝[>] u, L (R v) < N * h :=
        (L.continuous.continuousAt.comp_continuousWithinAt
          hright.continuousWithinAt).eventually_lt continuousWithinAt_const hlowu
      filter_upwards [hlt, Ioc_mem_nhdsGT hu.2] with v hv hvi
      exact hlow (R v) (hRF v ⟨hu.1.trans hvi.1.le, hvi.2⟩) hv.le
    · have hhigh : N * h ≤ L (R u) := le_of_not_gt hlowu
      have hnorm : M * h ≤ ‖Z u‖ := hcut h hh (R u) hhigh
      have hn : 0 < ‖Z u‖ := (mul_pos hM hh).trans_le hnorm
      have hmargin : ‖f (R u) - f (Z u)‖ < c * ‖Z u‖ ^ 2 := by
        have hb := hlarge h hh (Z u) hnorm
        simpa only [Z, add_sub_cancel_right] using hb
      exact euler_eventually_mem V f C hhom hC hτ he hu hZV
        (hZd u ⟨hu.1, hu.2.le⟩) hum hn hmargin
  exact hm ht

end Submission.Obl.SphereFlow__PIC2__shifted_cone_step
