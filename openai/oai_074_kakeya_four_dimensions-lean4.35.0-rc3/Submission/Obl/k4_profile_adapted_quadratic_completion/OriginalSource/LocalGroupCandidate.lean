/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/LocalGroupCandidate.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/LocalGroupCandidate.lean.
   Only the concrete helper construction is reused; the refuted o283 theorem is not imported. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalGroupEvents
import Submission.Obl.k4_clean_cover_graph_atlas.CleanCaps

/-! A heavy group in ONE original packet returns the frozen direct candidate. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ContactNormalization
open Submission.Obl.k4_finite_affine_parent_sources
open scoped ENNReal

noncomputable section

section Source

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- Every substantive source hypothesis here is the local heavy-group
branch condition itself. Whole-block fit, original ancestry, native
derivative tests, coefficient format and the FULL original reference are
returned from the literal atlas and original path. -/
theorem direct_candidate_of_local_heavy_group (hNk : 2 ≤ Nk)
    (hν : ∀ w,IsProbabilityMeasure (ν w)) (hB : ∀ w,0 < B w)
    (v : Fin a.n) (b : Fin p.C)
    (hw : p.world (a.original v) = p.world b) (hlev : a.level ≤ p.lev b)
    {Mc : ℕ} (hMc : 3 * Mf + 9 ≤ Mc)
    (d₁ ρ τ ag width : ℝ) (g : ℤ)
    (hgain : Ξ ≤ ag) (hag : ag ≤ 1 / 8)
    (hroom : p.r (p.lev b) + 2 * ag * L ≤ L)
    (hwidth : 0 < width) (hwidth1 : width ≤ 1)
    (hpower : Nk ^ α ≤ Nk ^ (ρ * Ξ * L + τ))
    (hdepth : p.r a.level ≤ p.r (p.lev b) + ag * L)
    (hfit : Nk ^ α * delta Nk (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) + width / 2 ≤
      Nk ^ (ρ * Ξ * L + τ) * delta Nk (p.r (p.lev b) + ag * L))
    (hmass : ENNReal.ofReal
      (Nk ^ (-((d₁ * ag + ρ * Ξ) * L) - τ) / (2 : ℝ) ^ p.T (p.lev b)) *
        ν (p.world b) (p.assigned b) ≤
      ((ν (p.world b)).prod volume) (a.localGroupEvent H v b width g)) :
    DirectCandidate Nk L W ν B Mc d₁ ρ Ξ τ p.r p.T p.C p.lev p.world p.bin p.assigned H := by
  have hNk0 : 0 < Nk := by linarith
  have hNk1 : 1 ≤ Nk := by linarith
  have hmass0 : ((ν (p.world b)).prod volume) (a.localGroupEvent H v b width g) ≠ 0 := by
    apply ne_of_gt
    apply lt_of_lt_of_le ?_ hmass
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by positivity),
      pos_iff_ne_zero.mpr (original_prior_ne_zero hp hNk0 b)⟩
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero hmass0
  have hzsup := ha.localGroupEvent_support hp v b width g hz
  have hbin : ∃ l ∈ a.assigned v,a.interceptCode v width l = g :=
    ⟨z.1,hzsup.2.1.1.2,hzsup.2.1.2⟩
  have hanc := ha.original_ancestor_of_group_mass hp v b (hν _) hw hlev width g hmass0
  have hclock := hp.ancestor_time_subset b a.level hlev
  rw [hanc] at hclock
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hc := hv.2.1
  let A' := a.localGroupLines v b width g
  let R' := residualTest (p.test (a.original v)) (a.potential v) (interceptCenter width g)
  refine ⟨b,ag,hgain,hag,hroom,R',A',residualTest_degree hc.2.2.2.2.1
    hv.2.2.2.2.2.2.1 _,?_,ha.localGroupLines_measurable hp v b width g,
    (fun l hl => hl.1.1),?_,?_⟩
  · exact ha.intercept_residual_coeff_bound hp hNk v hwidth hwidth1 g hbin hMc
  · intro l hl t ht
    have hOld := (hc.2.2.2.2.2.2.2.2.2.1 l hl.1.2).2.2 t (hclock ht)
    refine ⟨?_,?_,?_⟩
    · change |eval (point l t) (residualTest _ _ _)| ≤ _
      rw [eval_residualTest]
      have hown := ha.quadratic_own_fit v l hl.1.2 t (hclock ht)
      rw [eval_residualTest] at hown
      have hmid := interceptCenter_sub_bound hwidth g hl.2
      calc
        _ = |(eval (point l t) (p.test (a.original v)) -
            eval (point l t ∘ Fin.castSucc) (a.potential v) - a.ownIntercept v l) +
          (a.ownIntercept v l - interceptCenter width g)| := by congr 1; ring
        _ ≤ |eval (point l t) (p.test (a.original v)) -
            eval (point l t ∘ Fin.castSucc) (a.potential v) - a.ownIntercept v l| +
          |a.ownIntercept v l - interceptCenter width g| := abs_add_le _ _
        _ ≤ Nk ^ α * delta Nk (p.r a.level + e *
            (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) + width / 2 :=
          add_le_add hown (by simpa only [abs_sub_comm] using hmid)
        _ ≤ _ := hfit
    · change |eval (point l t) (pderiv 3 (residualTest _ _ _))| ≤ _
      rw [residualTest,pderiv_baseCalibratedTest]
      exact hOld.2.2.1.trans (by rw [hw]; exact mul_le_mul_of_nonneg_right hpower (hB _).le)
    · change |eval (point l t) (pderiv 3 (pderiv 3 (residualTest _ _ _)))| ≤ _
      simp only [residualTest,pderiv_baseCalibratedTest]
      have hδ : 0 < delta Nk (p.r (p.lev b) + ag * L) := by
        unfold delta Submission.Obl.k4_quadratic_finite_greedy_cover.δ
        positivity
      have hδle : delta Nk (p.r (p.lev b) + ag * L) ≤ delta Nk (p.r a.level) :=
        Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hNk1 hdepth
      have hδold : 0 < delta Nk (p.r a.level) := hδ.trans_le hδle
      apply hOld.2.2.2.trans
      rw [hw]
      exact div_le_div₀
        (mul_nonneg (Real.rpow_nonneg hNk0.le _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hpower (sq_nonneg _)) hδ hδle
  · apply hmass.trans (measure_mono ?_)
    intro z hz
    obtain ⟨hHz,hAz,htz⟩ := ha.localGroupEvent_support hp v b width g hz
    have hfloor := (hc.2.2.2.2.2.2.2.2.2.2.1 z hz.1.1.1).2.2.2
    refine ⟨hHz,hAz,htz,?_⟩
    change B (p.world b) / Nk ^ (ρ * Ξ * L + τ) ≤
      |eval (point z.1 z.2) (pderiv 3 (residualTest _ _ _))|
    rw [residualTest,pderiv_baseCalibratedTest]
    rw [hw] at hfloor
    exact (div_le_div_of_nonneg_left (hB _).le (by positivity) hpower).trans hfloor

end Source

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
