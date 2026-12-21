import Submission.Obl.k4_profile_adapted_degree_reduction.Defs
import Submission.Obl.k4_physical_parent_potential_candidates.LaneB.PacketReturn
import Submission.Obl.k4_finite_affine_candidate_return.ModelEvents

namespace Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine

open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_physical_parent_potential_candidates (RestorationOutput)

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def physicalWholeFit (R : Po) (Cv B width : ℝ) (T j : ℕ) : Set Ln :=
  {l | ∀ t ∈ Icc ((j : ℝ)/(2 : ℝ)^T) (((j : ℝ)+1)/(2 : ℝ)^T),
    |eval (xp l t) R| ≤ Cv*width ∧
    |eval (xp l t) (pderiv 3 R)| ≤ Cv*B ∧
    |eval (xp l t) (pderiv 3 (pderiv 3 R))| ≤ Cv*B^2/width}

/-- The accepted closed whole-fit set gives measurability without a
countability assumption on the old time block. -/
theorem measurable_physicalWholeFit (R : Po) (Cv B width : ℝ) (T j : ℕ)
    (hB : 0 < B) (hw : 0 < width) : MeasurableSet (physicalWholeFit R Cv B width T j) := by
  have hfit := Submission.Obl.k4_finite_affine_candidate_return.measurableSet_fitS
    (b := fun l : Ln => l.2) measurable_snd (Cv*B) (width/B) R
    (Icc ((j : ℝ)/(2 : ℝ)^T) (((j : ℝ)+1)/(2 : ℝ)^T))
  have hv : (Cv*B)*(width/B) = Cv*width := by field_simp
  have hc : (Cv*B)/(width/B) = Cv*B^2/width := by field_simp
  convert hfit using 1
  ext l
  change (∀ t ∈ _, _ ∧ _ ∧ _) ↔ (∀ t ∈ _, _ ∧ _ ∧ _)
  simpa only [hv,hc,Submission.Obl.k4_finite_affine_candidate_return.exS]

/-- Two physical tests covering every original source event admit one
measurable retained source and the literal whole-block restoration. -/
theorem restoration_of_two_physical_tests (ν : Measure Ln) [IsFiniteMeasure ν]
    (R₁ R₂ : Po) {Mcoef Cv B width : ℝ} (T j : ℕ) (Lines : Set Ln) (Source : Set Ev)
    (hR₁ : R₁.totalDegree ≤ 2) (hR₂ : R₂.totalDegree ≤ 2)
    (hc₁ : ∀ d, |R₁.coeff d| ≤ Mcoef) (hc₂ : ∀ d, |R₂.coeff d| ≤ Mcoef)
    (hCv : 1 ≤ Cv) (hB : 0 < B) (hw : 0 < width) (hSm : MeasurableSet Source)
    (hSource : ∀ p ∈ Source, p.1 ∈ Lines ∧
      p.2 ∈ Icc ((j : ℝ)/(2 : ℝ)^T) (((j : ℝ)+1)/(2 : ℝ)^T))
    (hcover : ∀ p ∈ Source,
      (p.1 ∈ physicalWholeFit R₁ Cv B width T j ∧
        B/Cv ≤ |eval (xp p.1 p.2) (pderiv 3 R₁)|) ∨
      (p.1 ∈ physicalWholeFit R₂ Cv B width T j ∧
        B/Cv ≤ |eval (xp p.1 p.2) (pderiv 3 R₂)|)) :
    RestorationOutput (ν.prod volume) Mcoef (128*Cv) B width 1 T j Lines Source := by
  let good (R : Po) : Set Ev := Source ∩
    (Prod.fst ⁻¹' physicalWholeFit R Cv B width T j ∩
      {p | B/Cv ≤ |eval (xp p.1 p.2) (pderiv 3 R)|})
  have hgoodm (R : Po) : MeasurableSet (good R) := by
    have hEval : Measurable (fun p : Ev => eval (xp p.1 p.2) (pderiv 3 R)) := by
      apply (pderiv 3 R).continuous_eval.measurable.comp
      change Measurable (fun p : Ev => ![p.2,p.1.2 0+p.2*p.1.2 3,
        p.1.2 1+p.2*p.1.2 4,p.1.2 2+p.2*p.1.2 5])
      fun_prop
    exact hSm.inter (((measurable_physicalWholeFit R Cv B width T j hB hw).preimage measurable_fst).inter
      (measurableSet_le measurable_const hEval.abs))
  have hUnion : (ν.prod volume) Source ≤ (ν.prod volume) (good R₁)+(ν.prod volume) (good R₂) := by
    apply (measure_mono (show Source ⊆ good R₁ ∪ good R₂ from ?_)).trans (measure_union_le _ _)
    intro p hp
    rcases hcover p hp with h1 | h2
    · exact Or.inl ⟨hp,h1⟩
    · exact Or.inr ⟨hp,h2⟩
  have hfinish (R : Po) (hR : R.totalDegree ≤ 2) (hcoef : ∀ d, |R.coeff d| ≤ Mcoef)
      (hmass : (ν.prod volume) Source ≤ 2*(ν.prod volume) (good R)) :
      RestorationOutput (ν.prod volume) Mcoef (128*Cv) B width 1 T j Lines Source := by
    apply Submission.Obl.k4_physical_parent_potential_candidates.PacketReturn.restoration_of_event_windows
      (Cv := Cv) (Cmass := 2) (Cr := 128*Cv) (a := width) (w := 1) (θ := 1/2)
      ν R T j Lines Source (good R) hR hcoef (by linarith only [hCv]) hB hw one_pos
      (by norm_num) (by norm_num) (by linarith only [hCv]) (by norm_num; ring_nf; exact le_rfl)
      (by linarith only [hCv]) (hgoodm R) inter_subset_left
    · intro p hp
      exact hSource p hp.1
    · intro p hp
      exact hp.2.2
    · intro p hp t ht _
      simpa only [mul_one,Submission.Obl.k4_physical_parent_potential_candidates.xp] using hp.2.1 t ht
    · simpa only [ENNReal.ofReal_ofNat] using hmass
  by_cases hmass : (ν.prod volume) (good R₂) ≤ (ν.prod volume) (good R₁)
  · apply hfinish R₁ hR₁ hc₁
    apply hUnion.trans
    rw [two_mul]
    exact add_le_add le_rfl hmass
  · apply hfinish R₂ hR₂ hc₂
    apply hUnion.trans
    rw [two_mul]
    exact add_le_add (le_of_not_ge hmass) le_rfl

end
end Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine
