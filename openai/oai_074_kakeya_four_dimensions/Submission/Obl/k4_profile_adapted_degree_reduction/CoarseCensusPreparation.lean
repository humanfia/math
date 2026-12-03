import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseCompactPreparation
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeInterceptLists
import Submission.Obl.k4_finite_positive_mixed_cover_realization.TimeNumerics

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4ObservedSourceShares Submission.Lib.K4PotentialGroupSources

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1200000 in
/-- Choose ONE original base grid fine enough for BOTH the actual compact
census and the actual short intercept lists, before running the source
producer. Arbitrarily small compact omissions cost no atlas-format power. -/
theorem AtlasData.Valid.coarse_census_preparation
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i)
    (hHm : ∀ w, MeasurableSet (H w)) (hωcap : ∀ w, ω w ≤ 1)
    (depth : ℝ) (density : Fin W → Ob → ENNReal) (hden : ∀ w, Measurable (density w))
    (hmap : ∀ w, (originalLaw ν E w).map (obs (B w) (δ Nk depth)) =
      (volume.prod Measure.count).withDensity (density w))
    {share densityFloor ceiling loss stripWidth coarseWidth : ℝ}
    (hshare : 0 < share) (hfloor : 0 < densityFloor) (hloss : 0 < loss)
    (hstrip : 0 < stripWidth) (hwidth : δ Nk depth ≤ δ Nk (r d.i))
    (hfit : d.originalFitError Nk r T α e ≤ δ Nk depth) (hcoarse : δ Nk depth ≤ coarseWidth) :
    ∃ bad : Fin W → Set Ev,
      (∀ w, MeasurableSet (bad w)) ∧
      (∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w (bad w)) ≤ ENNReal.ofReal loss ∧
      ∃ meshMax : ℝ, 0 < meshMax ∧ meshMax ≤ stripWidth ∧
        ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
          ∃ catalogue : Fin d.C₂ → Finset CompactGridCensus.Code,
          ∃ lists : Fin d.C₂ → CompactGridCensus.Code → Finset ℤ,
            (∀ a p, p ∈ d.F₂ a ∩ H (γ (d.Χ a)) →
              obs (B (γ (d.Χ a))) (δ Nk depth) p ∈
                goodObservations (originalLaw ν E (γ (d.Χ a)))
                  (obs (B (γ (d.Χ a))) (δ Nk depth)) (d.F₂ a ∩ H (γ (d.Χ a)))
                  (density (γ (d.Χ a))) (ENNReal.ofReal share) (ENNReal.ofReal densityFloor) (ENNReal.ofReal ceiling) →
              p ∉ bad (γ (d.Χ a)) →
              CompactGridCensus.code mesh (NativeObservation.transform (d.frameOf T j a)
                (obs (B (γ (d.Χ a))) (δ Nk depth) p)) ∈ catalogue a) ∧
            (∀ a, (share*densityFloor*(((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|))*
              ((catalogue a).card*mesh^3) ≤
                2*(originalLaw ν E (γ (d.Χ a))).real (d.F₂ a ∩ H (γ (d.Χ a)))) ∧
            (∀ a state, ((lists a state).card : ℝ) ≤ 12*Nk^α+5) ∧
            ∀ a p, p ∈ d.F₂ a →
              ⌊OwnInterceptMenus.intercept (R (d.Χ a)) (d.P₂ a) (d.frameOf T j a).t₀ p.1/coarseWidth⌋ ∈
                lists a (CompactGridCensus.code mesh (NativeObservation.transform (d.frameOf T j a)
                  (obs (B (γ (d.Χ a))) (δ Nk depth) p))) := by
  classical
  have hw : 0 < δ Nk depth := by dsimp [δ]; positivity
  obtain ⟨bad,K,hbad,hbadmass,hdata⟩ := hd.coarse_compact_preparation hHm hωcap depth density hden hmap
    (θ := ENNReal.ofReal share) (β := ENNReal.ofReal densityFloor) (ceiling := ENNReal.ofReal ceiling)
    (loss := ENNReal.ofReal loss)
    (ne_of_gt (ENNReal.ofReal_pos.mpr hshare)) ENNReal.ofReal_ne_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr hfloor)) ENNReal.ofReal_ne_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr hloss))
  have hcensus a := (hdata a).2.2
  have hinter a := hd.exists_native_intercept_list_mesh hN hB hα hj a hw hwidth hfit
  choose meshC hmeshC hgrid using hcensus
  choose meshI hmeshI hlist using hinter
  obtain ⟨meshMax,hm,hcap,hlower⟩ :=
    Submission.Obl.k4_finite_positive_mixed_cover_realization.finite_pos_lower
      (fun a => min (meshC a) (meshI a)) (fun a => lt_min (hmeshC a) (hmeshI a))
  refine ⟨bad,hbad,hbadmass,min meshMax stripWidth,lt_min hm hstrip,min_le_right _ _,?_⟩
  intro mesh hmesh hsmall
  have hmC a : mesh ≤ meshC a :=
    hsmall.trans ((min_le_left _ _).trans ((hlower a).trans (min_le_left _ _)))
  have hmI a : mesh ≤ meshI a :=
    hsmall.trans ((min_le_left _ _).trans ((hlower a).trans (min_le_right _ _)))
  choose catalogue hcat hcount using fun a => hgrid a mesh hmesh (hmC a)
  choose lists hcard hknown using fun a => hlist a mesh hmesh (hmI a) coarseWidth hcoarse
  refine ⟨catalogue,lists,?_,?_,hcard,hknown⟩
  · intro a p hp hg hn
    have hh := (hdata a).2.1 p hp hg hn
    change _ ∈ (↑(catalogue a) : Set CompactGridCensus.Code)
    rw [hcat a]
    exact mem_image_of_mem (CompactGridCensus.code mesh) hh
  · intro a
    have hh := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr (hcount a)
    simpa (disch := positivity) only [ENNReal.toReal_mul,ENNReal.toReal_ofReal,
      ENNReal.toReal_ofNat,Measure.real] using hh

end
end Submission.Obl.k4_profile_adapted_degree_reduction
