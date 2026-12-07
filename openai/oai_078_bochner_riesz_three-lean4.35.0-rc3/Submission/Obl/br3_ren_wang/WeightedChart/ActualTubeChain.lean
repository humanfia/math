-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/ActualTubeChain.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.ActualRectangles
import Submission.Obl.br3_ren_wang.Supercritical.EntropyChain

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open SupercriticalChart.Chart
open scoped Classical

local instance actualTubePairMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

/-- The literal tube and chart labels have actual finite decoding maps.
All geometry is kept in the ORIGINAL point and line coordinates. -/
theorem actual_tube_factors (N a₀ k : ℕ) (σ : ℝ)
    (P : Finset Plane) (T : Plane → Finset Plane) [Nonempty (IΩ P T)] :
    ∃ fG fPt fLn : (IΩ P T × IΩ P T) → IΩ P T,
    ∃ f₀ : IΩ P T → IΩ P T,
      (∀ ω, tubeObservation N a₀ k P T ω = fG (lineLab P T ω, cLab N a₀ P T ω)) ∧
      (∀ ω, lab (fun v : IΩ P T => chartPt N a₀ k σ P v.1.1 v.1.2) ω =
        fPt (pointLab P T ω, tubeObservation N a₀ k P T ω)) ∧
      (∀ ω, lab (fun v : IΩ P T => chartLn N a₀ k σ P v.1.1 v.1.2) ω =
        fLn (lineLab P T ω, tubeObservation N a₀ k P T ω)) ∧
      (∀ ω, cLab N a₀ P T ω = f₀ (tubeObservation N a₀ k P T ω)) := by
  let key := fun ω : IΩ P T => tubeKey N a₀ k P ω.1.1 ω.1.2
  let G := tubeObservation N a₀ k P T
  let pt := fun ω : IΩ P T => chartPt N a₀ k σ P ω.1.1 ω.1.2
  let ln := fun ω : IΩ P T => chartLn N a₀ k σ P ω.1.1 ω.1.2
  have hGkey {ω v : IΩ P T} (hh : G ω = G v) : key ω = key v :=
    (lab_eq_iff key ω v).mp hh
  have hGfac : G.FactorsThrough (fun ω => (lineLab P T ω, cLab N a₀ P T ω)) := by
    intro ω v hh
    have hl : ω.1.2 = v.1.2 := by
      simpa only [lineLab, lab_eq_iff] using congrArg Prod.fst hh
    have hx : blockGrid N a₀ ω.1.1 = blockGrid N a₀ v.1.1 := by
      simpa only [cLab, lab_eq_iff] using congrArg Prod.snd hh
    apply (lab_eq_iff key ω v).mpr
    dsimp only [key]
    unfold tubeKey tubeTag
    rw [hx, cellRep_congr (P := P) hx, hl]
  have hPfac : (lab pt).FactorsThrough (fun ω => (pointLab P T ω, G ω)) := by
    intro ω v hh
    have hx : ω.1.1 = v.1.1 := by
      simpa only [pointLab, lab_eq_iff] using congrArg Prod.fst hh
    have hg := hGkey (congrArg Prod.snd hh)
    apply (lab_eq_iff pt ω v).mpr
    dsimp only [pt]
    unfold chartPt
    rw [cellRep_congr (P := P) (congrArg Prod.fst hg), tubeAnchor_congr hg, hx]
  have hLfac : (lab ln).FactorsThrough (fun ω => (lineLab P T ω, G ω)) := by
    intro ω v hh
    have hl : ω.1.2 = v.1.2 := by
      simpa only [lineLab, lab_eq_iff] using congrArg Prod.fst hh
    have hg := hGkey (congrArg Prod.snd hh)
    apply (lab_eq_iff ln ω v).mpr
    dsimp only [ln]
    unfold chartLn
    rw [cellRep_congr (P := P) (congrArg Prod.fst hg), tubeAnchor_congr hg, hl]
  have h₀fac : (cLab N a₀ P T).FactorsThrough G := by
    intro ω v hh
    apply (lab_eq_iff (fun ω : IΩ P T => blockGrid N a₀ ω.1.1) ω v).mpr
    exact congrArg Prod.fst (hGkey hh)
  obtain ⟨fG, heG⟩ := (Function.factorsThrough_iff G).mp hGfac
  obtain ⟨fPt, hePt⟩ := (Function.factorsThrough_iff (lab pt)).mp hPfac
  obtain ⟨fLn, heLn⟩ := (Function.factorsThrough_iff (lab ln)).mp hLfac
  obtain ⟨f₀, he₀⟩ := (Function.factorsThrough_iff (cLab N a₀ P T)).mp h₀fac
  exact ⟨fG, fPt, fLn, f₀, congrFun heG, congrFun hePt, congrFun heLn, congrFun he₀⟩

/-- A parent already determined by the tube adds no conditioning cost. -/
theorem information_condition_pair_of_factor
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y G A : Ω → Ω)
    (f : Ω → Ω) (hA : ∀ ω, A ω = f (G ω)) :
    information μ X Y (fun ω => (G ω, A ω)) = information μ X Y G := by
  have hpair (V : Ω → Ω) : entropy μ (fun ω => (V ω, (G ω, A ω))) =
      entropy μ (fun ω => (V ω, G ω)) :=
    entropy_eq_of_maps μ Measurable.of_discrete Measurable.of_discrete
      (fun p : Ω × Ω × Ω => (p.1, p.2.1))
      (fun p : Ω × Ω => (p.1, p.2, f p.2)) (fun _ => rfl)
      (fun ω => by simp only [hA])
  have htriple : entropy μ (fun ω => (X ω, Y ω, (G ω, A ω))) =
      entropy μ (fun ω => (X ω, Y ω, G ω)) :=
    entropy_eq_of_maps μ Measurable.of_discrete Measurable.of_discrete
      (fun p : Ω × Ω × Ω × Ω => (p.1, p.2.1, p.2.2.1))
      (fun p : Ω × Ω × Ω => (p.1, p.2.1, p.2.2, f p.2.2)) (fun _ => rfl)
      (fun ω => by simp only [hA])
  have hGA := entropy_pair_of_det μ (Measurable.of_discrete : Measurable G)
    (Measurable.of_discrete : Measurable A) f hA
  unfold information
  rw [hpair X, hpair Y, htriple, hGA]

/-- The actual tube insertion on ANY current original-atom law. The
coarse tube information uses the FULL original point, and the fine chart
information uses the actual canonical chart point and line labels. -/
theorem actual_tube_information_le
    {N a₀ k : ℕ} (σ : ℝ) (P : Finset Plane) (T : Plane → Finset Plane)
    [Nonempty (IΩ P T)] (q : IΩ P T → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1) :
    information (tableMeasure q) (tubeObservation N a₀ k P T) (pointLab P T) (cLab N a₀ P T) +
      information (tableMeasure q)
        (lab (fun ω : IΩ P T => chartPt N a₀ k σ P ω.1.1 ω.1.2))
        (lab (fun ω : IΩ P T => chartLn N a₀ k σ P ω.1.1 ω.1.2))
        (tubeObservation N a₀ k P T) ≤
      information (tableMeasure q) (lineLab P T) (pointLab P T) (cLab N a₀ P T) := by
  obtain ⟨fG, fPt, fLn, f₀, hG, hPt, hLn, h₀⟩ := actual_tube_factors N a₀ k σ P T
  haveI := tableMeasure_probability q hq hq1
  let μ := tableMeasure q
  let G := tubeObservation N a₀ k P T
  let Xt := lab (fun ω : IΩ P T => chartPt N a₀ k σ P ω.1.1 ω.1.2)
  let Lt := lab (fun ω : IΩ P T => chartLn N a₀ k σ P ω.1.1 ω.1.2)
  let A := cLab N a₀ P T
  have houter := Supercritical.tube_information_le μ (lineLab P T) (pointLab P T) A G Xt
    fG hG (fun v => fPt (v.1, v.2.1)) hPt
  have hfine := information_comp_le μ
    (Measurable.of_discrete : Measurable (lineLab P T))
    (Measurable.of_discrete : Measurable Xt)
    (Measurable.of_discrete : Measurable (fun ω => (G ω, A ω)))
    (Measurable.of_discrete : Measurable Lt)
    (fun v => fLn (v.1, v.2.1)) hLn
  rw [information_symm μ (Measurable.of_discrete : Measurable Lt)
      (Measurable.of_discrete : Measurable Xt) Measurable.of_discrete,
    information_symm μ (Measurable.of_discrete : Measurable (lineLab P T))
      (Measurable.of_discrete : Measurable Xt) Measurable.of_discrete] at hfine
  rw [information_condition_pair_of_factor μ Xt Lt G A f₀ h₀] at hfine
  linarith only [houter, hfine]

end Submission.Obl.br3_ren_wang.WeightedChart
