import Mathlib
import ChallengeDeps
import Submission.Obl.qsec_clean_polygon_geometry
import Submission.Obl.qsec_upper_polygon_isotopy
import Submission.Obl.qsec_triangle_average_isotopy
import Submission.Obl.qsec_c1_isotopy_of_clean_crossing.ConeSmoothing
import Submission.Obl.qsec_c1_isotopy_of_clean_crossing.Polygon

set_option linter.unusedVariables false

open LeanEval.KnotTheory.Quadrisecant
open Submission.Obl.qsec_c1_isotopy_of_clean_crossing

/-!
A clean chord path gives a continuous polygon family with local projection cones.
A single common averaging radius smooths the family and both endpoints. Join the
original knot to its upper smoothed polygon, reverse the averaged path, and then
normalize the lower smoothed triangle to the standard circle.
-/

theorem Submission.qsec_c1_isotopy_of_clean_crossing : ∀ (r : ℝ → LeanEval.KnotTheory.Quadrisecant.Space) (hr : LeanEval.KnotTheory.Quadrisecant.IsSmoothKnot r), ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → (∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧ b 0 - a 0 = 2 * δ ∧ b 1 - a 1 = 2 * Real.pi - 2 * δ ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1, 2 * δ ≤ b τ - a τ ∧ b τ - a τ ≤ 2 * Real.pi - 2 * δ ∧ ∀ m ∈ Set.Icc (a τ + δ) (b τ - δ), r m ∉ openSegment ℝ (r (a τ)) (r (b τ))) → ∃ H : ℝ → ℝ → LeanEval.KnotTheory.Quadrisecant.Space, Continuous (fun p : ℝ × ℝ => H p.1 p.2) ∧ (∀ s : ℝ, Differentiable ℝ (fun t : ℝ => H t s)) ∧ Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => H t p.2) p.1) ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Periodic (fun t : ℝ => H t s) LeanEval.KnotTheory.Quadrisecant.period ∧ Set.InjOn (fun t : ℝ => H t s) (Set.Ico (0 : ℝ) LeanEval.KnotTheory.Quadrisecant.period) ∧ ∀ t : ℝ, deriv (fun t : ℝ => H t s) t ≠ 0) ∧ (∀ t : ℝ, H t 0 = r t) ∧ (∀ t : ℝ, H t 1 = LeanEval.KnotTheory.Quadrisecant.standardCircle t) := by
  intro r hr
  obtain ⟨δg, hδg, hδgπ, hgeom⟩ := Submission.qsec_clean_polygon_geometry r hr
  obtain ⟨δt, hδt, htop⟩ := Submission.qsec_upper_polygon_isotopy r hr
  refine ⟨min δg δt, lt_min hδg hδt, ?_⟩
  intro δ hδ hδsmall hpath
  have hδgeom : δ < δg := lt_of_lt_of_le hδsmall (min_le_left _ _)
  have hδtop : δ < δt := lt_of_lt_of_le hδsmall (min_le_right _ _)
  have hδπ : δ < Real.pi / 2 := hδgeom.trans hδgπ
  obtain ⟨a, b, ha, hb, hbottom, hupper, hclean⟩ := hpath
  let G : ℝ → ℝ → Space := fun t s => polygon r δ (a s) (b s) t
  obtain ⟨hGcont, hGemb, hGcone, hGtriangle⟩ :=
    hgeom δ hδ hδgeom a b ha hb hclean G (fun _ _ => rfl)
  obtain ⟨ρ, μ, hρ, hμ, hcone⟩ := hGcone
  have hcone' : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ,
      ∃ v : Space, ∀ u z : ℝ, x - ρ ≤ u → u ≤ z → z ≤ x + ρ →
        μ * (z - u) ≤ inner ℝ v (G z s - G u s) := by
    intro s hs x
    obtain ⟨v, _, hv⟩ := hcone s hs x
    refine ⟨v, ?_⟩
    intro u z hxu huz hzx
    exact hv u ⟨hxu, huz.trans hzx⟩ z ⟨hxu.trans huz, hzx⟩ huz
  obtain ⟨εf, hεf, hsmooth⟩ :=
    exists_boxAverage_isotopic G hGcont hGemb ρ μ hρ hμ hcone'
  have hnoncol : ¬ Collinear ℝ ({r (a 0), r (a 0 + δ), r (b 0)} : Set Space) :=
    hGtriangle 0 ⟨le_rfl, zero_le_one⟩ hbottom
  let P : ℝ → Space := triangle (r (a 0)) (r (a 0 + δ)) (r (b 0)) δ
  obtain ⟨εp, hεp, htriangle⟩ :=
    Submission.qsec_triangle_average_isotopy (r (a 0)) (r (a 0 + δ)) (r (b 0))
      hnoncol δ hδ hδπ P (fun _ => rfl)
  let ε : ℝ := min δ (min εf εp) / 2
  have hmin : 0 < min δ (min εf εp) := lt_min hδ (lt_min hεf hεp)
  have hε : 0 < ε := half_pos hmin
  have hεmin : ε < min δ (min εf εp) := half_lt_self hmin
  have hεδ : ε < δ := hεmin.trans_le (min_le_left _ _)
  have hεf' : ε < εf := hεmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεp' : ε < εp := hεmin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hmid : C1Isotopic (average ε (fun t => G t 0))
      (average ε (fun t => G t 1)) :=
    hsmooth ε hε hεf'
  have hstart : C1Isotopic r (average ε (fun t => G t 1)) :=
    (c1Isotopic_iff _ _).2
      (htop δ hδ hδtop (a 1) (b 1) hupper ε hε hεδ
        (fun t => G t 1) (fun _ => rfl))
  have hend : C1Isotopic (average ε P) standardCircle :=
    (c1Isotopic_iff _ _).2 (htriangle ε hε hεp')
  have hGP : (fun t => G t 0) = P :=
    polygon_eq_triangle r δ (a 0) (b 0) hbottom
  rw [hGP] at hmid
  exact (c1Isotopic_iff _ _).1 (hstart.trans (hmid.symm.trans hend))
