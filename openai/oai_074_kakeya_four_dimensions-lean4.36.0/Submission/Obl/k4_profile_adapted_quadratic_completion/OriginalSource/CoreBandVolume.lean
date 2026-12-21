import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CoreBandMass

/-! Ordinary three-dimensional volume of the actual regular sheet band. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets

noncomputable section

def coreLine (i : Fin 3) (v : Fin 2 → ℝ) (t : ℝ) : Base :=
  WithLp.toLp 2 (i.insertNth t v)

theorem measurePreserving_coreLine (i : Fin 3) :
    MeasurePreserving (fun p : (Fin 2 → ℝ) × ℝ => coreLine i p.1 p.2)
      ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure ℝ)) volume := by
  have hsplit := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  convert (PiLp.volume_preserving_toLp (Fin 3)).comp
    (hsplit.comp Measure.measurePreserving_swap) using 1
  ext p j
  rfl

theorem coreLine_eq_affine (i : Fin 3) (v : Fin 2 → ℝ) (t : ℝ) :
    coreLine i v t = coreLine i v 0 + t • basis i := by
  ext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp [coreLine, basis, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  · simp [coreLine, basis, EuclideanSpace.basisFun_apply, PiLp.single_apply,
      Fin.succAbove_ne]

/-- The actual sheet's regular band has an ordinary base-volume bound. The two outer
coordinates lie in a fixed square; no projection-volume or Fubini hypothesis remains. -/
theorem core_graph_band_volume (Q R : Poly) (hQ : Q.totalDegree ≤ 2) (hR : R.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hpos : DiscPosOn Q c (2 * r))
    (i : Fin 3) (V : Set Base) (hV : MeasurableSet V) (hcore : V ⊆ closedBall (0 : Base) 1)
    (offset ε m U γ : ℝ) (hε : 0 ≤ ε) (hm : 0 ≤ m) (hU : 0 ≤ U) (hγ : 0 ≤ γ)
    (hband : ∀ x ∈ V, |coreSheetSignal Q R c r σ x - offset| ≤ ε)
    (hpartial : ∀ x ∈ V, γ ≤ |signalPartial (coreSheetSignal Q R c r σ) i x|)
    (hfloor : ∀ x ∈ V,
      m ≤ |eval (Fin.snoc (fun j => (c + (4 * r) • x) j) (realCoreSheet Q c r σ x))
        (pderiv (3 : Fin 4) Q)|)
    (hceil : ∀ x ∈ V,
      |eval (Fin.snoc (fun j => (c + (4 * r) • x) j) (realCoreSheet Q c r σ x))
        (pderiv (3 : Fin 4) Q)| ≤ U) :
    ENNReal.ofReal (m * γ) * volume V ≤
      ENNReal.ofReal U * ((spatialBandMultiplicity 2 : ENNReal) * ENNReal.ofReal (2 * ε)) * 16 := by
  let line := fun z : (Fin 2 → ℝ) × ℝ => coreLine i z.1 z.2
  let T := line ⁻¹' V
  let A : Set (Fin 2 → ℝ) := pi univ (fun _ => Ico (-2 : ℝ) 2)
  have hT : MeasurableSet T := hV.preimage (measurePreserving_coreLine i).measurable
  have hA : MeasurableSet A := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hsub : T ⊆ A ×ˢ univ := by
    intro z hz
    refine ⟨?_, mem_univ _⟩
    intro j hj
    have hn : ‖line z‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using hcore hz
    have hjn : |z.1 j| ≤ 1 := by
      have hh := (PiLp.norm_apply_le (line z) (i.succAbove j)).trans hn
      simpa only [line, coreLine, WithLp.ofLp_toLp, Fin.insertNth_apply_succAbove,
        Real.norm_eq_abs] using hh
    exact ⟨by linarith only [(abs_le.mp hjn).1], by linarith only [(abs_le.mp hjn).2]⟩
  have hrep (z : (Fin 2 → ℝ) × ℝ) :
      coreLine i z.1 0 + z.2 • basis i = line z := (coreLine_eq_affine i z.1 z.2).symm
  have hh := core_graph_band_mass Q R hQ hR c hr hσ hpos i volume
    (fun v => coreLine i v 0) T A hT hA hsub offset ε m U γ hε hm hU hγ
    (fun z hz => (hrep z).symm ▸ hcore hz)
    (fun z hz => (hrep z).symm ▸ hband (line z) hz)
    (fun z hz => (hrep z).symm ▸ hpartial (line z) hz)
    (fun z hz => (hrep z).symm ▸ hfloor (line z) hz)
    (fun z hz => (hrep z).symm ▸ hceil (line z) hz)
  have hpre : ((volume : Measure (Fin 2 → ℝ)).prod volume) T = volume V :=
    (measurePreserving_coreLine i).measure_preimage hV.nullMeasurableSet
  have hvolA : (volume : Measure (Fin 2 → ℝ)) A = 16 := by
    rw [Real.volume_pi_Ico]
    norm_num [Fin.prod_univ_two]
  simpa only [hpre, hvolA] using hh

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
