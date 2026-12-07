-- Adapted from this LOT tree, o060/x0158 at 0829e7d, DegenerateOrbitBand.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CorrectedTrialCounts
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.KernelRegularization
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.PhaseInterlacing

/-! # Uniform signed grading estimates at degenerate irreducible gauge orbits -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge (kernel_scalar_zero)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade (coefficientDistance)
open VariationHilbert CoulombGrading CoulombNullity GaugeInertia MorseIndex TrialColumns TrialForms
open Module Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace Classical
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  [ConnectedSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (sol : Solves g h r u)

local notation "D" => reference g
local notation "S" => onSmooth g scalarBlock
local notation "A" => operator g (And.left sol) r 1

/-- A common graph-relative neighborhood on the full Galerkin spaces over
the gauge orbit. The cutoff threshold may depend on the gauge. -/
def FullIndexWindow (κ : ℝ) (lo hi : ℤ) : Prop :=
  ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (_unit : ∀ x, q x * star (q x) = 1),
    let B := operator g (smooth hq sol.1) r 1
    ∀ᶠ k : ℕ in atTop, ∀ L : End ℝ (space D k), L.IsSymmetric →
      (∀ v, ‖L v-compress D k B v‖ ≤ κ*(‖v‖+‖compress D k B v‖)) →
      lo ≤ below (compress D k (D).op) 0 - below L 0 ∧ below (compress D k (D).op) 0 - below L 0 ≤ hi

private def CorrectedTrialInterval (F : End ℝ (Domain g)) (lo hi : ℤ) : Prop :=
    ∃ ε > (0:ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (unit : ∀ x, q x * star (q x) = 1),
      let sq := solves_gaugeChange g hq unit sol
      let Fq := transport (tests g hq unit) F
      ∀ᶠ k : ℕ in atTop, ∀ {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ),
        coefficientDistance g (smooth hq sol.1) r hw s ≤ ε → ∀ σ : ℝ, |σ| ≤ ε →
        let T := transverseSpace D S (CoulombNullity.phase g h sq) k
        let d := below (compression (D).op (spatialSpace D S k)) 0 - 1 -
          below (compression (shiftedOperator g hw s 1 σ+Fq) T) 0
        lo ≤ d ∧ d ≤ hi

private theorem corrected_trial_interval (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0)
    {lo hi : ℤ} {κ : ℝ} (full : FullIndexWindow g sol κ lo hi)
    (F : End ℝ (Domain g)) (hF : F.IsSymmetric) {μ b : ℝ} (hμ : 0 ≤ μ) (smallF : μ ≤ κ)
    (boundF : ∀ v, ‖F v‖ ≤ μ*‖v‖) (scalarF : ∀ v, F (S v) = 0)
    (imageF : ∀ v, F (A (S v)) = 0) (hb : 0 < b) (physical : ∀ v, b*‖v‖ ≤ ‖(A+F) v‖) :
    CorrectedTrialInterval g sol F lo hi := by
  obtain ⟨ε,hε,counts⟩ := corrected_trial_counts g sol hr irr F hF hμ boundF scalarF imageF hb physical
  refine ⟨ε,hε,?_⟩
  intro q hq unit
  let sq := solves_gaugeChange g hq unit sol
  let B := operator g sq.1 r 1
  let Fq := transport (tests g hq unit) F
  filter_upwards [full hq unit,counts hq unit] with k raw count w hw s near σ shift
  have low (v : space D k) : ‖compress D k (B+Fq) v-compress D k B v‖ ≤ κ*(‖v‖+‖compress D k B v‖) := by
    change ‖(space D k).orthogonalProjectionOnto (B v+Fq v)-(space D k).orthogonalProjectionOnto (B v)‖ ≤ _
    rw [map_add,add_sub_cancel_left]
    exact ((space D k).norm_orthogonalProjectionOnto_apply_le _).trans ((transport_bound _ boundF _).trans
      (mul_le_mul smallF (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) (hμ.trans smallF)))
  have bounds := raw (compress D k (B+Fq)) (symmetric_compress D k ((operator_symmetric g sq.1 r 1).add
    (transport_symmetric _ hF))) low
  have ix := count hw s near σ shift
  let T := transverseSpace D S (CoulombNullity.phase g h sq) k
  let c := below (compression (D).op (spatialSpace D S k)) 0
  let m := (finrank ℝ (scalarSpace D S k) : ℤ)
  let p := below (compression (shiftedOperator g hw s 1 σ+Fq) T) 0
  change below (compress D k (B+Fq)) 0 = p+m at ix
  have ref := reference_count g k
  change below (compress D k (D).op) 0 = c+m-1 at ref
  rw [ix,ref] at bounds
  change lo ≤ c-1-p ∧ c-1-p ≤ hi
  omega

/-- A full index interval bounds the actual degree of every nearby trial
even if the irreducible stationary Hessian has a kernel. The kernel lifts
order the raw form, and two arbitrary phase hyperplanes interlace. -/
theorem irreducible_band_of_full (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0) {lo hi : ℤ}
    {κ : ℝ} (hκ : 0 < κ) (full : FullIndexWindow g sol κ lo hi) :
    ∃ ε > (0:ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (_unit : ∀ x, q x * star (q x) = 1),
      ∀ᶠ k : ℕ in atTop, ∀ {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ),
        coefficientDistance g (smooth hq sol.1) r hw s ≤ ε → ∀ δ : ℝ, 0 < δ → δ ≤ ε →
        ∀ z : ℤ, degreeBand g s w k δ z → lo-1 ≤ z ∧ z ≤ hi+2 := by
  have horizontal (v : Domain g) (hv : A v = 0) : S v = 0 := by
    have he : Eigen g r u 1 0 (field g v) := (mem_eigenspace_iff g sol.1 r 1 0 v).mp
      (Module.End.mem_eigenspace_iff.mpr (by simpa only [zero_smul] using hv))
    apply field_injective g
    funext x
    change ((0:Fin 3 → ℝ),(0:Spinor),(field g v x).2.2) = (0,0,0)
    rw [kernel_scalar_zero g hr sol irr he x]
  let res := (hessian_resolution_of_weak_eigen g sol.1 r 1
    (fun e _ hv => weakEigen_smooth_rep g r u 1 e sol.1 hv)).some
  obtain ⟨P,hp,contract,positive,scalarP,imageP,opens⟩ :=
    kernel_regularization A S res (operator_symmetric g sol.1 r 1) (CoulombAction.scalar_symm g) horizontal
  let t := κ/2
  have ht : 0 < t := half_pos hκ
  have small : t ≤ κ := half_le_self hκ.le
  have shifted (m : ℝ) (hm : m ≠ 0) (smallM : |m| ≤ κ) : CorrectedTrialInterval g sol (m • P) lo hi := by
    obtain ⟨b,hb,gap⟩ := opens m hm
    have bound (v : Domain g) : ‖(m • P) v‖ ≤ |m| * ‖v‖ := by
      rw [LinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (contract v) (abs_nonneg _)
    exact corrected_trial_interval g sol hr irr full (m • P) (hp.smul (c := m) rfl)
      (abs_nonneg m) smallM bound (fun v => by simp [scalarP v]) (fun v => by simp [imageP v]) hb gap
  obtain ⟨above,ha,plus⟩ := shifted t ht.ne' (by simpa [abs_of_pos ht] using small)
  obtain ⟨belowRadius,hm,minus⟩ := shifted (-t) (neg_ne_zero.mpr ht.ne') (by simpa [abs_of_pos ht] using small)
  let ε := min above belowRadius
  refine ⟨ε,lt_min ha hm,?_⟩
  intro q hq unit
  let e := tests g hq unit
  let sq := solves_gaugeChange g hq unit sol
  let θ := CoulombNullity.phase g h sq
  filter_upwards [plus hq unit,minus hq unit] with k upper lower w hw s near δ hδ hδε z band
  let T := transverseSpace D S θ k
  let U := transverseSpace D S (rawPhase g hw) k
  let c := below (compression (D).op (spatialSpace D S k)) 0
  have σbounds (σ : ℝ) (hσ : |σ| ≤ ε) :
      let J := shiftedOperator g hw s 1 σ
      lo-1 ≤ c-1-below (compression J U) 0 ∧ c-1-below (compression J U) 0 ≤ hi+1 := by
    let J := shiftedOperator g hw s 1 σ
    let F (b : ℝ) := transport e (b • P)
    have decomp (b : ℝ) (v : Domain g) : F b v = b • transport e P v := by
      obtain ⟨x,rfl⟩ := e.surjective v
      rw [show F b (e x) = e ((b • P) x) from transport_apply ..,LinearMap.smul_apply,map_smul,transport_apply]
    have hj : J.IsSymmetric := shifted_symmetric g hw s 1 σ
    have sym (b : ℝ) : (J+F b).IsSymmetric := hj.add (transport_symmetric e (hp.smul (c := b) rfl))
    have val (b : ℝ) (v : T) : ⟪(J+F b) v,(v:Domain g)⟫ = ⟪J v,(v:Domain g)⟫+b*⟪transport e P v,(v:Domain g)⟫ := by
      rw [LinearMap.add_apply,inner_add_left,decomp,real_inner_smul_left]
    have hpos (v : T) := transport_nonnegative e positive (v:Domain g)
    have le₁ := compression_antitone T J (J+F t) hj (sym _) (fun v => by
      rw [val]; exact le_add_of_nonneg_right (mul_nonneg ht.le (hpos v)))
    have le₂ := compression_antitone T (J+F (-t)) J (sym _) hj (fun v => by
      rw [val]; exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (hpos v)))
    have up := upper hw s (near.trans (min_le_left ..)) σ (hσ.trans (min_le_left ..))
    have dn := lower hw s (near.trans (min_le_right ..)) σ (hσ.trans (min_le_right ..))
    change lo ≤ c-1-below (compression (J+F t) T) 0 ∧ c-1-below (compression (J+F t) T) 0 ≤ hi at up
    change lo ≤ c-1-below (compression (J+F (-t)) T) 0 ∧ c-1-below (compression (J+F (-t)) T) 0 ≤ hi at dn
    have central := transverse_interlacing D S J hj θ k
    have raw := transverse_interlacing D S J hj (rawPhase g hw) k
    let kC := below (compression J (spatialSpace D S k)) 0
    change below (compression J T) 0 ≤ kC ∧ kC ≤ below (compression J T) 0+1 at central
    change below (compression J U) 0 ≤ kC ∧ kC ≤ below (compression J U) 0+1 at raw
    change lo-1 ≤ c-1-below (compression J U) 0 ∧ c-1-below (compression J U) 0 ≤ hi+1
    omega
  have negCount := σbounds (-δ) (by simpa [abs_of_pos hδ] using hδε)
  have posCount := σbounds δ (by simpa [abs_of_pos hδ] using hδε)
  have hz := (degree_band_iff g hw s δ k z).mp band
  change c-(if w.spinor = 0 then 0 else 1)-below (compression (shiftedOperator g hw s 1 (-δ)) U) 0 ≤ z ∧
    z ≤ c-(if w.spinor = 0 then 0 else 1)-below (compression (shiftedOperator g hw s 1 δ) U) 0 at hz
  dsimp only at negCount posCount
  split at hz <;> omega

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge
