-- Adapted from this LOT tree, o060/x0158 at 0829e7d, TrialGaugeInverse.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGaugeGap
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.GaugeGraphSpace

/-! # The regular Coulomb inverse in the actual endpoint graph norm -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (onSmooth scalarBlock reference_solves referenceConfig)
open VariationHilbert CoulombGrading CoulombNullity GaugeInertia MorseIndex HessianGradient
open Module Filter DiscreteSpectral
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (unit : ∀ x, q x * star (q x) = 1)

local notation "D" => reference g
local notation "S" => onSmooth g scalarBlock

theorem tests_in_slice (v : Domain g) : tests g hq unit v ∈ slice g 0 ↔ v ∈ slice g 0 := by
  rw [mem_slice,mem_slice]
  have sc : S (tests g hq unit v) = S v := by apply field_injective g; rfl
  rw [sc]
  rfl

private theorem reference_in_slice (v : Domain g) (hv : v ∈ slice g 0) : (D).op v ∈ slice g 0 := by
  change S v = 0 ∧ S ((D).op v) = 0 at hv
  change S ((D).op v) = 0 ∧ S ((D).op ((D).op v)) = 0
  have commute := GaugeModes.square_commutes (CoulombAction.scalar_symm g) (D).symmetric
    (GaugeModes.scalar_square g (reference_solves g 0))
  exact ⟨hv.2,by rw [← commute,hv.1,map_zero,map_zero]⟩

variable [ConnectedSpace M] {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M}
  (sol : Solves g h r u)
local notation "A" => operator g (And.left sol) r 1
local notation "ψ" => CoulombNullity.phase g h sol

/-- On an irreducible orbit the phase-transverse compressed graph norm
controls the full physical graph norm at all sufficiently large cutoffs. -/
theorem orbit_transverse_graph (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0) :
    ∃ L ≥ (0:ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (unit : ∀ x, q x * star (q x) = 1),
      let sq := solves_gaugeChange g hq unit sol
      let B := operator g (And.left sq) r 1
      ∀ᶠ k : ℕ in atTop, ∀ v : transverseSpace D S (CoulombNullity.phase g h sq) k,
        ‖(v:Domain g)‖+‖B v‖ ≤ 2*‖compression B _ v‖+L*‖v‖ := by
  obtain ⟨M₀,hM,path⟩ := path_bound g sol
  have fixed := path 1 ⟨zero_le_one,le_rfl⟩
  let m := ‖ψ‖/2
  have hm : 0 < m := half_pos (norm_pos_iff.mpr (phase_ne_zero g h sol hr irr))
  let L := 2*(1+2*M₀+(‖(D).op ψ‖+1)/m)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨L,hL,?_⟩
  intro q hq unit
  let e := tests g hq unit
  let sq := solves_gaugeChange g hq unit sol
  let s₀ := solves_gaugeChange g hq unit (reference_solves g 0)
  let B := operator g sq.1 r 1
  let Q := operator g s₀.1 0 1
  let θ := CoulombNullity.phase g h sq
  have inter (v : Domain g) : B (e v) = e (A v) := conjugate g hq unit sol.1 r v
  have ref (v : Domain g) : Q (e v) = e ((D).op v) := conjugate g hq unit (reference_solves g 0).1 0 v
  have pθ : θ = e ψ := by
    rw [show θ = Real.sqrt (2*r) • TrialColumns.rawPhase g sq.1 from TrialColumns.scaled_phase g sq,
      TrialColumns.scaled_phase g sol,map_smul,show TrialColumns.rawPhase g sq.1 =
        e (TrialColumns.rawPhase g sol.1) from phase g hq unit sol.1]
  have nθ : ‖θ‖ = ‖ψ‖ := pθ ▸ e.norm_map _
  have nz : θ ≠ 0 := norm_ne_zero_iff.mp (nθ.trans_ne (norm_ne_zero_iff.mpr (phase_ne_zero g h sol hr irr)))
  have qθ : ‖Q θ‖ = ‖(D).op ψ‖ := by rw [pθ,ref,e.norm_map]
  have close (v : Domain g) : ‖B v-Q v‖ ≤ M₀*‖v‖ := by
    obtain ⟨w,rfl⟩ := e.surjective v
    rw [inter,ref,← map_sub,e.norm_map,e.norm_map]
    exact fixed w
  have qslice (v : Domain g) (mem : v ∈ slice g 0) : Q v ∈ slice g 0 := by
    obtain ⟨w,rfl⟩ := e.surjective v
    rw [ref,tests_in_slice]
    exact reference_in_slice g w ((tests_in_slice g hq unit w).mp mem)
  have inWin (n : ℕ) {v : Domain g} (mem : v ∈ slice g 0) :
      (space D n).starProjection v ∈ spatialSpace D S n := by
    change S v = 0 ∧ S ((D).op v) = 0 at mem
    exact proj_spatial D S n (ref_invariant g n) (CoulombAction.scalar_symm g) mem.1 mem.2
  have mθ : θ ∈ slice g 0 := (mem_slice g 0 θ).mpr ((mem_slice g h θ).mp (phase_mem_slice g h sq))
  have pin (n : ℕ) : (spatialSpace D S n).starProjection θ = (space D n).starProjection θ := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (inWin n mθ)
    exact fun w hw => (space D n).starProjection_inner_eq_zero _ _ (((mem_spatialSpace D S n w).mp hw).1)
  have mono (n : ℕ) (v : Domain g) (mem : v ∈ spatialSpace D S n) :
      (space D n).starProjection (Q v) ∈ spatialSpace D S n :=
    inWin n (qslice v ((mem_spatialSpace D S n v).mp mem).2)
  obtain ⟨P,hP,roughB⟩ := path_bound g sq
  obtain ⟨J,hJ,roughQ⟩ := path_bound g s₀
  have est := GaugeGraph.transverse_graph D B Q S θ nz (operator_symmetric g s₀.1 0 1)
    (zero_le_one.trans hM) (zero_le_one.trans hP) (zero_le_one.trans hJ) close
    (roughB 1 ⟨zero_le_one,le_rfl⟩) (roughQ 1 ⟨zero_le_one,le_rfl⟩) pin mono
  filter_upwards [est] with n hn v
  have bound := hn v
  rw [nθ,qθ] at bound
  exact bound

/-- Smooth gauge changes preserve a common physical graph inverse bound
on the phase-transverse Galerkin windows. The cutoff may depend on the gauge. -/
theorem orbit_graph_inverse (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0) (regular : inGap g r u 1 0) :
    ∃ G ≥ (1:ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (unit : ∀ x, q x * star (q x) = 1),
      let sq := solves_gaugeChange g hq unit sol
      let B := operator g (And.left sq) r 1
      ∀ᶠ k : ℕ in atTop, ∀ v : transverseSpace D S (CoulombNullity.phase g h sq) k,
        ‖(v:Domain g)‖+‖B v‖ ≤ G*‖compression B _ v‖ := by
  obtain ⟨η,hη,gap⟩ := orbit_gap g sol hr irr regular
  obtain ⟨L,hL,graph⟩ := orbit_transverse_graph g sol hr irr
  let G := 2+L/η
  have hG : 1 ≤ G := by dsimp only [G]; linarith only [div_nonneg hL hη.le]
  refine ⟨G,hG,?_⟩
  intro q hq unit
  let sq := solves_gaugeChange g hq unit sol
  let B := operator g sq.1 r 1
  filter_upwards [graph hq unit,gap hq unit] with n hn low v
  let T := transverseSpace D S (CoulombNullity.phase g h sq) n
  let d := ‖compression B T v‖
  have lb : η*‖v‖ ≤ d := low v
  have div : ‖v‖ ≤ d/η := (le_div_iff₀ hη).mpr ((mul_comm _ _).trans_le lb)
  calc
    _ ≤ 2*d+L*(d/η) := (hn v).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left div hL))
    _ = G*d := by dsimp [G]; ring

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge
