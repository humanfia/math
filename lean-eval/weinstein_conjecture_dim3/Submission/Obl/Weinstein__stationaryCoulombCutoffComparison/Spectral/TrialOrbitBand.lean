-- Adapted from this LOT tree, o060 at e352940, TrialOrbitBand.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGaugeStability
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.Gauge

/-! # Calibration of the frozen raw grading band near a whole regular gauge orbit -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (onSmooth scalarBlock reference_solves)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade (coefficientDistance)
open Submission.Obl.Weinstein__gradedMonopoleTubeCompactness (grading_gauge_invariant)
open VariationHilbert CoulombGrading CoulombNullity GaugeInertia MorseIndex TrialColumns TrialForms
open Module Filter DiscreteSpectral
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
local notation "ψ" => CoulombNullity.phase g h sol

omit [ConnectedSpace M] in
private theorem test_windows (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0)
    {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (unit : ∀ x, q x * star (q x) = 1) :
    let sq := solves_gaugeChange g hq unit sol
    let B := operator g (And.left sq) r 1
    let θ := CoulombNullity.phase g h sq
    ∀ᶠ k : ℕ in atTop, ∃ t ∈ spatialSpace D S k, (‖ψ‖/2)^2 ≤ |⟪θ,t⟫| ∧
      ‖t‖ ≤ ‖ψ‖ ∧ ‖B t‖ ≤ ‖A ψ‖+1 := by
  let e := tests g hq unit
  let sq := solves_gaugeChange g hq unit sol
  let B := operator g sq.1 r 1
  let θ := CoulombNullity.phase g h sq
  have pθ : θ = e ψ := by
    rw [show θ = Real.sqrt (2*r) • rawPhase g sq.1 from scaled_phase g sq,
      scaled_phase g sol,map_smul,show rawPhase g sq.1 = e (rawPhase g sol.1) from phase g hq unit sol.1]
  have mass : ‖θ‖ = ‖ψ‖ := pθ ▸ e.norm_map _
  have image : ‖B θ‖ = ‖A ψ‖ := by rw [pθ,show B (e ψ) = e (A ψ) from conjugate g hq unit sol.1 r ψ,e.norm_map]
  have nz : θ ≠ 0 := norm_ne_zero_iff.mp (mass.trans_ne (norm_ne_zero_iff.mpr (phase_ne_zero g h sol hr irr)))
  obtain ⟨P,hP,rough⟩ := path_bound g sq
  have spatial := (mem_slice g 0 θ).mpr ((mem_slice g h θ).mp (phase_mem_slice g h sq))
  change S θ = 0 ∧ S ((D).op θ) = 0 at spatial
  filter_upwards [phase_lower D θ nz,GaugeGraph.project_test D B (zero_le_one.trans hP)
    (rough 1 ⟨zero_le_one,le_rfl⟩) θ (ε := 1) zero_lt_one] with k lower tail
  let t := (space D k).starProjection θ
  refine ⟨t,proj_spatial D S k (ref_invariant g k) (CoulombAction.scalar_symm g) spatial.1 spatial.2,?_,
    ((space D k).norm_starProjection_apply_le _).trans_eq mass,?_⟩
  · have pair : ⟪θ,t⟫ = ‖t‖^2 := (real_inner_comm ..).trans ((space D k).re_inner_starProjection_eq_normSq θ)
    rw [pair,abs_of_nonneg (sq_nonneg _),← mass]
    exact pow_le_pow_left₀ (by positivity : 0 ≤ ‖θ‖/2) lower _
  · rw [← image]
    exact (norm_le_norm_sub_add (B t) (B θ)).trans (by linarith only [tail])

/-- A regular irreducible endpoint has one physical coefficient radius on its
entire smooth gauge orbit. Given the gauge, all sufficiently large cutoffs
read its exact frozen grading for every trial inside this radius. -/
theorem regular_band (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0) (reg : inGap g r u 1 0)
    {j : ℤ} (grade : HasGrading g r u j) :
    ∃ ε > (0:ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (_unit : ∀ x, q x * star (q x) = 1),
      ∀ᶠ k : ℕ in atTop, ∀ {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ),
        0 < s → coefficientDistance g (smooth hq sol.1) r hw s ≤ ε →
        ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ z : ℤ, degreeBand g s w k δ z ↔ z = j := by
  obtain ⟨G,hG,inverse⟩ := orbit_graph_inverse g sol hr irr reg
  obtain ⟨K,hK,changeH⟩ := raw_graph_bound g sol.1 r
  obtain ⟨C,hC,phaseDist⟩ := phase_distance g
  let X := ‖ψ‖
  let Y := ‖A ψ‖+1
  let L := K*(X+Y)+Y+X
  have gx : 0 < G := zero_lt_one.trans_le hG
  have hk₀ : 0 ≤ K := zero_le_one.trans hK
  have cx : 0 < C := zero_lt_one.trans_le hC
  have nx : 0 < X := norm_pos_iff.mpr (phase_ne_zero g h sol hr irr)
  have ny : 0 ≤ Y := by dsimp only [Y]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let b := 1/(2*G)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨ρ,hρ,moving⟩ := MovingPhase.uniform (V := Domain g) ((X/2)^2) X b L (by positivity) nx.le hb hL
  let ε := min (min (b/(K+1)) 1) (min (ρ/C) ((X/2)/C))
  have kp : 0 < K+1 := by positivity
  have hε : 0 < ε := lt_min (lt_min (div_pos hb kp) zero_lt_one) (lt_min (div_pos hρ cx) (div_pos (half_pos nx) cx))
  have e₁ : ε ≤ 1 := (min_le_left ..).trans (min_le_right ..)
  have ek : (K+1)*ε ≤ b := (mul_comm ..).trans_le ((le_div_iff₀ kp).mp ((min_le_left ..).trans (min_le_left ..)))
  have eρ : C*ε ≤ ρ := (mul_comm ..).trans_le ((le_div_iff₀ cx).mp ((min_le_right ..).trans (min_le_left ..)))
  have eX : C*ε ≤ X/2 := (mul_comm ..).trans_le ((le_div_iff₀ cx).mp ((min_le_right ..).trans (min_le_right ..)))
  refine ⟨ε,hε,?_⟩
  intro q hq unit
  let sq := solves_gaugeChange g hq unit sol
  let B := operator g sq.1 r 1
  let θ := CoulombNullity.phase g h sq
  let e := tests g hq unit
  have mass : ‖θ‖ = X := by
    have pθ : θ = e ψ := by
      rw [show θ = Real.sqrt (2*r) • rawPhase g sq.1 from scaled_phase g sq,
        scaled_phase g sol,map_smul,show rawPhase g sq.1 = e (rawPhase g sol.1) from phase g hq unit sol.1]
    exact pθ ▸ e.norm_map _
  have rg : inGap g r (gaugeChange hq u) 1 0 := by
    apply (gap_iff g sq.1 r 1 0).mp
    intro v hv
    obtain ⟨v,rfl⟩ := e.surjective v
    have val : e (A v) = e ((0:ℝ) • v) := (conjugate g hq unit sol.1 r v).symm.trans
      (hv.trans (e.map_smul 0 v).symm)
    rw [((gap_iff g sol.1 r 1 0).mpr reg) v (e.injective val),map_zero]
  have iq : ∃ x, (gaugeChange hq u).spinor x ≠ 0 := by
    obtain ⟨x,hx⟩ := irr
    exact ⟨x,smul_ne_zero (fun hz => by simpa [hz] using unit x) hx⟩
  have gr := (grading_gauge_invariant g hq unit r u sol.1 j).mpr grade
  filter_upwards [inverse hq unit,test_windows g sol hr irr hq unit,normalized_grading g sq hr iq rg gr]
    with k inv test normGrade
  obtain ⟨t,ht,hm₀,ht₀,hBt⟩ := test
  intro w hw s hs close δ hδ hδε z
  let W := spatialSpace D S k
  let T := transverseSpace D S θ k
  let U := transverseSpace D S (rawPhase g hw) k
  let p := Real.sqrt (2*s) • rawPhase g hw
  have hd : ‖p-θ‖ ≤ C*ε := by
    change ‖Real.sqrt (2*s) • rawPhase g hw-CoulombNullity.phase g h sq‖ ≤ _
    rw [scaled_phase g sq]
    exact (phaseDist sq.1 r hw s).trans (mul_le_mul_of_nonneg_left close cx.le)
  have free : w.spinor ≠ 0 := by
    intro zero
    have rz : rawPhase g hw = 0 := by
      apply field_injective g
      funext y
      change ((0 : Fin 3 → ℝ),Complex.I • w.spinor y,(0:ℝ)) = (0,0,0)
      rw [zero]; simp
    have p₀ : p = 0 := by dsimp only [p]; rw [rz,smul_zero]
    rw [p₀,zero_sub,norm_neg,mass] at hd
    exact (not_le_of_gt (half_lt_self nx)) (hd.trans eX)
  let H := operator g hw s 1
  have pert (v : Domain g) : ‖H v-B v‖ ≤ K*ε*(‖v‖+‖B v‖) :=
    (changeH hq unit hw s v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left close hk₀)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have count (σ : ℝ) (hσ : |σ| ≤ ε) :
      below (compression (shiftedOperator g hw s 1 σ) U) 0 = below (compression B T) 0 := by
    let J := shiftedOperator g hw s 1 σ
    have sym := shifted_symmetric g hw s 1 σ
    have rel (v : T) : ‖J v-B v‖ ≤ b*(‖(v:Domain g)‖+‖B v‖) :=
      (shifted_change B H hε.le hσ pert v).trans (mul_le_mul_of_nonneg_right ek
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    obtain ⟨center,low⟩ := stable_compression T B J (operator_symmetric g sq.1 r 1) sym gx inv rel
    have Jt : ‖J t‖ ≤ L := by
      have near := changeH hq unit hw s t
      have hb₁ : ‖H t-B t‖ ≤ K*(X+Y) := by
        calc
          _ ≤ K*coefficientDistance g sq.1 r hw s*(‖t‖+‖B t‖) := near
          _ ≤ K*1*(X+Y) := mul_le_mul (mul_le_mul_of_nonneg_left (close.trans e₁) hk₀)
            (add_le_add ht₀ hBt) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
          _ = _ := by ring
      have hs₁ := mul_le_mul (hσ.trans e₁) ht₀ (norm_nonneg t) zero_le_one
      have bound := norm_add_le (H t) (σ • t)
      rw [norm_smul,Real.norm_eq_abs] at bound
      change ‖H t+σ • t‖ ≤ K*(X+Y)+Y+X
      linarith only [bound,norm_le_norm_sub_add (H t) (B t),hb₁,hBt,hs₁]
    have tilt := moving W p θ t ht hm₀ ht₀ (hd.trans eρ) J sym Jt low
    exact (rescaled_phase_count g (rawPhase g hw) (Real.sqrt (2*s)) (Real.sqrt_pos.mpr (by positivity)).ne' J 0).trans
      (tilt.trans center)
  have eq := degree_band_iff g hw s δ k z
  dsimp only at eq
  rw [ite_eq_right free,count δ (by rwa [abs_of_pos hδ]),count (-δ) (by rwa [abs_neg,abs_of_pos hδ])] at eq
  rw [eq]
  let ref := below (compression (D).op W) 0
  let center := below (compression B T) 0
  change (ref-1-center ≤ z ∧ z ≤ ref-1-center) ↔ z = j
  change j = ref-center-1 at normGrade
  omega

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge
