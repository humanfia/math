-- Adapted from this LOT tree, o060/x0158 at 0829e7d, TrialGaugeGap.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGaugeAction
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGaugeProjection
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CofinalGaugeIndex
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.GaugeCorrection

/-! # The regular transverse spectral gap is uniform on a smooth gauge orbit -/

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
local notation "p₀" => S (scalarTest g (contMDiff_const (c := (1 : ℝ))))

omit [T2Space M] [I.Boundaryless] in
theorem tests_scalar (v : Domain g) : tests g hq unit (S v) = S v := by
  apply field_injective g
  funext x
  change ((0 : Fin 3 → ℝ),q x • (0:Spinor),(field g v x).2.2) = _
  rw [smul_zero]
  rfl

theorem tests_scalar_derivative (v : Domain g) : tests g hq unit ((D).op (S v)) = (D).op (S v) := by
  apply field_injective g
  funext x
  change changeVariation (q x) (field g (operator g (reference_solves g 0).1 0 1 (S v)) x) =
    field g (operator g (reference_solves g 0).1 0 1 (S v)) x
  rw [GaugeModes.scalar_image g (reference_solves g 0)]
  change (changeVariation (q x) (gauge g.frame (scaledSpinor 0 (referenceConfig g 0))
    (fun y => (field g v y).2.2) x)) = _
  simp only [changeVariation_apply,Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge.gauge,
    scaledSpinor,referenceConfig,smul_zero]

private theorem scalar_contract (v : Domain g) : ‖S v‖ ≤ ‖v‖ := by
  by_cases hv : S v = 0
  · simpa only [hv,norm_zero] using norm_nonneg v
  have eq := CoulombAction.scalar_symm g v (S v)
  rw [CoulombAction.scalar_idem,real_inner_self_eq_norm_sq] at eq
  have hi := real_inner_le_norm v (S v)
  rw [← eq,pow_two] at hi
  exact le_of_mul_le_mul_right hi (norm_pos_iff.mpr hv)

variable [ConnectedSpace M] {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M}
  (sol : Solves g h r u)

local notation "A" => operator g (And.left sol) r 1

/-- A bounded symmetric correction that vanishes on the scalar columns and
their images has the usual exact scalar index offset on all large windows.
A physical gap of the corrected operator gives one transverse gap on its
whole smooth gauge orbit. -/
theorem corrected_orbit_signature (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0)
    (F : End ℝ (Domain g)) (hF : F.IsSymmetric) {μ b : ℝ} (hμ : 0 ≤ μ)
    (boundF : ∀ v, ‖F v‖ ≤ μ*‖v‖) (scalarF : ∀ v, F (S v) = 0)
    (imageF : ∀ v, F (A (S v)) = 0) (hb : 0 < b) (physical : ∀ v, b*‖v‖ ≤ ‖(A+F) v‖) :
    ∃ η > (0:ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (unit : ∀ x, q x * star (q x) = 1),
      let sq := solves_gaugeChange g hq unit sol
      let U := operator g (And.left sq) r 1 + transport (tests g hq unit) F
      ∀ᶠ k : ℕ in atTop,
        let T := transverseSpace D S (CoulombNullity.phase g h sq) k
        below (compress D k U) 0 = below (compression U T) 0 + (finrank ℝ (scalarSpace D S k) : ℤ) ∧
        ∀ v : T, η*‖v‖ ≤ ‖compression U T v‖ := by
  have hψ := phase_ne_zero g h sol hr irr
  have sqD := GaugeModes.square_commutes (CoulombAction.scalar_symm g) (D).symmetric
    (GaugeModes.scalar_square g (reference_solves g 0))
  have invKer (v : Domain g) (hv : (D).op v = 0) : (D).op (S v) = 0 := by
    have hsq : (D).op ((D).op (S v)) = 0 := by rw [sqD,hv,map_zero,map_zero]
    exact inner_self_eq_zero.mp (by rw [(D).symmetric,hsq,inner_zero_right])
  obtain ⟨C,hC,split⟩ := scalar_gap_split D S (CoulombAction.scalar_symm g) invKer p₀ (ref_constants g)
  obtain ⟨M₀,hM,bound⟩ := path_bound g sol
  have raw := bound 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨L,hL,charts⟩ := scalar_coordinate_bounds D S p₀ (CoulombAction.scalar_idem g _)
    (CoulombAction.scalar_idem g) (scalar_contract g) hC (zero_le_one.trans hM)
    (half_pos (norm_pos_iff.mpr hψ)) split
  let d := b/2
  have hd : 0 < d := half_pos hb
  let η := d/(4*L^2)
  have hη : 0 < η := by dsimp only [η]; have := zero_lt_one.trans_le hL; positivity
  refine ⟨η,hη,?_⟩
  intro q hq unit
  let sq := solves_gaugeChange g hq unit sol
  let B := operator g sq.1 r 1
  let e := tests g hq unit
  have intertwine (v : Domain g) : B (e v) = e (A v) := conjugate g hq unit sol.1 r v
  have scalar (v : Domain g) : B (S v) = e (A (S v)) := by
    rw [← intertwine,show e (S v) = S v from tests_scalar g hq unit v]
  have mass : ‖B p₀‖ = ‖CoulombNullity.phase g h sol‖ := (congrArg norm (scalar _)).trans (e.norm_map _)
  have nz : B p₀ ≠ 0 := norm_ne_zero_iff.mp (mass.trans_ne (norm_ne_zero_iff.mpr hψ))
  have sc (v : Domain g) (sv : S v = v) : ‖B v-(D).op v‖ ≤ M₀*‖v‖ := by
    calc
      _ = ‖e (A v-(D).op v)‖ := by
        rw [map_sub,← sv,scalar,show e ((D).op (S v)) = (D).op (S v) from tests_scalar_derivative g hq unit v]
      _ = _ := e.norm_map _
      _ ≤ _ := raw v
  let Fq := transport e F
  let U := B+Fq
  have hU : U.IsSymmetric := (operator_symmetric g sq.1 r 1).add (transport_symmetric e hF)
  have uc (v : Domain g) : U (S v) = B (S v) := by
    have eq : Fq (S v) = 0 := calc
      _ = Fq (e (S v)) := congrArg Fq (tests_scalar g hq unit v).symm
      _ = 0 := by rw [show Fq (e (S v)) = e (F (S v)) from transport_apply ..,scalarF,map_zero]
    change B (S v)+Fq (S v) = _
    rw [eq,add_zero]
  have ui (v : Domain g) : U (B (S v)) = B (B (S v)) := by
    change B (B (S v))+Fq (B (S v)) = _
    rw [scalar,show Fq (e (A (S v))) = e (F (A (S v))) from transport_apply ..,imageF,map_zero,add_zero]
  have pc : U p₀ = B p₀ := uc _
  have scalarU (v : Domain g) (sv : S v = v) : U v = B v := by rw [← sv,uc]
  have low (v : Domain g) : b*‖v‖ ≤ ‖U v-(0:ℝ) • v‖ := by
    obtain ⟨w,rfl⟩ := e.surjective v
    change b*‖e w‖ ≤ ‖(B (e w)+Fq (e w)) - (0:ℝ) • (e w)‖
    rw [intertwine,show Fq (e w) = e (F w) from transport_apply ..,← map_add,e.norm_map,zero_smul,sub_zero,e.norm_map]
    exact physical w
  have reg : Gap U 0 := by
    intro v hv
    have test := low v
    rw [hv,sub_self,norm_zero] at test
    exact norm_eq_zero.mp ((nonpos_of_mul_nonpos_right test hb).antisymm (norm_nonneg _))
  obtain ⟨P,hP,rough⟩ := path_bound g sq
  have rr : 0 ≤ P+μ := add_nonneg (zero_le_one.trans hP) hμ
  have rough' (v : Domain g) : ‖U v-(D).op v‖ ≤ (P+μ)*‖v‖ := by
    have eq : U v-(D).op v = (B v-(D).op v)+Fq v := by change B v+Fq v-(D).op v = _; abel
    rw [eq,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (rough 1 ⟨zero_le_one,le_rfl⟩ v) (transport_bound e boundF v))
  have gap := gap_on_large_cutoffs D U rr rough' 0 hb low
  have boundJ := cofinal_signature_at D U S hU (CoulombAction.scalar_symm g)
    (CoulombAction.scalar_idem g) (GaugeModes.scalar_orth g (reference_solves g 0)) (ref_invariant g)
    p₀ (CoulombAction.scalar_idem g _) (ref_constant g) (pc.trans_ne nz)
    (fun v sv => by rw [scalarU v sv]; exact scalar_column_difference g sq sv)
    (fun v => by rw [uc,ui]; exact GaugeModes.scalar_square g sq v) rr rough' reg hL hd
    (charts U (fun v sv => by rw [scalarU v sv]; exact sc v sv) (by rw [pc,mass]))
    (by simpa only [zero_smul,sub_zero] using gap)
  filter_upwards [boundJ] with n hn
  let conclusion (z : Domain g) : Prop :=
    let T := transverseSpace D S z n
    below (compress D n U) 0 = below (compression U T) 0 + (finrank ℝ (scalarSpace D S n) : ℤ) ∧
      ∀ v : T, η*‖v‖ ≤ ‖compression U T v‖
  change conclusion (B p₀)
  rw [← pc]
  let T := transverseSpace D S (U p₀) n
  let H₀ := compression U T
  have val : energy H₀ = (energy U).restrict T := by
    ext1 x
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right x (U x)
  have center := hn 0 (fun x => by change |(0:ℝ)| ≤ η*‖x‖^2; rw [abs_zero]; positivity)
  rw [add_zero] at center
  refine ⟨?_,?_⟩
  · rw [compression_count U _ hU]
    exact center
  apply CoulombGap.lower_of_signature_ball H₀ (compression_symmetric U T hU) hη
  intro J hJ
  have eq := (hn J hJ).symm.trans center
  rw [val]
  exact Int.ofNat_inj.mp (add_right_cancel eq)

/-- The same lower bound works for the ordinary phase-transverse compression
at every smooth gauge transform of the center. Each gauge has its own cutoff. -/
theorem orbit_gap (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0) (regular : inGap g r u 1 0) :
    ∃ η > (0:ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (unit : ∀ x, q x * star (q x) = 1),
      let sq := solves_gaugeChange g hq unit sol
      let B := operator g (And.left sq) r 1
      ∀ᶠ k : ℕ in atTop, ∀ v : transverseSpace D S (CoulombNullity.phase g h sq) k,
        η*‖v‖ ≤ ‖compression B _ v‖ := by
  let res := (hessian_resolution_of_weak_eigen g sol.1 r 1
    (fun e _ hv => weakEigen_smooth_rep g r u 1 e sol.1 hv)).some
  obtain ⟨b,hb,physical⟩ := res.gap_lower (operator_symmetric g sol.1 r 1) ((gap_iff g sol.1 r 1 0).mpr regular)
  have zeroSym : (0 : End ℝ (Domain g)).IsSymmetric := by intro v w; simp
  obtain ⟨η,hη,all⟩ := corrected_orbit_signature g sol hr irr 0 zeroSym (μ := 0) le_rfl
    (fun v => by simp) (fun _ => rfl) (fun _ => rfl) hb (fun v => by simpa using physical v)
  refine ⟨η,hη,?_⟩
  intro q hq unit
  have eq : transport (tests g hq unit) 0 = 0 := by ext1 v; simp [transport]
  filter_upwards [all hq unit] with k hk
  simpa only [eq,add_zero] using hk.2

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge
