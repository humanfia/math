import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPotentialCores
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreDensity
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.UnifiedPacketGraph
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GraphHiddenFloor

/-! Original-parent hidden regularity on whole original safe cores.
Only the original quadratic enters these estimates; polynomial potentials
have identically zero hidden derivative and require no new hypothesis. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalHiddenCores

open MeasureTheory Set Metric MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing

noncomputable section
set_option autoImplicit false

/-- A point on an arbitrary actual core graph has the original physical
base. Its hidden coordinate alone changes in the polynomial evaluation. -/
theorem core_signal_at_original {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hframe : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (Q S : Poly)
    (c : Base) {r : ℝ} (hr : 0 < r) (σ : ℝ) (z : Incidence) :
    coreSheetSignal Q (unitNativeTest p b 1 S) c r σ
      (quarterNativePoint p b hframe hκ c r z) =
      eval (Function.update (point z.1 z.2) 3
        (realCoreSheet Q c r σ (quarterNativePoint p b hframe hκ c r z))) S := by
  unfold coreSheetSignal
  have hx : c+(4*r) • quarterNativePoint p b hframe hκ c r z=unitBasePoint p b hframe hκ z :=
    nativeCoreCoordinates_inverse c hr.ne' _
  rw [hx]
  change eval (Fin.snoc (originalUnitBaseEncoding p b hframe hκ (basePoint z)) _)
    (unitNativeTest p b 1 S) = _
  rw [eval_unitNativeTest_at_original,inv_one,one_mul]

/-- The WHOLE original fine packet inherits old-parent derivative
bounds after a small correction of the hidden coordinate. -/
theorem old_hidden_bounds_of_near {W m Mp Dp : ℕ} {p : OriginalPath W}
    {N L κ₁ δ₀ σp : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    (old b : Fin p.C) (hw : p.world old=p.world b)
    (hparent : p.counted b ⊆ p.counted old) (hB : 0 < B (p.world b))
    (z : Incidence) (hz : z ∈ p.counted b) (w η : ℝ)
    (hnear : B (p.world b)*|w-point z.1 z.2 3| ≤ η)
    (hgap : 2*p.κ^2*η ≤ delta N (p.r (p.lev old))) :
    B (p.world b)/(2*p.κ) ≤
      |eval (Function.update (point z.1 z.2) 3 w) (pderiv (3 : Fin 4) (p.test old))| ∧
    |eval (Function.update (point z.1 z.2) 3 w) (pderiv (3 : Fin 4) (p.test old))| ≤
      2*p.κ*B (p.world b) := by
  have hs := hp.counted_support old z (hparent hz)
  have hwhole := ((hp.chart old).2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  have hfirst := hs.2.2.2
  have hceil := hwhole.2.2.1
  have hsecond := hwhole.2.2.2
  rw [hw] at hfirst hceil hsecond
  exact hidden_partial_bounds_of_near (p.test old) (hp.chart old).2.2.2.2.1 (point z.1 z.2) w
    hB hp.one_le_slack (Submission.Lib.K4XInterface.gδ_pos _ _) hfirst hceil hsecond hnear hgap

/-- The actual root/affine-center curvature split has a uniform old
hidden floor on every original reference incidence. -/
theorem packet_core_old_hidden_bounds {W m Mp Dp : ℕ} {p : OriginalPath W}
    {N L κ₁ δ₀ σp : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    (old b : Fin p.C) (hw : p.world old=p.world b)
    (hparent : p.counted b ⊆ p.counted old) (hB : 0 < B (p.world b))
    (c : Base) {r σ : ℝ} (hr : 0 < r) (z : Incidence) (hz : z ∈ p.counted b)
    (hsign : packetCoreSign p b N (B (p.world b)) z=σ)
    (hgap : 2*p.κ^2*(packetCoreNear p.κ*delta N (p.r (p.lev b))) ≤
      delta N (p.r (p.lev old))) :
    let x := quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z
    B (p.world b)/(2*p.κ) ≤
      |coreSheetSignal (packetCoreGraph p b N (B (p.world b)))
        (unitNativeTest p b 1 (pderiv (3 : Fin 4) (p.test old))) c r σ x| ∧
    |coreSheetSignal (packetCoreGraph p b N (B (p.world b)))
        (unitNativeTest p b 1 (pderiv (3 : Fin 4) (p.test old))) c r σ x| ≤ 2*p.κ*B (p.world b) := by
  have hn := original_reference_near_packet_core hp b hB c hr z hz hsign
  have hn' : B (p.world b)*|realCoreSheet (packetCoreGraph p b N (B (p.world b))) c r σ
      (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z)-
        point z.1 z.2 3| ≤ packetCoreNear p.κ*delta N (p.r (p.lev b)) := by
    rw [← mul_sub,abs_mul,abs_of_pos hB,abs_sub_comm] at hn
    exact hn
  have hb := old_hidden_bounds_of_near hp old b hw hparent hB z hz _ _ hn' hgap
  dsimp only
  rw [core_signal_at_original p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) _ _ c hr]
  exact hb

/-- A genuine full-reference mark floor and original base cap manufacture
the norming volume used for hidden-floor refinement. The marked law may
already include arbitrary earlier density and derivative cuts. -/
theorem refined_hidden_core_of_reference (Q S : Poly) (hQ : Q.totalDegree ≤ 2)
    (hS : S.totalDegree ≤ 2) (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ^2=1)
    (hpos : DiscPosOn Q c (2*r)) {lam : ℝ} (hlam : 0 < lam)
    (μ : Measure Incidence) (base : Incidence → Base) (hbase : Measurable base)
    (cap ref θ : ENNReal) (href : ref ≠ 0) (hrefTop : ref ≠ ⊤)
    (hcap : μ.map base ≤ (cap*ref) • volume) (hfloor : θ*ref ≤ μ univ)
    {A lo hi t : ℝ} (hA : 2 ≤ A) (hhi : 0 ≤ hi) (hAθ : cap*ENNReal.ofReal A⁻¹ < θ)
    (hbound : ∀ᵐ z ∂μ, base z ∈ closedBall (0 : Base) 1 ∧
      |coreSheetSignal Q S c r σ (base z)/lam| ≤ hi)
    {D J : ℕ} (hjet : JetBound D J) (hD : 578 ≤ D)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1/4) (ht : A^J*hi*(2*t) ≤ lo/2)
    {y : Base} (hy : y ∈ closedBall (0 : Base) (3/2))
    {x₀ : Base} (hx₀ : x₀ ∈ closedBall (0 : Base) 1) (hx₀y : ‖x₀-y‖ ≤ t)
    (hlo : lo ≤ |coreSheetSignal Q S c r σ x₀/lam|) :
    DiscPosOn Q (c+(4*r) • y) (2*(r*t)) ∧
      ∀ x ∈ closedBall (0 : Base) 1,
        lam*(lo/2) ≤ |coreSheetSignal Q S (c+(4*r) • y) (r*t) σ x| ∧
        decide (0 ≤ coreSheetSignal Q S (c+(4*r) • y) (r*t) σ x)=
          decide (0 ≤ coreSheetSignal Q S c r σ x₀) := by
  let V := {x : Base | x ∈ closedBall (0 : Base) 1 ∧ |coreSheetSignal Q S c r σ x/lam| ≤ hi}
  have hext := (coreSheetSignal_first_extensions Q hQ c hr hσ hpos S hS lam hlam.ne').1
  have hV : MeasurableSet V := measurable_algebraic_sublevel hext hi
  have hm : μ.map base V=μ univ := by
    rw [Measure.map_apply hbase hV]
    apply measure_congr
    filter_upwards [hbound] with z hz
    exact propext (iff_true_intro hz)
  have hθ : θ ≤ cap*volume V := by
    apply (ENNReal.mul_le_mul_iff_left href hrefTop).mp
    have hh := hfloor.trans (hm.symm.le.trans (hcap V))
    simpa only [Measure.smul_apply,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using hh
  have hvol : ENNReal.ofReal A⁻¹ ≤ volume V := by
    by_contra hn
    have hh : cap*volume V < θ :=
      (mul_le_mul' le_rfl (lt_of_not_ge hn).le).trans_lt hAθ
    exact (not_lt_of_ge hθ) hh
  exact refined_graph_hidden_floor Q S hQ hS c hr hσ hpos hlam hjet hD hA hhi hV
    (fun _ hx => hx.1) hvol (fun _ hx => hx.2) ht0 ht1 ht hy hx₀ hx₀y hlo

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalHiddenCores
