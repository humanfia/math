import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.QuarterCoreMass
import Submission.Obl.k4_physical_parent_potential_candidates.Analytic.RobustTests

/-!
# Algebraic critical-region deletion against full original references

Norming is applied before splitting into small intercept classes. An anchor for one actual
algebraic derivative forces its low-value region to have small ordinary base volume. The
inherited original packet ceiling turns this into a loss against the FULL original reference.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Contraposition of the GIVEN dense-jet hypothesis at order zero. -/
theorem algebraic_sublevel_volume_lt {D J : ℕ} (hjet : JetBound D J)
    {f : Base → ℝ} (hext : AlgebraicExtension D f) {A ε : ℝ}
    (hA : 2 ≤ A) (hε : 0 ≤ ε) {V : Set Base} (hV : MeasurableSet V)
    (hsub : V ⊆ Metric.closedBall (0 : Base) 1) (hsmall : ∀ x ∈ V, |f x| ≤ ε)
    {x₀ : Base} (hx₀ : x₀ ∈ Metric.closedBall (0 : Base) 2)
    (hanchor : A ^ J * ε < |f x₀|) :
    volume V < ENNReal.ofReal A⁻¹ := by
  by_contra hmass
  have hh := (hjet A hA f hext).1 V ε hV hsub (le_of_not_gt hmass) hε hsmall
    0 (by decide) x₀ hx₀
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hh
  exact (not_lt_of_ge hh) hanchor

/-- The literal sublevel region is measurable although its algebraic function is only
known to be smooth on the complex extension's real ball. -/
theorem measurable_algebraic_sublevel {D : ℕ} {f : Base → ℝ}
    (hext : AlgebraicExtension D f) (ε : ℝ) :
    MeasurableSet {x : Base | x ∈ Metric.closedBall (0 : Base) 1 ∧ |f x| ≤ ε} := by
  have hex : Submission.Obl.k4_physical_parent_potential_candidates.Analytic.HasRealExtension D f :=
    hext
  have hc : ContinuousOn f (Metric.closedBall (0 : Base) 1) :=
    hex.contDiffOn.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 4))
  exact (hc.abs.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic).measurableSet

/-- Any actual encoded source with an original-reference ceiling inherits the small-volume
bill. The denominator is the displayed reference, never the selected class mass. -/
theorem original_reference_sublevel_mass_le {X : Type*} [MeasurableSpace X]
    {D J : ℕ} (hjet : JetBound D J) {f : Base → ℝ} (hext : AlgebraicExtension D f)
    (μ : Measure X) (base : X → Base) (hbase : Measurable base) (cap ref : ENNReal)
    (hcap : μ.map base ≤ (cap * ref) • volume) {A ε : ℝ}
    (hA : 2 ≤ A) (hε : 0 ≤ ε)
    {x₀ : Base} (hx₀ : x₀ ∈ Metric.closedBall (0 : Base) 2)
    (hanchor : A ^ J * ε < |f x₀|) :
    μ {z | base z ∈ Metric.closedBall (0 : Base) 1 ∧ |f (base z)| ≤ ε} ≤
      cap * ref * ENNReal.ofReal A⁻¹ := by
  let V := {x : Base | x ∈ Metric.closedBall (0 : Base) 1 ∧ |f x| ≤ ε}
  have hV : MeasurableSet V := measurable_algebraic_sublevel hext ε
  have hvol := algebraic_sublevel_volume_lt hjet hext hA hε hV
    (fun _ hx => hx.1) (fun _ hx => hx.2) hx₀ hanchor
  calc
    _ = μ.map base V := (Measure.map_apply hbase hV).symm
    _ ≤ ((cap * ref) • volume) V := hcap V
    _ = cap * ref * volume V := by rw [Measure.smul_apply, smul_eq_mul]
    _ ≤ _ := mul_le_mul' le_rfl hvol.le

section Actual

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df qd : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df qd α e H)
    {τ loss : ℝ} {U : Finset ℝ}

include hd hp ha in
/-- The ACTUAL prepared original packet source pays the critical-region deletion after a
true native-core zoom. The inherited cap and unchanged full reference are supplied internally. -/
theorem PreparedDensitySource.quarter_critical_mass_le (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L) (μ : Measure Incidence)
    (hμ : μ ≤ q.packetLaw b.2 b.1) (c : Base) {r : ℝ} (hr : 0 < r)
    {D J : ℕ} (hjet : JetBound D J) {f : Base → ℝ} (hext : AlgebraicExtension D f)
    {A ε : ℝ} (hA : 2 ≤ A) (hε : 0 ≤ ε)
    {x₀ : Base} (hx₀ : x₀ ∈ Metric.closedBall (0 : Base) 2)
    (hanchor : A ^ J * ε < |f x₀|) :
    let base := quarterNativePoint p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) c r
    μ {z | base z ∈ Metric.closedBall (0 : Base) 1 ∧ |f (base z)| ≤ ε} ≤
      quarterPacketBaseFactor (d.N k) loss τ p.κ r *
        originalReference p (d.ω k) (d.ν k) b.1 * ENNReal.ofReal A⁻¹ := by
  exact original_reference_sublevel_mass_le hjet hext μ _
    (measurable_quarterNativePoint p b.1 (hp.chart b.1).1 _ c r) _ _
    (q.quarter_packet_cap hd hp ha hloss b hrL μ hμ c hr) hA hε hx₀ hanchor

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
