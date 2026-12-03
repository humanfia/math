import Submission.Obl.br3_forced_root_gap_rate_improvement.NormalGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.StripIntersection
import Submission.Obl.br3_forced_root_gap_rate_improvement.SampleCopies
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open MeasureTheory
open Submission.Lib.BR3PacketAssembly
open Submission.Lib.BR3PacketCut
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

noncomputable def apertureEarlierTime (S : PacketSystem) (r : ℝ) (D : Aperture) : ℝ :=
  TimeBoxes.center (TimeBoxes.exponent S.ε r)
    (D.k / (2 : ℤ) ^ (S.nt - TimeBoxes.exponent S.ε r))

noncomputable def apertureVelocityCenter (C : ℝ) (D : Aperture) : ℂ :=
  (64 * C : ℝ)⁻¹ • planeComplex D.z

noncomputable def aperturePositionCenter (S : PacketSystem) (C r : ℝ) (D : Aperture) : ℂ :=
  (128 * C * S.ε ^ r : ℝ)⁻¹ • (planeComplex D.w +
    (apertureEarlierTime S r D - S.boxCenter D.k) • planeComplex D.z)

theorem gridMidpoint_floor {e u : ℝ} (he : 0 < e) (j : Fin 16)
    (bins : Fin 4 → ℤ) (i : Fin 4) :
    ⌊(twoColumnCoordinates (gridVelocityMidpoint e u j bins)
      (gridPositionMidpoint e u j bins) i - (j : ℕ) / (16 : ℝ) * e ^ u) / e ^ u⌋ = bins i := by
  have hcoord : twoColumnCoordinates (gridVelocityMidpoint e u j bins)
      (gridPositionMidpoint e u j bins) i = shiftedGridMidpoint (e ^ u) j bins i := by
    fin_cases i <;> rfl
  rw [hcoord]
  have heq : (shiftedGridMidpoint (e ^ u) j bins i - (j : ℕ) / (16 : ℝ) * e ^ u) / e ^ u =
      ((bins i : ℝ) + (j : ℕ) / (16 : ℝ) + 1 / 2) * e ^ u / e ^ u - (j : ℕ) / (16 : ℝ) := by
    unfold shiftedGridMidpoint
    field_simp <;> ring
  rw [heq]
  exact shifted_floor_midpoint (Real.rpow_pos_of_pos he _).ne' _ _

namespace ExtendedLaw

/-- The actual conditional two-copy law satisfies the normal-intersection
entropy estimate. Physical compatibility and the literal coarse grid supply
all geometric and reconstruction premises. -/
theorem copied_normal_intersection_entropy
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {T : Type*} {cT : T → ℝ} {VT YT : T → E2} {C r u a d : ℝ}
    (hC : 1 ≤ C) (hrt : r ≤ S.t) (hau : a ≤ u) (hd : 0 ≤ d)
    {j : Fin 16} (M : BufferedMenu S cT VT YT C r u j)
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : ExtendedLaw S D Ω)
    (hshape : ∀ ω, 0 < p.probability ω → a ≤ (D (p.label ω)).a)
    (A : ((Fin M.count × Ω) × Ω) → Prop) [DecidablePred A]
    (hA : 0 < (p.copyLeft (fun ω => M.output (p.site ω))).eventMass A)
    (hangle : ∀ z, A z → S.ε ^ d ≤
      |(apertureFrame (D (p.label z.2)) / apertureFrame (D (p.label z.1.2))).im|) :
    let q := (p.copyLeft (fun ω => M.output (p.site ω))).condition A hA
    conditional (tableMeasure q.probability) (fun z => z.1.1)
      (fun z => (p.label z.1.2, p.label z.2)) ≤
        4 * ((u - a + d) * S.ℓ + Real.log 41) := by
  let coarse := fun ω => M.output (p.site ω)
  let q := (p.copyLeft coarse).condition A hA
  let μ := tableMeasure q.probability
  letI := tableMeasure_probability q.probability q.nonneg q.total
  have hpositive := Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive q.probability q.nonneg
  haveI : Nonempty (Fin M.count) := by
    obtain ⟨z, hz⟩ := hpositive.exists
    exact ⟨z.1.1⟩
  have hfacts (z : (Fin M.count × Ω) × Ω) (hz : 0 < q.probability z) :
      A z ∧ 0 < p.probability z.1.2 ∧ 0 < p.probability z.2 ∧
        M.output (p.site z.1.2) = z.1.1 ∧ M.output (p.site z.2) = z.1.1 := by
    obtain ⟨hAz, hcopy⟩ := (p.copyLeft coarse).condition_support A hA hz
    obtain ⟨hl, hr, hpl, hpr⟩ := p.copy_support coarse hcopy
    exact ⟨hAz, hpl, hpr, hl, hr⟩
  have hb (z : (Fin M.count × Ω) × Ω) (hz : 0 < q.probability z)
      (ω : Ω) (hp : 0 < p.probability ω) (hc : M.output (p.site ω) = z.1.1) :
      |((gridVelocityMidpoint S.ε u j (M.bins z.1.1) - apertureVelocityCenter C (D (p.label ω))) *
        apertureFrame (D (p.label ω))).im| ≤ 3 * S.ε ^ a ∧
      |((gridPositionMidpoint S.ε u j (M.bins z.1.1) - aperturePositionCenter S C r (D (p.label ω))) *
        apertureFrame (D (p.label ω))).im| ≤ 3 * S.ε ^ a := by
    have hD := (p.support ω hp).2.1
    have h := buffered_midpoint_normal_strips hS hC hrt hau M hD (hshape ω hp)
    have ht := M.time_of_compatible hS.1 hS.2.1 hrt hD
    rw [hc] at h ht
    rw [ht] at h
    exact h
  have hknown (z : (Fin M.count × Ω) × Ω) (hz : 0 < q.probability z) :
      M.time z.1.1 = apertureEarlierTime S r (D (p.label z.1.2)) := by
    have hf := hfacts z hz
    have ht := M.time_of_compatible hS.1 hS.2.1 hrt (p.support z.1.2 hf.2.1).2.1
    rwa [hf.2.2.2.1] at ht
  have hl (z : (Fin M.count × Ω) × Ω) (hz : 0 < q.probability z) :=
    hb z hz z.1.2 (hfacts z hz).2.1 (hfacts z hz).2.2.2.1
  have hr (z : (Fin M.count × Ω) × Ω) (hz : 0 < q.probability z) :=
    hb z hz z.2 (hfacts z hz).2.2.1 (hfacts z hz).2.2.2.2
  have hresult := two_column_normal_strip_entropy μ (fun z => z.1.1)
    (fun z => (p.label z.1.2, p.label z.2)) M.bins M.time
    (fun query => apertureEarlierTime S r (D query.1)) M.key_injective
    (fun z => 0 < q.probability z) hpositive hknown
    (fun z => gridVelocityMidpoint S.ε u j (M.bins z.1.1))
    (fun z => gridPositionMidpoint S.ε u j (M.bins z.1.1))
    (fun query => apertureFrame (D query.1)) (fun query => apertureFrame (D query.2))
    (fun query => apertureVelocityCenter C (D query.1))
    (fun query => apertureVelocityCenter C (D query.2))
    (fun query => aperturePositionCenter S C r (D query.1))
    (fun query => aperturePositionCenter S C r (D query.2))
    (fun _ => (j : ℕ) / (16 : ℝ) * S.ε ^ u) hS.1 hS.2.1.le hd (by norm_num)
    (by linarith) (fun _ => apertureFrame_norm _) (fun _ => apertureFrame_norm _)
    (fun z hz => hangle z (hfacts z hz).1)
    (fun z i => (gridMidpoint_floor hS.1 j (M.bins z.1.1) i).symm)
    (fun z hz => (hl z hz).1) (fun z hz => (hr z hz).1)
    (fun z hz => (hl z hz).2) (fun z hz => (hr z hz).2)
  simpa only [μ, q, coarse, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ℓ,
    show (12 : ℝ) * 3 + 5 = 41 by norm_num] using hresult

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
