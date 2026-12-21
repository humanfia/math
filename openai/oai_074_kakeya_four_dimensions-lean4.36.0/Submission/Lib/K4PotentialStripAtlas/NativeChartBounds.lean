/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/NativeChartBounds.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.GlobalTemplateMenus

namespace Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory Narrowing
open Submission.Lib.K4ChartLifting Submission.Lib.K4XInterface

noncomputable section

/-- The actual whole-block chart conditions supply every bounded-coordinate
premise of the global plane decoder. -/
theorem chart_native_bounds {W T M D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set Event} (p : StripParent W T)
    (hp : p.Valid N M D κ depth B E) (hκ : 1 ≤ κ)
    (l : Line) (hl : l ∈ p.trajectories) :
    |((nativeFrame p).normTraj l).2 3| ≤ 2 * κ ∧
    |((nativeFrame p).normTraj l).2 4| ≤ 2 * κ ∧
    ∀ j, |TrajectoryPlaneTemplates.nativeBase (nativeFrame p) l (1 / 2) j| ≤ 2 * κ := by
  let F := nativeFrame p
  have hq : 0 < F.q := by dsimp [F, nativeFrame]; positivity
  have hvel : ‖packetVelocity F.q F.D F.u l‖ ≤ 2 * κ := by
    have hh := gchart_velocity hp hl
    change ‖((2 : ℝ) ^ T)⁻¹ • Matrix.toEuclideanLin p.frame⁻¹ (gv l - p.velocity)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq
    field_simp
  have hv : ‖CoarsePlaneAssignments.nativeVelocity F l‖ ≤ 2 * κ := by
    rw [CoarsePlaneAssignments.nativeVelocity_eq_packetVelocity]
    exact hvel
  have hv0 := (PiLp.norm_apply_le (CoarsePlaneAssignments.nativeVelocity F l) (0 : Fin 2)).trans hv
  have hv1 := (PiLp.norm_apply_le (CoarsePlaneAssignments.nativeVelocity F l) (1 : Fin 2)).trans hv
  refine ⟨hv0, hv1, ?_⟩
  let t := F.t₀ + F.q / 2
  have hτ : (t - F.t₀) / F.q = (1 / 2 : ℝ) := by dsimp only [t]; field_simp; ring
  have ht : t ∈ Icc p.start ((p.timeIndex.val + 1 : ℝ) / (2 : ℝ) ^ T) := by
    have hend : p.start + ((2 : ℝ) ^ T)⁻¹ =
        ((p.timeIndex.val + 1 : ℝ) / (2 : ℝ) ^ T) := by
      simp only [StripParent.start]
      ring
    rw [← hend]
    change t ∈ Icc F.t₀ (F.t₀ + F.q)
    dsimp only [t]
    constructor <;> linarith
  have hpos : ‖packetPosition F.D F.c F.u l t‖ ≤ κ :=
    ((hp.2.2.2.2.2.2.2.2.2.1 l hl).2.2 t ht).1
  have he := PacketBaseDiameter.nativeBase_eq_baseAt F hq.ne' l t
  rw [hτ] at he
  change ∀ j, |TrajectoryPlaneTemplates.nativeBase F l (1 / 2) j| ≤ 2 * κ
  rw [he]
  intro j
  fin_cases j
  · change |(t - F.t₀) / F.q| ≤ 2 * κ
    rw [hτ]
    norm_num
    linarith
  · exact (PiLp.norm_apply_le (packetPosition F.D F.c F.u l t) (0 : Fin 2)).trans
      (by linarith)
  · exact (PiLp.norm_apply_le (packetPosition F.D F.c F.u l t) (1 : Fin 2)).trans
      (by linarith)

/-- Every original time of the whole block has bounded native base,
as needed to transfer the quadratic approximation's own fit. -/
theorem chart_native_base_bounds {W T M D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set Event} (p : StripParent W T)
    (hp : p.Valid N M D κ depth B E) (hκ : 1 ≤ κ)
    (l : Line) (hl : l ∈ p.trajectories) (t : ℝ)
    (ht : t ∈ Icc p.start (p.start + ((2 : ℝ) ^ T)⁻¹)) :
    ∀ j, |TrajectoryPlaneTemplates.nativeBase (nativeFrame p) l
      ((t - p.start) / ((2 : ℝ) ^ T)⁻¹) j| ≤ 2 * κ := by
  let F := nativeFrame p
  have hq : 0 < F.q := by dsimp [F, nativeFrame]; positivity
  have hend : p.start + ((2 : ℝ) ^ T)⁻¹ =
      ((p.timeIndex.val + 1 : ℝ) / (2 : ℝ) ^ T) := by
    simp only [StripParent.start]
    ring
  have ht' := ht
  rw [hend] at ht'
  have hpos : ‖packetPosition F.D F.c F.u l t‖ ≤ κ :=
    ((hp.2.2.2.2.2.2.2.2.2.1 l hl).2.2 t ht').1
  change ∀ j, |TrajectoryPlaneTemplates.nativeBase F l ((t - F.t₀) / F.q) j| ≤ 2 * κ
  rw [PacketBaseDiameter.nativeBase_eq_baseAt F hq.ne']
  intro j
  fin_cases j
  · change |(t - F.t₀) / F.q| ≤ 2 * κ
    have htF : t ∈ Icc F.t₀ (F.t₀ + F.q) := ht
    have hτ : (t - F.t₀) / F.q ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr htF.1) hq.le,
        (div_le_one hq).mpr (by linarith [htF.2])⟩
    rw [abs_of_nonneg hτ.1]
    linarith [hτ.2]
  · exact (PiLp.norm_apply_le (packetPosition F.D F.c F.u l t) (0 : Fin 2)).trans
      (by linarith)
  · exact (PiLp.norm_apply_le (packetPosition F.D F.c F.u l t) (1 : Fin 2)).trans
      (by linarith)

/-- The actual chart predicates alone supply the geometric bounds; the
source S is arbitrary, so this applies equally to deep original packets. -/
theorem global_nearbyPlanes_card_of_valid (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} {W T m M D : ℕ} {N κ depth : ℝ}
      {B : Fin W → ℝ} {E : Fin W → Set Event}
      (p : α → StripParent W T), (∀ b, (p b).Valid N M D κ depth B E) →
      1 ≤ κ → ∀ (P : α → MvPolynomial (Fin 3) ℝ), (∀ b, (P b).totalDegree ≤ q) →
      ∀ (slope : Fin m → ℝ), (∀ i, |slope i| ≤ 1) →
      ∀ (ε : α → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ)) (S : Set Event) (b : α),
      1 ≤ K → 4 * κ ≤ K → 0 ≤ ε b →
      C * K ^ (2 * q * (q + 1)) * (1 + 2 * κ) ^ (2 * q * (q + 1)) * ε b <
        coeffL1 (PlaneTailTransport.higherPart (P b)) →
      (nearbyPlanes p P q slope ε K codes S b).card ≤ 9 * q := by
  obtain ⟨C, hC, hm⟩ := global_nearbyPlanes_card q hq
  refine ⟨C, hC, ?_⟩
  intro α W T m M D N κ depth B E p hp hκ P hP slope hslope ε K codes S b hK hκK hε hlarge
  apply hm p P hP slope hslope ε K (2 * κ) codes S b hK hε (by linarith)
    (by linarith) ?_ hlarge
  intro x hx
  exact chart_native_bounds (p b) (hp b) hκ x.1
    ((hp b).2.2.2.2.2.2.2.2.2.2.1 x hx.1).2.1

end

end Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement

namespace Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory Narrowing CoordinateGauges
open Submission.Lib.K4ChartLifting

noncomputable section

/-- Genuine valid charts supply both gauges' bounds, so every original
terminal or deep parent list increases by at most18q plane labels. -/
theorem global_parentMenu_card_of_valid (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} [DecidableEq α] {W T m M D : ℕ} {N κ depth : ℝ}
      {B : Fin W → ℝ} {E : Fin W → Set Event}
      (p : α → StripParent W T), (∀ b, (p b).Valid N M D κ depth B E) →
      1 ≤ κ → ∀ (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ),
      (∀ b i, (P b i).totalDegree ≤ q) →
      ∀ (slope : Fin m → ℝ), (∀ i, |slope i| ≤ 1) →
      ∀ (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
        (S : Set Event) (oldList : Finset α),
      1 ≤ K → 4 * κ ≤ K →
      (∀ b ∈ oldList, ∀ i : Fin 2, 0 ≤ ε b i) →
      (∀ b ∈ oldList, ∀ i : Fin 2,
        C * K ^ (2 * q * (q + 1)) * (1 + 2 * κ) ^ (2 * q * (q + 1)) * ε b i <
          coeffL1 (PlaneTailTransport.higherPart (P b i))) →
      (parentMenu p P q slope ε K codes S oldList).card ≤ oldList.card * (18 * q) := by
  obtain ⟨C, hC, hm⟩ := global_parentMenu_card q hq
  refine ⟨C, hC, ?_⟩
  intro α inst W T m M D N κ depth B E p hp hκ P hP slope hslope ε K codes S oldList
    hK hκK hε hlarge
  apply hm p P hP slope hslope ε K (2 * κ) codes S oldList hK (by linarith)
    (by linarith) hε ?_ hlarge
  intro b hb i x hx
  have hg := gauge_valid (hp b) i
  exact PlaneTemplateRefinement.chart_native_bounds (gauge (p b) i) hg hκ x.1
    (hg.2.2.2.2.2.2.2.2.2.2.1 x hx.1).2.1

end

end Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
