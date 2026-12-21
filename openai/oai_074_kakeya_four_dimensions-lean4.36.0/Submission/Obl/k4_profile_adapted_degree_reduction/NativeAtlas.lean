import Submission.Obl.k4_profile_adapted_degree_reduction.SmallTail
import Submission.Lib.K4PotentialStripAtlas.NativeChartBounds
import Submission.Lib.K4PotentialStripAtlas.NativeBaseCells
import Submission.Lib.K4PotentialStripAtlas.OriginalQuadraticRows
import Submission.Lib.K4PotentialStripAtlas.GaugePotentialNorms

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory MvPolynomial Set
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas.Narrowing

noncomputable section

/-- The atlas chart as the accepted native strip interface, with its actual
original world, time block, quadratic test and assignments. -/
def AtlasData.stripParent {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (γ : Fin C → Fin W) (j : Fin C → ℕ) (R : Fin C → Po)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (b : Fin d.C₂) : StripParent W (T d.i) where
  world := γ (d.Χ b)
  timeIndex := ⟨j (d.Χ b), hj b⟩
  center := d.c₂ b
  velocity := d.u₂ b
  frame := d.Q₂ b
  test := R (d.Χ b)
  trajectories := d.A₂ b
  incidences := d.F₂ b

theorem AtlasData.stripParent_frame {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (γ : Fin C → Fin W) (j : Fin C → ℕ) (R : Fin C → Po)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (b : Fin d.C₂) :
    Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement.nativeFrame
      (d.stripParent T γ j R hj b) = d.frameOf T j b := rfl

theorem AtlasData.stripParent_end {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (γ : Fin C → Fin W) (j : Fin C → ℕ) (R : Fin C → Po)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (b : Fin d.C₂) :
    (d.stripParent T γ j R hj b).start + ((2 : ℝ) ^ T d.i)⁻¹ =
      ((j (d.Χ b) : ℝ) + 1) / (2 : ℝ)^T d.i := by
  change (j (d.Χ b) : ℝ) / (2 : ℝ)^T d.i + ((2 : ℝ)^T d.i)⁻¹ = _
  ring

/-- The point in a counted atlas incidence expressed in its real unit clock. -/
def AtlasData.nativeTime {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (j : Fin C → ℕ) (b : Fin d.C₂) (p : Ev) : ℝ :=
  (p.2 - (d.frameOf T j b).t₀) / (d.frameOf T j b).q

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Every atlas witness is a literal valid native parent. -/
theorem AtlasData.Valid.stripParent
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (b : Fin d.C₂) :
    (d.stripParent T γ j R hj b).Valid Nk Mf Df (Nk ^ α) (r d.i) B E := by
  exact Submission.Lib.K4XInterface.gchart_mono (hd.2.2.2.2.2.2.2.2.1 b).2.1 hN
    le_rfl le_rfl (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) α)
    le_rfl (hB _) (fun _ => True.intro)

/-- Actual counted events lie in the signed unit clock, with the native
position and velocity bounds supplied by the whole-block chart. -/
theorem AtlasData.Valid.native_event_bounds
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (b : Fin d.C₂) (p : Ev) (hp : p ∈ d.F₂ b) :
    d.nativeTime T j b p ∈ Icc (0 : ℝ) 1 ∧
    |((d.frameOf T j b).normTraj p.1).2 3| ≤ 2 * Nk^α ∧
    |((d.frameOf T j b).normTraj p.1).2 4| ≤ 2 * Nk^α ∧
    ∀ a, |TrajectoryPlaneTemplates.nativeBase (d.frameOf T j b) p.1
      (d.nativeTime T j b p) a| ≤ 2 * Nk^α := by
  let pb := d.stripParent T γ j R hj b
  have hv := hd.stripParent hN hB hj b
  have hκ : 1 ≤ Nk ^ α := Real.one_le_rpow hN hα
  have hinc := (hv.2.2.2.2.2.2.2.2.2.2.1 p hp)
  have hq : 0 < (d.frameOf T j b).q := by dsimp [AtlasData.frameOf]; positivity
  have ht : p.2 ∈ Icc pb.start (pb.start + ((2 : ℝ)^T d.i)⁻¹) := by
    rw [d.stripParent_end T γ j R hj b]
    exact hinc.2.2.1
  have htF : p.2 ∈ Icc (d.frameOf T j b).t₀
      ((d.frameOf T j b).t₀ + (d.frameOf T j b).q) := ht
  have hτ : d.nativeTime T j b p ∈ Icc (0 : ℝ) 1 := by
    change (p.2 - (d.frameOf T j b).t₀) / (d.frameOf T j b).q ∈ Icc (0 : ℝ) 1
    exact ⟨div_nonneg (sub_nonneg.mpr htF.1) hq.le,
      (div_le_one hq).mpr (by linarith [htF.2])⟩
  have hvel := Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement.chart_native_bounds
    pb hv hκ p.1 hinc.2.1
  have hbase := Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement.chart_native_base_bounds
    pb hv hκ p.1 hinc.2.1 p.2 ht
  exact ⟨hτ, hvel.1, hvel.2.1, hbase⟩

/-- The frozen own-intercept fit supplies genuine quadratic row fits at
every possible normalized counted time. -/
theorem AtlasData.Valid.native_quadratic_rows (degree : ℕ) (hdegree : 2 ≤ degree) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀
      (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df degree α e C lev γ j R A F H),
      ∀ b : Fin d.C₂, ∀ l ∈ d.A₂ b, ∀ τ ∈ Icc (0 : ℝ) 1,
      ∃ fit : Polynomial ℝ, fit.natDegree ≤ 2 ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        |eval (fun a => TrajectoryPlaneTemplates.nativeBase (d.frameOf T j b) l τ a +
            t * TrajectoryPlaneTemplates.nativeDirection (d.frameOf T j b) l a)
            (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b)) - fit.eval t| ≤
          C0 * (Nk ^ α * δ Nk (r d.i + e *
            (Real.log ((2 : ℝ)^T d.i) / Real.log Nk))) := by
  obtain ⟨C0, hC0, hrows⟩ :=
    Submission.Lib.K4PotentialStripAtlas.OriginalQuadraticRows.normalized_quadratic_fit degree hdegree
  refine ⟨C0, hC0, ?_⟩
  intro hd b l hl τ hτ
  have hb := hd.2.2.2.2.2.2.2.2.1 b
  let err := Nk ^ α * δ Nk (r d.i + e * (Real.log ((2 : ℝ)^T d.i) / Real.log Nk))
  have hfit : ∀ t ∈ Icc (d.frameOf T j b).t₀
      ((d.frameOf T j b).t₀ + (d.frameOf T j b).q),
      |eval (point l t) (R (d.Χ b)) - eval (fun a : Fin 3 => point l t a.castSucc) (d.P₂ b) -
        (eval (point l (d.frameOf T j b).t₀) (R (d.Χ b)) -
          eval (fun a : Fin 3 => point l (d.frameOf T j b).t₀ a.castSucc) (d.P₂ b))| ≤ err := by
    intro t ht
    have hend : (d.frameOf T j b).t₀ + (d.frameOf T j b).q =
        ((j (d.Χ b) : ℝ) + 1) / (2 : ℝ)^T d.i := by
      dsimp only [AtlasData.frameOf]
      ring
    rw [hend] at ht
    exact hb.2.2.2.2.2.2.2.2 l hl t ht
  have herr0 : 0 ≤ err := (abs_nonneg _).trans
    (hfit (d.frameOf T j b).t₀ ⟨le_rfl, le_add_of_nonneg_right (by
      dsimp [AtlasData.frameOf]
      positivity)⟩)
  exact hrows (d.frameOf T j b) (by dsimp [AtlasData.frameOf]; positivity)
    (isUnit_iff_ne_zero.mpr hb.2.1.1) (R (d.Χ b)) (d.P₂ b)
    hb.2.1.2.2.2.2.1 hb.2.2.2.2.2.2.1 l _ err
    herr0 hfit τ hτ

end
end Submission.Obl.k4_profile_adapted_degree_reduction
