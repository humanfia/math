import Submission.Obl.k4_profile_adapted_degree_reduction.NativeCellBalls

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialStripAtlas.CoordinateGauges
open Submission.Lib.K4PotentialStripAtlas.NarrowStateCertificates

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 3200000 in
/-- All geometry of an actual native state is inherited in both gauges.
Only the positive mesh and equality of the original observation codes enter. -/
theorem AtlasData.Valid.native_state_geometry
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (b : Fin d.C₂)
    {mesh : ℝ} (hmesh : 0 < mesh) (V : Set Ev) (hV : V ⊆ d.F₂ b)
    (hstate : ∀ p ∈ V, ∀ p' ∈ V,
      d.nativeCell T j γ B (δ Nk L) mesh b p =
        d.nativeCell T j γ B (δ Nk L) mesh b p') :
    (∀ p ∈ V, d.nativeTime T j b p ∈ Icc (0 : ℝ) 1) ∧
    (∀ i : Fin 2, ∀ p ∈ V,
      |((gaugeFrame (d.frameOf T j b) i).normTraj p.1).2 3| ≤ 2 * Nk^α ∧
      |((gaugeFrame (d.frameOf T j b) i).normTraj p.1).2 4| ≤ 2 * Nk^α) ∧
    (∀ i : Fin 2, ∀ p ∈ V, ∀ a,
      |TrajectoryPlaneTemplates.nativeBase (gaugeFrame (d.frameOf T j b) i) p.1
        (d.nativeTime T j b p) a| ≤ 2 * Nk^α) ∧
    (∀ i : Fin 2, ∀ p ∈ V, ∀ p' ∈ V, ∀ a,
      |TrajectoryPlaneTemplates.nativeBase (gaugeFrame (d.frameOf T j b) i) p.1
          (d.nativeTime T j b p) a -
        TrajectoryPlaneTemplates.nativeBase (gaugeFrame (d.frameOf T j b) i) p'.1
          (d.nativeTime T j b p') a| ≤ mesh) := by
  let perm : Fin 3 → Fin 3 := ![0, 2, 1]
  have hperm (x : Fin 3 → ℝ) (a : Fin 3) :
      (![x 0, x 2, x 1] : Fin 3 → ℝ) a = x (perm a) := by
    fin_cases a <;> rfl
  have hb (p : Ev) (hp : p ∈ V) := hd.native_event_bounds hN hB hα hj b p (hV hp)
  refine ⟨fun p hp => (hb p hp).1, ?_, ?_, ?_⟩
  · intro i p hp
    by_cases hi : i = 0
    · simpa only [gaugeFrame, ite_eq_left hi] using
        And.intro (hb p hp).2.1 (hb p hp).2.2.1
    · change |CoarsePlaneAssignments.nativeVelocity (gaugeFrame (d.frameOf T j b) i) p.1 0| ≤ _ ∧
        |CoarsePlaneAssignments.nativeVelocity (gaugeFrame (d.frameOf T j b) i) p.1 1| ≤ _
      rw [gaugeFrame, ite_eq_right hi, swapFrame_nativeVelocity]
      simpa only [swapPlane, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        CoarsePlaneAssignments.nativeVelocity] using
        And.intro (hb p hp).2.2.1 (hb p hp).2.1
  · intro i p hp a
    by_cases hi : i = 0
    · simpa only [gaugeFrame, ite_eq_left hi] using (hb p hp).2.2.2 a
    · rw [gaugeFrame, ite_eq_right hi, swapFrame_nativeBase]
      rw [hperm (TrajectoryPlaneTemplates.nativeBase (d.frameOf T j b) p.1 (d.nativeTime T j b p)) a]
      exact (hb p hp).2.2.2 (perm a)
  · intro i p hp p' hp' a
    have hnear := NativeBaseCells.nativeBase_near_of_code_eq (d.frameOf T j b) mesh
      (by dsimp [AtlasData.frameOf]; positivity) hmesh (B (γ (d.Χ b))) (δ Nk L) p p'
      (hstate p hp p' hp')
    have hnear' (a : Fin 3) :
        |TrajectoryPlaneTemplates.nativeBase (d.frameOf T j b) p.1 (d.nativeTime T j b p) a -
          TrajectoryPlaneTemplates.nativeBase (d.frameOf T j b) p'.1 (d.nativeTime T j b p') a| ≤ mesh := by
      simpa only [AtlasData.nativeTime] using hnear a
    by_cases hi : i = 0
    · simpa only [gaugeFrame, ite_eq_left hi] using hnear' a
    · rw [gaugeFrame, ite_eq_right hi, swapFrame_nativeBase, swapFrame_nativeBase]
      rw [hperm (TrajectoryPlaneTemplates.nativeBase (d.frameOf T j b) p.1 (d.nativeTime T j b p)) a]
      rw [hperm (TrajectoryPlaneTemplates.nativeBase (d.frameOf T j b) p'.1 (d.nativeTime T j b p')) a]
      exact hnear' (perm a)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
