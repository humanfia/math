import Submission.Obl.k4_profile_adapted_degree_reduction.SourcePreparation
import Submission.Lib.K4PotentialStripAtlas.OriginalHeavyStateBalls
import Submission.Lib.K4PotentialStripAtlas.TwoGaugeNarrowStates

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialStripAtlas.CoordinateGauges

noncomputable section

/-- The second coordinate gauge is an isometry of real native velocities. -/
theorem dist_swapPlane (x y : P2) : dist (swapPlane x) (swapPlane y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have he : swapPlane x - swapPlane y = swapPlane (x - y) := by
    ext a
    fin_cases a <;> simp [swapPlane]
  rw [he, norm_swapPlane]

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Original angular densities and an actual heavy retained cell give the
ball-cap witness bound in BOTH native coordinate gauges. -/
theorem AtlasData.Valid.native_cell_velocity_balls
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w))
    (b : Fin d.C₂) {velocityMesh radius : ℝ}
    (hmesh : 0 < velocityMesh) (hα : 0 ≤ Nk ^ α)
    (hscale : Nk ^ α * radius ≤ velocityMesh)
    (g : Ob → ENNReal) (hg : Measurable g)
    (hmap : Measure.map (obs (B (γ (d.Χ b))) (δ Nk L)) (originalLaw ν E (γ (d.Χ b))) =
      (volume.prod Measure.count).withDensity g)
    (G : (Ob × (Fin 2 → ℤ)) → ENNReal) (hG : Measurable G)
    (hmapG : Measure.map (fun p : Ev =>
        (obs (B (γ (d.Χ b))) (δ Nk L) p, fun a => ⌊v p.1 a / velocityMesh⌋))
        (originalLaw ν E (γ (d.Χ b))) =
      ((volume.prod Measure.count).prod Measure.count).withDensity G)
    (U V : Set Ev) (baseMesh : ℝ) (state : Fin 3 → ℤ)
    (θ aG ag γcell : ENNReal) (hθ : θ ≠ 0) (hag : ag ≠ 0)
    (hU : U ⊆ d.selectedEvents keep γ H b ∩
      {p | θ ≤ Submission.Lib.K4AngularCharge.labelShare
        (originalLaw ν E (γ (d.Χ b))) (obs (B (γ (d.Χ b))) (δ Nk L))
        (d.selectedEvents keep γ H b) p} ∩
      {p | G (obs (B (γ (d.Χ b))) (δ Nk L) p, fun a => ⌊v p.1 a / velocityMesh⌋) ≤ aG ∧
        ag ≤ g (obs (B (γ (d.Χ b))) (δ Nk L) p)})
    (hV : V ⊆ U ∩ (d.nativeCell T j γ B (δ Nk L) baseMesh b) ⁻¹' {state})
    (points : ℕ) (hsmall : (points : ENNReal) * 9 * ((aG / ag) / θ) ≤ γcell)
    (hheavy : γcell * originalLaw ν E (γ (d.Χ b))
      (d.selectedEvents keep γ H b ∩
        (d.nativeCell T j γ B (δ Nk L) baseMesh b) ⁻¹' {state}) <
        originalLaw ν E (γ (d.Χ b)) V) :
    ∃ cap : ENNReal,
      (∀ i : Fin 2, ∀ center : P2,
        originalLaw ν E (γ (d.Χ b))
          (V ∩ {p | dist (CoarsePlaneAssignments.nativeVelocity
            (Submission.Lib.K4PotentialStripAtlas.NarrowStateCertificates.gaugeFrame
              (d.frameOf T j b) i) p.1) center ≤ radius}) ≤ cap) ∧
      (points : ENNReal) * cap < originalLaw ν E (γ (d.Χ b)) V := by
  let μ := originalLaw ν E (γ (d.Χ b))
  let O := obs (B (γ (d.Χ b))) (δ Nk L)
  let cellSet : Set Ob :=
    (Submission.Lib.K4PotentialStripAtlas.NativeBaseCells.obsCode (d.frameOf T j b) baseMesh) ⁻¹' {state}
  have hcell : MeasurableSet cellSet := (measurableSet_singleton state).preimage
    (Submission.Lib.K4PotentialStripAtlas.NativeBaseCells.measurable_obsCode _ _)
  have hvel : Measurable (fun p : Ev => v p.1) := by
    unfold v
    fun_prop
  have hsize : Submission.Lib.K4PotentialStripAtlas.FrameAlgebra.frameSize (d.Q₂ b) ≤
      Nk ^ α * (d.frameOf T j b).q := by
    simpa only [Submission.Lib.K4PotentialStripAtlas.FrameAlgebra.frameSize, AtlasData.frameOf, div_eq_mul_inv] using (hd.2.2.2.2.2.2.2.2.1 b).2.1.2.2.2.1
  obtain ⟨cap, hcap, hcapmass⟩ :=
    Submission.Lib.K4PotentialStripAtlas.original_heavy_state_velocity_balls
      μ O (Submission.Lib.K4AngularCharge.measurable_gobs _ _) (fun p : Ev => v p.1) hvel
      (volume.prod Measure.count) g hg hmap G hG hmapG hmesh
      (show 0 < (d.frameOf T j b).q by dsimp [AtlasData.frameOf]; positivity)
      (hd.2.2.2.2.2.2.2.2.1 b).2.1.1 hα hsize hscale
      (d.selectedEvents keep γ H b) U V (hd.selectedEvents_measurable keep hH b) cellSet hcell
      θ aG ag γcell hθ hag hU hV points hsmall hheavy
  have hc (center : P2) : μ
      (V ∩ {p | dist (CoarsePlaneAssignments.nativeVelocity (d.frameOf T j b) p.1) center ≤ radius}) ≤ cap := by
    simpa only [CoarsePlaneAssignments.nativeVelocity_eq_packetVelocity, Narrowing.packetVelocity,
      AtlasData.frameOf, v, Submission.Lib.K4XInterface.gv] using hcap center
  refine ⟨cap, ?_, hcapmass⟩
  intro i center
  unfold Submission.Lib.K4PotentialStripAtlas.NarrowStateCertificates.gaugeFrame
  split_ifs
  · exact hc center
  · have he (x : P2) : dist (swapPlane x) center = dist x (swapPlane center) := by
      rw [← dist_swapPlane x (swapPlane center), swapPlane_involutive]
    simpa only [swapFrame_nativeVelocity, he] using hc (swapPlane center)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
