import Submission.Obl.k4_profile_adapted_degree_reduction.NativePureJets
import Submission.Lib.K4PotentialStripAtlas.OriginalStripStates
import Submission.Obl.k4_physical_parent_potential_candidates.LaneB.StateCore

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas

noncomputable section

/-- Actual Euclidean native base and direction of an original incidence. -/
def AtlasData.nativeBasePoint {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (j : Fin C → ℕ) (b : Fin d.C₂) (p : Ev) : P3 :=
  WithLp.toLp 2 (TrajectoryPlaneTemplates.nativeBase (d.frameOf T j b) p.1 (d.nativeTime T j b p))

def AtlasData.nativeDirection {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (j : Fin C → ℕ) (b : Fin d.C₂) (p : Ev) : P3 :=
  WithLp.toLp 2 (TrajectoryPlaneTemplates.nativeDirection (d.frameOf T j b) p.1)

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1000000 in
/-- Every broad original cell supplies actual seven-event jet witnesses.
The original broad law is unchanged; directions are chosen within each cell,
and no common velocity palette is assumed. -/
theorem AtlasData.Valid.original_broad_source_jets
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (b : Fin d.C₂)
    (U : Set Ev) (hU : MeasurableSet U) (hUF : U ⊆ d.F₂ b)
    {baseMesh stripWidth : ℝ} (hmesh : 0 < baseMesh) (hwidth : 0 < stripWidth)
    (stripShare : ENNReal) (hshare : 686 * stripShare < 1) :
    let μ := originalLaw ν E (γ (d.Χ b))
    let cell := d.nativeCell T j γ B (δ Nk L) baseMesh b
    let vel := fun p : Ev => CoarsePlaneAssignments.nativeVelocity (d.frameOf T j b) p.1
    let Bad := originalNarrowStates μ cell U vel stripWidth stripShare
    ∃ V : Set Ev, MeasurableSet V ∧ V ⊆ U \ cell ⁻¹' Bad ∧
      μ.restrict V = μ.restrict (U \ cell ⁻¹' Bad) ∧
      ∀ p ∈ V, ∃ event : Fin 7 → Ev,
        (∀ i, event i ∈ U ∧ cell (event i) = cell p ∧
          (d.nativeDirection T j b (event i)) 0 = 1 ∧
          ‖d.nativeDirection T j b (event i)‖ ≤ 1 + 4 * Nk^α ∧
          (∀ a, |d.nativeBasePoint T j b (event i) a - d.nativeBasePoint T j b p a| ≤ baseMesh) ∧
          |iteratedFDeriv ℝ 3
            (fun x : P3 => eval (fun a => x a)
              (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b)))
            (d.nativeBasePoint T j b (event i)) (fun _ => d.nativeDirection T j b (event i))| ≤
              pureJetConstant q hq 3 * d.originalFitError Nk r T α e) ∧
        (∀ i i' i'' : Fin 7, i ≠ i' → i ≠ i'' → i' ≠ i'' →
          stripWidth ^ 2 ≤ |Matrix.det (Matrix.of fun a a' : Fin 3 =>
            (![d.nativeDirection T j b (event i), d.nativeDirection T j b (event i'),
              d.nativeDirection T j b (event i'')] a) a')|) := by
  classical
  dsimp only
  let μ := originalLaw ν E (γ (d.Χ b))
  let cell := d.nativeCell T j γ B (δ Nk L) baseMesh b
  let vel := fun p : Ev => CoarsePlaneAssignments.nativeVelocity (d.frameOf T j b) p.1
  let Bad := originalNarrowStates μ cell U vel stripWidth stripShare
  let Good := U \ cell ⁻¹' Bad
  have hcell : Measurable cell := d.nativeCell_measurable T j γ B (δ Nk L) baseMesh b
  have hGood : MeasurableSet Good := hU.diff (hcell ((Set.to_countable Bad).measurableSet))
  have hvel : Measurable vel := by
    simpa only [vel, CoarsePlaneAssignments.nativeVelocity_eq_packetVelocity, Function.comp_def] using
      (Narrowing.continuous_packetVelocity (d.frameOf T j b).q
        (d.frameOf T j b).D (d.frameOf T j b).u).measurable.comp measurable_fst
  have hbreadth (state : Fin 3 → ℤ) (normal : P2) (offset : ℝ) (hn : ‖normal‖ = 1) :
      μ ((Good ∩ cell ⁻¹' {state}) ∩ vel ⁻¹' {x | |inner ℝ normal x - offset| ≤ stripWidth}) ≤
        stripShare * μ (Good ∩ cell ⁻¹' {state}) := by
    by_cases hs : state ∈ Bad
    · have he : Good ∩ cell ⁻¹' {state} = ∅ := by
        ext p
        constructor
        · rintro ⟨hp, hps⟩
          exact hp.2 (by simpa only [mem_preimage, mem_singleton_iff] using hps ▸ hs)
        · exact False.elim
      simp only [he, empty_inter, measure_empty, mul_zero, le_refl]
    · have he : Good ∩ cell ⁻¹' {state} = U ∩ cell ⁻¹' {state} := by
        ext p
        constructor
        · exact fun hp => ⟨hp.1.1, hp.2⟩
        · intro hp
          exact ⟨⟨hp.1, by change cell p ∉ Bad; rwa [hp.2]⟩, hp.2⟩
      rw [he]
      apply le_of_not_gt
      intro hlt
      exact hs ⟨normal, offset, hn, by
        simpa only [Submission.Lib.K4VelocityStrips.affineStrip, real_inner_comm] using hlt⟩
  obtain ⟨V, hVm, hVG, hVe, hwit⟩ :=
    Submission.Obl.k4_physical_parent_potential_candidates.Analytic.exists_seven_state_core
      μ Good hGood (measure_ne_top _ _) cell hcell vel hvel hwidth hshare hbreadth
  refine ⟨V, hVm, hVG, hVe, ?_⟩
  intro p hp
  obtain ⟨event, hevent, hdet⟩ := hwit p hp
  have heventU (i : Fin 7) : event i ∈ U := (hevent i).1.1
  have hpU : p ∈ U := (hVG hp).1
  refine ⟨event, ?_, ?_⟩
  · intro i
    have hi := hd.native_event_bounds hN hB hα hj b (event i) (hUF (heventU i))
    refine ⟨heventU i, (hevent i).2, rfl, ?_, ?_, ?_⟩
    · apply (Narrowing.euclidean_norm_le_sum_abs (d.nativeDirection T j b (event i))).trans
      simpa [Fin.sum_univ_three, AtlasData.nativeDirection,
        TrajectoryPlaneTemplates.nativeDirection, PolynomialOwnRows.lineDirection] using
        (show 1 + |((d.frameOf T j b).normTraj (event i).1).2 3| +
          |((d.frameOf T j b).normTraj (event i).1).2 4| ≤ 1 + 4 * Nk^α by
            linarith [hi.2.1, hi.2.2.1])
    · have hh := NativeBaseCells.nativeBase_near_of_code_eq (d.frameOf T j b) baseMesh
        (by dsimp [AtlasData.frameOf]; positivity) hmesh (B (γ (d.Χ b))) (δ Nk L)
        (event i) p (hevent i).2
      intro a
      simpa only [AtlasData.nativeBasePoint, AtlasData.nativeTime, WithLp.ofLp_toLp] using hh a
    · exact hd.native_pure_jet hq 3 (by norm_num) b (event i).1
        (((hd.2.2.2.2.2.2.2.2.1 b).2.1.2.2.2.2.2.2.2.2.2.2.1 _ (hUF (heventU i))).2.1)
        _ hi.1
  · have hdir (p : Ev) :
        Submission.Obl.k4_physical_parent_potential_candidates.Analytic.GeneralPositionSampling.lift (vel p) =
          d.nativeDirection T j b p := by
      ext a
      fin_cases a <;>
        simp [Submission.Obl.k4_physical_parent_potential_candidates.Analytic.GeneralPositionSampling.lift,
          vel, CoarsePlaneAssignments.nativeVelocity, AtlasData.nativeDirection,
          TrajectoryPlaneTemplates.nativeDirection, PolynomialOwnRows.lineDirection]
    intro i i' i'' hii' hii'' hi'i''
    have h := hdet i i' i'' hii' hii'' hi'i''
    simpa only [Submission.Obl.k4_physical_parent_potential_candidates.Analytic.GeneralPositionSampling.tripleDet,
      hdir] using h

end
end Submission.Obl.k4_profile_adapted_degree_reduction
