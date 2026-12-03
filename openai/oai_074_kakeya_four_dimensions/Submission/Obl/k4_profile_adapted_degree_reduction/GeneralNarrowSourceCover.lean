import Submission.Obl.k4_profile_adapted_degree_reduction.NarrowStateCertificates
import Submission.Lib.K4PotentialStripAtlas.OriginalStripStates
import Submission.Obl.k4_profile_adapted_degree_reduction.SourceCellBalls

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialStripAtlas.NarrowStateCertificates

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1000000 in
/-- Selecting genuinely heavy strips in actual original native states gives
a measurable covered source. Every covering certificate describes the whole
original line, while every complementary state has its literal strip ceiling. -/
theorem AtlasData.Valid.original_narrow_source_cover_from_source
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    (b : Fin d.C₂) (Source : Set Ev) (hSource : MeasurableSet Source)
    (hSourceF : Source ⊆ d.F₂ b)
    {velocityMesh baseMesh stripWidth sep Krow Kround : ℝ} {n : ℕ}
    (hvelocityMesh : 0 < velocityMesh) (hbaseMesh : 0 < baseMesh)
    (hstripWidth : 0 ≤ stripWidth) (hn : 0 < n)
    (hKrow : 1 ≤ Krow) (hKround : 1 ≤ Kround) (hrow : 4 * Nk^α ≤ Krow)
    (hsmall : 2 * (baseMesh + 4 * stripWidth + 4 * Nk^α * (n : ℝ)⁻¹) ≤ 1)
    (hsep : Krow⁻¹ ≤ sep) (hscale : Nk^α * (2 * stripWidth + 2 * sep) ≤ velocityMesh)
    (g : Ob → ENNReal) (hg : Measurable g)
    (hmap : Measure.map (obs (B (γ (d.Χ b))) (δ Nk L)) (originalLaw ν E (γ (d.Χ b))) =
      (volume.prod Measure.count).withDensity g)
    (G : (Ob × (Fin 2 → ℤ)) → ENNReal) (hG : Measurable G)
    (hmapG : Measure.map (fun p : Ev =>
        (obs (B (γ (d.Χ b))) (δ Nk L) p, fun a => ⌊v p.1 a / velocityMesh⌋))
        (originalLaw ν E (γ (d.Χ b))) =
      ((volume.prod Measure.count).prod Measure.count).withDensity G)
    (U : Set Ev) (hUm : MeasurableSet U)
    (θ aG ag stateShare stripShare : ENNReal) (hθ : θ ≠ 0) (hag : ag ≠ 0)
    (hU : U ⊆ Source ∩
      {p | θ ≤ Submission.Lib.K4AngularCharge.labelShare
        (originalLaw ν E (γ (d.Χ b))) (obs (B (γ (d.Χ b))) (δ Nk L))
        (Source) p} ∩
      {p | G (obs (B (γ (d.Χ b))) (δ Nk L) p, fun a => ⌊v p.1 a / velocityMesh⌋) ≤ aG ∧
        ag ≤ g (obs (B (γ (d.Χ b))) (δ Nk L) p)})
    (hstate : ∀ p ∈ U,
      stateShare * originalLaw ν E (γ (d.Χ b))
        (Source ∩
          (d.nativeCell T j γ B (δ Nk L) baseMesh b) ⁻¹'
            {d.nativeCell T j γ B (δ Nk L) baseMesh b p}) ≤
      originalLaw ν E (γ (d.Χ b))
        (U ∩ (d.nativeCell T j γ B (δ Nk L) baseMesh b) ⁻¹'
          {d.nativeCell T j γ B (δ Nk L) baseMesh b p}))
    (hballBudget : ((q + 1 : ℕ) : ENNReal) * 9 * ((aG / ag) / θ) ≤ stripShare * stateShare) :
    let μ := originalLaw ν E (γ (d.Χ b))
    let cell := d.nativeCell T j γ B (δ Nk L) baseMesh b
    let vel := fun p : Ev => CoarsePlaneAssignments.nativeVelocity (d.frameOf T j b) p.1
    let Bad := originalNarrowStates μ cell U vel stripWidth stripShare
    ∃ V : Set Ev, MeasurableSet V ∧ V ⊆ U ∧
      stripShare * μ (U ∩ cell ⁻¹' Bad) ≤ μ V ∧
      (∀ p ∈ V, ∃ i : Fin 2, ∃ c ∈ FiniteSlopePalette.codeRange Kround (2 * Nk^α),
        p.1 ∈ CoarsePlaneAssignments.assignment (gaugeFrame (d.frameOf T j b) i)
          (d.nativePotential T j b i) q (FiniteSlopePalette.slope n)
          (d.narrowError q hq Nk α e r T j Krow baseMesh stripWidth n b) Kround c) ∧
      ∀ state ∉ Bad, ∀ (normal : P2) (offset : ℝ), ‖normal‖ = 1 →
        μ ((U ∩ cell ⁻¹' {state}) ∩ vel ⁻¹'
          Submission.Lib.K4VelocityStrips.affineStrip normal offset stripWidth) ≤
            stripShare * μ (U ∩ cell ⁻¹' {state}) := by
  classical
  dsimp only
  let μ := originalLaw ν E (γ (d.Χ b))
  let cell := d.nativeCell T j γ B (δ Nk L) baseMesh b
  let vel := fun p : Ev => CoarsePlaneAssignments.nativeVelocity (d.frameOf T j b) p.1
  let Bad := originalNarrowStates μ cell U vel stripWidth stripShare
  have hcell : Measurable cell := d.nativeCell_measurable T j γ B (δ Nk L) baseMesh b
  have hvel : Measurable vel := by
    simpa only [vel, CoarsePlaneAssignments.nativeVelocity_eq_packetVelocity, Function.comp_def] using
      (Narrowing.continuous_packetVelocity (d.frameOf T j b).q
        (d.frameOf T j b).D (d.frameOf T j b).u).measurable.comp measurable_fst
  obtain ⟨normals, offsets, V, hstrip, hVm, hVU, hVeq, hVmass, hgood⟩ :=
    original_narrow_state_selection μ cell hcell U hUm vel hvel stripWidth stripShare
  let piece (state : Bad) : Set Ev := (U ∩ cell ⁻¹' {state.val}) ∩ vel ⁻¹'
    Submission.Lib.K4VelocityStrips.affineStrip (normals state) (offsets state) stripWidth
  have hcert (state : Bad) : ∃ i : Fin 2, ∀ p ∈ piece state,
      ∃ c ∈ FiniteSlopePalette.codeRange Kround (2 * Nk^α),
        p.1 ∈ CoarsePlaneAssignments.assignment (gaugeFrame (d.frameOf T j b) i)
          (d.nativePotential T j b i) q (FiniteSlopePalette.slope n)
          (d.narrowError q hq Nk α e r T j Krow baseMesh stripWidth n b) Kround c := by
    have hheavy := (hstrip state).2
    have hnonempty : (piece state).Nonempty := by
      by_contra hempty
      have hz : μ (piece state) = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty]
      exact (not_lt_of_ge (zero_le)) (hz ▸ hheavy)
    obtain ⟨p0, hp0⟩ := hnonempty
    have hf := hstate p0 hp0.1.1
    have hcode : cell p0 = state.val := hp0.1.2
    change stateShare * μ (Source ∩ cell ⁻¹' {cell p0}) ≤
      μ (U ∩ cell ⁻¹' {cell p0}) at hf
    rw [hcode] at hf
    have hheavy' : (stripShare * stateShare) *
        μ (Source ∩ cell ⁻¹' {state.val}) < μ (piece state) := by
      calc
        _ = stripShare * (stateShare * μ (Source ∩ cell ⁻¹' {state.val})) :=
          mul_assoc _ _ _
        _ ≤ stripShare * μ (U ∩ cell ⁻¹' {state.val}) := mul_le_mul' le_rfl hf
        _ < _ := hheavy
    obtain ⟨cap, hcap, hcapmass⟩ := hd.native_cell_velocity_balls_from_source b Source hSource hvelocityMesh
      (Real.rpow_nonneg (by linarith) _) hscale g hg hmap G hG hmapG U (piece state)
      baseMesh state.val θ aG ag (stripShare * stateShare) hθ hag hU
      (fun _ hp => hp.1) (q + 1) hballBudget hheavy'
    apply hd.narrow_state_certificate hq hN hB hα hj b (piece state)
      (fun _ hp => hSourceF (hU hp.1.1).1.1) hbaseMesh hstripWidth hn hKrow hKround hrow hsmall hsep
      (fun p hp p' hp' => hp.1.2.trans hp'.1.2.symm) cap hcap hcapmass
      (normals state) (offsets state) (hstrip state).1
    intro p hp
    exact hp.2
  refine ⟨V, hVm, fun p hp => (hVU hp).1, hVmass, ?_, hgood⟩
  intro p hp
  rw [hVeq] at hp
  obtain ⟨state, hs⟩ := mem_iUnion.mp hp
  obtain ⟨i, hi⟩ := hcert state
  obtain ⟨c, hc, hline⟩ := hi p hs
  exact ⟨i, c, hc, hline⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
