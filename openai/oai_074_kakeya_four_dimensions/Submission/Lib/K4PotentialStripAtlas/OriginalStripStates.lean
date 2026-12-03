/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/OriginalStripStates.lean.
   Original-law source/state export; earlier provenance retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4VelocityStrips
import Submission.Lib.K4PotentialStripAtlas.OriginalStateRetention

namespace Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory
open Submission.Lib.K4VelocityStrips
open scoped ENNReal

noncomputable section

def originalNarrowStates {Ω Z : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : Ω → Z) (U : Set Ω)
    (V : Ω → EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (γ : ENNReal) : Set Z :=
  {e | ∃ (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ), ‖n‖ = 1 ∧
    γ * μ (U ∩ q ⁻¹' {e}) < μ ((U ∩ q ⁻¹' {e}) ∩ V ⁻¹' affineStrip n c δ)}

/-- On every original narrow state choose one ACTUALLY heavy strip. Their
countable union keeps the stated fraction of the original narrow-state
mass, while every other state has the literal original strip ceiling. -/
theorem original_narrow_state_selection {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
    (μ : Measure Ω) (q : Ω → Z) (hq : Measurable q) (U : Set Ω) (hU : MeasurableSet U)
    (V : Ω → EuclideanSpace ℝ (Fin 2)) (hV : Measurable V) (δ : ℝ) (γ : ENNReal) :
    let Bad := originalNarrowStates μ q U V δ γ
    ∃ (n : Bad → EuclideanSpace ℝ (Fin 2)) (c : Bad → ℝ) (A : Set Ω),
      (∀ e, ‖n e‖ = 1 ∧
        γ * μ (U ∩ q ⁻¹' {e.val}) <
          μ ((U ∩ q ⁻¹' {e.val}) ∩ V ⁻¹' affineStrip (n e) (c e) δ)) ∧
      MeasurableSet A ∧ A ⊆ U ∩ q ⁻¹' Bad ∧
      A = ⋃ e : Bad, (U ∩ q ⁻¹' {e.val}) ∩ V ⁻¹' affineStrip (n e) (c e) δ ∧
      γ * μ (U ∩ q ⁻¹' Bad) ≤ μ A ∧
      ∀ e ∉ Bad, ∀ (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ), ‖n‖ = 1 →
        μ ((U ∩ q ⁻¹' {e}) ∩ V ⁻¹' affineStrip n c δ) ≤ γ * μ (U ∩ q ⁻¹' {e}) := by
  classical
  dsimp only
  let Bad := originalNarrowStates μ q U V δ γ
  have hw (e : Bad) := e.property
  choose n c hn hheavy using hw
  let A := ⋃ e : Bad, (U ∩ q ⁻¹' {e.val}) ∩ V ⁻¹' affineStrip (n e) (c e) δ
  have hcell (e : Z) : MeasurableSet (q ⁻¹' {e}) := (measurableSet_singleton e).preimage hq
  have hpiece (e : Bad) : MeasurableSet ((U ∩ q ⁻¹' {e.val}) ∩ V ⁻¹' affineStrip (n e) (c e) δ) :=
    (hU.inter (hcell e.val)).inter ((measurableSet_affineStrip _ _ _).preimage hV)
  have hdisj : Pairwise (fun e e' : Bad => Disjoint
      ((U ∩ q ⁻¹' {e.val}) ∩ V ⁻¹' affineStrip (n e) (c e) δ)
      ((U ∩ q ⁻¹' {e'.val}) ∩ V ⁻¹' affineStrip (n e') (c e') δ)) := by
    intro e e' he
    apply Set.disjoint_left.mpr
    intro x hx hx'
    apply he
    exact Subtype.ext ((hx.1.2 : q x = e.val).symm.trans hx'.1.2)
  have hpartition : U ∩ q ⁻¹' Bad = ⋃ e : Bad, U ∩ q ⁻¹' {e.val} := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨q x, hx.2⟩, hx.1, rfl⟩
    · intro hx
      obtain ⟨e, he⟩ := mem_iUnion.mp hx
      exact ⟨he.1, by change q x ∈ Bad; rw [he.2]; exact e.property⟩
  have hpartitionMass : μ (U ∩ q ⁻¹' Bad) = ∑' e : Bad, μ (U ∩ q ⁻¹' {e.val}) := by
    rw [hpartition]
    apply measure_iUnion
    · intro e e' he
      apply Set.disjoint_left.mpr
      intro x hx hx'
      exact he (Subtype.ext ((hx.2 : q x = e.val).symm.trans hx'.2))
    · intro e
      exact hU.inter (hcell e.val)
  refine ⟨n, c, A, (fun e => ⟨hn e, hheavy e⟩), MeasurableSet.iUnion hpiece, ?_, rfl, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, he⟩ := mem_iUnion.mp hx
    exact ⟨he.1.1, by change q x ∈ Bad; rw [he.1.2]; exact e.property⟩
  · rw [hpartitionMass, ← ENNReal.tsum_mul_left]
    have hmass : μ A = ∑' e : Bad,
        μ ((U ∩ q ⁻¹' {e.val}) ∩ V ⁻¹' affineStrip (n e) (c e) δ) :=
      measure_iUnion hdisj hpiece
    rw [hmass]
    exact ENNReal.tsum_le_tsum (fun e => (hheavy e).le)
  · intro e he n0 c0 hn0
    apply le_of_not_gt
    intro hh
    exact he ⟨n0, c0, hn0, hh⟩

end

end Submission.Lib.K4PotentialStripAtlas
