-- Adapted from: here:o011
import Submission.Lib.OrdinaryResidueCells
import Submission.Lib.PhaseFactorKernel
import Submission.Lib.RetainedColourWeights

namespace Submission.Lib.OrdinaryProjectionModel

open Filter MeasureTheory Set Submission.Lib.RankedDilation Submission.Lib.OrdinaryResidueCells
open Submission.Lib.PhaseFactorKernel
open scoped Topology
noncomputable section

/-- The ordinary phase group retains character roots internally. A root of a
coordinate of modulus d lives in the coordinate of modulus n*d. -/
theorem character_roots_on_ordinary_projection {e : Bool → ℕ → ℕ} {m : Model}
    (hm : m.Realizes e) (γ : ℕ →₀ ℤ) (n : ℕ) (hn : 0 < n) :
    ∃ η : ℕ →₀ ℤ, ∀ z ∈ project m.ordinaryCoordinate '' (m.group : Set Phase),
      n • characterValue η z = characterValue γ z := by
  obtain ⟨res,hcoordinate,_,hcast⟩ := exists_ordinaryResidueProjections hm
  let j (d : ℕ) := n*(d+1)-1
  have hj (d : ℕ) : j d + 1 = n*(d+1) :=
    Nat.sub_add_cancel (Nat.mul_pos hn (Nat.succ_pos d))
  have hdiv (d : ℕ) : d+1 ∣ j d+1 := hj d ▸ dvd_mul_left _ _
  have hphase (z : m.group) (d : ℕ) : n • z.1 (m.ordinaryCoordinate (j d)) =
      z.1 (m.ordinaryCoordinate d) := by
    have h := congrArg ZMod.toAddCircle (hcast d (j d) (hdiv d) z)
    rw [toAddCircle_castHom (hdiv d), hcoordinate, hcoordinate] at h
    rw [hj, Nat.mul_div_cancel _ (Nat.succ_pos d)] at h
    exact h
  refine ⟨γ.mapDomain j, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  let p := project m.ordinaryCoordinate z
  have hroot : n • project j p = p := funext fun d ↦ hphase ⟨z,hz⟩ d
  rw [character_pullback]
  change n • characterValue γ (project j p) = characterValue γ p
  let φ : Phase →+ AddCircle (1:ℝ) := AddMonoidHom.mk' (characterValue γ)
    (Submission.Lib.PhaseFlows.characterValue_add_phase γ)
  exact (map_nsmul φ n (project j p)).symm.trans (congrArg φ hroot)

/-- Keep the empirical scale and rank while projecting all phase data onto the
ordinary coordinates. -/
def ordinaryModel (m : Model) : Model where
  scale := m.scale
  frequency := fun k ↦ project m.ordinaryCoordinate (m.frequency k)
  group := m.group.map (coordinateMap m.ordinaryCoordinate)
  shift := project m.ordinaryCoordinate m.shift
  haar := m.ordinaryHaar
  law := projectLaw m.ordinaryCoordinate m.law
  ordinaryCoordinate := id

theorem realizes_ordinaryModel {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e) :
    (ordinaryModel m).Realizes e := by
  obtain ⟨hscale,ht,hcl,hshift,hmass,hgroup,hhaar,hlim,hcoord,hrate,hbase,hrank,hweak⟩ := hm
  let i := m.ordinaryCoordinate
  let π := project i
  have hc : Continuous π := continuous_pi fun _ ↦ continuous_apply _
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  have hcl' : IsClosed (π '' (m.group : Set Phase)) := (hcl.isCompact.image hc).isClosed
  refine ⟨hscale,ht,hcl',⟨m.shift,hshift,rfl⟩,?_,?_,?_,hc.continuousAt.tendsto.comp hlim,hcoord,?_,
    Submission.Lib.RetainedColourWeights.project_base hbase i,?_,?_⟩
  · exact measure_univ (μ := m.haar.map π)
  · apply (ae_map_iff hc.measurable.aemeasurable hcl'.measurableSet).mpr
    exact hgroup.mono fun z hz ↦ mem_image_of_mem π hz
  · rintro _ ⟨p,hp,rfl⟩
    have h := congrArg (fun ν : Measure Phase ↦ ν.map π) (hhaar p hp)
    rw [Measure.map_map hc.measurable (measurable_const_add _)] at h
    change (m.haar.map π).map (fun q ↦ π p + q) = _
    rw [Measure.map_map (measurable_const_add _) hc.measurable]
    exact h
  · intro γ
    have h := hrate (γ.mapDomain i)
    simp only [character_pullback] at h
    refine ⟨fun ha ↦ h.1 (fun z hz ↦ ha _ ⟨z,hz,rfl⟩), ?_⟩
    rintro ⟨_,⟨z,hz,rfl⟩,hγ⟩
    exact h.2 ⟨z,hz,hγ⟩
  · intro c
    obtain ⟨mass,hpos,hr⟩ := hrank c
    exact ⟨mass,hpos,(Submission.Lib.NormalizedDilation.rankMarginal_map_projectEntry _ i c).trans hr⟩
  · intro test
    let f := Submission.Lib.NormalizedDilation.projectEntry i
    have hf : Continuous f := Submission.Lib.NormalizedDilation.continuous_projectEntry i
    have h := hweak (test.compContinuous ⟨f,hf⟩)
    change Tendsto _ _ (𝓝 (∫ u, test u ∂(m.law : Measure Entry).map f))
    rw [integral_map hf.measurable.aemeasurable test.continuous.aestronglyMeasurable]
    exact h

end
end Submission.Lib.OrdinaryProjectionModel
