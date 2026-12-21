import Submission.Obl.k4_profile_adapted_degree_reduction.EngineInput
import Submission.Obl.k4_profile_adapted_degree_reduction.BroadInterfaces

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open Set MeasureTheory MvPolynomial

noncomputable section

theorem BoxEngineInput.carrier_subset_unit {q : ℕ} {a A η : ℝ}
    {b Q₀ P : MvPolynomial (Fin 3) ℝ} (input : BoxEngineInput q a b Q₀ P A η) :
    input.Carrier ⊆ Icc (0 : Fin 3 → ℝ) 1 := by
  have hA0 : 0 < A := by linarith [input.hA]
  intro z hz
  refine ⟨fun i => ?_,fun i => ?_⟩
  · change (0 : ℝ) ≤ z i
    exact (inv_pos.mpr hA0).le.trans (input.hmargin z hz i).1
  · change z i ≤ (1 : ℝ)
    have hh := (input.hmargin z hz i).2
    linarith [inv_pos.mpr hA0]

/-- The two source-law conventions agree on the actual carrier. This
lets the actual factory feed the earlier broad-chart interface directly. -/
theorem BoxEngineInput.to_broad_discovery {q : ℕ} {a A η : ℝ}
    {b Q₀ P : MvPolynomial (Fin 3) ℝ} (input : BoxEngineInput q a b Q₀ P A η)
    (Kc : ℝ) (hKc : input.heightCap ≤ Kc) :
    BoxDiscovery q a b Q₀ P input.Pk A η Kc := by
  have hUnit := input.carrier_subset_unit
  have hLaw E (hE : MeasurableSet E) (hSub : E ⊆ input.Carrier) :
      ((volume : Measure (Fin 3 → ℝ)).restrict (Icc (0 : Fin 3 → ℝ) 1)) E =
        ((volume : Measure (Fin 3 → ℝ)).restrict input.Carrier) E := by
    rw [Measure.restrict_apply hE,Measure.restrict_apply hE,
      inter_eq_left.mpr (hSub.trans hUnit),inter_eq_left.mpr hSub]
  have hSelf :
      ((volume : Measure (Fin 3 → ℝ)).restrict input.Carrier) input.Carrier = volume input.Carrier := by
    rw [Measure.restrict_apply input.measurable,inter_self]
  refine ⟨input.Carrier,input.ξ,input.wit,hUnit,?_,?_,input.hmargin,input.hpoints,
    fun z hz => (input.hheight z hz).trans hKc⟩
  · rw [hLaw input.Carrier input.measurable subset_rfl,hSelf]
    exact input.positive
  · intro E hE
    simpa only [id_eq,preimage_id,hLaw _ (input.measurable.inter hE) inter_subset_left,
      hLaw input.Carrier input.measurable subset_rfl] using input.hcap E hE

theorem BoxEngineInput.to_broad_bounds {q : ℕ} {a A η : ℝ}
    {b Q₀ P : MvPolynomial (Fin 3) ℝ} (input : BoxEngineInput q a b Q₀ P A η)
    (Kc : ℝ) (hb : ∀ m, |b.coeff m| ≤ Kc) (hQ : ∀ m, |Q₀.coeff m| ≤ Kc)
    (hP : ∀ m, |P.coeff m| ≤ Kc) : BoxBounds q a b Q₀ P input.Pk A Kc :=
  ⟨input.hb,input.hQ,input.hP,input.hPk,input.ha,input.hPotential,input.hDisc,
    input.hPkCoeff,input.hPkLarge,hb,hQ,hP⟩

end
end ConicEngine
end Submission.Obl.k4_profile_adapted_degree_reduction
