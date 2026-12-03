import Submission.Obl.FixedPriceTransfer.BernoulliCoordinates
import Submission.Obl.FixedPriceTransfer.FiniteModelLaw

namespace Submission.Obl.FixedPriceTransfer

open MeasureTheory Set Filter
open scoped Topology BigOperators

variable {G Γ V Ω : Type*} [Group G] [Group Γ] [MeasurableSpace Ω]

/-- A finite-model name on the original ambient Bernoulli space. -/
noncomputable def finiteAmbientName (ι : G →* Γ) (σ : G →* Equiv.Perm V)
    (v : V) (z : V → Γ → Ω) : Γ → Ω :=
  ambientName ι (modelName σ v z)

theorem measurable_finiteAmbientName (ι : G →* Γ) (σ : G →* Equiv.Perm V) (v : V) :
    Measurable (finiteAmbientName (Ω := Ω) ι σ v) :=
  (measurable_ambientName ι).comp (measurable_modelName σ v)

/-- Ambient names are exactly equivariant for the subgroup action. -/
theorem finiteAmbientName_equivariant (ι : G →* Γ) (hι : Function.Injective ι)
    (σ : G →* Equiv.Perm V) (v : V) (z : V → Γ → Ω) (q : G) (h : Γ) :
    finiteAmbientName ι σ (σ q⁻¹ v) z h = finiteAmbientName ι σ v z (ι q * h) := by
  simp [finiteAmbientName, ambientName, modelName, cosetCoordinate_mul ι hι,
    cosetRep_mul, mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

/-- Every ambient cylinder has the correct limiting expected frequency in the finite models. -/
theorem tendsto_finiteAmbientName_average (ι : G →* Γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ → ℕ) (σ : (k : ℕ) → G →* Equiv.Perm (Fin (n k)))
    (hn : ∀ k, 0 < n k)
    (hfree : ∀ g : G, g ≠ 1 → Tendsto
      (fun k => (Set.ncard {v : Fin (n k) | σ k g v = v} : ℝ) / (n k : ℝ))
      atTop (nhds 0)) {E : Set (Γ → Ω)}
    (hE : E ∈ measurableCylinders (fun _ : Γ => Ω)) :
    Tendsto (fun k =>
      (∑ v : Fin (n k),
        (Measure.infinitePi (fun _ : Fin (n k) =>
          Measure.infinitePi (fun _ : Γ => P))).real
            (finiteAmbientName ι (σ k) v ⁻¹' E)) / (n k : ℝ))
      atTop (nhds ((Measure.infinitePi (fun _ : Γ => P)).real E)) := by
  have hlim := tendsto_modelName_average_measurableCylinder
    (Measure.infinitePi (fun _ : Γ => P)) n σ hn hfree
    (ambientName_preimage_measurableCylinders ι hE)
  have hmeasure :
      (Measure.infinitePi (fun _ : G => Measure.infinitePi (fun _ : Γ => P))).real
        (ambientName ι ⁻¹' E) = (Measure.infinitePi (fun _ : Γ => P)).real E := by
    unfold Measure.real
    rw [← Measure.map_apply (measurable_ambientName ι)
      (MeasurableSet.of_mem_measurableCylinders hE), ambientName_map_infinitePi]
  rw [hmeasure] at hlim
  exact hlim

end Submission.Obl.FixedPriceTransfer
