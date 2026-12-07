import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.SecondIterate
import Submission.Obl.normalized_fatou_coordinates_five.Main

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_characteristic_component_properties

/-- The basin for a specified iterate, before taking its interior. -/
def basin (F : ℂ → ℂ) (z : ℂ) : Set ℂ :=
  {w | Tendsto (fun n : ℕ => F^[n] w) atTop (𝓝 z)}

lemma iterate_mem_basin_iff (F : ℂ → ℂ) (z w : ℂ) (k : ℕ) :
    F^[k] w ∈ basin F z ↔ w ∈ basin F z := by
  change Tendsto (fun n : ℕ => F^[n] (F^[k] w)) atTop (𝓝 z) ↔
    Tendsto (fun n : ℕ => F^[n] w) atTop (𝓝 z)
  simpa only [Function.iterate_add_apply] using
    (tendsto_add_atTop_iff_nat k (f := fun n : ℕ => F^[n] w) (l := 𝓝 z))

lemma preimage_basin (F : ℂ → ℂ) (z : ℂ) (k : ℕ) :
    F^[k] ⁻¹' basin F z = basin F z := by
  ext w
  exact iterate_mem_basin_iff F z w k

lemma mem_interior_basin_of_iterate {F : ℂ → ℂ} {z w : ℂ}
    (hF : Continuous F) (k : ℕ) (hw : F^[k] w ∈ interior (basin F z)) :
    w ∈ interior (basin F z) := by
  refine mem_interior.mpr ⟨F^[k] ⁻¹' interior (basin F z), ?_,
    isOpen_interior.preimage (hF.iterate k), hw⟩
  intro v hv
  exact (iterate_mem_basin_iff F z v k).mp (interior_subset hv)

lemma mapsTo_interior_basin {F : ℂ → ℂ} {z : ℂ} (hF : IsOpenMap F) :
    MapsTo F (interior (basin F z)) (interior (basin F z)) := by
  intro w hw
  refine mem_interior.mpr ⟨F '' interior (basin F z), ?_, hF _ isOpen_interior,
    mem_image_of_mem F hw⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (iterate_mem_basin_iff F z v 1).mpr (interior_subset hv)

lemma mapsTo_component_of_return_mem {F : ℂ → ℂ} {z w : ℂ}
    (hF : Continuous F) (ho : IsOpenMap F) (hw : w ∈ interior (basin F z))
    (hr : F w ∈ connectedComponentIn (interior (basin F z)) w) :
    MapsTo F (connectedComponentIn (interior (basin F z)) w)
      (connectedComponentIn (interior (basin F z)) w) := by
  have hsub : F '' connectedComponentIn (interior (basin F z)) w ⊆
      connectedComponentIn (interior (basin F z)) (F w) :=
    (isPreconnected_connectedComponentIn.image F hF.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem F (mem_connectedComponentIn hw))
      (by rintro _ ⟨v, hv, rfl⟩
          exact mapsTo_interior_basin ho (connectedComponentIn_subset _ _ hv))
  rw [← connectedComponentIn_eq hr] at hsub
  exact mapsTo_iff_image_subset.mpr hsub

lemma limit_mem_closure_of_mapsTo {F : ℂ → ℂ} {z w : ℂ} {U : Set ℂ}
    (hw : w ∈ U) (hU : MapsTo F U U) (ht : w ∈ basin F z) : z ∈ closure U :=
  mem_closure_of_tendsto ht (Eventually.of_forall fun n => hU.iterate n hw)

/-- The tenth iterate, as a holomorphic return map. -/
def returnMap (c : ℂ) : ℂ → ℂ := (Tantibar c)^[10]

lemma returnMap_iterate (c : ℂ) (n : ℕ) : (returnMap c)^[n] = (Tantibar c)^[10 * n] :=
  (Function.iterate_mul (Tantibar c) 10 n).symm

lemma basin_returnMap (c z : ℂ) :
    basin (returnMap c) z =
      {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)} := by
  simp only [basin, returnMap_iterate]

lemma continuous_tantibar (c : ℂ) : Continuous (Tantibar c) :=
  (Complex.continuous_conj.pow 2).add continuous_const

lemma continuous_returnMap (c : ℂ) : Continuous (returnMap c) :=
  (continuous_tantibar c).iterate 10

lemma differentiable_returnMap (c : ℂ) : Differentiable ℂ (returnMap c) := by
  obtain ⟨Q, hQ⟩ := normalized_fatou_coordinates_five.exists_Q c
  rw [returnMap, normalized_fatou_coordinates_five.iterate_ten_eq hQ]
  exact Polynomial.differentiable _

lemma critical_value_mem_interior {c z : ℂ}
    (h_inj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (h_fix : (Tantibar c)^[5] z = z)
    (h_d1 : deriv ((Tantibar c)^[10]) z = 1)
    (h_d2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (h_tend : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    c ∈ interior (basin (returnMap c) z) := by
  obtain ⟨⟨Φ, P, hPo, hPc, hPm, hPt, hΦd, hΦi, hΦeq, hΦsur, hPe⟩, _⟩ :=
    normalized_fatou_coordinates_five.main_theorem c z h_inj h_fix h_d1 h_d2 h_tend
  obtain ⟨n, hn⟩ := hPe.exists
  apply mem_interior_basin_of_iterate (continuous_returnMap c) n
  rw [returnMap_iterate]
  refine (interior_maximal ?_ hPo) hn
  intro w hw
  rw [basin_returnMap]
  exact hPt w hw

end Submission.Obl.parabolic_characteristic_component_properties
