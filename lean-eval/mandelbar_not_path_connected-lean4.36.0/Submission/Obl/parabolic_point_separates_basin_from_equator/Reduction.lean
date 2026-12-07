import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_point_separates_basin_from_equator.Basic
import Submission.Obl.parabolic_point_separates_basin_from_equator.Repelling

open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

lemma characteristic_properties {c z : ℂ}
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hp : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    c ∈ characteristic c z ∧ IsPreconnected (characteristic c z) ∧
      characteristic c z ⊆ filled c \ {z} := by
  obtain ⟨U, hU, hc, -, hconn, -⟩ :=
    Submission.parabolic_characteristic_component_properties c z hi hz hp hd hd2 ht
  change U = characteristic c z at hU
  subst U
  refine ⟨hc, hconn.isPreconnected, fun w hw => ⟨characteristic_subset_filled c z hw, ?_⟩⟩
  intro heq
  exact characteristic_avoids_parabolic hz hd hd2 (heq ▸ hw)

/-- One point of the connected equator determines its component in the punctured filled set. -/
lemma equator_disjoint_of_one_point_excluded {c z : ℂ} {Ψ : ℂ → ℂ} {R x : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hK : equator Ψ R ⊆ filled c) (hx : x < -R)
    (hsep : Ψ (x : ℂ) ∉ connectedComponentIn (filled c \ {z}) c) :
    Disjoint (equator Ψ R) (connectedComponentIn (filled c \ {z}) c) := by
  apply Set.disjoint_left.mpr
  intro w hwE hwC
  apply hsep
  have hsub : equator Ψ R ⊆ filled c \ {z} := by
    intro v hv
    refine ⟨hK hv, fun hvz => ?_⟩
    exact equator_avoids_limit hd hi ht (hvz ▸ hv)
  have hxE : Ψ (x : ℂ) ∈ equator Ψ R := ⟨x, hx, rfl⟩
  have hm := (equator_preconnected hd).subset_connectedComponentIn hwE hsub hxE
  rwa [← connectedComponentIn_eq hwC] at hm

lemma separation_of_one_equator_point_excluded {c z : ℂ} {Ψ : ℂ → ℂ} {R x : ℝ}
    (hc : c ∈ characteristic c z) (hzC : z ∉ characteristic c z)
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hK : equator Ψ R ⊆ filled c) (hx : x < -R)
    (hsep : Ψ (x : ℂ) ∉ connectedComponentIn (filled c \ {z}) c)
    {C : Set ℂ} (hCK : C ⊆ filled c) (hC : IsPreconnected C)
    (hCA : ∃ w, w ∈ C ∧ w ∈ characteristic c z)
    (hCE : ∃ y : ℝ, y < -R ∧ Ψ (y : ℂ) ∈ C) : z ∈ C := by
  apply separation_of_equator_component_exclusion
    (A := characteristic c z) (E := equator Ψ R)
    isPreconnected_connectedComponentIn hc (characteristic_subset_filled c z) hzC
    (equator_disjoint_of_one_point_excluded hd hi ht hK hx hsep) hCK hC hCA
  obtain ⟨y, hy, hCy⟩ := hCE
  exact ⟨Ψ (y : ℂ), hCy, y, hy, rfl⟩

/-- The missing geometric assertion is equivalent to the desired separation conclusion. -/
lemma separation_iff_one_equator_point_excluded {c z : ℂ} {Ψ : ℂ → ℂ} {R x : ℝ}
    (hc : c ∈ characteristic c z) (hzC : z ∉ characteristic c z)
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hK : equator Ψ R ⊆ filled c) (hx : x < -R) :
    (∀ C : Set ℂ, C ⊆ filled c → IsPreconnected C →
      (∃ w, w ∈ C ∧ w ∈ characteristic c z) →
      (∃ y : ℝ, y < -R ∧ Ψ (y : ℂ) ∈ C) → z ∈ C) ↔
      Ψ (x : ℂ) ∉ connectedComponentIn (filled c \ {z}) c := by
  constructor
  · intro h hmem
    let C := connectedComponentIn (filled c \ {z}) c
    have hcK : c ∈ filled c \ {z} :=
      ⟨characteristic_subset_filled c z hc, fun hcz => hzC (hcz ▸ hc)⟩
    have hz := h C ((connectedComponentIn_subset _ _).trans sdiff_subset)
      isPreconnected_connectedComponentIn ⟨c, mem_connectedComponentIn hcK, hc⟩
      ⟨x, hx, hmem⟩
    exact (connectedComponentIn_subset _ _ hz).2 rfl
  · intro h C hCK hC hCA hCE
    exact separation_of_one_equator_point_excluded hc hzC hd hi ht hK hx h hCK hC hCA hCE

end Submission.Obl.parabolic_point_separates_basin_from_equator
