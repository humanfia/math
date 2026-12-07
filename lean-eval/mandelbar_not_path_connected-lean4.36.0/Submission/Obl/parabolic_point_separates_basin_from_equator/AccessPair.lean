import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_point_separates_basin_from_equator.AttractingArc
import Submission.Obl.parabolic_point_separates_basin_from_equator.AccessDisjoint
import Submission.Obl.parabolic_point_separates_basin_from_equator.Arc
import Submission.Obl.parabolic_point_separates_basin_from_equator.Basic

open Set Filter Topology Function
open LeanEval.ComplexAnalysis
open scoped unitInterval

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

lemma attracting_region_subset_characteristic {c z : ℂ} {U : Set ℂ}
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hp : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hconv : ∀ w ∈ U,
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z))
    (hcrit : ∀ᶠ n : ℕ in atTop, (Tantibar c)^[10 * n] c ∈ U) :
    U ⊆ characteristic c z := by
  obtain ⟨V, hV, hc, _, _, _, _, hmap⟩ :=
    Submission.parabolic_characteristic_component_properties c z hi hz hp hd hd2 ht
  change V = characteristic c z at hV
  subst V
  obtain ⟨n, hn⟩ := hcrit.exists
  have hnc : (Tantibar c)^[10 * n] c ∈ characteristic c z := by
    rw [Function.iterate_mul]
    exact hmap.iterate n hc
  have hUb : U ⊆ interior
      {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)} :=
    hU.subset_interior_iff.mpr hconv
  change U ⊆ connectedComponentIn _ c
  rw [connectedComponentIn_eq hnc]
  exact hUc.subset_connectedComponentIn hn hUb

lemma invariant_access_pair {c z : ℂ} {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    (hz : (Tantibar c)^[5] z = z)
    (hU : IsOpen U) (hUchar : U ⊆ characteristic c z)
    (hΦd : DifferentiableOn ℂ Φ U) (hΦi : InjOn Φ U)
    (hm : MapsTo ((Tantibar c)^[5]) U U)
    (hconv : ∀ w ∈ U,
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z))
    (hΦeq : ∀ w ∈ U, Φ ((Tantibar c)^[5] w) = starRingEnd ℂ (Φ w) + 1 / 2)
    (hcover : ∃ R : ℝ, ∀ ξ : ℂ, R < ξ.re → ∃ w ∈ U, Φ w = ξ)
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hΨeq : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hE : ∀ x : ℝ, x < -R → Ψ (x : ℂ) ∈ filled c) :
    ∃ (x : ℝ) (α β : C(I, ℂ)), x < -R ∧
      Injective α ∧ Injective β ∧ α 0 = z ∧ β 0 = z ∧
      α 1 ∈ characteristic c z ∧ β 1 = Ψ (x : ℂ) ∧
      range α ⊆ filled c ∧ range β ⊆ filled c ∧
      range α ∩ range β ⊆ {z} ∧
      (∀ᶠ t : I in 𝓝 0, (Tantibar c)^[5] (α t) ∈ range α) ∧
      (∀ᶠ t : I in 𝓝 0, (Tantibar c)^[5] (β t) ∈ range β) := by
  obtain ⟨A, ρ, hρc, hρi, hρU, hρne, hρstep, hρt⟩ :=
    exists_attracting_real_ray hz hU hΦd hΦi hm hconv hΦeq hcover
  let x := -R - 3
  have hx : x < -R := by dsimp [x]; linarith
  have hxdeep : x < -R - 2 := by dsimp [x]; linarith
  have hρfull (t : ℝ) (ht : A ≤ t) :
      (Tantibar c)^[10] (ρ t) = ρ (t + 1) := by
    rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply,
      hρstep t ht, hρstep _ (by linarith)]
    congr 1
    ring
  have hΨfull (t : ℝ) (ht : t ≤ x) :
      (Tantibar c)^[10] (Ψ (t : ℂ)) = Ψ ((t + 1 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using
      repelling_return_step hΨeq (ξ := (t : ℂ)) (ht.trans_lt hxdeep)
  have hΨc : ContinuousOn (fun t : ℝ => Ψ (t : ℂ)) (Icc (x - 1) x) :=
    hΨd.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ ht => ht.2.trans_lt hx)
  obtain ⟨A', hAA', hdisj⟩ := disjoint_opposite_translation_rays hρt hρfull hΨc
    (fun t ht => repelling_ne_limit hΨd hΨi hΨt (ht.2.trans_lt hx)) hΨfull
  have hsub : Ici A' ⊆ Ici A := Ici_subset_Ici.mpr hAA'
  obtain ⟨α, hαi, hα0, hα1, hαr⟩ := exists_attracting_arc
    (hρc.mono hsub) (hρi.mono hsub) (fun _ ht => hρne _ (hAA'.trans ht)) hρt
  obtain ⟨β, hβi, hβ0, hβ1, hβr, hβg⟩ :=
    exists_invariant_equator_arc hz hΨd hΨi hΨt hΨeq hx
  have hzK : z ∈ filled c := (isClosed_filled c).mem_of_tendsto
    (repelling_real_tendsto hΨt)
    (eventually_atBot.mpr ⟨-R - 1, fun y hy => hE y (by linarith)⟩)
  refine ⟨x, α, β, hx, hαi, hβi, hα0, hβ0, ?_, hβ1, ?_, ?_, ?_, ?_, hβg⟩
  · rw [hα1]
    exact hUchar (hρU hAA')
  · rw [hαr]
    rintro w (rfl | ⟨t, ht, rfl⟩)
    · exact hzK
    · exact characteristic_subset_filled c z (hUchar (hρU (hAA'.trans ht)))
  · rw [hβr]
    rintro w (rfl | ⟨t, ht, rfl⟩)
    · exact hzK
    · exact hE t (ht.trans_lt hx)
  · rw [hαr, hβr]
    rintro w ⟨hwα, hwβ⟩
    rcases hwα with hw | hw
    · exact hw
    rcases hwβ with hwβ | hwβ
    · exact hwβ
    exact (Set.disjoint_left.mp hdisj hw hwβ).elim
  · apply Eventually.of_forall
    intro t
    have hmem : α t ∈ insert z (ρ '' Ici A') := hαr ▸ mem_range_self t
    rw [hαr]
    rcases hmem with htz | ⟨s, hs, hst⟩
    · exact Or.inl (by rw [htz, hz])
    · rw [← hst, hρstep s (hAA'.trans hs)]
      refine Or.inr ⟨s + 1 / 2, ?_, rfl⟩
      change A' ≤ s + 1 / 2
      change A' ≤ s at hs
      linarith

end Submission.Obl.parabolic_point_separates_basin_from_equator
