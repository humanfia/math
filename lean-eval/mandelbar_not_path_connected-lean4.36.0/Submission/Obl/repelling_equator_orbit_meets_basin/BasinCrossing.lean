import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.Crossing
import Submission.Obl.repelling_equator_orbit_meets_basin.Regularity
import Submission.Obl.marked_parabolic_fatou_reflection

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties normalized_fatou_coordinates_five
open marked_parabolic_fatou_reflection

/-- A wide attracting petal lies in the characteristic component and absorbs every
nonlanding orbit converging to the parabolic point. -/
lemma exists_absorbing_petal_gap_in_characteristic {c z : ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∃ a s : ℂ, ∃ R : ℝ, a ≠ 0 ∧ rho (-s) ≤ R ∧
      {w : ℂ | w ≠ z ∧ kap a z w - s ∈ petal R} ⊆
        connectedComponentIn (interior (basin (returnMap c) z)) c ∧
      ∀ w : ℂ, Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z) →
        (∀ n : ℕ, (Tantibar c)^[10 * n] w ≠ z) →
        ∀ᶠ n in atTop, (Tantibar c)^[10 * n] w ≠ z ∧
          kap a z ((Tantibar c)^[10 * n] w) - s ∈ petal (R + 1) := by
  obtain ⟨a, s, e, R1, C, ha, hG⟩ := exists_normalized_infinity hz hd1 hd2
  obtain ⟨K, R0, hgood⟩ := hG.exists_good
  let R := max R0 (rho (-s) + 1)
  have hg := hgood R (le_max_left _ _)
  have hRs : rho (-s) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let G : ℂ → ℂ := fun u => coord a z s ((Tantibar c)^[5] (uncoord a z s u))
  let P : Set ℂ := {w | w ≠ z ∧ coord a z s w ∈ petal R}
  have hu0 : ∀ u ∈ petal R, u + s ≠ 0 := by
    intro u hu hu0
    have he : u = -s := eq_neg_of_add_eq_zero_left hu0
    subst u
    exact (not_lt_of_ge hRs.le) hu
  have hPo : IsOpen P := by
    have hc : ContinuousOn (coord a z s) {w : ℂ | w ≠ z} :=
      fun w hw => (differentiableAt_coord ha hw).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage isOpen_ne (isOpen_petal R)
  have hPi : P = uncoord a z s '' petal R := by
    ext w
    constructor
    · intro hw
      exact ⟨coord a z s w, hw.2, uncoord_coord ha hw.1⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨uncoord_ne ha (hu0 u hu), by rw [coord_uncoord ha (hu0 u hu)]; exact hu⟩
  have hPc : IsPreconnected P := by
    rw [hPi]
    apply (isPreconnected_petal R).image
    intro u hu
    exact (differentiableAt_uncoord (hu0 u hu)).continuousAt.continuousWithinAt
  have hPm : MapsTo ((Tantibar c)^[5]) P P := by
    intro w hw
    have hstep : G (coord a z s w) = coord a z s ((Tantibar c)^[5] w) := by
      simp only [G, uncoord_coord ha hw.1]
    have hm := hg.mapsG hw.2
    change G (coord a z s w) ∈ petal R at hm
    rw [hstep] at hm
    refine ⟨?_, hm⟩
    intro heq
    rw [heq, coord, kap_self, zero_sub] at hm
    exact (not_lt_of_ge hRs.le) hm
  have hcoord (w : ℂ) (hw : w ∈ P) (n : ℕ) :
      coord a z s ((returnMap c)^[n] w) = (Fmap G)^[n] (coord a z s w) := by
    have hPmF : MapsTo (returnMap c) P P := hPm.comp hPm
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn := hPmF.iterate n hw
      have hnext := hPm hn
      rw [iterate_succ_apply', iterate_succ_apply', ← ih]
      simp only [Fmap, G, uncoord_coord ha hn.1, uncoord_coord ha hnext.1]
      rfl
  have hPt : P ⊆ basin (returnMap c) z := by
    intro w hw
    have hm : MapsTo (returnMap c) P P := hPm.comp hPm
    have hh := (uncoord_tendsto (z := z) (s := s) ha).comp (hg.tendsto_iterate hw.2)
    apply hh.congr
    intro n
    change uncoord a z s ((Fmap G)^[n] (coord a z s w)) = (returnMap c)^[n] w
    rw [← hcoord w hw n, uncoord_coord ha (hm.iterate n hw).1]
  have hPS : P ⊆ interior (basin (returnMap c) z) := interior_maximal hPt hPo
  obtain ⟨htcoord, hscoord⟩ := coordinate_even_sequence (a := a) (s := s) ha hz
    (fun _ => rfl) (critical_even_tendsto ht) (fun n => iterate_c_ne hi hz (10 * n))
    (fun n => by
      rw [show 10 * (n + 1) = 5 + (5 + 10 * n) by omega,
        iterate_add_apply, iterate_add_apply])
  have hpcoord := eventually_mem_good_petal hg (Eventually.of_forall hscoord) htcoord
  obtain ⟨n, hn⟩ := hpcoord.exists
  have hnP : (returnMap c)^[n] c ∈ P := by
    rw [returnMap_iterate]
    exact ⟨iterate_c_ne hi hz (10 * n), hn⟩
  obtain ⟨V, hV, hcV, _, _, _, _, hmV⟩ :=
    Submission.parabolic_characteristic_component_properties c z hi hz hper hd1 hd2 ht
  have hnV : (returnMap c)^[n] c ∈ connectedComponentIn
      (interior (basin (returnMap c) z)) c := by
    have hm := hmV.iterate n hcV
    rw [hV, ← basin_returnMap] at hm
    exact hm
  refine ⟨a, s, R, ha, hRs.le, ?_, ?_⟩
  · change P ⊆ _
    rw [connectedComponentIn_eq hnV]
    exact hPc.subset_connectedComponentIn hnP hPS
  · intro w hw hne
    obtain ⟨hwcoord, hwstep⟩ := coordinate_even_sequence (a := a) (s := s) ha hz
      (fun _ => rfl) hw hne (fun n => by
        rw [show 10 * (n + 1) = 5 + (5 + 10 * n) by omega,
          iterate_add_apply, iterate_add_apply])
    exact (eventually_mem_good_petal (hgood (R + 1) (by
      have := le_max_left R0 (rho (-s) + 1)
      dsimp [R]
      linarith)) (Eventually.of_forall hwstep) hwcoord).mono
      fun n hn => ⟨hne n, hn⟩

lemma exists_absorbing_petal_in_characteristic {c z : ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∃ a s : ℂ, ∃ R : ℝ, a ≠ 0 ∧ rho (-s) ≤ R ∧
      {w : ℂ | w ≠ z ∧ kap a z w - s ∈ petal R} ⊆
        connectedComponentIn (interior (basin (returnMap c) z)) c ∧
      ∀ w : ℂ, Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z) →
        (∀ n : ℕ, (Tantibar c)^[10 * n] w ≠ z) →
        ∀ᶠ n in atTop, (Tantibar c)^[10 * n] w ≠ z ∧
          kap a z ((Tantibar c)^[10 * n] w) - s ∈ petal R := by
  obtain ⟨a, s, R, ha, hRs, hP, habs⟩ :=
    exists_absorbing_petal_gap_in_characteristic hi hz hper hd1 hd2 ht
  refine ⟨a, s, R, ha, hRs, hP, fun w hw hne => ?_⟩
  exact (habs w hw hne).mono fun n hn => ⟨hn.1, lt_trans (show R < R + 1 by linarith) hn.2⟩

/-- A wide local attracting petal belongs to the characteristic component. -/
lemma exists_wide_petal_in_characteristic {c z : ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∃ a s : ℂ, ∃ R : ℝ, a ≠ 0 ∧ rho (-s) ≤ R ∧
      {w : ℂ | w ≠ z ∧ kap a z w - s ∈ petal R} ⊆
        connectedComponentIn (interior (basin (returnMap c) z)) c := by
  obtain ⟨a, s, R, ha, hRs, hP, _⟩ :=
    exists_absorbing_petal_in_characteristic hi hz hper hd1 hd2 ht
  exact ⟨a, s, R, ha, hRs, hP⟩

/-- Every orbit converging to `z` without landing at `z` eventually enters the
characteristic component. This identifies the component without a global Fatou
classification theorem. -/
lemma convergent_nonlanding_eventually_in_characteristic {c z w : ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hw : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z))
    (hne : ∀ n : ℕ, (Tantibar c)^[10 * n] w ≠ z) :
    ∀ᶠ n in atTop, (Tantibar c)^[10 * n] w ∈
      connectedComponentIn (interior (basin (returnMap c) z)) c := by
  obtain ⟨a, s, R, _, _, hP, habs⟩ :=
    exists_absorbing_petal_in_characteristic hi hz hper hd1 hd2 ht
  exact (habs w hw hne).mono fun n hn => hP hn

/-- A regular analytic curve through the parabolic point intersects its characteristic basin. -/
lemma regular_real_curve_meets_characteristic {c z : ℂ} {E : ℂ → ℂ} {t : ℝ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hE : DifferentiableAt ℂ E (t : ℂ)) (hEt : E t = z) (hEd : deriv E (t : ℂ) ≠ 0) :
    ∃ x : ℝ, E x ∈ connectedComponentIn (interior (basin (returnMap c) z)) c := by
  obtain ⟨a, s, R, ha, hR, hsub⟩ := exists_wide_petal_in_characteristic hi hz hper hd1 hd2 ht
  obtain ⟨x, hx⟩ := regular_real_curve_hits_petal (s := s) R ha hE.hasDerivAt hEt hEd hR
  exact ⟨x, hsub hx⟩

/-- A real preparabolic parameter suffices for the frozen conclusion. -/
lemma orbit_meets_basin_of_real_preparabolic {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hiΨ : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hprep : ∃ t : ℝ, repellingContinuation c Ψ R t = z) :
    ∃ x : ℝ, x < -R - 2 ∧ ∃ n : ℕ, (Tantibar c)^[10 * n] (Ψ (x : ℂ)) ∈
      connectedComponentIn (interior
        {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c := by
  obtain ⟨t, htE⟩ := hprep
  have hd := repellingContinuation_regular_over_limit hi hz hΨ hiΨ he htE
  have hmeet := regular_real_curve_meets_characteristic hi hz hper hd1 hd2 ht
    ((repellingContinuation_differentiable hΨ he) _) htE hd
  rw [basin_returnMap] at hmeet
  exact (real_intersection_iff he).mp hmeet

/-- A real point in the full basin suffices: a landing orbit gives a regular
preparabolic crossing, while a nonlanding orbit is absorbed by the characteristic petal. -/
lemma orbit_meets_basin_of_real_convergent {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hiΨ : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hconv : ∃ t : ℝ, Tendsto (fun n : ℕ =>
      (Tantibar c)^[10 * n] (repellingContinuation c Ψ R t)) atTop (𝓝 z)) :
    ∃ x : ℝ, x < -R - 2 ∧ ∃ n : ℕ, (Tantibar c)^[10 * n] (Ψ (x : ℂ)) ∈
      connectedComponentIn (interior
        {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c := by
  obtain ⟨t, htE⟩ := hconv
  by_cases hland : ∃ n : ℕ, (Tantibar c)^[10 * n] (repellingContinuation c Ψ R t) = z
  · obtain ⟨n, hn⟩ := hland
    apply orbit_meets_basin_of_real_preparabolic hi hz hper hd1 hd2 ht hΨ hiΨ he
    refine ⟨t + n, ?_⟩
    simpa only [ofReal_add, ofReal_natCast, repellingContinuation_add_nat he] using hn
  · have hne : ∀ n : ℕ, (Tantibar c)^[10 * n] (repellingContinuation c Ψ R t) ≠ z :=
      not_exists.mp hland
    obtain ⟨n, hn⟩ :=
      (convergent_nonlanding_eventually_in_characteristic hi hz hper hd1 hd2 ht htE hne).exists
    apply (real_intersection_iff he).mp
    refine ⟨t + n, ?_⟩
    rw [ofReal_add, ofReal_natCast, repellingContinuation_add_nat he]
    rwa [basin_returnMap] at hn

/-- The global existence needed by this obligation is exactly an intersection of the
continued real equator with the full basin of the specified parabolic point. -/
lemma orbit_meets_basin_iff_real_convergent {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hiΨ : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) :
    (∃ x : ℝ, x < -R - 2 ∧ ∃ n : ℕ, (Tantibar c)^[10 * n] (Ψ (x : ℂ)) ∈
      connectedComponentIn (interior
        {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c) ↔
    ∃ t : ℝ, Tendsto (fun n : ℕ =>
      (Tantibar c)^[10 * n] (repellingContinuation c Ψ R t)) atTop (𝓝 z) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (real_intersection_iff he).mpr h
    exact ⟨t, interior_subset (connectedComponentIn_subset _ _ ht)⟩
  · exact orbit_meets_basin_of_real_convergent hi hz hper hd1 hd2 ht hΨ hiΨ he

/-- A formulation of the remaining global problem using only the supplied repelling
parametrization: one real equator point must converge to the specified parabolic phase. -/
lemma orbit_meets_basin_iff_equator_convergent {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hiΨ : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) :
    (∃ x : ℝ, x < -R - 2 ∧ ∃ n : ℕ, (Tantibar c)^[10 * n] (Ψ (x : ℂ)) ∈
      connectedComponentIn (interior
        {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c) ↔
    ∃ x : ℝ, x < -R - 2 ∧
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] (Ψ (x : ℂ))) atTop (𝓝 z) := by
  constructor
  · rintro ⟨x, hx, n, hn⟩
    refine ⟨x, hx, ?_⟩
    have hnB : (returnMap c)^[n] (Ψ (x : ℂ)) ∈ basin (returnMap c) z := by
      rw [returnMap_iterate, basin_returnMap]
      exact interior_subset (connectedComponentIn_subset _ _ hn)
    have hxB := (iterate_mem_basin_iff (returnMap c) z (Ψ (x : ℂ)) n).mp hnB
    rwa [basin_returnMap] at hxB
  · rintro ⟨x, hx, hxB⟩
    apply orbit_meets_basin_of_real_convergent hi hz hper hd1 hd2 ht hΨ hiΨ he
    refine ⟨x, ?_⟩
    rw [repellingContinuation_of_left he hx]
    exact hxB

end Submission.Obl.repelling_equator_orbit_meets_basin
