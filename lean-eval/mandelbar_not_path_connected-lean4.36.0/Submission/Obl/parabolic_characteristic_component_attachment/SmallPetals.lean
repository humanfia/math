import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_attachment.AttachmentSequences
import Submission.Obl.characteristic_basin_antiquadratic_cover.Petal

/-!
# Small attracting petals and the location of a nonjoining sequence

The reciprocal-coordinate petals can be chosen inside every prescribed ball.
They contain the critical return tail and lie in the canonical component.
Consequently a sequence witnessing failure of attachment eventually lies
outside one fixed attracting cone in the normalized reciprocal coordinate.
-/

open Set Filter Topology Function Metric Complex
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_characteristic_component_attachment

open parabolic_characteristic_component_properties
open normalized_fatou_coordinates_five marked_parabolic_fatou_reflection
open characteristic_basin_antiquadratic_cover

/-- Every sufficiently small ball contains a connected reciprocal petal
containing a tail of the critical return orbit. The coordinate is independent
of the requested radius. -/
theorem small_reciprocal_petals {c z : ℂ} {U : Set ℂ}
    (hz : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) c)
    (hc : c ∈ U) (hzU : z ∈ frontier U) (hmap : MapsTo (returnMap c) U U) :
    ∃ a s : ℂ, a ≠ 0 ∧ ∀ r : ℝ, 0 < r → ∃ R : ℝ,
      let P := uncoord a z s '' petal R
      IsOpen P ∧ IsConnected P ∧ P ⊆ U ∩ ball z r ∧
      (∀ᶠ n : ℕ in atTop, (returnMap c)^[n] c ∈ P) ∧
      (∀ w : ℂ, w ∈ P ↔ w ≠ z ∧ R < rho (coord a z s w)) := by
  obtain ⟨a, s, e, R1, C, ha, hF⟩ := exists_normalized_infinity hz hd1 hd2
  let G : ℂ → ℂ := fun u => coord a z s ((Tantibar c)^[5] (uncoord a z s u))
  obtain ⟨K, R0, hgood⟩ := hF.exists_good
  have hUo : IsOpen U := hU ▸ isOpen_interior.connectedComponentIn
  have ht : Tendsto (fun n : ℕ => (returnMap c)^[n] c) atTop (𝓝 z) :=
    interior_subset (connectedComponentIn_subset _ _ (hU ▸ hc))
  have hne (n : ℕ) : (returnMap c)^[n] c ≠ z := by
    rw [returnMap_iterate]
    exact basin_orbit_ne hUo hzU hmap hc n
  have hT : (fun w => (Tantibar c)^[5] ((Tantibar c)^[5] w)) = returnMap c := rfl
  obtain ⟨hct, hcs⟩ := coordinate_even_sequence ha hz (fun _ => rfl) ht hne
    (fun n => by rw [← hT, Function.iterate_succ_apply'])
  refine ⟨a, s, ha, ?_⟩
  intro r hr
  obtain ⟨S, hS⟩ := eventually_on_petal
    ((eventually_add_ne_zero s).and
      ((uncoord_tendsto (z := z) (s := s) ha).eventually (ball_mem_nhds z hr)))
  let R := max R0 S
  have hg : Good G e R1 R K := hgood R (le_max_left _ _)
  have hdata (u : ℂ) (hu : u ∈ petal R) :
      u + s ≠ 0 ∧ uncoord a z s u ∈ ball z r :=
    hS u (petal_anti (le_max_right _ _) hu)
  let P := uncoord a z s '' petal R
  have hud : DifferentiableOn ℂ (uncoord a z s) (petal R) :=
    fun u hu => (differentiableAt_uncoord (hdata u hu).1).differentiableWithinAt
  have hui : InjOn (uncoord a z s) (petal R) := by
    intro u hu v hv huv
    simpa only [coord_uncoord_all ha] using congrArg (coord a z s) huv
  obtain ⟨q, -, hqt, -, -, -⟩ := analytic_chart_of_injOn (isOpen_petal R) hud hui
  have hPo : IsOpen P := by rw [show P = q.target from hqt.symm]; exact q.open_target
  have hPn : (petal R).Nonempty := ⟨((R + 1 : ℝ) : ℂ), by simp [petal, rho]⟩
  have hPc : IsConnected P :=
    (show IsConnected (petal R) from ⟨hPn, isPreconnected_petal R⟩).image _ hud.continuousOn
  have hconj (u : ℂ) : returnMap c (uncoord a z s u) = uncoord a z s (Fmap G u) := by
    simp only [Fmap, G, uncoord_coord_all ha]
    rfl
  have hiter (n : ℕ) (u : ℂ) :
      (returnMap c)^[n] (uncoord a z s u) = uncoord a z s ((Fmap G)^[n] u) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hconj,
        Function.iterate_succ_apply']
  have hPb : ∀ w ∈ P, Tendsto (fun n : ℕ => (returnMap c)^[n] w) atTop (𝓝 z) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ((uncoord_tendsto (z := z) (s := s) ha).comp (hg.tendsto_iterate hu)).congr
      (fun n => (hiter n u).symm)
  have htail : ∀ᶠ n : ℕ in atTop, (returnMap c)^[n] c ∈ P := by
    filter_upwards [eventually_mem_good_petal hg (Eventually.of_forall hcs) hct] with n hn
    exact ⟨coord a z s ((returnMap c)^[n] c), hn, uncoord_coord_all ha _⟩
  have hPU : P ⊆ U := by
    apply marked_parabolic_fatou_reflection.petal_subset_component
      (by simpa only [basin_returnMap] using hU) hPo hPc.isPreconnected
      (by simpa only [returnMap_iterate] using hPb)
    obtain ⟨n, hn⟩ := htail.exists
    exact ⟨(returnMap c)^[n] c, hn, hmap.iterate n hc⟩
  refine ⟨R, hPo, hPc, ?_, htail, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨hPU ⟨u, hu, rfl⟩, (hdata u hu).2⟩
  · intro w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨uncoord_ne ha (hdata u hu).1, by
        simpa only [coord_uncoord_all ha] using (show R < rho u from hu)⟩
    · intro hw
      exact ⟨coord a z s w, hw.2, uncoord_coord_all ha _⟩

/-- An escaping sequence outside one attracting cone escapes to the left in
the reciprocal coordinate. -/
theorem re_tendsto_atBot_of_rho_bounded {u : ℕ → ℂ} {R : ℝ}
    (hu : Tendsto u atTop (cocompact ℂ))
    (hb : ∀ᶠ n : ℕ in atTop, rho (u n) ≤ R) :
    Tendsto (fun n => (u n).re) atTop atBot := by
  apply tendsto_atBot.mpr
  intro t
  filter_upwards [hb, (tendsto_norm_of_cocompact hu).eventually
    (eventually_gt_atTop (R + 2 * |t|))] with n hn hnorm
  by_contra hnt
  have htr : t < (u n).re := lt_of_not_ge hnt
  have hlow : -|t| ≤ (u n).re := (neg_abs_le t).trans htr.le
  have habs : |(u n).re| ≤ (u n).re + 2 * |t| :=
    abs_le.mpr ⟨by linarith, by linarith [abs_nonneg t]⟩
  have hnorm' := Complex.norm_le_abs_re_add_abs_im (u n)
  dsimp only [rho] at hn
  linarith

/-- Failure of attachment has a witness confined to the repelling side:
its normalized reciprocal real parts tend to minus infinity, and its
reciprocal attracting-cone functional remains bounded above. -/
theorem repelling_nonjoining_sequence {c z : ℂ} {U : Set ℂ}
    (hz : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) c)
    (hc : c ∈ U) (hzU : z ∈ frontier U) (hmap : MapsTo (returnMap c) U U)
    (hbad : ¬ LocallyAttached U z) :
    ∃ a s : ℂ, a ≠ 0 ∧ ∃ r R : ℝ, 0 < r ∧ ∃ w : ℕ → ℂ,
      (∀ n : ℕ, w n ∈ U) ∧ Tendsto w atTop (𝓝 z) ∧
      (∀ n : ℕ, ¬ JoinedIn (U ∩ ball z r) (w n) ((returnMap c)^[n] c)) ∧
      (∀ᶠ n : ℕ in atTop, rho (coord a z s (w n)) ≤ R) ∧
      Tendsto (fun n => (coord a z s (w n)).re) atTop atBot := by
  obtain ⟨a, s, ha, hsmall⟩ := small_reciprocal_petals hz hd1 hd2 hU hc hzU hmap
  obtain ⟨r, hr, w, hw, hwt, -, -, hn⟩ :=
    critical_tail_nonjoining_sequence hU hc hmap hzU hbad
  obtain ⟨R, hPo, hPc, hPsub, htail, hmem⟩ := hsmall r hr
  have hUo : IsOpen U := hU ▸ isOpen_interior.connectedComponentIn
  have hznot : z ∉ U := by simpa only [hUo.interior_eq] using hzU.2
  have hwne (n : ℕ) : w n ≠ z := fun he => hznot (he ▸ hw n)
  have hbound : ∀ᶠ n : ℕ in atTop, rho (coord a z s (w n)) ≤ R := by
    filter_upwards [htail] with n hnc
    by_contra hnr
    have hwp := (hmem (w n)).mpr ⟨hwne n, lt_of_not_ge hnr⟩
    exact hn n (((hPo.isConnected_iff_isPathConnected.mp hPc).joinedIn
      (w n) hwp ((returnMap c)^[n] c) hnc).mono hPsub)
  have hcoord : Tendsto (fun n => coord a z s (w n)) atTop (cocompact ℂ) :=
    (coord_tendsto ha).comp (tendsto_nhdsWithin_iff.mpr
      ⟨hwt, Eventually.of_forall hwne⟩)
  exact ⟨a, s, ha, r, R, hr, w, hw, hwt, hn, hbound,
    re_tendsto_atBot_of_rho_bounded hcoord hbound⟩

end Submission.Obl.parabolic_characteristic_component_attachment

