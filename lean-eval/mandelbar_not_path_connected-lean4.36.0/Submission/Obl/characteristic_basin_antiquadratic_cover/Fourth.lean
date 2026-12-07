import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_basin_antiquadratic_cover.Proper
import Submission.Obl.characteristic_basin_antiquadratic_cover.Reduction

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.characteristic_basin_antiquadratic_cover

open parabolic_characteristic_component_properties

theorem critical_even_iterate_hits_zero {c w : ℂ} {n : ℕ}
    (hw : deriv ((Tantibar c)^[2 * n]) w = 0) :
    ∃ j < 2 * n, (Tantibar c)^[j] w = 0 := by
  let q := Submission.Seed.Mandelbar.secondIterate c
  rw [Submission.Seed.Mandelbar.iterate_two_mul] at hw
  obtain ⟨k, hk, hk0⟩ := critical_of_iterate (Polynomial.differentiable q) n w hw
  let u := (fun v => q.eval v)^[k] w
  have hu : u = (Tantibar c)^[2 * k] w := by
    rw [Submission.Seed.Mandelbar.iterate_two_mul]
  have hc : u = 0 ∨ u ^ 2 + conj c = 0 := by
    change deriv (fun v => q.eval v) u = 0 at hk0
    rw [Polynomial.deriv, Submission.Seed.Mandelbar.derivative_secondIterate] at hk0
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_pow, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using hk0
  rcases hc with h | h
  · exact ⟨2 * k, by omega, hu ▸ h⟩
  · refine ⟨2 * k + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply', ← hu]
    apply (starRingEnd ℂ).injective
    simpa only [Tantibar, map_add, map_pow, Complex.conj_conj, map_zero] using h

theorem fourth_deriv_ne_zero {c z : ℂ} {U : Set ℂ}
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hU : U ⊆ basin (returnMap c) z) (hc : c ∈ U) :
    ∀ w ∈ U, deriv ((Tantibar c)^[4]) w ≠ 0 := by
  intro w hw he
  obtain ⟨j, hj, hj0⟩ := critical_even_iterate_hits_zero (n := 2) he
  have hjc : (Tantibar c)^[j + 1] w = c := by
    rw [Function.iterate_succ_apply', hj0]
    simp [Tantibar]
  exact critical_value_not_mem_phase hper hU hc (by omega) (by omega) ⟨w, hw, hjc⟩

/-- A finite closed map gives a covering from a component into a possibly different domain. -/
theorem covering_component_to_set {F : ℂ → ℂ} {S V : Set ℂ} {a : ℂ}
    (hS : IsOpen S) (ha : a ∈ S) (hV : IsOpen V)
    (hF : Continuous F) (hc : IsClosedMap F) (hfin : ∀ y : ℂ, (F ⁻¹' {y}).Finite)
    (hback : F ⁻¹' V ⊆ S) (hm : MapsTo F (connectedComponentIn S a) V)
    (hloc : IsLocalHomeomorphOn F (connectedComponentIn S a)) :
    IsCoveringMap (fun w : connectedComponentIn S a => (⟨F w, hm w.property⟩ : V)) := by
  let U := connectedComponentIn S a
  have hsub : U ⊆ F ⁻¹' V := hm
  have hclosed : IsClosed ((Subtype.val : (F ⁻¹' V) → ℂ) ⁻¹' U) :=
    isClosed_restrict_component ha hback
  have hi : IsClosedMap (inclusion hsub) :=
    (Topology.IsClosedEmbedding.inclusion hsub hclosed).isClosedMap
  let G : U → V := fun w => ⟨F w, hm w.property⟩
  have hGc : IsClosedMap G := (hc.restrictPreimage V).comp hi
  have hGcont : Continuous G := (hF.comp continuous_subtype_val).subtype_mk _
  have hGlocal : IsLocalHomeomorph G := by
    have hsrc : IsLocalHomeomorph (Subtype.val : U → ℂ) :=
      hS.connectedComponentIn.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have htgt : IsLocalHomeomorph (Subtype.val : V → ℂ) :=
      hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have hcomp : IsLocalHomeomorph ((Subtype.val : V → ℂ) ∘ G) := by
      apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      exact hloc.comp hsrc.isLocalHomeomorphOn (fun w _ => w.property)
    exact hcomp.of_comp htgt hGcont
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  apply hGc.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro y _
    apply (hfin (y : ℂ)).of_injOn (f := fun w : U => (w : ℂ))
    · intro w hw
      exact congrArg Subtype.val hw
    · exact Subtype.val_injective.injOn
  · exact hGlocal.isLocalHomeomorphOn

theorem covering_bijective_of_simplyConnected {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [ConnectedSpace E]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p) : Function.Bijective p := by
  classical
  let e : E := Classical.arbitrary E
  obtain ⟨L, hL, -⟩ := hp.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) (p e) e rfl
  have hright : ∀ x : X, p (L x) = x := fun x => congrFun hL.2 x
  have hleft : (L : X → E) ∘ p = id := by
    apply hp.eq_of_comp_eq (L.continuous.comp hp.continuous) continuous_id ?_ e hL.1
    funext w
    exact hright (p w)
  exact ⟨(show LeftInverse L p from congrFun hleft).injective,
    (show RightInverse L p from hright).surjective⟩

theorem simplyConnected_of_disc_chart (e : OpenPartialHomeomorph ℂ ℂ)
    (ht : e.target = ball (0 : ℂ) 1) : IsSimplyConnected e.source := by
  have hdisc : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  let : ContractibleSpace e.target := ht.symm ▸ hdisc
  let : ContractibleSpace e.source := e.toHomeomorphSourceTarget.contractibleSpace
  exact (inferInstance : SimplyConnectedSpace e.source)

set_option maxHeartbeats 800000 in
theorem fourth_bijective_of_simplyConnected {c z : ℂ} {U P : Set ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) c)
    (hUo : IsOpen U) (hUc : IsConnected U) (hsc : IsSimplyConnected U)
    (hne : U ≠ univ) (hc : c ∈ U)
    (hP : P.Nonempty) (hPU : P ⊆ U) (hTP : MapsTo ((Tantibar c)^[5]) P P) :
    BijOn ((Tantibar c)^[4]) U ((Tantibar c) ⁻¹' U) := by
  have hT := firstReturn_mapsTo hfix hU hP hPU hTP
  let V : Set ℂ := (Tantibar c) ⁻¹' U
  have hV : IsOpen V := hUo.preimage (continuous_tantibar c)
  obtain ⟨a, b, has, hat, _⟩ := quadratic_preimage_chart hUo hsc hne hc
  have hVsc : IsSimplyConnected V := by
    dsimp only [V]
    rw [← has]
    exact simplyConnected_of_disc_chart a hat
  have hUb : U ⊆ basin (returnMap c) z := by
    rw [hU]
    exact (connectedComponentIn_subset _ _).trans interior_subset
  have hd := fourth_deriv_ne_zero hper hUb hc
  have hm : MapsTo ((Tantibar c)^[4]) U V := by
    intro w hw
    have hh := hT hw
    change (Tantibar c)^[4 + 1] w ∈ U at hh
    rwa [Function.iterate_succ_apply'] at hh
  let q := Submission.Seed.Mandelbar.secondIterate c
  let Q := q.comp q
  have he : (Tantibar c)^[4] = Q.eval := by
    rw [show 4 = 2 * 2 from rfl, Submission.Seed.Mandelbar.iterate_two_mul]
    funext w
    simp only [Q, q, Polynomial.eval_comp, Function.iterate_succ_apply, Function.iterate_zero_apply]
  have hfin : ∀ y : ℂ, (((Tantibar c)^[4]) ⁻¹' {y}).Finite := by
    intro y
    have hn : Q ≠ Polynomial.C y := by
      intro hh
      have hdc := hd c hc
      simp only [he, hh, Polynomial.eval_C, deriv_const, ne_eq, not_true_eq_false] at hdc
    rw [he, Polynomial.preimage_eval_singleton hn]
    exact Polynomial.rootSet_finite _ _
  have hl : IsLocalHomeomorphOn ((Tantibar c)^[4]) U := by
    intro w hw
    have ha : AnalyticAt ℂ ((Tantibar c)^[4]) w := by
      rw [he]
      exact (Polynomial.differentiable Q).analyticAt w
    exact ⟨_, (ha.hasStrictDerivAt.hasStrictFDerivAt_equiv (hd w hw)).mem_toOpenPartialHomeomorph_source,
      by simp⟩
  have hback : ((Tantibar c)^[4]) ⁻¹' V ⊆ interior (basin (returnMap c) z) := by
    intro w hw
    apply firstReturn_preimage_interior_basin hfix
    change (Tantibar c)^[5] w ∈ interior (basin (returnMap c) z)
    have hh : (Tantibar c)^[5] w ∈ U := by
      change (Tantibar c)^[4 + 1] w ∈ U
      rw [Function.iterate_succ_apply']
      exact hw
    rw [hU] at hh
    exact connectedComponentIn_subset _ _ hh
  have hcc : c ∈ interior (basin (returnMap c) z) := by
    rw [hU] at hc
    exact connectedComponentIn_subset _ _ hc
  have hcov : IsCoveringMap (fun w : U => (⟨(Tantibar c)^[4] w, hm w.property⟩ : V)) := by
    subst U
    exact covering_component_to_set isOpen_interior hcc hV
      ((continuous_tantibar c).iterate 4) (by rw [he]; exact Q.isClosedMap_eval) hfin hback hm hl
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hUc
  let : SimplyConnectedSpace V := hVsc
  let : LocallyPathConnectedSpace V := hV.locallyPathConnectedSpace
  have hbij := covering_bijective_of_simplyConnected hcov
  refine ⟨hm, ?_, ?_⟩
  · intro w hw v hv heq
    exact congrArg Subtype.val (@hbij.1 ⟨w, hw⟩ ⟨v, hv⟩ (Subtype.ext heq))
  · intro v hv
    obtain ⟨w, hw⟩ := hbij.2 (⟨v, hv⟩ : V)
    exact ⟨w, w.property, congrArg Subtype.val hw⟩

end Submission.Obl.characteristic_basin_antiquadratic_cover
