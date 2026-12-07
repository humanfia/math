import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.Dynamics
import Submission.Obl.parabolic_characteristic_component_properties.ComponentCover

/-!
# Inverse branches away from the critical orbit

All critical values of every holomorphic return iterate lie on the positive
critical orbit. Covering-space lifting therefore constructs a holomorphic
inverse branch on any simply connected open set avoiding that orbit, through
any prescribed preimage.
-/

open Set Filter Topology Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_characteristic_component_attachment

/-- A polynomial has a holomorphic inverse branch on a simply connected
open set of regular values, through any prescribed preimage. -/
theorem polynomial_inverse_branch {p : Polynomial ℂ} {V : Set ℂ}
    (hVo : IsOpen V) (hVs : IsSimplyConnected V)
    (hcrit : ∀ w : ℂ, p.eval w ∈ V → p.derivative.eval w ≠ 0)
    {a b : ℂ} (ha : a ∈ V) (hb : p.eval b = a) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ InjOn g V ∧
      (∀ w ∈ V, p.eval (g w) = w) ∧ g a = b := by
  classical
  let : SimplyConnectedSpace V := hVs.simplyConnectedSpace
  let : LocallyPathConnectedSpace V := hVo.locallyPathConnectedSpace
  have hreg : V ⊆ (p.eval '' {w : ℂ | p.derivative.eval w = 0})ᶜ := by
    intro w hw
    rintro ⟨v, hv, rfl⟩
    exact hcrit v hw hv
  let f : C(V, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨l, ⟨hla, hle⟩, _⟩ := p.isCoveringMapOn_eval.existsUnique_continuousMap_lifts
    f (a₀ := ⟨a, ha⟩) (e₀ := b) hb (fun w => hreg w.property)
  let g : ℂ → ℂ := fun w => if hw : w ∈ V then l ⟨w, hw⟩ else 0
  have hg (w : ℂ) (hw : w ∈ V) : g w = l ⟨w, hw⟩ := dite_eq_left hw
  have hgc : ContinuousOn g V := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert l.continuous using 1
    ext w
    exact hg w w.property
  have hge : ∀ w ∈ V, p.eval (g w) = w := by
    intro w hw
    rw [hg w hw]
    exact congrFun hle ⟨w, hw⟩
  refine ⟨g, ?_, ?_, hge, (hg a ha).trans hla⟩
  · apply parabolic_characteristic_component_properties.differentiableOn_lift
      hVo hgc differentiableOn_id p.differentiable hge
    intro w hw
    rw [Polynomial.deriv]
    exact hcrit (g w) (by rw [hge w hw]; exact hw)
  · intro v hv w hw heq
    calc
      v = p.eval (g v) := (hge v hv).symm
      _ = p.eval (g w) := congrArg p.eval heq
      _ = w := hge w hw

/-- Every critical value of a return iterate lies on the positive critical orbit. -/
theorem critical_return_iterate_value (c : ℂ) (n : ℕ) (w : ℂ)
    (hd : deriv ((parabolic_characteristic_component_properties.returnMap c)^[n]) w = 0) :
    ∃ m : ℕ, 0 < m ∧
      (parabolic_characteristic_component_properties.returnMap c)^[n] w =
        (Tantibar c)^[m] 0 := by
  obtain ⟨k, hk, hkd⟩ := parabolic_characteristic_component_properties.critical_of_iterate
    (parabolic_characteristic_component_properties.differentiable_returnMap c) n w hd
  obtain ⟨j, hj, hj0⟩ :=
    parabolic_characteristic_component_properties.critical_returnMap_hits_zero hkd
  have hzero : (Tantibar c)^[j + 10 * k] w = 0 := by
    rw [Function.iterate_add_apply,
      ← parabolic_characteristic_component_properties.returnMap_iterate]
    exact hj0
  have hsmall : j + 10 * k < 10 * n := by omega
  refine ⟨10 * n - (j + 10 * k), by omega, ?_⟩
  rw [parabolic_characteristic_component_properties.returnMap_iterate]
  calc
    (Tantibar c)^[10 * n] w =
        (Tantibar c)^[10 * n - (j + 10 * k) + (j + 10 * k)] w := by
      rw [Nat.sub_add_cancel hsmall.le]
    _ = (Tantibar c)^[10 * n - (j + 10 * k)] 0 := by
      rw [Function.iterate_add_apply, hzero]

/-- Every holomorphic return iterate is a polynomial map. -/
theorem return_iterate_polynomial (c : ℂ) (n : ℕ) :
    ∃ p : Polynomial ℂ,
      (parabolic_characteristic_component_properties.returnMap c)^[n] = p.eval := by
  obtain ⟨Q, hQ⟩ := normalized_fatou_coordinates_five.exists_Q c
  let p := (Q.map (starRingEnd ℂ)).comp Q
  have hp : parabolic_characteristic_component_properties.returnMap c = p.eval :=
    normalized_fatou_coordinates_five.iterate_ten_eq hQ
  induction n with
  | zero =>
      refine ⟨Polynomial.X, ?_⟩
      ext w
      simp
  | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨p.comp q, ?_⟩
      ext w
      rw [Function.iterate_succ_apply', hq, hp, Polynomial.eval_comp]

/-- Inverse branches of arbitrary return depth exist away from the positive
critical orbit. The branch may cross the basin frontier. -/
theorem return_inverse_branch (c : ℂ) (n : ℕ) {V : Set ℂ}
    (hVo : IsOpen V) (hVs : IsSimplyConnected V)
    (havoid : ∀ m : ℕ, 0 < m → (Tantibar c)^[m] 0 ∉ V)
    {a b : ℂ} (ha : a ∈ V)
    (hb : (parabolic_characteristic_component_properties.returnMap c)^[n] b = a) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ InjOn g V ∧
      (∀ w ∈ V, (parabolic_characteristic_component_properties.returnMap c)^[n] (g w) = w) ∧
      g a = b := by
  obtain ⟨p, hp⟩ := return_iterate_polynomial c n
  have hcrit : ∀ w : ℂ, p.eval w ∈ V → p.derivative.eval w ≠ 0 := by
    intro w hw hd
    have hd' : deriv ((parabolic_characteristic_component_properties.returnMap c)^[n]) w = 0 := by
      rw [hp, Polynomial.deriv]
      exact hd
    obtain ⟨m, hm, he⟩ := critical_return_iterate_value c n w hd'
    apply havoid m hm
    rw [← he, hp]
    exact hw
  rw [hp] at hb ⊢
  exact polynomial_inverse_branch hVo hVs hcrit ha hb

end Submission.Obl.parabolic_characteristic_component_attachment
