import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.Christoffel

/-!
# Change of coordinates for Christoffel symbols

If `G x v w = Gt (ψ x) (Dψ x v) (Dψ x w)` near `u` (the metric `G` is the pullback of `Gt` by a
`C²` change of coordinates `ψ`), then `Dψ (Γ v w) = Γt (Dψ v) (Dψ w) + D²ψ v w`
(`christoffel_change`). Consequently the covariant acceleration `c'' + Γ (c', c')` of a curve
transforms as a vector (`covariant_accel_change`), and its pairing with a transformed vector is
chart independent (`covariant_pairing_change`). Used to match the boundary terms of the second
variation at the nodes of a chart chain (Myers backup inside o083).
-/

set_option maxSynthPendingDepth 4

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace ParallelTransport

open Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The derivative of a pulled-back metric. -/
theorem fderiv_pullback {G Gt : E → E →L[ℝ] E →L[ℝ] ℝ} {ψ : E → E} {V : Set E} (hV : IsOpen V)
    {u : E} (hu : u ∈ V)
    (hpull : ∀ x ∈ V, ∀ v w, G x v w = Gt (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w))
    (hψ : ContDiffAt ℝ 2 ψ u) (hGt : DifferentiableAt ℝ Gt (ψ u))
    (hG : DifferentiableAt ℝ G u) (z v w : E) :
    fderiv ℝ G u z v w =
      fderiv ℝ Gt (ψ u) (fderiv ℝ ψ u z) (fderiv ℝ ψ u v) (fderiv ℝ ψ u w) +
        Gt (ψ u) (fderiv ℝ (fderiv ℝ ψ) u z v) (fderiv ℝ ψ u w) +
        Gt (ψ u) (fderiv ℝ ψ u v) (fderiv ℝ (fderiv ℝ ψ) u z w) := by
  have hL : fderiv ℝ (fun x => G x v w) u z = fderiv ℝ G u z v w := by
    have h1 : HasFDerivAt (fun x => G x v w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).comp (fderiv ℝ G u))) u := by
      have := (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).hasFDerivAt.comp u hG.hasFDerivAt
      exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp u this
    rw [h1.fderiv]
    rfl
  have heq : (fun x => G x v w) =ᶠ[𝓝 u]
      (fun x => Gt (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w)) := by
    filter_upwards [hV.mem_nhds hu] with x hx
    exact hpull x hx v w
  have hψ1 : DifferentiableAt ℝ ψ u := hψ.differentiableAt (by norm_num)
  have hDψ : DifferentiableAt ℝ (fderiv ℝ ψ) u :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : HasFDerivAt (fun x => Gt (ψ x)) ((fderiv ℝ Gt (ψ u)).comp (fderiv ℝ ψ u)) u :=
    hGt.hasFDerivAt.comp u hψ1.hasFDerivAt
  have hBv : HasFDerivAt (fun x => fderiv ℝ ψ x v)
      ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ ψ) u)) u :=
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp u hDψ.hasFDerivAt
  have hBw : HasFDerivAt (fun x => fderiv ℝ ψ x w)
      ((ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ (fderiv ℝ ψ) u)) u :=
    (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp u hDψ.hasFDerivAt
  have hR := (hA.clm_apply hBv).clm_apply hBw
  rw [← hL, heq.fderiv_eq, hR.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply]
  ring

/-- Transformation law of the Christoffel symbols under a change of coordinates. -/
theorem christoffel_change {G Gt : E → E →L[ℝ] E →L[ℝ] ℝ} {ψ : E → E} {V : Set E}
    (hV : IsOpen V) {u : E} (hu : u ∈ V)
    (hpull : ∀ x ∈ V, ∀ v w, G x v w = Gt (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w))
    (hψ : ContDiffAt ℝ 2 ψ u) (hsurj : Function.Surjective (fderiv ℝ ψ u))
    (hGt : DifferentiableAt ℝ Gt (ψ u)) (hG : DifferentiableAt ℝ G u)
    (hsymmt : ∀ x a b, Gt x a b = Gt x b a)
    (hpos : ∀ v, v ≠ 0 → 0 < G u v v) (hpost : ∀ v, v ≠ 0 → 0 < Gt (ψ u) v v) (v w : E) :
    fderiv ℝ ψ u (christoffel G u v w) =
      christoffel Gt (ψ u) (fderiv ℝ ψ u v) (fderiv ℝ ψ u w) + fderiv ℝ (fderiv ℝ ψ) u v w := by
  have hsym2 : ∀ a b, fderiv ℝ (fderiv ℝ ψ) u a b = fderiv ℝ (fderiv ℝ ψ) u b a :=
    hψ.isSymmSndFDerivAt (by simp)
  have hP := fun z a b => fderiv_pullback hV hu hpull hψ hGt hG z a b
  -- pairing with every transformed vector
  have key : ∀ z, Gt (ψ u) (fderiv ℝ ψ u (christoffel G u v w)) (fderiv ℝ ψ u z) =
      Gt (ψ u) (christoffel Gt (ψ u) (fderiv ℝ ψ u v) (fderiv ℝ ψ u w) +
        fderiv ℝ (fderiv ℝ ψ) u v w) (fderiv ℝ ψ u z) := by
    intro z
    rw [← hpull u hu, christoffel_spec hpos, map_add, ContinuousLinearMap.add_apply,
      christoffel_spec hpost]
    simp only [christoffelLower, lowerOf_apply]
    rw [hP v w z, hP w v z, hP z v w]
    have e1 : Gt (ψ u) (fderiv ℝ (fderiv ℝ ψ) u w v) (fderiv ℝ ψ u z) =
        Gt (ψ u) (fderiv ℝ (fderiv ℝ ψ) u v w) (fderiv ℝ ψ u z) := by rw [hsym2 w v]
    have e2 : Gt (ψ u) (fderiv ℝ ψ u w) (fderiv ℝ (fderiv ℝ ψ) u v z) =
        Gt (ψ u) (fderiv ℝ (fderiv ℝ ψ) u z v) (fderiv ℝ ψ u w) := by
      rw [hsymmt, hsym2 v z]
    have e3 : Gt (ψ u) (fderiv ℝ ψ u v) (fderiv ℝ (fderiv ℝ ψ) u w z) =
        Gt (ψ u) (fderiv ℝ ψ u v) (fderiv ℝ (fderiv ℝ ψ) u z w) := by rw [hsym2 w z]
    linear_combination (1 / 2 : ℝ) * e1 + (1 / 2 : ℝ) * e2 + (1 / 2 : ℝ) * e3
  -- `Dψ` is onto, and `Gt (ψ u)` is nondegenerate
  set X := fderiv ℝ ψ u (christoffel G u v w) -
    (christoffel Gt (ψ u) (fderiv ℝ ψ u v) (fderiv ℝ ψ u w) + fderiv ℝ (fderiv ℝ ψ) u v w)
    with hX
  have hX0 : ∀ z', Gt (ψ u) X z' = 0 := by
    intro z'
    obtain ⟨z, rfl⟩ := hsurj z'
    rw [hX, map_sub, ContinuousLinearMap.sub_apply, key z, sub_self]
  by_contra hne
  have hXne : X ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0)
  have := hpost X hXne
  rw [hX0 X] at this
  exact lt_irrefl 0 this

/-- The covariant acceleration of a curve transforms as a vector under a change of
coordinates. -/
theorem covariant_accel_change {G Gt : E → E →L[ℝ] E →L[ℝ] ℝ} {ψ : E → E} {V : Set E}
    (hV : IsOpen V) {c c' c'' : ℝ → E} {s : ℝ} (hcV : c s ∈ V)
    (hpull : ∀ x ∈ V, ∀ v w, G x v w = Gt (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w))
    (hψ : ContDiffAt ℝ 2 ψ (c s)) (hsurj : Function.Surjective (fderiv ℝ ψ (c s)))
    (hGt : DifferentiableAt ℝ Gt (ψ (c s))) (hG : DifferentiableAt ℝ G (c s))
    (hsymmt : ∀ x a b, Gt x a b = Gt x b a)
    (hpos : ∀ v, v ≠ 0 → 0 < G (c s) v v) (hpost : ∀ v, v ≠ 0 → 0 < Gt (ψ (c s)) v v)
    (hc : ∀ᶠ r in 𝓝 s, HasDerivAt c (c' r) r) (hc' : HasDerivAt c' (c'' s) s) :
    HasDerivAt (fun r => fderiv ℝ ψ (c r) (c' r))
        (fderiv ℝ (fderiv ℝ ψ) (c s) (c' s) (c' s) + fderiv ℝ ψ (c s) (c'' s)) s ∧
      fderiv ℝ (fderiv ℝ ψ) (c s) (c' s) (c' s) + fderiv ℝ ψ (c s) (c'' s) +
          christoffel Gt (ψ (c s)) (fderiv ℝ ψ (c s) (c' s)) (fderiv ℝ ψ (c s) (c' s)) =
        fderiv ℝ ψ (c s) (c'' s + christoffel G (c s) (c' s) (c' s)) := by
  have hDψ : DifferentiableAt ℝ (fderiv ℝ ψ) (c s) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcs : HasDerivAt c (c' s) s := hc.self_of_nhds
  constructor
  · have h1 : HasDerivAt (fun r => fderiv ℝ ψ (c r)) (fderiv ℝ (fderiv ℝ ψ) (c s) (c' s)) s :=
      hDψ.hasFDerivAt.comp_hasDerivAt s hcs
    have := h1.clm_apply hc'
    simpa only [add_comm] using this
  · rw [map_add, christoffel_change hV hcV hpull hψ hsurj hGt hG hsymmt hpos hpost]
    abel

/-- The pairing of a covariant acceleration with a vector is chart independent. -/
theorem covariant_pairing_change {G Gt : E → E →L[ℝ] E →L[ℝ] ℝ} {ψ : E → E} {V : Set E}
    {x : E} (hx : x ∈ V)
    (hpull : ∀ x ∈ V, ∀ v w, G x v w = Gt (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w))
    (a T : E) :
    Gt (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x T) = G x a T :=
  (hpull x hx a T).symm

end ParallelTransport

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
