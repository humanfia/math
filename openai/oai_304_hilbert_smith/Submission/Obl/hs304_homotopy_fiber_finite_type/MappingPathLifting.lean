import Mathlib

namespace Submission.Obl.hs304_homotopy_fiber_finite_type

open unitInterval

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The concrete mapping-path homotopy fiber in the frozen statement. -/
abbrev MappingPathFiber (X B : TopCat.{0}) (f : C(X, B)) (b : B) :=
  {p : X × C(unitInterval, B) // p.2 0 = f p.1 ∧ p.2 1 = b}

/-- The mapping-path projection has the homotopy lifting property.
The prefix traversed in the base has variable length, so at time zero the
lift is exactly the supplied starting map. -/
theorem mappingPath_homotopy_lift (X B Y : TopCat.{0}) (f : C(X, B)) (b : B)
    (g : C(Y, MappingPathFiber X B f b)) (H : C(unitInterval × Y, X))
    (h₀ : ∀ y, H (0, y) = (g y).val.1) :
    ∃ L : C(unitInterval × Y, MappingPathFiber X B f b),
      (∀ y, L (0, y) = g y) ∧ (∀ z, (L z).val.1 = H z) := by
  let r : (unitInterval × Y) × unitInterval → ℝ := fun z =>
    (1 + (z.1.1 : ℝ)) * (z.2 : ℝ) - (z.1.1 : ℝ)
  have hr : Continuous r := by fun_prop
  have hg₀ (y : Y) : (g y).val.2 0 = f (H (0, y)) := by
    rw [(g y).property.1, h₀]
  let Γ : (unitInterval × Y) × unitInterval → B := fun z =>
    if r z ≤ 0 then f (H (Set.projIcc 0 1 zero_le_one (-r z), z.1.2))
    else (g z.1.2).val.2 (Set.projIcc 0 1 zero_le_one (r z))
  have hΓ : Continuous Γ := by
    apply continuous_if_le hr continuous_const
    · exact (show Continuous (fun z : (unitInterval × Y) × unitInterval =>
        f (H (Set.projIcc 0 1 zero_le_one (-r z), z.1.2))) by fun_prop).continuousOn
    · exact (show Continuous (fun z : (unitInterval × Y) × unitInterval =>
        (g z.1.2).val.2 (Set.projIcc 0 1 zero_le_one (r z))) by fun_prop).continuousOn
    · intro z hz
      simp only [hz, neg_zero, Set.projIcc_left]
      exact (hg₀ z.1.2).symm
  let G : C((unitInterval × Y) × unitInterval, B) := ⟨Γ, hΓ⟩
  have hsource (t : unitInterval) (y : Y) : G ((t, y), 0) = f (H (t, y)) := by
    change Γ ((t, y), 0) = _
    simp [Γ, r, Set.projIcc_of_mem, t.property]
    intro hneg
    exact (not_lt_of_ge t.property.1 hneg).elim
  have htarget (t : unitInterval) (y : Y) : G ((t, y), 1) = b := by
    change Γ ((t, y), 1) = _
    simp [Γ, r, (g y).property.2]
  let L : C(unitInterval × Y, MappingPathFiber X B f b) :=
    ⟨fun z => ⟨(H z, G.curry z), hsource z.1 z.2, htarget z.1 z.2⟩,
      (H.continuous.prodMk G.curry.continuous).subtype_mk _⟩
  refine ⟨L, ?_, fun z => rfl⟩
  intro y
  apply Subtype.ext
  apply Prod.ext
  · exact h₀ y
  · apply ContinuousMap.ext
    intro s
    change Γ ((0, y), s) = (g y).val.2 s
    by_cases hs : (s : ℝ) ≤ 0
    · have hs₀ : s = 0 := Subtype.ext (le_antisymm hs s.property.1)
      subst s
      simp [Γ, r, hg₀]
    · simp [Γ, r, hs, Set.projIcc_of_mem, s.property]

/-- The actual fiber over a based point is the genuine based loop space, with
its compact-open topology. -/
def mappingPath_fiber_homeomorph (X B : TopCat.{0}) (f : C(X, B))
    (x : X) (b : B) (hfx : f x = b) :
    {p : MappingPathFiber X B f b // p.val.1 = x} ≃ₜ Path b b where
  toFun p :=
    { toContinuousMap := p.val.val.2
      source' := by
        change p.val.val.2 0 = b
        rw [p.val.property.1, p.property, hfx]
      target' := p.val.property.2 }
  invFun γ := ⟨⟨(x, γ.toContinuousMap), γ.source.trans hfx.symm, γ.target⟩, rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact p.property.symm
    · rfl
  right_inv γ := by ext t; rfl
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : {p : MappingPathFiber X B f b // p.val.1 = x} × unitInterval =>
      z.1.val.val.2 z.2)
    fun_prop
  continuous_invFun := by
    have hc : Continuous (fun γ : Path b b => γ.toContinuousMap) := continuous_induced_dom
    exact ((continuous_const.prodMk hc).subtype_mk _).subtype_mk _

end Submission.Obl.hs304_homotopy_fiber_finite_type
