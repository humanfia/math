import Submission.Obl.hs304_homotopy_fiber_rational_acyclic.PathModel

namespace Submission.Obl.hs304_homotopy_fiber_rational_acyclic

open scoped ContinuousMap

noncomputable section

universe u v w

variable {X : Type u} {Y : Type v} {A : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]

private abbrev clamp (s : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one s

private theorem clamp_coe (t : unitInterval) : clamp (t : ℝ) = t :=
  Set.projIcc_val zero_le_one t

private theorem continuous_clamp : Continuous clamp := continuous_projIcc

/-- Append the initial part of a prescribed base homotopy to an existing path.
The moving joining time is `1 / (1 + t)`, so at time zero the original path
is recovered without any change of parameter. -/
noncomputable def endpointLiftPath (f : C(X, Y))
    (g : C(A, MappingPath f)) (H : C(unitInterval × A, Y))
    (h : ∀ a, mappingPathEndpoint f (g a) = H (0, a))
    (t : unitInterval) (a : A) : C(unitInterval, Y) where
  toFun s := if (1 + (t : ℝ)) * (s : ℝ) ≤ 1 then
      (g a).1.2 (clamp ((1 + (t : ℝ)) * (s : ℝ)))
    else H (clamp ((1 + (t : ℝ)) * (s : ℝ) - 1), a)
  continuous_toFun := by
    apply Continuous.if_le
    · exact (g a).1.2.continuous.comp (continuous_clamp.comp (by fun_prop))
    · exact H.continuous.comp ((continuous_clamp.comp (by fun_prop)).prodMk continuous_const)
    · fun_prop
    · fun_prop
    · intro s hs
      simp only [hs, sub_self]
      change (g a).1.2 (clamp 1) = H (clamp 0, a)
      simpa only [show clamp 1 = (1 : unitInterval) from clamp_coe 1,
        show clamp 0 = (0 : unitInterval) from clamp_coe 0] using (show (g a).1.2 1 = H (0, a) from h a)

/-- Appending base-homotopy paths depends continuously on all parameters. -/
theorem continuous_endpointLiftPath (f : C(X, Y))
    (g : C(A, MappingPath f)) (H : C(unitInterval × A, Y))
    (h : ∀ a, mappingPathEndpoint f (g a) = H (0, a)) :
    Continuous (fun z : unitInterval × A => endpointLiftPath f g H h z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (unitInterval × A) × unitInterval =>
    if (1 + (z.1.1 : ℝ)) * (z.2 : ℝ) ≤ 1 then
      (g z.1.2).1.2 (clamp ((1 + (z.1.1 : ℝ)) * (z.2 : ℝ)))
    else H (clamp ((1 + (z.1.1 : ℝ)) * (z.2 : ℝ) - 1), z.1.2))
  apply Continuous.if_le
  · have hg : Continuous (fun z : (unitInterval × A) × unitInterval =>
        (g z.1.2).1.2) := by fun_prop
    exact hg.eval (continuous_clamp.comp (by fun_prop))
  · exact H.continuous.comp ((continuous_clamp.comp (by fun_prop)).prodMk (by fun_prop))
  · fun_prop
  · fun_prop
  · intro z hz
    simp only [hz, sub_self]
    change (g z.1.2).1.2 (clamp 1) = H (clamp 0, z.1.2)
    simpa only [show clamp 1 = (1 : unitInterval) from clamp_coe 1,
      show clamp 0 = (0 : unitInterval) from clamp_coe 0] using (show (g z.1.2).1.2 1 = H (0, z.1.2) from h z.1.2)

@[simp] theorem endpointLiftPath_source (f : C(X, Y))
    (g : C(A, MappingPath f)) (H : C(unitInterval × A, Y))
    (h : ∀ a, mappingPathEndpoint f (g a) = H (0, a))
    (t : unitInterval) (a : A) :
    endpointLiftPath f g H h t a 0 = f (g a).1.1 := by
  simp only [endpointLiftPath, ContinuousMap.coe_mk, show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero,
    zero_le_one, ↓reduceIte]
  rw [show clamp 0 = (0 : unitInterval) from clamp_coe 0]
  exact (g a).2

@[simp] theorem endpointLiftPath_zero (f : C(X, Y))
    (g : C(A, MappingPath f)) (H : C(unitInterval × A, Y))
    (h : ∀ a, mappingPathEndpoint f (g a) = H (0, a)) (a : A) :
    endpointLiftPath f g H h 0 a = (g a).1.2 := by
  ext s
  simp only [endpointLiftPath, ContinuousMap.coe_mk, show ((0 : unitInterval) : ℝ) = 0 from rfl,
    add_zero, one_mul, s.2.2, ↓reduceIte, clamp_coe]

@[simp] theorem endpointLiftPath_target (f : C(X, Y))
    (g : C(A, MappingPath f)) (H : C(unitInterval × A, Y))
    (h : ∀ a, mappingPathEndpoint f (g a) = H (0, a))
    (t : unitInterval) (a : A) :
    endpointLiftPath f g H h t a 1 = H (t, a) := by
  simp only [endpointLiftPath, ContinuousMap.coe_mk,
    show ((1 : unitInterval) : ℝ) = 1 from rfl, mul_one]
  split_ifs with ht
  · have ht0 : t = 0 := Subtype.ext (by dsimp; linarith [t.2.1])
    subst t
    simpa only [show ((0 : unitInterval) : ℝ) = 0 from rfl, add_zero,
      show clamp 1 = (1 : unitInterval) from clamp_coe 1] using
      (show (g a).1.2 1 = H (0, a) from h a)
  · rw [add_sub_cancel_left, clamp_coe]

/-- An explicit lift of any homotopy through the mapping-path endpoint projection. -/
noncomputable def mappingPathEndpointLift (f : C(X, Y))
    (g : C(A, MappingPath f)) (H : C(unitInterval × A, Y))
    (h : ∀ a, mappingPathEndpoint f (g a) = H (0, a)) :
    C(unitInterval × A, MappingPath f) where
  toFun z := ⟨((g z.2).1.1, endpointLiftPath f g H h z.1 z.2),
    endpointLiftPath_source f g H h z.1 z.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((mappingPathProjection f).continuous.comp
      (g.continuous.comp continuous_snd)).prodMk (continuous_endpointLiftPath f g H h)

@[simp] theorem mappingPathEndpointLift_zero (f : C(X, Y))
    (g : C(A, MappingPath f)) (H : C(unitInterval × A, Y))
    (h : ∀ a, mappingPathEndpoint f (g a) = H (0, a)) (a : A) :
    mappingPathEndpointLift f g H h (0, a) = g a := by
  apply Subtype.ext
  exact Prod.ext rfl (endpointLiftPath_zero f g H h a)

@[simp] theorem mappingPathEndpointLift_endpoint (f : C(X, Y))
    (g : C(A, MappingPath f)) (H : C(unitInterval × A, Y))
    (h : ∀ a, mappingPathEndpoint f (g a) = H (0, a)) (z : unitInterval × A) :
    mappingPathEndpoint f (mappingPathEndpointLift f g H h z) = H z :=
  endpointLiftPath_target f g H h z.1 z.2

end

end Submission.Obl.hs304_homotopy_fiber_rational_acyclic
