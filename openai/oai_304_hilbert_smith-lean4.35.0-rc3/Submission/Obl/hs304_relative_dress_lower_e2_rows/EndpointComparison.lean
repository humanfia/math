/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/EndpointComparison.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.FiberTransport

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open ContinuousMap

noncomputable section

variable {E B Z : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace Z]

/-- The tail of a path, continuously parametrized by its starting time. -/
def pathTail {b₀ b₁ : B} (γ : Path b₀ b₁) :
    C(unitInterval, C(unitInterval, B)) :=
  (⟨fun st => γ (Set.Icc.convexComb st.1 1 st.2),
    γ.continuous.comp (Set.Icc.continuous_convexComb_prod.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))⟩ :
        C(unitInterval × unitInterval, B)).curry

@[simp]
theorem pathTail_start {b₀ b₁ : B} (γ : Path b₀ b₁) (s : unitInterval) :
    pathTail γ s 0 = γ s := by simp [pathTail]

@[simp]
theorem pathTail_end {b₀ b₁ : B} (γ : Path b₀ b₁) (s : unitInterval) :
    pathTail γ s 1 = b₁ := by simp [pathTail]

@[simp]
theorem pathTail_zero {b₀ b₁ : B} (γ : Path b₀ b₁) :
    pathTail γ 0 = γ.toContinuousMap := by ext t; simp [pathTail]

@[simp]
theorem pathTail_one {b₀ b₁ : B} (γ : Path b₀ b₁) :
    pathTail γ 1 = ContinuousMap.const unitInterval b₁ := by ext t; simp [pathTail]

namespace PathLifting

variable {p : C(E, B)} (P : PathLifting p) {b₀ b₁ : B}

/-- Initial data for transporting an arbitrary lift along the untraversed
tail of its base path. -/
def endpointLiftData (γ : Path b₀ b₁) (L : C(unitInterval × Z, E))
    (hproj : ∀ t z, p (L (t, z)) = γ t) : C(unitInterval × Z, LiftData p) where
  toFun tz := ⟨(L tz, pathTail γ tz.1),
    (hproj tz.1 tz.2).trans (pathTail_start γ tz.1).symm⟩
  continuous_toFun := (L.continuous.prodMk
    ((pathTail γ).continuous.comp continuous_fst)).subtype_mk _

/-- The endpoint of an arbitrary lift is homotopic, within its strict
fiber, to the endpoint of the chosen universal lift. This is a parameterized
comparison; no uniqueness of lifts is asserted. -/
def endpointTailHomotopy (γ : Path b₀ b₁) (g : C(Z, Fiber p b₀)) (k : C(Z, Fiber p b₁))
    (L : C(unitInterval × Z, E)) (h₀ : ∀ z, L (0, z) = (g z).val)
    (h₁ : ∀ z, L (1, z) = (k z).val) (hproj : ∀ t z, p (L (t, z)) = γ t) :
    ((P.fiberTransport γ).comp g).Homotopy
      ((P.fiberTransport (Path.refl b₁)).comp k) where
  toFun tz := ⟨P.lift (1, endpointLiftData γ L hproj tz),
    (P.projects 1 _).trans (pathTail_end γ tz.1)⟩
  continuous_toFun := (P.lift.continuous.comp (continuous_const.prodMk
    (endpointLiftData γ L hproj).continuous)).subtype_mk _
  map_zero_left z := by
    apply Subtype.ext
    change P.lift (1, endpointLiftData γ L hproj (0, z)) =
      P.lift (1, pathLiftData γ (g z))
    congr 1
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · exact h₀ z
    · exact pathTail_zero γ
  map_one_left z := by
    apply Subtype.ext
    change P.lift (1, endpointLiftData γ L hproj (1, z)) =
      P.lift (1, pathLiftData (Path.refl b₁) (k z))
    congr 1
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · exact h₁ z
    · exact pathTail_one γ

/-- Endpoint comparison with the original endpoint map as target. -/
def endpointComparisonHomotopy (γ : Path b₀ b₁) (g : C(Z, Fiber p b₀))
    (k : C(Z, Fiber p b₁)) (L : C(unitInterval × Z, E))
    (h₀ : ∀ z, L (0, z) = (g z).val) (h₁ : ∀ z, L (1, z) = (k z).val)
    (hproj : ∀ t z, p (L (t, z)) = γ t) :
    ((P.fiberTransport γ).comp g).Homotopy k :=
  (P.endpointTailHomotopy γ g k L h₀ h₁ hproj).trans
    (((P.fiberTransportReflHomotopy b₁).comp (Homotopy.refl k)).symm)

/-- The inclusion of a strict fiber into the total space. -/
def fiberInclusion (b : B) : C(Fiber p b, E) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The chosen lifted paths form a homotopy in the total space. -/
def fiberLiftHomotopy (γ : Path b₀ b₁) :
    (fiberInclusion (p := p) b₀).Homotopy
      ((fiberInclusion (p := p) b₁).comp (P.fiberTransport γ)) where
  toFun te := P.lift (te.1, pathLiftData γ te.2)
  continuous_toFun := P.lift.continuous.comp
    (continuous_fst.prodMk ((pathLiftData γ).continuous.comp continuous_snd))
  map_zero_left _ := P.initial _
  map_one_left _ := rfl

@[simp]
theorem fiberLiftHomotopy_projects (γ : Path b₀ b₁) (t : unitInterval)
    (e : Fiber p b₀) : p (P.fiberLiftHomotopy γ (t, e)) = γ t := P.projects _ _

/-- Fiber transport respects path concatenation up to a specified homotopy. -/
def fiberTransportTransHomotopy {b₂ : B} (γ : Path b₀ b₁) (δ : Path b₁ b₂) :
    (P.fiberTransport (γ.trans δ)).Homotopy
      ((P.fiberTransport δ).comp (P.fiberTransport γ)) := by
  let L := (P.fiberLiftHomotopy γ).trans
    ((P.fiberLiftHomotopy δ).comp (Homotopy.refl (P.fiberTransport γ)))
  apply P.endpointComparisonHomotopy (γ.trans δ) (ContinuousMap.id _) _ L.toContinuousMap
  · intro e
    exact L.apply_zero e
  · intro e
    exact L.apply_one e
  · intro t e
    change p (L (t, e)) = (γ.trans δ) t
    dsimp only [L]
    rw [Homotopy.trans_apply, Path.trans_apply]
    split_ifs <;> simp [Homotopy.comp_apply]

end PathLifting

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
