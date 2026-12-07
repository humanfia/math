import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.HomotopyFiber

/-!
Original work from o029, session x0165, commits 8e0acde and dc89936.
The allowed pinned-source adaptation in BasepointPath retains its own attribution.

# The homotopy-fiber projection has the homotopy lifting property

A variable-length initial path segment gives a lift which agrees exactly
with its prescribed initial map. Its path time is `(1+s)t-s`: the negative
part traverses the base homotopy backwards, and the positive part traverses
the original fiber path.
-/

namespace Submission.Obl.hs304_postnikov_mapping_fiber_homotopy

open scoped Topology unitInterval

universe u v

namespace HomotopyFiber

noncomputable section

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
variable {Z : Type v} [TopologicalSpace Z]

/-- Path time after allocating an initial segment to the reverse base homotopy. -/
def liftTime (s t : unitInterval) : ℝ := (1 + (s : ℝ)) * (t : ℝ) - s

/-- Clipping of real time to the unit interval. -/
def clipTime (t : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one t

@[simp] theorem clipTime_coe (t : unitInterval) : clipTime (t : ℝ) = t :=
  Set.projIcc_val zero_le_one t

/-- The path coordinate of the lifted homotopy. -/
def liftPath (f : C(X, Y)) (y : Y) (H : C(unitInterval × Z, X))
    (g : C(Z, Fiber f y))
    (h₀ : ∀ z, H (0, z) = projection f y (g z))
    (z : unitInterval × Z) : C(unitInterval, Y) where
  toFun t := if liftTime z.1 t ≤ 0 then
      f (H (clipTime (-liftTime z.1 t), z.2))
    else (path f y (g z.2)).extend (liftTime z.1 t)
  continuous_toFun := by
    apply Continuous.if_le
    · dsimp -failIfUnchanged only [liftTime, clipTime]
      fun_prop
    · dsimp -failIfUnchanged only [liftTime]
      fun_prop
    · change Continuous (fun t : unitInterval => (1 + (z.1 : ℝ)) * (t : ℝ) - z.1)
      fun_prop
    · exact continuous_const
    · intro t ht
      rw [ht]
      simp only [neg_zero, show clipTime 0 = 0 from clipTime_coe 0, Path.extend_zero]
      exact congrArg f (h₀ z.2)

/-- Joint continuity of the lifted path coordinate, including when its initial
segment has length zero. -/
theorem continuous_liftPath (f : C(X, Y)) (y : Y) (H : C(unitInterval × Z, X))
    (g : C(Z, Fiber f y)) (h₀ : ∀ z, H (0, z) = projection f y (g z)) :
    Continuous (fun z : (unitInterval × Z) × unitInterval => liftPath f y H g h₀ z.1 z.2) := by
  change Continuous (fun z : (unitInterval × Z) × unitInterval =>
    if liftTime z.1.1 z.2 ≤ 0 then
      f (H (clipTime (-liftTime z.1.1 z.2), z.1.2))
    else (path f y (g z.1.2)).extend (liftTime z.1.1 z.2))
  have hext : Continuous (fun z : Z × ℝ => (path f y (g z.1)).extend z.2) :=
    Path.continuous_uncurry_extend_of_continuous_family
      (fun z => path f y (g z)) (by
        change Continuous (fun z : Z × unitInterval => (g z.1).val.2 z.2)
        fun_prop)
  apply Continuous.if_le
  · dsimp only [liftTime, clipTime]
    fun_prop
  · exact hext.comp (show Continuous (fun z : (unitInterval × Z) × unitInterval =>
      (z.1.2, liftTime z.1.1 z.2)) by dsimp only [liftTime]; fun_prop)
  · dsimp only [liftTime]
    fun_prop
  · exact continuous_const
  · intro z hz
    rw [hz]
    simp only [neg_zero, show clipTime 0 = 0 from clipTime_coe 0, Path.extend_zero]
    exact congrArg f (h₀ z.1.2)

/-- The lifted path starts over the current base point. -/
theorem liftPath_zero (f : C(X, Y)) (y : Y) (H : C(unitInterval × Z, X))
    (g : C(Z, Fiber f y)) (h₀ : ∀ z, H (0, z) = projection f y (g z))
    (z : unitInterval × Z) : liftPath f y H g h₀ z 0 = f (H z) := by
  change (if liftTime z.1 0 ≤ 0 then f (H (clipTime (-liftTime z.1 0), z.2))
    else _) = f (H z)
  have ht : liftTime z.1 0 = -(z.1 : ℝ) := by simp [liftTime]
  rw [ht, ite_eq_left (neg_nonpos.mpr z.1.property.1), neg_neg, clipTime_coe]

/-- The lifted path ends at the fixed target point. -/
theorem liftPath_one (f : C(X, Y)) (y : Y) (H : C(unitInterval × Z, X))
    (g : C(Z, Fiber f y)) (h₀ : ∀ z, H (0, z) = projection f y (g z))
    (z : unitInterval × Z) : liftPath f y H g h₀ z 1 = y := by
  change (if liftTime z.1 1 ≤ 0 then _
    else (path f y (g z.2)).extend (liftTime z.1 1)) = y
  have ht : liftTime z.1 1 = 1 := by simp [liftTime]
  rw [ht, ite_eq_right (by norm_num : ¬(1 : ℝ) ≤ 0)]
  exact (path f y (g z.2)).extend_one

/-- At the initial time the lifted path equals the given path without reparametrization. -/
theorem liftPath_initial (f : C(X, Y)) (y : Y) (H : C(unitInterval × Z, X))
    (g : C(Z, Fiber f y)) (h₀ : ∀ z, H (0, z) = projection f y (g z)) (z : Z) :
    liftPath f y H g h₀ (0, z) = (g z).val.2 := by
  apply ContinuousMap.ext
  intro t
  change (if liftTime 0 t ≤ 0 then f (H (clipTime (-liftTime 0 t), z))
    else (path f y (g z)).extend (liftTime 0 t)) = (g z).val.2 t
  have ht : liftTime 0 t = (t : ℝ) := by simp [liftTime]
  rw [ht]
  split_ifs with h
  · have heq : t = 0 := Subtype.ext (le_antisymm h t.property.1)
    subst t
    change f (H (clipTime (-0), z)) = (g z).val.2 0
    simp only [neg_zero, show clipTime 0 = 0 from clipTime_coe 0]
    exact (congrArg f (h₀ z)).trans (g z).property.1.symm
  · exact Path.extend_apply _ t.property

/-- A strict lift of an arbitrary base homotopy through the homotopy-fiber projection. -/
def homotopyLift (f : C(X, Y)) (y : Y) (H : C(unitInterval × Z, X))
    (g : C(Z, Fiber f y)) (h₀ : ∀ z, H (0, z) = projection f y (g z)) :
    C(unitInterval × Z, Fiber f y) where
  toFun z := ⟨(H z, liftPath f y H g h₀ z),
    liftPath_zero f y H g h₀ z, liftPath_one f y H g h₀ z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact H.continuous
    · exact ContinuousMap.continuous_of_continuous_uncurry _ (continuous_liftPath f y H g h₀)

@[simp] theorem homotopyLift_initial (f : C(X, Y)) (y : Y) (H : C(unitInterval × Z, X))
    (g : C(Z, Fiber f y)) (h₀ : ∀ z, H (0, z) = projection f y (g z)) (z : Z) :
    homotopyLift f y H g h₀ (0, z) = g z := by
  apply Subtype.ext
  apply Prod.ext
  · exact h₀ z
  · exact liftPath_initial f y H g h₀ z

@[simp] theorem projection_homotopyLift (f : C(X, Y)) (y : Y) (H : C(unitInterval × Z, X))
    (g : C(Z, Fiber f y)) (h₀ : ∀ z, H (0, z) = projection f y (g z))
    (z : unitInterval × Z) : projection f y (homotopyLift f y H g h₀ z) = H z := rfl

/-- The projection of a homotopy fiber has the homotopy lifting property for every space. -/
theorem projection_homotopy_lifting (f : C(X, Y)) (y : Y) (H : C(unitInterval × Z, X))
    (g : C(Z, Fiber f y)) (h₀ : ∀ z, H (0, z) = projection f y (g z)) :
    ∃ L : C(unitInterval × Z, Fiber f y), (∀ z, L (0, z) = g z) ∧
      ∀ z, projection f y (L z) = H z :=
  ⟨homotopyLift f y H g h₀, homotopyLift_initial f y H g h₀,
    projection_homotopyLift f y H g h₀⟩

/-- The same lifting property with homotopy time in the second coordinate. -/
theorem projection_homotopy_lifting_right (f : C(X, Y)) (y : Y) (H : C(Z × unitInterval, X))
    (g : C(Z, Fiber f y)) (h₀ : ∀ z, H (z, 0) = projection f y (g z)) :
    ∃ L : C(Z × unitInterval, Fiber f y), (∀ z, L (z, 0) = g z) ∧
      ∀ z, projection f y (L z) = H z := by
  let H' := H.comp ContinuousMap.prodSwap
  obtain ⟨L, hL₀, hL⟩ := projection_homotopy_lifting f y H' g h₀
  exact ⟨L.comp ContinuousMap.prodSwap, hL₀, fun z => hL z.swap⟩

/-- The actual fiber of the projection over `x` is the space of paths from `f x` to `y`. -/
def projectionFiberHomeomorph (f : C(X, Y)) (y : Y) (x : X) :
    {z : Fiber f y // projection f y z = x} ≃ₜ Path (f x) y where
  toFun z := ⟨z.val.val.2,
    z.val.property.1.trans (congrArg f z.property), z.val.property.2⟩
  invFun p := ⟨⟨(x, p.toContinuousMap), p.source, p.target⟩, rfl⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact z.property.symm
    · rfl
  right_inv p := by
    apply Path.ext
    rfl
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_const.prodMk continuous_induced_dom

/-- The space of paths ending at a fixed point contracts by deleting the initial segment. -/
def pathContraction (y : Y) :
    ContinuousMap.Homotopy (ContinuousMap.id (Fiber (ContinuousMap.id Y) y))
      (ContinuousMap.const _ (basepoint (ContinuousMap.id Y) y)) where
  toFun z := ⟨(z.2.val.2 z.1,
    ⟨fun t => z.2.val.2 (suffixTime z.1 t), by dsimp only [suffixTime]; fun_prop⟩),
    by simp, by
      change z.2.val.2 (suffixTime z.1 1) = y
      rw [suffixTime_one_right]
      exact z.2.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · fun_prop
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : (unitInterval × Fiber (ContinuousMap.id Y) y) × unitInterval =>
        z.1.2.val.2 (suffixTime z.1.1 z.2))
      dsimp only [suffixTime]
      fun_prop
  map_zero_left z := by
    apply Subtype.ext
    apply Prod.ext
    · exact z.property.1
    · apply ContinuousMap.ext
      intro t
      exact congrArg z.val.2 (suffixTime_zero_left t)
  map_one_left z := by
    apply Subtype.ext
    apply Prod.ext
    · exact z.property.2
    · apply ContinuousMap.ext
      intro t
      change z.val.2 (suffixTime 1 t) = y
      rw [suffixTime_one_left]
      exact z.property.2

/-- The based path fibration has contractible total space. -/
theorem contractibleSpace_pathFiber (y : Y) :
    ContractibleSpace (Fiber (ContinuousMap.id Y) y) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨basepoint (ContinuousMap.id Y) y, ⟨pathContraction y⟩⟩

end

end HomotopyFiber

end Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
