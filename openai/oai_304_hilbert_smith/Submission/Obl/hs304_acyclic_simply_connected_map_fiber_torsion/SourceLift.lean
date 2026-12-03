import Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion.Fiber

namespace Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion

open scoped Topology

noncomputable section

universe u v w

variable {X : Type u} {Y : Type v} {A : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]

/-- Insert a variable initial constant segment into the path coordinate. -/
def fiberDelay {f : C(X, Y)} {y : Y} (t : unitInterval) (z : Fiber f y) : Fiber f y :=
  ⟨(z.1.1, (Path.delayReflLeft t (fiberPath z)).toContinuousMap),
    (Path.delayReflLeft t (fiberPath z)).source,
    (Path.delayReflLeft t (fiberPath z)).target⟩

theorem continuous_fiberDelay {f : C(X, Y)} {y : Y} :
    Continuous (fun p : unitInterval × Fiber f y => fiberDelay p.1 p.2) := by
  apply Continuous.subtype_mk
  apply (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (unitInterval × Fiber f y) × unitInterval =>
    p.1.2.1.2 (unitInterval.symm
      (unitInterval.qRight (unitInterval.symm p.2, p.1.1))))
  fun_prop

@[simp]
theorem fiberDelay_one {f : C(X, Y)} {y : Y} (z : Fiber f y) : fiberDelay 1 z = z := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact congrArg Path.toContinuousMap (Path.delayReflLeft_one (fiberPath z))

@[simp]
theorem fiberDelay_point (f : C(X, Y)) (x : X) (t : unitInterval) :
    fiberDelay t (fiberPoint f x) = fiberPoint f x := by
  apply Subtype.ext
  apply Prod.ext rfl
  ext s
  rfl

/-- The reparametrization above is a based homotopy of the identity. -/
def fiberDelayHomotopy (f : C(X, Y)) (x : X) :
    ContinuousMap.HomotopyRel
      ⟨fiberDelay 0, continuous_fiberDelay.comp (continuous_const.prodMk continuous_id)⟩
      (ContinuousMap.id (Fiber f (f x))) {fiberPoint f x} where
  toFun p := fiberDelay p.1 p.2
  continuous_toFun := continuous_fiberDelay
  map_zero_left _ := rfl
  map_one_left z := fiberDelay_one z
  prop' t z hz := by
    obtain rfl : z = fiberPoint f x := hz
    simp

/-- Moving the source coordinate prepends the reverse source trace. -/
def sourceTrace {f : C(X, Y)} {y : Y} (g : C(A, Fiber f y))
    {h : C(A, X)} (H : ((fiberProjection f y).comp g).Homotopy h)
    (t : unitInterval) (a : A) : Path (H (t, a)) (g a).1.1 where
  toFun s := H (t * unitInterval.symm s, a)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    simp only [unitInterval.symm_one, mul_zero]
    change H (0, a) = ((fiberProjection f y).comp g) a
    exact H.apply_zero a

/-- The path coordinate of a lifted source homotopy. -/
def sourceLiftPath {f : C(X, Y)} {y : Y} (g : C(A, Fiber f y))
    {h : C(A, X)} (H : ((fiberProjection f y).comp g).Homotopy h)
    (t : unitInterval) (a : A) : Path (f (H (t, a))) y :=
  ((sourceTrace g H t a).map f.continuous).trans (fiberPath (g a))

theorem continuous_sourceLiftPath {f : C(X, Y)} {y : Y} (g : C(A, Fiber f y))
    {h : C(A, X)} (H : ((fiberProjection f y).comp g).Homotopy h) :
    Continuous (fun p : (unitInterval × A) × unitInterval =>
      sourceLiftPath g H p.1.1 p.1.2 p.2) := by
  unfold sourceLiftPath
  refine Path.trans_continuous_family
    (fun p : unitInterval × A => (sourceTrace g H p.1 p.2).map f.continuous) ?_
    (fun p => fiberPath (g p.2)) ?_
  · change Continuous (fun p : (unitInterval × A) × unitInterval =>
      f (H (p.1.1 * unitInterval.symm p.2, p.1.2)))
    fun_prop
  · change Continuous (fun p : (unitInterval × A) × unitInterval => (g p.1.2).1.2 p.2)
    fun_prop

/-- A continuous lift of a homotopy of the source coordinates, starting at a
reparametrization of the given fiber map. -/
def sourceLift {f : C(X, Y)} {y : Y} (g : C(A, Fiber f y))
    {h : C(A, X)} (H : ((fiberProjection f y).comp g).Homotopy h) :
    C(unitInterval × A, Fiber f y) where
  toFun p := ⟨(H p, (sourceLiftPath g H p.1 p.2).toContinuousMap),
    (sourceLiftPath g H p.1 p.2).source, (sourceLiftPath g H p.1 p.2).target⟩
  continuous_toFun := H.continuous.prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_sourceLiftPath g H))
    |>.subtype_mk _

theorem sourceLift_zero {f : C(X, Y)} {y : Y} (g : C(A, Fiber f y))
    {h : C(A, X)} (H : ((fiberProjection f y).comp g).Homotopy h) (a : A) :
    sourceLift g H (0, a) = fiberDelay 0 (g a) := by
  apply Subtype.ext
  apply Prod.ext
  · exact H.apply_zero a
  · change (sourceLiftPath g H 0 a).toContinuousMap =
      (Path.delayReflLeft 0 (fiberPath (g a))).toContinuousMap
    rw [Path.delayReflLeft_zero]
    ext s
    change sourceLiftPath g H 0 a s = ((Path.refl _).trans (fiberPath (g a))) s
    simp only [sourceLiftPath, Path.trans_apply]
    split_ifs
    · simp only [Path.map_coe, Function.comp_apply,
        sourceTrace, Path.coe_mk_mk, zero_mul, Path.refl_apply]
      exact congrArg f (H.apply_zero a)
    · rfl

theorem sourceLift_eq_point {f : C(X, Y)} (x : X) (g : C(A, Fiber f (f x)))
    {h : C(A, X)} (H : ((fiberProjection f (f x)).comp g).Homotopy h)
    {a : A} (ha : g a = fiberPoint f x) (hH : ∀ t, H (t, a) = x)
    (t : unitInterval) : sourceLift g H (t, a) = fiberPoint f x := by
  apply Subtype.ext
  apply Prod.ext
  · exact hH t
  · ext s
    change sourceLiftPath g H t a s = f x
    simp only [sourceLiftPath, Path.trans_apply]
    split_ifs
    · simp [sourceTrace, hH]
    · simp [fiberPath, ha, fiberPoint]

end
end Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion
