import Mathlib
import Submission.Lib.PathFiber

/-! # Local charts up to homotopy for a based path fiber

Prepending a family of paths gives an equivalence of homotopy fibers. In particular
a nullhomotopy over an open chart identifies the path fiber there with a product.
-/

namespace Submission.Obl.Sphere__orientationFiberLowHomology

open scoped unitInterval ContinuousMap
open Submission.Lib.PathFiber
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {f g : C(X, Y)} {y : Y}

private def fiberPath (z : Space f y) : Path (f z.val.1) y :=
  ⟨z.val.2, z.property.1, z.property.2⟩

private theorem continuous_fiberPath :
    Continuous (fun w : Space f y × I ↦ fiberPath w.1 w.2) := by
  change Continuous fun w : Space f y × I ↦ w.1.val.2 w.2
  fun_prop

/-- Change the initial endpoint by following a chosen path before the old one. -/
def prepend (a : ∀ x, Path (g x) (f x)) (ha : Continuous ↿a) :
    C(Space f y, Space g y) where
  toFun z := ⟨(z.val.1, ((a z.val.1).trans (fiberPath z)).toContinuousMap),
    ((a z.val.1).trans (fiberPath z)).source, ((a z.val.1).trans (fiberPath z)).target⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact Path.trans_continuous_family (fun z : Space f y ↦ a z.val.1)
      (ha.comp (show Continuous (fun w : Space f y × I ↦ (w.1.val.1, w.2)) by fun_prop))
      (fiberPath (f := f) (y := y)) continuous_fiberPath

private def leftLeg : Path (0 : ℝ) (1 / 2) where
  toFun t := t / 2
  source' := by norm_num
  target' := by norm_num

private def rightLeg : Path (1 / 2 : ℝ) 1 where
  toFun t := ((t : ℝ) + 1) / 2
  source' := by norm_num
  target' := by norm_num

private def cancellation : (leftLeg.symm.trans (leftLeg.trans rightLeg)).Homotopy rightLeg :=
  (SimplyConnectedSpace.paths_homotopic _ _).some

private theorem eval_leftLeg {a b c : Y} (q : Path a b) (p : Path b c) (t : I) :
    (q.trans p).extend (leftLeg t) = q t := by
  change (q.trans p).extend (t / 2) = _
  rw [Path.extend_trans_of_le_half _ _ (by linarith [t.2.2]),
    show (2 : ℝ) * (t / 2) = t by ring, Path.extend_extends']

private theorem eval_rightLeg {a b c : Y} (q : Path a b) (p : Path b c) (t : I) :
    (q.trans p).extend (rightLeg t) = p t := by
  change (q.trans p).extend (((t : ℝ) + 1) / 2) = _
  rw [Path.extend_trans_of_half_le _ _ (by linarith [t.2.1]),
    show (2 : ℝ) * ((t + 1) / 2) - 1 = t by ring, Path.extend_extends']

private theorem cancel_zero {a b c : Y} (q : Path a b) (p : Path b c) (t : I) :
    (q.trans p).extend (cancellation (0, t)) = (q.symm.trans (q.trans p)) t := by
  have inner (s : I) : (q.trans p).extend ((leftLeg.trans rightLeg) s) = (q.trans p) s := by
    rw [Path.trans_apply leftLeg, Path.trans_apply q]
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · simp only [dite_eq_left hs]
      exact eval_leftLeg q p _
    · simp only [dite_eq_right hs]
      exact eval_rightLeg q p _
  rw [show cancellation (0, t) = (leftLeg.symm.trans (leftLeg.trans rightLeg)) t from
    cancellation.map_zero_left t, Path.trans_apply leftLeg.symm, Path.trans_apply q.symm]
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · simp only [dite_eq_left ht, Path.symm_apply]
    exact eval_leftLeg q p _
  · simp only [dite_eq_right ht]
    exact inner _

private def prependCancel (a : ∀ x, Path (g x) (f x)) (ha : Continuous ↿a) :
    ((prepend (y := y) (fun x ↦ (a x).symm) (Path.symm_continuous_family _ ha)).comp
      (prepend a ha)).Homotopy (ContinuousMap.id _) where
  toFun st := ⟨(st.2.val.1,
    (((a st.2.val.1).trans (fiberPath st.2)).extend.comp
      ((cancellation.eval st.1).toContinuousMap))), by
        change ((a _).trans (fiberPath _)).extend (cancellation (_, 0)) = _
        rw [cancellation.source]
        exact (congrArg _ leftLeg.target.symm).trans ((eval_leftLeg _ _ _).trans (a _).target), by
        change ((a _).trans (fiberPath _)).extend (cancellation (_, 1)) = _
        rw [cancellation.target, Path.extend_one]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk (by fun_prop)
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (Path.continuous_uncurry_extend_of_continuous_family _
      (Path.trans_continuous_family (fun z : Space f y ↦ a z.val.1)
        (ha.comp (show Continuous (fun w : Space f y × I ↦ (w.1.val.1, w.2)) by fun_prop))
        (fiberPath (f := f) (y := y)) continuous_fiberPath)).comp
        (show Continuous (fun w : (I × Space f y) × I ↦
          (w.1.2, cancellation (w.1.1, w.2))) by fun_prop)
  map_zero_left z := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    apply ContinuousMap.ext
    exact cancel_zero _ _
  map_one_left z := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    apply ContinuousMap.ext
    intro t
    change ((a _).trans (fiberPath _)).extend (cancellation (1, t)) = _
    rw [show cancellation (1, t) = rightLeg t from cancellation.map_one_left t]
    exact eval_rightLeg _ _ t

/-- Prepending the reverse paths is an inverse up to homotopy. -/
def prependEquiv (a : ∀ x, Path (g x) (f x)) (ha : Continuous ↿a) :
    Space f y ≃ₕ Space g y where
  toFun := prepend a ha
  invFun := prepend (fun x ↦ (a x).symm) (Path.symm_continuous_family _ ha)
  left_inv := ⟨prependCancel a ha⟩
  right_inv := by
    let h := prependCancel (y := y) (fun x ↦ (a x).symm) (Path.symm_continuous_family _ ha)
    refine ⟨h.cast ?_ rfl⟩
    ext z : 1
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    change ((a _).symm.symm.trans _).toContinuousMap = _
    rw [Path.symm_symm]
    rfl

/-- The fiber of a constant map is literally a product of the domain and a path space. -/
def constFiberHomeomorph (X : Type*) [TopologicalSpace X] (p y : Y) :
    Space (ContinuousMap.const X p) y ≃ₜ X × Path p y where
  toFun z := (z.val.1, fiberPath z)
  invFun z := ⟨(z.1, z.2.toContinuousMap), z.2.source, z.2.target⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (Path.continuous_uncurry_iff.mp continuous_fiberPath)
  continuous_invFun := (continuous_fst.prodMk
    (continuous_induced_dom.comp continuous_snd)).subtype_mk _

/-- A choice of paths from a fixed point to all initial endpoints trivializes the path fiber. -/
def fiberChart {p : Y} (a : ∀ x, Path p (f x)) (ha : Continuous ↿a) :
    Space f y ≃ₕ X × Path p y :=
  (prependEquiv (g := ContinuousMap.const X p) a ha).trans
    (constFiberHomeomorph X p y).toHomotopyEquiv

/-- A nullhomotopy ending at a prescribed point can be chosen on a contractible chart. -/
theorem exists_chart_paths [ContractibleSpace X] [PathConnectedSpace Y] (f : C(X, Y)) (p : Y) :
    ∃ a : ∀ x, Path p (f x), Continuous ↿a := by
  obtain ⟨q, hq⟩ := (id_nullhomotopic X).comp_right f
  have h : (ContinuousMap.const X p).Homotopic f :=
    (show (ContinuousMap.const X p).Homotopic (ContinuousMap.const X q) from
      ⟨(PathConnectedSpace.somePath p q).toHomotopyConst⟩).trans hq.symm
  obtain ⟨H⟩ := h
  exact ⟨H.evalAt, H.continuous.comp continuous_swap⟩

/-- The part of the fiber over a subset of the domain. -/
abbrev fiberOver (f : C(X, Y)) (y : Y) (U : Set X) : Set (Space f y) :=
  (fun z ↦ z.val.1) ⁻¹' U

/-- Moving the chart condition into the domain of the map gives the same subspace topology. -/
def overHomeomorph (f : C(X, Y)) (y : Y) (U : Set X) :
    fiberOver f y U ≃ₜ Space (f.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(U, Y)) y where
  toFun z := ⟨(⟨z.val.val.1, z.property⟩, z.val.val.2), z.val.property⟩
  invFun z := ⟨⟨(z.val.1.val, z.val.2), z.property⟩, z.val.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A chart equivalence in coordinates on the original fiber. -/
def overChart (f : C(X, Y)) (y : Y) (U : Set X) (a : ∀ x : U, Path y (f x))
    (ha : Continuous ↿a) : fiberOver f y U ≃ₕ U × Path y y :=
  (overHomeomorph f y U).toHomotopyEquiv.trans (fiberChart a ha)

theorem overChart_apply (f : C(X, Y)) (y : Y) (U : Set X) (a : ∀ x : U, Path y (f x))
    (ha : Continuous ↿a) (z : fiberOver f y U) :
    overChart f y U a ha z =
      (⟨z.val.val.1, z.property⟩, (a ⟨z.val.val.1, z.property⟩).trans (fiberPath z.val)) :=
  rfl

theorem overChart_symm_apply (f : C(X, Y)) (y : Y) (U : Set X) (a : ∀ x : U, Path y (f x))
    (ha : Continuous ↿a) (x : U) (p : Path y y) :
    ((overChart f y U a ha).invFun (x, p)).val.val =
      (x.val, ((a x).symm.trans p).toContinuousMap) :=
  rfl

end
end Submission.Obl.Sphere__orientationFiberLowHomology
