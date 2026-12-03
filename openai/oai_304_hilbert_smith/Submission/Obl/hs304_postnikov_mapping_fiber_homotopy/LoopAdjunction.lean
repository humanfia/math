import Mathlib

/-!
Original work from o029, session x0165, commits 8e0acde and dc89936.
The allowed pinned-source adaptation in BasepointPath retains its own attribution.

# Cubical suspension and loop adjunction

Currying the first coordinate identifies `n`-cubes in the based loop space
with `(n+1)`-cubes in the original space. The identification respects homotopy
relative to the respective cube boundaries.
-/

namespace Submission.Obl.hs304_postnikov_mapping_fiber_homotopy

open scoped Topology unitInterval

universe u

namespace LoopAdjunction

variable {Y : Type u} [TopologicalSpace Y] {y : Y}

/-- Uncurry a cube in the based loop space, using coordinate zero as path time. -/
def flatten (n : ℕ) (q : GenLoop (Fin n) (Path y y) (Path.refl y)) :
    GenLoop (Fin (n + 1)) Y y :=
  ⟨⟨fun z => q (fun i => z i.succ) (z 0), by fun_prop⟩, by
    rintro z ⟨i, hi⟩
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · rcases hi with hi | hi
      · exact (congrArg (fun t => q (fun i => z i.succ) t) hi).trans
          (q (fun i => z i.succ)).source
      · exact (congrArg (fun t => q (fun i => z i.succ) t) hi).trans
          (q (fun i => z i.succ)).target
    · have hq : q (fun i => z i.succ) = Path.refl y := q.property _ ⟨i, hi⟩
      exact congrArg (fun p : Path y y => p (z 0)) hq⟩

/-- Curry the first coordinate of a based cube to obtain a cube of based loops. -/
def unflatten (n : ℕ) (p : GenLoop (Fin (n + 1)) Y y) :
    GenLoop (Fin n) (Path y y) (Path.refl y) :=
  ⟨⟨fun z => ⟨⟨fun t => p (Fin.cons t z), by fun_prop⟩,
      p.property _ ⟨0, Or.inl rfl⟩, p.property _ ⟨0, Or.inr rfl⟩⟩, by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (Fin n → unitInterval) × unitInterval => p (Fin.cons z.2 z.1))
    fun_prop⟩, by
    rintro z ⟨i, hi⟩
    apply Path.ext
    funext t
    exact p.property _ ⟨i.succ, hi⟩⟩

@[simp] theorem flatten_unflatten (n : ℕ) (p : GenLoop (Fin (n + 1)) Y y) :
    flatten n (unflatten n p) = p := by
  apply GenLoop.ext
  intro z
  change p (Fin.cons (z 0) (fun i => z i.succ)) = p z
  congr 1
  exact Fin.cons_self_tail z

@[simp] theorem unflatten_flatten (n : ℕ)
    (q : GenLoop (Fin n) (Path y y) (Path.refl y)) :
    unflatten n (flatten n q) = q := by
  apply GenLoop.ext
  intro z
  apply Path.ext
  funext t
  rfl

/-- Currying and uncurrying give an equivalence of actual based cube spaces. -/
def cubeEquiv (n : ℕ) :
    GenLoop (Fin n) (Path y y) (Path.refl y) ≃ GenLoop (Fin (n + 1)) Y y where
  toFun := flatten n
  invFun := unflatten n
  left_inv := unflatten_flatten n
  right_inv := flatten_unflatten n

/-- Uncurrying a relative homotopy of loop-valued cubes. -/
def flattenHomotopy (n : ℕ) {q r : GenLoop (Fin n) (Path y y) (Path.refl y)}
    (H : ContinuousMap.HomotopyRel q.val r.val (Cube.boundary (Fin n))) :
    ContinuousMap.HomotopyRel (flatten n q).val (flatten n r).val
      (Cube.boundary (Fin (n + 1))) where
  toFun z := H (z.1, fun i => z.2 i.succ) (z.2 0)
  continuous_toFun := by fun_prop
  map_zero_left z := congrArg (fun p : Path y y => p (z 0)) (H.apply_zero _)
  map_one_left z := congrArg (fun p : Path y y => p (z 0)) (H.apply_one _)
  prop' t z hz := by
    change H (t, fun i => z i.succ) (z 0) = q (fun i => z i.succ) (z 0)
    rcases hz with ⟨i, hi⟩
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · rcases hi with hi | hi
      · exact (congrArg (fun s => H (t, fun i => z i.succ) s) hi).trans
          ((H (t, fun i => z i.succ)).source.trans (q (fun i => z i.succ)).source.symm)
          |>.trans (congrArg (fun s => q (fun i => z i.succ) s) hi).symm
      · exact (congrArg (fun s => H (t, fun i => z i.succ) s) hi).trans
          ((H (t, fun i => z i.succ)).target.trans (q (fun i => z i.succ)).target.symm)
          |>.trans (congrArg (fun s => q (fun i => z i.succ) s) hi).symm
    · exact congrArg (fun p : Path y y => p (z 0)) (H.prop t _ ⟨i, hi⟩)

/-- Currying a relative homotopy of based cubes. -/
def unflattenHomotopy (n : ℕ) {p r : GenLoop (Fin (n + 1)) Y y}
    (H : ContinuousMap.HomotopyRel p.val r.val (Cube.boundary (Fin (n + 1)))) :
    ContinuousMap.HomotopyRel (unflatten n p).val (unflatten n r).val
      (Cube.boundary (Fin n)) where
  toFun z := ⟨⟨fun t => H (z.1, Fin.cons t z.2), by fun_prop⟩,
    (H.prop z.1 _ ⟨0, Or.inl rfl⟩).trans (p.property _ ⟨0, Or.inl rfl⟩),
    (H.prop z.1 _ ⟨0, Or.inr rfl⟩).trans (p.property _ ⟨0, Or.inr rfl⟩)⟩
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (unitInterval × (Fin n → unitInterval)) × unitInterval =>
      H (z.1.1, Fin.cons z.2 z.1.2))
    fun_prop
  map_zero_left z := by
    apply Path.ext
    funext t
    exact H.apply_zero (Fin.cons t z)
  map_one_left z := by
    apply Path.ext
    funext t
    exact H.apply_one (Fin.cons t z)
  prop' t z hz := by
    apply Path.ext
    funext s
    rcases hz with ⟨i, hi⟩
    exact H.prop t _ ⟨i.succ, hi⟩

/-- The loop adjunction respects exactly the equivalence relations defining `π`. -/
theorem homotopic_flatten_iff (n : ℕ)
    (q r : GenLoop (Fin n) (Path y y) (Path.refl y)) :
    GenLoop.Homotopic (flatten n q) (flatten n r) ↔ GenLoop.Homotopic q r := by
  constructor
  · rintro ⟨H⟩
    simpa only [unflatten_flatten] using
      (show GenLoop.Homotopic (unflatten n (flatten n q)) (unflatten n (flatten n r)) from
        ⟨unflattenHomotopy n H⟩)
  · rintro ⟨H⟩
    exact ⟨flattenHomotopy n H⟩

/-- The usual adjacent-degree loop-space equivalence on Mathlib homotopy groups. -/
def piEquiv (n : ℕ) :
    HomotopyGroup.Pi n (Path y y) (Path.refl y) ≃ HomotopyGroup.Pi (n + 1) Y y :=
  Quotient.congr (cubeEquiv n) (fun q r => (homotopic_flatten_iff n q r).symm)

/-- Vanishing in the adjacent degree implies vanishing for the based loop space. -/
theorem subsingleton_loop_pi (n : ℕ) [Subsingleton (HomotopyGroup.Pi (n + 1) Y y)] :
    Subsingleton (HomotopyGroup.Pi n (Path y y) (Path.refl y)) :=
  (piEquiv n).injective.subsingleton

/-- Uncurrying respects concatenation in any of the outer cube coordinates. -/
theorem flatten_transAt (n : ℕ) (i : Fin n)
    (q r : GenLoop (Fin n) (Path y y) (Path.refl y)) :
    flatten n (GenLoop.transAt i q r) =
      GenLoop.transAt i.succ (flatten n q) (flatten n r) := by
  classical
  apply GenLoop.ext
  intro z
  have hzero (a : unitInterval) : Function.update z i.succ a 0 = z 0 :=
    Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
  have htail (a : unitInterval) :
      (fun j => Function.update z i.succ a j.succ) =
        Function.update (fun j => z j.succ) i a := by
    funext j
    simp only [Function.update_apply, Fin.succ_inj]
  change (if (z i.succ : ℝ) ≤ 1 / 2 then
      q (Function.update (fun j => z j.succ) i (Set.projIcc 0 1 zero_le_one (2 * z i.succ)))
      else r (Function.update (fun j => z j.succ) i
        (Set.projIcc 0 1 zero_le_one (2 * z i.succ - 1)))) (z 0) =
    (if (z i.succ : ℝ) ≤ 1 / 2 then
      flatten n q (Function.update z i.succ (Set.projIcc 0 1 zero_le_one (2 * z i.succ)))
      else flatten n r (Function.update z i.succ
        (Set.projIcc 0 1 zero_le_one (2 * z i.succ - 1))))
  by_cases h : (z i.succ : ℝ) ≤ 1 / 2
  · simp only [h, ite_true]
    change q _ (z 0) = q _ (Function.update z i.succ _ 0)
    rw [hzero, htail]
  · simp only [h, ite_false]
    change r _ (z 0) = r _ (Function.update z i.succ _ 0)
    rw [hzero, htail]

/-- In positive degrees the loop adjunction is an isomorphism of groups. -/
def piMulEquiv (n : ℕ) :
    HomotopyGroup.Pi (n + 1) (Path y y) (Path.refl y) ≃*
      HomotopyGroup.Pi (n + 2) Y y where
  toEquiv := piEquiv (n + 1)
  map_mul' := by
    intro a b
    induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        have hs := HomotopyGroup.mul_spec (i := (0 : Fin (n + 1))) (p := p) (q := q)
        have ht := HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)).succ)
          (p := flatten (n + 1) p) (q := flatten (n + 1) q)
        exact (congrArg (piEquiv (n + 1)) hs).trans
          ((congrArg Quotient.mk'' (flatten_transAt (n + 1) 0 q p)).trans ht.symm)

end LoopAdjunction

end Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
