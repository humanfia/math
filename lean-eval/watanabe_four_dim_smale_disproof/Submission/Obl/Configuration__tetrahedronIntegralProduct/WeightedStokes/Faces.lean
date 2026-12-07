import Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes.Geometry

open Submission.Lib.CubicalGraphStokes Submission.Lib.TetrahedronIntegral
open Submission.Lib.ClutchingCylinder
open MeasureTheory
open Filter Set
open scoped Topology ContDiff

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes

open Submission.Lib
noncomputable section
variable {n : ℕ}

/-- The linear part of inserting a constant on a coordinate face. -/
def insertLinear (i : Fin (n+1)) : Coord n →L[ℝ] Coord (n+1) :=
  ContinuousLinearMap.pi (i.insertNth 0 fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)

theorem hasFDerivAt_insert (i : Fin (n+1)) (c : ℝ) (x : Coord n) :
    HasFDerivAt (fun y : Coord n ↦ i.insertNth c y) (insertLinear i) x := by
  apply hasFDerivAt_pi'.2
  intro j
  refine i.succAboveCases ?_ (fun k ↦ ?_) j
  · simp only [Fin.insertNth_apply_same, insertLinear, ContinuousLinearMap.proj_pi]
    exact hasFDerivAt_const _ _
  · simp only [Fin.insertNth_apply_succAbove, insertLinear, ContinuousLinearMap.proj_pi]
    exact hasFDerivAt_apply _ _

theorem insertLinear_frame (i : Fin (n+1)) (k : Fin n) :
    insertLinear i (coordinateFrame k) = coordinateFrame (i.succAbove k) := by
  funext j
  refine i.succAboveCases ?_ (fun l ↦ ?_) j
  · simp [insertLinear, coordinateFrame]
  · simp [insertLinear, coordinateFrame, Pi.single_apply]

/-- Evaluate a pulled-back form in the coordinate frame of the face. -/
theorem face_pullback {A : Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ} (i : Fin (n+1)) (c : ℝ) (x : Coord n) :
    A.compContinuousLinearMap (fderiv ℝ (fun y : Coord n ↦ i.insertNth c y) x) coordinateFrame =
      A (i.removeNth coordinateFrame) := by
  rw [(hasFDerivAt_insert i c x).fderiv]
  change A (fun k ↦ insertLinear i (coordinateFrame k)) = _
  exact congrArg A (funext (insertLinear_frame i))

/-- Original Cartesian coordinates in the order homotopy, square, then the
sixteen vertex coordinates. -/
def cartParam (x : Coord 19) : ℝ × Base := (x 0, x 1, x 2)

def cartTail (x : Coord 19) : Total := WithLp.toLp 2 (x ∘ Fin.succ)

def cartVertices (x : Coord 19) := vertex (cartTail x)

theorem smooth_cartParam : ContDiff ℝ ∞ cartParam := by unfold cartParam; fun_prop

theorem smooth_cartVertex (j : Fin 4) : ContDiff ℝ ∞ (cartVertices · j) := by
  unfold cartVertices cartTail vertex
  fun_prop

def lowerBound (R : ℝ) (i : Fin 19) : ℝ := if i.val < 3 then 0 else -R

def upperBound (R : ℝ) (i : Fin 19) : ℝ := if i.val < 3 then 1 else R

theorem lower_le_upper {R : ℝ} (hR : 0 ≤ R) : lowerBound R ≤ upperBound R := by
  intro i
  simp only [lowerBound, upperBound]
  split_ifs <;> linarith

theorem params_of_mem {R : ℝ} {x : Coord 19} (hx : x ∈ Icc (lowerBound R) (upperBound R)) :
    (cartParam x).1 ∈ Icc 0 1 ∧ (cartParam x).2 ∈ square := by
  have h (i : Fin 19) (hi : i.val < 3) : x i ∈ Icc 0 1 :=
    ⟨by simpa [lowerBound, hi] using hx.1 i, by simpa [upperBound, hi] using hx.2 i⟩
  exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩

theorem bound_by_vertex (x : Coord 19) (i : Fin 19) (hi : 3 ≤ i.val) :
    ∃ j : Fin 4, |x i| ≤ ‖cartVertices x j‖ := by
  let j : Fin 4 := ⟨(i.val - 3) / 4, by omega⟩
  let k : Fin 4 := ⟨(i.val - 3) % 4, by omega⟩
  have he : (⟨2 + 4 * j.val + k.val, by omega⟩ : Fin 18).succ = i := by
    apply Fin.ext
    simp only [Fin.val_succ, j, k]
    omega
  refine ⟨j, ?_⟩
  have hh := PiLp.norm_apply_le (cartVertices x j) k
  change |x (⟨2 + 4 * j.val + k.val, _⟩ : Fin 18).succ| ≤ _ at hh
  simpa only [he] using hh

theorem insert_mem_box {a b : Coord (n+1)} {i : Fin (n+1)} {c : ℝ} (hc : c ∈ Icc (a i) (b i))
    {x : Coord n} (hx : x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) : i.insertNth c x ∈ Icc a b := by
  constructor <;> intro j
  · refine i.succAboveCases ?_ (fun k ↦ ?_) j
    · simpa using hc.1
    · simpa using hx.1 k
  · refine i.succAboveCases ?_ (fun k ↦ ?_) j
    · simpa using hc.2
    · simpa using hx.2 k

def formValue {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (A : P [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → P) : ℝ := A v

def faceMap (i : Fin 19) (c : ℝ) (x : Coord 18) : Coord 19 := i.insertNth c x

theorem eval_frame_of_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d : ℕ}
    (U : X [⋀^Fin d]→L[ℝ] ℝ) (V : Y [⋀^Fin d]→L[ℝ] ℝ) (L : Y →L[ℝ] X)
    (u : Fin d → X) (v : Fin d → Y) (hL : ∀ j, L (v j) = u j) (h : U.compContinuousLinearMap L = V) :
    U u = V v := by
  rw [← h, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg U (funext hL).symm

/-- The coefficient used by box Stokes equals the graph formed after
inserting a constant coordinate. -/
theorem face_graph (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) (i : Fin 19) (c : ℝ) (x : Coord 18) :
    formValue (P := Coord 19) (weightedGraph m A cartParam cartVertices (i.insertNth c x)) (i.removeNth coordinateFrame) =
      formValue (P := Coord 18) (weightedGraph m A (cartParam ∘ faceMap i c) (cartVertices ∘ faceMap i c) x) coordinateFrame := by
  unfold formValue
  let Φ := faceMap i c
  apply eval_frame_of_comp (X := Coord 19) (Y := Coord 18) (L := fderiv ℝ Φ x)
  · intro j
    rw [show fderiv ℝ Φ x = insertLinear i from (hasFDerivAt_insert i c x).fderiv]
    exact insertLinear_frame i j
  · exact weightedGraph_comp m A Φ (param := cartParam) (v := cartVertices) (x := x)
      (hasFDerivAt_insert i c x).differentiableAt (smooth_cartParam.differentiable (by simp) _)
      (fun j ↦ (smooth_cartVertex j).differentiable (by simp) _)

/-- A distant outer face has zero coefficient, since its vertex has norm at
least the coordinate bound. -/
theorem distant_face_zero (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) {R : ℝ}
    (hR : Real.exp (m : ℝ) ≤ R) (i : Fin 19) (hi : 3 ≤ i.val) {c : ℝ} (hc : |c| = R) :
    faceIntegral (lowerBound R) (upperBound R) (weightedGraph m A cartParam cartVertices) i c = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x _
  obtain ⟨j, hj⟩ := bound_by_vertex (i.insertNth c x) i hi
  rw [Fin.insertNth_apply_same, hc] at hj
  rw [weightedGraph_eq, weight_zero_at_infinity m (hR.trans hj), zero_smul]
  rfl

theorem faceIntegral_of_values (a b : Coord 19) (A : Coord 19 → Coord 19 [⋀^Fin 18]→L[ℝ] ℝ)
    (i : Fin 19) (c : ℝ) (f : Coord 18 → ℝ)
    (h : ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      formValue (P := Coord 19) (A (i.insertNth c x)) (i.removeNth coordinateFrame) = f x) :
    faceIntegral a b A i c = ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f x :=
  setIntegral_congr_fun measurableSet_Icc h

private theorem faceIntegral_zero_of_values (a b : Coord 19) (A : Coord 19 → Coord 19 [⋀^Fin 18]→L[ℝ] ℝ)
    (i : Fin 19) (c : ℝ)
    (h : ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      formValue (P := Coord 19) (A (i.insertNth c x)) (i.removeNth coordinateFrame) = 0) :
    faceIntegral a b A i c = 0 := by
  simpa using faceIntegral_of_values a b A i c (fun _ ↦ 0) h

private theorem weighted_value_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℕ} {A : ThreeForm (ℝ × PolarChart)} {p p' : P → ℝ × Base} {v : P → Fin 4 → E}
    {x : P} (hp : p = p') (hz : weightedGraph m A p' v x = 0) (t : Fin 18 → P) :
    formValue (weightedGraph m A p v x) t = 0 := by
  unfold formValue
  subst p'
  rw [hz]
  rfl

private theorem face_zero_of_side {A : ThreeForm (ℝ × PolarChart)} {side : ℝ → Base} {g : ℝ × ℝ × E → E}
    (ht : Submission.Lib.ClutchingCylinder.SideTrace A side g) (hs : ContDiff ℝ ∞ side) (hg : ContDiff ℝ ∞ g)
    (m : ℕ) (R : ℝ) (i j : Fin 19) (hj : j.val < 3) (c : ℝ) (hc : c ∈ Icc (lowerBound R i) (upperBound R i))
    (hparam : ∀ y : Coord 18, cartParam (i.insertNth c y) =
      ((i.insertNth (α := fun _ ↦ ℝ) c y) 0, side ((i.insertNth (α := fun _ ↦ ℝ) c y) j))) :
    faceIntegral (lowerBound R) (upperBound R) (weightedGraph m A cartParam cartVertices) i c = 0 := by
  let Φ := faceMap i c
  let r (y : Coord 18) := Φ y 0
  let t (y : Coord 18) := Φ y j
  have he : cartParam ∘ faceMap i c = fun y ↦ (r y, side (t y)) := funext hparam
  apply faceIntegral_zero_of_values
  intro x hx
  have hbox := insert_mem_box hc hx
  have hcoord (l : Fin 19) (hl : l.val < 3) : Φ x l ∈ Icc 0 1 :=
    ⟨by simpa [lowerBound, hl, Φ, faceMap] using hbox.1 l, by simpa [upperBound, hl, Φ, faceMap] using hbox.2 l⟩
  have hΦ : DifferentiableAt ℝ Φ x := (hasFDerivAt_insert i c x).differentiableAt
  have hpr (l : Fin 19) : DifferentiableAt ℝ (fun y ↦ Φ y l) x := by
    change DifferentiableAt ℝ ((fun z : Coord 19 ↦ z l) ∘ Φ) x
    exact (hasFDerivAt_apply (𝕜 := ℝ) l (Φ x)).differentiableAt.comp x hΦ
  have ht' := weightedGraph_side ht hs hg m (r := r) (t := t) (v := cartVertices ∘ faceMap i c) (x := x)
    (hpr 0) (hpr j) (fun k ↦ ((smooth_cartVertex k).differentiable (by simp) _).comp x hΦ) ⟨hcoord 0 (by decide), hcoord j hj⟩
  have hh := weighted_value_zero (p := cartParam ∘ faceMap i c) (v := cartVertices ∘ faceMap i c) he ht' coordinateFrame
  have h := (face_graph m A i c x).trans hh
  exact h

/-- The four parameter-side integrals vanish at every cutoff. -/
theorem square_face_zero {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {w : Propagator q}
    (η : Extension H u w) (m : ℕ) (R : ℝ) {i : Fin 19} (hi : i = 1 ∨ i = 2)
    {c : ℝ} (hc : c = 0 ∨ c = 1) :
    faceIntegral (lowerBound R) (upperBound R) (weightedGraph m η.form cartParam cartVertices) i c = 0 := by
  rcases hi with rfl | rfl <;> rcases hc with rfl | rfl
  · apply face_zero_of_side η.bottom (by fun_prop) (by fun_prop) m R 1 2 (by decide) 0
    · norm_num [lowerBound, upperBound]
    · intro y
      simp [cartParam]
  · apply face_zero_of_side η.top (by fun_prop) H.smooth_motion m R 1 2 (by decide) 1
    · norm_num [lowerBound, upperBound]
    · intro y
      simp [cartParam]
  · apply face_zero_of_side η.left (by fun_prop) (by fun_prop) m R 2 1 (by decide) 0
    · norm_num [lowerBound, upperBound]
    · intro y
      simp [cartParam]
  · apply face_zero_of_side η.right (by fun_prop) (by fun_prop) m R 2 1 (by decide) 1
    · norm_num [lowerBound, upperBound]
    · intro y
      simp [cartParam]

end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes
