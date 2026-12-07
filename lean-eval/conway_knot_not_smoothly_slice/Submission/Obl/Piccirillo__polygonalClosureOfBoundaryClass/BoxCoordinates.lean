import Submission.Lib.RibbonBoundary
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RectanglePages

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open LeanEval.KnotTheory BraidClosure Set Function
open Lib.PolygonRounding

noncomputable section

private theorem cxyz {T : Type*} [TopologicalSpace T] {x y z : T → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun t => mkR3 (x t) (y t) (z t)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  exacts [hx,hy,hz]

private theorem xyz_ext {a b : R3} (hx : a 0 = b 0) (hy : a 1 = b 1) (hz : a 2 = b 2) : a = b := by
  ext i
  fin_cases i
  exacts [hx,hy,hz]

private theorem cx (i : Fin 3) : Continuous (fun x : R3 => x i) :=
  PiLp.continuous_apply 2 _ i

/-- Diagonal positive scalings and translations in Cartesian coordinates. -/
private theorem axis_affine (a b : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ H : TopAmbientIsotopy, ∀ x i, H.H 1 x i = a i * x i + b i := by
  let f (t : ℝ) (x : R3) := WithLp.toLp 2 (fun i => a i ^ t * x i + t * b i)
  let g (t : ℝ) (x : R3) := WithLp.toLp 2 (fun i => (x i - t * b i) / a i ^ t)
  have htp (i : Fin 3) (t : ℝ) := (Real.rpow_pos_of_pos (ha i) t).ne'
  let H : TopAmbientIsotopy := {
    H := f, Hinv := g
    continuous := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      exact ((Real.continuous_const_rpow (ha i).ne').comp continuous_fst |>.mul
        ((cx i).comp continuous_snd)).add (continuous_fst.mul_const _)
    continuous_inv := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      exact (((cx i).comp continuous_snd).sub (continuous_fst.mul_const _)).div
        ((Real.continuous_const_rpow (ha i).ne').comp continuous_fst) (fun v => htp i v.1)
    inv_left := by
      intro t x
      ext i
      change (a i ^ t * x i + t * b i - t * b i) / a i ^ t = x i
      field_simp [htp]; ring
    inv_right := by
      intro t x
      ext i
      change a i ^ t * ((x i - t * b i) / a i ^ t) + t * b i = x i
      field_simp [htp]; ring
    start := by funext x; ext i; change a i ^ (0:ℝ) * x i + 0 * b i = x i; simp }
  exact ⟨H,fun x i => by change a i ^ (1:ℝ) * x i + 1 * b i = _; simp⟩

/-- A cyclic permutation of the coordinates preserves the orientation. Its
straight-line interpolation with the identity has determinant (1-t)^3+t^3. -/
private theorem cycle_axes :
    ∃ H : TopAmbientIsotopy, ∀ x, H.H 1 x = mkR3 (x 1) (x 2) (x 0) := by
  let C (x : R3) := mkR3 (x 1) (x 2) (x 0)
  have hc : Continuous C := cxyz (cx _) (cx _) (cx _)
  have c3 (x : R3) : C (C (C x)) = x := xyz_ext rfl rfl rfl
  have cadd (x y : R3) : C (x+y) = C x + C y := xyz_ext rfl rfl rfl
  have csub (x y : R3) : C (x-y) = C x - C y := xyz_ext rfl rfl rfl
  have csmul (t : ℝ) (x : R3) : C (t • x) = t • C x := xyz_ext rfl rfl rfl
  let D (t : ℝ) := (1-t)^3+t^3
  have hD (t : ℝ) : D t ≠ 0 := by
    unfold D
    nlinarith [sq_nonneg (2*t-1)]
  let f (t : ℝ) (x : R3) := (1-t) • x + t • C x
  let g (t : ℝ) (x : R3) := (D t)⁻¹ • ((1-t)^2 • x - ((1-t)*t) • C x + t^2 • C (C x))
  have left (t : ℝ) (x : R3) : g t (f t x) = x := by
    unfold g f
    simp only [cadd,csmul,c3]
    apply (inv_smul_eq_iff₀ (hD t)).2
    dsimp [D]
    module
  have right (t : ℝ) (x : R3) : f t (g t x) = x := by
    unfold g f
    simp only [csmul,cadd,csub,c3]
    rw [smul_comm (1-t) (D t)⁻¹, smul_comm t (D t)⁻¹, ← smul_add]
    apply (inv_smul_eq_iff₀ (hD t)).2
    dsimp [D]
    module
  exact ⟨{
    H := f, Hinv := g, inv_left := left, inv_right := right
    continuous := by dsimp [uncurry,f]; fun_prop
    continuous_inv := by
      have h : Continuous (fun t => (D t)⁻¹) := (by dsimp [D]; fun_prop : Continuous D).inv₀ hD
      exact (h.comp continuous_fst).smul (by fun_prop)
    start := by ext1 x; simp [f] },fun x => by simp [f,C]⟩

/-- Rotate and dilate the square page so its first corner lies on the
positive real axis and its four corners have radius two. -/
private theorem rotate_square :
    ∃ H : TopAmbientIsotopy, ∀ x, H.H 1 x = mkR3 (x 1 - x 0) (-(x 0 + x 1)) (x 2) := by
  let a (t : ℝ) := 1-2*t
  let d (t : ℝ) := a t ^ 2 + t^2
  have hd (t : ℝ) : d t ≠ 0 := by
    unfold d a
    nlinarith [sq_nonneg (5*t-2)]
  let f (t : ℝ) (x : R3) := mkR3 (a t*x 0+t*x 1) (a t*x 1-t*x 0) (x 2)
  let g (t : ℝ) (x : R3) := mkR3 ((a t*x 0-t*x 1)/d t) ((a t*x 1+t*x 0)/d t) (x 2)
  have cc (i : Fin 3) : Continuous (fun p : ℝ × R3 => p.2 i) := (cx i).comp continuous_snd
  have cd : Continuous d := by dsimp [d,a]; fun_prop
  have ca : Continuous a := by dsimp [a]; fun_prop
  let H : TopAmbientIsotopy := {
    H := f, Hinv := g
    continuous := by apply cxyz <;> dsimp [a] <;> fun_prop
    continuous_inv := by
      exact cxyz (((ca.comp continuous_fst |>.mul (cc 0)).sub (continuous_fst.mul (cc 1))).div
        (cd.comp continuous_fst) (fun p => hd p.1))
        (((ca.comp continuous_fst |>.mul (cc 1)).add (continuous_fst.mul (cc 0))).div
        (cd.comp continuous_fst) (fun p => hd p.1)) (cc 2)
    inv_left := by
      intro t x
      apply xyz_ext
      · change (a t*(a t*x 0+t*x 1)-t*(a t*x 1-t*x 0))/d t = x 0
        rw [div_eq_iff (hd t)]; dsimp [d]; ring
      · change (a t*(a t*x 1-t*x 0)+t*(a t*x 0+t*x 1))/d t = x 1
        rw [div_eq_iff (hd t)]; dsimp [d]; ring
      · rfl
    inv_right := by
      intro t x
      apply xyz_ext
      · change a t*((a t*x 0-t*x 1)/d t)+t*((a t*x 1+t*x 0)/d t) = x 0
        field_simp [hd]; dsimp [d]; ring
      · change a t*((a t*x 1+t*x 0)/d t)-t*((a t*x 0-t*x 1)/d t) = x 1
        field_simp [hd]; dsimp [d]; ring
      · rfl
    start := by funext x; apply xyz_ext <;> dsimp [f,a,mkR3] <;> ring }
  refine ⟨H,fun x => ?_⟩
  apply xyz_ext <;> dsimp [H,f,a,mkR3] <;> ring


/-- In normalized rectangle coordinates (Y,V) the four corners are sent
to successive coordinate axes. The strand position becomes the height. -/
def diamondPoint (c x Y V : ℝ) : R3 := mkR3 (V-Y) (-(Y+V)) (c*x)

theorem box_isotopy {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    ∃ H : TopAmbientIsotopy,
      (∀ x y z : ℝ, y ∈ Icc (0:ℝ) 1 → y ≤ 4*(-z) → y ≤ 4*(m+z) →
        H.H 1 (mkR3 x y z) = diamondPoint c x (-(1-y/50)) ((1-y/50)*(1+2*z/m))) ∧
      ∀ x y z : ℝ, y = 100 ∨ z = 0 ∨ z = -m →
        H.H 1 (mkR3 x y z) = diamondPoint c x (y/50-1) (1+2*z/m) := by
  let a : Fin 3 → ℝ := ![c,1/50,2/m]
  let b : Fin 3 → ℝ := ![0,-1,1]
  obtain ⟨F,hF⟩ := axis_affine a b (by intro i; fin_cases i <;> dsimp [a] <;> positivity)
  obtain ⟨G,hx,hfix,hG⟩ := RectanglePages.align_front m hm
  obtain ⟨J,hJ⟩ := cycle_axes
  obtain ⟨R,hR⟩ := rotate_square
  let A := composeIsotopies (composeIsotopies (composeIsotopies G F) J) R
  have eqF (v : R3) : F.H 1 v = mkR3 (c*v 0) (v 1/50-1) (1+2*v 2/m) := by
    apply xyz_ext <;> rw [hF] <;> dsimp [a,b,mkR3] <;> ring
  have eval (v : R3) : A.H 1 v = diamondPoint c (v 0)
      (Piccirillo__roundUnusedRectangles.planeCoords m (G.H 1 v)).1
      (Piccirillo__roundUnusedRectangles.planeCoords m (G.H 1 v)).2 := by
    change R.H 1 (J.H 1 (F.H 1 (G.H 1 v))) = _
    rw [eqF,hJ,hR,hx]
    rfl
  refine ⟨A,fun x y z hy h₁ h₂ => ?_,fun x y z hz => ?_⟩
  · rw [eval,hG x y z hy h₁ h₂]
    change diamondPoint c x ((1-y/50)*(-1)) ((1-y/50)*(1+2*z/m)) = _
    rw [mul_neg_one]
  · rw [eval,hfix _ hz]; rfl

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
