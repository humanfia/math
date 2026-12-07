-- Adapted from LOT o059/x0206, 1098471, Submission/Obl/Piccirillo__conwayCompanionPictures/ScreenMotion.lean.
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures
import Submission.Lib.KirbyRealization
import Submission.Lib.IntegralPolygonMoves

namespace Submission.Obl.Piccirillo__shearedBandToGrid.ScreenMotion

open Set LeanEval.KnotTheory Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures (Movie LinkValid obstacle movie_of_motion)
open scoped Matrix

private theorem one_path {a b : Fin 1 → Loop} (hm : Movie a b) :
    Lib.IntegralPolygonMoves.Path (a 0) (b 0) := by
  induction hm with
  | refl => exact .refl
  | @tail x y h st ih =>
    obtain ⟨_,hy,i,_,hi⟩ := st
    obtain rfl := Subsingleton.elim i 0
    have he : obstacle x 0 = ∅ := by ext z; simp [obstacle]
    exact ih.tail ⟨he ▸ hi,hy.1 0⟩

private theorem single_valid {p : Loop} (hp : Simple p) : LinkValid (fun _ : Fin 1 => p) :=
  ⟨fun _ => hp, fun i j h => (h (Subsingleton.elim i j)).elim⟩

private theorem curve_map (L : R3 →ₗ[ℝ] R3) (p : List R3) (t : ℝ) :
    plCurve (p.map L) t = L (plCurve p t) := by
  by_cases h : p.length = 0
  · simp [plCurve,h]
  · simp [plCurve,h,map_add,map_smul]

/-- A path of injective real linear maps taking rational values at the two
ends gives a finite ordinary triangle movie between the rational images. -/
theorem path_of_linear {p : Loop} (hp : Simple p) (f g : Point → Point)
    (L : unitInterval → R3 →ₗ[ℝ] R3) (cont : ∀ x, Continuous (fun t => L t x))
    (inj : ∀ t, Function.Injective (L t))
    (start : ∀ x, L 0 (realPoint x) = realPoint (f x))
    (finish : ∀ x, L 1 (realPoint x) = realPoint (g x)) :
    Lib.IntegralPolygonMoves.Path (p.map f) (p.map g) := by
  let v : List R3 := p.map realPoint
  let K : PLKnot := ⟨v, by simpa [v] using hp.1⟩
  let V (t : unitInterval) : PLKnot := ⟨v.map (L t),by simpa using K.three_le⟩
  have simpleK : K.IsSimple := (Lib.KirbyRealization.simple_iff_rationalSimple rfl).mpr hp
  have simpleV (t) : (V t).IsSimple := by
    intro a b ha hb hab
    change plCurve (v.map (L t)) a = plCurve (v.map (L t)) b at hab
    rw [curve_map,curve_map] at hab
    exact simpleK a b (by simpa [V,K] using ha) (by simpa [V,K] using hb) (inj t hab)
  have end0 : (V 0).vertices = (p.map f).map realPoint := by
    simp only [V,v,List.map_map];congr 1;funext x;exact start x
  have end1 : (V 1).vertices = (p.map g).map realPoint := by
    simp only [V,v,List.map_map];congr 1;funext x;exact finish x
  have h0 := (Lib.KirbyRealization.simple_iff_rationalSimple end0).mp (simpleV 0)
  have h1 := (Lib.KirbyRealization.simple_iff_rationalSimple end1).mp (simpleV 1)
  have movie : Motion (fun _ : Fin 1 => p.map f) (fun _ => p.map g) := by
    refine ⟨fun t _ => V t,?_,?_,?_,?_⟩
    · exact fun _ => ⟨(Lib.MarkedHandles.loopImage_eq end0.symm).symm,(Lib.MarkedHandles.loopImage_eq end1.symm).symm⟩
    · exact fun t _ => ⟨simpleV t,by simp [V]⟩
    · exact fun _ i j h => (h (Subsingleton.elim i j)).elim
    · intro _ k
      have eq (t : unitInterval) : (V t).vertices.getD k.val 0 = L t (v.getD k.val 0) := by
        simpa [V] using List.getD_map v (0 : R3) (n := k.val) (L t)
      simp_rw [eq]
      exact cont _
  exact one_path (movie_of_motion (single_valid h0) (single_valid h1) movie)

abbrev Mat (K : Type) := Matrix (Fin 3) (Fin 3) K

private def det3 {K : Type} [CommRing K] (m : Mat K) : K :=
  m 0 0 * m 1 1 * m 2 2 - m 0 0 * m 1 2 * m 2 1 - m 0 1 * m 1 0 * m 2 2 +
    m 0 1 * m 1 2 * m 2 0 + m 0 2 * m 1 0 * m 2 1 - m 0 2 * m 1 1 * m 2 0

/-- Nonnegative mixed determinant coefficients certify a nonsingular linear
interpolation between two positively oriented rational frames. -/
def positiveSegment (A B : Mat ℚ) : Bool :=
  decide (0 < det3 A ∧ 0 < det3 B ∧
    2*det3 B ≤ det3 (A+B) - det3 (A-B) ∧ 2*det3 A ≤ det3 (A+B) + det3 (A-B))

private def interpolate (A B : Mat ℚ) (t : unitInterval) : Mat ℝ :=
  fun i j => (1 - (t : ℝ)) * A i j + (t : ℝ) * B i j

private theorem det_ne {A B : Mat ℚ} (hc : positiveSegment A B = true) (t : unitInterval) :
    (interpolate A B t).det ≠ 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := of_decide_eq_true hc
  let a : ℝ := 1 - t
  let b : ℝ := t
  have h₁ : 0 ≤ ((det3 (A+B) - det3 (A-B) - 2*det3 B : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hc
  have h₂ : 0 ≤ ((det3 (A+B) + det3 (A-B) - 2*det3 A : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hd
  have ha' : 0 ≤ a := sub_nonneg.mpr t.property.2
  have hb' : 0 ≤ b := t.property.1
  have hA : (0 : ℝ) < det3 A := by exact_mod_cast ha
  have hB : (0 : ℝ) < det3 B := by exact_mod_cast hb
  have poly : (interpolate A B t).det =
      a^3 * (↑(det3 A) : ℝ) + b^3 * (↑(det3 B) : ℝ) +
      a^2*b/2 * ((det3 (A+B) - det3 (A-B) - 2*det3 B : ℚ) : ℝ) +
      a*b^2/2 * ((det3 (A+B) + det3 (A-B) - 2*det3 A : ℚ) : ℝ) := by
    simp only [Matrix.det_fin_three,det3,Matrix.add_apply,Matrix.sub_apply,interpolate,a,b]
    push_cast; ring
  rw [poly]
  apply ne_of_gt
  have pos : 0 < a^3 * (↑(det3 A) : ℝ) + b^3 * (↑(det3 B) : ℝ) := by
    rcases lt_or_eq_of_le hb' with H | H
    · positivity
    · have H' : a = 1 := by change 1 - (t : ℝ) = 1; rw [←show (0 : ℝ) = t from H]; norm_num
      rw [← H,H'];simpa using hA
  positivity

private noncomputable def realLinear (M : Mat ℝ) : R3 →ₗ[ℝ] R3 :=
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  e.symm.toLinearMap.comp (M.mulVecLin.comp e.toLinearMap)

private theorem inj_of_det {M : Mat ℝ} (h : M.det ≠ 0) : Function.Injective (realLinear M) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr ((M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr h))
  exact e.symm.injective.comp (hi.comp e.injective)

private theorem interpolate_cont (A B : Mat ℚ) (x : R3) :
    Continuous (fun t => realLinear (interpolate A B t) x) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  apply e.symm.continuous.comp
  apply continuous_pi
  intro i
  change Continuous (fun t : unitInterval => ∑ j : Fin 3, ((1 - (t : ℝ)) * A i j + (t : ℝ) * B i j) * x j)
  fun_prop

theorem path_segment {A B : Mat ℚ} (hc : positiveSegment A B = true) {p : Loop} (hp : Simple p) :
    Lib.IntegralPolygonMoves.Path (p.map A.mulVec) (p.map B.mulVec) := by
  refine path_of_linear hp _ _ (fun t => realLinear (interpolate A B t)) (interpolate_cont A B)
    (fun t => inj_of_det (det_ne hc t)) ?_ ?_
  · intro x; apply WithLp.ofLp_injective 2
    ext i; change ∑ j : Fin 3, ((1 - ((0 : unitInterval) : ℝ)) * A i j + ((0 : unitInterval) : ℝ) * B i j) * (x j : ℝ) = ↑(∑ j : Fin 3, A i j * x j)
    simp
  · intro x; apply WithLp.ofLp_injective 2
    ext i; change ∑ j : Fin 3, ((1 - ((1 : unitInterval) : ℝ)) * A i j + ((1 : unitInterval) : ℝ) * B i j) * (x j : ℝ) = ↑(∑ j : Fin 3, B i j * x j)
    simp

def torusMatrix : Mat ℚ := !![1187,0,-727; 0,1187,-1004; 862949,1191748,1408969]
def gridMatrix : Mat ℚ := !![1171,1020,0; 0,-15119,-1171; -1194420,1371241,-17704349]
private def quarter : Mat ℚ := !![1,0,0; 0,0,-1; 0,1,0]

theorem torus_frame {p : Loop} (hp : Simple p) :
    Lib.IntegralPolygonMoves.Path p (p.map torusMatrix.mulVec) := by
  have hi : (1 : Mat ℚ).mulVec = id := funext Matrix.one_mulVec
  simpa [hi] using path_segment (A := 1) (B := torusMatrix) (by decide +kernel) hp

theorem grid_frame {p : Loop} (hp : Simple p) :
    Lib.IntegralPolygonMoves.Path p (p.map gridMatrix.mulVec) := by
  have h := (path_segment (A := 1) (B := quarter) (by decide +kernel) hp).trans
    (path_segment (A := quarter) (B := gridMatrix) (by decide +kernel) hp)
  have hi : (1 : Mat ℚ).mulVec = id := funext Matrix.one_mulVec
  simpa [hi] using h

end Submission.Obl.Piccirillo__shearedBandToGrid.ScreenMotion
