-- Adapted from LOT tree conway_knot_not_smoothly_slice, root/x0001 at 03edad8,
-- Submission/Obl/Root/AffineKnotMovie.lean (x0089).
import Submission.Lib.PolygonPresentations
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.AffineKnotMovie

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
open Submission.Lib.KirbyRealization Submission.Lib.PolygonPresentations
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures

abbrev Steps (p q : Loop) :=
  Relation.ReflTransGen (fun u v => IsotopyStep u v ∅ ∧ Simple v) p q

theorem steps_of_motion {p q : Loop} (hp : Simple p) (hq : Simple q)
    (h : Motion (fun _ : Fin 1 => p) (fun _ => q)) : Steps p q := by
  have valid {l : Loop} (hl : Simple l) : LinkValid (fun _ : Fin 1 => l) :=
    ⟨fun _ => hl,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have one {a b : Fin 1 → Loop} (e : Movie a b) : Steps (a 0) (b 0) := by
    induction e with
    | refl => exact .refl
    | @tail a b _ h ih =>
      obtain ⟨_,v,i,_,s⟩ := h
      obtain rfl := Subsingleton.elim i 0
      have emp : obstacle a 0 = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨j, hj, _⟩
        exact hj (Subsingleton.elim _ _)
      rw [emp] at s
      exact ih.tail ⟨s,v.1 0⟩
  exact one (movie_of_motion (valid hp) (valid hq) h)

structure Row where
  target : Fin 3
  source : Fin 3
  factor : ℚ
  shear : ℚ
  shift : ℚ

def Row.valid (r : Row) := decide (r.target ≠ r.source ∧ 0 < r.factor)

def Row.apply (r : Row) (x : Point) : Point := fun k =>
  if k = r.target then r.factor*x k + r.shear*x r.source + r.shift else x k

private noncomputable def line (r : Row) (t : ℝ) : R3 →ₗ[ℝ] R3 where
  toFun x := WithLp.toLp 2 (fun k => if k = r.target then
    ((1-t) + t*r.factor)*x k + (t*r.shear)*x r.source else x k)
  map_add' x y := by
    ext k
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    ext k
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

private noncomputable def affine (r : Row) (t : ℝ) : R3 →ᵃ[ℝ] R3 :=
  (line r t).toAffineMap +ᵥ AffineMap.const ℝ R3
    (WithLp.toLp 2 (fun k => if k = r.target then t*r.shift else 0))

private theorem affine_at (r : Row) (t : ℝ) (x : R3) (k : Fin 3) :
    affine r t x k = if k = r.target then
      ((1-t) + t*r.factor)*x k + (t*r.shear)*x r.source + t*r.shift else x k := by
  simp [affine,line,PiLp.add_apply]
  split_ifs <;> simp

private theorem affine_injective (r : Row) (hr : r.valid = true) (t : unitInterval) :
    Injective (affine r t) := by
  have h := of_decide_eq_true hr
  have hpos : 0 < (1-(t:ℝ)) + (t:ℝ)*r.factor := by
    rcases t.2.1.eq_or_lt with ht | ht
    · simp [←ht]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2) (mul_pos ht (Rat.cast_pos.mpr h.2))
  intro x y he
  have coord (k : Fin 3) := congrArg (fun z : R3 => z k) he
  have hs := coord r.source
  simp only [affine_at,ite_eq_right h.1.symm] at hs
  ext k
  have hk := coord k
  simp only [affine_at] at hk
  split_ifs at hk with eq
  · rw [hs] at hk
    exact mul_left_cancel₀ hpos.ne' (add_right_cancel (add_right_cancel hk))
  · exact hk

private theorem affine_cast (r : Row) (p : Point) :
    affine r 1 (realPoint p) = realPoint (r.apply p) := by
  ext k
  rw [affine_at]
  delta realPoint
  simp only [Row.apply]
  split_ifs <;> simp

private theorem continuous_vertex (r : Row) (x : R3) :
    Continuous (fun t : unitInterval => affine r (t:ℝ) x) := by
  apply (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
  intro k
  change Continuous (fun t : unitInterval => affine r (t:ℝ) x k)
  simp only [affine_at]
  split_ifs <;> fun_prop

private theorem mapPolygon_vertices (a : R3 →ᵃ[ℝ] R3) (p : PLKnot) :
    (mapPolygon a p).vertices = p.vertices.map a := rfl

/-- A positive rescaling and a shear of a single coordinate give an actual
rational triangle movie. Translation in the moving coordinate is allowed. -/
theorem row_steps (r : Row) (hr : r.valid = true) {p : Loop} (hp : Simple p) :
    Steps p (p.map r.apply) ∧ Simple (p.map r.apply) := by
  let P : PLKnot := ⟨p.map realPoint, by simpa using hp.1⟩
  have hP : P.IsSimple := (simple_iff_rationalSimple rfl).mpr hp
  have hr1 : (mapPolygon (affine r 1) P).vertices = (p.map r.apply).map realPoint := by
    simp [mapPolygon_vertices,P,List.map_map,Function.comp_def,affine_cast]
  have hq : Simple (p.map r.apply) := (simple_iff_rationalSimple hr1).mp
    (mapPolygon_simple (affine_injective r hr 1) hP)
  refine ⟨steps_of_motion hp hq ?_,hq⟩
  refine ⟨fun t _ => mapPolygon (affine r t) P,fun _ => ⟨?_,?_⟩,
    fun t _ => ⟨mapPolygon_simple (affine_injective r hr t) hP, by simp [mapPolygon_vertices]⟩,
    fun _ i j hij => (hij (Subsingleton.elim i j)).elim,?_⟩
  · apply (Submission.Lib.MarkedHandles.loopImage_eq ?_).symm
    change p.map realPoint = (p.map realPoint).map (affine r 0)
    have id0 (x : R3) : affine r 0 x = x := by ext k; simp [affine_at]
    simp [List.map_map,Function.comp_def,id0]
  · exact (Submission.Lib.MarkedHandles.loopImage_eq hr1.symm).symm
  · intro i k
    have hk : k.val < P.vertices.length := by simpa [mapPolygon_vertices] using k.isLt
    simpa [mapPolygon_vertices,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,
      hk] using continuous_vertex r P.vertices[k.val]

def run (p : Loop) (rows : List Row) : Loop :=
  rows.foldl (fun q r => q.map r.apply) p

theorem run_steps (rows : List Row) (h : rows.all Row.valid = true) {p : Loop}
    (hp : Simple p) : Steps p (run p rows) ∧ Simple (run p rows) := by
  induction rows generalizing p with
  | nil => exact ⟨.refl,hp⟩
  | cons r rs ih =>
    have ⟨hr,hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨m,hm⟩ := row_steps r hr hp
    obtain ⟨n,hn⟩ := ih hs hm
    exact ⟨m.trans n,hn⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.AffineKnotMovie
