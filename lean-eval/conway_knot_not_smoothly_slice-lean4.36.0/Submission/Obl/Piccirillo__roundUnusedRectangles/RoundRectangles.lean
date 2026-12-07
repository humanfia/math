-- From o045, branch x0112 at 1ed384f, Submission/Obl/Piccirillo__matchSplitRims/RoundRectangles.lean.
import Submission.Obl.Piccirillo__roundUnusedRectangles.Square
import Submission.Obl.Piccirillo__roundUnusedRectangles.RemoteCaps

namespace Submission.Obl.Piccirillo__roundUnusedRectangles

open Function Set LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Lib.OrientedBraidClosure Lib.RibbonSurface Lib.RibbonBoundary Lib.PolygonRounding
open scoped ContDiff

private noncomputable def ellipseCap (x : ℝ) {m : ℝ} (hm : 0 < m) : Cap :=
  let hf : ContDiff ℝ ∞ (place x m) := place_contDiff m contDiff_const contDiff_id
  ⟨place x m, hf, (place_injective x hm.ne').injOn, fun _ _ =>
    (Piccirillo__sliceOfTraceEmbedding.regularAt_of_leftInverse (g := planeCoords m) hf.contDiffAt
      ((coords_contDiff m).differentiable (by simp) _) (Filter.Eventually.of_forall (coords_place x hm.ne'))).inj⟩

private abbrev halfspace (n : ℕ) : Set R3 := {v | v 0 ≤ (n:ℝ)}

private theorem row_move {n a b d : ℕ} (hn : n ≤ a) (hab : a+d ≤ b)
    (A B : Fin d → Cap) (hA : ∀ i, ∀ x ∈ (A i).disk, x 0 = ((a+i.val+1 : ℕ) : ℝ))
    (hB : ∀ i, ∀ x ∈ (B i).disk, x 0 = ((b+i.val+1 : ℕ) : ℝ)) :
    ∃ H : TopAmbientIsotopy, EqOn (H.H 1) id (halfspace n) ∧
      ∀ i s, H.H 1 ((A i).loop s) = (B i).loop s := by
  let π := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have hK : IsClosed (halfspace n) := isClosed_le π.continuous continuous_const
  have hconn : IsPreconnected (halfspace n)ᶜ := by
    have e : (halfspace n)ᶜ = {x : R3 | (n : ℝ) < π x} := by ext; simp [halfspace,π]
    rw [e]
    exact (convex_halfSpace_gt (𝕜 := ℝ) π.toLinearMap.isLinear _).isPreconnected
  have avoid {S : Set R3} {r : ℕ} (hr : n < r)
      (hS : ∀ x ∈ S, x 0 = (r : ℝ)) : Disjoint S (halfspace n) := by
    refine disjoint_left.mpr fun x hx hk => (Nat.not_le_of_gt hr) ?_
    have he : (r : ℝ) ≤ n := (hS x hx) ▸ hk
    exact_mod_cast he
  have sep {S T : Set R3} {r s : ℕ} (hrs : r ≠ s) (hS : ∀ x ∈ S, x 0 = (r : ℝ))
      (hT : ∀ x ∈ T, x 0 = (s : ℝ)) : Disjoint S T := by
    refine disjoint_left.mpr fun x hx hy => hrs ?_
    exact_mod_cast (hS x hx).symm.trans (hT x hy)
  apply move_cap_family hK hconn A B
  · exact fun i => avoid (by omega) (hA i)
  · exact fun i => avoid (by omega) (hB i)
  · exact fun i j hij => sep (fun e => hij (Fin.ext (by omega))) (hA i) (hA j)
  · exact fun i j hij => sep (fun e => hij (Fin.ext (by omega))) (hB i) (hB j)
  · exact fun i j _ => sep (by have := i.isLt; omega) (hA i) (hB j)

private theorem inverse_fixes {K : Set R3} {H : TopAmbientIsotopy} (h : EqOn (H.H 1) id K) :
    EqOn (H.Hinv 1) id K := by
  intro x hx
  simpa only [h hx,id_eq] using H.inv_left 1 x

private theorem inverse_carries {H : TopAmbientIsotopy} {u v : ℝ → R3}
    (h : Carries (H.H 1) u v) : Carries (H.Hinv 1) v u := by
  obtain ⟨s,ps,hs⟩ := h
  refine ⟨s.symm, fun t => s.injective ?_, fun t => ?_⟩
  · simp [ps]
  · rw [← s.apply_symm_apply t, ← hs, H.inv_left, s.symm_apply_apply]

/-- Round the unused rectangular components while fixing every point in the halfspace
containing the original braid. An intermediate row beyond both configurations leaves
space to move the oriented circles without crossings. -/
theorem round_rectangles (n m d q : ℕ) (hm : 0 < m) (hnq : n ≤ q) :
    ∃ G : TopAmbientIsotopy, EqOn (G.H 1) id {x : R3 | x 0 ≤ (n : ℝ)} ∧
      ∀ i : Fin d, Carries (G.H 1)
        (fun t : ℝ => plCurve (rectangleVertices (n+i.val+1) m) (t*(rectangleVertices (n+i.val+1) m).length))
        (fun t : ℝ => mkR3 ((q+i.val+1 : ℕ):ℝ) (unitCircle t).1 (unitCircle t).2) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨G,hG,hE⟩ := ellipse_to_square n hm'
  let a (i : Fin d) := n+i.val+1
  let C (i : Fin d) := ellipseCap (a i) hm'
  let P (i : Fin d) := rectangle (a i) m
  let rect (i : Fin d) (t : ℝ) := plCurve (P i).vertices (t*(P i).vertices.length)
  have hex (i : Fin d) : ∃ b, Carries (G.H 1) ((C i).orient b).loop (rect i) := by
    have hw := (C i).simpleLoop.map (subset_univ _) (G.continuous.uncurry_left 1).continuousOn
      (LeftInverse.injective (G.inv_left 1)).injOn
    have he : range (G.H 1 ∘ (C i).loop) = range (rect i) := by
      rw [range_comp,Cap.loop_range,show (C i).boundary = place (a i) m '' circle1 from rfl,
        hE _ (by dsimp [a]; push_cast; linarith),← rectangle_image _ _ hm]
      exact (polygon_loop_range _).symm
    obtain ⟨b,hb⟩ := carries_of_range_eq hw (polygon_simpleLoop (P i) (rectangle_simple _ _ hm)) he
    obtain ⟨s,hs,heq⟩ := hb
    refine ⟨b,s,hs,fun t => ?_⟩
    rw [Cap.orient_loop]
    exact heq t
  choose b hb using hex
  let D (i : Fin d) := (C i).orient (b i)
  let B (r : ℕ) (i : Fin d) := roundCap ((r+i.val+1 : ℕ):ℝ)
  have hf (r : ℕ) (i : Fin d) : ∀ x ∈ (B r i).disk, x 0 = ((r+i.val+1 : ℕ):ℝ) :=
    fun _ hx => roundCap_first hx
  let l := q+d
  obtain ⟨I,hI,hi⟩ := row_move (n := n) (b := l) le_rfl (by dsimp [l]; omega) D (B l)
    (fun i x hx => by
      rw [show (D i).disk = (C i).disk from (C i).orient_disk _] at hx
      obtain ⟨p,_,rfl⟩ := hx
      rfl) (hf l)
  obtain ⟨J,hJ,hj⟩ := row_move hnq (b := l) le_rfl (B q) (B l) (hf q) (hf l)
  let H := composeIsotopies (inverseIsotopy G) (composeIsotopies I (inverseIsotopy J))
  refine ⟨H,fun x hx => ?_,fun i => ?_⟩
  · change J.Hinv 1 (I.H 1 (G.Hinv 1 x)) = x
    rw [inverse_fixes hG hx, id_eq, hI hx, id_eq, inverse_fixes hJ hx, id_eq]
  · have hc : Carries (fun x => J.Hinv 1 (I.H 1 x)) (D i).loop (B q i).loop := by
      refine ⟨OrderIso.refl _,fun _ => rfl,fun t => ?_⟩
      change J.Hinv 1 (I.H 1 ((D i).loop t)) = (B q i).loop t
      rw [hi,← hj,J.inv_left]
    exact carries_comp (f := G.Hinv 1) (g := fun x => J.Hinv 1 (I.H 1 x)) (inverse_carries (hb i)) hc

end Submission.Obl.Piccirillo__roundUnusedRectangles
