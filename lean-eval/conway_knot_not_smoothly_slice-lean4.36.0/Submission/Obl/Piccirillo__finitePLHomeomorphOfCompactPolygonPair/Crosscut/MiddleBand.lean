import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.TriangleBands
import Mathlib.Topology.TietzeExtension

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function Metric
open Schoenflies (Plane poly IsArcBetween)
open MeridianBall (triangle)

/-- A closed interval on the median away from the base and the opposite vertex. -/
noncomputable def middleFibers (p : AffineBasis (Fin 3) ℝ Plane) (lo hi : ℝ) : Set Plane :=
  (p.coord 2) ⁻¹' Icc lo hi ∩ {z | p.coord 0 z = p.coord 1 z}

theorem middleFibers_closed (p : AffineBasis (Fin 3) ℝ Plane) (lo hi : ℝ) :
    IsClosed (middleFibers p lo hi) :=
  (isClosed_Icc.preimage (p.coord 2).continuous_of_finiteDimensional).inter
    (isClosed_eq (p.coord 0).continuous_of_finiteDimensional (p.coord 1).continuous_of_finiteDimensional)

theorem middleFibers_interior (p : AffineBasis (Fin 3) ℝ Plane) {lo hi : ℝ}
    (pos : 0 < lo) (bound : hi < 1) : middleFibers p lo hi ⊆ interior (triangle p) := by
  rintro z ⟨⟨low,high⟩,mid⟩
  change p.coord 0 z = p.coord 1 z at mid
  have sum := p.sum_coord_apply_eq_one z
  rw [Fin.sum_univ_three] at sum
  change z ∈ interior (convexHull ℝ (range p))
  rw [p.interior_convexHull]
  intro i
  have upper : p.coord 2 z < 1 := high.trans_lt bound
  have lower : 0 < p.coord 2 z := pos.trans_le low
  fin_cases i <;> dsimp <;> linarith

/-- The endpoints of a barycentric crosscut straddle the median. Each
simple polygonal crossing in its band reaches the prescribed lifted part
of the disk, even if its projection doubles back. -/
theorem crosscut_reaches_middle (p : AffineBasis (Fin 3) ℝ Plane)
    (F : C(triangle p,Plane)) (fix : ∀ x : triangle p, x.val ∈ frontier (triangle p) → F x = x.val)
    (c : unitInterval) {lo hi ε : ℝ} (hc : c.val < 1) (pos : 0 < ε)
    (low : lo ≤ c.val-ε) (high : c.val+ε ≤ hi) :
    ∃ l : List Plane, ∃ ne : l ≠ [],
      l.head ne = triangleSquare p (0,c) ∧ l.getLast ne = triangleSquare p (1,c) ∧
      poly l ⊆ triangle p ∧
      (∀ x : triangle p, x.val ∈ poly l → |p.coord 2 (F x) - c.val| < ε) ∧
      IsArcBetween (poly l) (triangleSquare p (0,c)) (triangleSquare p (1,c)) ∧
      ∃ x : triangle p, x.val ∈ poly l ∧ F x ∈ middleFibers p lo hi := by
  obtain ⟨l,ne,s,t,sub,band,arc⟩ := simple_crosscut_in_band p F fix c hc pos
  let A := triangle p
  let H : C(A,ℝ) := ⟨fun x => p.coord 0 (F x) - p.coord 1 (F x),
    ((p.coord 0).continuous_of_finiteDimensional.comp F.continuous).sub
      ((p.coord 1).continuous_of_finiteDimensional.comp F.continuous)⟩
  have ca : IsClosed A := ((finite_range p).isCompact_convexHull ℝ).isClosed
  obtain ⟨G,extG⟩ := H.exists_restrict_eq ca
  have ev (x : A) : G x.val = H x := DFunLike.congr_fun extG x
  have Gside (z : RectangleContinuation.Square) (hz : z.1 = 0 ∨ z.1 = 1) :
      G (triangleSquare p z) = (1-z.2.val)*(1-z.1.val) - (1-z.2.val)*z.1.val := by
    let x : A := ⟨_,triangleSquare_mem p z⟩
    rw [ev x]
    change p.coord 0 (F x) - p.coord 1 (F x) = _
    rw [fix x (triangleSquare_boundary p z (hz.imp_right Or.inl))]
    exact congrArg₂ (·-·) (triangleSquare_weights p z).1 (triangleSquare_weights p z).2.1
  have start : 0 ≤ G (triangleSquare p (0,c)) := by
    rw [Gside _ (Or.inl rfl)]
    simpa using (sub_nonneg.mpr c.property.2 : 0 ≤ 1 - c.val)
  have term : G (triangleSquare p (1,c)) ≤ 0 := by
    rw [Gside _ (Or.inr rfl)]
    simpa using (sub_nonneg.mpr c.property.2 : 0 ≤ 1 - c.val)
  have a : triangleSquare p (0,c) ∈ poly l := s ▸ Schoenflies.head_mem_poly ne
  have b : triangleSquare p (1,c) ∈ poly l := t ▸ Schoenflies.getLast_mem_poly ne
  obtain ⟨z,hz,value⟩ := (Schoenflies.isConnected_poly ne).isPreconnected.intermediate_value b a
    G.continuous.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨term,start⟩)
  let x : A := ⟨z,sub hz⟩
  have near := abs_lt.mp (band x hz)
  refine ⟨l,ne,s,t,sub,band,arc,x,hz,⟨⟨?_,?_⟩,?_⟩⟩
  · change lo ≤ p.coord 2 (F x)
    linarith [near.1]
  · change p.coord 2 (F x) ≤ hi
    linarith [near.2]
  · exact sub_eq_zero.mp ((ev x).symm.trans value)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
