import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.WallJoining

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame

open LeanEval.KnotTheory Set
open scoped Topology

variable {V : Type*}

/-- Limiting ordered planes for a frame. Some planes may coincide at the
limit, but every original polygon edge still crosses levels transversely. -/
structure Limit (A : SliceFrame V) where
  normal : R3 →L[ℝ] ℝ
  hemisphere : 0 < normal depthAxis * A.normal depthAxis
  height : ℕ → ℝ
  monotone : Monotone height
  at_vertex : ∀ v, height (A.cycle.level v) = normal (A.pos v)
  sloped : ∀ v, normal (A.pos (A.cycle.next v)) ≠ normal (A.pos v)

namespace Limit

variable {A : SliceFrame V} (L : Limit A)

private def average (t : unitInterval) (x y : ℝ) := (1-t.val)*x + t.val*y

private theorem strict_average (t : unitInterval) {x y u v : ℝ} (h : x < y) (k : u < v) :
    average t x u < average t y v := by
  rcases t.property.1.eq_or_lt with e|ht
  · simpa [average, ← e] using h
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr t.property.2))
      (mul_lt_mul_of_pos_left k ht)

private theorem ordered (v : V) :
    L.height (A.cycle.level (A.cycle.next v)) < L.height (A.cycle.level v) ∨
    L.height (A.cycle.level v) < L.height (A.cycle.level (A.cycle.next v)) :=
  lt_or_gt_of_ne (by rw [L.at_vertex, L.at_vertex]; exact L.sloped v)

/-- Move linearly from the limiting direction and planes to the regular ones. -/
noncomputable def family : WallMovie V unitInterval where
  cycle := A.cycle
  point _ := A.pos
  continuous_point _ := continuous_const
  embedded _ := A.embedded
  normal t := (1-t.val) • L.normal + t.val • A.normal
  continuous_normal := by fun_prop
  transverse t := by
    change average t (L.normal depthAxis) (A.normal depthAxis) ≠ 0
    rcases mul_pos_iff.mp L.hemisphere with h|h
    · exact (by simpa [average] using strict_average t h.1 h.2 :
        0 < average t (L.normal depthAxis) (A.normal depthAxis)).ne'
    · exact (by simpa [average] using strict_average t h.1 h.2 :
        average t (L.normal depthAxis) (A.normal depthAxis) < 0).ne
  height t j := average t (L.height j) (A.height j)
  continuous_height _ := by unfold average; fun_prop
  monotone t i j h := add_le_add (mul_le_mul_of_nonneg_left (L.monotone h) (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left (A.increasing.monotone h) t.property.1)
  at_vertex t v := by simp [average, L.at_vertex, A.at_vertex]
  sloped t v := by
    change average t (L.normal _) (A.normal _) ≠ average t (L.normal _) (A.normal _)
    simp only [← L.at_vertex, ← A.at_vertex]
    rcases L.ordered v with h|h
    · exact (strict_average t h (A.increasing (L.monotone.reflect_lt h))).ne
    · exact (strict_average t h (A.increasing (L.monotone.reflect_lt h))).ne'

theorem regular (t : unitInterval) (ht : t ∈ Ioi (0 : unitInterval)) : StrictMono (L.family.height t) := by
  intro i j h
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (L.monotone h.le) (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left (A.increasing h) ht)

private theorem regular_end :
    ((L.family.on (Ioi 0) L.regular).frame ⟨1, (show (0 : unitInterval) < 1 from zero_lt_one)⟩) = A := by
  apply SliceFrame.ext (A := (L.family.on (Ioi 0) L.regular).frame _) (B := A) rfl rfl
  · change (1-(1:ℝ)) • L.normal + (1:ℝ) • A.normal = A.normal
    simp
  · funext j
    change average 1 _ _ = _
    simp [average]

/-- The two numberings at the limiting configuration may assign different
indices to vertices in a block of coincident planes. -/
theorem join [Fintype V] [Nonempty V] {B : SliceFrame V} (K : Limit B)
    (cycle : A.cycle.next = B.cycle.next) (pos : A.pos = B.pos)
    (normal : L.normal = K.normal) (height : L.height = K.height) : A.Compatible B := by
  have meet : (0 : unitInterval) ∈ closure (Ioi (0 : unitInterval)) := by
    rw [closure_Ioi' (show (Ioi (0 : unitInterval)).Nonempty from ⟨1,(show (0 : unitInterval) < 1 from zero_lt_one)⟩)]
    exact (show (0 : unitInterval) ≤ 0 from le_rfl)
  let : PreconnectedSpace (Ioi (0 : unitInterval)) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have n : L.family.normal 0 = K.family.normal 0 := by simp [family, normal]
  have z : L.family.height 0 = K.family.height 0 := by funext j; simp [family,average,height]
  have e := L.family.join K.family _ _ L.regular K.regular meet meet cycle pos n z
    ⟨1,(show (0 : unitInterval) < 1 from zero_lt_one)⟩ ⟨1,(show (0 : unitInterval) < 1 from zero_lt_one)⟩
  rwa [L.regular_end, K.regular_end] at e

end Limit

/-- A monotone coalescence of planes for fixed vertex positions and direction. -/
def fixedLimit (A : SliceFrame V) (z : ℕ → ℝ) (hm : Monotone z)
    (hv : ∀ v, z (A.cycle.level v) = A.normal (A.pos v)) : Limit A where
  normal := A.normal
  hemisphere := mul_self_pos.mpr A.transverse
  height := z
  monotone := hm
  at_vertex := hv
  sloped v := by
    rw [← A.at_vertex, ← A.at_vertex]
    exact A.increasing.injective.ne (A.cycle.sloped v)

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame
