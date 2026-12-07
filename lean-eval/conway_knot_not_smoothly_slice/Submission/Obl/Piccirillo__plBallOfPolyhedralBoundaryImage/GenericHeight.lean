-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/GenericHeight.lean.
import Submission.Lib.EdgeCirclePolygon.EdgeArcs

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set Geometry LeanEval.KnotTheory

/-- Tilt the height coordinate while keeping the other two coordinates fixed. -/
noncomputable def tiltHeight (a b : ℝ) : R3 ≃ₗ[ℝ] R3 where
  toFun x := WithLp.toLp 2 ![x 0, x 1, x 2 + a * x 0 + b * x 1]
  invFun x := WithLp.toLp 2 ![x 0, x 1, x 2 - a * x 0 - b * x 1]
  left_inv x := by
    ext i
    fin_cases i <;> first | rfl | (change x 2 + a * x 0 + b * x 1 - a * x 0 - b * x 1 = x 2; ring)
  right_inv x := by
    ext i
    fin_cases i <;> first | rfl | (change x 2 - a * x 0 - b * x 1 + a * x 0 + b * x 1 = x 2; ring)
  map_add' x y := by
    ext i
    fin_cases i <;> first | rfl | (change (x 2 + y 2) + a * (x 0 + y 0) + b * (x 1 + y 1) = _; change _ = (x 2 + a * x 0 + b * x 1) + (y 2 + a * y 0 + b * y 1); ring)
  map_smul' t x := by
    ext i
    fin_cases i <;> first | rfl | (change t * x 2 + a * (t * x 0) + b * (t * x 1) = t * (x 2 + a * x 0 + b * x 1); ring)

/-- A shear of three-space separates all heights on any prescribed finite set. -/
theorem separating_height {V : Set R3} (hV : V.Finite) :
    ∃ e : R3 ≃ₗ[ℝ] R3, InjOn (fun x => e x 2) V := by
  let A (p : R3 × R3) := (p.2 2 - p.1 2) / (p.1 0 - p.2 0)
  obtain ⟨a,ha⟩ := ((hV.prod hV).image A).exists_notMem
  let B (p : R3 × R3) := ((p.2 2 + a * p.2 0) - (p.1 2 + a * p.1 0)) / (p.1 1 - p.2 1)
  obtain ⟨b,hb⟩ := ((hV.prod hV).image B).exists_notMem
  refine ⟨tiltHeight a b, fun x hx y hy he => ?_⟩
  change x 2 + a * x 0 + b * x 1 = y 2 + a * y 0 + b * y 1 at he
  have h1 : x 1 = y 1 := by
    by_contra hn
    apply hb
    refine ⟨(x,y),⟨hx,hy⟩,?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr hn)).mpr (by dsimp [B]; linarith only [he])
  rw [h1] at he
  have h0 : x 0 = y 0 := by
    by_contra hn
    apply ha
    refine ⟨(x,y),⟨hx,hy⟩,?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr hn)).mpr (by dsimp [A]; linarith only [he])
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · change x 2 = y 2
    rw [h0] at he
    linarith

/-- The strict upper halfspace together with a single point of its bounding
plane is convex. -/
private theorem convex_above_vertex (l : R3 →ₗ[ℝ] ℝ) (p : R3) :
    Convex ℝ {x : R3 | x = p ∨ l p < l x} := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb hab
  change _ = p ∨ l p < l (a • x + b • y)
  change x = p ∨ l p < l x at hx
  change y = p ∨ l p < l y at hy
  have hsum : a * l p + b * l p = l p := by rw [← add_mul,hab,one_mul]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [hx,hy]
    exact Or.inl (by rw [← add_smul,hab,one_smul])
  · right
    rw [hx,map_add,map_smul,map_smul]
    change l p < a * l p + b * l y
    linarith only [hsum,mul_lt_mul_of_pos_left hy hb]
  · right
    rw [hy,map_add,map_smul,map_smul]
    change l p < a * l x + b * l p
    linarith only [hsum,mul_lt_mul_of_pos_left hx ha]
  · right
    rw [map_add,map_smul,map_smul]
    change l p < a * l x + b * l y
    linarith only [hsum,mul_lt_mul_of_pos_left hx ha,mul_lt_mul_of_pos_left hy hb]

/-- In generic coordinates the lowest vertex of a nonempty finite mesh is
the unique lowest point of its entire realization. -/
theorem mesh_strict_minimum (B : SimplicialComplex ℝ R3) (hf : B.faces.Finite)
    (hne : B.space.Nonempty) :
    ∃ (e : R3 ≃ₗ[ℝ] R3) (p : R3), InjOn (fun x => e x 2) B.vertices ∧
      p ∈ B.vertices ∧ ∀ x ∈ B.space, x ≠ p → e p 2 < e x 2 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨s,hs,_⟩ := SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨v,hv⟩ := SimplicialComplex.nonempty_of_mem_faces hs
  have hverts (t : Finset R3) (ht : t ∈ B.faces) : (t : Set R3) ⊆ B.vertices := by
    intro w hw
    exact B.vertices_eq.symm ▸ mem_iUnion₂.mpr ⟨t,ht,hw⟩
  have hV := Submission.Lib.EdgeCirclePolygon.finite_vertices hf
  obtain ⟨e,he⟩ := separating_height hV
  let l := (EuclideanSpace.proj (2 : Fin 3)).toLinearMap.comp e.toLinearMap
  obtain ⟨p,hp,hmin⟩ := Set.exists_min_image B.vertices l hV ⟨v,hverts s hs hv⟩
  refine ⟨e,p,he,hp,fun y hy hne => ?_⟩
  obtain ⟨t,ht,hy⟩ := SimplicialComplex.mem_space_iff.mp hy
  have hsub : (t : Set R3) ⊆ {z : R3 | z = p ∨ l p < l z} := by
    intro z hz
    rcases (hmin z (hverts t ht hz)).eq_or_lt with heq | hlt
    · exact Or.inl (he hp (hverts t ht hz) heq).symm
    · exact Or.inr hlt
  exact (convexHull_min hsub (convex_above_vertex l p) hy).resolve_left hne

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
