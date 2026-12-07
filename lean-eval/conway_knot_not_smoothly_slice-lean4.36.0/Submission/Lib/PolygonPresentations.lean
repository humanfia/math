-- Adapted from: here:o014
import Submission.Lib.PolygonMotion
import Submission.Lib.PolygonalMoves

open LeanEval.KnotTheory Function Set
open Submission.Lib.PolygonMotion Submission.Lib.PolygonalMoves

namespace Submission.Lib.PolygonPresentations

/-- Rotate the first vertex while preserving cyclic order. -/
def cyclic (P : PLKnot) (k : ℕ) : PLKnot :=
  ⟨P.vertices.rotate k, by simpa using P.three_le⟩

private theorem vertices_cyclic (P : PLKnot) (k : ℕ) :
    (cyclic P k).vertices = P.vertices.rotate k := rfl

private theorem vertex_cyclic (P : PLKnot) (k : ℕ) (i : ℤ) :
    vertex (cyclic P k) i = vertex P (i+k) := by
  let n := P.vertices.length
  have hn : (0:ℤ) < n := by have := P.three_le; dsimp [n]; omega
  have hm : 0 ≤ i % n := Int.emod_nonneg _ hn.ne'
  have hmn : (i % (n:ℤ)).toNat < n := by have := Int.emod_lt_of_pos i hn; omega
  have e : (((i % (n:ℤ)).toNat+k) % n) = ((i+k) % n).toNat := by
    rw [← Int.toNat_natCast ((((i % (n:ℤ)).toNat+k) % n))]
    apply congrArg Int.toNat
    rw [Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg hm, Int.emod_add_emod]
  simp only [vertices_cyclic, vertex, List.length_rotate, List.getD_eq_getElem?_getD]
  rw [List.getElem?_rotate hmn, e]

theorem curve_cyclic (P : PLKnot) (k : ℕ) (s : ℝ) :
    plCurve (cyclic P k).vertices s = plCurve P.vertices (s+k) := by
  rw [pl_floor, pl_floor]
  simp only [edgeVelocity, vertex_cyclic, Int.floor_add_natCast, Int.fract_add_natCast]
  rw [add_right_comm ⌊s⌋ 1 (k:ℤ)]

theorem cyclic_simple {P : PLKnot} (hp : P.IsSimple) (k : ℕ) : (cyclic P k).IsSimple := by
  have hn : (0:ℝ) < P.vertices.length := by exact_mod_cast (by have := P.three_le; omega : 0 < P.vertices.length)
  have hi := injOn_shift hn (pl_periodic P) (fun _ hu _ hv => hp _ _ hu hv) k
  intro u v hu hv he
  simp only [vertices_cyclic,List.length_rotate] at hu hv
  rw [curve_cyclic, curve_cyclic] at he
  exact add_right_cancel (hi ⟨by linarith [hu.1],by linarith [hu.2]⟩
    ⟨by linarith [hv.1],by linarith [hv.2]⟩ he)

theorem image_eq_range_curve (P : PLKnot) : P.image = range (plCurve P.vertices) := by
  let n := (P.vertices.length : ℝ)
  have hn : (0:ℝ) < n := by dsimp [n]; exact_mod_cast (by have := P.three_le; omega : 0 < P.vertices.length)
  let : Fact (0 < n) := ⟨hn⟩
  apply Subset.antisymm (image_subset_range ..)
  rintro _ ⟨s,rfl⟩
  let y := AddCircle.equivIco n 0 (s : AddCircle n)
  refine ⟨y, by simpa using y.2, ?_⟩
  exact congrArg (pl_periodic P).lift (AddCircle.coe_equivIco (p := n) (a := 0) (y := s))

theorem cyclic_image (P : PLKnot) (k : ℕ) : (cyclic P k).image = P.image := by
  rw [image_eq_range_curve, image_eq_range_curve]
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s+k,(curve_cyclic P k s).symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨s-k,by simp [curve_cyclic]⟩

/-- Apply an affine map to every entry of the ordered vertex list. -/
def mapPolygon (A : R3 →ᵃ[ℝ] R3) (P : PLKnot) : PLKnot :=
  ⟨P.vertices.map A, by simpa using P.three_le⟩

private theorem vertices_mapPolygon (A : R3 →ᵃ[ℝ] R3) (P : PLKnot) :
    (mapPolygon A P).vertices = P.vertices.map A := rfl

private theorem vertex_mapPolygon (A : R3 →ᵃ[ℝ] R3) (P : PLKnot) (k : ℤ) :
    vertex (mapPolygon A P) k = A (vertex P k) := by
  have hn : (0:ℤ) < P.vertices.length := by have := P.three_le; omega
  have hk : (k % (P.vertices.length : ℤ)).toNat < P.vertices.length := by
    have := Int.emod_nonneg k hn.ne'
    have := Int.emod_lt_of_pos k hn
    omega
  simp [vertex,vertices_mapPolygon,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]

theorem curve_mapPolygon (A : R3 →ᵃ[ℝ] R3) (P : PLKnot) (s : ℝ) :
    plCurve (mapPolygon A P).vertices s = A (plCurve P.vertices s) := by
  rw [pl_floor,pl_floor]
  simp only [edgeVelocity,vertex_mapPolygon]
  simpa [AffineMap.lineMap_apply, add_comm] using
    (A.apply_lineMap (vertex P ⌊s⌋) (vertex P (⌊s⌋+1)) (Int.fract s)).symm

theorem mapPolygon_image (A : R3 →ᵃ[ℝ] R3) (P : PLKnot) :
    (mapPolygon A P).image = A '' P.image := by
  rw [image_eq_range_curve, image_eq_range_curve, ← range_comp]
  exact congrArg range (funext (curve_mapPolygon A P))

theorem mapPolygon_simple {A : R3 →ᵃ[ℝ] R3} (hi : Injective A) {P : PLKnot} (hp : P.IsSimple) :
    (mapPolygon A P).IsSimple := by
  intro s t hs ht he
  simp only [vertices_mapPolygon, List.length_map] at hs ht
  rw [curve_mapPolygon,curve_mapPolygon] at he
  exact hp _ _ hs ht (hi he)

theorem triangleMove_mapAffine {A : R3 →ᵃ[ℝ] R3} (hi : Injective A) {S T : Set R3}
    (h : TriangleMove S T) : TriangleMove (A '' S) (A '' T) := by
  obtain ⟨P,Q,hp,hq,rfl,rfl,a,b,c,tail,hP,hQ,hempty⟩ := h
  refine ⟨mapPolygon A P,mapPolygon A Q,mapPolygon_simple hi hp,mapPolygon_simple hi hq,
    mapPolygon_image A P,mapPolygon_image A Q,A a,A b,A c,tail.map A,?_,?_,?_⟩
  · simp [vertices_mapPolygon,hP]
  · simp [vertices_mapPolygon,hQ]
  · intro s hs h
    simp only [vertices_mapPolygon, List.length_map] at hs
    rw [curve_mapPolygon] at h
    have he : A '' convexHull ℝ ({a,b,c} : Set R3) = convexHull ℝ ({A a,A b,A c} : Set R3) := by
      simp [A.image_convexHull]
    rw [← he, hi.mem_set_image] at h
    exact hempty _ hs h

theorem triangleChain_mapAffine {A : R3 →ᵃ[ℝ] R3} (hi : Injective A) {S T : Set R3}
    (h : Relation.EqvGen TriangleMove S T) : Relation.EqvGen TriangleMove (A '' S) (A '' T) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (triangleMove_mapAffine hi h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem polygon_subset_convexHull (P : PLKnot) :
    P.image ⊆ convexHull ℝ {x | x ∈ P.vertices} := by
  have hn : (0:ℤ) < P.vertices.length := by have := P.three_le; omega
  have mem (i : ℤ) : vertex P i ∈ convexHull ℝ {x | x ∈ P.vertices} := by
    have hk : (i % (P.vertices.length:ℤ)).toNat < P.vertices.length := by
      have := Int.emod_nonneg i hn.ne'
      have := Int.emod_lt_of_pos i hn
      omega
    apply subset_convexHull
    simp [vertex,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
  rintro _ ⟨s,_,rfl⟩
  rw [pl_floor]
  exact (convex_convexHull ..).add_smul_sub_mem (mem _) (mem _) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

/-- A single nonzero translation by triangle moves can be repeated until the polygon
misses any prescribed compact set. -/
theorem displace_of_one_translation (P : PLKnot) {v : R3} (hv : v ≠ 0)
    (hmove : Relation.EqvGen TriangleMove P.image ((fun x : R3 => x+v) '' P.image))
    (K : Set R3) (hK : IsCompact K) :
    ∃ w : R3, Disjoint ((fun x : R3 => x+w) '' P.image) K ∧
      Relation.EqvGen TriangleMove P.image ((fun x : R3 => x+w) '' P.image) := by
  have step (k : ℕ) : Relation.EqvGen TriangleMove P.image
      ((fun x : R3 => x+(k:ℝ) • v) '' P.image) := by
    induction k with
    | zero => simpa using Relation.EqvGen.refl (r := TriangleMove) P.image
    | succ k ih =>
      let e := AffineEquiv.constVAdd ℝ R3 ((k:ℝ) • v)
      have he := triangleChain_mapAffine (A := e.toAffineMap) e.injective hmove
      change Relation.EqvGen TriangleMove ((fun x : R3 => (k:ℝ) • v+x) '' P.image)
        ((fun x : R3 => (k:ℝ) • v+x) '' ((fun x : R3 => x+v) '' P.image)) at he
      simp only [image_image, Nat.cast_succ, add_smul, one_smul] at he ⊢
      exact .trans _ _ _ ih (by simpa only [add_comm,add_left_comm,add_assoc] using he)
  obtain ⟨a,ha⟩ := hK.isBounded.subset_ball (0:R3)
  obtain ⟨b,hb⟩ := ((P.vertices.finite_toSet.isCompact_convexHull ℝ).isBounded.subset
    (polygon_subset_convexHull P)).subset_ball (0:R3)
  obtain ⟨n,hn⟩ := exists_nat_gt ((a+b)/‖v‖)
  have hbig := (div_lt_iff₀ (norm_pos_iff.mpr hv)).mp hn
  refine ⟨(n:ℝ) • v, disjoint_left.mpr ?_, step n⟩
  rintro _ ⟨x,hx,rfl⟩ hk
  have h₁ : ‖x‖ < b := by simpa using hb hx
  have h₂ : ‖x+(n:ℝ) • v‖ < a := by simpa using ha hk
  have h := norm_sub_le (x+(n:ℝ) • v) x
  simp only [add_sub_cancel_left, norm_smul, Real.norm_natCast] at h
  linarith

end Submission.Lib.PolygonPresentations
