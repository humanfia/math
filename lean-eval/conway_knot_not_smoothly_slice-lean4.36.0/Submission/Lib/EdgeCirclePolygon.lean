-- Adapted from: here:o041
import Submission.Lib.EdgeCirclePolygon.CyclicPartition
import Submission.Lib.PolygonMotion

/-! A polygonal knot in the challenge's parametrization for each triangulated edge circle. -/

namespace Submission.Lib.EdgeCirclePolygon

open Set LeanEval.KnotTheory AffineMap
open Submission.Lib.PolygonMotion

private theorem image_Ico_erase_endpoint {X : Type*} {f : ℝ → X} {a b : ℝ}
    (h : a ≤ b) (hi : InjOn f (Icc a b)) :
    f '' Ico a b = (f '' Icc a b) \ {f b} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, Ico_subset_Icc_self hx, rfl⟩, fun he =>
      hx.2.ne (hi (Ico_subset_Icc_self hx) (right_mem_Icc.mpr h) he)⟩
  · rintro ⟨⟨x, hx, rfl⟩, he⟩
    exact ⟨x, ⟨hx.1, hx.2.lt_of_ne (fun hxb => he (congrArg f hxb))⟩, rfl⟩

namespace CyclicPartition

variable {A : Set R3} (P : CyclicPartition A)

/-- Interpolate the ordered breakpoints with unit time per edge. -/
noncomputable def polygon : PLKnot where
  vertices := List.ofFn (fun i : Fin P.n => P.curve (P.times i.castSucc))
  three_le := by simpa using P.three_le

private theorem edge_ne (i : Fin P.n) :
    P.curve (P.times i.castSucc) ≠ P.curve (P.times i.succ) := by
  have hl := P.times.strictMono i.castSucc_lt_succ
  exact fun he => hl.ne (P.edge_inj i (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) he)

private theorem halfedge_image (i : Fin P.n) :
    P.curve '' Ico (P.times i.castSucc) (P.times i.succ) =
    lineMap (P.curve (P.times i.castSucc)) (P.curve (P.times i.succ)) '' Ico (0 : ℝ) 1 := by
  rw [image_Ico_erase_endpoint (P.times.monotone i.castSucc_lt_succ.le) (P.edge_inj i),
    image_Ico_erase_endpoint zero_le_one (lineMap_injective ℝ (P.edge_ne i)).injOn,
    P.edge_image, segment_eq_image_lineMap, lineMap_apply_one]

private theorem time_cover {t : ℝ} (ht : t ∈ Ico 0 1) :
    ∃ i : Fin P.n, t ∈ Ico (P.times i.castSucc) (P.times i.succ) := by
  classical
  let S := Finset.univ.filter (fun i : Fin (P.n+1) => P.times i ≤ t)
  have hmem (i) : i ∈ S ↔ P.times i ≤ t := by simp [S]
  have hne : S.Nonempty := ⟨0, (hmem 0).mpr (P.first ▸ ht.1)⟩
  let j := S.max' hne
  have hj : P.times j ≤ t := (hmem j).mp (S.max'_mem hne)
  have hjlast : j ≠ Fin.last P.n := fun he => lt_irrefl t (ht.2.trans_le (by simpa [he, P.last] using hj))
  have hjlt : j.val < P.n := (Fin.lt_last_iff_ne_last.mpr hjlast : j < Fin.last P.n)
  let i : Fin P.n := ⟨j.val, hjlt⟩
  have hji : i.castSucc = j := rfl
  refine ⟨i, hji ▸ hj, lt_of_not_ge fun h => ?_⟩
  have hle := S.le_max' i.succ ((hmem i.succ).mpr h)
  exact (not_le_of_gt i.castSucc_lt_succ) (hji ▸ hle)

private theorem halfedge_subset (i : Fin P.n) :
    Ico (P.times i.castSucc) (P.times i.succ) ⊆ Ico 0 1 := by
  intro t ht
  exact ⟨(P.first ▸ P.times.monotone (Fin.zero_le i.castSucc)).trans ht.1,
    ht.2.trans_le (P.last ▸ P.times.monotone (Fin.le_last i.succ))⟩

private theorem halfedge_unique {i j : Fin P.n} {t : ℝ}
    (hi : t ∈ Ico (P.times i.castSucc) (P.times i.succ))
    (hj : t ∈ Ico (P.times j.castSucc) (P.times j.succ)) : i = j := by
  have h₁ := P.times.lt_iff_lt.mp (hi.1.trans_lt hj.2)
  have h₂ := P.times.lt_iff_lt.mp (hj.1.trans_lt hi.2)
  apply Fin.ext
  change i.val < j.val + 1 at h₁
  change j.val < i.val + 1 at h₂
  omega

private theorem polygon_vertices :
    P.polygon.vertices = List.ofFn (fun i : Fin P.n => P.curve (P.times i.castSucc)) := rfl

private theorem polygon_length : P.polygon.vertices.length = P.n := List.length_ofFn

private theorem polygon_vertex (i : Fin (P.n+1)) :
    vertex P.polygon (i.val : ℤ) = P.curve (P.times i) := by
  have hn : 0 < P.n := lt_of_lt_of_le (by decide : 0 < 3) P.three_le
  simp only [vertex, P.polygon_length, ← Int.natCast_mod, Int.toNat_natCast]
  by_cases hi : i.val < P.n
  · simp [polygon_vertices, Nat.mod_eq_of_lt hi, List.getD_eq_getElem?_getD, hi]
  · have he : i = Fin.last P.n := Fin.ext (by change i.val = P.n; have := i.isLt; omega)
    subst i
    simp [polygon_vertices, List.getD_eq_getElem?_getD, hn, P.last, P.period, ← P.first]

private theorem polygon_on_edge (i : Fin P.n) {s : ℝ}
    (hs : s ∈ Icc (i.val : ℝ) (i.val + 1)) :
    plCurve P.polygon.vertices s =
      lineMap (P.curve (P.times i.castSucc)) (P.curve (P.times i.succ)) (s - i.val) := by
  have h := pl_edge P.polygon (i.val : ℤ) s (by simpa using hs)
  simp only [edgeVelocity, Int.cast_natCast] at h
  rw [show (i.val : ℤ) = (i.castSucc.val : ℤ) from rfl,
    show (i.castSucc.val : ℤ) + 1 = (i.succ.val : ℤ) from (Nat.cast_succ i.val).symm,
    P.polygon_vertex, P.polygon_vertex] at h
  rw [h, lineMap_apply_module]
  change _ + (s - i.val) • (_ - _) = (1 - (s - i.val)) • _ + (s - i.val) • _
  module

private theorem floor_edge {s : ℝ} (hs : s ∈ Ico 0 (P.n : ℝ)) :
    ∃ i : Fin P.n, s ∈ Ico (i.val : ℝ) (i.val + 1) := by
  let k := ⌊s⌋₊
  have hlo : (k : ℝ) ≤ s := Nat.floor_le hs.1
  have hn : k < P.n := by exact_mod_cast hlo.trans_lt hs.2
  exact ⟨⟨k, hn⟩, hlo, Nat.lt_floor_add_one s⟩

theorem polygon_image : P.polygon.image = A := by
  change plCurve P.polygon.vertices '' Ico 0 (P.polygon.vertices.length : ℝ) = A
  rw [P.polygon_length]
  refine Eq.trans ?_ P.image
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨i, hi⟩ := P.floor_edge hs
    have hα : s - i.val ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hi.1, by linarith [hi.2]⟩
    exact image_mono (P.halfedge_subset i) ((P.halfedge_image i).symm ▸
      ⟨s - i.val, hα, (P.polygon_on_edge i (Ico_subset_Icc_self hi)).symm⟩)
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, hit⟩ := P.time_cover ht
    obtain ⟨u, hu, he⟩ := (P.halfedge_image i ▸ mem_image_of_mem P.curve hit :
      P.curve t ∈ lineMap _ _ '' Ico (0 : ℝ) 1)
    have hi : (i.val : ℝ) + 1 ≤ P.n := by exact_mod_cast i.isLt
    refine ⟨i.val + u, ⟨by positivity [hu.1], by linarith [hu.2]⟩, ?_⟩
    rw [P.polygon_on_edge i (by constructor <;> linarith [hu.1, hu.2]), add_sub_cancel_left]
    exact he

theorem polygon_simple : P.polygon.IsSimple := by
  intro s t hs ht he
  rw [P.polygon_length] at hs ht
  obtain ⟨i, hi⟩ := P.floor_edge hs
  obtain ⟨j, hj⟩ := P.floor_edge ht
  obtain ⟨u, hu, hs'⟩ : plCurve P.polygon.vertices s ∈ P.curve '' Ico (P.times i.castSucc) (P.times i.succ) := by
    rw [P.halfedge_image, P.polygon_on_edge i (Ico_subset_Icc_self hi)]
    exact ⟨s-i.val, ⟨sub_nonneg.mpr hi.1, by linarith [hi.2]⟩, rfl⟩
  obtain ⟨v, hv, ht'⟩ : plCurve P.polygon.vertices t ∈ P.curve '' Ico (P.times j.castSucc) (P.times j.succ) := by
    rw [P.halfedge_image, P.polygon_on_edge j (Ico_subset_Icc_self hj)]
    exact ⟨t-j.val, ⟨sub_nonneg.mpr hj.1, by linarith [hj.2]⟩, rfl⟩
  obtain rfl := P.injectiveOn (P.halfedge_subset i hu) (P.halfedge_subset j hv) (hs'.trans (he.trans ht'.symm))
  obtain rfl := P.halfedge_unique hu hv
  rw [P.polygon_on_edge i (Ico_subset_Icc_self hi), P.polygon_on_edge i (Ico_subset_Icc_self hj)] at he
  exact sub_left_inj.mp (lineMap_injective ℝ (P.edge_ne i) he)

end CyclicPartition

/-- A finite edge mark homeomorphic to a circle is the image of a simple PL knot. -/
theorem exists_simple_polygon_of_edgeCircle {D A : Set R3}
    (htri : Submission.Lib.PolyhedralPairs.HasEdgeTriangulation D A) (hA : Nonempty (Circle ≃ₜ A)) :
    ∃ K : PLKnot, K.IsSimple ∧ K.image = A := by
  obtain ⟨P⟩ := cyclicPartition_of_edgeCircle htri hA.some
  exact ⟨P.polygon, P.polygon_simple, P.polygon_image⟩

end Submission.Lib.EdgeCirclePolygon
