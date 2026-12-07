import Submission.Lib.PolygonalMoves

namespace Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

open LeanEval.KnotTheory Set AffineMap
noncomputable section

abbrev side := segment ℝ (E := R3)

def disk (a b c : R3) := convexHull ℝ ({a, b, c} : Set R3)

theorem disk_swap (a b c : R3) : disk b a c = disk a b c := by
  simp only [disk, insert_comm b a]

theorem disk_rotate (a b c : R3) : disk b c a = disk a b c := by
  unfold disk
  congr 1
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

theorem disk_le {a b c : R3} {S : Set R3} (hS : Convex ℝ S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : disk a b c ⊆ S :=
  convexHull_min (by simpa only [insert_subset_iff, singleton_subset_iff] using And.intro ha ⟨hb,hc⟩) hS

theorem disk_vertices (a b c : R3) :
    a ∈ disk a b c ∧ b ∈ disk a b c ∧ c ∈ disk a b c := by
  have h : {a,b,c} ⊆ disk a b c := subset_convexHull ..
  simpa only [insert_subset_iff, singleton_subset_iff] using h

theorem disk_sides (a b c : R3) : side a b ⊆ disk a b c ∧
    side a c ⊆ disk a b c ∧ side c b ⊆ disk a b c := by
  obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
  have h : Convex ℝ (disk a b c) := convex_convexHull ..
  exact ⟨h.segment_subset ha hb, h.segment_subset ha hc, h.segment_subset hc hb⟩

/-- Scalar affine functions can interpolate arbitrary values at these three vertices. -/
def Independent (a b c : R3) : Prop :=
  ∀ u v w : ℝ, ∃ L : R3 →ᵃ[ℝ] ℝ, L a = u ∧ L b = v ∧ L c = w

theorem Independent.swap {a b c : R3} (h : Independent a b c) : Independent b a c := by
  intro u v w
  obtain ⟨L,ha,hb,hc⟩ := h v u w
  exact ⟨L,hb,ha,hc⟩

theorem Independent.rotate {a b c : R3} (h : Independent a b c) : Independent b c a := by
  intro u v w
  obtain ⟨L,ha,hb,hc⟩ := h w u v
  exact ⟨L,hb,hc,ha⟩

theorem Independent.ne {a b c : R3} (h : Independent a b c) : a ≠ b := by
  obtain ⟨L,ha,hb,_⟩ := h 0 1 0
  rintro rfl
  linarith

/-- Distinct endpoints either span the third point or support independent affine coordinates. -/
theorem independent_or_collinear {a b c : R3} (hab : a ≠ b) :
    Independent a b c ∨ Collinear ℝ ({a,b,c} : Set R3) := by
  classical
  have distinguish {x y : R3} (h : x ≠ y) :
      ∃ L : R3 →ᵃ[ℝ] ℝ, L x ≠ L y := by
    obtain ⟨i,hi⟩ : ∃ i : Fin 3, x i ≠ y i := by
      by_contra! hn
      exact h (PiLp.ext hn)
    exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.toAffineMap, hi⟩
  obtain ⟨F,hF⟩ := distinguish hab
  let H : R3 →ᵃ[ℝ] ℝ := (F b - F a)⁻¹ • (F - const ℝ R3 (F a))
  have H0 : H a = 0 := by change (F b-F a)⁻¹ * (F a-F a) = 0; ring
  have H1 : H b = 1 := by change (F b-F a)⁻¹ * (F b-F a) = 1; field_simp [sub_ne_zero.mpr hF.symm]
  let p := lineMap a b (H c)
  by_cases hp : c = p
  · right
    have hc := collinear_insert_of_mem_affineSpan_pair (lineMap_mem_affineSpan_pair (H c) a b)
    rw [← show p = lineMap a b (H c) by rfl, ← hp] at hc
    convert hc using 1
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  · left
    obtain ⟨G,hG⟩ := distinguish hp
    let K : R3 →ᵃ[ℝ] ℝ := G - (lineMap (G a) (G b)).comp H
    have K0 : K a = 0 := by change G a - lineMap _ _ (H a) = 0; simp [H0]
    have K1 : K b = 0 := by change G b - lineMap _ _ (H b) = 0; simp [H1]
    have Kc : K c ≠ 0 := by
      change G c - lineMap _ _ (H c) ≠ 0
      rw [← G.apply_lineMap]
      exact sub_ne_zero.mpr hG
    intro u v w
    let D := (lineMap u v).comp H
    refine ⟨D + ((w - D c) / K c) • K, ?_, ?_, ?_⟩
    · change lineMap u v (H a) + _ * K a = u
      simp [K0, H0]
    · change lineMap u v (H b) + _ * K b = v
      simp [K1, H1]
    · change D c + _ / K c * K c = w
      field_simp
      ring

theorem split_side {a b p : R3} (hp : p ∈ side a b) :
    side a p ∪ side p b = side a b := by
  rw [side, segment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  let L : ℝ →ᵃ[ℝ] R3 := lineMap a b
  have hu : segment ℝ 0 t ∪ segment ℝ t 1 = segment ℝ (0:ℝ) 1 := by
    rw [segment_eq_Icc ht.1, segment_eq_Icc ht.2, segment_eq_Icc zero_le_one]
    ext s
    simp only [mem_union, mem_Icc]
    grind [ht.1, ht.2]
  simpa [L, image_union] using congrArg (fun s => L '' s) hu

theorem disjoint_subsegments {a b : R3} (hab : a ≠ b) {p : R3} (hp : p ∈ side a b) :
    ∀ x ∈ side a p, x ∈ side p b → x = p := by
  rw [side, segment_eq_image_lineMap] at hp
  obtain ⟨t,ht,rfl⟩ := hp
  let L : ℝ →ᵃ[ℝ] R3 := lineMap a b
  have hleft : side a (L t) = L '' Icc 0 t := by rw [← segment_eq_Icc ht.1]; simp [L]
  have hright : side (L t) b = L '' Icc t 1 := by rw [← segment_eq_Icc ht.2]; simp [L]
  rw [hleft, hright]
  rintro _ ⟨s,hs,rfl⟩ ⟨u,hu,he⟩
  have eq := lineMap_injective (k := ℝ) hab he
  have : s = t := le_antisymm hs.2 (eq ▸ hu.1)
  rw [this]

theorem Independent.split_left {a b c : R3} (h : Independent a b c)
    {p : R3} (hp : p ∈ openSegment ℝ a b) : Independent a p c := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t,ht,rfl⟩ := hp
  intro u v w
  obtain ⟨L,ha,hb,hc⟩ := h u ((v-(1-t)*u)/t) w
  refine ⟨L,ha,?_,hc⟩
  rw [L.apply_lineMap, ha, hb, lineMap_apply_ring]
  field_simp [ht.1.ne']
  ring

theorem Independent.corner {a b c : R3} (h : Independent a b c) :
    ∀ x ∈ side a c, x ∈ side c b → x = c := by
  obtain ⟨L,ha,hb,hc⟩ := h 1 0 0
  intro x hx hy
  rw [side, segment_eq_image_lineMap] at hx hy
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨s,_,he⟩ := hy
  have hh := congrArg L he
  simp only [apply_lineMap, ha,hb,hc,lineMap_apply_ring] at hh
  rw [show t = 1 by linarith only [hh], lineMap_apply_one]

/-- With a vertex inserted strictly inside the base edge, the two new
triangles are on opposite sides of an affine plane through the cut. -/
theorem Independent.split_separator {a b c : R3} (h : Independent a b c)
    {p : R3} (hp : p ∈ openSegment ℝ a b) :
    ∃ L : R3 →ᵃ[ℝ] ℝ, L a < 0 ∧ 0 < L b ∧ L p = 0 ∧ L c = 0 ∧
      (∀ x ∈ disk a p c, L x ≤ 0) ∧ (∀ x ∈ disk p b c, 0 ≤ L x) := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  obtain ⟨L,ha,hb,hc⟩ := h (-t) (1-t) 0
  have hLa : L a < 0 := by linarith [ht.1]
  have hLb : 0 < L b := by linarith [ht.2]
  have hLp : L (lineMap a b t) = 0 := by rw [apply_lineMap, lineMap_apply_ring, ha,hb]; ring
  refine ⟨L,hLa,hLb,hLp,hc, ?_, ?_⟩
  · exact disk_le ((convex_Iic (𝕜 := ℝ) 0).affine_preimage L) hLa.le hLp.le hc.le
  · exact disk_le ((convex_Ici (𝕜 := ℝ) 0).affine_preimage L) hLp.ge hLb.le hc.ge

theorem endpoint_of_nonpos {x y z : R3} {L : R3 →ᵃ[ℝ] ℝ} (hx : L x = 0)
    (hy : 0 < L y) (hz : z ∈ side x y) (hLz : L z ≤ 0) : z = x := by
  rw [side, segment_eq_image_lineMap] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  rw [apply_lineMap, lineMap_apply_ring, hx, mul_zero, zero_add] at hLz
  rw [show t = 0 from le_antisymm (le_of_not_gt (fun ht' => (mul_pos ht' hy).not_ge hLz)) ht.1, lineMap_apply_zero]

theorem endpoint_of_nonneg {x y z : R3} {L : R3 →ᵃ[ℝ] ℝ} (hx : L x = 0)
    (hy : L y < 0) (hz : z ∈ side x y) (hLz : 0 ≤ L z) : z = x := by
  apply endpoint_of_nonpos (L := -L) (by change -L x = 0; simp [hx]) (by change 0 < -L y; linarith) hz
  change -L z ≤ 0
  linarith

end
end Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
