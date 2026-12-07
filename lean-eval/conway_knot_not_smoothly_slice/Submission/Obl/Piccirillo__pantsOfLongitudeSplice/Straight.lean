import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.Strip

/-! The finite triangle presentation of a narrow forward collar. -/

namespace Submission.Obl.Piccirillo__pantsOfLongitudeSplice

open Set Filter Submission.Lib.KirbyBands Submission.Lib.KirbySplice
open scoped Topology

def sweepAffine (v : Point) : (Point × ℚ) →ᵃ[ℚ] Point :=
  (LinearMap.fst ℚ Point ℚ + (LinearMap.snd ℚ Point ℚ).smulRight v).toAffineMap

theorem sweepAffine_apply (v : Point) (z : Point × ℚ) : sweepAffine v z = sweep v z := rfl

def lowerFace (e : Edge) : Fin 3 → Point × ℚ := ![(e.1,0),(e.2,0),(e.2,1)]
def upperFace (e : Edge) : Fin 3 → Point × ℚ := ![(e.1,0),(e.1,1),(e.2,1)]

theorem product_two_faces (e : Edge) :
    convexHull ℚ (range (lowerFace e)) ∪ convexHull ℚ (range (upperFace e)) =
      side e ×ˢ Icc (0 : ℚ) 1 := by
  apply Subset.antisymm
  · apply union_subset <;> apply convexHull_min _ ((convex_segment ..).prod (convex_Icc ..)) <;>
      rintro _ ⟨i,rfl⟩ <;> fin_cases i <;>
        simp [lowerFace, upperFace, side, left_mem_segment, right_mem_segment]
  · rintro ⟨x,h⟩ ⟨hx,hh⟩
    obtain ⟨t,ht,rfl⟩ := segment_eq_image (𝕜 := ℚ) e.1 e.2 ▸ (show x ∈ segment ℚ e.1 e.2 from hx)
    change h ∈ Icc (0 : ℚ) 1 at hh
    rcases le_total h t with hle|hle
    · apply Or.inl
      refine mem_convexHull_of_exists_fintype ![1-t,t-h,h] (lowerFace e) ?_ ?_ (mem_range_self ·) ?_
      · intro i; fin_cases i <;> dsimp <;> linarith [ht.2,hh.1]
      · simp [Fin.sum_univ_three]
      · rw [Fin.sum_univ_three]
        apply Prod.ext
        · change (1-t) • e.1 + (t-h) • e.2 + h • e.2 = (1-t) • e.1 + t • e.2
          module
        · change (1-t)*0 + (t-h)*0 + h*1 = h
          ring
    · apply Or.inr
      refine mem_convexHull_of_exists_fintype ![1-h,h-t,t] (upperFace e) ?_ ?_ (mem_range_self ·) ?_
      · intro i; fin_cases i <;> dsimp <;> linarith [ht.1,hh.2]
      · simp [Fin.sum_univ_three]
      · rw [Fin.sum_univ_three]
        apply Prod.ext
        · change (1-h) • e.1 + (h-t) • e.1 + t • e.2 = (1-t) • e.1 + t • e.2
          module
        · change (1-h)*0 + (h-t)*1 + t*1 = h
          ring

def productFaces (p : Loop) : List (Fin 3 → Point × ℚ) :=
  (edges p).flatMap fun e => [lowerFace e,upperFace e]

theorem productFaces_cover (p : Loop) :
    (⋃ T ∈ productFaces p, convexHull ℚ (range T)) = locus p ×ˢ Icc (0 : ℚ) 1 := by
  ext z
  constructor
  · intro h
    obtain ⟨T,hT,hz⟩ := mem_iUnion₂.mp h
    obtain ⟨e,he,ht⟩ := List.mem_flatMap.mp hT
    have H : z ∈ convexHull ℚ (range (lowerFace e)) ∪ convexHull ℚ (range (upperFace e)) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl
      · exact Or.inl hz
      · exact Or.inr hz
    rw [product_two_faces] at H
    exact ⟨⟨e,he,H.1⟩,H.2⟩
  · rintro ⟨⟨e,he,hx⟩,hs⟩
    have H : z ∈ side e ×ˢ Icc (0 : ℚ) 1 := ⟨hx,hs⟩
    rw [← product_two_faces] at H
    rcases H with h|h
    · exact mem_iUnion₂.mpr ⟨lowerFace e,List.mem_flatMap.mpr ⟨e,he,by simp⟩,h⟩
    · exact mem_iUnion₂.mpr ⟨upperFace e,List.mem_flatMap.mpr ⟨e,he,by simp⟩,h⟩

theorem simple_translate {p : Loop} (hp : Simple p) (w : Point) : Simple (p.map (· + w)) := by
  let shift := fun z : Point => z+w
  have es : edges (p.map shift) = (edges p).map (Prod.map shift shift) := by
    rw [edges,← List.map_rotate,List.zip_map]
    rfl
  refine ⟨by simpa using hp.1,?_⟩
  intro i j u v hu hv he
  have len : (edges (p.map shift)).length = (edges p).length := by simp [es]
  let I : Fin (edges p).length := i.cast len
  let J : Fin (edges p).length := j.cast len
  have get (m : Fin (edges (p.map shift)).length) :
      (edges (p.map shift))[m.val] = Prod.map shift shift ((edges p)[(m.cast len).val]) := by
    simp [es]
  change (1-u) • (edges (p.map shift))[i.val].1 + u • (edges (p.map shift))[i.val].2 =
    (1-v) • (edges (p.map shift))[j.val].1 + v • (edges (p.map shift))[j.val].2 at he
  rw [get i,get j] at he
  have H := hp.2 I J u v hu hv (by dsimp only [Prod.map,shift,I,J] at *; linear_combination (norm := module) he)
  have hval : I.val = J.val := congrArg Fin.val H.1
  exact ⟨Fin.ext hval,H.2⟩

theorem small_strip_avoids_triangles (p : Loop) (w : Point) (ts : List Triangle)
    (h : ∀ T ∈ ts, Disjoint (locus p) (convexHull ℚ (range T))) :
    ∀ᶠ ε : ℚ in 𝓝 0, 0 < ε → ∀ T ∈ ts, Disjoint (strip p (ε • w)) (convexHull ℚ (range T)) := by
  have clear : ∀ᶠ s : ℚ in 𝓝 0, ∀ T ∈ ts, ∀ e ∈ edges p, ∀ x ∈ side e, x+s • w ∉ convexHull ℚ (range T) := by
    apply ts.finite_toSet.eventually_all.mpr
    intro T hT
    apply (edges p).finite_toSet.eventually_all.mpr
    intro e he
    have hd := (h T hT).mono_left (show side e ⊆ locus p from fun x hx => ⟨e,he,hx⟩)
    simpa only [convexHull_pair] using small_shift_clear (A := {e.1,e.2}) (B := range T)
      (by simp) (finite_range _) (by simpa only [convexHull_pair] using hd) w
  obtain ⟨l,u,⟨hl,hu⟩,hbox⟩ := mem_nhds_iff_exists_Ioo_subset.mp clear
  filter_upwards [gt_mem_nhds hu] with ε hε hpos T hT
  apply disjoint_left.mpr
  rintro z ⟨⟨x,t⟩,⟨⟨e,he,hx⟩,ht⟩,rfl⟩ hz
  exact hbox ⟨hl.trans_le (mul_nonneg ht.1 hpos.le),(mul_le_of_le_one_left hpos.le ht.2).trans_lt hε⟩
    _ hT _ he x hx (by simpa only [sweep,smul_smul] using hz)

/-- Choose a single straight collar of the moving cuff. Its full image misses the
other two components and every triangle obstacle, and it meets the stationary strip
exactly along the attaching arc. -/
theorem straight_collar {r k p a b t : Loop} {v x y : Point}
    (valid : (Diagram.mk r p k).Valid)
    (inj : InjOn (sweep v) (locus k ×ˢ Icc (0 : ℚ) 1))
    (clear : strip k v ∩ arc x y t ⊆ {x,y})
    (rim : locus (circuit x y a b) = locus (k.map (· + v)))
    (old : locus (circuit x y a t) = locus p)
    (ts : List Triangle) (hT : ∀ T ∈ ts, Disjoint (locus p) (convexHull ℚ (range T))) :
    ∃ w : Point, Simple (p.map (· + w)) ∧
      InjOn (sweep w) (locus p ×ˢ Icc (0 : ℚ) 1) ∧
      Disjoint (strip p w) (locus r ∪ locus k) ∧
      strip p w ∩ strip k v = arc x y a ∧
      (∀ z ∈ locus p, ∀ h ∈ Ioc (0 : ℚ) 1, z+h • w ∉ strip k v) ∧
      ∀ T ∈ ts, Disjoint (strip p w) (convexHull ℚ (range T)) := by
  obtain ⟨seam,contact⟩ := strip_contact inj clear rim old
  obtain ⟨w,hw⟩ := exists_second_strip valid.2.2.2.1.symm contact
  have H := hw.and (small_strip_avoids_triangles p w ts hT)
  obtain ⟨l,u,⟨hl,hu⟩,hbox⟩ := mem_nhds_iff_exists_Ioo_subset.mp H
  obtain ⟨ε,hε,hu'⟩ := exists_between hu
  obtain ⟨h₁,h₂⟩ := hbox ⟨hl.trans hε,hu'⟩
  obtain ⟨hs,hr,hf⟩ := h₁ hε
  let W := ε • w
  have base (p : Loop) (v : Point) : locus p ⊆ strip p v := fun z hz =>
    ⟨(z,0),⟨hz,by simp⟩,by simp [sweep]⟩
  have cut : strip p W ∩ strip k v = strip k v ∩ locus p := by
    apply Subset.antisymm
    · rintro z ⟨⟨⟨f,s⟩,⟨hmem,hI⟩,rfl⟩,hk⟩
      refine ⟨hk,?_⟩
      change s ∈ Icc (0 : ℚ) 1 at hI
      rcases hI.1.eq_or_lt with hs0|hs'
      · subst s; simpa [sweep] using hmem
      · exact False.elim (hf f hmem s ⟨hs',hI.2⟩ hk)
    · intro z h
      exact ⟨base _ _ h.2,h.1⟩
  refine ⟨W,simple_translate valid.2.1 W,hs,disjoint_union_right.mpr ⟨hr,?_⟩,cut.trans seam,hf,h₂ hε⟩
  apply disjoint_left.mpr
  intro z hz hk
  have h : z ∈ strip p W ∩ strip k v := ⟨hz,base k v hk⟩
  exact disjoint_left.mp valid.2.2.2.2.2 (cut ▸ h : z ∈ strip k v ∩ locus p).2 hk

end Submission.Obl.Piccirillo__pantsOfLongitudeSplice
