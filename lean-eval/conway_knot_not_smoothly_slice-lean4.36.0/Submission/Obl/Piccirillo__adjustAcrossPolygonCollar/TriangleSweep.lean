import Submission.Obl.Piccirillo__adjustAcrossPolygonCollar.Panels

namespace Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

open Set AffineMap Submission.Lib.KirbyBands

private structure SplitFacts (a b c m : Plane) : Prop where
  left : tri a m c ⊆ tri a b c
  right : tri m b c ⊆ tri a b c
  not_left : b ∉ tri a m c
  not_right : a ∉ tri m b c
  mb_left : ∀ x ∈ side m b, x ∈ tri a m c → x = m
  am_right : ∀ x ∈ side a m, x ∈ tri m b c → x = m
  ac_right : ∀ x ∈ side a c, x ∈ tri m b c → x = c

private theorem endpoint {a b x : Plane} (L : Plane →ᵃ[ℚ] ℚ) (ha : L a = 0) (hb : 0 < L b)
    (hx : x ∈ side a b) (nonpos : L x ≤ 0) : x = a := by
  rw [side,segment_eq_image_lineMap] at hx
  obtain ⟨t,ht,rfl⟩ := hx
  rw [apply_lineMap,lineMap_apply_ring,ha,mul_zero,zero_add] at nonpos
  rw [show t = 0 from le_antisymm (not_lt.mp fun h => (mul_pos h hb).not_ge nonpos) ht.1,
    lineMap_apply_zero]

private theorem splitFacts {a b c m : Plane} (hi : FreeCorners a b c)
    (hm : m ∈ openSegment ℚ a b) : SplitFacts a b c m := by
  have cv := convex_convexHull ℚ ({a,b,c} : Set Plane)
  obtain ⟨va,vb,vc⟩ := vertices_mem a b c
  have vm := cv.segment_subset va vb (openSegment_subset_segment ℚ _ _ hm)
  rw [openSegment_eq_image_lineMap] at hm
  obtain ⟨t,ht,rfl⟩ := hm
  let m := lineMap a b t
  obtain ⟨L,ha,hb,hc⟩ := hi (-t) (1-t) 0
  have h₁ : L a < 0 := by linarith [ht.1]
  have h₂ : 0 < L b := by linarith [ht.2]
  have hz : L m = 0 := by dsimp [m]; rw [apply_lineMap,lineMap_apply_ring,ha,hb]; ring
  have hl : tri a m c ⊆ L ⁻¹' Iic 0 :=
    tri_subset ((convex_Iic _).affine_preimage L) h₁.le hz.le hc.le
  have hr : tri m b c ⊆ L ⁻¹' Ici 0 :=
    tri_subset ((convex_Ici _).affine_preimage L) hz.ge h₂.le hc.ge
  have neg {y z : Plane} (hy : L y = 0) (hx : z ∈ side a y) (h : z ∈ tri m b c) : z = y := by
    apply endpoint (-L) (by change -L y = 0; simp [hy]) (neg_pos.mpr h₁)
      (by simpa only [side,segment_symm ℚ a y] using hx)
    exact neg_nonpos.mpr (hr h)
  exact ⟨tri_subset cv va vm vc,tri_subset cv vm vb vc,fun h => h₂.not_ge (hl h),
    fun h => h₁.not_ge (hr h),fun _ hx h => endpoint L hz h₂ hx (hl h),
    fun _ hx h => neg hz hx h,fun _ hx h => neg hc hx h⟩

namespace Panel
variable {O : Set Point} (P : Panel O) {a b c m : Plane}

/-- For a cut on the old side, expand the first subsegment, then contract the second triangle. -/
private theorem base_cut (ha : a ∈ P.domain) (hb : b ∈ P.domain) (hc : c ∈ P.domain)
    (hi : FreeCorners a b c) (hm : m ∈ openSegment ℚ a b)
    (hl : P.Sweeps a m c) (hr : P.Sweeps c b m) : P.Sweeps a b c := by
  have F := splitFacts hi hm
  have mi := P.convex.segment_subset ha hb (openSegment_subset_segment ℚ _ _ hm)
  have J := hi.swap.cut (openSegment_symm ℚ a b ▸ hm)
  have D := tri_subset P.convex ha hb hc
  have mb := (convex_convexHull ℚ ({m,b,c} : Set Plane)).segment_subset
    (vertices_mem m b c).1 (vertices_mem m b c).2.1
  have ac := (convex_convexHull ℚ ({a,m,c} : Set Plane)).segment_subset
    (vertices_mem a m c).1 (vertices_mem a m c).2.2
  intro R arc att
  have firstArc : Arc (P.f m) (P.f a) (P.edge m b ∪ R) := by
    apply (P.arc mi hb J.ne.symm).join arc
    rintro x ⟨y,hy,rfl⟩ hr'
    have hy' := mb hy
    exact congrArg P.f ((att y (F.right hy') hr').resolve_left fun e => F.not_right (e ▸ hy'))
  have firstAtt : P.Attached (P.edge m b ∪ R) a m c := by
    intro x hx hr'
    rcases hr' with h|h
    · exact Or.inr (F.mb_left x ((P.edge_mem (D (F.left hx)) mi hb).mp h) hx)
    · exact Or.inl ((att x (F.left hx) h).resolve_right fun e => F.not_left (e ▸ hx))
  have secondArc : Arc (P.f b) (P.f c) (R ∪ P.edge a c) := by
    apply arc.join (P.arc ha hc hi.rot.rot.ne.symm)
    rintro x hr' ⟨y,hy,rfl⟩
    have hy' := ac hy
    exact congrArg P.f ((att y (F.left hy') hr').resolve_right fun e => F.not_left (e ▸ hy'))
  have perm : tri c b m = tri m b c := by
    apply congrArg (convexHull ℚ); ext x; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  have secondAtt : P.Attached (R ∪ P.edge a c) c b m := by
    intro x hx hr'
    rw [perm] at hx
    rcases hr' with h|h
    · exact Or.inr ((att x (F.right hx) h).resolve_left fun e => F.not_right (e ▸ hx))
    · exact Or.inl (F.ac_right x ((P.edge_mem (D (F.right hx)) ha hc).mp h) hx)
  have l := hl _ firstArc firstAtt
  have r := hr _ secondArc secondAtt
  rw [← P.edge_split hi.ne hm]
  calc
    _ = reach O ((P.edge m b ∪ R) ∪ P.edge a m) := by ac_rfl
    _ = _ := l
    _ = reach O ((R ∪ P.edge a c) ∪ P.edge c m ∪ P.edge m b) := by ac_rfl
    _ = _ := r.symm

/-- For a cut on the new path, the first expansion exposes the side of the next triangle. -/
private theorem side_cut (ha : a ∈ P.domain) (hb : b ∈ P.domain) (hc : c ∈ P.domain)
    (hi : FreeCorners a b c) (hm : m ∈ openSegment ℚ a b)
    (hl : P.Sweeps a c m) (hr : P.Sweeps m c b) : P.Sweeps a c b := by
  have F := splitFacts hi hm
  have mi := P.convex.segment_subset ha hb (openSegment_subset_segment ℚ _ _ hm)
  have I := hi.cut hm
  have D := tri_subset P.convex ha hb hc
  have am := (convex_convexHull ℚ ({a,m,c} : Set Plane)).segment_subset
    (vertices_mem a m c).1 (vertices_mem a m c).2.1
  have flip (u v w : Plane) : tri u v w = tri u w v := by rw [tri,pair_comm v w]
  intro R arc att
  have att' {x} (hx : x ∈ tri a b c) (h : P.f x ∈ R) : x = a ∨ x = c :=
    att x (flip a b c ▸ hx) h
  have firstAtt : P.Attached R a c m := fun x hx h =>
    att' (F.left (flip a c m ▸ hx)) h
  have nextArc : Arc (P.f c) (P.f m) (R ∪ P.edge a m) := by
    apply arc.join (P.arc ha mi I.ne)
    rintro x hr' ⟨y,hy,rfl⟩
    exact congrArg P.f ((att' (F.left (am hy)) hr').resolve_right fun e => I.outside (e ▸ hy))
  have nextAtt : P.Attached (R ∪ P.edge a m) m c b := by
    intro x hx hr'
    rw [flip m c b] at hx
    rcases hr' with h|h
    · exact Or.inr ((att' (F.right hx) h).resolve_left fun e => F.not_right (e ▸ hx))
    · exact Or.inl (F.am_right x ((P.edge_mem (D (F.right hx)) ha mi).mp h) hx)
  have l := hl R arc firstAtt
  have r := hr _ nextArc nextAtt
  rw [← P.edge_split hi.ne hm]
  exact l.trans (r.trans (by ac_rfl))

private def AllOrders (P : Panel O) (V : Set Plane) : Prop :=
  ∀ {a b c : Plane}, ({a,b,c} : Set Plane) = V → a ∈ P.domain → b ∈ P.domain →
    c ∈ P.domain → FreeCorners a b c → P.Sweeps a b c

private theorem cut_orders (hm : m ∈ openSegment ℚ a b)
    (hl : AllOrders P {a,m,c}) (hr : AllOrders P {m,b,c}) : AllOrders P {a,b,c} := by
  have dirs {x y z} (hm : m ∈ openSegment ℚ x y)
      (l : AllOrders P {x,m,z}) (r : AllOrders P {m,y,z}) (hx : x ∈ P.domain)
      (hy : y ∈ P.domain) (hz : z ∈ P.domain) (i : FreeCorners x y z) :
      P.Sweeps x y z ∧ P.Sweeps x z y := by
    have h := P.convex.segment_subset hx hy (openSegment_subset_segment ℚ _ _ hm)
    have il := i.cut hm
    have ir := (i.swap.cut (openSegment_symm ℚ x y ▸ hm)).swap
    constructor
    · apply P.base_cut hx hy hz i hm (l rfl hx h hz il)
      apply r _ hz hy h ir.rot.swap
      ext; simp only [mem_insert_iff,mem_singleton_iff]; tauto
    · apply P.side_cut hx hy hz i hm
      · apply l _ hx hz h il.swap.rot
        ext; simp only [mem_insert_iff,mem_singleton_iff]; tauto
      · apply r _ h hz hy ir.swap.rot
        ext; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  have D := dirs hm hl hr
  have E := dirs (openSegment_symm ℚ a b ▸ hm)
    (show AllOrders P {b,m,c} by rw [insert_comm b m]; exact hr)
    (show AllOrders P {m,a,c} by rw [insert_comm m a]; exact hl)
  intro x y z eq hx hy hz hi
  have mem (t : Plane) (h : t ∈ ({x,y,z} : Set Plane)) : t = a ∨ t = b ∨ t = c := by
    change t ∈ ({a,b,c} : Set Plane); rwa [← eq]
  have x' := mem x (by simp)
  have y' := mem y (by simp)
  have z' := mem z (by simp)
  have neq := hi.ne
  have neq' := hi.rot.ne
  have neq'' := hi.rot.rot.ne
  rcases x' with rfl|rfl|rfl <;> rcases y' with rfl|rfl|rfl <;> rcases z' with rfl|rfl|rfl
  all_goals first
    | contradiction
    | exact (D hx hy hz hi).1
    | exact (E hx hy hz hi).1
    | exact (D hx hz hy hi.swap.rot).2
    | exact (E hx hz hy hi.swap.rot).2
    | exact ((D hy hz hx hi.rot).2).swap
    | exact ((E hy hz hx hi.rot).2).swap

theorem sweep (ha : a ∈ P.domain) (hb : b ∈ P.domain) (hc : c ∈ P.domain)
    (hi : FreeCorners a b c) : P.Sweeps a b c := by
  apply P.pieces.triangle_induction P.convex (AllOrders P) _ (fun _ _ _ _ => P.cut_orders)
    a ha b hb c hc rfl ha hb hc hi
  intro u v w _ A e x y z eq hx hy hz i
  exact P.sweep_affine hx hy hz i A (by simpa only [tri,eq] using e)

end Panel
end Submission.Obl.Piccirillo__adjustAcrossPolygonCollar
