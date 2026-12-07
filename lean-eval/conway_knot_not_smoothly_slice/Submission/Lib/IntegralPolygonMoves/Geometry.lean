import Submission.Lib.KirbyEarChecks

/-! A triangle disjoint from the rest except for its prescribed ends allows the
same separation certificate to prove the edit and simplicity in both directions. -/

namespace Submission.Lib.IntegralPolygonMoves

open Set Submission.Lib.KirbyBands Submission.Lib.KirbyMovieChecks

private abbrev Apart (e f : Edge) := Disjoint (Cell.halfEdge e).points (Cell.halfEdge f).points

private theorem half_param {e : Edge} {x : Point} (hx : x ∈ (Cell.halfEdge e).points) :
    ∃ t ∈ Ico (0 : ℚ) 1, (1-t) • e.1 + t • e.2 = x := by
  obtain ⟨w,hw,hs,he⟩ := hx
  have h₀ : 0 < w 0 := hw 0
  have h₁ : 0 ≤ w 1 := hw 1
  rw [Fin.sum_univ_two] at hs
  exact ⟨w 1, ⟨h₁, by linarith⟩, by
    simpa [Cell.halfEdge, Fin.sum_univ_two, show 1-w 1 = w 0 by linarith] using he⟩

private theorem edges_apart {p : Loop} (h : Simple p) : (edges p).Pairwise Apart := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨s,hs,es⟩ := half_param hx
  obtain ⟨t,ht,et⟩ := half_param hy
  have eq := (h.2 ⟨i,hi⟩ ⟨j,hj⟩ s t hs ht (es.trans et.symm)).1
  exact hij.ne (congrArg Fin.val eq)

private theorem carrier_perm {p q : List Edge} (h : p.Perm q) : carrier p = carrier q := by
  ext x
  simp [carrier,h.mem_iff]

private theorem carrier_cons (e : Edge) (r : List Edge) :
    carrier (e::r) = segment ℚ e.1 e.2 ∪ carrier r := by
  ext x
  simp [carrier,or_and_right,exists_or]

private theorem level_half {L : Point →ₗ[ℚ] ℚ} {a b x : Point} (h : L a < L b)
    (hx : x ∈ (Cell.halfEdge (a,b)).points) : x ∈ segment ℚ a b ∧ L a ≤ L x ∧ L x < L b := by
  obtain ⟨t, ht, rfl⟩ := half_param hx
  constructor
  · rw [segment_eq_image]
    exact ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    constructor
    · nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr h.le)]
    · nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr h)]

private theorem segment_split {a b c : Point} (L : Point →ₗ[ℚ] ℚ) (h₁ : L a < L c)
    (h₂ : L c < L b) (hc : Collinear ℚ ({a,b,c} : Set Point)) :
    segment ℚ a c ∪ segment ℚ c b = segment ℚ a b := by
  have hab : a ≠ b := ne_of_apply_ne L (h₁.trans h₂).ne
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (hc.mem_affineSpan_of_mem_of_ne (by simp : a ∈ ({a,b,c} : Set Point))
      (by simp : b ∈ ({a,b,c} : Set Point)) (by simp : c ∈ ({a,b,c} : Set Point)) hab)
  have he := congrArg L ht
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul] at he
  have h0 : 0 ≤ t := by by_contra! h; nlinarith only [he,h₁,mul_neg_of_neg_of_pos h (sub_pos.mpr (h₁.trans h₂))]
  have h1 : t ≤ 1 := by by_contra! h; nlinarith only [he,h₂,mul_pos (sub_pos.mpr h) (sub_pos.mpr (h₁.trans h₂))]
  let f := AffineMap.lineMap (k := ℚ) a b
  have eq := congrArg (fun s : Set ℚ => f '' s) (Icc_union_Icc_eq_Icc h0 h1)
  rw [← segment_eq_Icc h0, ← segment_eq_Icc h1, ← segment_eq_Icc (zero_le_one' ℚ),
    image_union,image_segment,image_segment,image_segment] at eq
  simpa only [f,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one,ht] using eq

/-- For directed edges of the complementary arc, the only allowed contacts are
its start at `b` and its end at `a`. -/
def EndContacts (a b c : Point) (e : Edge) : Prop :=
  ∀ t ∈ Icc (0 : ℚ) 1, (1-t) • e.1 + t • e.2 ∈ convexHull ℚ ({a,b,c} : Set Point) →
    (t = 0 ∧ e.1 = b) ∨ (t = 1 ∧ e.2 = a)

/-- A common plane certificate on the untouched edges suffices for both
orientations of an ear move. -/
theorem triangle_move {p q : Loop} {a b c : Point} {rest : List Edge}
    (hp : (edges p).Perm ((a,b)::rest)) (hq : (edges q).Perm ((a,c)::(c,b)::rest))
    (lp : 3 ≤ p.length) (lq : 3 ≤ q.length)
    (ep : ∀ e ∈ edges p, e.1 ≠ e.2) (eq : ∀ e ∈ edges q, e.1 ≠ e.2)
    (L : Point →ₗ[ℚ] ℚ) (h₁ : L a < L c) (h₂ : L c < L b)
    (clear : ∀ e ∈ rest, EndContacts a b c e) :
    IsotopyStep p q ∅ ∧ (Simple p ↔ Simple q) := by
  let D := convexHull ℚ ({a,b,c} : Set Point)
  have ha : a ∈ D := subset_convexHull ℚ _ (by simp)
  have hb : b ∈ D := subset_convexHull ℚ _ (by simp)
  have hc : c ∈ D := subset_convexHull ℚ _ (by simp)
  have locp : locus p = carrier rest ∪ segment ℚ a b :=
    (carrier_perm hp).trans ((carrier_cons _ _).trans (union_comm ..))
  have locq : locus q = carrier rest ∪ segment ℚ a c ∪ segment ℚ c b := by
    delta locus
    rw [carrier_perm hq,carrier_cons,carrier_cons]
    ac_rfl
  have edgeClear (u v : Point) (hu : u ∈ D) (hv : v ∈ D) (lt : L u < L v)
      (bound : L v ≤ L b) (e : Edge) (he : e ∈ rest) : Apart (u,v) e := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hs,_,hlt⟩ := level_half lt hx
    obtain ⟨t,ht,hy⟩ := half_param hy
    have hD := (convex_convexHull ℚ _).segment_subset hu hv hs
    rcases clear e he t ⟨ht.1,ht.2.le⟩ (hy ▸ hD) with ⟨h,heq⟩ | ⟨h,_⟩
    · have hx' : x = b := by simpa [h,heq] using hy.symm
      exact (hlt.trans_le bound).ne (congrArg L hx')
    · exact ht.2.ne h
  have ac_cb : Apart (a,c) (c,b) := disjoint_left.mpr (fun x hx hy =>
    (level_half h₁ hx).2.2.not_ge (level_half h₂ hy).2.1)
  have restp : ((a,b)::rest).Pairwise Apart ↔ rest.Pairwise Apart := by
    exact ⟨fun h => (List.pairwise_cons.mp h).2, fun h => List.pairwise_cons.mpr
      ⟨edgeClear a b ha hb (h₁.trans h₂) le_rfl,h⟩⟩
  have restq : ((a,c)::(c,b)::rest).Pairwise Apart ↔ rest.Pairwise Apart := by
    refine ⟨fun h => (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).2,fun h => ?_⟩
    rw [List.pairwise_cons,List.pairwise_cons]
    refine ⟨?_,edgeClear c b hc hb h₂ le_rfl,h⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ac_cb
    · exact edgeClear a c ha hc h₁ h₂.le e he
  constructor
  · by_cases hi : AffineIndependent ℚ ![a,b,c]
    · refine Or.inr (Or.inl ⟨a,b,c,rest,hi,disjoint_empty _,?_,locp,locq⟩)
      rintro x ⟨⟨e,he,hx⟩,hD⟩
      rw [segment_eq_image] at hx
      obtain ⟨t,ht,hx⟩ := hx
      change (1-t) • e.1 + t • e.2 = x at hx
      rcases clear e he t ht (hx ▸ hD) with ⟨rfl,hm⟩ | ⟨rfl,hm⟩ <;> simp [← hx,hm]
    · exact Or.inl (by rw [locp,locq,union_assoc,segment_split L h₁ h₂
        (collinear_iff_not_affineIndependent_set.mpr hi)])
  · constructor
    · intro hs
      apply simple_from_pairs lq eq
      exact hq.symm.pairwise (restq.mpr (restp.mp (hp.pairwise (edges_apart hs) (fun h => h.symm)))) (fun h => h.symm)
    · intro hs
      apply simple_from_pairs lp ep
      exact hp.symm.pairwise (restp.mpr (restq.mp (hq.pairwise (edges_apart hs) (fun h => h.symm)))) (fun h => h.symm)

private theorem noncollapsed {p : Loop} (hs : Simple p) (e : Edge) (he : e ∈ edges p) : e.1 ≠ e.2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
  intro h
  let ix : Fin (edges p).length := ⟨i,hi⟩
  have eq : (1-(0:ℚ)) • (edges p)[ix].1 + (0:ℚ) • (edges p)[ix].2 =
      (1-(1/2:ℚ)) • (edges p)[ix].1 + (1/2:ℚ) • (edges p)[ix].2 := by
    change (1-(0:ℚ)) • (edges p)[i].1 + (0:ℚ) • (edges p)[i].2 =
      (1-(1/2:ℚ)) • (edges p)[i].1 + (1/2:ℚ) • (edges p)[i].2
    rw [h, ← add_smul, ← add_smul]
    ring_nf
  have ht := (hs.2 ix ix 0 (1/2) (by constructor <;> norm_num) (by constructor <;> norm_num) eq).2
  norm_num at ht

theorem rotate_step (p : Loop) (k : ℕ) (hs : Simple p) :
    IsotopyStep p (p.rotate k) ∅ ∧ Simple (p.rotate k) := by
  have he : edges (p.rotate k) = (edges p).rotate k := by
    change List.zipWith Prod.mk (p.rotate k) ((p.rotate k).rotate 1) =
      (List.zipWith Prod.mk p (p.rotate 1)).rotate k
    rw [List.zipWith_rotate_distrib Prod.mk p (p.rotate 1) k (by simp),
      List.rotate_rotate, List.rotate_rotate, Nat.add_comm k 1]
  have hp : (edges (p.rotate k)).Perm (edges p) := he ▸ List.rotate_perm _ _
  exact ⟨Or.inl (carrier_perm hp.symm),simple_from_pairs (by simpa using hs.1)
    (fun e he => noncollapsed hs e (hp.mem_iff.mp he))
    (hp.symm.pairwise (edges_apart hs) (fun h => h.symm))⟩

end Submission.Lib.IntegralPolygonMoves
