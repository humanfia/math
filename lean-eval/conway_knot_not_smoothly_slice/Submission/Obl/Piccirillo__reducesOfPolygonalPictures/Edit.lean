import Submission.Lib.KirbyBands

namespace Submission.Obl.Piccirillo__reducesOfPolygonalPictures

open Set AffineMap Function
open Submission.Lib.KirbyBands

abbrev Height := Point →ᵃ[ℚ] ℝ

def half (e : Edge) : Set Point := lineMap e.1 e.2 '' Ico (0:ℚ) 1

theorem simple_edges {p : Loop} : Simple p ↔
    3 ≤ p.length ∧ (∀ e ∈ edges p, e.1 ≠ e.2) ∧
      (edges p).Pairwise (fun e f => Disjoint (half e) (half f)) := by
  constructor
  · rintro ⟨hlen, hp⟩
    refine ⟨hlen, ?_, List.pairwise_iff_get.mpr ?_⟩
    · intro e he h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      let k : Fin (edges p).length := ⟨i,hi⟩
      have eq : lineMap (k := ℚ) (edges p)[k].1 (edges p)[k].2 0 =
          lineMap (k := ℚ) (edges p)[k].1 (edges p)[k].2 (1/2) := by
        change (lineMap (k := ℚ) (edges p)[i].1 (edges p)[i].2) 0 =
          (lineMap (k := ℚ) (edges p)[i].1 (edges p)[i].2) (1/2)
        rw [h]; simp
      have := (hp k k 0 (1/2) (by constructor <;> norm_num) (by constructor <;> norm_num)
        (by simpa only [lineMap_apply_module] using eq)).2
      norm_num at this
    · intro i j hij
      apply Set.disjoint_left.mpr
      rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
      exact hij.ne (hp i j u v hu hv (by simpa [lineMap_apply_module] using he.symm)).1
  · rintro ⟨hlen, reg, pairs⟩
    refine ⟨hlen, ?_⟩
    intro i j u v hu hv he
    have h : lineMap (edges p)[i].1 (edges p)[i].2 u =
        lineMap (edges p)[j].1 (edges p)[j].2 v := by simpa only [lineMap_apply_module] using he
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (Set.disjoint_left.mp (List.pairwise_iff_get.mp pairs i j hlt)
        ⟨u,hu,rfl⟩ ⟨v,hv,h.symm⟩).elim
    · exact ⟨rfl, lineMap_injective ℚ (reg _ (List.getElem_mem ..)) h⟩
    · exact (Set.disjoint_left.mp (List.pairwise_iff_get.mp pairs j i hgt)
        ⟨v,hv,rfl⟩ ⟨u,hu,h⟩).elim

theorem carrier_perm {l m : List Edge} (h : l.Perm m) : carrier l = carrier m := by
  ext; simp only [carrier, mem_ofPred_eq, h.mem_iff]

theorem carrier_cons (e : Edge) (l : List Edge) :
    carrier (e::l) = segment ℚ e.1 e.2 ∪ carrier l := by
  ext; simp [carrier, or_and_right, exists_or]

theorem height_lineMap (L : Height) (a b : Point) (u : ℚ) :
    L (lineMap a b u) = (1-(u:ℝ))*L a + u*L b := by
  rw [L.apply_lineMap, lineMap_apply_module]
  simp [Rat.smul_def]

theorem height_half {a b : Point} {L : Height} (h : L a < L b) {x : Point}
    (hx : x ∈ half (a,b)) : L a ≤ L x ∧ L x < L b := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [height_lineMap]
  have h₁ : (0:ℝ) ≤ u := by exact_mod_cast hu.1
  have h₂ : (u:ℝ) < 1 := by exact_mod_cast hu.2
  constructor
  · nlinarith only [mul_nonneg h₁ (sub_nonneg.mpr h.le)]
  · nlinarith only [mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h)]

theorem split_collinear {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup E] [Module K E] {a b w : E} {L : E → ℝ}
    (h₁ : L a < L w) (h₂ : L w < L b) (inc : StrictMono (fun t : K => L (lineMap a b t)))
    (col : Collinear K ({a,b,w} : Set E)) :
    segment K a b = segment K a w ∪ segment K w b := by
  have hab : a ≠ b := ne_of_apply_ne L (h₁.trans h₂).ne
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (col.mem_affineSpan_of_mem_of_ne (by simp : a ∈ ({a,b,w}: Set E))
      (by simp : b ∈ ({a,b,w}: Set E)) (by simp : w ∈ ({a,b,w}: Set E)) hab)
  have h₀ : 0 ≤ r := inc.le_iff_le.mp (by simpa [hr] using h₁.le)
  have h₃ : r ≤ 1 := inc.le_iff_le.mp (by simpa [hr] using h₂.le)
  let F := lineMap (k := K) a b
  have he : segment K 0 1 = segment K 0 r ∪ segment K r 1 := by
    simp [segment_eq_Icc, h₀, h₃, zero_le_one]
  have := congrArg (fun s : Set K => F '' s) he
  simpa [F, image_union, image_segment, hr] using this

theorem mono_height {a b : Point} {L : Height} (h : L a < L b) :
    StrictMono (fun t : ℚ => L (lineMap a b t)) := by
  intro s t hst
  dsimp only
  rw [height_lineMap,height_lineMap]
  have h' : (s:ℝ) < t := by exact_mod_cast hst
  nlinarith only [mul_pos (sub_pos.mpr h') (sub_pos.mpr h)]

/-- Split one directed edge. Along each stationary edge the disk can meet only its
initial point when that point is the terminal vertex of the split edge, or its
terminal point when that point is the initial vertex of the split edge. -/
theorem insert_triangle {p m : Loop} {a b w : Point} {rest : List Edge} {A : Set Point}
    (hp : Simple p) (hm : 3 ≤ m.length)
    (ep : (edges p).Perm ((a,b)::rest)) (em : (edges m).Perm ((a,w)::(w,b)::rest))
    (L : Height) (h₁ : L a < L w) (h₂ : L w < L b)
    (clear : ∀ e ∈ rest, ∀ u ∈ Icc (0:ℚ) 1,
      lineMap e.1 e.2 u ∈ convexHull ℚ ({a,b,w} : Set Point) →
      (u = 0 ∧ e.1 = b) ∨ (u = 1 ∧ e.2 = a))
    (avoids : Disjoint (convexHull ℚ ({a,b,w} : Set Point)) A) :
    IsotopyStep p m A ∧ Simple m ∧
      locus m ⊆ carrier rest ∪ convexHull ℚ ({a,b,w} : Set Point) := by
  let D := convexHull ℚ ({a,b,w} : Set Point)
  have ha : a ∈ D := subset_convexHull ℚ _ (by simp)
  have hb : b ∈ D := subset_convexHull ℚ _ (by simp)
  have hw : w ∈ D := subset_convexHull ℚ _ (by simp)
  have saw : segment ℚ a w ⊆ D := (convex_convexHull ..).segment_subset ha hw
  have swb : segment ℚ w b ⊆ D := (convex_convexHull ..).segment_subset hw hb
  have hloc : locus p = carrier rest ∪ segment ℚ a b := by
    rw [locus, carrier_perm ep, carrier_cons, union_comm]
  have hmid : locus m = carrier rest ∪ segment ℚ a w ∪ segment ℚ w b := by
    rw [locus, carrier_perm em, carrier_cons, carrier_cons]
    ext; simp only [mem_union]; tauto
  have half_sub (e : Edge) : half e ⊆ segment ℚ e.1 e.2 := by
    rw [segment_eq_image_lineMap]; exact image_mono Ico_subset_Icc_self
  have hu (e : Edge) (he : e ∈ rest) {x : Point} (hx : x ∈ D) (hxe : x ∈ half e) : x = b := by
    obtain ⟨u,hu,rfl⟩ := hxe
    rcases clear e he u ⟨hu.1,hu.2.le⟩ hx with ⟨rfl,h⟩ | ⟨h,_⟩
    · simpa using h
    · exact (hu.2.ne h).elim
  refine ⟨?_, simple_edges.mpr ⟨hm, ?_, ?_⟩, ?_⟩
  · by_cases hi : AffineIndependent ℚ ![a,b,w]
    · refine Or.inr (Or.inl ⟨a,b,w,rest,hi,avoids,?_,hloc,hmid⟩)
      rintro x ⟨⟨e,he,hx⟩,hD⟩
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨u,ht,rfl⟩ := hx
      rcases clear e he u ht hD with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp [h]
    · exact Or.inl (by rw [hloc,hmid,split_collinear h₁ h₂ (mono_height (h₁.trans h₂))
        (collinear_iff_not_affineIndependent_set.mpr hi),union_assoc])
  · intro e he
    rcases List.mem_cons.mp (em.mem_iff.mp he) with rfl | he
    · exact ne_of_apply_ne L h₁.ne
    rcases List.mem_cons.mp he with rfl | he
    · exact ne_of_apply_ne L h₂.ne
    · exact (simple_edges.mp hp).2.1 e (ep.mem_iff.mpr (List.mem_cons_of_mem _ he))
  · apply em.symm.pairwise _ (fun h => h.symm)
    have hrest := (List.pairwise_cons.mp (ep.pairwise (simple_edges.mp hp).2.2
      (fun h => h.symm))).2
    apply List.pairwise_cons.mpr
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hrest⟩⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact Set.disjoint_left.mpr fun x hx hy =>
          (height_half h₁ hx).2.not_ge (height_half h₂ hy).1
      · refine Set.disjoint_left.mpr fun x hx hy => ?_
        have eq := hu e he (saw (half_sub _ hx)) hy
        exact (height_half h₁ hx).2.not_ge (eq ▸ h₂.le)
    · intro e he
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      exact (height_half h₂ hx).2.ne (congrArg L (hu e he (swb (half_sub _ hx)) hy))
  · rw [hmid]
    exact union_subset (union_subset subset_union_left (saw.trans subset_union_right))
      (swb.trans subset_union_right)

end Submission.Obl.Piccirillo__reducesOfPolygonalPictures
