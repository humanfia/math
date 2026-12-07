-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/TriangleSegments.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/TriangleSegments.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/TriangleSegments.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.TriangleWeights

/-! The segment cut out by two physical triangles and its incidence with every subface. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function LeanEval.KnotTheory

noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]

theorem finite_hull_weights (p : A → R3) (z : R3) : z ∈ convexHull ℝ (range p) ↔
    ∃ w : A → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = z := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s,w,positive,mass,position⟩
    let u := (s : Set A).indicator w
    have su : ∑ i, u i = 1 := by rwa [Finset.sum_indicator_subset _ s.subset_univ]
    refine ⟨u,fun i => ?_,su,?_⟩
    · by_cases hi : i ∈ s <;> simp [u,hi,positive]
    · rw [Finset.affineCombination_indicator_subset _ _ s.subset_univ] at position
      exact (Finset.affineCombination_eq_linear_combination _ p u su).symm.trans position
  · rintro ⟨w,positive,mass,position⟩
    exact ⟨Finset.univ,w,fun i _ => positive i,mass,
      (Finset.affineCombination_eq_linear_combination _ p w mass).trans position⟩

/-- A face of a simplex contains exactly the combinations supported on its vertices. -/
theorem subface_iff (p : A → R3) (ind : AffineIndependent ℝ p) (w : A → ℝ)
    (pos : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (s : Finset A) :
    ∑ i, w i • p i ∈ convexHull ℝ (p '' (s : Set A)) ↔ ∀ i ∉ s, w i = 0 := by
  classical
  constructor
  · intro h i hi
    have span := convexHull_subset_affineSpan _ h
    rw [← Finset.affineCombination_eq_linear_combination _ p w mass] at span
    exact ind.eq_zero_of_affineCombination_mem_affineSpan mass span (Finset.mem_univ i) hi
  · intro off
    have mass' : ∑ i ∈ s, w i = 1 :=
      (Finset.sum_subset s.subset_univ (fun i _ hi => off i hi)).trans mass
    have eval : ∑ i ∈ s, w i • p i = ∑ i, w i • p i :=
      Finset.sum_subset s.subset_univ (fun i _ hi => by rw [off i hi,zero_smul])
    rw [← eval]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => pos i) mass'
      (fun i hi => subset_convexHull ℝ _ ⟨i,hi,rfl⟩)

theorem physical_meeting (p : A → R3) (q : B → R3) :
    positionRow Sum.inl p '' meetingWeights p q = convexHull ℝ (range p) ∩ convexHull ℝ (range q) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨sa,sb,he,hpos⟩ := meeting_iff.mp hw
    exact ⟨(finite_hull_weights _ _).mpr ⟨_,fun i => hpos (.inl i),sa,(positionRow_apply _ _ _).symm⟩,
      (finite_hull_weights _ _).mpr ⟨_,fun j => hpos (.inr j),sb,(positionRow_apply _ _ _).symm.trans he.symm⟩⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨u,hu,su,eu⟩ := (finite_hull_weights _ _).mp ha
    obtain ⟨v,hv,sv,ev⟩ := (finite_hull_weights _ _).mp hb
    refine ⟨Sum.elim u v,meeting_iff.mpr ⟨su,sv,?_,?_⟩,?_⟩
    · simpa only [positionRow_apply,Sum.elim_inl,Sum.elim_inr] using eu.trans ev.symm
    · rintro (i|j)
      exacts [hu i,hv j]
    · simpa only [positionRow_apply,Sum.elim_inl] using eu

private theorem weights_unique (p : A → R3) (ind : AffineIndependent ℝ p) {u v : A → ℝ}
    (su : ∑ i, u i = 1) (sv : ∑ i, v i = 1) (e : ∑ i, u i • p i = ∑ i, v i • p i) : u = v := by
  apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ p).mp ind _ _ su sv
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ su,
    Finset.affineCombination_eq_linear_combination _ _ _ sv]

theorem meeting_injective {p : A → R3} {q : B → R3}
    (ip : AffineIndependent ℝ p) (iq : AffineIndependent ℝ q) :
    InjOn (positionRow Sum.inl p) (meetingWeights p q) := by
  intro w hw v hv e
  obtain ⟨sw,tw,ew,_⟩ := meeting_iff.mp hw
  obtain ⟨sv,tv,ev,_⟩ := meeting_iff.mp hv
  have el := weights_unique p ip sw sv (by simpa only [← positionRow_apply] using e)
  have er := weights_unique q iq tw tv (by simpa only [← positionRow_apply] using ew.symm.trans (e.trans ev))
  funext k
  cases k with
  | inl i => exact congrFun el i
  | inr j => exact congrFun er j

/-- Every labelled family of up to four vertices from a pair of faces is independent. -/
def GeneralPosition (p : A → R3) (q : B → R3) : Prop :=
  ∀ s : Finset (A ⊕ B), s.card ≤ 4 → AffineIndependent ℝ (fun k : s => Sum.elim p q k.val)

theorem independent_sheets {p : A → R3} {q : B → R3} (gen : GeneralPosition p q)
    (ca : Fintype.card A = 3) (cb : Fintype.card B = 3) :
    AffineIndependent ℝ p ∧ AffineIndependent ℝ q := by
  classical
  let L := Finset.univ.map (Embedding.inl : A ↪ A ⊕ B)
  let R := Finset.univ.map (Embedding.inr : B ↪ A ⊕ B)
  let il : A ↪ L := ⟨fun i => ⟨.inl i,Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩,
    fun i j h => Sum.inl.inj (congrArg Subtype.val h)⟩
  let ir : B ↪ R := ⟨fun j => ⟨.inr j,Finset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩⟩,
    fun i j h => Sum.inr.inj (congrArg Subtype.val h)⟩
  exact ⟨(gen L (by simp [L,ca])).comp_embedding il,(gen R (by simp [R,cb])).comp_embedding ir⟩

/-- Test both physical subfaces at the same point. -/
def OnSubfaces (p : A → R3) (q : B → R3) (z : R3) (l : Finset A) (r : Finset B) : Prop :=
  z ∈ convexHull ℝ (p '' (l : Set A)) ∧ z ∈ convexHull ℝ (q '' (r : Set B))

theorem onSubfaces_iff {p : A → R3} {q : B → R3} (ip : AffineIndependent ℝ p)
    (iq : AffineIndependent ℝ q) {w : (A ⊕ B) → ℝ} (hw : w ∈ meetingWeights p q)
    (l : Finset A) (r : Finset B) :
    OnSubfaces p q (positionRow Sum.inl p w) l r ↔
      (∀ i ∉ l, w (.inl i) = 0) ∧ (∀ j ∉ r, w (.inr j) = 0) := by
  obtain ⟨sa,sb,e,hw⟩ := meeting_iff.mp hw
  unfold OnSubfaces
  apply and_congr
  · rw [positionRow_apply]
    exact subface_iff _ ip _ (fun i => hw _) sa _
  · rw [e,positionRow_apply]
    exact subface_iff _ iq _ (fun i => hw _) sb _

/-- At an endpoint labelled by `i`, every subface through the point contains
all vertices except possibly `i`. -/
def EdgeContact (p : A → R3) (q : B → R3) (z : R3) (i : A ⊕ B) : Prop :=
  ∀ l r, OnSubfaces p q z l r ↔ (∀ a ∉ l, Sum.inl a = i) ∧ (∀ b ∉ r, Sum.inr b = i)

private theorem edgeContact_of_zero {p : A → R3} {q : B → R3} (ip : AffineIndependent ℝ p)
    (iq : AffineIndependent ℝ q) {w : (A ⊕ B) → ℝ} (hw : w ∈ meetingWeights p q)
    {i : A ⊕ B} (zero : ∀ k, w k = 0 ↔ k = i) :
    EdgeContact p q (positionRow Sum.inl p w) i := by
  intro l r
  simp only [onSubfaces_iff ip iq hw,zero]

/-- The physical intersection is a nondegenerate closed segment. Each endpoint
lies on exactly one edge of one of the triangles and in the relative interior
of the other triangle. The open segment misses every proper subface. -/
theorem transverse_triangle_chord {p : A → R3} {q : B → R3}
    (ca : Fintype.card A = 3) (cb : Fintype.card B = 3) (gen : GeneralPosition p q)
    (meets : (convexHull ℝ (range p) ∩ convexHull ℝ (range q)).Nonempty) :
    ∃ (u v : R3) (i j : A ⊕ B), u ≠ v ∧ i ≠ j ∧
      convexHull ℝ (range p) ∩ convexHull ℝ (range q) = segment ℝ u v ∧
      EdgeContact p q u i ∧ EdgeContact p q v j ∧
      ∀ z ∈ openSegment ℝ u v, ∀ l r, OnSubfaces p q z l r ↔ l = Finset.univ ∧ r = Finset.univ := by
  classical
  let F : ((A ⊕ B) → ℝ) →ₗ[ℝ] R3 := positionRow Sum.inl p
  obtain ⟨ip,iq⟩ := independent_sheets gen ca cb
  have physical := physical_meeting p q
  change F '' meetingWeights p q = _ at physical
  rw [← physical] at meets
  obtain ⟨x,y,i,j,ne,ij,seg,zx,zy,pos⟩ := meeting_segment ca cb gen (image_nonempty.mp meets)
  have hx : x ∈ meetingWeights p q := seg ▸ left_mem_segment ℝ x y
  have hy : y ∈ meetingWeights p q := seg ▸ right_mem_segment ℝ x y
  refine ⟨F x,F y,i,j,fun eq => ne (meeting_injective ip iq hx hy eq),ij,?_,
    edgeContact_of_zero ip iq hx zx,edgeContact_of_zero ip iq hy zy,?_⟩
  · rw [← physical,seg]
    exact image_segment ℝ F.toAffineMap x y
  · intro z hz l r
    obtain ⟨w,hw,rfl⟩ := (image_openSegment ℝ F.toAffineMap x y).symm ▸ hz
    have belongs : w ∈ meetingWeights p q := seg ▸ openSegment_subset_segment _ _ _ hw
    change OnSubfaces p q (positionRow Sum.inl p w) l r ↔ _
    rw [onSubfaces_iff ip iq belongs]
    constructor
    · rintro ⟨hl,hr⟩
      exact ⟨Finset.eq_univ_of_forall (fun k => by
        by_contra hk
        exact (pos w hw (.inl k)).ne' (hl k hk)),
        Finset.eq_univ_of_forall (fun k => by
          by_contra hk
          exact (pos w hw (.inr k)).ne' (hr k hk))⟩
    · rintro ⟨rfl,rfl⟩
      simp

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets
