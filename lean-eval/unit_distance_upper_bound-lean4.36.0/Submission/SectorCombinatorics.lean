import Submission.SectorDrawing

namespace Submission.SectorCombinatorics

open scoped Classical Finset
open Submission.CircleArcs Submission.SectorGeometry

set_option maxHeartbeats 800000

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def StraddlesCut (c : Plane) (t : ℝ) (ab : Plane × Plane) : Prop :=
  angleFrom c ab.1 < t ∧ t < angleFrom c ab.2

/-- The consecutive arcs at `c` which cross one of the three boundaries
between the four fixed quarter-circle sectors. -/
noncomputable def exceptionalCenterArcs
    (P : Finset Plane) (c : Plane) : Finset (Plane × Plane) :=
  (centerArcs P c).filter fun ab =>
    StraddlesCut c (-(Real.pi / 2)) ab ∨
      StraddlesCut c 0 ab ∨
      StraddlesCut c (Real.pi / 2) ab

/-- A sorted neighbor list has at most one consecutive pair across each
fixed cut, hence at most three exceptional pairs in total. -/
lemma card_exceptionalCenterArcs_le
    (P : Finset Plane) (c : Plane) :
    #(exceptionalCenterArcs P c) ≤ 3 := by
  classical
  let A := (centerArcs P c).filter fun ab =>
    StraddlesCut c (-(Real.pi / 2)) ab
  let B := (centerArcs P c).filter fun ab =>
    StraddlesCut c 0 ab
  let C := (centerArcs P c).filter fun ab =>
    StraddlesCut c (Real.pi / 2) ab
  have hA : #A ≤ 1 := by
    have h := card_filter_adjacentPairs_straddles_le_one
      (angleFrom c) (orderedNeighbors_pairwise P c)
        (-(Real.pi / 2))
    rw [Finset.card_le_one] at h ⊢
    intro a ha b hb
    have ha' := Finset.mem_filter.1 ha
    have hb' := Finset.mem_filter.1 hb
    exact h a (Finset.mem_filter.2 ha') b (Finset.mem_filter.2 hb')
  have hB : #B ≤ 1 := by
    have h := card_filter_adjacentPairs_straddles_le_one
      (angleFrom c) (orderedNeighbors_pairwise P c) 0
    rw [Finset.card_le_one] at h ⊢
    intro a ha b hb
    have ha' := Finset.mem_filter.1 ha
    have hb' := Finset.mem_filter.1 hb
    exact h a (Finset.mem_filter.2 ha') b (Finset.mem_filter.2 hb')
  have hC : #C ≤ 1 := by
    have h := card_filter_adjacentPairs_straddles_le_one
      (angleFrom c) (orderedNeighbors_pairwise P c)
        (Real.pi / 2)
    rw [Finset.card_le_one] at h ⊢
    intro a ha b hb
    have ha' := Finset.mem_filter.1 ha
    have hb' := Finset.mem_filter.1 hb
    exact h a (Finset.mem_filter.2 ha') b (Finset.mem_filter.2 hb')
  have hsub : exceptionalCenterArcs P c ⊆ A ∪ B ∪ C := by
    intro ab hab
    have hab' := Finset.mem_filter.1 hab
    have habCenter := hab'.1
    rcases hab'.2 with hab' | hab' | hab'
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨habCenter, hab'⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨habCenter, hab'⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨habCenter, hab'⟩)
  have hAB : #(A ∪ B) ≤ #A + #B :=
    Finset.card_union_le A B
  have hABC : #(A ∪ B ∪ C) ≤ #(A ∪ B) + #C :=
    Finset.card_union_le (A ∪ B) C
  have hcard :
      #(exceptionalCenterArcs P c) ≤ #(A ∪ B ∪ C) :=
    Finset.card_le_card hsub
  omega

/-- Every nonexceptional consecutive pair has both endpoint arguments in
one of the four fixed quarter-circle sectors. -/
lemma exists_sector_of_mem_centerArcs_of_not_exceptional
    (P : Finset Plane) (c : Plane) {ab : Plane × Plane}
    (hab : ab ∈ centerArcs P c)
    (hgood : ab ∉ exceptionalCenterArcs P c) :
    ∃ k : SectorIndex,
      k.Contains (angleFrom c ab.1) ∧
        k.Contains (angleFrom c ab.2) := by
  have hle :
      angleFrom c ab.1 ≤ angleFrom c ab.2 :=
    adjacentPairs_rel (orderedNeighbors_pairwise P c) hab
  have hlo : -Real.pi ≤ angleFrom c ab.1 :=
    (Complex.neg_pi_lt_arg
      (Submission.Transport.planeEquiv (ab.1 - c))).le
  have hhi : angleFrom c ab.2 ≤ Real.pi :=
    Complex.arg_le_pi _
  have hnot : ¬
      (StraddlesCut c (-(Real.pi / 2)) ab ∨
        StraddlesCut c 0 ab ∨
        StraddlesCut c (Real.pi / 2) ab) := by
    intro h
    exact hgood (Finset.mem_filter.2 ⟨hab, h⟩)
  by_cases h₀ : angleFrom c ab.2 ≤ -(Real.pi / 2)
  · exact ⟨.lowerLeft, ⟨hlo, hle.trans h₀⟩, ⟨hlo.trans hle, h₀⟩⟩
  · have h₀' : -(Real.pi / 2) ≤ angleFrom c ab.1 := by
      by_contra h
      apply hnot
      exact Or.inl ⟨lt_of_not_ge h, lt_of_not_ge h₀⟩
    by_cases h₁ : angleFrom c ab.2 ≤ 0
    · exact ⟨.lowerRight, ⟨h₀', hle.trans h₁⟩, ⟨h₀'.trans hle, h₁⟩⟩
    · have h₁' : 0 ≤ angleFrom c ab.1 := by
        by_contra h
        apply hnot
        exact Or.inr <| Or.inl ⟨lt_of_not_ge h, lt_of_not_ge h₁⟩
      by_cases h₂ : angleFrom c ab.2 ≤ Real.pi / 2
      · exact ⟨.upperRight, ⟨h₁', hle.trans h₂⟩, ⟨h₁'.trans hle, h₂⟩⟩
      · have h₂' : Real.pi / 2 ≤ angleFrom c ab.1 := by
          by_contra h
          apply hnot
          exact Or.inr <| Or.inr ⟨lt_of_not_ge h, lt_of_not_ge h₂⟩
        exact ⟨.upperLeft, ⟨h₂', hle.trans hhi⟩,
          ⟨h₂'.trans hle, hhi⟩⟩

/-- All exceptional centre-labelled witnesses. -/
noncomputable def exceptionalArcWitnesses
    (P : Finset Plane) : Finset (Σ _c : Plane, Plane × Plane) :=
  P.sigma fun c => exceptionalCenterArcs P c

lemma card_exceptionalArcWitnesses_le (P : Finset Plane) :
    #(exceptionalArcWitnesses P) ≤ 3 * #P := by
  rw [exceptionalArcWitnesses, Finset.card_sigma]
  calc
    (∑ c ∈ P, #(exceptionalCenterArcs P c)) ≤
        ∑ _c ∈ P, 3 := by
      exact Finset.sum_le_sum fun c _ => card_exceptionalCenterArcs_le P c
    _ = 3 * #P := by simp [mul_comm]

lemma chosenArc_injective (P : Finset Plane) :
    Function.Injective (chosenArc P) := by
  intro e f hef
  apply Subtype.ext
  calc
    e.1 = arcEndpointsInP P (chosenArc P e) :=
      (chosenArc_endpoints P e).symm
    _ = arcEndpointsInP P (chosenArc P f) := by rw [hef]
    _ = f.1 := chosenArc_endpoints P f

/-- Simple edges whose selected representative is one of the three
exceptional witnesses at its centre. -/
noncomputable def exceptionalEdgeSubtype
    (P : Finset Plane) : Finset ↥(simpleArcEdgesInP P) :=
  (simpleArcEdgesInP P).attach.filter fun e =>
    (chosenArc P e).1 ∈ exceptionalArcWitnesses P

noncomputable def exceptionalEdgesInP
    (P : Finset Plane) : Finset (Sym2 ↥P) :=
  (exceptionalEdgeSubtype P).image Subtype.val

lemma card_exceptionalEdgeSubtype_le (P : Finset Plane) :
    #(exceptionalEdgeSubtype P) ≤ #(exceptionalArcWitnesses P) := by
  classical
  apply Finset.card_le_card_of_injOn
      (fun e : ↥(simpleArcEdgesInP P) => (chosenArc P e).1)
  · intro e he
    exact (Finset.mem_filter.1 he).2
  · intro e _ f _ hef
    exact chosenArc_injective P (Subtype.ext hef)

lemma card_exceptionalEdgesInP_le (P : Finset Plane) :
    #(exceptionalEdgesInP P) ≤ 3 * #P := by
  calc
    #(exceptionalEdgesInP P) = #(exceptionalEdgeSubtype P) := by
      rw [exceptionalEdgesInP,
        Finset.card_image_of_injective _ Subtype.val_injective]
    _ ≤ #(exceptionalArcWitnesses P) :=
      card_exceptionalEdgeSubtype_le P
    _ ≤ 3 * #P := card_exceptionalArcWitnesses_le P

/-- The simple edges whose chosen representative has both endpoint
arguments in `k`.  Boundary edges may occur in two classes, which is
harmless for the covering estimate. -/
noncomputable def sectorEdgeSubtype
    (P : Finset Plane) (k : SectorIndex) :
    Finset ↥(simpleArcEdgesInP P) :=
  (simpleArcEdgesInP P).attach.filter fun e =>
    k.Contains
        (angleFrom (chosenArc P e).1.1 (chosenArc P e).1.2.1) ∧
      k.Contains
        (angleFrom (chosenArc P e).1.1 (chosenArc P e).1.2.2)

noncomputable def sectorEdgesInP
    (P : Finset Plane) (k : SectorIndex) : Finset (Sym2 ↥P) :=
  (sectorEdgeSubtype P k).image Subtype.val

/-- The simple arc graph after removing the linearly many sector-boundary
exceptions.  This is the graph to which hereditary sampling is applied. -/
noncomputable def regularArcEdgesInP
    (P : Finset Plane) : Finset (Sym2 ↥P) :=
  simpleArcEdgesInP P \ exceptionalEdgesInP P

lemma regularArcEdgesInP_subset (P : Finset Plane) :
    regularArcEdgesInP P ⊆ simpleArcEdgesInP P :=
  Finset.sdiff_subset

lemma exceptionalEdgesInP_subset (P : Finset Plane) :
    exceptionalEdgesInP P ⊆ simpleArcEdgesInP P := by
  intro e he
  obtain ⟨es, _hes, hval⟩ := Finset.mem_image.1 he
  rw [← hval]
  exact es.2

lemma card_simpleArcEdgesInP_le_regular_add (P : Finset Plane) :
    #(simpleArcEdgesInP P) ≤
      #(regularArcEdgesInP P) + 3 * #P := by
  have hsplit :
      #(regularArcEdgesInP P) + #(exceptionalEdgesInP P) =
        #(simpleArcEdgesInP P) := by
    exact Finset.card_sdiff_add_card_eq_card
      (exceptionalEdgesInP_subset P)
  have hexceptional := card_exceptionalEdgesInP_le P
  omega

lemma mem_exceptionalEdgesInP_iff
    (P : Finset Plane) {e : Sym2 ↥P} :
    e ∈ exceptionalEdgesInP P ↔
      ∃ he : e ∈ simpleArcEdgesInP P,
        (chosenArc P ⟨e, he⟩).1 ∈ exceptionalArcWitnesses P := by
  classical
  constructor
  · intro he
    obtain ⟨es, hes, rfl⟩ := Finset.mem_image.1 he
    exact ⟨es.2, by simpa using (Finset.mem_filter.1 hes).2⟩
  · rintro ⟨he, hexceptional⟩
    apply Finset.mem_image.2
    refine ⟨⟨e, he⟩, Finset.mem_filter.2 ⟨by simp, ?_⟩, rfl⟩
    simpa using hexceptional

lemma mem_sectorEdgesInP_iff
    (P : Finset Plane) (k : SectorIndex) {e : Sym2 ↥P} :
    e ∈ sectorEdgesInP P k ↔
      ∃ he : e ∈ simpleArcEdgesInP P,
        k.Contains
            (angleFrom (chosenArc P ⟨e, he⟩).1.1
              (chosenArc P ⟨e, he⟩).1.2.1) ∧
          k.Contains
            (angleFrom (chosenArc P ⟨e, he⟩).1.1
              (chosenArc P ⟨e, he⟩).1.2.2) := by
  classical
  constructor
  · intro he
    obtain ⟨es, hes, rfl⟩ := Finset.mem_image.1 he
    exact ⟨es.2, by simpa using (Finset.mem_filter.1 hes).2⟩
  · rintro ⟨he, hsector⟩
    apply Finset.mem_image.2
    refine ⟨⟨e, he⟩, Finset.mem_filter.2 ⟨by simp, ?_⟩, rfl⟩
    simpa using hsector

/-- Every simple edge is either exceptional or belongs to a fixed sector
class. -/
lemma mem_exceptional_or_exists_mem_sector
    (P : Finset Plane) {e : Sym2 ↥P}
    (he : e ∈ simpleArcEdgesInP P) :
    e ∈ exceptionalEdgesInP P ∨
      ∃ k : SectorIndex, e ∈ sectorEdgesInP P k := by
  let a := chosenArc P ⟨e, he⟩
  by_cases hexceptional : a.1 ∈ exceptionalArcWitnesses P
  · exact Or.inl <| (mem_exceptionalEdgesInP_iff P).2
      ⟨he, by simpa [a] using hexceptional⟩
  · have hcenter :
        a.1.2 ∈ centerArcs P a.1.1 :=
      (Finset.mem_sigma.1 a.2).2
    have hnotCenter :
        a.1.2 ∉ exceptionalCenterArcs P a.1.1 := by
      intro h
      apply hexceptional
      exact Finset.mem_sigma.2
        ⟨(Finset.mem_sigma.1 a.2).1, h⟩
    obtain ⟨k, hleft, hright⟩ :=
      exists_sector_of_mem_centerArcs_of_not_exceptional
        P a.1.1 hcenter hnotCenter
    exact Or.inr ⟨k, (mem_sectorEdgesInP_iff P k).2
      ⟨he, by simpa [a] using And.intro hleft hright⟩⟩

/-- A retained crossing-free subfamily of one fixed sector is an ordinary
embedded arc family. -/
lemma chosenArcInteriors_pairwise_disjoint_of_subset_sector
    (P : Finset Plane) (F : Finset (Sym2 ↥P))
    (hF : F ⊆ simpleArcEdgesInP P)
    (hfree : Submission.CrossingSystem.CrossingFree
      (Submission.ArcCrossings.properCrossingPairs P) F)
    (k : SectorIndex) (hsector : F ⊆ sectorEdgesInP P k)
    {e f : Sym2 ↥P} (he : e ∈ F) (hf : f ∈ F)
    (hef : e ≠ f) :
    Disjoint (chosenArcInterior P e) (chosenArcInterior P f) := by
  apply
    Submission.SectorDrawing.chosenArcInteriors_pairwise_disjoint_of_fits
      P F hF hfree (radialNormal k.middle)
  · intro g hg
    obtain ⟨hgSimple, hleft, hright⟩ :=
      (mem_sectorEdgesInP_iff P k).1 (hsector hg)
    have hfit :=
      fitsOpenHalfPlane_of_endpoints_in_sector k hleft hright
    simpa using hfit
  · exact he
  · exact hf
  · exact hef

end Submission.SectorCombinatorics
