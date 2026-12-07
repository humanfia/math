import Submission.CircleArcs
import Submission.CrossingSystem

namespace Submission.ArcCrossings

open scoped Classical Finset
open Submission.CircleArcs

/-- Ordered proper crossings, before quotienting by swapping the two
edges. -/
noncomputable def rawProperCrossings (P : Finset Plane) :
    Finset (Sym2 ↥P × Sym2 ↥P) :=
  (simpleArcEdgesInP P).offDiag.filter
    fun ef => ProperCrosses P ef.1 ef.2

/-- The unordered pairs of vertex-disjoint chosen arcs whose relative
interiors meet. -/
noncomputable def properCrossingPairs (P : Finset Plane) :
    Finset (Sym2 (Sym2 ↥P)) :=
  (rawProperCrossings P).image
    fun ef => s(ef.1, ef.2)

lemma rawProperCrossing_spec (P : Finset Plane)
    {ef : Sym2 ↥P × Sym2 ↥P} (hef : ef ∈ rawProperCrossings P) :
    ef.1 ∈ simpleArcEdgesInP P ∧
      ef.2 ∈ simpleArcEdgesInP P ∧ ef.1 ≠ ef.2 ∧
        ProperCrosses P ef.1 ef.2 := by
  simpa [rawProperCrossings, and_assoc] using hef

noncomputable def rawLeftArc (P : Finset Plane)
    (r : ↥(rawProperCrossings P)) :
    ↥(arcWitnesses P) :=
  chosenArc P
    ⟨r.1.1, (rawProperCrossing_spec P r.2).1⟩

noncomputable def rawRightArc (P : Finset Plane)
    (r : ↥(rawProperCrossings P)) :
    ↥(arcWitnesses P) :=
  chosenArc P
    ⟨r.1.2, (rawProperCrossing_spec P r.2).2.1⟩

lemma rawCrossing_inter_nonempty (P : Finset Plane)
    (r : ↥(rawProperCrossings P)) :
    (arcInterior (rawLeftArc P r).1 ∩
      arcInterior (rawRightArc P r).1).Nonempty := by
  have hproper := (rawProperCrossing_spec P r.2).2.2.2
  have hleft := (rawProperCrossing_spec P r.2).1
  have hright := (rawProperCrossing_spec P r.2).2.1
  simpa only [chosenArcInterior, dif_pos hleft, dif_pos hright,
    rawLeftArc, rawRightArc] using hproper.2

noncomputable def rawCrossingPoint (P : Finset Plane)
    (r : ↥(rawProperCrossings P)) : Plane :=
  (rawCrossing_inter_nonempty P r).choose

lemma rawCrossingPoint_mem_left (P : Finset Plane)
    (r : ↥(rawProperCrossings P)) :
    rawCrossingPoint P r ∈ arcInterior (rawLeftArc P r).1 :=
  (rawCrossing_inter_nonempty P r).choose_spec.1

lemma rawCrossingPoint_mem_right (P : Finset Plane)
    (r : ↥(rawProperCrossings P)) :
    rawCrossingPoint P r ∈ arcInterior (rawRightArc P r).1 :=
  (rawCrossing_inter_nonempty P r).choose_spec.2

noncomputable def rawCenterPair (P : Finset Plane)
    (r : ↥(rawProperCrossings P)) : ↥P × ↥P :=
  (chosenCenter P
      ⟨r.1.1, (rawProperCrossing_spec P r.2).1⟩,
    chosenCenter P
      ⟨r.1.2, (rawProperCrossing_spec P r.2).2.1⟩)

lemma rawCenterPair_ne (P : Finset Plane)
    (r : ↥(rawProperCrossings P)) :
    (rawCenterPair P r).1 ≠ (rawCenterPair P r).2 := by
  intro hc
  have harcs :
      (rawLeftArc P r).1 = (rawRightArc P r).1 := by
    apply arcWitness_eq_of_same_center_of_mem_interiors P
      (rawLeftArc P r).2 (rawRightArc P r).2
    · exact congrArg Subtype.val hc
    · exact rawCrossingPoint_mem_left P r
    · exact rawCrossingPoint_mem_right P r
  have heq : r.1.1 = r.1.2 := by
    let el : ↥(simpleArcEdgesInP P) :=
      ⟨r.1.1, (rawProperCrossing_spec P r.2).1⟩
    let er : ↥(simpleArcEdgesInP P) :=
      ⟨r.1.2, (rawProperCrossing_spec P r.2).2.1⟩
    calc
      r.1.1 = arcEndpointsInP P (chosenArc P el) :=
        (chosenArc_endpoints P el).symm
      _ = arcEndpointsInP P (chosenArc P er) := by
        exact congrArg (arcEndpointsInP P) (Subtype.ext harcs)
      _ = r.1.2 := chosenArc_endpoints P er
  exact (rawProperCrossing_spec P r.2).2.2.1 heq

lemma rawCrossingPoint_dist_leftCenter (P : Finset Plane)
    (r : ↥(rawProperCrossings P)) :
    dist (rawCrossingPoint P r) (rawCenterPair P r).1 = 1 :=
  (rawCrossingPoint_mem_left P r).1

lemma rawCrossingPoint_dist_rightCenter (P : Finset Plane)
    (r : ↥(rawProperCrossings P)) :
    dist (rawCrossingPoint P r) (rawCenterPair P r).2 = 1 :=
  (rawCrossingPoint_mem_right P r).1

lemma rawCrossingPoint_injective_on_center_fiber (P : Finset Plane)
    {r s : ↥(rawProperCrossings P)}
    (hcenters : rawCenterPair P r = rawCenterPair P s)
    (hpoint : rawCrossingPoint P r = rawCrossingPoint P s) :
    r = s := by
  have hleftCenter :
      (rawLeftArc P r).1.1 = (rawLeftArc P s).1.1 :=
    congrArg (fun z : ↥P × ↥P => (z.1 : Plane)) hcenters
  have hrightCenter :
      (rawRightArc P r).1.1 = (rawRightArc P s).1.1 :=
    congrArg (fun z : ↥P × ↥P => (z.2 : Plane)) hcenters
  have hleftArc :
      (rawLeftArc P r).1 = (rawLeftArc P s).1 := by
    apply arcWitness_eq_of_same_center_of_mem_interiors P
      (rawLeftArc P r).2 (rawLeftArc P s).2 hleftCenter
    · exact rawCrossingPoint_mem_left P r
    · simpa [hpoint] using rawCrossingPoint_mem_left P s
  have hrightArc :
      (rawRightArc P r).1 = (rawRightArc P s).1 := by
    apply arcWitness_eq_of_same_center_of_mem_interiors P
      (rawRightArc P r).2 (rawRightArc P s).2 hrightCenter
    · exact rawCrossingPoint_mem_right P r
    · simpa [hpoint] using rawCrossingPoint_mem_right P s
  have hleftEdge : r.1.1 = s.1.1 := by
    let er : ↥(simpleArcEdgesInP P) :=
      ⟨r.1.1, (rawProperCrossing_spec P r.2).1⟩
    let es : ↥(simpleArcEdgesInP P) :=
      ⟨s.1.1, (rawProperCrossing_spec P s.2).1⟩
    calc
      r.1.1 = arcEndpointsInP P (chosenArc P er) :=
        (chosenArc_endpoints P er).symm
      _ = arcEndpointsInP P (chosenArc P es) := by
        exact congrArg (arcEndpointsInP P) (Subtype.ext hleftArc)
      _ = s.1.1 := chosenArc_endpoints P es
  have hrightEdge : r.1.2 = s.1.2 := by
    let er : ↥(simpleArcEdgesInP P) :=
      ⟨r.1.2, (rawProperCrossing_spec P r.2).2.1⟩
    let es : ↥(simpleArcEdgesInP P) :=
      ⟨s.1.2, (rawProperCrossing_spec P s.2).2.1⟩
    calc
      r.1.2 = arcEndpointsInP P (chosenArc P er) :=
        (chosenArc_endpoints P er).symm
      _ = arcEndpointsInP P (chosenArc P es) := by
        exact congrArg (arcEndpointsInP P) (Subtype.ext hrightArc)
      _ = s.1.2 := chosenArc_endpoints P es
  apply Subtype.ext
  exact Prod.ext hleftEdge hrightEdge

noncomputable def rawCenterFiber (P : Finset Plane) (cd : ↥P × ↥P) :
    Finset ↥(rawProperCrossings P) :=
  (rawProperCrossings P).attach.filter fun r => rawCenterPair P r = cd

lemma card_rawCenterFiber_le_two (P : Finset Plane) (cd : ↥P × ↥P) :
    #(rawCenterFiber P cd) ≤ 2 := by
  by_contra h
  have hthree : 2 < #(rawCenterFiber P cd) := Nat.lt_of_not_ge h
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hr₁r₂, hr₁r₃, hr₂r₃⟩ :=
    Finset.two_lt_card.mp hthree
  have hc₁ : rawCenterPair P r₁ = cd := (Finset.mem_filter.1 hr₁).2
  have hc₂ : rawCenterPair P r₂ = cd := (Finset.mem_filter.1 hr₂).2
  have hc₃ : rawCenterPair P r₃ = cd := (Finset.mem_filter.1 hr₃).2
  have hp₁p₂ : rawCrossingPoint P r₁ ≠ rawCrossingPoint P r₂ := by
    intro hp
    exact hr₁r₂ (rawCrossingPoint_injective_on_center_fiber P
      (hc₁.trans hc₂.symm) hp)
  have hp₁p₃ : rawCrossingPoint P r₁ ≠ rawCrossingPoint P r₃ := by
    intro hp
    exact hr₁r₃ (rawCrossingPoint_injective_on_center_fiber P
      (hc₁.trans hc₃.symm) hp)
  have hp₂p₃ : rawCrossingPoint P r₂ ≠ rawCrossingPoint P r₃ := by
    intro hp
    exact hr₂r₃ (rawCrossingPoint_injective_on_center_fiber P
      (hc₂.trans hc₃.symm) hp)
  have hcenters :
      ((rawCenterPair P r₁).1 : Plane) ≠
        ((rawCenterPair P r₁).2 : Plane) := by
    intro h
    exact rawCenterPair_ne P r₁ (Subtype.ext h)
  have h₂left :
      dist (rawCrossingPoint P r₂) (rawCenterPair P r₁).1 = 1 := by
    simpa only [hc₁, hc₂] using
      rawCrossingPoint_dist_leftCenter P r₂
  have h₃left :
      dist (rawCrossingPoint P r₃) (rawCenterPair P r₁).1 = 1 := by
    simpa only [hc₁, hc₃] using
      rawCrossingPoint_dist_leftCenter P r₃
  have h₂right :
      dist (rawCrossingPoint P r₂) (rawCenterPair P r₁).2 = 1 := by
    simpa only [hc₁, hc₂] using
      rawCrossingPoint_dist_rightCenter P r₂
  have h₃right :
      dist (rawCrossingPoint P r₃) (rawCenterPair P r₁).2 = 1 := by
    simpa only [hc₁, hc₃] using
      rawCrossingPoint_dist_rightCenter P r₃
  have heq :=
    EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (P := Plane) (V := Plane) (by simp) hcenters hp₁p₂
      (rawCrossingPoint_dist_leftCenter P r₁) h₂left h₃left
      (rawCrossingPoint_dist_rightCenter P r₁) h₂right h₃right
  rcases heq with heq | heq
  · exact hp₁p₃ heq.symm
  · exact hp₂p₃ heq.symm

noncomputable def rawCenterImage (P : Finset Plane) : Finset (↥P × ↥P) :=
  (rawProperCrossings P).attach.image (rawCenterPair P)

lemma card_rawProperCrossings_le (P : Finset Plane) :
    #(rawProperCrossings P) ≤ 2 * #P ^ 2 := by
  classical
  have hmaps :
      (((rawProperCrossings P).attach : Finset _) : Set _).MapsTo
        (rawCenterPair P) (rawCenterImage P : Set _) := by
    intro r hr
    exact Finset.mem_image.2 ⟨r, hr, rfl⟩
  have hsum :
      #((rawProperCrossings P).attach) =
        ∑ cd ∈ rawCenterImage P, #(rawCenterFiber P cd) := by
    simpa [rawCenterFiber] using
      (Finset.card_eq_sum_card_fiberwise hmaps)
  have hsum' :
      #(rawProperCrossings P) =
        ∑ cd ∈ rawCenterImage P, #(rawCenterFiber P cd) := by
    simpa only [Finset.card_attach] using hsum
  rw [hsum']
  calc
    (∑ cd ∈ rawCenterImage P, #(rawCenterFiber P cd))
        ≤ ∑ _cd ∈ rawCenterImage P, 2 :=
      Finset.sum_le_sum fun cd _ => card_rawCenterFiber_le_two P cd
    _ = 2 * #(rawCenterImage P) := by simp [mul_comm]
    _ ≤ 2 * #P ^ 2 := by
      gcongr
      calc
        #(rawCenterImage P) ≤ Fintype.card (↥P × ↥P) :=
          Finset.card_le_univ _
        _ = #P ^ 2 := by simp [pow_two]

lemma card_properCrossingPairs_le (P : Finset Plane) :
    #(properCrossingPairs P) ≤ 2 * #P ^ 2 := by
  exact (Finset.card_image_le.trans (card_rawProperCrossings_le P))

lemma properCrossingPairs_edges (P : Finset Plane)
    {x : Sym2 (Sym2 ↥P)} (hx : x ∈ properCrossingPairs P) :
    x.toFinset ⊆ simpleArcEdgesInP P := by
  classical
  obtain ⟨ef, hef, rfl⟩ := Finset.mem_image.1 hx
  have hspec := rawProperCrossing_spec P hef
  intro e he
  rw [Sym2.toFinset_mk_eq] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact hspec.1
  · exact hspec.2.1

lemma properCrossingPairs_four_vertices (P : Finset Plane)
    {x : Sym2 (Sym2 ↥P)} (hx : x ∈ properCrossingPairs P) :
    #(Submission.CrossingSystem.crossingVertices x) = 4 := by
  classical
  obtain ⟨ef, hef, rfl⟩ := Finset.mem_image.1 hx
  have hspec := rawProperCrossing_spec P hef
  have hdisj : Disjoint ef.1.toFinset ef.2.toFinset :=
    hspec.2.2.2.1
  have hcard₁ : #ef.1.toFinset = 2 :=
    Sym2.card_toFinset_of_not_isDiag ef.1
      (simpleArcEdge_not_isDiag P hspec.1)
  have hcard₂ : #ef.2.toFinset = 2 :=
    Sym2.card_toFinset_of_not_isDiag ef.2
      (simpleArcEdge_not_isDiag P hspec.2.1)
  rw [Submission.CrossingSystem.crossingVertices,
    Sym2.toFinset_mk_eq]
  simp only [Finset.biUnion_insert, Finset.singleton_biUnion]
  rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂]

end Submission.ArcCrossings
