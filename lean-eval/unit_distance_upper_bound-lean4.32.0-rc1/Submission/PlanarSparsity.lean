import Submission.ArcCrossings
import Submission.FinalBound
import Submission.Noninterlacing
import Submission.PlanarMap
import Submission.SectorCombinatorics
import Submission.SpanningForest

namespace Submission.PlanarSparsity

open scoped Classical Finset
open Submission.ArcCrossings Submission.CircleArcs Submission.CrossingSystem

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Expanding `CrossingFree` gives the geometric statement it represents:
chosen arcs of distinct vertex-disjoint retained edges have disjoint relative
interiors. -/
lemma chosenArcInteriors_disjoint_of_crossingFree
    (P : Finset Plane) (F : Finset (Sym2 ↥P))
    (hF : F ⊆ simpleArcEdgesInP P)
    (hfree : CrossingFree (properCrossingPairs P) F)
    {e f : Sym2 ↥P} (he : e ∈ F) (hf : f ∈ F)
    (hef : e ≠ f) (hdisj : Disjoint e.toFinset f.toFinset) :
    Disjoint (chosenArcInterior P e) (chosenArcInterior P f) := by
  rw [Set.disjoint_left]
  intro x hxe hxf
  have hproper : ProperCrosses P e f :=
    ⟨hdisj, ⟨x, hxe, hxf⟩⟩
  have hraw : (e, f) ∈ rawProperCrossings P := by
    simp only [rawProperCrossings, Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨⟨hF he, hF hf, hef⟩, hproper⟩
  have hpair : s(e, f) ∈ properCrossingPairs P :=
    Finset.mem_image.2 ⟨(e, f), hraw, rfl⟩
  apply hfree s(e, f) hpair
  intro g hg
  rw [Sym2.toFinset_mk_eq] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · exact he
  · exact hf

/-- Restrict an edge to a finset known to contain both endpoints. -/
noncomputable def restrictEdge
    {P : Finset Plane} (S : Finset ↥P) (e : Sym2 ↥P)
    (he : e.toFinset ⊆ S) : Sym2 ↥S :=
  s(⟨e.out.1, he (Sym2.mem_toFinset.2 (Sym2.out_fst_mem e))⟩,
    ⟨e.out.2, he (Sym2.mem_toFinset.2 (Sym2.out_snd_mem e))⟩)

@[simp]
lemma map_restrictEdge
    {P : Finset Plane} (S : Finset ↥P) (e : Sym2 ↥P)
    (he : e.toFinset ⊆ S) :
    Sym2.map (fun v : ↥S => v.1) (restrictEdge S e he) = e := by
  change s(e.out.1, e.out.2) = e
  rw [Sym2.mk, e.out_eq]

/-- Retype all edges of `F` on the finite vertex type `S`. -/
noncomputable def restrictedEdges
    {P : Finset Plane} (S : Finset ↥P) (F : Finset (Sym2 ↥P))
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S) : Finset (Sym2 ↥S) :=
  F.attach.image fun e => restrictEdge S e.1 (hsupport e.1 e.2)

lemma card_restrictedEdges
    {P : Finset Plane} (S : Finset ↥P) (F : Finset (Sym2 ↥P))
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S) :
    #(restrictedEdges S F hsupport) = #F := by
  rw [restrictedEdges,
    Finset.card_image_of_injective]
  · simp
  · intro a b hab
    apply Subtype.ext
    have hmap := congrArg (Sym2.map fun v : ↥S => v.1) hab
    simpa using hmap

/-- Retyping on the supporting vertex set is an equivalence of the two
finite edge families. -/
noncomputable def restrictEdgeEquiv
    {P : Finset Plane} (S : Finset ↥P) (F : Finset (Sym2 ↥P))
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S) :
    ↥F ≃ ↥(restrictedEdges S F hsupport) :=
  Equiv.ofBijective
    (fun e : ↥F =>
      ⟨restrictEdge S e.1 (hsupport e.1 e.2),
        Finset.mem_image.2 ⟨e, by simp, rfl⟩⟩)
    ⟨by
      intro e f hef
      apply Subtype.ext
      have hmap := congrArg (Sym2.map fun v : ↥S => v.1)
        (congrArg Subtype.val hef)
      simpa using hmap,
     by
      intro e
      obtain ⟨f, _hf, hfe⟩ := Finset.mem_image.1 e.2
      refine ⟨f, ?_⟩
      exact Subtype.ext hfe⟩

lemma restrictedEdges_not_isDiag
    {P : Finset Plane} (S : Finset ↥P) (F : Finset (Sym2 ↥P))
    (hF : F ⊆ simpleArcEdgesInP P)
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
    {e : Sym2 ↥S} (he : e ∈ restrictedEdges S F hsupport) :
    ¬e.IsDiag := by
  classical
  obtain ⟨e₀, _he₀, rfl⟩ := Finset.mem_image.1 he
  intro hdiag
  apply simpleArcEdge_not_isDiag P (hF e₀.2)
  rw [← map_restrictEdge S e₀.1 (hsupport e₀.1 e₀.2)]
  exact hdiag.map

/-- The canonical spanning forest used by every contour certificate. -/
noncomputable def restrictedForest
    {P : Finset Plane} (S : Finset ↥P) (F : Finset (Sym2 ↥P))
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S) :
    Submission.SpanningForest.Selection ↥S
      (restrictedEdges S F hsupport) :=
  Submission.SpanningForest.choose (restrictedEdges S F hsupport)

lemma restrictedForest_edges_subset
    {P : Finset Plane} (S : Finset ↥P) (F : Finset (Sym2 ↥P))
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S) :
    (restrictedForest S F hsupport).graph.edgeFinset ⊆
      restrictedEdges S F hsupport :=
  (restrictedForest S F hsupport).edgeFinset_subset

lemma restrictedForest_card_edges_le
    {P : Finset Plane} (S : Finset ↥P) (F : Finset (Sym2 ↥P))
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S) :
    #(restrictedForest S F hsupport).graph.edgeFinset ≤ #S := by
  simpa using
    (restrictedForest S F hsupport).card_edgeFinset_le

/-- A finite face certificate for every retained independent-crossing-free
arc family is the remaining topology-only statement.  It is deliberately
separated from the counting and sampling layers. -/
def HasFaceCertificates : Prop :=
  ∀ (P : Finset Plane) (S : Finset ↥P) (F : Finset (Sym2 ↥P)),
    F ⊆ simpleArcEdgesInP P →
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S) →
    CrossingFree (properCrossingPairs P) F →
    Nonempty (Submission.PlanarMap.Certificate ↥S
      (restrictedEdges S F hsupport))

/-- Face certificates imply exactly the sparse hypothesis consumed by the
sampling and numerical layers. -/
lemma arcSparse_of_hasFaceCertificates
    (hcert : HasFaceCertificates) :
    Submission.FinalBound.ArcSparse := by
  intro P S F hF hsupport hfree
  obtain ⟨C⟩ := hcert P S F
    (hF.trans
      (Submission.SectorCombinatorics.regularArcEdgesInP_subset P))
    hsupport hfree
  have hbound :=
    Submission.PlanarMap.Certificate.card_edges_le_three_mul_card_vertices C
  rw [card_restrictedEdges] at hbound
  rw [Fintype.card_coe] at hbound
  exact hbound.trans (by omega)

/-- The spanning-tree-contour form of the remaining topology statement.
Compared with face certificates, this interface needs only a linear bound on
tree edges and a noninterlacing representation of the remaining edges. -/
def HasContourCertificates : Prop :=
  ∀ (P : Finset Plane) (S : Finset ↥P) (F : Finset (Sym2 ↥P)),
    F ⊆ simpleArcEdgesInP P →
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S) →
    CrossingFree (properCrossingPairs P) F →
    Nonempty (Submission.Noninterlacing.ContourCertificate.{0, 0} ↥S
      (restrictedEdges S F hsupport))

/-- Contour certificates supply the exact sparse hypothesis consumed by the
sampling layer. -/
lemma arcSparse_of_hasContourCertificates
    (hcert : HasContourCertificates) :
    Submission.FinalBound.ArcSparse := by
  intro P S F hF hsupport hfree
  obtain ⟨C⟩ := hcert P S F
    (hF.trans
      (Submission.SectorCombinatorics.regularArcEdgesInP_subset P))
    hsupport hfree
  have hbound :=
    Submission.Noninterlacing.ContourCertificate.card_edges_le_five_mul_card_vertices C
  rw [card_restrictedEdges] at hbound
  rw [Fintype.card_coe] at hbound
  exact hbound.trans (by omega)

/-- The relaxed contour form only excludes alternating chords whose graph
edges are vertex-disjoint.  It is therefore the form naturally produced by
an independently crossing-free arc drawing. -/
def HasIndependentContourCertificates : Prop :=
  ∀ (P : Finset Plane) (S : Finset ↥P) (F : Finset (Sym2 ↥P)),
    F ⊆ simpleArcEdgesInP P →
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S) →
    CrossingFree (properCrossingPairs P) F →
    Nonempty
      (Submission.Noninterlacing.IndependentContourCertificate.{0, 0} ↥S
        (restrictedEdges S F hsupport))

/-- Relaxed contour certificates supply the sparse hypothesis consumed by
the sampling layer. -/
lemma arcSparse_of_hasIndependentContourCertificates
    (hcert : HasIndependentContourCertificates) :
    Submission.FinalBound.ArcSparse := by
  intro P S F hF hsupport hfree
  obtain ⟨C⟩ := hcert P S F
    (hF.trans
      (Submission.SectorCombinatorics.regularArcEdgesInP_subset P))
    hsupport hfree
  have hbound :=
    Submission.Noninterlacing.IndependentContourCertificate.card_edges_le_nine_mul_card_vertices C
  rw [card_restrictedEdges] at hbound
  rw [Fintype.card_coe] at hbound
  exact hbound.trans (by omega)

/-- The ordinary embedded-graph input left after the fixed-sector
pseudosegment reduction. -/
def EmbeddedArcSparse : Prop :=
  ∀ (P : Finset Plane) (S : Finset ↥P) (F : Finset (Sym2 ↥P))
    (k : Submission.SectorGeometry.SectorIndex),
    F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k →
    (∀ e ∈ F, e.toFinset ⊆ S) →
    (∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f)) →
    #F ≤ 9 * #S

/-- The exact spanning-tree-contour certificate needed only for ordinary
pairwise-interior-disjoint arc drawings. -/
def HasEmbeddedContourCertificates : Prop :=
  ∀ (P : Finset Plane) (S : Finset ↥P) (F : Finset (Sym2 ↥P))
    (k : Submission.SectorGeometry.SectorIndex),
    F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k →
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S) →
    (∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f)) →
    Nonempty (Submission.Noninterlacing.ContourCertificate.{0, 0} ↥S
      (restrictedEdges S F hsupport))

/-- The relaxed certificate is sufficient for a fixed-sector embedded
family: only vertex-disjoint non-tree edges have to be noninterlacing. -/
def HasEmbeddedIndependentContourCertificates : Prop :=
  ∀ (P : Finset Plane) (S : Finset ↥P) (F : Finset (Sym2 ↥P))
    (k : Submission.SectorGeometry.SectorIndex),
    F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k →
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S) →
    (∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f)) →
    Nonempty
      (Submission.Noninterlacing.IndependentContourCertificate.{0, 0} ↥S
        (restrictedEdges S F hsupport))

lemma embeddedArcSparse_of_hasEmbeddedContourCertificates
    (hcert : HasEmbeddedContourCertificates) :
    EmbeddedArcSparse := by
  intro P S F k hF hsupport hembedded
  obtain ⟨C⟩ := hcert P S F k hF hsupport hembedded
  have hbound :=
    Submission.Noninterlacing.ContourCertificate.card_edges_le_five_mul_card_vertices C
  rw [card_restrictedEdges] at hbound
  have hcardS : Fintype.card ↥S = #S := Fintype.card_coe S
  exact hbound.trans (by omega)

lemma embeddedArcSparse_of_hasEmbeddedIndependentContourCertificates
    (hcert : HasEmbeddedIndependentContourCertificates) :
    EmbeddedArcSparse := by
  intro P S F k hF hsupport hembedded
  obtain ⟨C⟩ := hcert P S F k hF hsupport hembedded
  have hbound :=
    Submission.Noninterlacing.IndependentContourCertificate.card_edges_le_nine_mul_card_vertices C
  rw [card_restrictedEdges] at hbound
  simpa only [Fintype.card_coe] using hbound

/-- Four embedded sector classes give a hereditary `36 |S|` bound for the
regular arc graph. -/
lemma regularArcSparse_of_embeddedArcSparse
    (hembedded : EmbeddedArcSparse) :
    ∀ (P : Finset Plane) (S : Finset ↥P) (F : Finset (Sym2 ↥P)),
      F ⊆ Submission.SectorCombinatorics.regularArcEdgesInP P →
      (∀ e ∈ F, e.toFinset ⊆ S) →
      CrossingFree (properCrossingPairs P) F →
      #F ≤ 36 * #S := by
  intro P S F hF hsupport hfree
  let Fk : Submission.SectorGeometry.SectorIndex →
      Finset (Sym2 ↥P) :=
    fun k => F ∩ Submission.SectorCombinatorics.sectorEdgesInP P k
  have hcover :
      F ⊆ Finset.univ.biUnion Fk := by
    intro e he
    have heRegular := hF he
    have heSimple :
        e ∈ simpleArcEdgesInP P :=
      Submission.SectorCombinatorics.regularArcEdgesInP_subset P
        heRegular
    obtain hexceptional | ⟨k, hk⟩ :=
      Submission.SectorCombinatorics.mem_exceptional_or_exists_mem_sector P heSimple
    · exact False.elim
        ((Finset.mem_sdiff.1 heRegular).2 hexceptional)
    · exact Finset.mem_biUnion.2
        ⟨k, Finset.mem_univ _, Finset.mem_inter.2 ⟨he, hk⟩⟩
  have hclass (k : Submission.SectorGeometry.SectorIndex) :
      #(Fk k) ≤ 9 * #S := by
    have hkF : Fk k ⊆ F := Finset.inter_subset_left
    have hkRegular : Fk k ⊆
        Submission.SectorCombinatorics.regularArcEdgesInP P :=
      hkF.trans hF
    apply hembedded P S (Fk k) k Finset.inter_subset_right
    · intro e he
      exact hsupport e (hkF he)
    · intro e he f hf hef
      apply
        Submission.SectorCombinatorics.chosenArcInteriors_pairwise_disjoint_of_subset_sector
          P (Fk k)
      · exact hkRegular.trans
          (Submission.SectorCombinatorics.regularArcEdgesInP_subset P)
      · intro x hx hsub
        apply hfree x hx
        exact fun g hg => hkF (hsub hg)
      · exact Finset.inter_subset_right
      · exact he
      · exact hf
      · exact hef
  calc
    #F ≤ #(Finset.univ.biUnion Fk) :=
      Finset.card_le_card hcover
    _ ≤ ∑ k, #(Fk k) := Finset.card_biUnion_le
    _ ≤ ∑ _k : Submission.SectorGeometry.SectorIndex, 9 * #S := by
      exact Finset.sum_le_sum fun k _ => hclass k
    _ = 36 * #S := by
      rw [Finset.sum_const, Finset.card_univ]
      have hcard :
          Fintype.card Submission.SectorGeometry.SectorIndex = 4 := by
        decide
      rw [hcard]
      simp only [nsmul_eq_mul]
      omega

end Submission.PlanarSparsity
