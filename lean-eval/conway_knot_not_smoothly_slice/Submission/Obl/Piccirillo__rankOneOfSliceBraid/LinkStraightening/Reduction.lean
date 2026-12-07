-- Adapted from this LOT tree, o053/x0123 at 01c702b, Submission/Obl/Piccirillo__finitePLOfOrientedLinkPair/Reduction.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.OpenApproximation
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Solid
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Assembly
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Homotopy

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening

open LeanEval.KnotTheory Set Geometry
open Submission.Lib.PolyhedralPairs Submission.Lib.OrientedPolygonMoves Submission.Lib.PolygonalMoves

/-- Unmarked local straightening. The support can be prescribed, but there is no
restriction on the new parametrization of the core. -/
def SupportedCoreStraightening : Prop :=
  ∀ (b : AffineBasis (Fin 4) ℝ R3) (P Q : PLKnot) (U : Set R3)
    (h : solid b ≃ₜ solid b), P.IsSimple → Q.IsSimple →
    IsOpen U → P.image ⊆ U → U ⊆ interior (solid b) → Q.image ⊆ interior (solid b) →
    FixesBoundary h → Carries h P.image Q.image →
    ∃ (k : solid b ≃ₜ solid b) (T : SimplicialComplex ℝ R3),
      (∀ x : solid b, x.val ∉ U → k x = h x) ∧ Carries k P.image Q.image ∧
      T.faces.Finite ∧ P.image ⊆ interior T.space ∧ T.space ⊆ U ∧
      ∀ s ∈ T.faces, ∃ A : R3 →ᵃ[ℝ] R3,
        ∀ x : solid b, x.val ∈ convexHull ℝ (s : Set R3) → (k x).val = A x.val

/-- A single protected component operation and the PL-germ extension suffice
for any number of oriented components. The ball map used for extension is made
simultaneously affine on one neighborhood of the whole source link. -/
theorem finitePL_of_supported_core (straighten : SupportedCoreStraightening)
    (approx : OpenApproximation) (L M : Set PLKnot) (h : R3 ≃ₜ R3) (K : Set R3)
    (hL : IsLink L) (hM : IsLink M) (hK : IsCompact K) (hfix : EqOn h id Kᶜ)
    (hc : CarriesLink h L M) : ∃ g : R3 ≃ₜ R3, FinitePL g ∧ CarriesLink g L M := by
  have : Finite L := hL.1.to_subtype
  obtain ⟨b, hb⟩ := enclosing_solid ((hK.union (isCompact_carrier hL.1)).union
    (isCompact_carrier hM.1))
  have hKD := subset_union_left.trans (subset_union_left.trans hb)
  have hLD := subset_union_right.trans (subset_union_left.trans hb)
  have hMD := subset_union_right.trans hb
  obtain ⟨H, Hbd, Hval⟩ := restrict_supported h hKD hfix
  obtain ⟨U, hU, sep⟩ := separating_component_neighborhoods hL hLD
  have im (P : L) : ∃ Q ∈ M, h '' P.val.image = Q.image := by
    obtain ⟨Q, hQ, hPQ⟩ := hc.1 P P.property
    exact ⟨Q, hQ, by simpa only [range_loop] using Submission.Lib.ArtinMarkov.image_range_of_carries hPQ⟩
  choose Q hQ hPQ using im
  obtain ⟨W, hW⟩ : ∃ W : L → Set R3, ∀ i, IsOpen (W i) ∧ i.val.image ⊆ W i ∧
      W i ⊆ interior (solid b) ∧
      ∀ k : solid b ≃ₜ solid b, (∀ x : solid b, x.val ∉ W i → k x = x) →
        Carries k i.val.image i.val.image →
        ∃ s : ℝ ≃o ℝ, (∀ t, s (t+1) = s t+1) ∧
          ∀ (t : ℝ) (x : solid b), x.val = loop i.val t → (k x).val = loop i.val (s t) := by
    choose W hW using fun i : L => orientation_neighborhood i.val (hL.2.1 _ i.property)
      ((subset_iUnion₂_of_subset i.val i.property Subset.rfl).trans hLD)
    exact ⟨W, hW⟩
  have hqD (P : L) : (Q P).image ⊆ interior (solid b) :=
    (subset_iUnion₂_of_subset (Q P) (hQ P) Subset.rfl).trans hMD
  have hloc (P : L) := straighten b P.val (Q P) (U P ∩ W P) H
    (hL.2.1 _ P.property) (hM.2.1 _ (hQ P)) ((hU P).1.inter (hW P).1)
    (subset_inter (hU P).2.1 (hW P).2.1) (inter_subset_left.trans (hU P).2.2) (hqD P) Hbd (by
      intro x
      rw [Hval, ← hPQ P]
      exact h.injective.mem_set_image.symm)
  choose k T kout kcarry finT intT inUW aff using hloc
  have inU (i : L) := (inUW i).trans inter_subset_left
  obtain ⟨G, gU, gout⟩ := patch_homeomorphs H (fun P : L => Subtype.val ⁻¹' U P)
    (fun _ _ hn => (sep hn).preimage Subtype.val) k
    (fun i x hx => kout i x (fun H => hx H.1))
  have gbd : FixesBoundary G := by
    intro x hx
    rw [gout, Hbd x hx]
    rintro hmem
    obtain ⟨P, hP⟩ := mem_iUnion.mp hmem
    exact hx.2 ((hU P).2.2 hP)
  have gnear : PLNear G (carrier L) := by
    change PLNear G (⋃ P ∈ L, P.image)
    rw [biUnion_eq_iUnion]
    apply plNear_iUnion (T := T) _ _ finT intT (fun P => (inU P).trans (hU P).2.2)
    · intro P s hs
      obtain ⟨A, hA⟩ := aff P s hs
      refine ⟨A, fun x hx => ?_⟩
      rw [gU P (inU P (SimplicialComplex.convexHull_subset_space hs hx)), hA x hx]
    · exact fun i j hn => (sep hn).mono (inU i) (inU j)
  obtain ⟨g, gpl, gG⟩ := extend_marked_germ approx G
    ((finite_range (b : Fin 4 → R3)).isCompact_convexHull ℝ) (isCompact_carrier hL.1) gbd gnear
  have agree (P : L) (x : R3) (hx : x ∈ P.val.image) :
      ∃ x' : solid b, x'.val = x ∧ g x = (k P x').val := by
    have hmem := (hU P).2.1 hx
    let x' : solid b := ⟨x, interior_subset ((hU P).2.2 hmem)⟩
    exact ⟨x', rfl, (gG x' (mem_iUnion₂.mpr ⟨P, P.property, hx⟩)).trans
      (congrArg Subtype.val (gU P hmem))⟩
  have transfer {P : L} {R : PLKnot} (hcR : Submission.Lib.OrientedBraidClosure.Carries h
      (loop P.val) (loop R)) : Submission.Lib.OrientedBraidClosure.Carries g (loop P.val) (loop R) := by
    let c := (k P).trans H.symm
    have same : Carries H P.val.image (Q P).image := by
      intro x
      rw [Hval, ← hPQ P]
      exact h.injective.mem_set_image.symm
    have keep : Carries c P.val.image P.val.image := by
      intro x
      rw [same (c x)]
      change _ ↔ (H (H.symm (k P x))).val ∈ (Q P).image
      rw [H.apply_symm_apply]
      exact kcarry P x
    obtain ⟨s, hper, hclock⟩ := (hW P).2.2.2 c
      (fun x hx => H.symm_apply_eq.mpr (kout P x (fun H => hx H.2))) keep
    obtain ⟨q, hq, heq⟩ := hcR
    refine ⟨s.trans q, fun t => ?_, fun t => ?_⟩
    · change q (s (t+1)) = q (s t)+1
      rw [hper, hq]
    · obtain ⟨x, hx, hgx⟩ := agree P (loop P.val t) (range_loop _ ▸ mem_range_self t)
      have hkc : (k P x).val = h (loop P.val (s t)) := by
        rw [← hclock t x hx, ← Hval]
        exact congrArg Subtype.val (H.apply_symm_apply (k P x)).symm
      exact hgx.trans (hkc.trans (heq _))
  refine ⟨g, gpl, ?_, ?_⟩
  · intro P hP
    obtain ⟨R, hR, hr⟩ := hc.1 P hP
    exact ⟨R, hR, transfer (P := ⟨P,hP⟩) hr⟩
  · intro R hR
    obtain ⟨P, hP, hr⟩ := hc.2 R hR
    exact ⟨P, hP, transfer (P := ⟨P,hP⟩) hr⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening
