-- From this LOT tree, o063/x0154, Submission/Obl/Piccirillo__matchCollaredSolidTori/Transport.lean.
import Submission.Lib.SquareTubeGeometry.Shrink

namespace Submission.Obl.Piccirillo__matchCollaredSolidTori

open LeanEval.KnotTheory Set Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
  Submission.Lib.SquareTubeGeometry

variable {D : Set R3}

/-- Paste a boundary-fixed self-homeomorphism of a closed set to the identity. -/
private theorem extend_of_fixesBoundary (closedD : IsClosed D) (h : D ≃ₜ D)
    (hfix : FixesBoundary h) :
    ∃ H : R3 ≃ₜ R3, ∀ x : D, H x.val = (h x).val := by
  classical
  let extend (u : D ≃ₜ D) : Equiv.Perm R3 := Equiv.Perm.ofSubtype u.toEquiv
  have cont (u : D ≃ₜ D) (hu : FixesBoundary u) : Continuous (extend u) := by
    have hin : ContinuousOn (extend u) D := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact (continuous_subtype_val.comp u.continuous).congr fun x =>
        (Equiv.Perm.ofSubtype_apply_coe u.toEquiv x).symm
    have hout : ContinuousOn (extend u) (interior D)ᶜ := by
      apply continuous_id.continuousOn.congr
      intro x hx
      by_cases hxD : x ∈ D
      · exact (Equiv.Perm.ofSubtype_apply_of_mem u.toEquiv hxD).trans
          (congrArg Subtype.val (hu ⟨x, hxD⟩ ⟨subset_closure hxD, hx⟩))
      · exact Equiv.Perm.ofSubtype_apply_of_not_mem u.toEquiv hxD
    have cover : D ∪ (interior D)ᶜ = univ :=
      eq_univ_of_forall fun x => (em (x ∈ interior D)).imp (fun hx => interior_subset hx) id
    exact continuousOn_univ.mp (cover ▸ hin.union_of_isClosed hout closedD isOpen_interior.isClosed_compl)
  let H : R3 ≃ₜ R3 :=
    { toEquiv := extend h
      continuous_toFun := cont h hfix
      continuous_invFun := cont h.symm fun x hx => h.symm_apply_eq.mpr (hfix x hx).symm }
  exact ⟨H, Equiv.Perm.ofSubtype_apply_coe h.toEquiv⟩

/-- Postcompose a chart with the ambient extension, transporting both of its sets. -/
theorem transport_chart (closedD : IsClosed D) (e : Chart D) (h : D ≃ₜ D)
    (hfix : FixesBoundary h) :
    ∃ n : Chart D, Carries h e.carrier n.carrier ∧ Carries h e.mark n.mark := by
  obtain ⟨H, hH⟩ := extend_of_fixesBoundary closedD h hfix
  have hD : MapsTo H D D := by
    intro x hx
    rw [hH ⟨x, hx⟩]
    exact (h ⟨x, hx⟩).property
  have hi : MapsTo H (interior D) (interior D) := by
    rw [mapsTo_iff_image_subset, H.image_interior]
    exact interior_mono hD.image_subset
  let n : Chart D :=
    { coord := e.coord.trans H.toOpenPartialHomeomorph
      definedOn := fun x hx => ⟨e.definedOn hx, trivial⟩
      inside := by
        rintro _ ⟨x, hx, rfl⟩
        exact hi (e.inside ⟨x, hx, rfl⟩) }
  have carries (A : Set R3) : Carries h (e.coord '' A) (n.coord '' A) := by
    have himage : n.coord '' A = H '' (e.coord '' A) := (image_image H e.coord A).symm
    intro x
    rw [himage, ← hH x]
    exact H.injective.mem_set_image.symm
  exact ⟨n, carries tube, carries core⟩

theorem mark_interior_carrier (e : Chart D) : e.mark ⊆ interior e.carrier :=
  core_inside_chartLevel e zero_lt_one le_rfl

theorem mark_subset_domain (e : Chart D) : e.mark ⊆ D :=
  (((mark_interior_carrier e).trans interior_subset).trans e.inside).trans interior_subset

/-- Carries determines its target as an ambient set when both targets lie in D. -/
theorem carries_target_unique {A B C : Set R3} (h : D ≃ₜ D)
    (hB : B ⊆ D) (hC : C ⊆ D) (hb : Carries h A B) (hc : Carries h A C) : B = C := by
  have agree (y : D) : y.val ∈ B ↔ y.val ∈ C := by
    obtain ⟨x, rfl⟩ := h.surjective y
    exact (hb x).symm.trans (hc x)
  exact Subset.antisymm (fun y hy => (agree ⟨y, hB hy⟩).mp hy)
    (fun y hy => (agree ⟨y, hC hy⟩).mpr hy)

/-- Shrink within a prescribed neighborhood and keep the open chart on the new tube. -/
theorem shrink_into (closedD : IsClosed D) (f : Chart D) {U : Set R3}
    (ho : IsOpen U) (hU : f.mark ⊆ U) :
    ∃ (t : Chart D) (s : D ≃ₜ D), t.carrier ⊆ U ∧ t.mark = f.mark ∧
      FixesBoundary s ∧ Carries s f.carrier t.carrier := by
  obtain ⟨a, ha, ha₁, hsmall⟩ := chartLevel_small f ho hU
  obtain ⟨s, hfix, hlevel, hpoints⟩ := shrink_chart f ha ha₁.le
  obtain ⟨t, hcarrier, hmark⟩ := transport_chart closedD f s hfix
  have hlevelD : chartLevel f a ⊆ D :=
    ((image_mono (sublevel_mono ha₁.le)).trans f.inside).trans interior_subset
  have eqlevel := carries_target_unique s (t.inside.trans interior_subset) hlevelD hcarrier hlevel
  have hkeep : Carries s f.mark f.mark := by
    intro x
    constructor
    · intro hx
      rwa [hpoints x hx]
    · intro hx
      simpa only [s.injective (hpoints (s x) hx)] using hx
  exact ⟨t, s, eqlevel.le.trans hsmall,
    carries_target_unique s (mark_subset_domain t) (mark_subset_domain f) hmark hkeep,
    hfix, hcarrier⟩

/-- Read a tube strictly inside another in the coordinates of the outer chart. -/
theorem nested_chart_in_model (n t : Chart D) (hnest : t.carrier ⊆ interior n.carrier)
    (hmark : t.mark = n.mark) :
    ∃ p : Chart tube, p.mark = core ∧ n.coord '' p.carrier = t.carrier := by
  have htarget : n.carrier ⊆ n.coord.target :=
    image_subset_iff.mpr fun _ hx => n.coord.map_source (n.definedOn hx)
  have hinterior : n.coord.symm '' interior n.carrier ⊆ interior tube := by
    apply interior_maximal _ (n.coord.symm.isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans htarget))
    calc
      n.coord.symm '' interior n.carrier ⊆ n.coord.symm '' n.carrier := image_mono interior_subset
      _ = tube := n.coord.symm_image_image_of_subset_source n.definedOn
  let p : Chart tube :=
    { coord := t.coord.trans n.coord.symm
      definedOn := fun x hx =>
        ⟨t.definedOn hx, htarget (interior_subset (hnest ⟨x, hx, rfl⟩))⟩
      inside := by
        rintro _ ⟨x, hx, rfl⟩
        exact hinterior ⟨t.coord x, hnest ⟨x, hx, rfl⟩, rfl⟩ }
  have himage (A : Set R3) : p.coord '' A = n.coord.symm '' (t.coord '' A) :=
    (image_image n.coord.symm t.coord A).symm
  refine ⟨p, ?_, ?_⟩
  · calc
      p.mark = n.coord.symm '' t.mark := himage core
      _ = n.coord.symm '' n.mark := congrArg _ hmark
      _ = core := n.coord.symm_image_image_of_subset_source (by
        rw [← sublevel_zero]
        exact (sublevel_mono zero_le_one).trans n.definedOn)
  · change n.coord '' (p.coord '' tube) = t.carrier
    rw [himage]
    exact n.coord.image_symm_image_of_subset_target (hnest.trans (interior_subset.trans htarget))

end Submission.Obl.Piccirillo__matchCollaredSolidTori
