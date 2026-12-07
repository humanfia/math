-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Level.lean.
import Submission.Lib.TorusRegions

/-! Restrict shell coordinates to the closed region above an intermediate level. -/

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Topology Submission.Lib.TorusRegions

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]

/-- A vertical segment disjoint from the intermediate level lies wholly on
one side of its image frontier. The bottom and top endpoints select the sides. -/
private theorem upper_levels {P : Set X} (e : unitInterval × A → X)
    (he : IsEmbedding e) {c : unitInterval} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hlevel : range (fun a => e (c, a)) = frontier P)
    (h₀ : ∀ a, e (0, a) ∈ interior P) (h₁ : ∀ a, e (1, a) ∉ interior P)
    (t : unitInterval) (a : A) : e (t, a) ∉ interior P ↔ c ≤ t := by
  let f (s : unitInterval) := e (s, a)
  have hf : Continuous f := he.continuous.comp (continuous_id.prodMk continuous_const)
  have side {J : Set unitInterval} (hJ : IsPreconnected J) (hc : c ∉ J) :
      f '' J ⊆ interior P ∨ f '' J ⊆ interior Pᶜ := by
    apply (hJ.image f hf.continuousOn).subset_or_subset isOpen_interior isOpen_interior
      (Set.disjoint_left.mpr (fun _ h hi => (interior_subset (s := Pᶜ) hi) (interior_subset h)))
    rw [← compl_frontier_eq_union_interior]
    rintro _ ⟨s, hs, rfl⟩ hm
    obtain ⟨b, hb⟩ := hlevel ▸ hm
    have heq : (c, b) = (s, a) := he.injective hb
    have hcs : c = s := congrArg Prod.fst heq
    exact hc (hcs.symm ▸ hs)
  rcases lt_trichotomy t c with ht | rfl | ht
  · have hh := (side isPreconnected_Iio (lt_irrefl c)).resolve_right (fun h =>
      interior_subset (h (mem_image_of_mem _ hc₀)) (interior_subset (h₀ a)))
    exact iff_of_false (not_not_intro (hh (mem_image_of_mem _ ht))) ht.not_ge
  · have hm : e (t, a) ∈ frontier P := hlevel ▸ mem_range_self a
    exact iff_of_true hm.2 le_rfl
  · have hh := (side isPreconnected_Ioi (lt_irrefl c)).resolve_left (fun h =>
      h₁ a (h (mem_image_of_mem _ hc₁)))
    exact iff_of_true (fun hi => interior_subset (hh (mem_image_of_mem _ ht)) (interior_subset hi))
      ht.le

/-- Given shell coordinates with the inner frontier at a single intermediate
level, the upper closed subcylinder parametrizes exactly the requested region. -/
theorem boundaryProduct_of_level {Q P N : Set X} (hQP : Q ⊆ interior P)
    (hPN : P ⊆ interior N) (e : unitInterval × A → X) (he : IsEmbedding e)
    (hshell : range e = N \ interior Q)
    (h₀ : ∀ a, e (0, a) ∈ interior P)
    (h₁ : range (fun a => e (1, a)) = frontier N) {c : unitInterval}
    (hc₀ : 0 < c) (hc₁ : c < 1)
    (hlevel : range (fun a => e (c, a)) = frontier P) : HasBoundaryProduct P N := by
  have hside := upper_levels e he hc₀ hc₁ hlevel h₀ (fun a ha =>
    (show e (1, a) ∈ frontier N from h₁ ▸ mem_range_self a).2 (hPN (interior_subset ha)))
  let g := (iccHomeoI (c : ℝ) 1 hc₁).symm
  let j (t : unitInterval) : unitInterval := Set.inclusion (Icc_subset_Icc_left c.2.1) (g t)
  have hj : IsEmbedding j :=
    ((continuous_inclusion (Icc_subset_Icc_left (b := (1 : ℝ)) c.2.1)).comp g.continuous).isClosedEmbedding
      ((Set.inclusion_injective (Icc_subset_Icc_left (b := (1 : ℝ)) c.2.1)).comp g.injective) |>.isEmbedding
  have hj₀ : j 0 = c := Subtype.ext (by
    change (((iccHomeoI (c : ℝ) 1 hc₁).symm 0).val : ℝ) = _
    simp [iccHomeoI_symm_apply_coe])
  have hj₁ : j 1 = 1 := Subtype.ext (by
    change (((iccHomeoI (c : ℝ) 1 hc₁).symm 1).val : ℝ) = _
    simp [iccHomeoI_symm_apply_coe])
  let u (q : unitInterval × A) := e (j q.1, q.2)
  have hu : IsEmbedding u := he.comp (hj.prodMap IsEmbedding.id)
  have hur : range u = N \ interior P := by
    ext x
    constructor
    · rintro ⟨⟨t,a⟩, rfl⟩
      exact ⟨(show e (j t,a) ∈ N \ interior Q from hshell ▸ mem_range_self _).1,
        (hside _ _).mpr (g t).property.1⟩
    · rintro ⟨hx, hp⟩
      have hx' : x ∈ N \ interior Q := ⟨hx, fun hq => hp (hQP (interior_subset hq))⟩
      obtain ⟨⟨t,a⟩,rfl⟩ := hshell ▸ hx'
      let s : Icc (c : ℝ) 1 := ⟨t, (hside t a).mp hp, t.2.2⟩
      refine ⟨(g.symm s, a), ?_⟩
      have hjs : j (g.symm s) = t := Subtype.ext (congrArg (fun z : Icc (c : ℝ) 1 => z.val) (g.apply_symm_apply s))
      change e (j (g.symm s), a) = _
      rw [hjs]
  let k := hu.toHomeomorph.trans (Homeomorph.setCongr hur)
  let v := (he.comp (isEmbedding_prodMkRight c)).toHomeomorph.trans (Homeomorph.setCongr hlevel)
  let H := ((Homeomorph.refl unitInterval).prodCongr v.symm).trans k
  have end_range (t : unitInterval) :
      range (fun x => (H (t, x)).val) = range (fun a => e (j t, a)) :=
    v.symm.surjective.range_comp (fun a => e (j t, a))
  exact ⟨H, by rw [end_range, hj₀, hlevel], by rw [end_range, hj₁, h₁]⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
