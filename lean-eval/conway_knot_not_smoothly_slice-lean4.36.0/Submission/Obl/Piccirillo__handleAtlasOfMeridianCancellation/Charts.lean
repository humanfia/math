import Submission.Lib.MarkedHandles
import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Coordinates

/-! Comparison of charts over an open cover of the ordinary zero-handle. -/

namespace Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation

open Set Function Filter Topology
open Submission.Lib.KnotTrace Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped ContDiff Topology

variable {E F G B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The image of a chart is open in the presented subset. -/
structure Chart (U : Set E) (T : Set F) (f : E → F) : Prop where
  maps : MapsTo f U T
  embedding : IsOpenEmbedding maps.restrict
  regular : ∀ x ∈ U, RegularAt f x

namespace Chart

variable {U : Set E} {T : Set F} {f : E → F}

theorem of_trace {T : Set TraceSpace} {c : E → TraceSpace} (hu : IsOpen U)
    (hc : IsChartOn U c) (hm : MapsTo c U T)
    (ho : IsOpen (Subtype.val ⁻¹' (c '' U) : Set T)) : Chart U T c := by
  refine ⟨hm, ⟨hc.2.1.codRestrict _ _, ?_⟩, fun x hx => ?_⟩
  · rwa [MapsTo.range_restrict]
  · exact ⟨hc.1.contDiffAt (hu.mem_nhds hx), hc.2.2 x hx⟩

theorem injOn (c : Chart U T f) : InjOn f U := fun x hx y hy h =>
  congrArg Subtype.val (c.embedding.injective (show c.maps.restrict _ _ _ ⟨x,hx⟩ =
    c.maps.restrict _ _ _ ⟨y,hy⟩ from Subtype.ext h))

theorem image_open (c : Chart U T f) : IsOpen (Subtype.val ⁻¹' (f '' U) : Set T) := by
  rw [← MapsTo.range_restrict f U T c.maps]
  exact c.embedding.isOpen_range

theorem trace {T : Set TraceSpace} {f : E → TraceSpace} (c : Chart U T f) : IsChartOn U f :=
  ⟨fun x hx => (c.regular x hx).smooth.contDiffWithinAt,
    IsEmbedding.subtypeVal.comp c.embedding.isEmbedding, fun x hx => (c.regular x hx).inj⟩

theorem comp {V : Set G} {g : F → G} (d : Chart T V g) (c : Chart U T f) :
    Chart U V (g ∘ f) :=
  ⟨d.maps.comp c.maps, d.embedding.comp c.embedding,
    fun x hx => (d.regular _ (c.maps hx)).comp (c.regular x hx)⟩

end Chart

/-- Smoothness of both directions of a partial homeomorphism between open sets. -/
structure SmoothChart (e : OpenPartialHomeomorph E F) : Prop where
  forward : ContDiffOn ℝ ∞ e e.source
  backward : ContDiffOn ℝ ∞ e.symm e.target

namespace SmoothChart

variable {e : OpenPartialHomeomorph E F}

theorem symm (h : SmoothChart e) : SmoothChart e.symm := ⟨h.backward, h.forward⟩

theorem regular (h : SmoothChart e) {x : E} (hx : x ∈ e.source) : RegularAt e x :=
  regularAt_of_leftInverse (h.forward.contDiffAt (e.open_source.mem_nhds hx))
    ((h.backward.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp))
    (Filter.mem_of_superset (e.open_source.mem_nhds hx) fun _ hy => e.left_inv hy)

theorem chart (h : SmoothChart e) {U : Set F} (hu : e.target ⊆ U) :
    Chart e.source U e := by
  have hm : MapsTo e e.source U := fun _ hx => hu (e.map_source hx)
  refine ⟨hm, ⟨e.isOpenEmbedding_restrict.isEmbedding.codRestrict _ _, ?_⟩,
    fun _ hx => h.regular hx⟩
  rw [MapsTo.range_restrict _ _ _ hm, e.image_source_eq_target]
  exact e.open_target.preimage continuous_subtype_val

end SmoothChart

/-- If two parameter charts agree on precisely the same overlaps as a two-chart open
cover of U, they glue to a chart on U. Each old parametrization is recovered exactly. -/
theorem glue_charts {U : Set B} {T : Set G} (e : OpenPartialHomeomorph E B)
    (d : OpenPartialHomeomorph F B) (he : SmoothChart e) (hd : SmoothChart d)
    (cover : U = e.target ∪ d.target)
    {b : E → G} {h : F → G} (bc : Chart e.source T b) (hc : Chart d.source T h)
    (compat : ∀ a ∈ e.source, ∀ p ∈ d.source, b a = h p ↔ e a = d p) :
    ∃ m : B → G, Chart U T m ∧ EqOn (m ∘ e) b e.source ∧ EqOn (m ∘ d) h d.source := by
  classical
  let m (x : B) := if x ∈ e.target then b (e.symm x) else h (d.symm x)
  have me : EqOn m (b ∘ e.symm) e.target := fun x hx => ite_eq_left hx
  have md : EqOn m (h ∘ d.symm) d.target := by
    intro x hx
    by_cases hx' : x ∈ e.target
    · rw [me hx']
      exact (compat _ (e.map_target hx') _ (d.map_target hx)).mpr
        ((e.right_inv hx').trans (d.right_inv hx).symm)
    · exact ite_eq_right hx'
  have mb : EqOn (m ∘ e) b e.source := fun x hx => by
    simp only [comp_apply, me (e.map_source hx), e.left_inv hx]
  have mh : EqOn (m ∘ d) h d.source := fun x hx => by
    simp only [comp_apply, md (d.map_source hx), d.left_inv hx]
  have casesU (x : B) (hx : x ∈ U) :
      (∃ a ∈ e.source, e a = x) ∨ ∃ p ∈ d.source, d p = x := by
    rwa [cover, ← e.image_source_eq_target, ← d.image_source_eq_target] at hx
  have mm : MapsTo m U T := by
    intro x hx
    rcases casesU x hx with ⟨a,ha,rfl⟩ | ⟨p,hp,rfl⟩
    · rw [show m (e a) = b a from mb ha]
      exact bc.maps ha
    · rw [show m (d p) = h p from mh hp]
      exact hc.maps hp
  have inj : InjOn m U := by
    intro x hx y hy heq
    rcases casesU x hx with ⟨a,ha,rfl⟩ | ⟨p,hp,rfl⟩ <;>
      rcases casesU y hy with ⟨a',ha',rfl⟩ | ⟨p',hp',rfl⟩
    · exact congrArg e (bc.injOn ha ha' ((mb ha).symm.trans (heq.trans (mb ha'))))
    · exact (compat a ha p' hp').mp ((mb ha).symm.trans (heq.trans (mh hp')))
    · exact ((compat a' ha' p hp).mp ((mb ha').symm.trans (heq.symm.trans (mh hp)))).symm
    · exact congrArg d (hc.injOn hp hp' ((mh hp).symm.trans (heq.trans (mh hp'))))
  have reg : ∀ x ∈ U, RegularAt m x := by
    rw [cover]
    rintro x (hx | hx)
    · exact ((bc.regular _ (e.map_target hx)).comp (he.symm.regular hx)).congr
        (Filter.mem_of_superset (e.open_target.mem_nhds hx) me)
    · exact ((hc.regular _ (d.map_target hx)).comp (hd.symm.regular hx)).congr
        (Filter.mem_of_superset (d.open_target.mem_nhds hx) md)
  refine ⟨m, ⟨mm, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_, reg⟩, mb, mh⟩
  · exact ContinuousOn.mapsToRestrict (fun x hx => (reg x hx).smooth.continuousAt.continuousWithinAt) mm
  · exact fun x y heq => Subtype.ext (inj x.2 y.2 (congrArg Subtype.val heq))
  · let ec := he.chart (show e.target ⊆ U from cover ▸ subset_union_left)
    let dc := hd.chart (show d.target ⊆ U from cover ▸ subset_union_right)
    intro S hs
    have eq : mm.restrict '' S = bc.maps.restrict '' (ec.maps.restrict ⁻¹' S) ∪
        hc.maps.restrict '' (dc.maps.restrict ⁻¹' S) := by
      ext z
      constructor
      · rintro ⟨⟨x,hx⟩, hS, rfl⟩
        rcases casesU x hx with ⟨a,ha,rfl⟩ | ⟨p,hp,rfl⟩
        · exact Or.inl ⟨⟨a,ha⟩, hS, Subtype.ext (mb ha).symm⟩
        · exact Or.inr ⟨⟨p,hp⟩, hS, Subtype.ext (mh hp).symm⟩
      · rintro (⟨a,ha,rfl⟩ | ⟨p,hp,rfl⟩)
        · exact ⟨ec.maps.restrict _ _ _ a, ha, Subtype.ext (mb a.2)⟩
        · exact ⟨dc.maps.restrict _ _ _ p, hp, Subtype.ext (mh p.2)⟩
    rw [eq]
    exact (bc.embedding.isOpenMap _ (hs.preimage ec.embedding.continuous)).union
      (hc.embedding.isOpenMap _ (hs.preimage dc.embedding.continuous))

end Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation
