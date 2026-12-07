-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/RelativePlacement.lean.
-- Adapted from o150/x0392 at 715ed45, RelativePlacement.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.VertexFamilies
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.CompactLifts
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.EmbeddingStability

open Set Function Filter Topology Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- All sufficiently small, independently prescribed vertex motions of a lifted embedded
mesh are realized by embedded affine lifts. Faces with fixed vertices are fixed pointwise.
The projection to physical three-space may identify unrelated sheets. -/
theorem relative_vertex_placement {Y T : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T]
    {q : Y → R3} (hq : IsLocalHomeomorph q) (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    (f : R3 → Y) (cf : ContinuousOn f K.space) (inj : InjOn f K.space)
    (old : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn (q ∘ f) A (convexHull ℝ (s : Set R3)))
    (v : T → R3 → R3) (cv : ∀ i ∈ K.vertices, Continuous (fun t => v t i))
    (b : T) (start : EqOn (v b) (q ∘ f) K.vertices) :
    ∃ U : Set T, IsOpen U ∧ b ∈ U ∧ ∃ F : T → R3 → Y,
      ContinuousOn (fun p : T × K.space => F p.1 p.2) (U ×ˢ univ) ∧
      ∀ t ∈ U, InjOn (F t) K.space ∧ ∀ s ∈ K.faces,
        (∃ A : R3 →ᵃ[ℝ] R3, EqOn (q ∘ F t) A (convexHull ℝ (s : Set R3)) ∧ EqOn A (v t) (s : Set R3)) ∧
        (EqOn (v t) (q ∘ f) (s : Set R3) → EqOn (F t) f (convexHull ℝ (s : Set R3))) := by
  classical
  have : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (fin.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ))
  obtain ⟨g,cg,form⟩ := interpolate_family K fin v cv
  have same (t : T) (s) (hs : s ∈ K.faces) (fix : EqOn (v t) (q ∘ f) (s : Set R3)) :
      EqOn (g t) (q ∘ f) (convexHull ℝ (s : Set R3)) := by
    obtain ⟨A,fa⟩ := old s hs
    obtain ⟨B,fb,fv⟩ := form t s hs
    exact agree_on_fixed_face fa fb fv fix
  have initial (x : K.space) : g b x = q (f x) := by
    obtain ⟨s,hs,hx⟩ := K.mem_space_iff.mp x.2
    exact same b s hs (start.mono (fun z hz => K.vertices_eq.symm ▸ mem_iUnion₂.mpr ⟨s,hs,hz⟩)) hx
  obtain ⟨S,os,bs,L,cl,hl⟩ := lift_near_compact_map q hq (K.space.domRestrict f)
    (continuousOn_iff_continuous_domRestrict.mp cf) b (fun p : T × K.space => g p.1 p.2) cg initial
  let F (t : T) (x : R3) := if hx : x ∈ K.space then L (t,⟨x,hx⟩) else f x
  have val (t : T) (x : K.space) : F t x = L (t,x) := dite_eq_left x.2
  have reg : ContinuousOn (fun p : T × K.space => F p.1 p.2) (S ×ˢ univ) :=
    cl.congr (fun p _ => val p.1 p.2)
  have proj (t : T) (ht : t ∈ S) {x : R3} (hx : x ∈ K.space) : q (F t x) = g t x :=
    (congrArg q (val t ⟨x,hx⟩)).trans (hl t ht ⟨x,hx⟩).1
  have fix (t : T) (ht : t ∈ S) {x : R3} (hx : x ∈ K.space) (he : g t x = q (f x)) : F t x = f x :=
    (val t ⟨x,hx⟩).trans ((hl t ht ⟨x,hx⟩).2 he)
  have affine (t : T) (ht : t ∈ S) (s) (hs : s ∈ K.faces) :
      ∃ A : R3 →ᵃ[ℝ] R3, EqOn (q ∘ F t) A (convexHull ℝ (s : Set R3)) ∧ EqOn A (v t) (s : Set R3) := by
    obtain ⟨A,ha,hv⟩ := form t s hs
    exact ⟨A,fun x hx => (proj t ht (K.convexHull_subset_space hs hx)).trans (ha hx),hv⟩
  let b' : S := ⟨b,bs⟩
  have emb : ∀ᶠ t : S in 𝓝 b', InjOn (F t.val) K.space := by
    apply eventually_injective hq.isLocallyInjective K fin (fun t : S => F t.val) _ _ b'
    · intro x hx y hy eq
      exact inj hx hy ((fix b bs hx (initial ⟨x,hx⟩)).symm.trans
        (eq.trans (fix b bs hy (initial ⟨y,hy⟩))))
    · exact reg.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun p => ⟨p.1.2,trivial⟩)
    · intro t s hs
      obtain ⟨A,ha,_⟩ := affine t t.2 s hs
      exact ⟨A,ha⟩
  obtain ⟨W,wi,ow,bw⟩ := mem_nhds_iff.mp emb
  let U := Subtype.val '' W
  have us : U ⊆ S := image_subset_iff.mpr (fun t _ => t.2)
  refine ⟨U,os.isOpenEmbedding_subtypeVal.isOpenMap W ow,⟨b',bw,rfl⟩,F,reg.mono (Set.prod_mono us Subset.rfl),?_⟩
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨wi ht,fun s hs => ⟨affine t t.2 s hs,?_⟩⟩
  exact fun fixed x hx => fix t t.2 (K.convexHull_subset_space hs hx) (same t s hs fixed hx)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
