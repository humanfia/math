-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/EmbeddingStability.lean.
-- Adapted from o150/x0392 at 715ed45, EmbeddingStability.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DisjointFaces

open Set Function Filter Topology Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- All originally disjoint pairs of closed face images stay disjoint under a sufficiently
small joint perturbation of a finite mesh. -/
theorem eventually_disjoint_images {Y T : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T]
    (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    (F : T → R3 → Y) (cf : Continuous (fun p : T × K.space => F p.1 p.2)) (b : T) :
    ∀ᶠ t in 𝓝 b, ∀ s ∈ K.faces, ∀ r ∈ K.faces,
      Disjoint (F b '' convexHull ℝ (s : Set R3)) (F b '' convexHull ℝ (r : Set R3)) →
      Disjoint (F t '' convexHull ℝ (s : Set R3)) (F t '' convexHull ℝ (r : Set R3)) := by
  have comp : IsCompact K.space := fin.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)
  have : CompactSpace K.space := isCompact_iff_compactSpace.mp comp
  let H (s : Finset R3) : Set K.space := Subtype.val ⁻¹' convexHull ℝ (s : Set R3)
  have ch (s : Finset R3) : IsCompact (H s) :=
    ((s.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val).isCompact
  apply fin.eventually_all.mpr
  intro s hs
  apply fin.eventually_all.mpr
  intro r hr
  by_cases dis : Disjoint (F b '' convexHull ℝ (s : Set R3)) (F b '' convexHull ℝ (r : Set R3))
  · let P := H s ×ˢ H r
    have cP : IsCompact P := (ch s).prod (ch r)
    let left (p : T × (K.space × K.space)) := F p.1 p.2.1
    let right (p : T × (K.space × K.space)) := F p.1 p.2.2
    have cl : Continuous left := cf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have cr : Continuous right := cf.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have avoid : ∀ᶠ t in 𝓝 b, ∀ z ∈ P, F t z.1 ≠ F t z.2 := by
      apply cP.eventually_forall_of_forall_eventually
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      apply (isClosed_eq cl cr).isOpen_compl.mem_nhds
      intro eq
      exact Set.disjoint_left.mp dis (mem_image_of_mem _ hx) ⟨y.val,hy,eq.symm⟩
    filter_upwards [avoid] with t h _
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact h (⟨x,K.convexHull_subset_space hs hx⟩,⟨y,K.convexHull_subset_space hr hy⟩) ⟨hx,hy⟩ eq.symm
  · exact Filter.Eventually.of_forall fun _ h => False.elim (dis h)

/-- A small affine perturbation introduces collisions only between pairs of faces that
already had distinct coincident source points. In particular an entire protected collar
of faces remains free of collisions with any part of the disk. -/
theorem eventually_collisions_subset {Y T : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T]
    {q : Y → R3} (hq : IsLocallyInjective q) (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    (F : T → R3 → Y) (cf : Continuous (fun p : T × K.space => F p.1 p.2))
    (aff : ∀ t s, s ∈ K.faces → ∃ A : R3 →ᵃ[ℝ] R3, EqOn (q ∘ F t) A (convexHull ℝ (s : Set R3)))
    (b : T) : ∀ᶠ t in 𝓝 b, ∀ s ∈ K.faces, ∀ r ∈ K.faces, collides (F t) s r → collides (F b) s r := by
  filter_upwards [eventually_disjoint_images K fin F cf b] with t keep
  intro s hs r hr hit
  have ct : ContinuousOn (F t) K.space :=
    continuousOn_iff_continuous_domRestrict.mpr (cf.comp (continuous_const.prodMk continuous_id))
  obtain ⟨u,hu,us,v,hv,vr,uv,meet⟩ := collides_disjoint_subfaces hq K _ ct (aff t) hs hr hit
  have origin := not_disjoint_iff_nonempty_inter.mp (fun sep => not_disjoint_iff_nonempty_inter.mpr meet
    (keep u hu v hv sep))
  obtain ⟨_,⟨x,hx,rfl⟩,y,hy,eq⟩ := origin
  refine ⟨x,convexHull_mono (Finset.coe_subset.mpr us) hx,y,convexHull_mono (Finset.coe_subset.mpr vr) hy,
    ?_,eq.symm⟩
  rintro rfl
  have inter := K.inter_subset_convexHull hu hv ⟨hx,hy⟩
  have dj : Disjoint (u : Set R3) (v : Set R3) := Finset.disjoint_coe.mpr uv
  simp [Set.disjoint_iff_inter_eq_empty.mp dj] at inter

/-- Injectivity is an open condition for families with affine physical coordinates on a
fixed mesh, even when the physical coordinate projection has several sheets. -/
theorem eventually_injective {Y T : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T]
    {q : Y → R3} (hq : IsLocallyInjective q) (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    (F : T → R3 → Y) (cf : Continuous (fun p : T × K.space => F p.1 p.2))
    (aff : ∀ t s, s ∈ K.faces → ∃ A : R3 →ᵃ[ℝ] R3, EqOn (q ∘ F t) A (convexHull ℝ (s : Set R3)))
    (b : T) (inj : InjOn (F b) K.space) : ∀ᶠ t in 𝓝 b, InjOn (F t) K.space := by
  filter_upwards [eventually_collisions_subset hq K fin F cf aff b] with t keep
  intro x hx y hy eq
  by_contra ne
  obtain ⟨s,hs,hx⟩ := K.mem_space_iff.mp hx
  obtain ⟨r,hr,hy⟩ := K.mem_space_iff.mp hy
  obtain ⟨z,hz,w,hw,hn,same⟩ := keep s hs r hr ⟨x,hx,y,hy,ne,eq⟩
  exact hn (inj (K.convexHull_subset_space hs hz) (K.convexHull_subset_space hr hw) same)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
