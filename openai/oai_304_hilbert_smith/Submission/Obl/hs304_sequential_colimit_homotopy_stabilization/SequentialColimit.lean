-- Developed on o086 by x0308; offered to o115 from commit 6411ba8.
import Submission.Obl.hs304_sequential_colimit_homotopy_stabilization.CompactStages
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Sequential colimits of closed embeddings

The canonical inclusions are closed embeddings. If the stages are T1, every
compact subset and every compact-source map occurs at a finite stage. Path
connectedness and simple connectivity also pass to the colimit.
-/

open CategoryTheory Limits Topology
universe u
namespace Submission.Obl.hs304_sequential_colimit_homotopy_stabilization

variable (F : ℕ ⥤ TopCat.{u})

lemma colimit_ι_comp (i j : ℕ) (h : i ≤ j) (x : F.obj i) :
    colimit.ι F j (F.map (homOfLE h) x) = colimit.ι F i x := by
  exact ConcreteCategory.congr_hom (colimit.w F (homOfLE h)) x

lemma colimit_ι_injective
    (hF : ∀ (i j : ℕ) (h : i ≤ j), Function.Injective (F.map (homOfLE h)))
    (i : ℕ) : Function.Injective (colimit.ι F i) := by
  intro x y h
  have hc := isColimitOfPreserves (forget TopCat) (colimit.isColimit F)
  obtain ⟨j, f, hxy⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' hc x y).mp h
  exact hF i j (leOfHom f) hxy

lemma colimit_ι_isClosedMap
    (hF : ∀ (i j : ℕ) (h : i ≤ j), IsClosedEmbedding (F.map (homOfLE h)))
    (i : ℕ) : IsClosedMap (colimit.ι F i) := by
  have hinj := colimit_ι_injective F (fun i j h => (hF i j h).injective)
  intro A hA
  apply (TopCat.isClosed_iff_of_isColimit (colimit.cocone F) (colimit.isColimit F) _).mpr
  intro j
  change IsClosed (colimit.ι F j ⁻¹' (colimit.ι F i '' A))
  obtain hij | hji := le_total i j
  · have heq : colimit.ι F j ⁻¹' (colimit.ι F i '' A) = F.map (homOfLE hij) '' A := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, hinj j ((colimit_ι_comp F i j hij x).trans hxy)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (colimit_ι_comp F i j hij x).symm⟩
    rw [heq]
    exact (hF i j hij).isClosedMap A hA
  · have heq : colimit.ι F j ⁻¹' (colimit.ι F i '' A) = F.map (homOfLE hji) ⁻¹' A := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        have h : x = F.map (homOfLE hji) y :=
          hinj i (hxy.trans (colimit_ι_comp F j i hji y).symm)
        change F.map (homOfLE hji) y ∈ A
        rwa [← h]
      · intro hy
        exact ⟨F.map (homOfLE hji) y, hy, colimit_ι_comp F j i hji y⟩
    rw [heq]
    exact hA.preimage (F.map (homOfLE hji)).hom.continuous

lemma colimit_ι_isClosedEmbedding
    (hF : ∀ (i j : ℕ) (h : i ≤ j), IsClosedEmbedding (F.map (homOfLE h)))
    (i : ℕ) : IsClosedEmbedding (colimit.ι F i) := by
  exact IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨(colimit.ι F i).hom.continuous,
      colimit_ι_injective F (fun i j h => (hF i j h).injective) i,
      colimit_ι_isClosedMap F hF i⟩

lemma colimit_t1Space [∀ n : ℕ, T1Space (F.obj n)]
    (hF : ∀ (i j : ℕ) (h : i ≤ j), Function.Injective (F.map (homOfLE h))) :
    T1Space (colimit F : TopCat.{u}) := by
  refine ⟨fun x => ?_⟩
  apply (TopCat.isClosed_iff_of_isColimit (colimit.cocone F) (colimit.isColimit F) _).mpr
  intro n
  change IsClosed (colimit.ι F n ⁻¹' {x})
  have hs : (colimit.ι F n ⁻¹' {x}).Subsingleton := by
    intro a ha b hb
    exact colimit_ι_injective F hF n (ha.trans hb.symm)
  exact hs.finite.isClosed

lemma compact_subset_colimit_stage [∀ n : ℕ, T1Space (F.obj n)]
    (hF : ∀ (i j : ℕ) (h : i ≤ j), IsClosedEmbedding (F.map (homOfLE h)))
    (K : Set (colimit F : TopCat.{u})) (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ Set.range (colimit.ι F n) := by
  let U : ℕ → Set (colimit F : TopCat.{u}) := fun n => Set.range (colimit.ι F n)
  have hemb := colimit_ι_isClosedEmbedding F hF
  have (n : ℕ) : T1Space (U n) := (hemb n).isEmbedding.toHomeomorph.t1Space
  apply compact_subset_stage U ?_ ?_ ?_ K hK
  · intro i j hij y hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨F.map (homOfLE hij) x, colimit_ι_comp F i j hij x⟩
  · intro x
    have hc := isColimitOfPreserves (forget TopCat) (colimit.isColimit F)
    obtain ⟨n, y, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
    exact ⟨n, Set.mem_range_self _⟩
  · intro A hA
    apply (TopCat.isClosed_iff_of_isColimit (colimit.cocone F) (colimit.isColimit F) _).mpr
    intro n
    exact (hA n).preimage (hemb n).isEmbedding.toHomeomorph.continuous

lemma compact_map_factors_colimit [∀ n : ℕ, T1Space (F.obj n)]
    (hF : ∀ (i j : ℕ) (h : i ≤ j), IsClosedEmbedding (F.map (homOfLE h)))
    {T : Type*} [TopologicalSpace T] [CompactSpace T] (f : C(T, (colimit F : TopCat.{u}))) :
    ∃ (n : ℕ) (g : C(T, F.obj n)), ∀ x : T, colimit.ι F n (g x) = f x := by
  classical
  obtain ⟨n, hn⟩ := compact_subset_colimit_stage F hF _ (isCompact_range f.continuous)
  have hf : ∀ x : T, ∃ y : F.obj n, colimit.ι F n y = f x :=
    fun x => hn (Set.mem_range_self x)
  choose g hg using hf
  have hcont : Continuous g := (colimit_ι_isClosedEmbedding F hF n).isEmbedding.continuous_iff.mpr
    (by convert f.continuous using 1; exact funext hg)
  exact ⟨n, ⟨g, hcont⟩, hg⟩

lemma compact_map_factors_colimit_after [∀ n : ℕ, T1Space (F.obj n)]
    (hF : ∀ (i j : ℕ) (h : i ≤ j), IsClosedEmbedding (F.map (homOfLE h)))
    {T : Type*} [TopologicalSpace T] [CompactSpace T] (f : C(T, (colimit F : TopCat.{u}))) (N : ℕ) :
    ∃ (n : ℕ) (_ : N ≤ n) (g : C(T, F.obj n)),
      ∀ x : T, colimit.ι F n (g x) = f x := by
  obtain ⟨m, g, hg⟩ := compact_map_factors_colimit F hF f
  refine ⟨max N m, le_max_left _ _, (F.map (homOfLE (le_max_right N m))).hom.comp g, ?_⟩
  intro x
  exact (colimit_ι_comp F m (max N m) (le_max_right N m) (g x)).trans (hg x)

lemma closedEmbedding_maps_of_step
    (hF : ∀ n : ℕ, IsClosedEmbedding (F.map (homOfLE (Nat.le_succ n))))
    (i j : ℕ) (h : i ≤ j) : IsClosedEmbedding (F.map (homOfLE h)) := by
  induction j, h using Nat.le_induction with
  | base =>
    have hid : F.map (homOfLE (le_refl i)) = 𝟙 _ := by simp
    rw [hid]
    exact IsClosedEmbedding.id
  | @succ j hij ih =>
    convert (hF j).comp ih using 1
    ext x
    exact ConcreteCategory.congr_hom (F.map_comp (homOfLE hij) (homOfLE (Nat.le_succ j))) x

lemma colimit_pathConnectedSpace [∀ n : ℕ, PathConnectedSpace (F.obj n)] :
    PathConnectedSpace (colimit F : TopCat.{u}) := by
  have hc := isColimitOfPreserves (forget TopCat) (colimit.isColimit F)
  refine ⟨⟨colimit.ι F 0 (Classical.choice (inferInstance : Nonempty (F.obj 0)))⟩, ?_⟩
  intro x y
  obtain ⟨n, x', y', rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ hc x y
  have hxy : @Joined (F.obj n) (F.obj n).str x' y' :=
    @PathConnectedSpace.joined (F.obj n) (F.obj n).str (inferInstance : PathConnectedSpace (F.obj n)) x' y'
  exact hxy.map (colimit.ι F n).hom.continuous

lemma colimit_simplyConnectedSpace [∀ n : ℕ, T1Space (F.obj n)]
    [∀ n : ℕ, SimplyConnectedSpace (F.obj n)]
    (hF : ∀ (i j : ℕ) (h : i ≤ j), IsClosedEmbedding (F.map (homOfLE h))) :
    SimplyConnectedSpace (colimit F : TopCat.{u}) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨colimit_pathConnectedSpace F, ?_⟩
  intro x p
  obtain ⟨n, g, hg⟩ := compact_map_factors_colimit F hF p.toContinuousMap
  let q : Path (g 0) (g 0) :=
    { toContinuousMap := g
      source' := rfl
      target' := colimit_ι_injective F (fun i j h => (hF i j h).injective) n
        ((hg 1).trans (p.target.trans (p.source.symm.trans (hg 0).symm))) }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic q (Path.refl (g 0))
  refine ⟨{ toContinuousMap := (colimit.ι F n).hom.comp H.toContinuousMap
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    exact (congrArg (colimit.ι F n) (H.apply_zero t)).trans (hg t)
  · intro t
    exact (congrArg (colimit.ι F n) (H.apply_one t)).trans ((hg 0).trans p.source)
  · intro t y hy
    exact (congrArg (colimit.ι F n) (H.eq_fst t hy)).trans (hg y)

end Submission.Obl.hs304_sequential_colimit_homotopy_stabilization
