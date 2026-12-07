-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/BandPlacement/FiniteRegions.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/BandPlacement/FiniteRegions.lean.
-- Adapted from o030/x0078, branch x0056 at 73d5bfa, Submission/Lib/SpatialBandWindows/FiniteRegions.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.BandPlacement.Regions

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.BandPlacement
open Submission.Lib

open LeanEval.KnotTheory Set Filter Function Metric
open Submission.Lib.KnotTrace
open scoped Topology ContDiff unitInterval

variable {ι : Type*} [Finite ι] {K : Set Plane} {O : Set R3}

private theorem ambient_refl {P : Type*} (O : Set R3) (K : Set P) (f : P → R3) :
    AmbientCarries O K f f := by
  let H : AmbientIsotopy := ⟨fun _ x => x,fun _ x => x,contDiff_snd,contDiff_snd,
    fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  exact ⟨H,fun _ _ _ => rfl,fun _ _ => rfl⟩

private theorem assemble_regions {f g : ι → Plane → R3}
    (moves : ∀ i, ∃ H : AmbientIsotopy, (∀ t, EqOn (H.H t) id Oᶜ) ∧
      (∀ x ∈ K, H.H 1 (f i x) = g i x) ∧ ∀ j, j ≠ i → ∀ x ∈ K,
      H.H 1 (f j x) = f j x ∧ H.H 1 (g j x) = g j x) :
    AmbientCarries O (univ ×ˢ K) (fun z : ι × Plane => f z.1 z.2) (fun z : ι × Plane => g z.1 z.2) := by
  classical
  let := Fintype.ofFinite ι
  let part (s : Finset ι) (p : ι × Plane) := if p.1 ∈ s then g p.1 p.2 else f p.1 p.2
  have step (s : Finset ι) : AmbientCarries O (univ ×ˢ K) (fun z : ι × Plane => f z.1 z.2) (part s) := by
    induction s using Finset.induction_on with
    | empty => simpa [part,uncurry] using ambient_refl O (univ ×ˢ K) (fun z : ι × Plane => f z.1 z.2)
    | @insert i s hi prev =>
      apply prev.trans
      obtain ⟨H,hfix,hmove,rest⟩ := moves i
      refine ⟨H,hfix,?_⟩
      rintro ⟨j,x⟩ ⟨_,hx⟩
      by_cases eq : j = i
      · subst j; simpa [part,hi] using hmove x hx
      · by_cases hj : j ∈ s
        · simpa [part,eq,hj] using (rest j eq x hx).2
        · simpa [part,eq,hj] using (rest j eq x hx).1
  simpa [part,uncurry] using step Finset.univ

private def linearDisk (a : R3) (A : Plane →L[ℝ] R3) (r : ℝ) (x : Plane) :=
  a + r • A x

private theorem linearDisk_inside (ck : IsCompact K) (a : R3) (A : Plane →L[ℝ] R3)
    {V : Set R3} (op : IsOpen V) (ha : a ∈ V) :
    ∀ᶠ r : ℝ in 𝓝 0, MapsTo (linearDisk a A r) K V := by
  have c : Continuous (fun z : ℝ × Plane => linearDisk a A z.1 z.2) := by
    unfold linearDisk
    fun_prop
  exact ck.eventually_forall_of_forall_eventually fun x _ =>
    (op.preimage c).mem_nhds (by simpa [linearDisk] using ha)

/-- Straighten any finite disjoint collection of marked star-shaped patches at
a common scale by one ambient isotopy supported in their given neighborhood. -/
theorem flatten_region_family (ck : IsCompact K) (zK : 0 ∈ K)
    (radial : ∀ r ∈ Icc (0:ℝ) 1, ∀ x ∈ K, r • x ∈ K)
    (f : ι → Plane → R3) (sm : ∀ i, ContDiff ℝ ∞ (f i))
    (inj : ∀ i, InjOn (f i) K) (imm : ∀ i, ∀ x ∈ K, Injective (fderiv ℝ (f i) x))
    (dis : Pairwise fun i j => Disjoint (f i '' K) (f j '' K))
    (op : IsOpen O) (incl : ∀ i, MapsTo (f i) K O) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), AmbientCarries O (univ ×ˢ K) (fun z : ι × Plane => f z.1 z.2)
      (fun p => f p.1 0 + r • fderiv ℝ (f p.1) 0 p.2) := by
  let g (r : ℝ) (i : ι) := linearDisk (f i 0) (fderiv ℝ (f i) 0) r
  suffices ∀ i : ι, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ H : AmbientIsotopy,
      (∀ t, EqOn (H.H t) id Oᶜ) ∧ (∀ x ∈ K, H.H 1 (f i x) = g r i x) ∧
      ∀ j, j ≠ i → ∀ x ∈ K, H.H 1 (f j x) = f j x ∧ H.H 1 (g r j x) = g r j x from
    (eventually_all.mpr this).mono fun r moves => assemble_regions moves
  intro i
  let others := ⋃ j : {j : ι // j ≠ i}, f j.val '' K
  have cl (j : ι) := (ck.image (sm j).continuous).isClosed
  have co : IsClosed others := isClosed_iUnion_of_finite fun j => cl j.val
  obtain ⟨U,V,oU,oV,ui,vo,uv⟩ := normal_separation (cl i) co
    (disjoint_iUnion_right.mpr fun j => dis j.property.symm)
  have other (j : {j : ι // j ≠ i}) : f j.val '' K ⊆ V :=
    (subset_iUnion (fun j : {j : ι // j ≠ i} => f j.val '' K) j).trans vo
  have near (j : {j : ι // j ≠ i}) := linearDisk_inside ck _ (fderiv ℝ (f j.val) 0) oV
    (other j (mem_image_of_mem _ zK))
  have flat := flatten_marked_region ck zK radial (sm i) (inj i) (imm i) (oU.inter op)
    (fun x hx => ⟨ui (mem_image_of_mem _ hx),incl i hx⟩)
  filter_upwards [flat,nhdsWithin_le_nhds (eventually_all.mpr near)] with r hr hn
  obtain ⟨H,fix,move⟩ := hr
  refine ⟨H,fun t x hx => fix t (fun h => hx h.2),move,fun j hj x hx => ?_⟩
  have fixed {y : R3} (yV : y ∈ V) := fix 1 (show y ∉ U ∩ O from fun h => disjoint_left.mp uv h.1 yV)
  exact ⟨fixed (other ⟨j,hj⟩ (mem_image_of_mem _ hx)),fixed (hn ⟨j,hj⟩ hx)⟩

/-- Move small marked disks along individual center paths. Each path is free
to meet the other paths away from their endpoints. -/
theorem move_region_family (ck : IsCompact K) (op : IsOpen O)
    (a b : ι → R3) (A B : ι → Plane →L[ℝ] R3) (hA : ∀ i, Injective (A i))
    (hB : ∀ i, Injective (B i)) (p : ∀ i, Path (a i) (b i))
    (inside : ∀ i t, p i t ∈ O)
    (clear : ∀ i j, j ≠ i → ∀ t, p i t ≠ a j ∧ p i t ≠ b j) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), AmbientCarries O (univ ×ˢ K)
      (fun z => a z.1 + r • A z.1 z.2) (fun z => b z.1 + r • B z.1 z.2) := by
  let f (r : ℝ) (i : ι) := linearDisk (a i) (A i) r
  let g (r : ℝ) (i : ι) := linearDisk (b i) (B i) r
  suffices ∀ i : ι, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ H : AmbientIsotopy,
      (∀ t, EqOn (H.H t) id Oᶜ) ∧ (∀ x ∈ K, H.H 1 (f r i x) = g r i x) ∧
      ∀ j, j ≠ i → ∀ x ∈ K, H.H 1 (f r j x) = f r j x ∧ H.H 1 (g r j x) = g r j x from
    (eventually_all.mpr this).mono fun r moves => assemble_regions moves
  intro i
  let other := ⋃ j : {j : ι // j ≠ i}, ({a j.val,b j.val} : Set R3)
  have co : IsClosed other := isClosed_iUnion_of_finite fun j => ((finite_singleton (b j.val)).insert (a j.val)).isClosed
  have dj : Disjoint (range (p i)) other := by
    apply disjoint_iUnion_right.mpr
    intro j
    apply disjoint_left.mpr
    rintro _ ⟨t,rfl⟩ e
    simp only [mem_insert_iff,mem_singleton_iff,(clear i j j.2 t).1,(clear i j j.2 t).2,or_self] at e
  obtain ⟨U,V,oU,oV,ui,vo,uv⟩ := normal_separation (isCompact_range (p i).continuous).isClosed co dj
  have inV (j : {j : ι // j ≠ i}) : ({a j.val,b j.val} : Set R3) ⊆ V :=
    (subset_iUnion (fun j : {j : ι // j ≠ i} => ({a j.val,b j.val} : Set R3)) j).trans vo
  have near (j : {j : ι // j ≠ i}) := (linearDisk_inside ck (a j.val) (A j.val) oV (inV j (by simp))).and
    (linearDisk_inside ck (b j.val) (B j.val) oV (inV j (by simp)))
  have path : JoinedIn (U ∩ O) (a i) (b i) := ⟨p i,fun t => ⟨ui (mem_range_self t),inside i t⟩⟩
  have move := move_small_frames ck (oU.inter op) path (hA i) (hB i)
  filter_upwards [move,nhdsWithin_le_nhds (eventually_all.mpr near)] with r hr hn
  obtain ⟨H,fix,target⟩ := hr
  refine ⟨H,fun t x hx => fix t (fun h => hx h.2),target,fun j hj x hx => ?_⟩
  have fixed {y : R3} (yV : y ∈ V) := fix 1 (show y ∉ U ∩ O from fun h => disjoint_left.mp uv h.1 yV)
  exact ⟨fixed ((hn ⟨j,hj⟩).1 hx),fixed ((hn ⟨j,hj⟩).2 hx)⟩

private theorem endpoint_paths (a b : ι → R3) (ha : Injective a) (hb : Injective b)
    (sep : ∀ i j, a i ≠ b j) :
    ∃ p : ∀ i, Path (a i) (b i), ∀ i j, j ≠ i → ∀ t, p i t ≠ a j ∧ p i t ≠ b j := by
  classical
  let other (i : ι) := range (fun j : {j : ι // j ≠ i} => a j.val) ∪
    range (fun j : {j : ι // j ≠ i} => b j.val)
  have finite (i : ι) : (other i).Finite := (finite_range _).union (finite_range _)
  have ar (i : ι) : a i ∉ other i := by
    rintro (⟨j,e⟩ | ⟨j,e⟩)
    · exact j.2 (ha e)
    · exact sep i j e.symm
  have br (i : ι) : b i ∉ other i := by
    rintro (⟨j,e⟩ | ⟨j,e⟩)
    · exact sep j i e
    · exact j.2 (hb e)
  have rank : 1 < Module.rank ℝ R3 := Module.one_lt_rank_of_one_lt_finrank (by
    rw [finrank_euclideanSpace_fin]; decide)
  choose p hp using fun i =>
    (Set.Countable.isPathConnected_compl_of_one_lt_rank rank (finite i).countable).joinedIn _ (ar i) _ (br i)
  refine ⟨p,fun i j hj t => ⟨fun e => hp i t (Or.inl ⟨⟨j,hj⟩,e.symm⟩),
    fun e => hp i t (Or.inr ⟨⟨j,hj⟩,e.symm⟩)⟩⟩

private theorem small_frame_families (ck : IsCompact K)
    (a b : ι → R3) (ha : Injective a) (hb : Injective b)
    (A B : ι → Plane →L[ℝ] R3) (hA : ∀ i, Injective (A i)) (hB : ∀ i, Injective (B i)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), AmbientCarries univ (univ ×ˢ K)
      (fun z => a z.1 + r • A z.1 z.2) (fun z => b z.1 + r • B z.1 z.2) := by
  let bad := range (fun z : ι × ι => a z.2 - a z.1) ∪ range (fun z : ι × ι => b z.2 - a z.1)
  have fin : bad.Finite := (finite_range _).union (finite_range _)
  obtain ⟨v,free⟩ := fin.exists_notMem
  let c (i : ι) := a i + v
  have hc : Injective c := fun i j e => ha (add_right_cancel e)
  have ac (i j : ι) : a i ≠ c j := fun e => free (Or.inl ⟨(j,i),by simp only [e,c,add_sub_cancel_left]⟩)
  have cb (i j : ι) : c i ≠ b j := fun e => free (Or.inr ⟨(i,j),by simp only [← e,c,add_sub_cancel_left]⟩)
  obtain ⟨p,clearP⟩ := endpoint_paths a c ha hc ac
  obtain ⟨q,clearQ⟩ := endpoint_paths c b hc hb cb
  have first := move_region_family ck isOpen_univ a c A A hA hA p (fun _ _ => trivial) clearP
  have last := move_region_family ck isOpen_univ c b A B hA hB q (fun _ _ => trivial) clearQ
  exact (first.and last).mono fun _ h => h.1.trans h.2

/-- Two finite disjoint families of smooth embeddings of a compact star-shaped
planar region are related by one smooth ambient isotopy matching every parameter. -/
theorem match_region_families (ck : IsCompact K) (zK : 0 ∈ K)
    (radial : ∀ r ∈ Icc (0:ℝ) 1, ∀ x ∈ K, r • x ∈ K)
    (f g : ι → Plane → R3) (sf : ∀ i, ContDiff ℝ ∞ (f i)) (sg : ∀ i, ContDiff ℝ ∞ (g i))
    (fi : Injective (fun z : ι × K => f z.1 z.2)) (gi : Injective (fun z : ι × K => g z.1 z.2))
    (fd : ∀ i, ∀ x ∈ K, Injective (fderiv ℝ (f i) x))
    (gd : ∀ i, ∀ x ∈ K, Injective (fderiv ℝ (g i) x)) :
    ∃ H : AmbientIsotopy, ∀ i, ∀ x ∈ K, H.H 1 (f i x) = g i x := by
  have flat (v : ι → Plane → R3) (sv : ∀ i, ContDiff ℝ ∞ (v i))
      (vi : Injective (fun z : ι × K => v z.1 z.2)) (vd : ∀ i, ∀ x ∈ K, Injective (fderiv ℝ (v i) x)) :=
    flatten_region_family ck zK radial v sv (fun i x hx y hy e => congrArg (fun z : ι × K => z.2.val)
      (@vi (i,⟨x,hx⟩) (i,⟨y,hy⟩) e)) vd (fun i j ij => disjoint_left.mpr (by
        rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
        exact ij (congrArg Prod.fst (@vi (i,⟨x,hx⟩) (j,⟨y,hy⟩) e.symm)))) isOpen_univ (fun _ _ _ => trivial)
  have cent (v : ι → Plane → R3) (vi : Injective (fun z : ι × K => v z.1 z.2)) :
      Injective (fun i => v i 0) := fun i j e => congrArg Prod.fst (@vi (i,⟨0,zK⟩) (j,⟨0,zK⟩) e)
  have move := small_frame_families ck _ _ (cent f fi) (cent g gi) _ _
    (fun i => fd i 0 zK) (fun i => gd i 0 zK)
  obtain ⟨r,⟨left,mid,right⟩⟩ := ((flat f sf fi fd).and (move.and (flat g sg gi gd))).exists
  obtain ⟨H,_,target⟩ := (left.trans mid).trans right.symm
  exact ⟨H,fun i x hx => @target (i,x) ⟨trivial,hx⟩⟩

end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.BandPlacement
