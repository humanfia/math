-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/GenericLiftedDisk.lean.
-- Adapted from o150/x0392 at 715ed45, GenericLiftedDisk.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.RelativePlacement
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.GraphPositions

open Set Function Filter Topology Metric Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- Select a relative general-position assignment in an arbitrary open neighborhood of a
finite vertex configuration. Arbitrary affine dependencies among the fixed vertices are
allowed. -/
private theorem select_vertices (V : Finset R3) (fixed : Set R3) (p : R3 → R3)
    {U : Set (V → R3)} (ou : IsOpen U) (here : (fun i : V => p i) ∈ U) :
    ∃ t : V → R3, t ∈ U ∧ (∀ i : V, i.val ∈ fixed → t i = p i) ∧
      ∀ s : Finset R3, (hs : s ⊆ V) → s.card ≤ 4 → ∀ w : R3 → ℝ,
        (∃ A : R3 →ᵃ[ℝ] ℝ, ∀ j ∈ s, j ∈ fixed → A (p j) = w j) →
        ∃ A : R3 →ᵃ[ℝ] ℝ, ∀ j (hj : j ∈ s), A (t ⟨j,hs hj⟩) = w j := by
  classical
  obtain ⟨ε,pos,near⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds here)
  let M := V.filter (· ∈ fixed)
  let N := V \ M
  have union : M ∪ N = V := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  obtain ⟨r,keep,move,reg⟩ := position_graph_vertices M N p (fun i => ball (p i) ε)
    (fun _ _ => isOpen_ball) (fun i _ => ⟨p i,mem_ball_self pos⟩) Finset.disjoint_sdiff
  let t (i : V) := r i
  have fix (i : V) (hi : i.val ∈ fixed) : t i = p i := keep i (Finset.mem_filter.mpr ⟨i.2,hi⟩)
  refine ⟨t,near (Metric.mem_ball.mpr ((dist_pi_lt_iff pos).mpr ?_)),fix,?_⟩
  · intro i
    by_cases h : i.val ∈ M
    · simp [t,keep _ h,pos]
    · exact move i (Finset.mem_sdiff.mpr ⟨i.2,h⟩)
  · intro s hs small w marked
    obtain ⟨A,ha⟩ := marked
    exact reg s (union.symm ▸ hs) small w ⟨A,fun j hj hM => (congrArg A (keep j hM)).trans
      (ha j hj (Finset.mem_filter.mp hM).2)⟩

/-- Put an embedded lifted disk into general affine position before projecting it down one
stage. Fixed faces retain the whole original map. The new disk obeys a prescribed open
constraint and cannot acquire a collision between two previously clean projected faces. -/
theorem generic_marked_projection {E Y : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace Y] [T2Space Y] (π : E → Y) (pLoc : IsLocalHomeomorph π)
    (r : Y → R3) (rLoc : IsLocalHomeomorph r) (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    (f : R3 → E) (cf : ContinuousOn f K.space) (inj : InjOn f K.space)
    (aff : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn (r ∘ π ∘ f) A (convexHull ℝ (s : Set R3)))
    (fixed : Set R3) (W : Set (K.space × E)) (ow : IsOpen W) (inside : ∀ x : K.space, (x,f x) ∈ W) :
    ∃ (g : R3 → E) (p : R3 → R3), ContinuousOn g K.space ∧ InjOn g K.space ∧
      (∀ x : K.space, (x,g x) ∈ W) ∧
      (∀ s ∈ K.faces, (∃ A : R3 →ᵃ[ℝ] R3, EqOn (r ∘ π ∘ g) A (convexHull ℝ (s : Set R3)) ∧
        EqOn A p (s : Set R3)) ∧ ((s : Set R3) ⊆ fixed → EqOn g f (convexHull ℝ (s : Set R3)))) ∧
      (∀ s ∈ K.faces, ∀ t ∈ K.faces, collides (π ∘ g) s t → collides (π ∘ f) s t) ∧
      (∀ s : Finset R3, (s : Set R3) ⊆ K.vertices → s.card ≤ 4 → ∀ w : R3 → ℝ,
        (∃ A : R3 →ᵃ[ℝ] ℝ, ∀ j ∈ s, j ∈ fixed → A (r (π (f j))) = w j) →
        ∃ A : R3 →ᵃ[ℝ] ℝ, ∀ j ∈ s, A (p j) = w j) := by
  classical
  have : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (fin.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ))
  let V := (K.vertices_eq.symm ▸ fin.biUnion (fun s _ => s.finite_toSet) : K.vertices.Finite).toFinset
  have memV (i) : i ∈ V ↔ i ∈ K.vertices := Set.Finite.mem_toFinset _
  let v (t : V → R3) (x : R3) := if hx : x ∈ V then t ⟨x,hx⟩ else r (π (f x))
  let b (i : V) := r (π (f i))
  have cv (i : R3) (hi : i ∈ K.vertices) : Continuous (fun t : V → R3 => v t i) := by
    simpa only [v,dite_eq_left ((memV i).mpr hi)] using (continuous_apply (⟨i,(memV i).mpr hi⟩ : V) :
      Continuous (fun t : V → R3 => t ⟨i,(memV i).mpr hi⟩))
  have start (x : R3) : v b x = r (π (f x)) := by simp [v,b]
  obtain ⟨S,os,bs,F,reg,ff⟩ := relative_vertex_placement (rLoc.comp pLoc) K fin f cf inj aff v cv b
    (fun x _ => start x)
  let b' : S := ⟨b,bs⟩
  have base {x : R3} (hx : x ∈ K.space) : F b x = f x := by
    obtain ⟨s,hs,hx⟩ := K.mem_space_iff.mp hx
    exact ((ff b bs).2 s hs).2 (fun j _ => start j) hx
  have cont : Continuous (fun z : S × K.space => F z.1.val z.2) :=
    reg.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.2,trivial⟩)
  have stable := eventually_collisions_subset rLoc.isLocallyInjective K fin
    (fun t : S => π ∘ F t.val) (pLoc.continuous.comp cont)
    (fun t s hs => by obtain ⟨A,h,_⟩ := ((ff t t.2).2 s hs).1; exact ⟨A,h⟩) b'
  have stay : ∀ᶠ t : S in 𝓝 b', ∀ x : K.space, (x,F t.val x) ∈ W := by
    suffices h : ∀ᶠ t : S in 𝓝 b', ∀ x ∈ (univ : Set K.space), (x,F t.val x) ∈ W from
      h.mono (fun _ ht x => ht x trivial)
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    apply (ow.preimage (continuous_snd.prodMk cont)).mem_nhds
    change (x,F b x) ∈ W
    rw [base x.2]
    exact inside x
  obtain ⟨D,dh,od,bd⟩ := _root_.mem_nhds_iff.mp (stable.and stay)
  let U := Subtype.val '' D
  have ou : IsOpen U := os.isOpenEmbedding_subtypeVal.isOpenMap D od
  obtain ⟨t,ht,tf,general⟩ := select_vertices V fixed (r ∘ π ∘ f) ou (show b ∈ U from ⟨b',bd,rfl⟩)
  obtain ⟨t',ht',rfl⟩ := ht
  have inside' := (dh ht').2
  have ct : ContinuousOn (F t'.val) K.space :=
    continuousOn_iff_continuous_domRestrict.mpr (cont.comp (continuous_const.prodMk continuous_id))
  refine ⟨F t'.val,v t'.val,ct,(ff t' t'.2).1,inside',?_,?_,?_⟩
  · intro s hs
    refine ⟨((ff t' t'.2).2 s hs).1,fun fix => ((ff t' t'.2).2 s hs).2 ?_⟩
    intro j hj
    have jv : j ∈ V := (memV j).mpr (K.vertices_eq.symm ▸ mem_iUnion₂.mpr ⟨s,hs,hj⟩)
    exact (dite_eq_left jv).trans (tf ⟨j,jv⟩ (fix hj))
  · intro s hs t ht hit
    obtain ⟨x,hx,y,hy,ne,same⟩ := (dh ht').1 s hs t ht hit
    exact ⟨x,hx,y,hy,ne,(congrArg π (base (K.convexHull_subset_space hs hx))).symm.trans
      (same.trans (congrArg π (base (K.convexHull_subset_space ht hy))))⟩
  · intro s hs small w mark
    have sub : s ⊆ V := fun j hj => (memV j).mpr (hs hj)
    obtain ⟨A,hA⟩ := general s sub small w mark
    exact ⟨A,fun j hj => (congrArg A (dite_eq_left (sub hj))).trans (hA j hj)⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
