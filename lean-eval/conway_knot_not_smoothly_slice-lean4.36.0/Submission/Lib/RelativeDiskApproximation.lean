-- Adapted from: here:o150
import Submission.Lib.LiftedPolyhedra
import Submission.Lib.PolyhedralRegions.AffineSelection

/-! Relative piecewise affine interpolation on compact polyhedra in three-space.
When an embedded disk meets the boundary of a region along piecewise affine
germs, its approximations preserve an embedded rim collar. They can be placed
in a compact polyhedral target inside the given region. -/

open Set Metric Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Lib.PolyhedralPairs Submission.Lib.LiftedPolyhedra.MarkedWeights

namespace Submission.Lib.RelativeDiskApproximation

/-- A finite selection of ambient affine formulas on a neighborhood. -/
def Germ (f : R3 → R3) (x : R3) : Prop :=
  ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ᶠ y in 𝓝 x, ∃ L ∈ F, f y = L y

theorem isOpen_germ (f : R3 → R3) : IsOpen {x | Germ f x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨F,hF⟩
  exact (eventually_eventually_nhds.mpr hF).mono fun y hy => ⟨F,hy⟩

private theorem affine_from_samples (s : Finset R3) (hi : AffineIndependent ℝ ((↑) : s → R3))
    (v : R3 → R3) : ∃ L : R3 →ᵃ[ℝ] R3, EqOn L v (s : Set R3) := by
  classical
  let T : Finset s := Finset.univ
  obtain ⟨C,hC⟩ := affine_inverse_on_face (p := ((↑) : s → R3)) (s := T)
    (hi.comp_embedding (Function.Embedding.subtype _))
  let V := evaluate (fun i : s => v i.val)
  refine ⟨V.toAffineMap.comp C, ?_⟩
  intro x hx
  let i : s := ⟨x,hx⟩
  have hc := hC (point i) (point_mem (s := T) (Finset.mem_univ i))
  rw [evaluate_point] at hc
  change V (C i.val) = v i.val
  rw [hc]
  exact evaluate_point _ _

/-- Vertex values interpolate continuously across every face of a finite geometric
complex. Each ambient affine map takes the prescribed values at all its vertices. -/
theorem interpolate_mesh (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite) (v : R3 → R3) :
    ∃ q : R3 → R3, ContinuousOn q K.space ∧
      ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn q L (convexHull ℝ (s : Set R3)) ∧
        EqOn L v (s : Set R3) := by
  classical
  choose A ha using fun s : K.faces => affine_from_samples s.val (K.indep s.property) v
  let hull (s : K.faces) := convexHull ℝ (s.val : Set R3)
  have cover {x : R3} (hx : x ∈ K.space) : ∃ s : K.faces, x ∈ hull s := by
    obtain ⟨s,hs,mem⟩ := K.mem_space_iff.mp hx
    exact ⟨⟨s,hs⟩,mem⟩
  let q (x : R3) := if hx : x ∈ K.space then A (cover hx).choose x else v x
  have eq (s : K.faces) : EqOn q (A s) (hull s) := by
    intro x hx
    have hK := K.convexHull_subset_space s.property hx
    let t := (cover hK).choose
    have ht : x ∈ hull t := (cover hK).choose_spec
    have he : EqOn (A t) (A s) ((t.val : Set R3) ∩ (s.val : Set R3)) :=
      fun _ hp => (ha t hp.1).trans (ha s hp.2).symm
    simp only [q,dite_eq_left hK]
    exact AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _
      (K.inter_subset_convexHull t.property s.property ⟨ht,hx⟩))
  refine ⟨q,?_,fun s hs => ⟨A ⟨s,hs⟩,eq ⟨s,hs⟩,ha ⟨s,hs⟩⟩⟩
  let := fin.to_subtype
  have coverK : K.space = ⋃ s : K.faces, hull s := by
    ext x
    exact ⟨fun hx => mem_iUnion.mpr (cover hx),fun hx => by
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx
      exact K.convexHull_subset_space s.property hs⟩
  rw [coverK]
  exact (locallyFinite_of_finite hull).continuousOn_iUnion
    (fun s => (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed)
    (fun s => (A s).continuous_of_finiteDimensional.continuousOn.congr (eq s))

/-- A compact mark in an open set has a compact polyhedral neighborhood in it. -/
theorem polyhedral_neighborhood {C U : Set R3} (hc : IsCompact C) (ho : IsOpen U) (sub : C ⊆ U) :
    ∃ P : Set R3, IsCompact P ∧ HasCutPlanes P ∧ C ⊆ interior P ∧ P ⊆ U := by
  obtain ⟨B,r,_,hin,hout,cmp,_,_⟩ := Submission.Lib.CubicalNeighborhood.exists_boxRegion hc ho sub
  obtain ⟨G,cuts,_⟩ := Submission.Lib.CubicalNeighborhood.boxRegion_cuts B r
  exact ⟨_,cmp,⟨G,fun A hA x hx y hy => cuts x hx y (fun L hL => hy L (hA hL))⟩,hin,hout⟩

private theorem oscillation_cuts {D : Set R3} (hc : IsCompact D) (f : R3 → R3)
    (cf : Continuous f) {r : ℝ} (hr : 0 < r) :
    ∃ G : Finset (R3 →ᵃ[ℝ] ℝ), ∀ A : Arrangement, G ⊆ A.forms → ∀ x ∈ D,
      ∃ z, MapsTo f (Dc A x) (ball z r) := by
  classical
  have patch (i : D) : ∃ P : Set R3, HasCutPlanes P ∧ i.val ∈ interior P ∧
      MapsTo f P (ball (f i.val) r) := by
    let U := f ⁻¹' ball (f i.val) r
    have op : IsOpen U := isOpen_ball.preimage cf
    have belongs : i.val ∈ U := by
      change dist (f i.val) (f i.val) < r
      simpa using hr
    obtain ⟨P,_,hp,inside,sub⟩ := polyhedral_neighborhood isCompact_singleton op
      (singleton_subset_iff.mpr belongs)
    exact ⟨P,hp,inside (mem_singleton _),sub⟩
  choose P hp hin hout using patch
  obtain ⟨S,hS⟩ := hc.elim_nhds_subcover' (fun x hx => P ⟨x,hx⟩)
    (fun x hx => mem_interior_iff_mem_nhds.mp (hin ⟨x,hx⟩))
  obtain ⟨G,fit⟩ := HasCutPlanes.finite_family (fun i : S => P i.val) (fun i => hp i.val)
  refine ⟨G,fun A hA x hx => ?_⟩
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (hS hx)
  exact ⟨f i.val,fun _ hy => hout i (fit A hA ⟨i,hi⟩ x mem hy)⟩

/-- A compact set of finite-affine germs supplies one family of formulas on
the whole mark. -/
theorem formulas_of_compact_germs {C : Set R3} {f : R3 → R3} (hc : IsCompact C)
    (h : ∀ x ∈ C, Germ f x) :
    ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ C, ∃ L ∈ F, f x = L x := by
  classical
  choose G hG using fun i : C => h i.val i.property
  obtain ⟨S,hS⟩ := hc.elim_nhds_subcover' (fun x hx => {y | ∃ L ∈ G ⟨x,hx⟩, f y = L y})
    (fun x hx => hG ⟨x,hx⟩)
  refine ⟨S.biUnion G,fun x hx => ?_⟩
  obtain ⟨i,hi,L,hL,eq⟩ := mem_iUnion₂.mp (hS hx)
  exact ⟨L,Finset.mem_biUnion.mpr ⟨i,hi,hL⟩,eq⟩

/-- Cubes about the marked set admit a finite tetrahedral affine cover. Refining
by their facets gives one valid formula on each closed cell along the mark. -/
private theorem affine_patch {C U : Set R3} (hc : IsCompact C) (op : IsOpen U)
    (inc : C ⊆ U) (f : R3 → R3) (cf : Continuous f) (good : ∀ x ∈ U, Germ f x) :
    ∃ (P : Set R3) (G : Finset (R3 →ᵃ[ℝ] ℝ)), IsCompact P ∧ C ⊆ interior P ∧ P ⊆ U ∧
      ∀ A : Arrangement, G ⊆ A.forms → IsUnionOfCells A P ∧
        ∀ x ∈ P, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (Dc A x) := by
  classical
  obtain ⟨B,r,_,ci,pu,cp,reg,_⟩ := Submission.Lib.CubicalNeighborhood.exists_boxRegion hc op inc
  let P := Submission.Lib.CubicalNeighborhood.boxRegion B r
  obtain ⟨G,_,front⟩ := Submission.Lib.CubicalNeighborhood.boxRegion_cuts B r
  have cuts : HasCutPlanes (frontier P) := ⟨G,fun A hb x hx y hy => front x hx y (fun L hl => hy L (hb hl))⟩
  obtain ⟨F,sel⟩ := formulas_of_compact_germs cp (fun x hx => good x (pu hx))
  obtain ⟨T,cover,aff⟩ := affineCover_of_selection cp reg cuts cf.continuousOn F sel
  have cs (i : T) : HasCutPlanes (solid i.val) := by
    have eq : (Set.range i.val).Finite := finite_range _
    simpa only [eq.coe_toFinset] using cuts_convexHull eq.toFinset
  obtain ⟨H,fit⟩ := HasCutPlanes.finite_family (fun i : T => solid i.val) cs
  have face (x : R3) (hx : x ∈ P) : ∃ i : T, x ∈ solid i.val := by
    obtain ⟨t,ht,mem⟩ := mem_iUnion₂.mp (cover.symm.subset hx)
    exact ⟨⟨t,ht⟩,mem⟩
  refine ⟨P,H,cp,ci,pu,fun A ha => ⟨?_,?_⟩⟩
  · intro x hx y hy
    obtain ⟨i,hi⟩ := face x hx
    exact cover.subset (mem_iUnion₂.mpr ⟨i.val,i.property,fit A ha i x hi hy⟩)
  · intro x hx
    obtain ⟨i,hi⟩ := face x hx
    obtain ⟨L,eq⟩ := (aff i.val i.property).2
    exact ⟨L,eq.mono (fit A ha i x hi)⟩

/-- Refine the domain by both oscillation boxes and the affine comparisons on
a fixed patch. The patch becomes a subcomplex, and the homeomorphism is affine
on each face of that subcomplex. -/
theorem relative_mesh {D C : Set R3} (hd : IsCompact D) (cuts : HasCutPlanes D)
    (hc : IsCompact C) (f : R3 → R3) (cf : Continuous f) (good : ∀ x ∈ C, Germ f x)
    {r : ℝ} (hr : 0 < r) :
    ∃ (P : Set R3) (K J : SimplicialComplex ℝ R3), IsCompact P ∧ C ⊆ interior P ∧
      K.faces.Finite ∧ K.space = D ∧ J ≤ K ∧ J.space = D ∩ P ∧
      (∀ s ∈ J.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (convexHull ℝ (s : Set R3))) ∧
      ∀ s ∈ K.faces, ∃ z, MapsTo f (convexHull ℝ (s : Set R3)) (ball z r) := by
  classical
  obtain ⟨P,pc,cp,original,_,pcuts⟩ := affine_patch hc (isOpen_germ f) good f cf (fun _ hx => hx)
  obtain ⟨small,osc⟩ := oscillation_cuts hd f cf hr
  obtain ⟨dc,dcuts⟩ := cuts
  let A := ofForms ((dc ∪ pc) ∪ small)
  have inc {G : Finset (R3 →ᵃ[ℝ] ℝ)} (sub : G ⊆ (dc ∪ pc) ∪ small) : G ⊆ A.forms :=
    fun _ hx => mem_ofForms (sub hx)
  have hD := dcuts A (inc (Finset.subset_union_left.trans Finset.subset_union_left))
  obtain ⟨hP,formula⟩ := pcuts A (inc (Finset.subset_union_right.trans Finset.subset_union_left))
  have ho := osc A (inc Finset.subset_union_right)
  let K := complex A D
  let J := complex A (D ∩ P)
  have incl : J ≤ K := by
    intro s hs
    obtain ⟨x,hx,sub⟩ := hs.2.2
    exact ⟨hs.1,hs.2.1,x,hx.1,sub⟩
  refine ⟨P,K,J,cp,original,faces_finite A D,space_eq_of_cells hd.isBounded hD,incl,
    space_eq_of_cells (hd.isBounded.subset inter_subset_left) (hD.inter hP),?_,?_⟩
  · intro s hs
    obtain ⟨x,hx,sub⟩ := hull_subset_cell_of_face (T := A) (V := D ∩ P) hs
    obtain ⟨L,eq⟩ := formula x hx.2
    exact ⟨L,eq.mono sub⟩
  · intro s hs
    obtain ⟨x,hx,sub⟩ := hull_subset_cell_of_face (T := A) (V := D) hs
    obtain ⟨z,ok⟩ := ho x hx
    exact ⟨z,ok.mono_left sub⟩

/-- Interpolating the original map preserves its values on a neighborhood
of the mark and approximates its values uniformly on the whole polyhedron. -/
theorem interpolate_relative {D C : Set R3} (hd : IsCompact D) (cuts : HasCutPlanes D)
    (hc : IsCompact C) (f : R3 → R3) (cf : Continuous f) (good : ∀ x ∈ C, Germ f x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (q : R3 → R3) (K : SimplicialComplex ℝ R3) (W : Set R3),
      K.faces.Finite ∧ K.space = D ∧ ContinuousOn q D ∧
      (∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn q L (convexHull ℝ (s : Set R3))) ∧
      IsOpen W ∧ C ⊆ W ∧ EqOn q f (D ∩ W) ∧ ∀ x ∈ D, dist (q x) (f x) < ε := by
  obtain ⟨P,K,J,_,inside,fin,space,sub,patch,aff,small⟩ :=
    relative_mesh hd cuts hc f cf good (half_pos he)
  obtain ⟨q,cont,samples⟩ := interpolate_mesh K fin f
  refine ⟨q,K,interior P,fin,space,space ▸ cont,fun s hs => ?_,isOpen_interior,inside,?_,?_⟩
  · obtain ⟨L,eq,_⟩ := samples s hs
    exact ⟨L,eq⟩
  · intro x hx
    have hxJ : x ∈ J.space := by rw [patch]; exact ⟨hx.1,interior_subset hx.2⟩
    obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp hxJ
    obtain ⟨A,hA⟩ := aff s hs
    obtain ⟨L,eq,vert⟩ := samples s (sub hs)
    have same : EqOn L A (s : Set R3) := vert.trans (hA.mono (subset_convexHull ℝ _))
    exact (eq hx).trans ((AffineMap.eqOn_affineSpan same (convexHull_subset_affineSpan _ hx)).trans
      (hA hx).symm)
  · intro x hx
    obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp (space.symm ▸ hx)
    obtain ⟨z,oneBall⟩ := small s hs
    obtain ⟨L,eq,vert⟩ := samples s hs
    have vin : L '' (s : Set R3) ⊆ ball z (ε / 2) := by
      rintro _ ⟨v,hv,rfl⟩
      rw [vert hv]
      exact oneBall (subset_convexHull ℝ _ hv)
    have hxL : L x ∈ convexHull ℝ (L '' (s : Set R3)) := by
      rw [← L.image_convexHull]
      exact mem_image_of_mem _ hx
    have near : L x ∈ ball z (ε / 2) := convexHull_min vin (convex_ball z _) hxL
    rw [eq hx]
    calc
      dist (L x) (f x) ≤ dist (L x) z + dist z (f x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (mem_ball.mp near) (by simpa only [dist_comm z (f x)] using mem_ball.mp (oneBall hx))
      _ = ε := add_halves _

/-- A proper singular PL disk in the given image ball, with a collar which is
disjoint from all the double points, can be chosen arbitrarily close to the
original embedded disk. The same statement holds for any compact polyhedron
in a closed set, relative to its intersection with the frontier. -/
theorem relative_singular_disk {D B : Set R3} (hd : IsCompact D) (cut : HasCutPlanes D)
    (sub : D ⊆ B) (h : R3 ≃ₜ R3) (good : ∀ x ∈ D ∩ frontier B, Germ h x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (q : R3 → R3) (K : SimplicialComplex ℝ R3) (W : Set R3),
      K.faces.Finite ∧ K.space = D ∧ ContinuousOn q D ∧
      (∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn q L (convexHull ℝ (s : Set R3))) ∧
      IsOpen W ∧ D ∩ frontier B ⊆ W ∧ EqOn q h (D ∩ W) ∧
      (∀ x ∈ D ∩ W, ∀ y ∈ D, q x = q y → x = y) ∧
      MapsTo q (D \ frontier B) (h '' interior B) ∧ ∀ x ∈ D, dist (q x) (h x) < ε := by
  let R := D ∩ frontier B
  have cR : IsCompact R := hd.inter_right isClosed_frontier
  obtain ⟨A,cA,_,rim,aG⟩ := polyhedral_neighborhood cR (isOpen_germ h) good
  obtain ⟨C,cC,_,aC,cG⟩ := polyhedral_neighborhood cA (isOpen_germ h) aG
  let E := D \ interior C
  have cE : IsCompact E := hd.diff isOpen_interior
  let V := (h '' interior B) \ h '' A
  have op : IsOpen V := (h.isOpenMap _ isOpen_interior).sdiff (cA.image h.continuous).isClosed
  have eV : h '' E ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    have nf : x ∉ frontier B := fun hf => hx.2 (aC (interior_subset (rim ⟨hx.1,hf⟩)))
    have ib : x ∈ interior B := by
      by_contra hn
      exact nf ⟨subset_closure (sub hx.1),hn⟩
    exact ⟨mem_image_of_mem h ib,fun hh => hx.2 (aC (h.injective.mem_set_image.mp hh))⟩
  obtain ⟨r,hr,clear⟩ := (cE.image h.continuous).exists_cthickening_subset_open op eV
  obtain ⟨q,K,W,hK,space,cont,aff,_,fixed,eq,approx⟩ :=
    interpolate_relative hd cut cC h h.continuous (fun x hx => cG hx) (lt_min he hr)
  have atC : EqOn q h (D ∩ C) := eq.mono (inter_subset_inter_right _ fixed)
  have inV {x : R3} (hx : x ∈ E) : q x ∈ V := clear <|
    mem_cthickening_of_dist_le _ (h x) _ _ (mem_image_of_mem h hx)
      ((approx x hx.1).le.trans (min_le_right _ _))
  have aSub : interior A ⊆ C := interior_subset.trans (aC.trans interior_subset)
  refine ⟨q,K,interior A,hK,space,cont,aff,isOpen_interior,rim,
    atC.mono (inter_subset_inter_right _ aSub),?_,?_,fun x hx => (approx x hx).trans_le (min_le_left ..)⟩
  · intro x hx y hy same
    have ex := atC ⟨hx.1,aSub hx.2⟩
    by_cases yc : y ∈ interior C
    · exact h.injective (ex.symm.trans (same.trans (atC ⟨hy,interior_subset yc⟩)))
    · exact ((inV ⟨hy,yc⟩).2 (same ▸ ex.symm ▸ mem_image_of_mem h (interior_subset hx.2))).elim
  · intro x hx
    by_cases xc : x ∈ interior C
    · rw [atC ⟨hx.1,interior_subset xc⟩]
      apply mem_image_of_mem
      by_contra hn
      exact hx.2 ⟨subset_closure (sub hx.1),hn⟩
    · exact (inV ⟨hx.1,xc⟩).1

/-- A neighborhood of the given disk inside the image ball can be cut out of
a compact polyhedron. Along the rim it has exactly the original boundary,
with the entire germ of the original side. -/
theorem polyhedral_target {D B U : Set R3} (hd : IsCompact D) (cb : IsCompact B)
    (cuts : HasCutPlanes B) (sub : D ⊆ B) (h : R3 ≃ₜ R3)
    (good : ∀ x ∈ D ∩ frontier B, Germ h x) (op : IsOpen U) (allowed : h '' D ⊆ U) :
    ∃ P V : Set R3, IsCompact P ∧ HasCutPlanes P ∧ P ⊆ (h '' B) ∩ U ∧
      IsOpen V ∧ h '' D ⊆ V ∧ (h '' B) ∩ V ⊆ P := by
  classical
  let R := D ∩ frontier B
  have cR : IsCompact R := hd.inter_right isClosed_frontier
  let G := {x | Germ h x} ∩ h ⁻¹' U
  have hG : IsOpen G := (isOpen_germ h).inter (op.preimage h.continuous)
  obtain ⟨C,Gc,cc,rc,inG,formulas⟩ := affine_patch cR hG
    (fun x hx => ⟨good x hx,allowed (mem_image_of_mem h hx.1)⟩) h h.continuous (fun _ hx => hx.1)
  let M := h '' (B ∩ C)
  have cm : IsCompact M := (cb.inter_right cc.isClosed).image h.continuous
  obtain ⟨Bc,fitB⟩ := cuts
  let A := ofForms (Bc ∪ Gc)
  have fb := fitB A (fun _ hb => mem_ofForms (Finset.mem_union_left _ hb))
  obtain ⟨fc,onCell⟩ := formulas A (fun _ hc => mem_ofForms (Finset.mem_union_right _ hc))
  let K := complex A (B ∩ C)
  have space : K.space = B ∩ C := space_eq_of_cells (cb.isBounded.subset inter_subset_left) (fb.inter fc)
  have hm : HasCutPlanes M := by
    change HasCutPlanes (h '' (B ∩ C))
    rw [← space]
    apply cuts_complex_image K (faces_finite ..)
    intro s hs
    obtain ⟨x,hx,bound⟩ := hull_subset_cell_of_face (V := B ∩ C) (T := A) hs
    obtain ⟨L,eq⟩ := onCell x hx.2
    exact ⟨L,eq.mono bound⟩
  let O := (h '' interior B) ∩ U
  have ho : IsOpen O := (h.isOpenMap _ isOpen_interior).inter op
  have core : h '' (D \ interior C) ⊆ O := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨mem_image_of_mem h ?_,allowed (mem_image_of_mem h hx.1)⟩
    by_contra hn
    exact hx.2 (rc ⟨hx.1,subset_closure (sub hx.1),hn⟩)
  obtain ⟨Q,cq,hq,iq,qo⟩ := polyhedral_neighborhood ((hd.diff isOpen_interior).image h.continuous) ho core
  refine ⟨Q ∪ M,interior Q ∪ h '' interior C,cq.union cm,hq.union hm,?_,
    isOpen_interior.union (h.isOpenMap _ isOpen_interior),?_,?_⟩
  · rintro y (hy | ⟨x,hx,rfl⟩)
    · exact ⟨image_mono interior_subset (qo hy).1,(qo hy).2⟩
    · exact ⟨mem_image_of_mem h hx.1,(inG hx.2).2⟩
  · rintro _ ⟨x,hx,rfl⟩
    by_cases hc : x ∈ interior C
    · exact Or.inr (mem_image_of_mem h hc)
    · exact Or.inl (iq (mem_image_of_mem h ⟨hx,hc⟩))
  · rintro y ⟨hy,hy' | ⟨x,hc,rfl⟩⟩
    · exact Or.inl (interior_subset hy')
    · exact Or.inr (mem_image_of_mem h ⟨h.injective.mem_set_image.mp hy,interior_subset hc⟩)

/-- A proper singular disk can be prepared in a compact finite polyhedral target
contained in any specified neighborhood of the original trace. Its rim lies on
the actual frontier of this target, and all its other values lie in the interior. -/
theorem singular_disk_in_polyhedral_target {D B U : Set R3} (hd : IsCompact D) (cd : HasCutPlanes D)
    (cb : IsCompact B) (hb : HasCutPlanes B) (sub : D ⊆ B) (h : R3 ≃ₜ R3)
    (good : ∀ x ∈ D ∩ frontier B, Germ h x) (op : IsOpen U) (allowed : h '' D ⊆ U)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (P : Set R3) (q : R3 → R3) (K : SimplicialComplex ℝ R3) (W : Set R3),
      IsCompact P ∧ HasCutPlanes P ∧ P ⊆ (h '' B) ∩ U ∧
      K.faces.Finite ∧ K.space = D ∧ ContinuousOn q D ∧
      (∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn q L (convexHull ℝ (s : Set R3))) ∧
      IsOpen W ∧ D ∩ frontier B ⊆ W ∧ EqOn q h (D ∩ W) ∧
      (∀ x ∈ D ∩ W, ∀ y ∈ D, q x = q y → x = y) ∧
      MapsTo q (D ∩ frontier B) (frontier P) ∧ MapsTo q (D \ frontier B) (interior P) ∧
      ∀ x ∈ D, dist (q x) (h x) < ε := by
  obtain ⟨P,V,cp,cuts,inside,vop,dv,contains⟩ := polyhedral_target hd cb hb sub h good op allowed
  let A := h ⁻¹' P
  have da : D ⊆ A := fun x hx => contains ⟨mem_image_of_mem h (sub hx),dv (mem_image_of_mem h hx)⟩
  have ab : A ⊆ B := fun _ hx => h.injective.mem_set_image.mp (inside hx).1
  have same {x} (hx : x ∈ D) : x ∈ frontier A ↔ x ∈ frontier B := by
    have xa := da hx
    have im : x ∈ h ⁻¹' V := dv (mem_image_of_mem h hx)
    have agree : B ∩ (h ⁻¹' V) ⊆ A := fun _ hz => contains ⟨mem_image_of_mem h hz.1,hz.2⟩
    constructor
    · intro b
      refine ⟨subset_closure (sub hx),fun hi => b.2 ?_⟩
      apply mem_interior_iff_mem_nhds.mpr
      exact mem_of_superset (inter_mem (mem_interior_iff_mem_nhds.mp hi)
        ((vop.preimage h.continuous).mem_nhds im)) agree
    · exact fun b => ⟨subset_closure xa,fun hi => b.2 (interior_mono ab hi)⟩
  have rim : D ∩ frontier A = D ∩ frontier B :=
    Set.ext fun x => and_congr_right fun hx => same hx
  obtain ⟨q,K,W,hK,space,cont,aff,ow,rw',eq,one,inner,small⟩ :=
    relative_singular_disk hd cd da h (rim.symm ▸ good) he
  rw [rim] at rw'
  refine ⟨P,q,K,W,cp,cuts,inside,hK,space,cont,aff,ow,rw',eq,one,?_,?_,small⟩
  · intro x hx
    rw [eq ⟨hx.1,rw' hx⟩]
    have hf := (same hx.1).mpr hx.2
    change x ∈ h ⁻¹' frontier P
    rwa [h.preimage_frontier]
  · intro x hx
    have hi := inner (show x ∈ D \ frontier A from ⟨hx.1,fun hz => hx.2 ((same hx.1).mp hz)⟩)
    rwa [show interior A = h ⁻¹' interior P from (h.preimage_interior _).symm,h.image_preimage] at hi

end Submission.Lib.RelativeDiskApproximation
