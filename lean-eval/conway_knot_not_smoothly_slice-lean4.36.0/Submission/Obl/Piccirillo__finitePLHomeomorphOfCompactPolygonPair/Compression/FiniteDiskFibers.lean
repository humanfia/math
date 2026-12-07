-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FiniteDiskFibers.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.GeneralPosition
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FlatDehnDisk

/-! Nondegenerate simplicial approximation of a planar disk relative to its
embedded polygonal collar. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

private theorem mesh_for_PL_map {X S : Set R3} (hX : IsCompact X) (inc : S ⊆ X)
    (cX : HasCutPlanes X) (cS : HasCutPlanes S) {h : R3 → R3} (hp : AffineOnPolytopes h X) :
    ∃ K M : SimplicialComplex ℝ R3, K.faces.Finite ∧ M ≤ K ∧ K.space = X ∧ M.space = S ∧
      (∀ s ∈ K.faces, (s : Set R3) ⊆ S → convexHull ℝ (s : Set R3) ⊆ S) ∧
      ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn h L (convexHull ℝ (s : Set R3)) := by
  obtain ⟨P,cover,formula⟩ := hp
  obtain ⟨A,hA⟩ := cX
  obtain ⟨B,hB⟩ := cS
  obtain ⟨G,hG⟩ := HasCutPlanes.finite_family (fun v : P => convexHull ℝ (v.val : Set R3))
    (fun v => cuts_convexHull v.val)
  classical
  let T := ofForms ((A ∪ B) ∪ G)
  have xa : IsUnionOfCells T X := hA T (fun _ h => mem_ofForms (by simp [h]))
  have sb : IsUnionOfCells T S := hB T (fun _ h => mem_ofForms (by simp [h]))
  have sc := hG T (fun _ h => mem_ofForms (by simp [h]))
  refine ⟨complex T X,complex T S,faces_finite ..,?_,space_eq_of_cells hX.isBounded xa,
    space_eq_of_cells (hX.isBounded.subset inc) sb,?_,?_⟩
  · rintro v ⟨hn,hchain,x,hx,hsub⟩
    exact ⟨hn,hchain,x,inc hx,hsub⟩
  · intro s hs sub
    obtain ⟨m,hm,hmax⟩ := exists_top hs.2.1 hs.1
    exact (convexHull_min hmax (Dc_convex m)).trans (sb m (sub hm))
  · intro s hs
    obtain ⟨p,hp,sub⟩ := hull_subset_cell_of_face hs
    obtain ⟨v,hv,hpv⟩ := mem_iUnion₂.mp (cover hp)
    obtain ⟨L,hL⟩ := formula v hv
    exact ⟨L,hL.mono (subset_inter (sub.trans (xa p hp)) (sub.trans (sc ⟨v,hv⟩ p hpv)))⟩

theorem planar_face_card {K : SimplicialComplex ℝ R3} {s : Finset R3} (hs : s ∈ K.faces)
    (plane : ∀ x ∈ (s : Set R3), x 2 = 0) : s.card ≤ 3 := by
  let v (x : s) := Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.horizontal x.val
  have eq : planeInclusion.toAffineMap ∘ v = ((↑) : s → R3) := funext fun x =>
    planeInclusion_horizontal (plane x.val x.property)
  have ind : AffineIndependent ℝ v := AffineIndependent.of_comp planeInclusion.toAffineMap (eq.symm ▸ K.indep hs)
  have b := ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  simpa [Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Plane] using b

/-- Perturb only free vertices, retaining an entire embedded polyhedral
subspace pointwise. The resulting map is injective on each closed simplex. -/
theorem nondegenerate_planar_approximation {X S : Set R3} (hX : IsCompact X) (inc : S ⊆ X)
    (cX : HasCutPlanes X) (cS : HasCutPlanes S) (plane : ∀ x ∈ X, x 2 = 0)
    {h : R3 → R3} (hp : AffineOnPolytopes h X) (hi : InjOn h S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : SimplicialComplex ℝ R3) (f : C(R3,R3)), K.faces.Finite ∧ K.space = X ∧
      EqOn f h S ∧ (∀ x ∈ X, dist (f x) (h x) < ε) ∧
      ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (convexHull ℝ (s : Set R3)) ∧
        InjOn f (convexHull ℝ (s : Set R3)) := by
  classical
  obtain ⟨K,M,fin,sub,space,mark,full,form⟩ := mesh_for_PL_map hX inc cX cS hp
  have vf : K.vertices.Finite := by
    rw [K.vertices_eq]
    exact fin.biUnion fun s _ => s.finite_toSet
  let V := vf.toFinset
  let C := V.filter (· ∈ S)
  have union : C ∪ (V \ C) = V := by ext x; simp [C]
  obtain ⟨v,hC,hV,hG⟩ := relative_general_position C (V \ C) Finset.sdiff_disjoint h
    (fun i => ball (h i) ε) (fun i _ => ⟨isOpen_ball,nonempty_ball.mpr hε⟩)
  have inV {s : Finset R3} (hs : s ∈ K.faces) : s ⊆ V := fun _ hx =>
    vf.mem_toFinset.mpr (K.down_closed hs (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _))
  have near (p : R3) (hv : p ∈ V) : dist (v p) (h p) < ε := by
    by_cases hc : p ∈ C
    · rw [hC hc,dist_self]
      exact hε
    · exact hV p (Finset.mem_sdiff.mpr ⟨hv,hc⟩)
  obtain ⟨g,interp⟩ := interpolate_complex K v
  have ga := affineOnPolytopes_of_faces fin (fun s hs => (interp s hs).imp (fun _ h => h.1))
  rw [space] at ga
  obtain ⟨f,hf⟩ := extend_continuous_R3 hX.isClosed ga.continuousOn
  have faceIn {s : Finset R3} (hs : s ∈ K.faces) : convexHull ℝ (s : Set R3) ⊆ X :=
    space ▸ K.convexHull_subset_space hs
  have fx {s : Finset R3} (hs : s ∈ K.faces) := hf.mono (faceIn hs)
  have keep : EqOn f h S := by
    intro x hx
    obtain ⟨s,hs,hxs⟩ := M.mem_space_iff.mp (mark.symm ▸ hx)
    have hk := sub hs
    obtain ⟨L,gL,Lv⟩ := interp s hk
    obtain ⟨N,hN⟩ := form s hk
    have eq : EqOn L N (s : Set R3) := by
      intro p hp
      have pC : p ∈ C := Finset.mem_filter.mpr ⟨inV hk hp,mark ▸ M.subset_space hs hp⟩
      exact (Lv hp).trans ((hC pC).trans (hN (subset_convexHull ℝ _ hp)))
    exact (fx hk hxs).trans ((gL hxs).trans ((AffineMap.eqOn_affineSpan eq
      (convexHull_subset_affineSpan _ hxs)).trans (hN hxs).symm))
  refine ⟨K,f,fin,space,keep,?_,?_⟩
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := K.mem_space_iff.mp (space.symm ▸ hx)
    obtain ⟨L,gL,Lv⟩ := interp s hs
    obtain ⟨N,hN⟩ := form s hs
    let D := L-N
    have bd : MapsTo D (convexHull ℝ (s : Set R3)) (ball 0 ε) := by
      rw [mapsTo_iff_image_subset,D.image_convexHull]
      apply convexHull_min _ (convex_ball ..)
      rintro _ ⟨p,hp,rfl⟩
      have dp : ‖L p - N p‖ < ε := by
        rw [Lv hp,← hN (subset_convexHull ℝ _ hp),← dist_eq_norm]
        exact near p (inV hs hp)
      exact mem_ball_zero_iff.mpr dp
    rw [fx hs hxs,gL hxs,hN hxs,dist_eq_norm]
    exact mem_ball_zero_iff.mp (bd hxs)
  · intro s hs
    obtain ⟨L,gL,Lv⟩ := interp s hs
    have fL := (fx hs).trans gL
    refine ⟨L,fL,?_⟩
    by_cases fixed : (s : Set R3) ⊆ S
    · have hsub := full s hs fixed
      exact fun x hx y hy hh => hi (hsub hx) (hsub hy) ((keep (hsub hx)).symm.trans (hh.trans (keep (hsub hy))))
    · have card := planar_face_card hs (fun x hx => plane x (faceIn hs (subset_convexHull ℝ _ hx)))
      have small : (s ∩ C).card < s.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,?_⟩
        intro eq
        apply fixed
        intro x hx
        have hm : x ∈ s ∩ C := eq.symm ▸ hx
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
      have inside : (↑(s ∩ C) : Set R3) ⊆ S := fun _ hx =>
        (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
      have ind := affineIndepOn_of_inj_pair h (hi.mono inside) (by omega)
      rw [Finset.coe_inter] at ind
      have iv := hG s (union.symm ▸ inV hs) (card.trans (by norm_num)) ind
      have il := injective_on_simplex_of_image (K.nonempty_of_mem_faces hs) L (iv.congr Lv.symm)
      exact fun x hx y hy hh => il hx hy ((fL hx).symm.trans (hh.trans (fL hy)))

/-- Finite nondegenerate simplices have finite point fibers on their union. -/
theorem finite_fibers_of_simplex_injections {K : SimplicialComplex ℝ R3} (fin : K.faces.Finite)
    {f : R3 → R3} (hi : ∀ s ∈ K.faces, InjOn f (convexHull ℝ (s : Set R3))) (p : R3) :
    (K.space ∩ f ⁻¹' {p}).Finite := by
  have one (s : Finset R3) (hs : s ∈ K.faces) :
      (convexHull ℝ (s : Set R3) ∩ f ⁻¹' {p}).Subsingleton := by
    intro x hx y hy
    exact hi s hs hx.1 hy.1 ((show f x = p from hx.2).trans (show f y = p from hy.2).symm)
  apply (fin.biUnion (fun s hs => (one s hs).finite)).subset
  rintro x ⟨hx,he⟩
  obtain ⟨s,hs,hm⟩ := K.mem_space_iff.mp hx
  exact mem_iUnion₂.mpr ⟨s,hs,hm,he⟩

open Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

/-- An embedded topological spanning disk in an open set yields a finite-to-one
polyhedral spanning disk there. On each source simplex the parametrization
is affine and injective. On the outer quarter all fibers are singletons. -/
theorem finite_polyhedral_disk_of_polygon {P : PLKnot} (hP : P.IsSimple)
    {U : Set R3} (hU : IsOpen U) (d : C(Disk,R3)) (hu : range d ⊆ U) (hd : Function.Injective d)
    (hm : range (fun z : Square => d (includeSquare z)) = P.image) :
    ∃ (K : SimplicialComplex ℝ R3) (f : C(R3,R3)), K.faces.Finite ∧ K.space = flatSquare 2 ∧
      MapsTo f K.space U ∧ f '' core = P.image ∧ InjOn f (flatAnnulus 1 2) ∧
      (∀ x ∈ flatAnnulus (3/2) 2, ∀ y ∈ K.space, f x = f y → x = y) ∧
      (∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (convexHull ℝ (s : Set R3)) ∧
        InjOn f (convexHull ℝ (s : Set R3))) ∧ ∀ p, (K.space ∩ f ⁻¹' {p}).Finite := by
  obtain ⟨h,hp,hmap,hc,hi,clean⟩ := planar_polyhedral_disk_of_polygon hP hU d hu hd hm
  let A := flatAnnulus 1 2
  let B := flatAnnulus (3/2) 2
  let Z := h '' B
  have BA : B ⊆ A := fun _ hx => ⟨hx.1,(show (1:ℝ) ≤ 3/2 by norm_num).trans hx.2⟩
  have coreA : core ⊆ A := by
    intro x hx
    obtain ⟨hr,hz⟩ := flat_core.mp hx
    exact ⟨⟨hr.le,hz⟩,show 1 ≤ ‖horizontal x‖ by rw [hr]; norm_num⟩
  have Zc : IsCompact Z := (compact_flatAnnulus _ _).image h.continuous
  have inside : flatSquare 1 ⊆ flatSquare 2 := fun _ hx => ⟨hx.1.trans (by norm_num),hx.2⟩
  have clear : h '' flatSquare 1 ⊆ U \ Z := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hmap (inside hx),?_⟩
    rintro ⟨v,hv,eq⟩
    obtain rfl := clean v hv x (inside hx) eq
    linarith [show 3/2 ≤ ‖horizontal v‖ from hv.2,show ‖horizontal v‖ ≤ 1 from hx.1]
  obtain ⟨ε,hε,space⟩ := ((compact_flatSquare 1).image h.continuous).exists_thickening_subset_open
    (hU.sdiff Zc.isClosed) clear
  obtain ⟨K,f,fin,ks,fs,near,localF⟩ := nondegenerate_planar_approximation (compact_flatSquare 2)
    (show A ⊆ flatSquare 2 from inter_subset_left) (cuts_flatSquare 2) (cuts_flatAnnulus 1 2)
    (fun _ hx => hx.2) hp hi hε
  have lid : MapsTo f (flatSquare 1) (U \ Z) := fun x hx =>
    space (mem_thickening_iff.mpr ⟨h x,mem_image_of_mem h hx,near x (inside hx)⟩)
  have split {x : R3} (hx : x ∈ K.space) : x ∈ A ∨ x ∈ flatSquare 1 := by
    have hh : x ∈ flatSquare 2 := ks ▸ hx
    rcases le_total 1 ‖horizontal x‖ with h|h
    · exact Or.inl ⟨hh,h⟩
    · exact Or.inr ⟨h,hh.2⟩
  have fi : InjOn f A := fun x hx y hy eq => hi hx hy ((fs hx).symm.trans (eq.trans (fs hy)))
  refine ⟨K,f,fin,ks,?_,(fs.mono coreA).image_eq.trans hc,fi,?_,localF,?_⟩
  · intro x hx
    rcases split hx with hA|hT
    · rw [fs hA]
      exact hmap hA.1
    · exact (lid hT).1
  · intro x hx y hy eq
    rcases split hy with hA|hT
    · exact fi (BA hx) hA eq
    · exact False.elim ((lid hT).2 (eq ▸ fs (BA hx) ▸ mem_image_of_mem h hx))
  · exact finite_fibers_of_simplex_injections fin (fun s hs => (localF s hs).choose_spec.2)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
