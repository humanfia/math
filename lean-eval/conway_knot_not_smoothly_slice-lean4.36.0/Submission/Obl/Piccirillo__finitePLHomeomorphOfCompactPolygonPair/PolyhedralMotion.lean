import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.VertexPerturbation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.FiniteChanges
import Submission.Lib.PolyhedralRegions.Polytopes

open Set Function Geometry Filter LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions Submission.Lib.PolygonalMoves
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- A single ambient mesh supports every set of a finite bounded polyhedral family. -/
theorem triangulate_polyhedral_family {ι : Type*} [Finite ι] (b : AffineBasis (Fin 4) ℝ R3)
    (D : ι → Set R3) (cut : ∀ i, HasCutPlanes (D i)) (ins : ∀ i, D i ⊆ solid b) :
    ∃ K : SimplicialComplex ℝ R3, K.faces.Finite ∧ K.space = solid b ∧
      ∀ i, ∃ E : SimplicialComplex ℝ R3, E ≤ K ∧ E.space = D i := by
  classical
  obtain ⟨F,hF⟩ := HasCutPlanes.finite_family D cut
  let B := Finset.univ.image b.coord
  let A := ofForms (F ∪ B)
  have bd := ((finite_range (b : Fin 4 → R3)).isCompact_convexHull ℝ).isBounded
  have fits := hF A (fun _ h => mem_ofForms (Finset.mem_union_left _ h))
  have solidFits (x : R3) (hx : x ∈ solid b) : Dc A x ⊆ solid b := cell_subset_solid (T := A) b (fun j => mem_ofForms (Finset.mem_union_right F
    (Finset.mem_image_of_mem b.coord (Finset.mem_univ j)))) hx
  refine ⟨complex A (solid b),faces_finite ..,space_eq_of_cells bd solidFits,fun i =>
    ⟨complex A (D i),?_,space_eq_of_cells (bd.subset (ins i)) (fits i)⟩⟩
  rintro s ⟨hne,chain,x,hx,sub⟩
  exact ⟨hne,chain,x,ins i hx,sub⟩

/-- Affine data on all members of a finite polyhedral family extend pointwise
to an ambient finite PL homeomorphism when a finite set of samples moves little. -/
theorem local_polyhedral_extension {ι : Type*} [Finite ι] (D : ι → Set R3)
    (cut : ∀ i, HasCutPlanes (D i)) (compact : ∀ i, IsCompact (D i)) :
    ∃ (S : Finset R3) (ε : ℝ), (S : Set R3) ⊆ ⋃ i, D i ∧ 0 < ε ∧
      ∀ f : R3 → R3, (∀ i, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (D i)) →
        (∀ z ∈ S, ‖f z - z‖ < ε) → ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g f (⋃ i, D i) := by
  classical
  let U := ⋃ i, D i
  obtain ⟨b,hb⟩ := exists_enclosing_tetrahedron (isCompact_iUnion compact).isBounded
  obtain ⟨T,hfin,hD,hsub⟩ := triangulate_polyhedral_family b D cut
    (fun i => (subset_iUnion D i).trans (hb.trans interior_subset))
  have hv : T.vertices.Finite := T.vertices_eq ▸ hfin.biUnion fun s _ => s.finite_toSet
  let S := (hv.inter_of_left U).toFinset
  have hs {z : R3} : z ∈ S ↔ z ∈ T.vertices ∧ z ∈ U := Finite.mem_toFinset _
  obtain ⟨ε,eps,move⟩ := small_vertex_displacements T hfin b hD S (fun z hz => hb (hs.mp hz).2)
  refine ⟨S,ε,fun _ h => (hs.mp h).2,eps,?_⟩
  intro f affine small
  obtain ⟨g,hg,_,real⟩ := move (fun z => f z-z) small
  refine ⟨g,hg,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  obtain ⟨E,le,space⟩ := hsub i
  obtain ⟨s,hface,mem⟩ := SimplicialComplex.mem_space_iff.mp (space.symm ▸ hi)
  have inD := (show convexHull ℝ (s : Set R3) ⊆ D i from space ▸ E.convexHull_subset_space hface)
  obtain ⟨A,ha⟩ := affine i
  have hon : EqOn g A (convexHull ℝ (s : Set R3)) := by
    apply real.on_face (le hface)
    intro x hx
    have xi := inD (subset_convexHull ℝ _ hx)
    have vert : x ∈ T.vertices := T.down_closed (le hface) (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _)
    change x + (if x ∈ S then f x-x else 0) = A x
    rw [ite_eq_left (hs.mpr ⟨vert,mem_iUnion.mpr ⟨i,xi⟩⟩),add_sub_cancel]
    exact ha xi
  exact (hon mem).trans (ha hi).symm

/-- A connected motion that is affine between corresponding polyhedral pieces
at any two times has an ambient finite PL realization on the entire marked set.
Pieces may meet one another, provided their coincidences persist. -/
theorem finitePL_of_polyhedral_motion {T X ι : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    [Finite ι] (F : T → X → R3) (U : ι → Set X) (cover : ∀ x, ∃ i, x ∈ U i)
    (poly : ∀ t i, HasCutPlanes (F t '' U i) ∧ IsCompact (F t '' U i))
    (clock : ∀ x, Continuous (fun t => F t x))
    (consistent : ∀ t s x y, F t x = F t y → F s x = F s y)
    (affine : ∀ t s i, ∃ A : R3 →ᵃ[ℝ] R3, ∀ x ∈ U i, F s x = A (F t x))
    (t s : T) : ∃ g : R3 ≃ₜ R3, FinitePL g ∧ ∀ x, g (F t x) = F s x := by
  classical
  rcases isEmpty_or_nonempty X with he | hn
  · exact ⟨Homeomorph.refl _,finitePL_id,fun x => isEmptyElim x⟩
  let M (t s : T) := ∃ g : R3 ≃ₜ R3, FinitePL g ∧ ∀ x, g (F t x) = F s x
  let _ : Std.Symm M := ⟨fun t s ⟨g,h,eq⟩ => ⟨g.symm,finitePL_symm h,
    fun x => g.symm_apply_eq.mpr (eq x).symm⟩⟩
  apply PreconnectedSpace.induction₂ M _ _ t s
  · intro t
    let D (i : ι) := F t '' U i
    let p := invFun (F t)
    have hp (x) : F t (p (F t x)) = F t x := apply_invFun_apply ..
    obtain ⟨S,ε,sub,pos,extend⟩ := local_polyhedral_extension D (fun i => (poly t i).1) (fun i => (poly t i).2)
    have close (z : S) : ∀ᶠ s in 𝓝 t, ‖F s (p z.val)-z.val‖ < ε := by
      obtain ⟨i,x,_,hx⟩ := mem_iUnion.mp (sub z.2)
      have eq : F t (p z.val) = z.val := invFun_eq ⟨x,hx⟩
      exact ((clock (p z.val)).sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const
        (by change ‖F t (p z.val)-z.val‖ < ε; simpa only [eq,sub_self,norm_zero] using pos)
    filter_upwards [eventually_all.mpr close] with u hu
    let f (z : R3) := F u (p z)
    have formula (i) : ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (D i) := by
      obtain ⟨A,hA⟩ := affine t u i
      refine ⟨A,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact (consistent t u _ _ (hp x)).trans (hA x hx)
    obtain ⟨g,hg,agree⟩ := extend f formula (fun z hz => hu ⟨z,hz⟩)
    refine ⟨g,hg,fun x => ?_⟩
    obtain ⟨i,hi⟩ := cover x
    exact (agree (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hi⟩)).trans (consistent t u _ _ (hp x))
  · exact ⟨fun a b c ⟨g,hg,ge⟩ ⟨k,hk,ke⟩ => ⟨g.trans k,finitePL_trans hg hk,fun x =>
      (congrArg k (ge x)).trans (ke x)⟩⟩

/-- Compatible endpoint values extend affinely from a segment, including a collapsed segment. -/
private theorem affine_segment_values (a b a' b' : R3) (coll : a = b → a' = b') :
    ∃ A : R3 →ᵃ[ℝ] R3, A a = a' ∧ A b = b' := by
  classical
  let V : Finset R3 := {a,b}
  have ind : AffineIndependent ℝ ((↑) : V → R3) := (affineIndependent_subtype_iff _).mpr (by
    simpa [V] using affineIndepOn_pair ℝ a b)
  obtain ⟨A,eq⟩ := SimplicialPairs.interpolate_vertices V ind (fun x => if x = a then a' else b')
  refine ⟨A,(eq (show a ∈ V by simp [V])).trans (ite_eq_left rfl),?_⟩
  rw [eq (show b ∈ V by simp [V])]
  change (if b = a then a' else b') = b'
  split_ifs with hb
  · exact coll hb.symm
  · rfl

/-- A straight segment of a labeled family, parametrized by its unit interval. -/
noncomputable def segmentPoint {ι : Type*} (a b : ι → R3) (p : ι × unitInterval) :=
  AffineMap.lineMap (a p.1) (b p.1) (p.2:ℝ)

def segmentFiber {ι : Type*} (i : ι) : Set (ι × unitInterval) := {p | p.1 = i}

/-- Continuous endpoints with persistent coincidences give affine
identifications on each closed segment, including collapsed ones. -/
theorem segment_motion_data {T ι : Type*} [TopologicalSpace T] (a b : T → ι → R3)
    (ca : ∀ i, Continuous (fun t => a t i)) (cb : ∀ i, Continuous (fun t => b t i))
    (agree : ∀ t s (x y : ι × unitInterval), segmentPoint (a t) (b t) x = segmentPoint (a t) (b t) y →
      segmentPoint (a s) (b s) x = segmentPoint (a s) (b s) y) :
    (∀ t i, HasCutPlanes (segmentPoint (a t) (b t) '' segmentFiber i) ∧
      IsCompact (segmentPoint (a t) (b t) '' segmentFiber i)) ∧
    (∀ x, Continuous (fun t => segmentPoint (a t) (b t) x)) ∧
    (∀ t s i, ∃ L : R3 →ᵃ[ℝ] R3, ∀ x ∈ segmentFiber i,
      segmentPoint (a s) (b s) x = L (segmentPoint (a t) (b t) x)) := by
  classical
  let F := fun w => segmentPoint (a w) (b w)
  let U := @segmentFiber ι
  have img (w i) : F w '' U i = segment ℝ (a w i) (b w i) := by
    rw [segment_eq_image_lineMap]
    ext x
    constructor
    · rintro ⟨⟨j,u⟩,rfl,rfl⟩
      exact ⟨u,u.2,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨(i,⟨u,hu⟩),rfl,rfl⟩
  have poly (w i) : HasCutPlanes (F w '' U i) ∧ IsCompact (F w '' U i) := by
    rw [img]
    refine ⟨?_,?_⟩
    · simpa only [Finset.coe_pair,convexHull_pair] using cuts_convexHull ({a w i,b w i} : Finset R3)
    · rw [← convexHull_pair]
      exact ((finite_singleton (b w i)).insert (a w i)).isCompact_convexHull ℝ
  have cont (p : ι × unitInterval) : Continuous (fun w => F w p) := by
    simp only [F,segmentPoint,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add]
    exact ((continuous_const (y := (p.2:ℝ))).smul ((cb p.1).sub (ca p.1))).add (ca p.1)
  have af (w z i) : ∃ A : R3 →ᵃ[ℝ] R3, ∀ x ∈ U i, F z x = A (F w x) := by
    obtain ⟨A,ha,hb⟩ := affine_segment_values (a w i) (b w i) (a z i) (b z i) (fun he => by
      simpa [segmentPoint] using agree w z (i,0) (i,1) (by simpa [segmentPoint] using he))
    refine ⟨A,?_⟩
    rintro ⟨j,u⟩ (hj : j = i)
    subst j
    simp [F,segmentPoint,A.apply_lineMap,ha,hb]
  exact ⟨poly,cont,af⟩

/-- A finite graph of moving straight segments admits pointwise ambient PL
transport whenever its parameter coincidences persist. -/
theorem finitePL_of_segment_motion {T ι : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    [Finite ι] (a b : T → ι → R3) (ca : ∀ i, Continuous (fun t => a t i)) (cb : ∀ i, Continuous (fun t => b t i))
    (agree : ∀ t s i j (u v : unitInterval),
      AffineMap.lineMap (a t i) (b t i) (u:ℝ) = AffineMap.lineMap (a t j) (b t j) (v:ℝ) →
      AffineMap.lineMap (a s i) (b s i) (u:ℝ) = AffineMap.lineMap (a s j) (b s j) (v:ℝ)) (t s : T) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ ∀ i (u : unitInterval),
      g (AffineMap.lineMap (a t i) (b t i) (u:ℝ)) = AffineMap.lineMap (a s i) (b s i) (u:ℝ) := by
  let F := fun w => segmentPoint (a w) (b w)
  have ag (w z : T) (x y : ι × unitInterval) : F w x = F w y → F z x = F z y :=
    agree w z x.1 y.1 x.2 y.2
  obtain ⟨poly,cont,affine⟩ := segment_motion_data a b ca cb ag
  obtain ⟨g,h,e⟩ := finitePL_of_polyhedral_motion F segmentFiber (fun x => ⟨x.1,rfl⟩) poly cont ag affine t s
  exact ⟨g,h,fun i u => e (i,u)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
