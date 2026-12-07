import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolyhedralMotion
import Submission.Lib.CubicalNeighborhood
import Submission.Lib.TorusChartGluing

open Set Function Geometry Filter LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions Submission.Lib.PolygonalMoves Submission.Lib.CubicalNeighborhood
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- On a connected space a homeomorphism fixing a neighborhood of the
frontier cannot carry points across that frontier if one point stays on
its original side. -/
theorem mem_iff_of_fixed_near_frontier {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {K : Set X} (g : X ≃ₜ X) (near : ∀ x ∈ frontier K, (g : X → X) =ᶠ[𝓝 x] id)
    (seed : ∃ x, x ∈ K ↔ g x ∈ K) : ∀ x, x ∈ K ↔ g x ∈ K := by
  let A := {x | x ∈ K ↔ g x ∈ K}
  have away (x : X) (hx : x ∉ frontier K) : ∀ᶠ y in 𝓝 x, y ∈ K ↔ x ∈ K := by
    have hi : x ∈ interior K ∪ interior Kᶜ := compl_frontier_eq_union_interior (s := K) ▸ hx
    rcases hi with hi | hi
    · exact Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hi) fun _ hy => iff_of_true hy (interior_subset hi)
    · exact Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hi) fun _ hy => iff_of_false hy (interior_subset hi)
  have localSide (x : X) : ∀ᶠ y in 𝓝 x, y ∈ A ↔ x ∈ A := by
    by_cases hx : x ∈ frontier K
    · have gx : g x = x := (near x hx).self_of_nhds
      filter_upwards [near x hx] with y hy
      change (_ ↔ g y ∈ K) ↔ (_ ↔ g x ∈ K)
      simp only [hy,gx,id_eq,iff_self]
    · have gf : g x ∉ frontier K := fun h => hx ((g.injective ((near (g x) h).self_of_nhds)).symm ▸ h)
      filter_upwards [away x hx,g.continuous.continuousAt.eventually (away (g x) gf)] with y hy hgy
      change (y ∈ K ↔ g y ∈ K) ↔ (x ∈ K ↔ g x ∈ K)
      rw [hy,hgy]
  have op : IsOpen A := isOpen_iff_mem_nhds.mpr fun x hx => (localSide x).mono fun y h => h.mpr hx
  have co : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun x hx => (localSide x).mono fun y h => mt h.mp hx
  exact eq_univ_iff_forall.mp ((show IsClopen A from ⟨isOpen_compl_iff.mp co,op⟩).eq_univ seed)

/-- Retain a finite PL homeomorphism on a compact region whose frontier is
fixed on a neighborhood, and set it equal to the identity outside. -/
theorem finitePL_restrict_region {g : R3 ≃ₜ R3} (hg : FinitePL g) {K : Set R3}
    (ck : IsCompact K) (near : ∀ x ∈ frontier K, (g : R3 → R3) =ᶠ[𝓝 x] id) :
    ∃ h : R3 ≃ₜ R3, FinitePL h ∧ EqOn h g K ∧ EqOn h id Kᶜ := by
  classical
  obtain ⟨⟨B,cb,offB⟩,F,form⟩ := (finitePL_iff_formulas g).mp hg
  obtain ⟨z,hz⟩ := nonempty_compl.mpr cb.ne_univ
  have inv := mem_iff_of_fixed_near_frontier g near ⟨z,by rw [offB hz,id_eq]⟩
  have im : g '' K = K := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (inv y).mp hy
    · intro hx
      exact ⟨g.symm x,(inv _).mpr (by simpa using hx),g.apply_symm_apply _⟩
  let u := (g.image K).trans (Homeomorph.setCongr im)
  obtain ⟨h,inK,outK⟩ := Submission.Lib.TorusChartGluing.extend_fixed_region ck.isClosed u
    (fun x hx => Subtype.ext (near x.val hx).self_of_nhds)
  refine ⟨h,(finitePL_iff_formulas _).mpr ⟨⟨K,ck,outK⟩,insert (AffineMap.id ℝ R3) F,?_⟩,
    fun x hx => inK ⟨x,hx⟩,outK⟩
  intro x
  by_cases hx : x ∈ K
  · obtain ⟨A,hA,eq⟩ := form x
    exact ⟨A,Finset.mem_insert_of_mem hA,(inK ⟨x,hx⟩).trans eq⟩
  · exact ⟨_,Finset.mem_insert_self ..,outK hx⟩

/-- Any continuous marked polyhedral motion contained in a compact subset
of an open set has an ambient finite PL realization supported in that open
set. A stationary polyhedral neighborhood of the frontier allows restriction
without placing geometric assumptions on the chosen open set. -/
theorem finitePL_of_polyhedral_motion_in_open {T X ι : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    [Finite ι] (F : T → X → R3) (U : ι → Set X) (cover : ∀ x, ∃ i, x ∈ U i)
    (poly : ∀ t i, HasCutPlanes (F t '' U i) ∧ IsCompact (F t '' U i))
    (clock : ∀ x, Continuous (fun t => F t x))
    (consistent : ∀ t s x y, F t x = F t y → F s x = F s y)
    (affine : ∀ t s i, ∃ A : R3 →ᵃ[ℝ] R3, ∀ x ∈ U i, F s x = A (F t x))
    {C W : Set R3} (cC : IsCompact C) (oW : IsOpen W) (cw : C ⊆ W) (track : ∀ t x, F t x ∈ C)
    (t s : T) : ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g id Wᶜ ∧ ∀ x, g (F t x) = F s x := by
  classical
  obtain ⟨K,ck,inside,kw⟩ := exists_compact_between cC oW cw
  have cf := ck.of_isClosed_subset isClosed_frontier ck.isClosed.frontier_subset
  have fc : frontier K ⊆ Cᶜ := fun x hx hC => hx.2 (inside hC)
  obtain ⟨centers,r,_,guard,apart,ca,_⟩ := exists_boxRegion cf cC.isClosed.isOpen_compl fc
  let A := boxRegion centers r
  obtain ⟨cuts,hcuts,_⟩ := boxRegion_cuts centers r
  have polyA : HasCutPlanes A := ⟨cuts,fun _ h x hx y hy => hcuts x hx y (fun L hL => hy L (h hL))⟩
  let G (u : T) : X ⊕ A → R3 := Sum.elim (F u) Subtype.val
  let V : ι ⊕ Unit → Set (X ⊕ A) := Sum.elim (fun i => Sum.inl '' U i) (fun _ => range Sum.inr)
  have cv (x) : ∃ i, x ∈ V i := by
    rcases x with x|x
    · obtain ⟨i,hi⟩ := cover x
      exact ⟨Sum.inl i,mem_image_of_mem _ hi⟩
    · exact ⟨Sum.inr (),mem_range_self x⟩
  have geom (u i) : HasCutPlanes (G u '' V i) ∧ IsCompact (G u '' V i) := by
    rcases i with i|i
    · simpa only [G,V,Sum.elim_inl,image_image] using poly u i
    · simpa only [G,V,Sum.elim_inr,←range_comp,Function.comp_def,Subtype.range_coe] using And.intro polyA ca
  have cont (x) : Continuous (fun u => G u x) := by cases x with
    | inl x => exact clock x
    | inr x => exact continuous_const
  have eqv (u v x y) (eq : G u x = G u y) : G v x = G v y := by
    rcases x with x|x <;> rcases y with y|y
    · exact consistent u v x y eq
    · change F u x = y.val at eq
      exact (apart y.2 (eq ▸ track u x)).elim
    · change x.val = F u y at eq
      exact (apart x.2 (eq.symm ▸ track u y)).elim
    · exact eq
  have lin (u v i) : ∃ L : R3 →ᵃ[ℝ] R3, ∀ x ∈ V i, G v x = L (G u x) := by
    rcases i with i|i
    · obtain ⟨L,hL⟩ := affine u v i
      exact ⟨L,fun _ ⟨x,hx,eq⟩ => eq ▸ hL x hx⟩
    · exact ⟨AffineMap.id ℝ R3,fun _ ⟨x,eq⟩ => eq ▸ rfl⟩
  obtain ⟨g,hg,move⟩ := finitePL_of_polyhedral_motion G V cv geom cont eqv lin t s
  have fixed : EqOn g id A := fun z hz => move (Sum.inr ⟨z,hz⟩)
  obtain ⟨h,hh,inK,outK⟩ := finitePL_restrict_region hg ck fun x hx =>
    Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp (guard hx)) fun _ hy => fixed hy
  exact ⟨h,hh,outK.mono (compl_subset_compl.mpr kw),fun x =>
    (inK (interior_subset (inside (track t x)))).trans (move (Sum.inl x))⟩

/-- Labeled moving segments in a prescribed neighborhood are carried
pointwise and in their given affine parameters by a map supported there. -/
theorem finitePL_of_segment_motion_in_open {T ι : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    [Finite ι] (a b : T → ι → R3) (ca : ∀ i, Continuous (fun t => a t i))
    (cb : ∀ i, Continuous (fun t => b t i))
    (agree : ∀ t s (x y : ι × unitInterval), segmentPoint (a t) (b t) x = segmentPoint (a t) (b t) y →
      segmentPoint (a s) (b s) x = segmentPoint (a s) (b s) y)
    {C W : Set R3} (cC : IsCompact C) (oW : IsOpen W) (cw : C ⊆ W)
    (track : ∀ t x, segmentPoint (a t) (b t) x ∈ C) (t s : T) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g id Wᶜ ∧
      ∀ x, g (segmentPoint (a t) (b t) x) = segmentPoint (a s) (b s) x := by
  obtain ⟨poly,cont,affine⟩ := segment_motion_data a b ca cb agree
  exact finitePL_of_polyhedral_motion_in_open (fun u => segmentPoint (a u) (b u)) segmentFiber
    (fun x => ⟨x.1,rfl⟩) poly cont agree affine cC oW cw track t s

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
