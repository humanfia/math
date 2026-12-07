import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ProjectedSpanningDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianDiskParameters
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.Section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Metric Filter Function Geometry LeanEval.KnotTheory
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Lib.PolyhedralPairs (solid)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (ChartFormulas)

/-- A spanning graph may run along a thin tube to an arbitrarily prescribed
crossing neighborhood. A finite PL disk with the same base rim meets the
chosen physical line, and all its meetings occur in that neighborhood. -/
theorem triangulated_transverse_section (b : AffineBasis (Fin 4) ℝ R3)
    (p : AffineBasis (Fin 3) ℝ Plane) (h : R3 ≃ₜ R3)
    (nearby : ∀ x ∈ MeridianBall.sectionDisk b ∩ frontier (solid b),
      ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ᶠ y in 𝓝 x, ∃ L ∈ F, h y = L y)
    (g : C(Plane,R3)) (sectionMap : ∀ z, MeridianBall.sectionProjection b p (g z) = z)
    (base : ∀ z ∈ frontier (MeridianBall.triangle p), g z = MeridianBall.sectionMap b p z)
    (y : Plane) (hy : y ∈ MeridianBall.triangle p) {W V : Set R3} (ow : IsOpen W) (ov : IsOpen V)
    (inside : MapsTo (h ∘ g) (MeridianBall.triangle p) W) (tip : h (g y) ∈ V) :
    ∃ (T : SimplicialComplex ℝ R3) (_ : T.faces.Finite) (d : MeridianBall.triangle p ≃ₜ T.space),
      T.space ⊆ W ∧ ChartFormulas d ∧
      (∀ x : MeridianBall.triangle p, x.val ∈ frontier (MeridianBall.triangle p) →
        (d x).val = h (MeridianBall.sectionMap b p x.val)) ∧
      (T.space ∩ (MeridianBall.sectionProjection b p ∘ h.symm) ⁻¹' {y}).Nonempty ∧
      T.space ∩ (MeridianBall.sectionProjection b p ∘ h.symm) ⁻¹' {y} ⊆ V := by
  classical
  let A := MeridianBall.triangle p
  let D := MeridianBall.sectionDisk b
  let m := MeridianBall.sectionMap b p
  let q := MeridianBall.sectionProjection b p
  have lm := MeridianBall.leftInverse_sectionMap b p
  have ma : m '' A = D := MeridianBall.sectionMap_image b p
  have ca : IsCompact A := (finite_range p).isCompact_convexHull ℝ
  have border : m '' frontier A = D ∩ frontier (solid b) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have a := ca.isClosed.frontier_subset hx
      exact ⟨ma ▸ mem_image_of_mem m a,(MeridianBall.sectionMap_frontier b p a).2 hx⟩
    · rintro ⟨a,k⟩
      obtain ⟨x,hx,rfl⟩ := ma.symm ▸ a
      exact ⟨x,(MeridianBall.sectionMap_frontier b p hx).1 k,rfl⟩
  have projected (S : Set Plane) : q '' (m '' S) = S := lm.image_image _
  have injD : InjOn q D := by
    rintro z hz w hw eq
    obtain ⟨x,_,rfl⟩ := ma.symm ▸ hz
    obtain ⟨y,_,rfl⟩ := ma.symm ▸ hw
    exact congrArg m ((lm x).symm.trans (eq.trans (lm y)))
  obtain ⟨P,simple,pr⟩ := meridian_polygon_of_local_formulas b b.ind D rfl h nearby
  obtain ⟨v,vi,vr,ve⟩ := meridian_disk_parameters b b.ind D rfl
  let t : C(↥(closedBall (0:ℂ) 1),Plane) := ⟨q ∘ v,q.continuous_of_finiteDimensional.comp v.continuous⟩
  have ta : range t = A := (range_comp q v).trans ((congrArg (q '' ·) (vr.trans ma.symm)).trans (projected A))
  have te : t '' {z | ‖z.val‖ = 1} = frontier A :=
    (image_comp q v _).trans ((congrArg (q '' ·) (ve.trans border.symm)).trans (projected _))
  have tj : Injective t := fun x z eq => vi (injD (vr ▸ mem_range_self x) (vr ▸ mem_range_self z) eq)
  let disk : C(↥(closedBall (0:ℂ) 1),R3) := ⟨(h ∘ g) ∘ t,(h.continuous.comp g.continuous).comp t.continuous⟩
  have dj : Injective disk := h.injective.comp ((show LeftInverse q g from sectionMap).injective.comp tj)
  have dw : range disk ⊆ W := range_subset_iff.mpr fun z => inside (ta.subset (mem_range_self z))
  have edge : (h ∘ m) '' frontier A = P.image := (image_comp h m _).trans ((congrArg (h '' ·) border).trans pr.symm)
  have de : disk '' {z | ‖z.val‖ = 1} = P.image := by
    change ((h ∘ g) ∘ t) '' _ = _
    rw [image_comp,te]
    exact (show EqOn (h ∘ g) (h ∘ m) (frontier A) from fun z hz => congrArg h (base z hz)).image_eq.trans edge
  have compactFront : IsCompact (frontier A) := ca.of_isClosed_subset isClosed_frontier ca.isClosed.frontier_subset
  have cf : IsCompact (D ∩ frontier (solid b)) := border ▸ compactFront.image m.continuous_of_finiteDimensional
  obtain ⟨F,forms⟩ := compact_rim_formulas cf nearby
  let π : C(R3,Plane) := ⟨q ∘ h.symm,q.continuous_of_finiteDimensional.comp h.symm.continuous⟩
  apply localized_fiber_crossing p P simple ow ov disk dj dw de (h ∘ m)
    (h.continuous.comp m.continuous_of_finiteDimensional).continuousOn (h.injective.comp lm.injective).injOn edge
    (F.image (fun L => L.comp m)) _ π _ y hy
  · intro z eq
    have ty : t z = y := (sectionMap (t z)).symm.trans ((congrArg q (h.symm_apply_apply _)).symm.trans eq)
    change h (g (t z)) ∈ V
    exact (congrArg (fun z => h (g z)) ty).symm ▸ tip
  · intro z hz
    obtain ⟨L,hL,eq⟩ := forms _ (border ▸ mem_image_of_mem m hz)
    exact ⟨L.comp m,Finset.mem_image_of_mem _ hL,eq⟩
  · exact fun z _ => (congrArg q (h.symm_apply_apply _)).trans (lm z)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
