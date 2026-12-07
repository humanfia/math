import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TransverseMeridianDisk
import Mathlib.Topology.UrysohnsLemma

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Metric Filter Function Geometry LeanEval.KnotTheory
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane IsTriangle)
open Submission.Lib.PolyhedralPairs (solid)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (ChartFormulas)

/-- In a topological cylinder with a PL triangular bottom rim, build a single
PL disk which covers every transverse coordinate under projection. All
meetings with any prescribed closed set of interior fibers may be confined
to a neighborhood of their upper endpoints. -/
theorem raised_meridian_disk (b : AffineBasis (Fin 4) ℝ R3)
    (p : AffineBasis (Fin 3) ℝ Plane) (h : R3 ≃ₜ R3)
    (nearby : ∀ x ∈ MeridianBall.sectionDisk b ∩ frontier (solid b),
      ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ᶠ y in 𝓝 x, ∃ L ∈ F, h y = L y)
    (v : R3) (vertical : (MeridianBall.sectionProjection b p).linear v = 0)
    {C : Set Plane} (closedC : IsClosed C) (middle : C ⊆ interior (MeridianBall.triangle p))
    {W V : Set R3} (ow : IsOpen W) (ov : IsOpen V)
    (cylinder : ∀ z ∈ MeridianBall.triangle p, ∀ s ∈ Icc (0 : ℝ) 1,
      h (s • v +ᵥ MeridianBall.sectionMap b p z) ∈ W)
    (cap : ∀ z ∈ C, h (v +ᵥ MeridianBall.sectionMap b p z) ∈ V) :
    ∃ (T : SimplicialComplex ℝ R3) (_ : T.faces.Finite) (d : MeridianBall.triangle p ≃ₜ T.space),
      T.space ⊆ W ∧ ChartFormulas d ∧
      (∀ x : MeridianBall.triangle p, x.val ∈ frontier (MeridianBall.triangle p) →
        (d x).val = h (MeridianBall.sectionMap b p x.val)) ∧
      MeridianBall.triangle p ⊆ (MeridianBall.sectionProjection b p ∘ h.symm) '' T.space ∧
      T.space ∩ (MeridianBall.sectionProjection b p ∘ h.symm) ⁻¹' C ⊆ V := by
  let A := MeridianBall.triangle p
  let m := MeridianBall.sectionMap b p
  let q := MeridianBall.sectionProjection b p
  let π : C(R3,Plane) := ⟨q ∘ h.symm,q.continuous_of_finiteDimensional.comp h.symm.continuous⟩
  have dis : Disjoint (frontier A) C := disjoint_interior_frontier.symm.mono_right middle
  obtain ⟨height,zero,one,bounds⟩ := exists_continuous_zero_one_of_isClosed isClosed_frontier closedC dis
  let g : C(Plane,R3) := ⟨fun z => height z • v +ᵥ m z,
    (height.continuous.smul (continuous_const (y := v))).vadd m.continuous_of_finiteDimensional⟩
  have sectionMap (z : Plane) : q (g z) = z := by
    change q (height z • v +ᵥ m z) = z
    rw [q.map_vadd,map_smul,vertical,smul_zero,zero_vadd]
    exact MeridianBall.leftInverse_sectionMap b p z
  have base (z : Plane) (hz : z ∈ frontier A) : g z = m z := by
    change height z • v +ᵥ m z = m z
    rw [show height z = 0 from zero hz,zero_smul,zero_vadd]
  let U := W ∩ ((π ⁻¹' C)ᶜ ∪ V)
  have openU : IsOpen U := ow.inter ((closedC.preimage π.continuous).isOpen_compl.union ov)
  have inside : MapsTo (h ∘ g) A U := by
    intro z hz
    refine ⟨cylinder z hz (height z) (bounds z),?_⟩
    by_cases hc : z ∈ C
    · right
      change h (height z • v +ᵥ m z) ∈ V
      rw [show height z = 1 from one hc,one_smul]
      exact cap z hc
    · left
      change ¬q (h.symm (h (g z))) ∈ C
      rwa [h.symm_apply_apply,sectionMap]
  let y := p 0
  have hy : y ∈ A := subset_convexHull ℝ _ (mem_range_self (0 : Fin 3))
  obtain ⟨T,ft,d,sub,charts,mark,_,_⟩ := triangulated_transverse_section b p h nearby g sectionMap
    base y hy openU isOpen_univ inside (mem_univ _)
  refine ⟨T,ft,d,sub.trans inter_subset_left,charts,mark,?_,?_⟩
  · have fixed (x : A) (hx : x.val ∈ frontier A) : π (d x).val = x.val := by
      change q (h.symm (d x).val) = x.val
      rw [mark x hx,h.symm_apply_apply]
      exact MeridianBall.leftInverse_sectionMap b p x.val
    intro z hz
    obtain ⟨x,eq⟩ := covers_triangle_of_fixed_rim (show IsTriangle A from ⟨p,p.ind,rfl⟩)
      (fun x : A => π (d x).val) (π.continuous.comp (continuous_subtype_val.comp d.continuous)) fixed hz
    exact ⟨(d x).val,(d x).property,eq⟩
  · intro x hx
    exact (sub hx.1).2.resolve_left (fun outside => outside hx.2)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
