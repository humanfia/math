-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CompareRoofs.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Clearance
import Submission.Obl.Piccirillo__rectangularLinkOfGridReading.FinitePLCalculus

/-! Relative linear bounds for nonnegative piecewise affine functions. -/

open Set LeanEval.KnotTheory Geometry
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__rectangularLinkOfGridReading (pieces_cuts)

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

private noncomputable def pack : ℝ × ℝ →ₗ[ℝ] R3 where
  toFun p := WithLp.toLp 2 ![p.1,p.2,0]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' a p := by ext i; fin_cases i <;> simp

private noncomputable def component (i : Fin 3) : R3 →ᵃ[ℝ] ℝ :=
  (EuclideanSpace.proj i).toLinearMap.toAffineMap

/-- On a compact polyhedron, a nonnegative PL function dominates a rescaling of
every continuous PL function which is nonpositive on its zero set. This includes
polyhedra with empty ambient interior. -/
theorem compare_roofs {S : Set R3} (hS : IsCompact S) (hcut : HasCutPlanes S)
    {f g : R3 → ℝ} (fc : Continuous f) (gc : Continuous g) (ff : Formulas f) (gf : Formulas g)
    (hp : ∀ z ∈ S, 0 ≤ g z) (hz : ∀ z ∈ S, g z = 0 → f z ≤ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ S, a * f z ≤ g z := by
  classical
  let v (x : R3) := pack (f x,g x)
  have vc : Continuous v := pack.continuous_of_finiteDimensional.comp (fc.prodMk gc)
  have vf : Formulas v := (Formulas.affine pack.toAffineMap).comp (ff.pair gf)
  obtain ⟨T,ht⟩ := pieces_cuts vc vf
  obtain ⟨F,hF⟩ := hcut
  let A := ofForms (F ∪ T.forms)
  have hcells := hF A (fun _ h => mem_ofForms (Finset.mem_union_left _ h))
  let H := complex A S
  have hs : H.space = S := space_eq_of_cells hS.isBounded hcells
  obtain ⟨m,hm⟩ := ((finite_B (T := A)).image fun x => f x / g x).bddAbove
  let M := max 1 m
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  have hbound (x : R3) (hx : x ∈ B A) (hxS : x ∈ S) : f x ≤ M * g x := by
    obtain h | h := (hp x hxS).eq_or_lt
    · simpa only [← h,mul_zero] using hz x hxS h.symm
    · exact (div_le_iff₀ h).mp ((hm (mem_image_of_mem _ hx)).trans (le_max_right ..))
  refine ⟨M⁻¹,inv_pos.mpr hM,fun x hx => ?_⟩
  obtain ⟨s,hs',hx'⟩ := SimplicialComplex.mem_space_iff.mp (hs ▸ hx : x ∈ H.space)
  obtain ⟨b,hb,hDs⟩ := hull_subset_cell_of_face hs'
  obtain ⟨L,hL⟩ := ht b
  have hv (y) (hy : y ∈ convexHull ℝ (s : Set R3)) : v y = L y :=
    hL (fun p hh => hDs hy p (mem_ofForms (Finset.mem_union_right _ hh)))
  let w := (component 0).comp L - M • (component 1).comp L
  have hw (y) (hy : y ∈ convexHull ℝ (s : Set R3)) : w y = f y - M * g y := by
    change (L y) 0 - M * (L y) 1 = _
    rw [← hv y hy]
    rfl
  have hsub : (s : Set R3) ⊆ w ⁻¹' Iic 0 := by
    intro y hy
    have hy' := subset_convexHull ℝ (s : Set R3) hy
    change w y ≤ 0
    rw [hw y hy',sub_nonpos]
    exact hbound y (hs'.2.1.1 hy) (hcells b hb (hDs hy'))
  have hfin := convexHull_min hsub ((convex_Iic (0:ℝ)).affine_preimage w) hx'
  change w x ≤ 0 at hfin
  rw [hw x hx',sub_nonpos] at hfin
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ hM).mpr (by simpa only [mul_comm M] using hfin)

/-- Compact comparison in a plane requires only the two functions' global zero-set
inequality. The compact set itself can be arbitrary. -/
theorem compare_plane_roofs (q : Frame) {S : Set SlicePlane} (hS : IsCompact S)
    {f g : SlicePlane → ℝ} (fc : Continuous f) (gc : Continuous g)
    (ff : Formulas f) (gf : Formulas g) (hp : ∀ z, 0 ≤ g z)
    (hz : ∀ z, g z = 0 → f z ≤ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ S, a * f z ≤ g z := by
  let p := level q 0
  let d := flatten q
  obtain ⟨C,r,_,hin,_,hc,_,_⟩ := Submission.Lib.CubicalNeighborhood.exists_boxRegion
    (hS.image p.continuous_of_finiteDimensional) isOpen_univ (subset_univ _)
  obtain ⟨F,hF,_⟩ := Submission.Lib.CubicalNeighborhood.boxRegion_cuts C r
  have hcut : HasCutPlanes (Submission.Lib.CubicalNeighborhood.boxRegion C r) :=
    ⟨F,fun B hB x hx y hy => hF x hx y (fun l hl => hy l (hB hl))⟩
  obtain ⟨a,ha,h⟩ := compare_roofs hc hcut (fc.comp d.continuous_of_finiteDimensional)
    (gc.comp d.continuous_of_finiteDimensional) (ff.comp (Formulas.affine d))
    (gf.comp (Formulas.affine d)) (fun z _ => hp (d z)) (fun z _ => hz (d z))
  refine ⟨a,ha,fun z hz => ?_⟩
  have he : d (p z) = z := flatten_level q 0 z
  simpa only [Function.comp_apply,he] using h (p z) (interior_subset (hin (mem_image_of_mem p hz)))

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
