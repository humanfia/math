import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.PlanarLevels
import Mathlib.Topology.TietzeExtension

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)
open MeridianBall (Plane triangle)

/-- The height on a disk may be merely continuous away from the end cap.
Finite affine formulas inside one height band suffice to resolve a level
there into pairwise disjoint polygonal rims in the disk parameters. -/
theorem regular_cap_level (p : AffineBasis (Fin 3) ℝ Plane) (H : C(triangle p,ℝ))
    (rim : ∀ x : triangle p, x.val ∈ frontier (triangle p) → H x ≤ 0)
    (F : Finset (Plane →ᵃ[ℝ] ℝ))
    (affine : ∀ x : triangle p, H x ∈ Ioo (0:ℝ) 1 → ∃ L ∈ F, H x = L x.val) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ J : Finset PolygonalCircle,
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint i.carrier j.carrier) ∧
      (∀ j ∈ J, j.carrier ⊆ interior (triangle p)) ∧
      ∀ x : triangle p, H x = t ↔ ∃ j ∈ J, x.val ∈ j.carrier := by
  classical
  let A := triangle p
  have ca : IsClosed A := ((finite_range p).isCompact_convexHull ℝ).isClosed
  obtain ⟨G,hG⟩ := H.exists_restrict_eq ca
  have extH (x : A) : G x.val = H x := DFunLike.congr_fun hG x
  let clip (x : Plane) := max 0 (min 1 (G x))
  have cf : Continuous clip := continuous_const.max (continuous_const.min G.continuous)
  let f := A.piecewise clip (fun _ => 0)
  have fc : Continuous f := by
    apply Continuous.piecewise _ cf continuous_const
    intro x hx
    have low := rim ⟨x,ca.frontier_subset hx⟩ hx
    rw [← extH] at low
    exact max_eq_left ((min_le_right _ _).trans low)
  have onA (x : A) : f x.val = max 0 (min 1 (H x)) := by
    rw [show f x.val = clip x.val from piecewise_eq_of_mem _ _ _ x.property]
    exact congrArg (fun y : ℝ => max 0 (min 1 y)) (extH x)
  have outside (x : Plane) (hx : x ∉ interior A) : f x = 0 := by
    by_cases ha : x ∈ A
    · have low := rim ⟨x,ha⟩ ⟨subset_closure ha,hx⟩
      exact (onA ⟨x,ha⟩).trans (max_eq_left ((min_le_right _ _).trans low))
    · exact piecewise_eq_of_notMem _ _ _ ha
  have bound (x : Plane) : f x ≤ 1 := by
    by_cases ha : x ∈ A
    · rw [onA ⟨x,ha⟩]
      exact max_le zero_le_one (min_le_left ..)
    · rw [outside x (fun hi => ha (interior_subset hi))]
      exact zero_le_one
  let Z := AffineMap.const ℝ Plane (0:ℝ)
  let O := AffineMap.const ℝ Plane (1:ℝ)
  let B := insert Z (insert O F)
  have ff : Formulas f := by
    refine ⟨B,fun z => ?_⟩
    have zero (hz : f z = 0) : ∃ L ∈ B, f z = L z := ⟨Z,Finset.mem_insert_self ..,hz⟩
    have one (hz : f z = 1) : ∃ L ∈ B, f z = L z :=
      ⟨O,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hz⟩
    by_cases hz : z ∈ A
    · let x : A := ⟨z,hz⟩
      by_cases low : H x ≤ 0
      · exact zero ((onA x).trans (max_eq_left ((min_le_right ..).trans low)))
      by_cases high : 1 ≤ H x
      · exact one ((onA x).trans (by rw [min_eq_left high,max_eq_right zero_le_one]))
      have inBand : H x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_not_ge low,lt_of_not_ge high⟩
      obtain ⟨L,mem,value⟩ := affine x inBand
      refine ⟨L,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem),(onA x).trans ?_⟩
      rw [min_eq_right inBand.2.le,max_eq_right inBand.1.le]
      exact value
    · exact zero (outside z (fun h => hz (interior_subset h)))
  obtain ⟨t,ht,J,dis,level⟩ := MeridianBall.regular_planar_levels p f fc ff bound outside
    (show (0:ℝ) ≤ 0 from le_rfl) zero_lt_one
  refine ⟨t,ht,J,dis,?_,?_⟩
  · intro j hj z hz
    by_contra ho
    exact ht.1.ne ((outside z ho).symm.trans ((level z).2 ⟨j,hj,hz⟩))
  · intro x
    rw [← level,onA x]
    constructor
    · rintro eq
      rw [eq,min_eq_right ht.2.le,max_eq_right ht.1.le]
    · intro eq
      rcases max_choice (0:ℝ) (min 1 (H x)) with low | active
      · exact False.elim (ht.1.ne (low.symm.trans eq))
      rcases min_choice (1:ℝ) (H x) with high | interior
      · exact False.elim (ht.2.ne (eq.symm.trans (active.trans high)))
      exact (active.trans interior).symm.trans eq


/-- Choose a regular polygonal level inside any cap interval in the original
height scale. The finite family of formulas is local to that interval. -/
theorem regular_cap_level_between (p : AffineBasis (Fin 3) ℝ Plane) (H : C(triangle p,ℝ))
    {a b : ℝ} (ab : a < b)
    (rim : ∀ x : triangle p, x.val ∈ frontier (triangle p) → H x ≤ a)
    (F : Finset (Plane →ᵃ[ℝ] ℝ))
    (affine : ∀ x : triangle p, H x ∈ Ioo a b → ∃ L ∈ F, H x = L x.val) :
    ∃ t ∈ Ioo a b, ∃ J : Finset PolygonalCircle,
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint i.carrier j.carrier) ∧
      (∀ j ∈ J, j.carrier ⊆ interior (triangle p)) ∧
      ∀ x : triangle p, H x = t ↔ ∃ j ∈ J, x.val ∈ j.carrier := by
  classical
  have gap : 0 < b-a := sub_pos.mpr ab
  let h : C(triangle p,ℝ) := ⟨fun x => (H x-a)/(b-a),(H.continuous.sub continuous_const).div_const _⟩
  let scale (L : Plane →ᵃ[ℝ] ℝ) : Plane →ᵃ[ℝ] ℝ := (b-a)⁻¹ • (L - AffineMap.const ℝ Plane a)
  have lim (x : triangle p) (hx : x.val ∈ frontier (triangle p)) : h x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (rim x hx)) gap.le
  have formulas (x : triangle p) (hx : h x ∈ Ioo (0:ℝ) 1) : ∃ L ∈ F.image scale, h x = L x.val := by
    obtain ⟨low,high⟩ := hx
    change 0 < (H x-a)/(b-a) at low
    change (H x-a)/(b-a) < 1 at high
    have lo := (div_pos_iff_of_pos_right gap).1 low
    have hi := (div_lt_one gap).1 high
    obtain ⟨L,hL,eq⟩ := affine x ⟨sub_pos.mp lo,by linarith⟩
    refine ⟨scale L,Finset.mem_image_of_mem _ hL,?_⟩
    change (H x-a)/(b-a) = (b-a)⁻¹ * (L x.val-a)
    rw [eq,div_eq_inv_mul]
  obtain ⟨t,ht,J,dis,inside,levels⟩ := regular_cap_level p h lim _ formulas
  have lo := mul_pos ht.1 gap
  have hi : t*(b-a) < b-a := by simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 gap
  refine ⟨a+t*(b-a),⟨by linarith,by linarith⟩,J,dis,inside,fun x => ?_⟩
  rw [← levels]
  change H x = a + t*(b-a) ↔ (H x-a)/(b-a) = t
  rw [div_eq_iff gap.ne']
  constructor <;> intro eq <;> linarith

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
