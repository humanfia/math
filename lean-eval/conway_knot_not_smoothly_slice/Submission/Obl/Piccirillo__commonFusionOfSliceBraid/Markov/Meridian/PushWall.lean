import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.ConjugateMotion
import Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.Meridian

open Set Function Topology LeanEval.KnotTheory
open Lib.PolyhedralPairs Lib.PolygonalMoves
open Piccirillo__collarTriangulatedRegion (Formulas)
open Piccirillo__rectangularLinkOfGridReading (finitePL_trans)
open scoped NNReal

private theorem shift_inside (b : AffineBasis (Fin 4) ℝ R3) (i : Fin 4) {c x : R3}
    (hc : c ∈ interior (solid b)) (hx : x ∈ solid b) {a : ℝ} (pos : 0 < a) (bound : a ≤ b.coord i x) :
    x + a • (c-b i) ∈ interior (solid b) := by
  rw [solid,b.interior_convexHull] at hc ⊢
  rw [solid,b.convexHull_eq_nonneg_coord] at hx
  intro m
  have delta : (b.coord m).linear (c-b i) = b.coord m c-b.coord m (b i) :=
    (b.coord m).linear_apply_vsub c (b i)
  rw [add_comm x,← vadd_eq_add,AffineMap.map_vadd,map_smul,vadd_eq_add,smul_eq_mul,delta,b.coord_apply]
  have gain := mul_pos pos (hc m)
  split
  · rename_i h
    subst m
    linarith
  · simp only [sub_zero]
    exact add_pos_of_pos_of_nonneg gain (hx m)

/-- On the side with larger `i` coordinate, move some of its mass to an
interior point. The map fixes the other closed side and can have support in
any prescribed neighborhood of the part of the wall to be moved. -/
theorem push_one_side (b : AffineBasis (Fin 4) ℝ R3) (i j : Fin 4) {C U : Set R3}
    (compact : IsCompact C) (op : IsOpen U) (inside : C ⊆ U) :
    ∃ (k : R3 ≃ₜ R3) (K : Set R3), FinitePL k ∧ IsCompact K ∧ K ⊆ U ∧ EqOn k id Kᶜ ∧
      (∀ x, b.coord i x ≤ b.coord j x → k x = x) ∧ MapsTo k (solid b) (solid b) ∧
      ∀ x ∈ C, x ∈ solid b → b.coord j x < b.coord i x → k x ∈ interior (solid b) := by
  classical
  obtain ⟨β,L,K,lip,form,kc,kU,nonneg,onC,off⟩ := exists_affine_cutoff compact op inside
  let d := b.coord i - b.coord j
  let w (x : R3) := min (β x) (max 0 (d x))
  obtain ⟨M,lipd⟩ := d.lipschitzWith_of_finiteDimensional
  have fw : Formulas w := form.min ((Formulas.const 0).max (Formulas.affine d))
  have quiet : EqOn w 0 Kᶜ := fun x hx => by simp [w,off hx]
  obtain ⟨η,ηpos,shift⟩ := small_weighted_displacements (lip.min (lipd.const_max 0)) fw kc quiet
  let c := Finset.univ.centroid ℝ b
  have hc : c ∈ interior (solid b) := b.centroid_mem_interior_convexHull
  let v := c - b i
  let e := min 1 (η/(‖v‖+1))
  have ep : 0 < e := lt_min zero_lt_one (div_pos ηpos (by positivity))
  have one : e ≤ 1 := min_le_left ..
  have small : ‖e • v‖ < η := by
    have he : e * (‖v‖+1) ≤ η := (le_div_iff₀ (by positivity : 0 < ‖v‖+1)).mp (min_le_right ..)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ep]
    linarith
  obtain ⟨k,pl,eq⟩ := shift (e • v) small
  have eval (x : R3) : k x = x + (w x * e) • (c-b i) := by rw [eq,smul_smul]
  have wn (x : R3) : 0 ≤ w x := le_min (nonneg x) (le_max_left ..)
  have lew {x : R3} (hx : x ∈ solid b) : w x * e ≤ b.coord i x := by
    rw [solid,b.convexHull_eq_nonneg_coord] at hx
    calc
      w x * e ≤ w x := mul_le_of_le_one_right (wn x) one
      _ ≤ max 0 (d x) := min_le_right ..
      _ ≤ b.coord i x := max_le (hx i) (sub_le_self _ (hx j))
  refine ⟨k,K,pl,kc,kU,fun x hx => by simp [eq,off hx],?_,?_,?_⟩
  · intro x hx
    have h : d x ≤ 0 := sub_nonpos.mpr hx
    simp [eq,max_eq_left h,min_eq_right (nonneg x)]
  · intro x hx
    by_cases h : w x = 0
    · simpa [eval,h] using hx
    · rw [eval]
      exact interior_subset (shift_inside b i hc hx (mul_pos (lt_of_le_of_ne (wn x) (Ne.symm h)) ep) (lew hx))
  · intro x hx hxB lt
    have dpos : 0 < d x := sub_pos.mpr lt
    have wpos : 0 < w x := lt_min (zero_lt_one.trans_le (onC x hx)) (lt_max_of_lt_right dpos)
    exact eval x ▸ shift_inside b i hc hxB (mul_pos wpos ep) (lew hxB)

/-- A supported PL ambient map pushes both open sides of the marked
midplane into the interior while fixing the entire midplane pointwise. -/
theorem push_off_wall (b : AffineBasis (Fin 4) ℝ R3) {C U : Set R3}
    (compact : IsCompact C) (op : IsOpen U) (inside : C ⊆ U) :
    ∃ (k : R3 ≃ₜ R3) (K : Set R3), FinitePL k ∧ IsCompact K ∧ K ⊆ U ∧ EqOn k id Kᶜ ∧
      (∀ x, b.coord 0 x = b.coord 1 x → k x = x) ∧ MapsTo k (solid b) (solid b) ∧
      ∀ x ∈ C, x ∈ solid b → b.coord 0 x ≠ b.coord 1 x → k x ∈ interior (solid b) := by
  obtain ⟨f,F,pf,cf,sf,offF,fixF,mapF,inF⟩ := push_one_side b 0 1 compact op inside
  obtain ⟨g,G,pg,cg,sg,offG,fixG,mapG,inG⟩ := push_one_side b 1 0 compact op inside
  have gInt : MapsTo g (interior (solid b)) (interior (solid b)) := by
    intro x hx
    exact interior_mono (image_subset_iff.mpr mapG) (g.image_interior (solid b) ▸ mem_image_of_mem g hx)
  refine ⟨f.trans g,F ∪ G,finitePL_trans pf pg,cf.union cg,union_subset sf sg,?_,?_,mapG.comp mapF,?_⟩
  · intro x hx
    rw [Homeomorph.trans_apply,offF (fun h => hx (Or.inl h))]
    exact offG (fun h => hx (Or.inr h))
  · intro x eq
    rw [Homeomorph.trans_apply,fixF x eq.le,fixG x eq.ge]
  · intro x hx hxB neq
    rw [Homeomorph.trans_apply]
    rcases lt_or_gt_of_ne neq with lt | gt
    · rw [fixF x lt.le]
      exact inG x hx hxB lt
    · exact gInt (inF x hx hxB gt)

/-- In the solid tetrahedron its triangular midsection is cut out precisely
by equality of the two split barycentric coordinates. -/
theorem mem_midsection_iff (b : AffineBasis (Fin 4) ℝ R3) {x : R3} (hx : x ∈ solid b) :
    x ∈ convexHull ℝ ({midpoint ℝ (b 0) (b 1), b 2, b 3} : Set R3) ↔ b.coord 0 x = b.coord 1 x := by
  let d := b.coord 0-b.coord 1
  have c0 : d (b 0) = 1 := by simp [d]
  have c1 : d (b 1) = -1 := by simp [d]
  have c2 : d (b 2) = 0 := by simp [d]
  have c3 : d (b 3) = 0 := by simp [d]
  have cm : d (midpoint ℝ (b 0) (b 1)) = 0 := by rw [d.map_midpoint,c0,c1]; norm_num [midpoint_eq_smul_add]
  constructor
  · intro h
    apply sub_eq_zero.mp
    exact (convexHull_min (t := d ⁻¹' ({0} : Set ℝ)) (by
      rintro z (rfl | rfl | rfl) <;> assumption) ((convex_singleton (0:ℝ)).affine_preimage d)) h
  · intro eq
    let w := (2:ℝ)⁻¹ • (b 1-b 0)
    let f := (AffineMap.id ℝ R3) + ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight w).toAffineMap.comp d
    have fval (z : R3) : f z = z+d z • w := rfl
    have fv (i : Fin 4) : f (b i) ∈ ({midpoint ℝ (b 0) (b 1),b 2,b 3} : Set R3) := by
      fin_cases i
      · left; change f (b 0) = _; rw [fval,c0,one_smul,midpoint_eq_smul_add]; dsimp [w]; rw [invOf_eq_inv]; module
      · left; change f (b 1) = _; rw [fval,c1,neg_one_smul,midpoint_eq_smul_add]; dsimp [w]; rw [invOf_eq_inv]; module
      · change f (b 2) ∈ _; rw [fval,c2,zero_smul,add_zero]; simp
      · change f (b 3) ∈ _; rw [fval,c3,zero_smul,add_zero]; simp
    have inc : f '' solid b ⊆ convexHull ℝ ({midpoint ℝ (b 0) (b 1),b 2,b 3} : Set R3) := by
      rw [solid,AffineMap.image_convexHull]
      exact convexHull_mono (by rintro _ ⟨_,⟨i,rfl⟩,rfl⟩; exact fv i)
    have dz : d x = 0 := sub_eq_zero.mpr eq
    simpa [fval,dz] using inc (mem_image_of_mem f hx)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.Meridian
