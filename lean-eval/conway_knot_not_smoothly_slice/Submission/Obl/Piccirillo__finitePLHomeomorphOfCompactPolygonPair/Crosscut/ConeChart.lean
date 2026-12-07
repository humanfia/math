import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.ArcClock
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.CylinderFrame
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweepTriangles

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Filter Function AffineMap LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)

noncomputable section

def coneDomain : Set R3 := {x | 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0}

theorem coneDomain_convex : Convex ℝ coneDomain := by
  intro x hx y hy a b ha hb sum
  obtain ⟨x0,xy,xb,xz⟩ := hx
  obtain ⟨y0,yy,yb,yz⟩ := hy
  change 0 ≤ a*x 0 + b*y 0 ∧ a*x 0+b*y 0 ≤ a*x 1+b*y 1 ∧ a*x 1+b*y 1 ≤ 1 ∧ a*x 2+b*y 2 = 0
  exact ⟨add_nonneg (mul_nonneg ha x0) (mul_nonneg hb y0),
    add_le_add (mul_le_mul_of_nonneg_left xy ha) (mul_le_mul_of_nonneg_left yy hb),
    by linarith [mul_le_mul_of_nonneg_left xb ha,mul_le_mul_of_nonneg_left yb hb],by rw [xz,yz]; ring⟩

def baseA : R3 := point 0 1 0
def baseB : R3 := point 1 1 0

theorem base_frame : baseA ∈ coneDomain ∧ baseB ∈ coneDomain ∧ (0:R3) ∈ coneDomain ∧ Independent baseA baseB 0 := by
  refine ⟨by norm_num [coneDomain,baseA,point],by norm_num [coneDomain,baseB,point],by simp [coneDomain],?_⟩
  intro u v w
  refine ⟨(v-u) • coord 0 + (u-w) • coord 1 + AffineMap.const ℝ R3 w,?_,?_,?_⟩
  · change (v-u)*0 + (u-w)*1 + w = u
    ring
  · change (v-u)*1 + (u-w)*1 + w = v
    ring
  · change (v-u)*0 + (u-w)*0 + w = w
    ring

def conePoint (tip : R3) (f : ℝ → R3) (x : R3) : R3 :=
  lineMap tip (f (x 0 / x 1)) (x 1)

private def coneFormula (tip : R3) (A : ℝ →ᵃ[ℝ] R3) : R3 →ᵃ[ℝ] R3 :=
  (A.linear.comp (EuclideanSpace.proj (0 : Fin 3)).toLinearMap +
    (EuclideanSpace.proj (1 : Fin 3)).toLinearMap.smulRight (A 0-tip)).toAffineMap + AffineMap.const ℝ R3 tip

theorem cone_formulas (tip : R3) {f : ℝ → R3} (hf : Formulas f) :
    ∃ G : Finset (R3 →ᵃ[ℝ] R3), (∀ L ∈ G, L 0 = tip) ∧
      ∀ x, ∃ L ∈ G, conePoint tip f x = L x := by
  classical
  obtain ⟨F,sel⟩ := hf
  refine ⟨insert (AffineMap.const ℝ R3 tip) (F.image (coneFormula tip)),?_,?_⟩
  · intro L hL
    rcases Finset.mem_insert.mp hL with rfl | hL
    · rfl
    · obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hL
      change A.linear 0 + (0:ℝ) • (A 0-tip) + tip = tip
      simp
  · intro x
    by_cases t : x 1 = 0
    · exact ⟨_,Finset.mem_insert_self ..,by simp [conePoint,t]⟩
    obtain ⟨A,hA,eq⟩ := sel (x 0/x 1)
    refine ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hA),?_⟩
    rw [conePoint,eq,lineMap_apply_module']
    change x 1 • (A (x 0/x 1)-tip)+tip = A.linear (x 0) + x 1 • (A 0-tip) + tip
    have de := congrFun A.decomp (x 0 / x 1)
    change A _ = A.linear _ + A 0 at de
    have cancel : x 1 • A.linear (x 0/x 1) = A.linear (x 0) := by
      rw [← map_smul,smul_eq_mul,mul_div_cancel₀ _ t]
    rw [de,add_sub_assoc,smul_add,cancel]

private theorem cone_at_zero (tip : R3) {f : ℝ → R3} (hf : Formulas f) : ContinuousAt (conePoint tip f) 0 := by
  obtain ⟨G,origin,forms⟩ := cone_formulas tip hf
  change Tendsto _ _ (𝓝 (conePoint tip f 0))
  have fixed : conePoint tip f 0 = tip := lineMap_apply_zero .. 
  rw [fixed,tendsto_def]
  intro U hU
  have germs : ∀ᶠ x in 𝓝 (0:R3), ∀ L ∈ G, L x ∈ U := (eventually_all_finset _).mpr fun L hl =>
    L.continuous_of_finiteDimensional.continuousAt.tendsto.eventually_mem (origin L hl ▸ hU)
  filter_upwards [germs] with x hx
  obtain ⟨L,hl,eq⟩ := forms x
  change conePoint tip f x ∈ U
  rw [eq]
  exact hx L hl

theorem cone_continuous (tip : R3) {f : ℝ → R3} (cf : Continuous f) (hf : Formulas f) :
    ContinuousOn (conePoint tip f) coneDomain := by
  intro x hx
  by_cases ht : x 1 = 0
  · have eq : x = 0 := by
      ext i
      fin_cases i
      · exact (show x 0 = 0 from le_antisymm (hx.2.1.trans_eq ht) hx.1)
      · exact ht
      · exact hx.2.2.2
    exact eq ▸ (cone_at_zero tip hf).continuousWithinAt
  · apply ContinuousAt.continuousWithinAt
    unfold conePoint
    simp only [lineMap_apply_module']
    have coeff (i : Fin 3) : ContinuousAt (fun z : R3 => z i) x := (EuclideanSpace.proj i).continuous.continuousAt
    exact ((coeff 1).smul ((cf.continuousAt.comp ((coeff 0).div (coeff 1) ht)).sub continuousAt_const)).add continuousAt_const

theorem cone_parameters {x : R3} (hx : x ∈ coneDomain) :
    x 1 ∈ Icc (0:ℝ) 1 ∧ x 0 / x 1 ∈ Icc (0:ℝ) 1 := by
  have ht := hx.1.trans hx.2.1
  refine ⟨⟨ht,hx.2.2.1⟩,div_nonneg hx.1 ht,?_⟩
  rcases ht.eq_or_lt with h|h
  · simp [← h]
  · exact (div_le_one h).mpr hx.2.1

theorem cone_injective (tip : R3) {f : ℝ → R3} (inj : InjOn f (Icc 0 1)) {Y : ℝ}
    (horizontal : ∀ t ∈ Icc (0:ℝ) 1, f t 1 = Y) (above : tip 1 ≠ Y) :
    InjOn (conePoint tip f) coneDomain := by
  intro x hx y hy eq
  have tx := cone_parameters hx
  have ty := cone_parameters hy
  have height (z : R3) (hz : z ∈ coneDomain) : conePoint tip f z 1 = z 1 * (Y-tip 1) + tip 1 := by
    rw [conePoint,lineMap_apply_module']
    change z 1 * (f _ 1-tip 1)+tip 1 = _
    rw [horizontal _ (cone_parameters hz).2]
  have read := congrArg (fun z : R3 => z 1) eq
  have t : x 1 = y 1 := (mul_left_inj' (sub_ne_zero.mpr above.symm)).mp
    (add_right_cancel ((height x hx).symm.trans (read.trans (height y hy))))
  have s : x 0 = y 0 := by
    by_cases n : x 1 = 0
    · exact (le_antisymm (hx.2.1.trans_eq n) hx.1).trans
        (le_antisymm (hy.2.1.trans_eq (t.symm.trans n)) hy.1).symm
    · rw [conePoint,conePoint,lineMap_apply_module',lineMap_apply_module',← t] at eq
      have e := sub_left_inj.mp ((smul_right_injective _ n) (add_right_cancel eq))
      exact (div_left_inj₀ n).mp (inj tx.2 (t ▸ ty.2) e)
  ext i
  fin_cases i
  · exact s
  · exact t
  · exact hx.2.2.2.trans hy.2.2.2.symm

theorem cone_base_values (tip : R3) (f : ℝ → R3) (t : ℝ) :
    conePoint tip f (lineMap baseA baseB t) = f t := by
  have e : lineMap baseA baseB t = point t 1 0 := by
    rw [lineMap_apply_module']
    ext i
    fin_cases i
    · change t*(1-0)+0 = t; ring
    · change t*(1-1)+1 = 1; ring
    · change t*(0-0)+0 = 0; ring
  rw [e]
  change lineMap tip (f (t/1)) 1 = f t
  simp

theorem cone_ray_values (tip : R3) (f : ℝ → R3) (j t : ℝ) :
    conePoint tip f (lineMap 0 (point j 1 0) t) = lineMap tip (f j) t := by
  have e : lineMap 0 (point j 1 0) t = point (t*j) t 0 := by
    rw [lineMap_apply_module']
    ext i
    fin_cases i
    · change t*(j-0)+0=t*j; ring
    · change t*(1-0)+0=t; ring
    · change t*(0-0)+0=0; ring
  rw [e]
  change lineMap tip (f ((t*j)/t)) t = _
  by_cases h : t = 0
  · simp [h]
  · rw [mul_div_cancel_left₀ _ h]

theorem cone_sides (tip : R3) (f : ℝ → R3) :
    conePoint tip f '' side baseA baseB = f '' Icc 0 1 ∧
    conePoint tip f '' side baseA 0 = side (f 0) tip ∧
    conePoint tip f '' side 0 baseB = side tip (f 1) := by
  have ray (j : ℝ) : conePoint tip f '' side 0 (point j 1 0) = side tip (f j) := by
    simp only [side,segment_eq_image_lineMap,image_image,cone_ray_values]
  refine ⟨?_,?_,ray 1⟩
  · simp only [side,segment_eq_image_lineMap,image_image,cone_base_values]
  · rw [show side baseA 0 = side 0 baseA from segment_symm ..,show side (f 0) tip = side tip (f 0) from segment_symm ..]
    exact ray 0

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
