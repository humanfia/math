import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas
import Mathlib.Analysis.Convex.Gauge

open Set Function Filter Topology
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RimCone
noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A compact convex body with its radial center at the origin. -/
structure Body (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  region : Set E
  compact : IsCompact region
  convex : Convex ℝ region
  center : region ∈ 𝓝 0

namespace Body
variable (K : Body E)

theorem radius_pos {x : E} (hx : x ≠ 0) : 0 < gauge K.region x :=
  (gauge_pos (absorbent_nhds_zero K.center)
    (NormedSpace.isVonNBounded_of_isBounded ℝ K.compact.isBounded)).mpr hx

theorem radius_rim (y : frontier K.region) : gauge K.region y.val = 1 :=
  (gauge_eq_one_iff_mem_frontier K.convex K.center).mpr y.2

theorem rim_ne (y : frontier K.region) : y.val ≠ 0 := by
  intro eq
  have r := K.radius_rim y
  rw [eq,gauge_zero] at r
  exact zero_ne_one r

def direction (x : E) (hx : x ≠ 0) : frontier K.region :=
  ⟨(gauge K.region x)⁻¹ • x, (gauge_eq_one_iff_mem_frontier K.convex K.center).mp (by
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr (gauge_nonneg x)),smul_eq_mul,
      inv_mul_cancel₀ (K.radius_pos hx).ne'])⟩

theorem radius_direction (x : E) (hx : x ≠ 0) :
    gauge K.region x • (K.direction x hx).val = x := by
  exact smul_inv_smul₀ (K.radius_pos hx).ne' x

theorem continuous_direction : Continuous (fun x : ({0}ᶜ : Set E) =>
    K.direction x.val x.2) := by
  apply Continuous.subtype_mk
  exact (((continuous_gauge K.convex K.center).comp continuous_subtype_val).inv₀
    (fun x => (K.radius_pos x.2).ne')).smul continuous_subtype_val

end Body

variable {K : Body E} {Q : Body H}

/-- Coning on every ray also extends the boundary map to the entire exterior. -/
def extend (e : frontier K.region ≃ₜ frontier Q.region) (x : E) : H := by
  classical
  exact if hx : x = 0 then 0 else gauge K.region x • (e (K.direction x hx)).val

theorem extend_zero (e : frontier K.region ≃ₜ frontier Q.region) : extend e 0 = 0 := by
  classical simp [extend]

theorem extend_ray (e : frontier K.region ≃ₜ frontier Q.region) (y : frontier K.region)
    (r : ℝ) (hr : 0 ≤ r) : extend e (r • y.val) = r • (e y).val := by
  classical
  rcases eq_or_lt_of_le hr with rfl|hp
  · simp [extend_zero]
  have ne := smul_ne_zero hp.ne' (K.rim_ne y)
  have eq : gauge K.region (r • y.val) = r := by
    rw [gauge_smul_of_nonneg hp.le,smul_eq_mul,K.radius_rim,mul_one]
  have dir : K.direction (r • y.val) ne = y := by
    apply Subtype.ext
    change (gauge K.region (r • y.val))⁻¹ • (r • y.val) = _
    rw [eq,inv_smul_smul₀ hp.ne']
  simp only [extend,dite_eq_right ne,eq,dir]

theorem continuous_extend (e : frontier K.region ≃ₜ frontier Q.region) : Continuous (extend e) := by
  classical
  have cg := continuous_gauge K.convex K.center
  have co : ContinuousOn (extend e) ({0}ᶜ : Set E) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply ((cg.comp continuous_subtype_val).smul
      (continuous_subtype_val.comp (e.continuous.comp K.continuous_direction))).congr
    intro x
    change gauge K.region x.val • (e (K.direction x.val x.2)).val = extend e x.val
    rw [extend,dite_eq_right (show x.val ≠ 0 from x.2)]
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨R,hr⟩ := Q.compact.isBounded.exists_norm_le
    rw [ContinuousAt,extend_zero]
    apply squeeze_zero_norm (a := fun x : E => gauge K.region x * R)
    · intro t
      by_cases ht : t = 0
      · simp [ht,extend_zero]
      · rw [extend,dite_eq_right ht,norm_smul,Real.norm_of_nonneg (gauge_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (hr _ (Q.compact.isClosed.frontier_subset (e (K.direction t ht)).2)) (gauge_nonneg _)
    · simpa using (cg.tendsto (0:E)).mul_const R
  · exact co.continuousAt (isOpen_compl_singleton.mem_nhds (by simpa using hx))

theorem extend_left_inverse (e : frontier K.region ≃ₜ frontier Q.region) :
    LeftInverse (extend e.symm) (extend e) := by
  intro x
  by_cases hx : x = 0
  · simp [hx,extend_zero]
  let y := K.direction x hx
  have back := K.radius_direction x hx
  have e₁ := extend_ray e y (gauge K.region x) (gauge_nonneg x)
  change extend e (gauge K.region x • (K.direction x hx).val) = _ at e₁
  rw [back] at e₁
  rw [e₁,extend_ray e.symm (e y) _ (gauge_nonneg x),e.symm_apply_apply]
  exact back

def ambient (e : frontier K.region ≃ₜ frontier Q.region) : E ≃ₜ H where
  toFun := extend e
  invFun := extend e.symm
  left_inv := extend_left_inverse e
  right_inv := extend_left_inverse e.symm
  continuous_toFun := continuous_extend e
  continuous_invFun := continuous_extend e.symm

theorem ambient_rim (e : frontier K.region ≃ₜ frontier Q.region) (y : frontier K.region) :
    ambient e y.val = (e y).val := by
  change extend e y.val = _
  simpa using extend_ray e y 1 zero_le_one

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RimCone
