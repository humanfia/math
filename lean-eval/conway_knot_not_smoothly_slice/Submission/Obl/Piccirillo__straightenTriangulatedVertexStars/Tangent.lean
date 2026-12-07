import Mathlib
import ChallengeDeps

/-! Directional blow-up on a finite convex cover. Using a one-sided ray
derivative makes the tangential linear formula independent of the choice
of an incident closed simplex. -/

open Set Filter Function Metric LeanEval.KnotTheory
open scoped Topology NNReal

namespace Submission.Obl.Piccirillo__straightenTriangulatedVertexStars

noncomputable def tangentMap (g : R3 → R3) (c w : R3) : R3 :=
  derivWithin (fun t : ℝ => g (c + t • w)) (Ici 0) 0

/-- If a nonzero-length initial ray lies in a convex piece, the one-sided
derivative is computed by the ambient formula of that piece. -/
theorem hasDeriv_ray_of_formula {g u : R3 → R3} {c w : R3} {S : Set R3}
    (hconv : Convex ℝ S) (eq : EqOn g u S) (hu : DifferentiableAt ℝ u c)
    (hc : c ∈ S) {r : ℝ} (hr : 0 < r) (hw : c + r • w ∈ S) :
    HasDerivWithinAt (fun t : ℝ => g (c + t • w)) (fderiv ℝ u c w) (Ici 0) 0 := by
  have line : HasDerivAt (fun t : ℝ => c + t • w) w 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const w).const_add c)
  have du : HasDerivAt (fun t : ℝ => u (c + t • w)) (fderiv ℝ u c w) 0 := by
    simpa [comp_def] using (hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp))
  apply du.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (by simp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht htr
  apply eq
  have h := hconv.mapsTo_lineMap hc hw
    (show t/r ∈ Icc 0 1 from ⟨div_nonneg ht hr.le, (div_le_one hr).mpr htr.le⟩)
  simpa only [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul,
    div_mul_cancel₀ _ hr.ne', add_comm (t • w) c] using h

/-- Excluding the finitely many closed sets missing c leaves a neighborhood
where membership always implies incidence at c. -/
theorem eventually_incident {ι : Type*} [Finite ι] (S : ι → Set R3)
    (cl : ∀ i, IsClosed (S i)) (c : R3) : ∀ᶠ x in 𝓝 c, ∀ i, x ∈ S i → c ∈ S i := by
  apply eventually_all.mpr
  intro i
  by_cases h : c ∈ S i
  · exact Eventually.of_forall (fun _ _ => h)
  · filter_upwards [(cl i).isOpen_compl.mem_nhds h] with y hy using fun h' => (hy h').elim

/-- An incident piece covering a short positive segment exists in every
direction at an interior point of the finite cover. -/
theorem ray_in_piece {ι : Type*} [Finite ι] (S : ι → Set R3) (cl : ∀ i, IsClosed (S i))
    {c : R3} (cover : ∀ᶠ x in 𝓝 c, ∃ i, x ∈ S i) (w : R3) :
    ∃ (i : ι) (r : ℝ), c ∈ S i ∧ 0 < r ∧ c + r • w ∈ S i := by
  have h : Tendsto (fun t : ℝ => c + t • w) (𝓝[>] 0) (𝓝 c) := by
    have ct : Continuous (fun t : ℝ => c + t • w) := by fun_prop
    simpa only [zero_smul,add_zero] using (ct.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  obtain ⟨r, ⟨⟨i,hi⟩, hinc⟩, hr⟩ := (Filter.Eventually.and
    (h.eventually (cover.and (eventually_incident S cl c)))
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
  exact ⟨i,r,hinc i hi,hr,hi⟩

theorem tangentMap_formula {g u : R3 → R3} {c w : R3} {S : Set R3}
    (hconv : Convex ℝ S) (eq : EqOn g u S) (hu : DifferentiableAt ℝ u c)
    (hc : c ∈ S) {r : ℝ} (hr : 0 < r) (hw : c + r • w ∈ S) :
    tangentMap g c w = fderiv ℝ u c w :=
  (hasDeriv_ray_of_formula hconv eq hu hc hr hw).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- The blow-up is homogeneous and its normalized secants converge pointwise
from positive scales. -/
theorem tangentMap_spec {ι : Type*} [Finite ι] (S : ι → Set R3) (cl : ∀ i, IsClosed (S i))
    (cv : ∀ i, Convex ℝ (S i)) {c : R3} (cover : ∀ᶠ x in 𝓝 c, ∃ i, x ∈ S i)
    {g : R3 → R3} (u : ι → R3 → R3) (eq : ∀ i, EqOn g (u i) (S i))
    (du : ∀ i, c ∈ S i → DifferentiableAt ℝ (u i) c) :
    (∀ r : ℝ, 0 < r → ∀ w, tangentMap g c (r • w) = r • tangentMap g c w) ∧
    ∀ w, Tendsto (fun t : ℝ => t⁻¹ • (g (c + t • w) - g c)) (𝓝[>] 0) (𝓝 (tangentMap g c w)) := by
  constructor
  · intro r hr w
    obtain ⟨i,s,hc,hs,hw⟩ := ray_in_piece S cl cover w
    have hs' : c + (s/r) • (r • w) ∈ S i := by rwa [smul_smul, div_mul_cancel₀ _ hr.ne']
    rw [tangentMap_formula (cv i) (eq i) (du i hc) hc (div_pos hs hr) hs',
      tangentMap_formula (cv i) (eq i) (du i hc) hc hs hw, map_smul]
  · intro w
    obtain ⟨i,s,hc,hs,hw⟩ := ray_in_piece S cl cover w
    have h := hasDeriv_ray_of_formula (cv i) (eq i) (du i hc) hc hs hw
    rw [tangentMap, h.derivWithin (uniqueDiffWithinAt_Ici 0)]
    have lim := hasDerivWithinAt_iff_tendsto_slope.mp h
    simp only [Ici_sdiff_left] at lim
    apply lim.congr
    intro t
    simp [slope_def_module]

end Submission.Obl.Piccirillo__straightenTriangulatedVertexStars
