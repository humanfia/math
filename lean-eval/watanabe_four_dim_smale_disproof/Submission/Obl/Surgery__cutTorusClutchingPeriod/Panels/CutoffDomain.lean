import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderImages

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, CutoffDomain.lean. -/

/-!
# The Cartesian cutoff and its compact regular core

Every nonzero cutoff-error density lies away from the six diagonals and
inside a bounded set of vertex positions, for each fixed cutoff index.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open Set Function Filter Topology MeasureTheory CylinderSector
open scoped ContDiff

noncomputable section

def cylinderVertex (i : Fin 4) (x : Coord 19) : E := vertex (cylinderSpace x) i

theorem smooth_cylinderVertex (i : Fin 4) : ContDiff ℝ ∞ (cylinderVertex i) := (contDiff_vertex i).comp smooth_cylinderSpace

theorem isOpen_openCylinder : IsOpen openCylinder := by
  have hsep : IsOpen {x : Coord 19 | Injective (vertex (cylinderSpace x))} := by
    have he : {x : Coord 19 | Injective (vertex (cylinderSpace x))} =
        ⋂ i : Fin 4, ⋂ j : {j : Fin 4 // j ≠ i}, {x | cylinderVertex i x ≠ cylinderVertex j x} := by
      ext x
      simp only [mem_ofPred_eq,mem_iInter]
      exact ⟨fun h i j ↦ h.ne j.prop.symm,fun h i j he ↦ by_contra fun hn ↦ h i ⟨j,Ne.symm hn⟩ he⟩
    rw [he]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_ne_fun (smooth_cylinderVertex i).continuous (smooth_cylinderVertex j).continuous
  exact (isOpen_Ioo.preimage (continuous_apply (0 : Fin 19))).inter
    (((isOpen_Ioo.prod isOpen_Ioo).preimage (contDiff_parameter.comp smooth_cylinderSpace).continuous).inter hsep)

def closedCylinder : Set (Coord 19) := {x | x 0 ∈ Icc 0 1 ∧ cylinderSpace x ∈ configurations}

theorem openCylinder_subset : openCylinder ⊆ closedCylinder := fun _ hx ↦
  ⟨⟨hx.1.1.le,hx.1.2.le⟩,closed_base_of_open hx.2.1,hx.2.2⟩

theorem continuous_cylinderScale (k : Fin 10) : Continuous (cylinderScale k) := by
  induction k using Fin.addCases (m := 6) (n := 4) with
  | left e =>
    have he : cylinderScale (Fin.castAdd 4 e) = fun x ↦ ‖cylinderVertex (lastVertex e) x - cylinderVertex (firstVertex e) x‖ := by
      funext x; simp only [cylinderScale,Fin.addCases_left,cylinderVertex]
    rw [he]
    exact ((smooth_cylinderVertex _).continuous.sub (smooth_cylinderVertex _).continuous).norm
  | right i =>
    have he : cylinderScale (Fin.natAdd 6 i) = fun x ↦ inverseVertexRadius (cylinderVertex i x) := by
      funext x; simp only [cylinderScale,Fin.addCases_right,cylinderVertex]
    rw [he]
    exact Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.add ((smooth_cylinderVertex _).continuous.norm.pow 2)))
      (fun x ↦ (Real.sqrt_pos.mpr (by positivity : 0 < 1+‖cylinderVertex i x‖^2)).ne')

theorem cylinderScale_pos {x : Coord 19} (h : x ∈ closedCylinder) (k : Fin 10) : 0 < cylinderScale k x := by
  induction k using Fin.addCases (m := 6) (n := 4) with
  | left e =>
    simp only [cylinderScale,Fin.addCases_left]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (h.2.2.ne (endpoints_distinct e).symm))
  | right i =>
    simp only [cylinderScale,Fin.addCases_right,inverseVertexRadius]
    positivity

def plainCutoff (m : ℕ) (x : Coord 19) := ∏ k, Real.smoothTransition (m + Real.log (cylinderScale k x))

theorem smoothAt_plainCutoff (m : ℕ) {x : Coord 19} (hx : x ∈ closedCylinder) : ContDiffAt ℝ ∞ (plainCutoff m) x := by
  apply contDiffAt_prod
  intro k _
  apply Real.smoothTransition.contDiff.contDiffAt.comp x
  apply contDiffAt_const.add
  induction k using Fin.addCases (m := 6) (n := 4) with
  | left e =>
    have he : (fun y ↦ Real.log (cylinderScale (Fin.castAdd 4 e) y)) =
        fun y ↦ Real.log ‖cylinderVertex (lastVertex e) y - cylinderVertex (firstVertex e) y‖ := by funext y; simp only [cylinderScale,Fin.addCases_left,cylinderVertex]
    rw [he]
    have hn : cylinderVertex (lastVertex e) x - cylinderVertex (firstVertex e) x ≠ 0 :=
      sub_ne_zero.mpr (hx.2.2.ne (endpoints_distinct e).symm)
    exact ((contDiffAt_norm ℝ hn).comp x ((smooth_cylinderVertex _).sub (smooth_cylinderVertex _)).contDiffAt).log (norm_ne_zero_iff.mpr hn)
  | right i =>
    simp only [cylinderScale,Fin.addCases_right]
    exact (smooth_log_inverseVertexRadius.comp (smooth_cylinderVertex i)).contDiffAt

theorem cutoff_eventually_plain {χ : ℕ → Coord 19 → ℝ} (hχ : CylinderCutoffSpec χ) (m : ℕ) {x : Coord 19} (hx : x ∈ openCylinder) :
    χ m =ᶠ[𝓝 x] plainCutoff m := by
  filter_upwards [isOpen_openCylinder.mem_nhds hx] with y hy using hχ.value m y hy

theorem cutoff_eventually_zero {χ : ℕ → Coord 19 → ℝ} (hχ : CylinderCutoffSpec χ) (m : ℕ) {x : Coord 19}
    (hx : x ∈ openCylinder) (j : Fin 10) (hj : cylinderScale j x < Real.exp (-(m:ℝ))) :
    χ m =ᶠ[𝓝 x] 0 := by
  filter_upwards [isOpen_openCylinder.mem_nhds hx,(continuous_cylinderScale j).continuousAt.eventually_lt_const hj] with y hy hsmall
  rw [hχ.value m y hy]
  have hl := (Real.log_lt_iff_lt_exp (cylinderScale_pos (openCylinder_subset hy) j)).mpr hsmall
  exact Finset.prod_eq_zero (Finset.mem_univ j) (Real.smoothTransition.zero_of_nonpos (by linarith))

theorem vertex_bound_of_scale {δ : ℝ} (hδ : 0 < δ) (y : E) (h : δ ≤ inverseVertexRadius y) : ‖y‖ ≤ δ⁻¹ := by
  let r := Real.sqrt (1+‖y‖^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hy : ‖y‖ ≤ r := by dsimp [r]; apply Real.le_sqrt_of_sq_le; linarith
  have hir : r ≤ δ⁻¹ := (le_inv_comm₀ hr hδ).mpr h
  exact hy.trans hir

/-- A compact subset of the closed, distinct-pair cylinder includes every
open configuration on which all ten scales are at least δ. -/
theorem exists_regular_core (δ : ℝ) (hδ : 0 < δ) : ∃ K : Set (Coord 19), IsCompact K ∧ K ⊆ closedCylinder ∧
    ∀ x ∈ openCylinder, (∀ j, δ ≤ cylinderScale j x) → x ∈ K := by
  let P := Icc (0 : ℝ) 1 ×ˢ (square ×ˢ (univ.pi fun _ : Fin 4 ↦ Metric.closedBall (0 : E) δ⁻¹))
  let F (z : ℝ × Base × (Fin 4 → E)) := cylinderPack z.1 (packConfiguration z.2.1 z.2.2)
  have hF : Continuous F := smooth_cylinderPack.continuous.comp
    (continuous_fst.prodMk (smooth_packConfiguration.continuous.comp continuous_snd))
  have hP : IsCompact P := isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_univ_pi (fun _ ↦ isCompact_closedBall _ _)))
  let K := (F '' P) ∩ {x | ∀ j, δ ≤ cylinderScale j x}
  refine ⟨K,(hP.image hF).inter_right ?_,?_,?_⟩
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_cylinderScale j)
  · rintro _ ⟨⟨z,hz,rfl⟩,hpos⟩
    refine ⟨hz.1,by simpa only [F,cylinderSpace_pack,parameter_packConfiguration] using hz.2.1,?_⟩
    intro i j he
    by_contra hn
    obtain ⟨e,he'⟩ := connects hn
    have hcut := hpos (Fin.castAdd 4 e)
    simp only [cylinderScale,Fin.addCases_left] at hcut
    rcases he' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂,he,sub_self,norm_zero] at hcut <;> exact hδ.not_ge hcut
  · intro x hx hc
    refine ⟨⟨(x 0,parameter (cylinderSpace x),vertex (cylinderSpace x)),⟨⟨hx.1.1.le,hx.1.2.le⟩,
      closed_base_of_open hx.2.1,?_⟩,?_⟩,hc⟩
    · intro i _
      simp only [Metric.mem_closedBall,dist_zero_right]
      exact vertex_bound_of_scale hδ _ (by simpa only [cylinderScale,Fin.addCases_right] using hc (Fin.natAdd 6 i))
    · simp only [F,packConfiguration_eta,cylinderPack_eta]

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
