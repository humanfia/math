import Mathlib
import ChallengeDeps
import Submission.Lib.CellAttachment

noncomputable section
namespace Submission.Obl.dsol_m_singular_cell_attachment_excision
open scoped ContinuousMap

/-- All maps to a contractible space are homotopic. -/
lemma homotopic_of_contractible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] (f g : C(X, Y)) : f.Homotopic g := by
  let e := (ContractibleSpace.hequiv_unit Y).some
  have hf : ((e.invFun.comp e.toFun).comp f).Homotopic f := by
    simpa using e.left_inv.comp (ContinuousMap.Homotopic.refl f)
  have hg : ((e.invFun.comp e.toFun).comp g).Homotopic g := by
    simpa using e.left_inv.comp (ContinuousMap.Homotopic.refl g)
  have heq : (e.invFun.comp e.toFun).comp f = (e.invFun.comp e.toFun).comp g := by
    ext x
    change e.invFun (e.toFun (f x)) = e.invFun (e.toFun (g x))
    exact congrArg e.invFun (Subsingleton.elim _ _)
  rw [heq] at hf
  exact hf.symm.trans hg

/-- Any prescribed continuous map between contractible spaces is the forward
map of a homotopy equivalence. -/
def homotopyEquivOfContractible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] [ContractibleSpace Y] (f : C(X, Y)) : X ≃ₕ Y where
  toFun := f
  invFun := (ContractibleSpace.hequiv X Y).some.invFun
  left_inv := homotopic_of_contractible _ _
  right_inv := homotopic_of_contractible _ _

section Annulus
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed annulus used in the standard cell-attachment cover. -/
abbrev closedAnnulus := {x : E // (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 4}

lemma annulus_norm_pos (x : closedAnnulus E) : 0 < ‖x.val‖ := by
  linarith [x.property.1]

lemma unitSphere_norm (x : Metric.sphere (0 : E) 1) : ‖x.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property

/-- Radial normalization on a closed annulus. It also handles the empty annulus
in the zero-dimensional normed space. -/
def annulusNormalize : C(closedAnnulus E, Metric.sphere (0 : E) 1) where
  toFun x := ⟨‖x.val‖⁻¹ • x.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (annulus_norm_pos E x)), inv_mul_cancel₀]
    exact ne_of_gt (annulus_norm_pos E x)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_norm.comp continuous_subtype_val).inv₀
      (fun x => ne_of_gt (annulus_norm_pos E x))).smul continuous_subtype_val

/-- A sphere sits at radius two thirds inside the annulus. -/
def sphereToAnnulus : C(Metric.sphere (0 : E) 1, closedAnnulus E) where
  toFun x := ⟨(2 / 3 : ℝ) • x.val, by
    rw [norm_smul, Real.norm_eq_abs, unitSphere_norm E x]
    norm_num⟩
  continuous_toFun := by fun_prop

lemma normalize_sphereToAnnulus :
    (annulusNormalize E).comp (sphereToAnnulus E) = ContinuousMap.id _ := by
  ext x
  change ‖(2 / 3 : ℝ) • x.val‖⁻¹ • ((2 / 3 : ℝ) • x.val) = x.val
  rw [norm_smul, Real.norm_eq_abs, unitSphere_norm E x, smul_smul]
  norm_num

/-- The radius interpolates linearly between two thirds and the original
radius, so this homotopy remains inside the annulus. -/
def annulusRadialHomotopy : ContinuousMap.Homotopy
    ((sphereToAnnulus E).comp (annulusNormalize E)) (ContinuousMap.id _) where
  toFun p := ⟨(((1 - (p.1 : ℝ)) * (2 / 3 : ℝ) + (p.1 : ℝ) * ‖p.2.val‖) /
    ‖p.2.val‖) • p.2.val, by
      have ht0 := p.1.property.1
      have ht1 := p.1.property.2
      have hx0 := p.2.property.1
      have hx1 := p.2.property.2
      have hn := annulus_norm_pos E p.2
      have hr0 : (1 / 2 : ℝ) ≤ (1 - (p.1 : ℝ)) * (2 / 3 : ℝ) +
          (p.1 : ℝ) * ‖p.2.val‖ := by nlinarith
      have hr1 : (1 - (p.1 : ℝ)) * (2 / 3 : ℝ) +
          (p.1 : ℝ) * ‖p.2.val‖ ≤ 3 / 4 := by nlinarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hn.le),
        div_mul_cancel₀ _ (ne_of_gt hn)]
      exact ⟨hr0, hr1⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.smul
    · apply Continuous.div (f := fun p : unitInterval × closedAnnulus E =>
          (1 - (p.1 : ℝ)) * (2 / 3 : ℝ) + (p.1 : ℝ) * ‖p.2.val‖)
        (g := fun p : unitInterval × closedAnnulus E => ‖p.2.val‖)
      · fun_prop
      · fun_prop
      · intro p
        exact ne_of_gt (annulus_norm_pos E p.2)
    · fun_prop
  map_zero_left x := by
    apply Subtype.ext
    change (((1 - (0 : ℝ)) * (2 / 3 : ℝ) + 0 * ‖x.val‖) / ‖x.val‖) • x.val =
      (2 / 3 : ℝ) • (‖x.val‖⁻¹ • x.val)
    simp [div_eq_mul_inv, smul_smul]
  map_one_left x := by
    apply Subtype.ext
    change (((1 - (1 : ℝ)) * (2 / 3 : ℝ) + 1 * ‖x.val‖) / ‖x.val‖) • x.val = x.val
    simp [ne_of_gt (annulus_norm_pos E x)]

/-- The radial map from the closed annulus to the unit sphere is a homotopy
equivalence, with its specified normalization as forward map. -/
def annulusSphereEquiv : closedAnnulus E ≃ₕ Metric.sphere (0 : E) 1 where
  toFun := annulusNormalize E
  invFun := sphereToAnnulus E
  left_inv := ⟨annulusRadialHomotopy E⟩
  right_inv := by
    rw [normalize_sphereToAnnulus]

end Annulus
end Submission.Obl.dsol_m_singular_cell_attachment_excision
