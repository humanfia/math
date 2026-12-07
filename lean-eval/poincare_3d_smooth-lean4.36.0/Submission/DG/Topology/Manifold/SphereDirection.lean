-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/SphereRadialExtension.lean, DifferentialGeometry/Topology/Manifold/SphereDirection.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereRadialExtension.lean ======
section


noncomputable section
open Set Metric Manifold Module
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

section Basic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sphereRadialExtension (f : sphere (0 : E) 1 → sphere (0 : E) 1) (x : E) : E := by
  classical
  exact if hx : x = 0 then 0 else
    ‖x‖ • (f ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ : E)

theorem sphereRadialExtension_of_ne_zero
    (f : sphere (0 : E) 1 → sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    sphereRadialExtension f x =
      ‖x‖ • (f ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ : E) :=
  dite_eq_right hx

theorem sphereRadialExtension_pos_smul
    (f : sphere (0 : E) 1 → sphere (0 : E) 1) (v : sphere (0 : E) 1)
    {r : ℝ} (hr : 0 < r) :
    sphereRadialExtension f (r • (v : E)) = r • (f v : E) := by
  have hx := smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere v)
  rw [sphereRadialExtension_of_ne_zero _ hx]
  have hn : ‖r • (v : E)‖ = r := by
    simp [norm_smul, norm_eq_of_mem_sphere, abs_of_pos hr]
  have hd : (⟨‖r • (v : E)‖⁻¹ • (r • (v : E)),
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ : sphere (0 : E) 1) = v := by
    apply Subtype.ext
    change ‖r • (v : E)‖⁻¹ • (r • (v : E)) = (v : E)
    rw [hn]
    simp [smul_smul, hr.ne']
  rw [hd, hn]

theorem norm_sphereRadialExtension (f : sphere (0 : E) 1 → sphere (0 : E) 1) (x : E) :
    ‖sphereRadialExtension f x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [sphereRadialExtension, hx]
  · simp [sphereRadialExtension, hx, norm_smul, norm_eq_of_mem_sphere]

theorem sphereRadialExtension_id : sphereRadialExtension (id : sphere (0 : E) 1 → _) = id := by
  funext x
  by_cases hx : x = 0
  · simp [sphereRadialExtension, hx]
  · simp [sphereRadialExtension, hx, smul_smul, norm_ne_zero_iff.mpr hx]

theorem sphereRadialExtension_comp (f g : sphere (0 : E) 1 → sphere (0 : E) 1) :
    sphereRadialExtension (g ∘ f) = sphereRadialExtension g ∘ sphereRadialExtension f := by
  funext x
  by_cases hx : x = 0
  · simp [sphereRadialExtension, hx]
  · have hy : sphereRadialExtension f x ≠ 0 := by
      intro h
      have hn := norm_sphereRadialExtension f x
      rw [h, norm_zero] at hn
      exact hx (norm_eq_zero.mp hn.symm)
    have hdir :
        (⟨‖sphereRadialExtension f x‖⁻¹ • sphereRadialExtension f x,
          mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hy)⟩ : sphere (0 : E) 1) =
        f ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := by
      apply Subtype.ext
      change ‖sphereRadialExtension f x‖⁻¹ • sphereRadialExtension f x = _
      rw [norm_sphereRadialExtension]
      simp [sphereRadialExtension, hx, smul_smul, norm_ne_zero_iff.mpr hx]
    change sphereRadialExtension (g ∘ f) x = sphereRadialExtension g (sphereRadialExtension f x)
    rw [sphereRadialExtension_of_ne_zero _ hx, sphereRadialExtension_of_ne_zero _ hy,
      hdir, norm_sphereRadialExtension]
    rfl

end Basic
section Smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

theorem contDiffOn_sphereRadialExtension_family
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P → sphere (0 : E) 1 → sphere (0 : E) 1)
    (hf : ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : P × sphere (0 : E) 1 ↦ f q.1 q.2)) :
    ContDiffOn ℝ ∞ (fun q : P × E ↦ sphereRadialExtension (f q.1) q.2)
      {q | q.2 ≠ 0} := by
  let U : TopologicalSpace.Opens (P × E) :=
    ⟨{q | q.2 ≠ 0}, isOpen_compl_singleton.preimage continuous_snd⟩
  have hp : ContMDiff 𝓘(ℝ, P × E) 𝓘(ℝ, P) ∞ (fun q : U ↦ q.1.1) :=
    contDiff_fst.contMDiff.comp contMDiff_subtype_val
  have hx : ContMDiff 𝓘(ℝ, P × E) 𝓘(ℝ, E) ∞ (fun q : U ↦ q.1.2) :=
    contDiff_snd.contMDiff.comp contMDiff_subtype_val
  have hn : ContMDiff 𝓘(ℝ, P × E) 𝓘(ℝ) ∞ (fun q : U ↦ ‖q.1.2‖) := by
    intro q
    exact (contDiffAt_norm ℝ q.2).contMDiffAt.comp q (hx q)
  have hni : ContMDiff 𝓘(ℝ, P × E) 𝓘(ℝ) ∞ (fun q : U ↦ ‖q.1.2‖⁻¹) :=
    fun q ↦ (contDiffAt_inv ℝ (norm_ne_zero_iff.mpr q.2)).contMDiffAt.comp q (hn q)
  let d : U → sphere (0 : E) 1 := fun q ↦
    ⟨‖q.1.2‖⁻¹ • q.1.2, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm q.2)⟩
  have hd : ContMDiff 𝓘(ℝ, P × E) (𝓡 n) ∞ d :=
    (hni.smul hx).codRestrict_sphere _
  have hval : ContMDiff 𝓘(ℝ, P × E) 𝓘(ℝ, E) ∞
      (fun q : U ↦ sphereRadialExtension (f q.1.1) q.1.2) := by
    have hs := hn.smul (contMDiff_coe_sphere.comp (hf.comp (hp.prodMk hd)))
    have heq : (fun q : U ↦ sphereRadialExtension (f q.1.1) q.1.2) =
        (fun q : U ↦ ‖q.1.2‖ • (f q.1.1 (d q) : E)) := by
      funext q
      exact dite_eq_right q.2
    rw [heq]
    exact hs
  intro q hq
  exact (contMDiffAt_subtype_iff (U := U)
    (f := fun q : P × E ↦ sphereRadialExtension (f q.1) q.2) |>.mp
    (hval ⟨q, hq⟩)).contDiffAt.contDiffWithinAt

theorem contDiffOn_sphereRadialExtension
    (f : sphere (0 : E) 1 → sphere (0 : E) 1)
    (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f) :
    ContDiffOn ℝ ∞ (sphereRadialExtension f) ({0}ᶜ : Set E) := by
  have h := contDiffOn_sphereRadialExtension_family (fun _ : ℝ ↦ f)
    (hf.comp contMDiff_snd)
  exact h.comp (show ContDiff ℝ ∞ (fun x : E ↦ ((0 : ℝ), x)) from
    contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx ↦ hx)

end Smooth
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereRadialExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereDirection.lean ======
section


noncomputable section
open Set Metric Manifold Module
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

section Basic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sphereDirection (v : sphere (0 : E) 1) (x : E) : sphere (0 : E) 1 := by
  classical
  exact if hx : x = 0 then v else
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩

theorem coe_sphereDirection (v : sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    (sphereDirection v x : E) = ‖x‖⁻¹ • x := by
  rw [sphereDirection, dite_eq_right hx]

theorem sphereDirection_pos_smul (v w : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    sphereDirection v (r • (w : E)) = w := by
  apply Subtype.ext
  rw [coe_sphereDirection v (smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere w))]
  simp [norm_smul, norm_eq_of_mem_sphere, abs_of_pos hr, smul_smul, hr.ne']

theorem norm_smul_sphereDirection (v : sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    ‖x‖ • (sphereDirection v x : E) = x := by
  rw [coe_sphereDirection v hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

end Basic

theorem contMDiffOn_sphereDirection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (finrank ℝ E = n + 1)] (v : sphere (0 : E) 1) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ (sphereDirection v) ({0}ᶜ : Set E) := by
  let U : TopologicalSpace.Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : U ↦ (x : E)) := contMDiff_subtype_val
  have hn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : U ↦ ‖(x : E)‖) :=
    fun x ↦ (contDiffAt_norm ℝ x.2).contMDiffAt.comp x (hv x)
  have hni : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : U ↦ ‖(x : E)‖⁻¹) :=
    hn.inv₀ (fun x ↦ norm_ne_zero_iff.mpr x.2)
  have hd : ContMDiff 𝓘(ℝ, E) (𝓡 n) ∞ (fun x : U ↦ sphereDirection v x) := by
    let d : U → sphere (0 : E) 1 := fun x ↦
      ⟨‖(x : E)‖⁻¹ • (x : E), mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm x.2)⟩
    have h : ContMDiff 𝓘(ℝ, E) (𝓡 n) ∞ d := (hni.smul hv).codRestrict_sphere _
    have heq : (fun x : U ↦ sphereDirection v x) = d := by
      funext x
      apply Subtype.ext
      exact coe_sphereDirection v x.2
    rw [heq]
    exact h
  intro x hx
  exact (contMDiffAt_subtype_iff (U := U) (f := sphereDirection v) |>.mp (hd ⟨x, hx⟩)).contMDiffWithinAt

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereDirection.lean ======
