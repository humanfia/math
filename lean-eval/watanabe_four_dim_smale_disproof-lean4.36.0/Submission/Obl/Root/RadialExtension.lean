import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open scoped Manifold ContDiff Topology
open Metric (sphere)
open NormedSpace

noncomputable section

namespace Submission.Obl.Root

abbrev Ambient := EuclideanSpace ℝ (Fin 5)
abbrev Sphere := sphere (0 : Ambient) 1

local instance : Fact (Module.finrank ℝ Ambient = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

def pole : Sphere :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The unit vector in the direction of `v`, extended arbitrarily at the origin. -/
def direction (v : Ambient) : Sphere :=
  if hv : v = 0 then pole else
    ⟨normalize v, mem_sphere_zero_iff_norm.mpr (norm_normalize hv)⟩

theorem coe_direction {v : Ambient} (hv : v ≠ 0) :
    (direction v : Ambient) = normalize v := by
  simp [direction, hv]

theorem direction_unit (p : Sphere) : direction p.val = p := by
  apply Subtype.ext
  rw [coe_direction (ne_zero_of_mem_unit_sphere p)]
  exact normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere p)

theorem direction_pos_smul {r : ℝ} (hr : 0 < r) {v : Ambient} (hv : v ≠ 0) :
    direction (r • v) = direction v := by
  apply Subtype.ext
  rw [coe_direction (smul_ne_zero hr.ne' hv), coe_direction hv, normalize_smul_of_pos hr]

theorem contMDiffAt_direction {v : Ambient} (hv : v ≠ 0) :
    ContMDiffAt (𝓡 5) (𝓡 4) ∞ direction v := by
  let U : TopologicalSpace.Opens Ambient := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hU (w : U) : (w : Ambient) ≠ 0 := w.property
  have hs : ContMDiff (𝓡 5) (𝓡 5) ∞ (fun w : U ↦ normalize (w : Ambient)) := by
    intro w
    have hnorm := (contDiffAt_norm ℝ (n := ∞) (hU w)).contMDiffAt
    have hval := (contMDiff_subtype_val (I := 𝓡 5) (U := U) (n := ∞) w)
    exact ((hnorm.comp w hval).inv₀ (norm_ne_zero_iff.mpr (hU w))).smul hval
  have hmem (w : U) : normalize (w : Ambient) ∈ sphere (0 : Ambient) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_normalize (hU w))
  have hs' : ContMDiff (𝓡 5) (𝓡 4) ∞ (fun w : U ↦ direction w) := by
    convert hs.codRestrict_sphere hmem using 1
    ext w : 1
    exact Subtype.ext (coe_direction (hU w))
  exact (contMDiffAt_subtype_iff (U := U) (x := ⟨v, hv⟩)).mp (hs' ⟨v, hv⟩)

/-- Extend a sphere map to each positive-radius sphere by dilation. -/
def radialExtension (f : Sphere → Sphere) (v : Ambient) : Ambient :=
  ‖v‖ • (f (direction v) : Ambient)

theorem norm_radialExtension (f : Sphere → Sphere) (v : Ambient) :
    ‖radialExtension f v‖ = ‖v‖ := by
  simp [radialExtension, norm_smul, norm_eq_of_mem_sphere]

theorem radialExtension_ne_zero (f : Sphere → Sphere) {v : Ambient} (hv : v ≠ 0) :
    radialExtension f v ≠ 0 := by
  apply norm_ne_zero_iff.mp
  simpa only [norm_radialExtension] using norm_ne_zero_iff.mpr hv

theorem radialExtension_id : radialExtension id = id := by
  funext v
  by_cases hv : v = 0
  · simp [radialExtension, hv]
  · simp [radialExtension, coe_direction hv]

theorem radialExtension_comp (f g : Sphere → Sphere) :
    radialExtension (g ∘ f) = radialExtension g ∘ radialExtension f := by
  funext v
  by_cases hv : v = 0
  · simp [radialExtension, hv]
  · change ‖v‖ • (g (f (direction v)) : Ambient) =
      ‖radialExtension f v‖ • (g (direction (radialExtension f v)) : Ambient)
    rw [norm_radialExtension, radialExtension,
      direction_pos_smul (norm_pos_iff.mpr hv) (ne_zero_of_mem_unit_sphere _), direction_unit]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Type*} [TopologicalSpace L] {J : ModelWithCorners ℝ E L}
  {P : Type*} [TopologicalSpace P] [ChartedSpace L P]

theorem contMDiffAt_radialExtension_family {f : P × Sphere → Sphere}
    (hf : ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞ f) (p : P) {v : Ambient} (hv : v ≠ 0) :
    ContMDiffAt (J.prod (𝓡 5)) (𝓡 5) ∞
      (fun z : P × Ambient ↦ radialExtension (fun u ↦ f (z.1, u)) z.2) (p, v) := by
  have h₁ : ContMDiffAt (J.prod (𝓡 5)) 𝓘(ℝ, ℝ) ∞
      (fun z : P × Ambient ↦ ‖z.2‖) (p, v) :=
    (contDiffAt_norm ℝ hv).contMDiffAt.comp _ contMDiffAt_snd
  have h₂ : ContMDiffAt (J.prod (𝓡 5)) (𝓡 4) ∞
      (fun z : P × Ambient ↦ f (z.1, direction z.2)) (p, v) :=
    (hf _).comp _ (contMDiffAt_fst.prodMk ((contMDiffAt_direction hv).comp (p, v) contMDiffAt_snd))
  exact h₁.smul ((contMDiff_coe_sphere (n := 4) _).comp _ h₂)

theorem differentiableAt_radialExtension {f : Sphere → Sphere}
    (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f) {v : Ambient} (hv : v ≠ 0) :
    DifferentiableAt ℝ (radialExtension f) v := by
  have hnorm := (contDiffAt_norm ℝ (n := ∞) hv).contMDiffAt
  have hval := (contMDiff_coe_sphere (n := 4) (m := ∞) _).comp v
    ((hf _).comp v (contMDiffAt_direction hv))
  exact (hnorm.smul hval).contDiffAt.differentiableAt (by simp)

theorem contMDiff_fderiv_radialExtension [IsManifold J 1 P]
    {f : P × Sphere → Sphere} (hf : ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞ f)
    {g : P → Ambient} (hg : ContMDiff J (𝓡 5) ∞ g) (hne : ∀ p, g p ≠ 0) :
    ContMDiff J 𝓘(ℝ, Ambient →L[ℝ] Ambient) ∞
      (fun p ↦ fderiv ℝ (radialExtension (fun u ↦ f (p, u))) (g p)) := by
  intro p
  let F (z : P) := radialExtension fun u ↦ f (z, u)
  have hF : ContMDiffAt (J.prod (𝓡 5)) (𝓡 5) ∞ (Function.uncurry F) (p, g p) :=
    contMDiffAt_radialExtension_family hf p (hne p)
  have hd := hF.mfderiv F g (hg p) (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  erw [inTangentCoordinates_model_space (I := 𝓡 5) (I' := 𝓡 5) g _ _ p] at hd
  have heq : (fun x ↦ mfderiv (𝓡 5) (𝓡 5) (F x) (g x) : P → Ambient →L[ℝ] Ambient) =
      fun x ↦ fderiv ℝ (F x) (g x) := by
    ext z w : 2
    rw [mfderiv_eq_fderiv]
    rfl
  erw [heq] at hd
  exact hd

theorem fderiv_radialExtension_leftInverse {f g : Sphere → Sphere}
    (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f) (hg : ContMDiff (𝓡 4) (𝓡 4) ∞ g)
    (hgf : Function.LeftInverse g f) {v : Ambient} (hv : v ≠ 0) :
    (fderiv ℝ (radialExtension g) (radialExtension f v)).comp
      (fderiv ℝ (radialExtension f) v) = ContinuousLinearMap.id ℝ Ambient := by
  rw [← fderiv_comp v (differentiableAt_radialExtension hg (radialExtension_ne_zero f hv))
    (differentiableAt_radialExtension hf hv), ← radialExtension_comp,
    hgf.comp_eq_id, radialExtension_id, fderiv_id]

theorem fderiv_radialExtension_eq_of_eq_near {f g : Sphere → Sphere} {p : Sphere}
    (h : f =ᶠ[𝓝 p] g) :
    fderiv ℝ (radialExtension f) p.val = fderiv ℝ (radialExtension g) p.val := by
  have hd := (contMDiffAt_direction (ne_zero_of_mem_unit_sphere p)).continuousAt
  rw [ContinuousAt, direction_unit] at hd
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hd.eventually h] with v hv
  exact congrArg (fun q : Sphere ↦ ‖v‖ • (q : Ambient)) hv

theorem radialExtension_eq_linear {f : Sphere → Sphere} (A : Ambient →L[ℝ] Ambient)
    (hf : ∀ p, (f p : Ambient) = A p.val) : radialExtension f = A := by
  funext v
  by_cases hv : v = 0
  · simp [radialExtension, hv]
  · rw [radialExtension, hf, ← map_smul, coe_direction hv, norm_smul_normalize]

end Submission.Obl.Root
