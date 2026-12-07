-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Cutoff/BallRadialFunction.lean, DifferentialGeometry/Analysis/Calculus/Derivative/Coordinates/JacobianWithinSign.lean, DifferentialGeometry/Topology/Manifold/SphereCylinderAnnulus.lean, DifferentialGeometry/Topology/Manifold/RadialShell.lean, DifferentialGeometry/Topology/Manifold/EllipsoidRadialGraph.lean, DifferentialGeometry/Topology/Manifold/EllipsoidShell.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Submission.DG.Analysis.Calculus.Derivative.Coordinates.JacobianSign
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Icc
import Submission.DG.Topology.Manifold.SphereDirection
import Submission.DG.Topology.ClosedBall.ClosedAnnulus
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Cutoff/BallRadialFunction.lean ======
section


noncomputable section
open Set Metric
open scoped ContDiff InnerProductSpace

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ballRadialFunction (p : E) (R : ℝ) (u : E) : ℝ :=
  -⟪p, u⟫_ℝ + Real.sqrt (⟪p, u⟫_ℝ ^ 2 + (R ^ 2 - ‖p‖ ^ 2))

private theorem positive_quadratic_root {a b : ℝ} (hb : 0 < b) :
    0 < -a + Real.sqrt (a ^ 2 + b) ∧
      0 < a + Real.sqrt (a ^ 2 + b) ∧
      (-a + Real.sqrt (a ^ 2 + b)) ^ 2 +
        2 * a * (-a + Real.sqrt (a ^ 2 + b)) = b := by
  have harg : 0 ≤ a ^ 2 + b := by positivity
  have habs : |a| < Real.sqrt (a ^ 2 + b) := by
    rw [← Real.sqrt_sq_eq_abs a]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
  refine ⟨by linarith [le_abs_self a], by linarith [neg_le_abs a], ?_⟩
  nlinarith [Real.sq_sqrt harg]

private theorem quadratic_le_iff_le_root {a b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    t ^ 2 + 2 * a * t ≤ b ↔ t ≤ -a + Real.sqrt (a ^ 2 + b) := by
  obtain ⟨_, hplus, heq⟩ := positive_quadratic_root (a := a) hb
  have hfactor : 0 < t + a + Real.sqrt (a ^ 2 + b) := by linarith
  have hid : t ^ 2 + 2 * a * t - b =
      (t - (-a + Real.sqrt (a ^ 2 + b))) * (t + a + Real.sqrt (a ^ 2 + b)) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ a ^ 2 + b by positivity)]
  rw [← sub_nonpos, hid, mul_nonpos_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact False.elim (hfactor.not_ge h)
    · exact sub_nonpos.mp h
  · intro h
    exact Or.inr ⟨sub_nonpos.mpr h, hfactor.le⟩

theorem ballRadialFunction_pos {p : E} {R : ℝ} (hp : ‖p‖ < R) (u : E) :
    0 < ballRadialFunction p R u := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg p) hp
  exact (positive_quadratic_root (a := ⟪p, u⟫_ℝ)
    (show 0 < R ^ 2 - ‖p‖ ^ 2 by nlinarith [norm_nonneg p])).1

theorem contDiff_ballRadialFunction {p : E} {R : ℝ} (hp : ‖p‖ < R) :
    ContDiff ℝ ∞ (ballRadialFunction p R) := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg p) hp
  have hb : 0 < R ^ 2 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hi : ContDiff ℝ ∞ (fun u : E ↦ ⟪p, u⟫_ℝ) := contDiff_const.inner ℝ contDiff_id
  exact hi.neg.add (((hi.pow 2).add contDiff_const).sqrt
    (fun u ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hb)))

theorem smul_add_mem_closedBall_iff {p u : E} {R t : ℝ}
    (hp : ‖p‖ < R) (hu : ‖u‖ = 1) (ht : 0 ≤ t) :
    t • u + p ∈ closedBall 0 R ↔ t ≤ ballRadialFunction p R u := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg p) hp
  have hb : 0 < R ^ 2 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have heq : ‖t • u + p‖ ^ 2 = t ^ 2 + 2 * ⟪p, u⟫_ℝ * t + ‖p‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hu, mul_one,
      real_inner_smul_left, real_inner_comm u p]
    ring
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hR.le, heq]
  change t ^ 2 + 2 * ⟪p, u⟫_ℝ * t + ‖p‖ ^ 2 ≤ R ^ 2 ↔ _
  rw [← le_sub_iff_add_le]
  exact quadratic_le_iff_le_root hb ht

theorem smul_add_mem_ball_iff {p u : E} {R t : ℝ}
    (hp : ‖p‖ < R) (hu : ‖u‖ = 1) (ht : 0 ≤ t) :
    t • u + p ∈ ball 0 R ↔ t < ballRadialFunction p R u := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg p) hp
  have hb : 0 < R ^ 2 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  obtain ⟨_, hplus, hroot⟩ := positive_quadratic_root (a := ⟪p, u⟫_ℝ) hb
  have hnorm : ‖t • u + p‖ ^ 2 = t ^ 2 + 2 * ⟪p, u⟫_ℝ * t + ‖p‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hu, mul_one,
      real_inner_smul_left, real_inner_comm u p]
    ring
  have hfactor : 0 < t + ⟪p, u⟫_ℝ + Real.sqrt (⟪p, u⟫_ℝ ^ 2 + (R ^ 2 - ‖p‖ ^ 2)) := by
    linarith
  have hid : ‖t • u + p‖ ^ 2 - R ^ 2 =
      (t - ballRadialFunction p R u) *
        (t + ⟪p, u⟫_ℝ + Real.sqrt (⟪p, u⟫_ℝ ^ 2 + (R ^ 2 - ‖p‖ ^ 2))) := by
    dsimp [ballRadialFunction]
    nlinarith [Real.sq_sqrt (show 0 ≤ ⟪p, u⟫_ℝ ^ 2 + (R ^ 2 - ‖p‖ ^ 2) by positivity)]
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hR.le, ← sub_neg, hid,
    mul_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact False.elim (hfactor.not_ge h.le)
    · exact sub_neg.mp h
  · intro h
    exact Or.inr ⟨sub_neg.mpr h, hfactor⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Cutoff/BallRadialFunction.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/Coordinates/JacobianWithinSign.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem det_fderivWithin_ne_zero_of_inverse
    {S T : Set E} (hS : UniqueDiffOn ℝ S)
    (f g : E → E) (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g T)
    (hmap : MapsTo f S T) (hleft : ∀ x ∈ S, g (f x) = x) {x : E} (hx : x ∈ S) :
    (fderivWithin ℝ f S x).toLinearMap.det ≠ 0 := by
  let A := fderivWithin ℝ f S x
  let B := fderivWithin ℝ g T (f x)
  have hA : HasFDerivWithinAt f A S x :=
    (hf.differentiableOn (by simp) x hx).hasFDerivWithinAt
  have hB : HasFDerivWithinAt g B T (f x) :=
    (hg.differentiableOn (by simp) (f x) (hmap hx)).hasFDerivWithinAt
  have heq : (id : E → E) =ᶠ[𝓝[S] x] g ∘ f := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hleft y hy).symm
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E :=
    (hS x hx).eq ((hB.comp x hA hmap).congr_of_eventuallyEq heq (hleft x hx).symm)
      (hasFDerivAt_id x).hasFDerivWithinAt
  have hprod : B.toLinearMap.det * A.toLinearMap.det = 1 := by
    rw [← LinearMap.det_comp]
    change (B.comp A).toLinearMap.det = 1
    rw [hBA]
    simp
  intro h
  change A.toLinearMap.det = 0 at h
  rw [h, mul_zero] at hprod
  exact zero_ne_one hprod

theorem det_fderivWithin_pos_iff_of_inverse
    {S T : Set E} (hS : UniqueDiffOn ℝ S) (hconn : IsPreconnected S)
    (f g : E → E) (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g T)
    (hmap : MapsTo f S T) (hleft : ∀ x ∈ S, g (f x) = x)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    0 < (fderivWithin ℝ f S x).toLinearMap.det ↔
      0 < (fderivWithin ℝ f S y).toLinearMap.det := by
  have hc : ContinuousOn (fun z ↦ (fderivWithin ℝ f S z).toLinearMap.det) S :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (hf.continuousOn_fderivWithin hS (by simp))
  have hprop (a b : E) (ha : a ∈ S) (hb : b ∈ S)
      (hp : 0 < (fderivWithin ℝ f S a).toLinearMap.det) :
      0 < (fderivWithin ℝ f S b).toLinearMap.det := by
    by_contra hn
    obtain ⟨z, hz, hzero⟩ := hconn.intermediate_value hb ha hc
      (show (0 : ℝ) ∈ Icc (fderivWithin ℝ f S b).toLinearMap.det
        (fderivWithin ℝ f S a).toLinearMap.det from ⟨le_of_not_gt hn, hp.le⟩)
    exact det_fderivWithin_ne_zero_of_inverse hS f g hf hg hmap hleft hz hzero
  exact ⟨hprop x y hx hy, hprop y x hy hx⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/Coordinates/JacobianWithinSign.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereCylinderAnnulus.lean ======
section


noncomputable section
open Set Metric Manifold Module
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sphereCylinderInclusion (q : sphere (0 : E) 1 × unitInterval) : E :=
  (1 + q.2.1) • (q.1 : E)

def sphereCylinderProjection (v : sphere (0 : E) 1) (x : E) :
    sphere (0 : E) 1 × unitInterval :=
  (sphereDirection v x, projIcc 0 1 zero_le_one (‖x‖ - 1))

theorem norm_sphereCylinderInclusion (q : sphere (0 : E) 1 × unitInterval) :
    ‖sphereCylinderInclusion q‖ = 1 + q.2.1 := by
  have hpos : 0 < 1 + q.2.1 := by linarith [q.2.2.1]
  simp [sphereCylinderInclusion, norm_smul, norm_eq_of_mem_sphere, abs_of_pos hpos]

theorem sphereCylinderProjection_inclusion (v : sphere (0 : E) 1)
    (q : sphere (0 : E) 1 × unitInterval) :
    sphereCylinderProjection v (sphereCylinderInclusion q) = q := by
  apply Prod.ext
  · exact sphereDirection_pos_smul v q.1 (by linarith [q.2.2.1])
  · change projIcc 0 1 zero_le_one (‖sphereCylinderInclusion q‖ - 1) = q.2
    rw [norm_sphereCylinderInclusion, add_sub_cancel_left, projIcc_val]

theorem sphereCylinderInclusion_projection (v : sphere (0 : E) 1)
    {x : E} (hx : ‖x‖ ∈ Icc (1 : ℝ) 2) :
    sphereCylinderInclusion (sphereCylinderProjection v x) = x := by
  have hband : ‖x‖ - 1 ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hx.1, hx.2]
  have hnx : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))
  change (1 + (projIcc 0 1 zero_le_one (‖x‖ - 1)).1) • (sphereDirection v x : E) = x
  rw [projIcc_of_mem _ hband]
  dsimp only
  rw [add_sub_cancel]
  exact norm_smul_sphereDirection v hnx

end Coordinates

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

theorem contMDiff_sphereCylinderInclusion :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ (sphereCylinderInclusion (E := E)) :=
  (contMDiff_const.add (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).smul
    (contMDiff_coe_sphere.comp contMDiff_fst)

theorem contMDiffOn_sphereCylinderProjection (v : sphere (0 : E) 1) :
    ContMDiffOn 𝓘(ℝ, E) ((𝓡 n).prod (𝓡∂ 1)) ∞ (sphereCylinderProjection v)
      {x : E | ‖x‖ ∈ Icc (1 : ℝ) 2} := by
  have hne (x : E) (hx : ‖x‖ ∈ Icc (1 : ℝ) 2) : x ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))
  have hd : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ (sphereDirection v)
      {x : E | ‖x‖ ∈ Icc (1 : ℝ) 2} :=
    (contMDiffOn_sphereDirection v).mono (fun x hx ↦ hne x hx)
  have ht : ContDiffOn ℝ ∞ (fun x : E ↦ ‖x‖ - 1)
      {x : E | ‖x‖ ∈ Icc (1 : ℝ) 2} := fun x hx ↦
    ((contDiffAt_norm ℝ (hne x hx)).sub contDiffAt_const).contDiffWithinAt
  exact hd.prodMk (contMDiffOn_projIcc.comp ht.contMDiffOn
    (fun x hx ↦ by constructor <;> linarith [hx.1, hx.2]))

def sphereCylinderAnnulusEquiv (v : sphere (0 : E) 1)
    (Ψ : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1))
      (sphere (0 : E) 1 × unitInterval) (sphere (0 : E) 1 × unitInterval) ∞) :
    PartialEquiv E E where
  toFun := fun x ↦ sphereCylinderInclusion (Ψ (sphereCylinderProjection v x))
  invFun := fun x ↦ sphereCylinderInclusion (Ψ.symm (sphereCylinderProjection v x))
  source := {x | ‖x‖ ∈ Icc (1 : ℝ) 2}
  target := {x | ‖x‖ ∈ Icc (1 : ℝ) 2}
  map_source' := by
    intro x _
    change ‖sphereCylinderInclusion (Ψ (sphereCylinderProjection v x))‖ ∈ Icc (1 : ℝ) 2
    rw [norm_sphereCylinderInclusion]
    have ht := (Ψ (sphereCylinderProjection v x)).2.2
    constructor <;> linarith [ht.1, ht.2]
  map_target' := by
    intro x _
    change ‖sphereCylinderInclusion (Ψ.symm (sphereCylinderProjection v x))‖ ∈ Icc (1 : ℝ) 2
    rw [norm_sphereCylinderInclusion]
    have ht := (Ψ.symm (sphereCylinderProjection v x)).2.2
    constructor <;> linarith [ht.1, ht.2]
  left_inv' := by
    intro x hx
    rw [sphereCylinderProjection_inclusion, Ψ.symm_apply_apply]
    exact sphereCylinderInclusion_projection v hx
  right_inv' := by
    intro x hx
    rw [sphereCylinderProjection_inclusion, Ψ.apply_symm_apply]
    exact sphereCylinderInclusion_projection v hx

theorem contDiffOn_sphereCylinderAnnulusEquiv (v : sphere (0 : E) 1)
    (Ψ : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1))
      (sphere (0 : E) 1 × unitInterval) (sphere (0 : E) 1 × unitInterval) ∞) :
    ContDiffOn ℝ ∞ (sphereCylinderAnnulusEquiv v Ψ) (sphereCylinderAnnulusEquiv v Ψ).source ∧
      ContDiffOn ℝ ∞ (sphereCylinderAnnulusEquiv v Ψ).symm (sphereCylinderAnnulusEquiv v Ψ).target := by
  constructor
  · exact ((contMDiff_sphereCylinderInclusion.comp Ψ.contMDiff).comp_contMDiffOn
      (contMDiffOn_sphereCylinderProjection v)).contDiffOn
  · exact ((contMDiff_sphereCylinderInclusion.comp Ψ.symm.contMDiff).comp_contMDiffOn
      (contMDiffOn_sphereCylinderProjection v)).contDiffOn

theorem det_sphereCylinderAnnulusEquiv_pos_iff (hrank : 1 < Module.rank ℝ E)
    (v : sphere (0 : E) 1)
    (Ψ : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1))
      (sphere (0 : E) 1 × unitInterval) (sphere (0 : E) 1 × unitInterval) ∞)
    {x y : E} (hx : ‖x‖ ∈ Icc (1 : ℝ) 2) (hy : ‖y‖ ∈ Icc (1 : ℝ) 2) :
    0 < (fderivWithin ℝ (sphereCylinderAnnulusEquiv v Ψ)
      {z | ‖z‖ ∈ Icc (1 : ℝ) 2} x).toLinearMap.det ↔
    0 < (fderivWithin ℝ (sphereCylinderAnnulusEquiv v Ψ)
      {z | ‖z‖ ∈ Icc (1 : ℝ) 2} y).toLinearMap.det := by
  let c := sphereCylinderAnnulusEquiv v Ψ
  obtain ⟨hf, hg⟩ := contDiffOn_sphereCylinderAnnulusEquiv v Ψ
  exact DifferentialGeometry.Analysis.det_fderivWithin_pos_iff_of_inverse
    (DifferentialGeometry.Analysis.uniqueDiffOn_norm_band zero_lt_one (by norm_num))
    (DifferentialGeometry.Analysis.isConnected_norm_band hrank zero_lt_one (by norm_num)).isPreconnected
    c c.symm hf hg c.mapsTo (fun _ hz ↦ c.left_inv hz) hx hy

end Smooth
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereCylinderAnnulus.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/RadialShell.lean ======
section


noncomputable section
open Set Metric Manifold Module
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E]

section Basic
variable [NormedSpace ℝ E]

def radialShell (p : E) (a b : sphere (0 : E) 1 → ℝ) (v : sphere (0 : E) 1) : Set E :=
  {x | x ≠ p ∧ ‖x - p‖ ∈ Icc (a (sphereDirection v (x - p))) (b (sphereDirection v (x - p)))}

def radialShellInclusion (p : E) (a b : sphere (0 : E) 1 → ℝ)
    (q : sphere (0 : E) 1 × unitInterval) : E :=
  (a q.1 + (b q.1 - a q.1) * q.2.1) • (q.1 : E) + p

def radialShellProjection (p : E) (a b : sphere (0 : E) 1 → ℝ)
    (v : sphere (0 : E) 1) (x : E) : sphere (0 : E) 1 × unitInterval :=
  let u := sphereDirection v (x - p)
  (u, projIcc 0 1 zero_le_one ((‖x - p‖ - a u) / (b u - a u)))

private theorem radial_interpolation_mem (a b : ℝ) (hab : a < b) (t : unitInterval) :
    a + (b - a) * t.1 ∈ Icc a b := by
  constructor
  · nlinarith [t.2.1]
  · nlinarith [t.2.2]

private theorem normalized_radius_mem {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 := by
  rw [mem_Icc, le_div_iff₀ (sub_pos.mpr hab), zero_mul, div_le_one (sub_pos.mpr hab)]
  constructor <;> linarith [ht.1, ht.2]

theorem norm_radialShellInclusion_sub (p : E) (a b : sphere (0 : E) 1 → ℝ)
    (ha : ∀ u, 0 < a u) (hab : ∀ u, a u < b u) (q : sphere (0 : E) 1 × unitInterval) :
    ‖radialShellInclusion p a b q - p‖ = a q.1 + (b q.1 - a q.1) * q.2.1 := by
  have hpos := lt_of_lt_of_le (ha q.1) (radial_interpolation_mem _ _ (hab q.1) q.2).1
  simp only [radialShellInclusion, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hpos, norm_eq_of_mem_sphere, mul_one]

theorem radialShellProjection_inclusion (p : E) (a b : sphere (0 : E) 1 → ℝ)
    (v : sphere (0 : E) 1) (ha : ∀ u, 0 < a u) (hab : ∀ u, a u < b u)
    (q : sphere (0 : E) 1 × unitInterval) :
    radialShellProjection p a b v (radialShellInclusion p a b q) = q := by
  have hpos := lt_of_lt_of_le (ha q.1) (radial_interpolation_mem _ _ (hab q.1) q.2).1
  have hdir : sphereDirection v (radialShellInclusion p a b q - p) = q.1 := by
    simp only [radialShellInclusion, add_sub_cancel_right]
    exact sphereDirection_pos_smul v q.1 hpos
  apply Prod.ext
  · exact hdir
  · change projIcc 0 1 zero_le_one
      ((‖radialShellInclusion p a b q - p‖ - a (sphereDirection v (radialShellInclusion p a b q - p))) /
        (b (sphereDirection v (radialShellInclusion p a b q - p)) -
          a (sphereDirection v (radialShellInclusion p a b q - p)))) = q.2
    rw [hdir, norm_radialShellInclusion_sub p a b ha hab]
    have heq : (a q.1 + (b q.1 - a q.1) * q.2.1 - a q.1) / (b q.1 - a q.1) = q.2.1 := by
      field_simp [(sub_pos.mpr (hab q.1)).ne']
      ring
    rw [heq, projIcc_val]

theorem radialShellInclusion_projection (p : E) (a b : sphere (0 : E) 1 → ℝ)
    (v : sphere (0 : E) 1) (hab : ∀ u, a u < b u)
    {x : E} (hx : x ∈ radialShell p a b v) :
    radialShellInclusion p a b (radialShellProjection p a b v x) = x := by
  let u := sphereDirection v (x - p)
  have ht := normalized_radius_mem (hab u) hx.2
  change (a u + (b u - a u) * (projIcc 0 1 zero_le_one ((‖x - p‖ - a u) / (b u - a u))).1) •
      (u : E) + p = x
  rw [projIcc_of_mem _ ht]
  dsimp only
  have heq : a u + (b u - a u) * ((‖x - p‖ - a u) / (b u - a u)) = ‖x - p‖ := by
    field_simp [(sub_pos.mpr (hab u)).ne']
    ring
  rw [heq, norm_smul_sphereDirection v (sub_ne_zero.mpr hx.1), sub_add_cancel]

def radialShellEquiv (p : E) (a b : sphere (0 : E) 1 → ℝ) (v : sphere (0 : E) 1)
    (ha : ∀ u, 0 < a u) (hab : ∀ u, a u < b u) :
    PartialEquiv (sphere (0 : E) 1 × unitInterval) E where
  toFun := radialShellInclusion p a b
  invFun := radialShellProjection p a b v
  source := univ
  target := radialShell p a b v
  map_source' := by
    intro q _
    have hnorm := norm_radialShellInclusion_sub p a b ha hab q
    have hrange := radial_interpolation_mem _ _ (hab q.1) q.2
    have hpos := lt_of_lt_of_le (ha q.1) hrange.1
    have hdir : sphereDirection v (radialShellInclusion p a b q - p) = q.1 := by
      simp only [radialShellInclusion, add_sub_cancel_right]
      exact sphereDirection_pos_smul v q.1 hpos
    refine ⟨?_, ?_⟩
    · intro heq
      rw [heq, sub_self, norm_zero] at hnorm
      exact hpos.ne' hnorm.symm
    · rw [hdir, hnorm]
      exact hrange
  map_target' := fun _ _ ↦ mem_univ _
  left_inv' := fun q _ ↦ radialShellProjection_inclusion p a b v ha hab q
  right_inv' := fun _ hx ↦ radialShellInclusion_projection p a b v hab hx

end Basic
section Smooth
variable [InnerProductSpace ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

theorem contMDiff_radialShellInclusion (p : E) (a b : sphere (0 : E) 1 → ℝ)
    (ha : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ a) (hb : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ b) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ (radialShellInclusion p a b) :=
  (((ha.comp contMDiff_fst).add (((hb.comp contMDiff_fst).sub (ha.comp contMDiff_fst)).mul
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd))).smul
    (contMDiff_coe_sphere.comp contMDiff_fst)).add contMDiff_const

theorem contMDiffOn_radialShellProjection (p : E) (a b : sphere (0 : E) 1 → ℝ)
    (v : sphere (0 : E) 1) (hab : ∀ u, a u < b u)
    (ha : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ a) (hb : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ b) :
    ContMDiffOn 𝓘(ℝ, E) ((𝓡 n).prod (𝓡∂ 1)) ∞ (radialShellProjection p a b v)
      (radialShell p a b v) := by
  have hd : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ (fun x ↦ sphereDirection v (x - p))
      (radialShell p a b v) :=
    (contMDiffOn_sphereDirection v).comp (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn
      (fun _ hx ↦ sub_ne_zero.mpr hx.1)
  have hn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x ↦ ‖x - p‖) (radialShell p a b v) := by
    intro x hx
    exact ((contDiffAt_norm ℝ (sub_ne_zero.mpr hx.1)).comp x
      (contDiffAt_id.sub contDiffAt_const)).contMDiffAt.contMDiffWithinAt
  have hden := (hb.comp_contMDiffOn hd).sub (ha.comp_contMDiffOn hd)
  have hdenne : ∀ x ∈ radialShell p a b v,
      b (sphereDirection v (x - p)) - a (sphereDirection v (x - p)) ≠ 0 :=
    fun _ _ ↦ ne_of_gt (sub_pos.mpr (hab _))
  have ht : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun x ↦ (‖x - p‖ - a (sphereDirection v (x - p))) /
        (b (sphereDirection v (x - p)) - a (sphereDirection v (x - p))))
      (radialShell p a b v) := by
    have hm := (hn.sub (ha.comp_contMDiffOn hd)).mul (hden.inv₀ hdenne)
    apply hm.congr
    intro x _
    exact (div_eq_mul_inv _ _).symm
  exact hd.prodMk (contMDiffOn_projIcc.comp ht
    (fun _ hx ↦ normalized_radius_mem (hab _) hx.2))

end Smooth
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/RadialShell.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/EllipsoidRadialGraph.lean ======
section


noncomputable section
open Set Metric Manifold Module
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ellipsoidRadialFunction (A : E ≃L[ℝ] E) (r : ℝ) (u : sphere (0 : E) 1) : ℝ :=
  r / ‖A.symm (u : E)‖

private theorem norm_symm_unit_pos (A : E ≃L[ℝ] E) (u : sphere (0 : E) 1) :
    0 < ‖A.symm (u : E)‖ := by
  apply norm_pos_iff.mpr
  intro h
  apply ne_zero_of_mem_unit_sphere u
  simpa only [A.apply_symm_apply, map_zero] using congrArg A h

theorem ellipsoidRadialFunction_pos (A : E ≃L[ℝ] E) {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : E) 1) : 0 < ellipsoidRadialFunction A r u :=
  div_pos hr (norm_symm_unit_pos A u)

theorem contMDiff_ellipsoidRadialFunction {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (A : E ≃L[ℝ] E) (r : ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (ellipsoidRadialFunction A r) := by
  have hA : ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ (fun u : sphere (0 : E) 1 ↦ A.symm (u : E)) :=
    A.symm.contDiff.contMDiff.comp contMDiff_coe_sphere
  have hn : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun u : sphere (0 : E) 1 ↦ ‖A.symm (u : E)‖) := by
    intro u
    exact (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (norm_symm_unit_pos A u).ne')).contMDiffAt.comp u
      (hA u)
  have hm := (contMDiff_const (c := r)).mul (hn.inv₀ (fun u ↦ (norm_symm_unit_pos A u).ne'))
  apply hm.congr
  intro u
  exact (div_eq_mul_inv r _).symm

theorem image_closedBall_affine_eq (A : E ≃L[ℝ] E) (p : E) (r : ℝ) :
    (fun x ↦ A x + p) '' closedBall 0 r = {y | ‖A.symm (y - p)‖ ≤ r} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [mem_ofPred_eq, add_sub_cancel_right, A.symm_apply_apply] using mem_closedBall_zero_iff.mp hx
  · intro hy
    refine ⟨A.symm (y - p), mem_closedBall_zero_iff.mpr hy, ?_⟩
    change A (A.symm (y - p)) + p = y
    rw [A.apply_symm_apply, sub_add_cancel]

theorem image_ball_affine_eq (A : E ≃L[ℝ] E) (p : E) (r : ℝ) :
    (fun x ↦ A x + p) '' ball 0 r = {y | ‖A.symm (y - p)‖ < r} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [mem_ofPred_eq, add_sub_cancel_right, A.symm_apply_apply] using mem_ball_zero_iff.mp hx
  · intro hy
    refine ⟨A.symm (y - p), mem_ball_zero_iff.mpr hy, ?_⟩
    change A (A.symm (y - p)) + p = y
    rw [A.apply_symm_apply, sub_add_cancel]

theorem smul_add_mem_closedEllipsoid_iff (A : E ≃L[ℝ] E) (p : E) (r : ℝ)
    (u : sphere (0 : E) 1) {t : ℝ} (ht : 0 ≤ t) :
    t • (u : E) + p ∈ (fun x ↦ A x + p) '' closedBall 0 r ↔
      t ≤ ellipsoidRadialFunction A r u := by
  rw [image_closedBall_affine_eq]
  change ‖A.symm (t • (u : E) + p - p)‖ ≤ r ↔ _
  rw [add_sub_cancel_right, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  exact (le_div_iff₀ (norm_symm_unit_pos A u)).symm

theorem smul_add_mem_openEllipsoid_iff (A : E ≃L[ℝ] E) (p : E) (r : ℝ)
    (u : sphere (0 : E) 1) {t : ℝ} (ht : 0 ≤ t) :
    t • (u : E) + p ∈ (fun x ↦ A x + p) '' ball 0 r ↔
      t < ellipsoidRadialFunction A r u := by
  rw [image_ball_affine_eq]
  change ‖A.symm (t • (u : E) + p - p)‖ < r ↔ _
  rw [add_sub_cancel_right, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  exact (lt_div_iff₀ (norm_symm_unit_pos A u)).symm

theorem ellipsoidRadialFunction_lt_ballRadialFunction
    (A : E ≃L[ℝ] E) (p : E) {r R : ℝ} (hr : 0 < r) (hp : ‖p‖ < R)
    (hsub : (fun x ↦ A x + p) '' closedBall 0 r ⊆ ball 0 R)
    (u : sphere (0 : E) 1) :
    ellipsoidRadialFunction A r u < DifferentialGeometry.Analysis.ballRadialFunction p R (u : E) := by
  have ha := ellipsoidRadialFunction_pos A hr u
  have hi := (smul_add_mem_closedEllipsoid_iff A p r u ha.le).mpr le_rfl
  exact (DifferentialGeometry.Analysis.smul_add_mem_ball_iff hp (norm_eq_of_mem_sphere u) ha.le).mp (hsub hi)

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/EllipsoidRadialGraph.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/EllipsoidShell.lean ======
section


noncomputable section
open Set Metric Manifold Module
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem closedBall_diff_openEllipsoid_eq_radialShell
    (A : E ≃L[ℝ] E) (p : E) {r R : ℝ} (hr : 0 < r) (hp : ‖p‖ < R)
    (v : sphere (0 : E) 1) :
    closedBall 0 R \ (fun x ↦ A x + p) '' ball 0 r =
      radialShell p (ellipsoidRadialFunction A r)
        (fun u ↦ DifferentialGeometry.Analysis.ballRadialFunction p R (u : E)) v := by
  ext x
  let u := sphereDirection v (x - p)
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have houter := DifferentialGeometry.Analysis.smul_add_mem_closedBall_iff hp hu (norm_nonneg (x - p))
  have hinner := smul_add_mem_openEllipsoid_iff A p r u (norm_nonneg (x - p))
  constructor
  · rintro ⟨hxB, hxA⟩
    have hxp : x ≠ p := by
      intro h
      apply hxA
      refine ⟨0, mem_ball_self hr, ?_⟩
      simpa only [map_zero, zero_add] using h.symm
    have hrec : ‖x - p‖ • (u : E) + p = x := by
      rw [norm_smul_sphereDirection v (sub_ne_zero.mpr hxp), sub_add_cancel]
    refine ⟨hxp, ?_, ?_⟩
    · exact le_of_not_gt (fun h ↦ hxA (hrec ▸ hinner.mpr h))
    · exact houter.mp (hrec.symm ▸ hxB)
  · intro hx
    have hrec : ‖x - p‖ • (u : E) + p = x := by
      rw [norm_smul_sphereDirection v (sub_ne_zero.mpr hx.1), sub_add_cancel]
    refine ⟨hrec ▸ houter.mpr hx.2.2, ?_⟩
    intro hxA
    exact (hinner.mp (hrec.symm ▸ hxA)).not_ge hx.2.1

theorem exists_smooth_ellipsoidShell_parametrization
    {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (A : E ≃L[ℝ] E) (p : E) {r R : ℝ} (hr : 0 < r) (hp : ‖p‖ < R)
    (hsub : (fun x ↦ A x + p) '' closedBall 0 r ⊆ ball 0 R)
    (v : sphere (0 : E) 1) :
    ∃ e : PartialEquiv (sphere (0 : E) 1 × unitInterval) E,
      e.source = univ ∧ e.target = closedBall 0 R \ (fun x ↦ A x + p) '' ball 0 r ∧
      ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ e ∧
      ContMDiffOn 𝓘(ℝ, E) ((𝓡 n).prod (𝓡∂ 1)) ∞ e.symm e.target := by
  let a := ellipsoidRadialFunction A r
  let b := fun u : sphere (0 : E) 1 ↦ DifferentialGeometry.Analysis.ballRadialFunction p R (u : E)
  have ha : ∀ u, 0 < a u := ellipsoidRadialFunction_pos A hr
  have hab : ∀ u, a u < b u := ellipsoidRadialFunction_lt_ballRadialFunction A p hr hp hsub
  have has : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ a := contMDiff_ellipsoidRadialFunction A r
  have hbs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ b :=
    (DifferentialGeometry.Analysis.contDiff_ballRadialFunction hp).contMDiff.comp contMDiff_coe_sphere
  refine ⟨radialShellEquiv p a b v ha hab, rfl, ?_,
    contMDiff_radialShellInclusion p a b has hbs,
    contMDiffOn_radialShellProjection p a b v hab has hbs⟩
  exact (closedBall_diff_openEllipsoid_eq_radialShell A p hr hp v).symm

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/EllipsoidShell.lean ======
