-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Cutoff/LipschitzCutoff.lean, DifferentialGeometry/Analysis/Calculus/Cutoff/SmallGermCutoff.lean, DifferentialGeometry/Analysis/Calculus/Interpolation/SmallPerturbation.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/IdentityTangentGerm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Geometry.Manifold.Diffeomorph
import Submission.DG.Analysis.Calculus.Inverse.VectorParameterizedInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Cutoff/LipschitzCutoff.lean ======
section


noncomputable section
open Set Metric
open scoped NNReal

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem lipschitzWith_cutoff_smul
    {ψ : E → ℝ} {f : E → F} {B c r : ℝ≥0}
    (hψ : LipschitzWith B ψ) (hψnorm : ∀ x, ‖ψ x‖ ≤ 1)
    (hψout : ∀ x, x ∉ closedBall 0 r → ψ x = 0)
    (hf : LipschitzOnWith c f (closedBall 0 r)) (hf0 : f 0 = 0) :
    LipschitzWith (c * (1 + B * r)) (fun x ↦ ψ x • f x) := by
  have hfbound (x : E) (hx : x ∈ closedBall 0 r) : ‖f x‖ ≤ c * r := by
    have h := hf.norm_sub_le hx (show (0 : E) ∈ closedBall 0 r by simp)
    rw [hf0, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) c.coe_nonneg)
  have hin (x y : E) (hx : x ∈ closedBall 0 r) (hy : y ∈ closedBall 0 r) :
      ‖ψ x • f x - ψ y • f y‖ ≤ (c * (1 + B * r) : ℝ≥0) * ‖x - y‖ := by
    have he : ψ x • f x - ψ y • f y = ψ x • (f x - f y) + (ψ x - ψ y) • f y := by
      simp only [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      ‖ψ x • (f x - f y) + (ψ x - ψ y) • f y‖ ≤
          ‖ψ x‖ * ‖f x - f y‖ + ‖ψ x - ψ y‖ * ‖f y‖ := by
        simpa only [norm_smul] using norm_add_le (ψ x • (f x - f y)) ((ψ x - ψ y) • f y)
      _ ≤ 1 * (c * ‖x - y‖) + (B * ‖x - y‖) * (c * r) := by
        gcongr
        · exact hψnorm x
        · exact hf.norm_sub_le hx hy
        · exact hψ.norm_sub_le x y
        · exact hfbound y hy
      _ = _ := by push_cast; ring
  have hout (x y : E) (hx : x ∈ closedBall 0 r) (hy : y ∉ closedBall 0 r) :
      ‖ψ x • f x - ψ y • f y‖ ≤ (c * (1 + B * r) : ℝ≥0) * ‖x - y‖ := by
    have hp := hψ.norm_sub_le x y
    rw [hψout y hy, sub_zero] at hp
    rw [hψout y hy, zero_smul, sub_zero, norm_smul]
    calc
      ‖ψ x‖ * ‖f x‖ ≤ (B * ‖x - y‖) * (c * r) :=
        mul_le_mul hp (hfbound x hx) (norm_nonneg _) (mul_nonneg B.coe_nonneg (norm_nonneg _))
      _ ≤ (c * (1 + B * r) : ℝ≥0) * ‖x - y‖ := by
        push_cast
        nlinarith [mul_nonneg c.coe_nonneg (norm_nonneg (x - y))]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm]
  by_cases hx : x ∈ closedBall 0 r
  · by_cases hy : y ∈ closedBall 0 r
    · exact hin x y hx hy
    · exact hout x y hx hy
  · by_cases hy : y ∈ closedBall 0 r
    · simpa only [norm_sub_rev] using hout y x hy hx
    · simp only [hψout x hx, hψout y hy, zero_smul, sub_self, norm_zero]
      positivity

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Cutoff/LipschitzCutoff.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Cutoff/SmallGermCutoff.lean ======
section


noncomputable section
open Set Metric Filter Topology
open scoped ContDiff NNReal

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_small_compact_extension_of_zero_derivative
    {f : E → F} {U : Set E} (hU : IsOpen U) (h0U : (0 : E) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hf0 : f 0 = 0) (hdf0 : fderiv ℝ f 0 = 0)
    (c : ℝ≥0) (hc : 0 < c) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ U ∧ g =ᶠ[𝓝 0] f ∧ LipschitzWith c g := by
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport
    (b.contDiff : ContDiff ℝ ∞ (b : E → ℝ)) (by simp)
  let δ : ℝ≥0 := c / (1 + B)
  have hδ : (0 : ℝ) < δ := by change 0 < (c : ℝ) / (1 + B); positivity
  have hdf := (hf.contDiffAt (hU.mem_nhds h0U)).continuousAt_fderiv (by simp)
  have hsmall : ∀ᶠ x in 𝓝 (0 : E), ‖fderiv ℝ f x‖ < δ :=
    hdf.norm.eventually_lt_const (by simpa only [hdf0, norm_zero] using hδ)
  obtain ⟨a, ha, haU⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds h0U) hsmall)
  let r : ℝ≥0 := ⟨a / 2, by positivity⟩
  have hr : (0 : ℝ) < r := by change 0 < a / 2; positivity
  have hball (x : E) (hx : x ∈ closedBall 0 r) : x ∈ U ∧ ‖fderiv ℝ f x‖ < δ := by
    apply haU
    rw [mem_ball, dist_zero_right]
    have hn := mem_closedBall_zero_iff.mp hx
    change ‖x‖ ≤ a / 2 at hn
    linarith
  have hflip : LipschitzOnWith δ f (closedBall 0 r) :=
    (convex_closedBall (0 : E) (r : ℝ)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx ↦ (hf.contDiffAt (hU.mem_nhds (hball x hx).1)).differentiableAt (by simp))
      (fun x hx ↦ (hball x hx).2.le)
  let ψ : E → ℝ := fun x ↦ b ((r : ℝ)⁻¹ • x)
  have hscale : ContDiff ℝ ∞ (fun x : E ↦ (r : ℝ)⁻¹ • x) :=
    (contDiff_id : ContDiff ℝ ∞ (id : E → E)).const_smul (r : ℝ)⁻¹
  have hψsmooth : ContDiff ℝ ∞ ψ := b.contDiff.comp hscale
  have hscalelip : LipschitzWith r⁻¹ (fun x : E ↦ (r : ℝ)⁻¹ • x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), NNReal.coe_inv, le_refl]
  have hψlip : LipschitzWith (B * r⁻¹) ψ := hB.comp hscalelip
  have hψnorm (x : E) : ‖ψ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact b.le_one
  have hψout (x : E) (hx : x ∉ closedBall 0 r) : ψ x = 0 := by
    apply b.zero_of_le_dist
    change 1 ≤ dist ((r : ℝ)⁻¹ • x) 0
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      ← div_eq_inv_mul]
    exact (one_le_div hr).mpr (not_le.mp (fun h ↦ hx (mem_closedBall_zero_iff.mpr h))).le
  let g : E → F := fun x ↦ ψ x • f x
  have hgsupport : tsupport g ⊆ closedBall 0 r :=
    closure_minimal (Function.support_subset_iff'.mpr (fun x hx ↦ by
      change ψ x • f x = 0
      rw [hψout x hx, zero_smul])) isClosed_closedBall
  have hgsmooth : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact hψsmooth.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hxr : x ∉ closedBall 0 r := fun h ↦ hx (hball x h).1
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E ↦ (0 : F)) x).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hxr] with y hy
      change ψ y • f y = 0
      rw [hψout y hy, zero_smul]
  have hgcompact : HasCompactSupport g :=
    (isCompact_closedBall (0 : E) (r : ℝ)).of_isClosed_subset (isClosed_tsupport g) hgsupport
  have hgerm : g =ᶠ[𝓝 0] f := by
    have hb0 : (b : E → ℝ) =ᶠ[𝓝 0] 1 := b.eventuallyEq_one_of_mem_ball (by simp [b])
    have hs0 : Tendsto (fun x : E ↦ (r : ℝ)⁻¹ • x) (𝓝 0) (𝓝 0) := by
      simpa only [smul_zero] using hscale.continuous.tendsto (0 : E)
    filter_upwards [hb0.comp_tendsto hs0] with x hx
    change b ((r : ℝ)⁻¹ • x) = 1 at hx
    change b ((r : ℝ)⁻¹ • x) • f x = f x
    rw [hx, one_smul]
  refine ⟨g, hgsmooth, hgcompact, hgsupport.trans (fun x hx ↦ (hball x hx).1), hgerm, ?_⟩
  have hbound := lipschitzWith_cutoff_smul hψlip hψnorm hψout hflip hf0
  have hrn : r ≠ 0 := by exact_mod_cast hr.ne'
  have heq : δ * (1 + B * r⁻¹ * r) = c := by
    rw [mul_assoc B, inv_mul_cancel₀ hrn, mul_one]
    exact div_mul_cancel₀ c (by positivity)
  exact heq ▸ hbound

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Cutoff/SmallGermCutoff.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Interpolation/SmallPerturbation.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold NNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

theorem bijective_id_add_of_lipschitz {u : E → E} {c : ℝ≥0}
    (hu : LipschitzWith c u) (hc : c < 1) : Function.Bijective (fun x ↦ x + u x) := by
  have hT (y : E) : ContractingWith c (fun x ↦ y - u x) := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul fun x z ↦ ?_⟩
    simpa only [dist_sub_left] using hu.dist_le_mul x z
  constructor
  · intro x z hxz
    apply (hT (x + u x)).fixedPoint_unique'
    · exact sub_eq_iff_eq_add.mpr rfl
    · exact sub_eq_iff_eq_add.mpr hxz
  · intro y
    refine ⟨(hT y).fixedPoint (fun x ↦ y - u x), ?_⟩
    exact (sub_eq_iff_eq_add.mp (hT y).fixedPoint_isFixedPt).symm

variable [NormedSpace ℝ E]

theorem exists_diffeomorphs_of_small_lipschitz_displacement
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {u : P × E → E} (hu : ContDiff ℝ ∞ u)
    (hsmall : ∀ p, ∃ c : ℝ≥0, c < 1 ∧ LipschitzWith c (fun x ↦ u (p, x))) :
    ∃ D : P → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      ContDiff ℝ ∞ (fun q : P × E ↦ D q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : P × E ↦ (D q.1).symm q.2) ∧
      ∀ p x, D p x = x + u (p, x) := by
  let h : P × E → E := fun q ↦ q.2 + u q
  have hh : ContDiff ℝ ∞ h := contDiff_snd.add hu
  have hbij (p : P) : Function.Bijective (fun x ↦ h (p, x)) := by
    obtain ⟨c, hc, hlip⟩ := hsmall p
    exact bijective_id_add_of_lipschitz hlip hc
  have hvertical (p : P) (x : E) : ∃ A : E ≃L[ℝ] E,
      ∀ w, fderiv ℝ h (p, x) (0, w) = A w := by
    obtain ⟨c, hc, hlip⟩ := hsmall p
    let B := fderiv ℝ (fun z ↦ u (p, z)) x
    have hBnorm : ‖B‖₊ ≤ c := norm_fderiv_le_of_lipschitz ℝ hlip
    have hBbij : Function.Bijective (fun z ↦ z + B z) :=
      bijective_id_add_of_lipschitz (B.lipschitzWith.weaken hBnorm) hc
    let L := ContinuousLinearMap.id ℝ E + B
    let A : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L
      (LinearMap.ker_eq_bot.mpr hBbij.1) (LinearMap.range_eq_top.mpr hBbij.2)
    refine ⟨A, ?_⟩
    intro w
    have hdu := (hu.differentiable (by simp) (p, x)).hasFDerivAt
    have hd := hasFDerivAt_snd.add hdu
    have hcderiv := (hdu.comp x ((hasFDerivAt_const p x).prodMk (hasFDerivAt_id x))).fderiv
    have hBw : B w = fderiv ℝ u (p, x) (0, w) :=
      congrArg (fun T : E →L[ℝ] E ↦ T w) hcderiv
    change fderiv ℝ (Prod.snd + u) (p, x) (0, w) = A w
    rw [hd.fderiv]
    change w + fderiv ℝ u (p, x) (0, w) = w + B w
    rw [hBw]
  obtain ⟨R, hR, hleft, hright⟩ := exists_contDiffOn_vector_inverse_of_bijective
    isOpen_univ (show ContDiffOn ℝ ∞ h (univ ×ˢ univ) from hh.contDiffOn)
    (fun p _ ↦ hbij p) (fun p _ x ↦ hvertical p x)
  have hR' : ContDiff ℝ ∞ R := contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hR)
  let D (p : P) : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toEquiv :=
        { toFun := fun x ↦ h (p, x)
          invFun := fun y ↦ R (p, y)
          left_inv := hleft p (mem_univ p)
          right_inv := hright p (mem_univ p) }
      contMDiff_toFun := (hh.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hR'.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  exact ⟨D, hh, hR', fun _ _ ↦ rfl⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Interpolation/SmallPerturbation.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/IdentityTangentGerm.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold NNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_compact_isotopy_realizing_identity_tangent_germ
    {f : E → E} {U : Set E} (hU : IsOpen U) (h0U : (0 : E) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hf0 : f 0 = 0)
    (hdf0 : HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0) :
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      ContDiff ℝ ∞ (fun q : ℝ × E ↦ D q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × E ↦ (D q.1).symm q.2) ∧
      D 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧
      (D 1 : E → E) =ᶠ[𝓝 0] f ∧ (∀ p, D p 0 = 0) ∧
      ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧
        ∀ p x, x ∉ K → D p x = x ∧ (D p).symm x = x := by
  let h : E → E := fun x ↦ f x - x
  have hh : ContDiffOn ℝ ∞ h U := hf.sub contDiffOn_id
  have hh0 : h 0 = 0 := by simp only [h, hf0, sub_self]
  have hd : fderiv ℝ h 0 = 0 := by
    have hhderiv : HasFDerivAt h
        (ContinuousLinearMap.id ℝ E - ContinuousLinearMap.id ℝ E) 0 :=
      hdf0.sub (hasFDerivAt_id 0)
    rw [hhderiv.fderiv, sub_self]
  obtain ⟨g, hg, hgcompact, hgU, hgerm, hglip⟩ :=
    exists_small_compact_extension_of_zero_derivative hU h0U hh hh0 hd (1 / 2) (by norm_num)
  have hg0 : g 0 = 0 := hgerm.eq_of_nhds.trans hh0
  let u : ℝ × E → E := fun q ↦ Real.smoothTransition q.1 • g q.2
  have hu : ContDiff ℝ ∞ u :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).smul (hg.comp contDiff_snd)
  have husmall (p : ℝ) : ∃ c : ℝ≥0, c < 1 ∧ LipschitzWith c (fun x ↦ u (p, x)) := by
    refine ⟨1 / 2, by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (Real.smoothTransition p • g x) (Real.smoothTransition p • g y) ≤ _
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg p)]
    calc
      Real.smoothTransition p * ‖g x - g y‖ ≤ 1 * ((1 / 2 : ℝ≥0) * ‖x - y‖) :=
        mul_le_mul (Real.smoothTransition.le_one p) (hglip.norm_sub_le x y)
          (norm_nonneg _) (by norm_num)
      _ = _ := by rw [one_mul, dist_eq_norm]
  obtain ⟨D, hD, hDi, hDe⟩ := exists_diffeomorphs_of_small_lipschitz_displacement hu husmall
  have hfix (p : ℝ) (x : E) (hx : x ∉ tsupport g) : D p x = x := by
    rw [hDe]
    change x + Real.smoothTransition p • g x = x
    rw [image_eq_zero_of_notMem_tsupport hx, smul_zero, add_zero]
  refine ⟨D, hD, hDi, ?_, ?_, ?_, tsupport g, hgcompact.isCompact, hgU, ?_⟩
  · apply Diffeomorph.ext
    intro x
    rw [hDe]
    change x + Real.smoothTransition 0 • g x = x
    rw [Real.smoothTransition.zero, zero_smul, add_zero]
  · filter_upwards [hgerm] with x hx
    rw [hDe]
    change x + Real.smoothTransition 1 • g x = f x
    rw [Real.smoothTransition.one, one_smul, hx]
    change x + (f x - x) = f x
    abel
  · intro p
    rw [hDe]
    change (0 : E) + Real.smoothTransition p • g 0 = 0
    rw [hg0, smul_zero, add_zero]
  · intro p x hx
    refine ⟨hfix p x hx, ?_⟩
    apply (D p).injective
    exact ((D p).apply_symm_apply x).trans (hfix p x hx).symm

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/IdentityTangentGerm.lean ======
