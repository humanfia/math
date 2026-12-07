-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Periodic/Immersion.lean, DifferentialGeometry/Analysis/Calculus/ProdWithin.lean, DifferentialGeometry/Topology/LoopSpace/ImmersionStability.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Submission.DG.Topology.Compactness.Nonvanishing
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Submission.DG.Analysis.Calculus.TimeJet.SpatialDerivatives
import Submission.DG.Topology.LoopSpace.Regular

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Periodic/Immersion.lean ======
section


set_option autoImplicit false

open Set Metric Filter
open scoped Topology

namespace DifferentialGeometry.Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem eq_of_deriv_close_of_eq {f d : ℝ → F} {x y : ℝ} {v : F} {C : ℝ}
    (hf : ∀ r ∈ uIcc x y, HasDerivAt f (d r) r)
    (hd : ∀ r ∈ uIcc x y, ‖d r - v‖ ≤ C) (hC : C < ‖v‖) (heq : f x = f y) :
    x = y := by
  have hres : ∀ r ∈ uIcc x y,
      HasDerivWithinAt (fun t => f t - t • v) (d r - v) (uIcc x y) r := by
    intro r hr
    simpa only [one_smul, Pi.sub_apply, id_eq] using
      ((hf r hr).fun_sub ((hasDerivAt_id r).smul_const v)).hasDerivWithinAt
  have hb := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    hres hd left_mem_uIcc right_mem_uIcc
  have hid : (f y - y • v) - (f x - x • v) = -((y - x) • v) := by
    rw [heq, sub_smul]
    abel
  rw [hid, norm_neg, norm_smul] at hb
  by_contra hxy
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  have hle : ‖v‖ ≤ C := (mul_le_mul_iff_right₀ hpos).mp (by simpa only [mul_comm] using hb)
  exact hC.not_ge hle

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
  {T : ℝ} [Fact (0 < T)]

theorem exists_uniform_injective_radius_of_deriv_close
    {c v : P → AddCircle T → F}
    (hv : Continuous (fun p : P × AddCircle T => v p.1 p.2))
    (hderiv : ∀ (p : P) (r : ℝ), HasDerivAt (fun t : ℝ => c p (t : AddCircle T))
      (v p (r : AddCircle T)) r)
    (hne : ∀ p z, v p z ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (p : P) (g : AddCircle T → F),
        Differentiable ℝ (fun t : ℝ => g (t : AddCircle T)) →
        (∀ r : ℝ, ‖deriv (fun t : ℝ => g (t : AddCircle T)) r -
          deriv (fun t : ℝ => c p (t : AddCircle T)) r‖ < ε) →
        (∀ r : ℝ, deriv (fun t : ℝ => g (t : AddCircle T)) r ≠ 0) ∧
        ∀ z w : AddCircle T, dist z w < δ → g z = g w → z = w := by
  obtain ⟨m, hm, hbound⟩ :=
    DifferentialGeometry.Topology.exists_pos_lt_norm_of_isCompact isCompact_univ hv.continuousOn
      (fun q _ => hne q.1 q.2)
  have hcont : Continuous (fun a : ℝ × (P × AddCircle T) =>
      ‖v a.2.1 (a.2.2 + (a.1 : AddCircle T)) - v a.2.1 a.2.2‖) :=
    ((hv.comp (continuous_snd.fst.prodMk
      (continuous_snd.snd.add ((AddCircle.continuous_mk' T).comp continuous_fst)))).sub
      (hv.comp continuous_snd)).norm
  have hnear : ∀ᶠ r : ℝ in 𝓝 0, ∀ q : P × AddCircle T,
      ‖v q.1 (q.2 + (r : AddCircle T)) - v q.1 q.2‖ < m / 4 := by
    have hlocal : ∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ (univ : Set (P × AddCircle T)),
        ‖v q.1 (q.2 + (r : AddCircle T)) - v q.1 q.2‖ < m / 4 := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro q _
      apply hcont.continuousAt.eventually (gt_mem_nhds ?_)
      simpa only [AddCircle.coe_zero, add_zero, sub_self, norm_zero] using
        (div_pos hm (by norm_num : (0 : ℝ) < 4))
    filter_upwards [hlocal] with r hr q using hr q (mem_univ q)
  obtain ⟨δ, hδ, hmod⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨m / 4, div_pos hm (by norm_num), δ, hδ, ?_⟩
  intro p g hg hclose
  refine ⟨?_, ?_⟩
  · intro r hz
    have hh := hclose r
    rw [hz, (hderiv p r).deriv, zero_sub, norm_neg] at hh
    have hb := hbound (p, (r : AddCircle T)) (mem_univ _)
    linarith
  intro z w hzw heq
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective z
  have hnorm : ‖w - z‖ < δ := by simpa only [dist_eq_norm, norm_sub_rev] using hzw
  obtain ⟨d, hd, hsmall⟩ := QuotientAddGroup.norm_lt_iff.mp hnorm
  have hxd : ((x + d : ℝ) : AddCircle T) = w := by
    rw [AddCircle.coe_add, hx, hd]
    abel
  have heq' : g (x : AddCircle T) = g ((x + d : ℝ) : AddCircle T) := by
    simpa only [hx, hxd] using heq
  have hxy : x = x + d := by
    apply eq_of_deriv_close_of_eq
      (f := fun t : ℝ => g (t : AddCircle T))
      (d := deriv (fun t : ℝ => g (t : AddCircle T))) (v := v p z) (C := m / 2)
      (fun r _ => (hg r).hasDerivAt) ?_ ?_ heq'
    · intro r hr
      have hrsmall : ‖r - x‖ < δ :=
        (show ‖r - x‖ ≤ ‖d‖ by
          simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
            abs_sub_left_of_mem_uIcc hr).trans_lt
          hsmall
      have hvariation := hmod (show r - x ∈ ball (0 : ℝ) δ by
        simpa only [mem_ball, dist_zero_right] using hrsmall) (p, z)
      have hrepr : z + ((r - x : ℝ) : AddCircle T) = (r : AddCircle T) := by
        rw [← hx, ← AddCircle.coe_add]
        congr 1
        abel
      rw [hrepr] at hvariation
      have hderivClose := hclose r
      rw [(hderiv p r).deriv] at hderivClose
      calc
        ‖deriv (fun t : ℝ => g (t : AddCircle T)) r - v p z‖ ≤
            ‖deriv (fun t : ℝ => g (t : AddCircle T)) r - v p (r : AddCircle T)‖ +
              ‖v p (r : AddCircle T) - v p z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ m / 2 := by linarith
    · have h := hbound (p, z) (mem_univ _)
      linarith
  simpa only [hx, hxd] using congrArg (fun t : ℝ => (t : AddCircle T)) hxy

theorem exists_uniform_injective_radius
    {c v : P → AddCircle T → F}
    (hv : Continuous (fun p : P × AddCircle T => v p.1 p.2))
    (hderiv : ∀ (p : P) (r : ℝ), HasDerivAt (fun t : ℝ => c p (t : AddCircle T))
      (v p (r : AddCircle T)) r)
    (hne : ∀ p z, v p z ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p z w, dist z w < δ → c p z = c p w → z = w := by
  obtain ⟨ε, hε, δ, hδ, hstable⟩ :=
    exists_uniform_injective_radius_of_deriv_close hv hderiv hne
  refine ⟨δ, hδ, fun p => ?_⟩
  exact (hstable p (c p) (fun r => (hderiv p r).differentiableAt)
    (fun _ => by simpa only [sub_self, norm_zero] using hε)).2

theorem isCompact_self_coincidences_of_hasDerivAt
    {c v : P → AddCircle T → F}
    (hc : Continuous (fun p : P × AddCircle T => c p.1 p.2))
    (hv : Continuous (fun p : P × AddCircle T => v p.1 p.2))
    (hderiv : ∀ (p : P) (r : ℝ), HasDerivAt (fun t : ℝ => c p (t : AddCircle T))
      (v p (r : AddCircle T)) r)
    (hne : ∀ p z, v p z ≠ 0) :
    IsCompact {q : P × (AddCircle T × AddCircle T) |
      q.2.1 ≠ q.2.2 ∧ c q.1 q.2.1 = c q.1 q.2.2} := by
  obtain ⟨δ, hδ, hsep⟩ := exists_uniform_injective_radius hv hderiv hne
  have hset : {q : P × (AddCircle T × AddCircle T) |
      q.2.1 ≠ q.2.2 ∧ c q.1 q.2.1 = c q.1 q.2.2} =
      {q : P × (AddCircle T × AddCircle T) |
      δ ≤ dist q.2.1 q.2.2 ∧ c q.1 q.2.1 = c q.1 q.2.2} := by
    ext q
    constructor
    · rintro ⟨hneq, heq⟩
      exact ⟨le_of_not_gt (fun hlt => hneq (hsep q.1 q.2.1 q.2.2 hlt heq)), heq⟩
    · rintro ⟨hgap, heq⟩
      refine ⟨?_, heq⟩
      intro hz
      rw [hz, dist_self] at hgap
      exact hδ.not_ge hgap
  rw [hset]
  exact ((isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd)).inter
    (isClosed_eq (hc.comp (continuous_fst.prodMk continuous_snd.fst))
      (hc.comp (continuous_fst.prodMk continuous_snd.snd)))).isCompact

end DifferentialGeometry.Calculus
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Periodic/Immersion.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/ProdWithin.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

universe u v w

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem derivWithin_prod_fst_of_hasFDerivWithinAt
    (F : ℝ × X → Y) (F' : (ℝ × X) →L[ℝ] Y) {J : Set ℝ} {U : Set X}
    {t : ℝ} {y₀ : X} (hy₀ : y₀ ∈ U) (huniq : UniqueDiffWithinAt ℝ J t)
    (hF : HasFDerivWithinAt F F' (J ×ˢ U) (t, y₀)) :
    derivWithin (fun r : ℝ => F (r, y₀)) J t = F' (1, 0) := by
  have hι : HasFDerivWithinAt (fun r : ℝ => (r, y₀))
      (ContinuousLinearMap.inl ℝ ℝ X) J t :=
    (hasFDerivAt_prodMk_left t y₀).hasFDerivWithinAt
  have hmap : MapsTo (fun r : ℝ => (r, y₀)) J (J ×ˢ U) := fun r hr => ⟨hr, hy₀⟩
  have hcomp := hF.comp t hι hmap
  exact (hcomp.hasDerivWithinAt.congr (fun r _ => rfl) rfl).derivWithin huniq

theorem fderiv_prod_snd_of_hasFDerivWithinAt
    (F : ℝ × X → Y) (F' : (ℝ × X) →L[ℝ] Y) {J : Set ℝ} {U : Set X}
    {t : ℝ} {y₀ : X} (ht : t ∈ J) (hU : U ∈ 𝓝 y₀)
    (hF : HasFDerivWithinAt F F' (J ×ˢ U) (t, y₀)) (y' : X) :
    fderiv ℝ (fun y : X => F (t, y)) y₀ y' = F' (0, y') := by
  have hι : HasFDerivAt (fun y : X => (t, y)) (ContinuousLinearMap.inr ℝ ℝ X) y₀ :=
    hasFDerivAt_prodMk_right t y₀
  have hmem : ∀ᶠ y : X in 𝓝 y₀, (t, y) ∈ J ×ˢ U := by
    filter_upwards [hU] with y hy
    exact ⟨ht, hy⟩
  have hcomp := hF.comp_hasFDerivAt y₀ hι hmem
  have h1 : fderiv ℝ (fun y : X => F (t, y)) y₀
      = F'.comp (ContinuousLinearMap.inr ℝ ℝ X) := hcomp.fderiv
  rw [h1]
  rfl

theorem hasDerivWithinAt_prod_curve
    (F : ℝ × X → Y) (F' : (ℝ × X) →L[ℝ] Y) (y : ℝ → X) (y' : X) {J : Set ℝ} {U : Set X}
    {t : ℝ} {y₀ : X} (hy : y t = y₀) (hF : HasFDerivWithinAt F F' (J ×ˢ U) (t, y₀))
    (hy' : HasDerivWithinAt y y' J t) (hmap : ∀ r ∈ J, y r ∈ U) :
    HasDerivWithinAt (fun r : ℝ => F (r, y r)) (F' (1, 0) + F' (0, y')) J t := by
  have hF' : HasFDerivWithinAt F F' (J ×ˢ U) (t, y t) := by rw [hy]; exact hF
  have hid : HasFDerivWithinAt (fun r : ℝ => r) (1 : ℝ →L[ℝ] ℝ) J t :=
    (hasFDerivAt_id t).hasFDerivWithinAt
  have hpair : HasFDerivWithinAt (fun r : ℝ => (r, y r))
      ((1 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.toSpanSingleton ℝ y')) J t :=
    hid.prodMk hy'.hasFDerivWithinAt
  have hmap' : MapsTo (fun r : ℝ => (r, y r)) J (J ×ˢ U) := fun r hr => ⟨hr, hmap r hr⟩
  have hcomp := hF'.comp t hpair hmap'
  have hval : ((F' : (ℝ × X) →L[ℝ] Y) ∘SL
      ((1 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.toSpanSingleton ℝ y'))) (1 : ℝ)
      = F' (1, 0) + F' (0, y') := by
    change F' (((1 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.toSpanSingleton ℝ y')) 1) = _
    have h : ((1 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.toSpanSingleton ℝ y')) 1
        = ((1 : ℝ), y') := by
      simp [ContinuousLinearMap.prod_apply]
    rw [h]
    rw [show ((1 : ℝ), y') = (1, 0) + ((0 : ℝ), y') by simp, map_add]
  have h := hcomp.hasDerivWithinAt.congr (fun r _ => rfl) rfl
  rw [hval] at h
  exact h

end DifferentialGeometry.Analysis.Calculus
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/ProdWithin.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/ImmersionStability.lean ======
section


noncomputable section

open Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

private theorem periodic_deriv_circle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : AddCircle (1 : ℝ) → F) :
    Function.Periodic (deriv (fun r : ℝ => c (r : AddCircle (1 : ℝ)))) 1 := by
  simpa only [iteratedDeriv_one] using
    DifferentialGeometry.Topology.periodic_iteratedDeriv (n := 1)
      (f := fun r : ℝ => c (r : AddCircle (1 : ℝ))) (T := 1) (by
        intro r
        simp only [AddCircle.coe_add_period])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem contMDiff_loop_family_slice
    (γ : ℝ × AddCircle (1 : ℝ) → M) {J : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ (p.2, (p.1 : AddCircle (1 : ℝ)))) (univ ×ˢ J))
    {t : ℝ} (ht : t ∈ J) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun r : ℝ => γ (t, (r : AddCircle (1 : ℝ)))) := by
  apply contMDiffOn_univ.mp
  exact hγ.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
    (fun r _ => ⟨mem_univ r, ht⟩)

theorem deriv_loop_family_comp (e : M → F) (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (γ : ℝ × AddCircle (1 : ℝ) → M) {J : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ (p.2, (p.1 : AddCircle (1 : ℝ)))) (univ ×ˢ J)) {t : ℝ} (ht : t ∈ J) (r : ℝ) :
    deriv (fun s : ℝ => e (γ (t, (s : AddCircle (1 : ℝ))))) r =
      mfderiv I 𝓘(ℝ, F) e (γ (t, (r : AddCircle (1 : ℝ))))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => γ (t, (s : AddCircle (1 : ℝ)))) r (1 : ℝ)) := by
  have hh := mfderiv_comp_apply r (he.mdifferentiableAt (by simp))
    ((contMDiff_loop_family_slice γ hγ ht).mdifferentiableAt (by simp)) (1 : ℝ)
  rw [mfderiv_eq_fderiv] at hh
  exact hh

theorem norm_deriv_loop_family_sub_le_iteratedFDerivWithin_one
    (e : M → F) (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (γ Γ : ℝ × AddCircle (1 : ℝ) → M) {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ (p.2, (p.1 : AddCircle (1 : ℝ)))) (univ ×ˢ Icc a b))
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => Γ (p.2, (p.1 : AddCircle (1 : ℝ)))) (univ ×ˢ Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) (r : ℝ) :
    ‖deriv (fun s : ℝ => e (Γ (t, (s : AddCircle (1 : ℝ))))) r -
      deriv (fun s : ℝ => e (γ (t, (s : AddCircle (1 : ℝ))))) r‖ ≤
      ‖iteratedFDerivWithin ℝ 1
          (fun q : ℝ × ℝ => e (Γ (q.2, (q.1 : AddCircle (1 : ℝ)))))
          (univ ×ˢ Icc a b) (r, t) -
        iteratedFDerivWithin ℝ 1
          (fun q : ℝ × ℝ => e (γ (q.2, (q.1 : AddCircle (1 : ℝ)))))
          (univ ×ˢ Icc a b) (r, t)‖ := by
  let f : ℝ × ℝ → F := fun q => e (γ (q.2, (q.1 : AddCircle (1 : ℝ))))
  let g : ℝ × ℝ → F := fun q => e (Γ (q.2, (q.1 : AddCircle (1 : ℝ))))
  have hf : ContDiffOn ℝ ∞ f (univ ×ˢ Icc a b) := contMDiffOn_iff_contDiffOn.mp
    ((he.contMDiffOn (s := univ)).comp hγ (fun _ _ => mem_univ _))
  have hg : ContDiffOn ℝ ∞ g (univ ×ˢ Icc a b) := contMDiffOn_iff_contDiffOn.mp
    ((he.contMDiffOn (s := univ)).comp hΓ (fun _ _ => mem_univ _))
  have huniq : UniqueDiffWithinAt ℝ (univ ×ˢ Icc a b) (r, t) :=
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)) (r, t) ⟨mem_univ _, ht⟩
  change ‖deriv (fun s => g (s, t)) r - deriv (fun s => f (s, t)) r‖ ≤ _
  have hgd := DifferentialGeometry.Analysis.Calculus.derivWithin_prod_fst_of_hasFDerivWithinAt g _
    (show t ∈ Icc a b from ht) uniqueDiffWithinAt_univ
    ((hg (r, t) ⟨mem_univ _, ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hfd := DifferentialGeometry.Analysis.Calculus.derivWithin_prod_fst_of_hasFDerivWithinAt f _
    (show t ∈ Icc a b from ht) uniqueDiffWithinAt_univ
    ((hf (r, t) ⟨mem_univ _, ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  rw [derivWithin_univ] at hgd hfd
  rw [hgd, hfd]
  have hdist := dist_iteratedFDerivWithin_one (𝕜 := ℝ) g f huniq huniq
  rw [dist_eq_norm, dist_eq_norm] at hdist
  rw [hdist]
  have hb := ContinuousLinearMap.le_opNorm
    (fderivWithin ℝ g (univ ×ˢ Icc a b) (r, t) -
      fderivWithin ℝ f (univ ×ˢ Icc a b) (r, t)) ((1 : ℝ), (0 : ℝ))
  simpa only [sub_apply, Prod.norm_def, norm_one, norm_zero,
    max_eq_left zero_le_one, mul_one] using hb

theorem exists_loop_family_immersion_separation_radius
    (e : M → F) (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (heinj : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, F) e p))
    (γ : ℝ × AddCircle (1 : ℝ) → M) {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ (p.2, (p.1 : AddCircle (1 : ℝ)))) (univ ×ˢ Icc a b))
    (hi : ∀ r t, t ∈ Icc a b →
      mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => γ (t, (s : AddCircle (1 : ℝ)))) r (1 : ℝ) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ Γ : ℝ × AddCircle (1 : ℝ) → M,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
          (fun p : ℝ × ℝ => Γ (p.2, (p.1 : AddCircle (1 : ℝ)))) (univ ×ˢ Icc a b) →
        (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
          ‖iteratedFDerivWithin ℝ 1
              (fun p : ℝ × ℝ => e (Γ (p.2, (p.1 : AddCircle (1 : ℝ))))) (univ ×ˢ Icc a b) q -
            iteratedFDerivWithin ℝ 1
              (fun p : ℝ × ℝ => e (γ (p.2, (p.1 : AddCircle (1 : ℝ)))))
              (univ ×ˢ Icc a b) q‖ < ε) →
        (∀ r t, t ∈ Icc a b →
          mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => Γ (t, (s : AddCircle (1 : ℝ)))) r (1 : ℝ) ≠ 0) ∧
        ∀ t ∈ Icc a b, ∀ z w : AddCircle (1 : ℝ),
          z ≠ w → Γ (t, z) = Γ (t, w) → δ ≤ dist z w := by
  let c : Icc a b → AddCircle (1 : ℝ) → F := fun t z => e (γ (t, z))
  let hp (t : Icc a b) := periodic_deriv_circle (c t)
  let v : Icc a b → AddCircle (1 : ℝ) → F := fun t => (hp t).lift
  have hF : ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ => e (γ (q.2, (q.1 : AddCircle (1 : ℝ))))) (univ ×ˢ Icc a b) :=
    contMDiffOn_iff_contDiffOn.mp
      ((he.contMDiffOn (s := univ)).comp hγ (fun _ _ => mem_univ _))
  have hvreal : Continuous (fun p : Icc a b × ℝ =>
      deriv (fun s : ℝ => c p.1 (s : AddCircle (1 : ℝ))) p.2) :=
    (DifferentialGeometry.Analysis.contDiffOn_deriv_fst isOpen_univ
      (uniqueDiffOn_Icc hab) hF).continuousOn.comp_continuous
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        (fun p => ⟨mem_univ _, p.1.2⟩)
  have hv : Continuous (fun p : Icc a b × AddCircle (1 : ℝ) => v p.1 p.2) :=
    DifferentialGeometry.Topology.continuous_periodic_family hvreal hp
  have hcderiv (t : Icc a b) (r : ℝ) : HasDerivAt (fun s : ℝ => c t (s : AddCircle (1 : ℝ)))
      (v t (r : AddCircle (1 : ℝ))) r := by
    exact ((he.comp (contMDiff_loop_family_slice γ hγ t.2)).contDiff.differentiable
      (by simp) r).hasDerivAt
  have hvne (t : Icc a b) (z : AddCircle (1 : ℝ)) : v t z ≠ 0 := by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
    change deriv (fun s : ℝ => e (γ (t, (s : AddCircle (1 : ℝ))))) r ≠ 0
    rw [deriv_loop_family_comp e he γ hγ t.2 r]
    exact (map_ne_zero_iff _ (heinj _)).mpr (hi r t t.2)
  obtain ⟨ε, hε, δ, hδ, hstable⟩ :=
    DifferentialGeometry.Calculus.exists_uniform_injective_radius_of_deriv_close hv hcderiv hvne
  refine ⟨ε, hε, δ, hδ, fun Γ hΓ hclose => ?_⟩
  have hs (t : Icc a b) :
      (∀ r : ℝ, deriv (fun s : ℝ => e (Γ (t, (s : AddCircle (1 : ℝ))))) r ≠ 0) ∧
      ∀ z w : AddCircle (1 : ℝ), dist z w < δ → e (Γ (t, z)) = e (Γ (t, w)) → z = w := by
    apply hstable t (fun z => e (Γ (t, z)))
      ((he.comp (contMDiff_loop_family_slice Γ hΓ t.2)).contDiff.differentiable
        (by simp))
    intro r
    obtain ⟨s, hs, hsr⟩ := AddCircle.eq_coe_Ico (r : AddCircle (1 : ℝ))
    have heq (c₀ : AddCircle (1 : ℝ) → F) :
        deriv (fun y : ℝ => c₀ (y : AddCircle (1 : ℝ))) r =
          deriv (fun y : ℝ => c₀ (y : AddCircle (1 : ℝ))) s := by
      let hper := periodic_deriv_circle c₀
      change hper.lift (r : AddCircle (1 : ℝ)) = hper.lift (s : AddCircle (1 : ℝ))
      rw [hsr]
    rw [heq (fun z => e (Γ (t, z))), heq (fun z => e (γ (t, z)))]
    exact lt_of_le_of_lt
      (norm_deriv_loop_family_sub_le_iteratedFDerivWithin_one e he γ Γ hab hγ hΓ t.2 s)
      (hclose (s, t) ⟨⟨hs.1, hs.2.le⟩, t.2⟩)
  refine ⟨?_, ?_⟩
  · intro r t ht hz
    have hnot := (hs ⟨t, ht⟩).1 r
    apply hnot
    rw [deriv_loop_family_comp e he Γ hΓ ht r]
    change mfderiv I 𝓘(ℝ, F) e (Γ (t, (r : AddCircle (1 : ℝ))))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => Γ (t, (s : AddCircle (1 : ℝ)))) r (1 : ℝ)) = 0
    change mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => Γ (t, (s : AddCircle (1 : ℝ)))) r (1 : ℝ) = 0 at hz
    rw [hz, map_zero]
  · intro t ht z w hzw heq
    exact le_of_not_gt (fun hlt => hzw ((hs ⟨t, ht⟩).2 z w hlt (congrArg e heq)))

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/ImmersionStability.lean ======
