-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Curve/C1Gluing.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Curve/ManifoldC1Gluing.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Curve/FiniteManifoldC1Gluing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Order.Interval.Set.Monotone

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Curve/C1Gluing.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem fderiv_eq_of_deriv_eq {f : ℝ → X} {s t : Set ℝ} {x : ℝ}
    (h : derivWithin f s x = derivWithin f t x) :
    fderivWithin ℝ f s x = fderivWithin ℝ f t x := by
  apply DFunLike.ext _ _
  intro r
  rw [show r = r • (1 : ℝ) by simp, map_smul, map_smul,
    fderivWithin_derivWithin, fderivWithin_derivWithin, h]

theorem contDiffOn_Icc_join {f : ℝ → X} {a c b : ℝ}
    (hac : a < c) (hcb : c < b)
    (hl : ContDiffOn ℝ 1 f (Icc a c))
    (hr : ContDiffOn ℝ 1 f (Icc c b))
    (hder : derivWithin f (Icc a c) c = derivWithin f (Icc c b) c) :
    ContDiffOn ℝ 1 f (Icc a b) := by
  let L : Set ℝ := Icc a c
  let R : Set ℝ := Icc c b
  let J : Set ℝ := Icc a b
  let d : ℝ → ℝ →L[ℝ] X := fun x ↦
    Set.piecewise (Iic c) (fderivWithin ℝ f L) (fderivWithin ℝ f R) x
  have hLu : UniqueDiffOn ℝ L := by
    simpa only [L] using uniqueDiffOn_Icc hac
  have hRu : UniqueDiffOn ℝ R := by
    simpa only [R] using uniqueDiffOn_Icc hcb
  have hJu : UniqueDiffOn ℝ J := by
    simpa only [J] using uniqueDiffOn_Icc (hac.trans hcb)
  have hder' : fderivWithin ℝ f L c = fderivWithin ℝ f R c := by
    apply fderiv_eq_of_deriv_eq
    simpa only [L, R] using hder
  have hdl : ContinuousOn (fderivWithin ℝ f L) L := by
    exact (hl.continuousOn_fderivWithin hLu (by norm_num))
  have hdr : ContinuousOn (fderivWithin ℝ f R) R := by
    exact (hr.continuousOn_fderivWithin hRu (by norm_num))
  have hd : ContinuousOn d J := by
    apply ContinuousOn.piecewise (t := Iic c)
    · rintro x ⟨_, hx⟩
      have hxc : x = c := by simpa using hx
      subst x
      exact hder'
    · apply hdl.mono
      rintro x ⟨hxJ, hxc⟩
      have hxc' : x ≤ c := by simpa using hxc
      exact ⟨hxJ.1, hxc'⟩
    · apply hdr.mono
      rintro x ⟨hxJ, hcx⟩
      have hcx' : c ≤ x := by simpa using hcx
      exact ⟨hcx', hxJ.2⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hJu]
  refine ⟨by simp, d, contDiffOn_zero.mpr hd, ?_⟩
  intro x hx
  rcases lt_trichotomy x c with hxc | rfl | hcx
  · have hxL : x ∈ L := ⟨hx.1, hxc.le⟩
    have hleft : HasFDerivWithinAt f (fderivWithin ℝ f L x) L x :=
      (hl.differentiableOn (by norm_num) x hxL).hasFDerivWithinAt
    have hright : HasFDerivWithinAt f (fderivWithin ℝ f L x) R x := by
      apply HasFDerivWithinAt.of_notMem_closure
      rw [isClosed_Icc.closure_eq]
      exact fun hxR ↦ (not_le_of_gt hxc) hxR.1
    have hu := hleft.union hright
    rw [show L ∪ R = J by
      simpa only [L, R, J] using Icc_union_Icc_eq_Icc hac.le hcb.le] at hu
    rw [show d x = fderivWithin ℝ f L x by
      simp only [d, Set.piecewise, ite_eq_left (show x ∈ Iic c from hxc.le)]]
    exact hu
  · have hcL : x ∈ L := ⟨hac.le, le_rfl⟩
    have hcR : x ∈ R := ⟨le_rfl, hcb.le⟩
    have hleft : HasFDerivWithinAt f (fderivWithin ℝ f L x) L x :=
      (hl.differentiableOn (by norm_num) x hcL).hasFDerivWithinAt
    have hright : HasFDerivWithinAt f (fderivWithin ℝ f L x) R x := by
      rw [hder']
      exact (hr.differentiableOn (by norm_num) x hcR).hasFDerivWithinAt
    have hu := hleft.union hright
    rw [show L ∪ R = J by
      simpa only [L, R, J] using Icc_union_Icc_eq_Icc hac.le hcb.le] at hu
    rw [show d x = fderivWithin ℝ f L x by
      simp only [d, Set.piecewise, ite_eq_left (mem_Iic.mpr le_rfl)]]
    exact hu
  · have hxR : x ∈ R := ⟨hcx.le, hx.2⟩
    have hright : HasFDerivWithinAt f (fderivWithin ℝ f R x) R x :=
      (hr.differentiableOn (by norm_num) x hxR).hasFDerivWithinAt
    have hleft : HasFDerivWithinAt f (fderivWithin ℝ f R x) L x := by
      apply HasFDerivWithinAt.of_notMem_closure
      rw [isClosed_Icc.closure_eq]
      exact fun hxL ↦ (not_le_of_gt hcx) hxL.2
    have hu := hleft.union hright
    rw [show L ∪ R = J by
      simpa only [L, R, J] using Icc_union_Icc_eq_Icc hac.le hcb.le] at hu
    rw [show d x = fderivWithin ℝ f R x by
      simp only [d, Set.piecewise, ite_eq_right
        (show x ∉ Iic c from not_le.mpr hcx)]]
    exact hu

end TimeSobolev
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Curve/C1Gluing.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Curve/ManifoldC1Gluing.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

theorem curve_c1_join {gamma : Real → M} {a c b : Real}
    (hac : a < c) (hcb : c < b)
    (hl : ContMDiffOn 𝓘(Real, Real) I 1 gamma (Icc a c))
    (hr : ContMDiffOn 𝓘(Real, Real) I 1 gamma (Icc c b))
    (hder :
      derivWithin ((extChartAt I (gamma c)) ∘ gamma) (Icc a c) c =
        derivWithin ((extChartAt I (gamma c)) ∘ gamma) (Icc c b) c) :
    ContMDiffOn 𝓘(Real, Real) I 1 gamma (Icc a b) := by
  let phi : Real → E := (extChartAt I (gamma c)) ∘ gamma
  have hpreL : gamma ⁻¹' (chartAt H (gamma c)).source ∈ 𝓝[Icc a c] c :=
    (hl.continuousOn c ⟨hac.le, le_rfl⟩)
      ((chartAt H (gamma c)).open_source.mem_nhds
        (mem_chart_source H (gamma c)))
  rw [nhdsWithin_Icc_eq_nhdsLE hac] at hpreL
  have hinterL : gamma ⁻¹' (chartAt H (gamma c)).source ∩ Icc a c ∈ 𝓝[≤] c :=
    inter_mem hpreL (Icc_mem_nhdsLE hac)
  obtain ⟨d, hdc, hdsub⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp hinterL
  have hsrcL : MapsTo gamma (Icc d c) (chartAt H (gamma c)).source :=
    fun x hx ↦ (hdsub hx).1
  have hsubL : Icc d c ⊆ Icc a c := fun x hx ↦ (hdsub hx).2
  have hpreR : gamma ⁻¹' (chartAt H (gamma c)).source ∈ 𝓝[Icc c b] c :=
    (hr.continuousOn c ⟨le_rfl, hcb.le⟩)
      ((chartAt H (gamma c)).open_source.mem_nhds
        (mem_chart_source H (gamma c)))
  rw [nhdsWithin_Icc_eq_nhdsGE hcb] at hpreR
  have hinterR : gamma ⁻¹' (chartAt H (gamma c)).source ∩ Icc c b ∈ 𝓝[≥] c :=
    inter_mem hpreR (Icc_mem_nhdsGE hcb)
  obtain ⟨e, hce, hesum⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hinterR
  have hsrcR : MapsTo gamma (Icc c e) (chartAt H (gamma c)).source :=
    fun x hx ↦ (hesum hx).1
  have hsubR : Icc c e ⊆ Icc c b := fun x hx ↦ (hesum hx).2
  have hphiL : ContDiffOn Real 1 phi (Icc d c) := by
    have hchart :=
      ((contMDiffOn_iff_target.mp (hl.mono hsubL)).2 (gamma c)).mono
        (fun x hx ↦ ⟨hx, by
          rw [extChartAt_source]
          exact hsrcL hx⟩)
    exact (by simpa only [phi] using hchart.contDiffOn)
  have hphiR : ContDiffOn Real 1 phi (Icc c e) := by
    have hchart :=
      ((contMDiffOn_iff_target.mp (hr.mono hsubR)).2 (gamma c)).mono
        (fun x hx ↦ ⟨hx, by
          rw [extChartAt_source]
          exact hsrcR hx⟩)
    exact (by simpa only [phi] using hchart.contDiffOn)
  have hsetL : Icc d c =ᶠ[𝓝 c] Icc a c := by
    filter_upwards [Ioi_mem_nhds hdc] with x hx
    apply propext
    constructor
    · intro h
      exact hsubL h
    · intro h
      exact ⟨hx.le, h.2⟩
  have hsetR : Icc c e =ᶠ[𝓝 c] Icc c b := by
    filter_upwards [Iio_mem_nhds hce] with x hx
    apply propext
    constructor
    · intro h
      exact hsubR h
    · intro h
      exact ⟨h.1, hx.le⟩
  have hder' : derivWithin phi (Icc d c) c = derivWithin phi (Icc c e) c := by
    rw [derivWithin_congr_set hsetL, derivWithin_congr_set hsetR]
    exact hder
  have hphi : ContDiffOn Real 1 phi (Icc d e) :=
    contDiffOn_Icc_join hdc hce hphiL hphiR hder'
  have hcont : ContinuousOn gamma (Icc a b) := by
    rw [← Icc_union_Icc_eq_Icc hac.le hcb.le]
    exact hl.continuousOn.union_of_isClosed hr.continuousOn
      isClosed_Icc isClosed_Icc
  intro x hx
  rcases lt_trichotomy x c with hxc | hxc | hcx
  · apply (hl x ⟨hx.1, hxc.le⟩).mono_of_mem_nhdsWithin
    apply mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Iio_mem_nhds hxc))
    intro y hy
    exact ⟨hy.1.1, hy.2.le⟩
  · subst x
    apply contMDiffWithinAt_iff_target.mpr
    refine ⟨hcont c ⟨hac.le, hcb.le⟩, ?_⟩
    have hc : c ∈ Icc d e := ⟨hdc.le, hce.le⟩
    have hsmall : ContMDiffWithinAt 𝓘(Real, Real) 𝓘(Real, E) 1 phi
        (Icc d e) c := (hphi c hc).contMDiffWithinAt
    apply hsmall.mono_of_mem_nhdsWithin
    apply mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Ioo_mem_nhds hdc hce))
    intro y hy
    exact ⟨hy.2.1.le, hy.2.2.le⟩
  · apply (hr x ⟨hcx.le, hx.2⟩).mono_of_mem_nhdsWithin
    apply mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Ioi_mem_nhds hcx))
    intro y hy
    exact ⟨hy.2.le, hy.1.2⟩

end TimeSobolev
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Curve/ManifoldC1Gluing.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Curve/FiniteManifoldC1Gluing.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

theorem curve_c1_fin {gamma : Real → M} {t : Nat → Real} {m : Nat}
    (hm : 0 < m)
    (ht : ∀ k, k < m → t k < t (k + 1))
    (hpiece : ∀ k, k < m →
      ContMDiffOn 𝓘(Real, Real) I 1 gamma (Icc (t k) (t (k + 1))))
    (hnode : ∀ k, 0 < k → k < m →
      derivWithin ((extChartAt I (gamma (t k))) ∘ gamma)
          (Icc (t (k - 1)) (t k)) (t k) =
        derivWithin ((extChartAt I (gamma (t k))) ∘ gamma)
          (Icc (t k) (t (k + 1))) (t k)) :
    ContMDiffOn 𝓘(Real, Real) I 1 gamma (Icc (t 0) (t m)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      cases m with
      | zero => exact (Nat.lt_asymm hm hm).elim
      | succ n =>
          by_cases hn : n = 0
          · subst n
            simpa only [Nat.zero_add, Nat.reduceAdd] using hpiece 0 (by omega)
          · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
            have hleft : ContMDiffOn 𝓘(Real, Real) I 1 gamma (Icc (t 0) (t n)) :=
              ih n (Nat.lt_succ_self n) hnpos
                (fun k hk ↦ ht k (hk.trans (Nat.lt_succ_self n)))
                (fun k hk ↦ hpiece k (hk.trans (Nat.lt_succ_self n)))
                (fun k hk0 hk ↦ hnode k hk0 (hk.trans (Nat.lt_succ_self n)))
            have hright : ContMDiffOn 𝓘(Real, Real) I 1 gamma
                (Icc (t n) (t (n + 1))) :=
              hpiece n (Nat.lt_succ_self n)
            have hmono : StrictMonoOn t (Iic (n + 1)) :=
              strictMonoOn_Iic_of_lt_succ fun k hk ↦ ht k hk
            have h0n : t 0 < t n :=
              hmono (by simp) (by simp) hnpos
            have hnnext : t n < t (n + 1) :=
              ht n (Nat.lt_succ_self n)
            have hprev : t (n - 1) < t n := by
              have h := ht (n - 1) (by omega)
              rw [Nat.sub_add_cancel (Nat.succ_le_iff.mpr hnpos)] at h
              exact h
            have hsets : Icc (t 0) (t n) =ᶠ[nhds (t n)] Icc (t (n - 1)) (t n) := by
              have h0prev : t 0 ≤ t (n - 1) := by
                exact hmono.monotoneOn (by simp) (by simp; omega) (Nat.zero_le _)
              filter_upwards [Ioi_mem_nhds hprev] with x hx
              apply propext
              constructor
              · intro h
                exact ⟨hx.le, h.2⟩
              · intro h
                exact ⟨h0prev.trans h.1, h.2⟩
            have hder :
                derivWithin ((extChartAt I (gamma (t n))) ∘ gamma)
                    (Icc (t 0) (t n)) (t n) =
                  derivWithin ((extChartAt I (gamma (t n))) ∘ gamma)
                    (Icc (t n) (t (n + 1))) (t n) := by
              rw [derivWithin_congr_set hsets]
              exact hnode n hnpos (Nat.lt_succ_self n)
            exact curve_c1_join h0n hnnext hleft hright hder

end TimeSobolev
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Curve/FiniteManifoldC1Gluing.lean ======
