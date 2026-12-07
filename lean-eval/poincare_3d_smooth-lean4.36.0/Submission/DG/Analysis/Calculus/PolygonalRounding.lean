-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/CurveSubdivision.lean, DifferentialGeometry/Analysis/Calculus/SmoothCorner.lean, DifferentialGeometry/Analysis/Calculus/PolygonalRounding.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.Deriv.Mul
import Submission.DG.Topology.FiniteSubdivision
import Submission.DG.Topology.Compactness.Nonvanishing
import Submission.DG.Analysis.Calculus.SmoothMax
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/CurveSubdivision.lean ======
section


open Set

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_uniform_positive_functionals {a b : ℝ} {v : ℝ → E}
    (hv : ContinuousOn v (Icc a b)) (hne : ∀ x ∈ Icc a b, v x ≠ 0) :
    ∃ c > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∃ L : E →L[ℝ] ℝ,
      ‖L‖ = 1 ∧ ∀ y ∈ Icc a b, dist x y < δ → c < L (v y) := by
  obtain ⟨c, hc, hcv⟩ :=
    DifferentialGeometry.Topology.exists_pos_lt_norm_of_isCompact isCompact_Icc hv hne
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) (c / 2) (half_pos hc)
  refine ⟨c / 2, half_pos hc, δ, hδ, ?_⟩
  intro x hx
  obtain ⟨L, hL, hLx⟩ := exists_dual_vector ℝ (v x) (norm_ne_zero_iff.mpr (hne x hx))
  have hLx' : L (v x) = ‖v x‖ := by simpa only [RCLike.ofReal_real_eq_id, id_eq] using hLx
  refine ⟨L, hL, ?_⟩
  intro y hy hxy
  have hclose : ‖v x - v y‖ < c / 2 := by simpa only [dist_eq_norm] using hunif x hx y hy hxy
  have hbound := L.le_opNorm (v x - v y)
  rw [hL, one_mul, map_sub, Real.norm_eq_abs] at hbound
  have hl := (le_abs_self (L (v x) - L (v y))).trans hbound
  rw [hLx'] at hl
  linarith [hcv x hx]

theorem exists_strict_subdivision_positive_functionals
    {a b : ℝ} (hab : a < b) {v : ℝ → E}
    (hv : ContinuousOn v (Icc a b)) (hvne : ∀ x ∈ Icc a b, v x ≠ 0) :
    ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (U : Fin n → Set ℝ)
      (L : Fin n → E →L[ℝ] ℝ),
      0 < n ∧ StrictMono t ∧ t 0 = a ∧ t (Fin.last n) = b ∧
      ∀ i, IsOpen (U i) ∧ Icc (t i.castSucc) (t i.succ) ⊆ U i ∧
        ‖L i‖ = 1 ∧ ∀ x ∈ U i ∩ Icc a b, 0 < L i (v x) := by
  classical
  have hdual (x : Icc a b) : ∃ f : E →L[ℝ] ℝ, ‖f‖ = 1 ∧ 0 < f (v x) := by
    obtain ⟨f, hf, hfv⟩ := exists_dual_vector ℝ (v x) (norm_ne_zero_iff.mpr (hvne x x.property))
    exact ⟨f, hf, hfv ▸ norm_pos_iff.mpr (hvne x x.property)⟩
  choose f hf hfv using hdual
  let c (x : Icc a b) : Set (Icc a b) := {y | 0 < f x (v y)}
  have hc (x : Icc a b) : IsOpen (c x) :=
    isOpen_lt continuous_const ((f x).continuous.comp hv.domRestrict)
  have hcover : (univ : Set (Icc a b)) ⊆ ⋃ x, c x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, hfv x⟩
  obtain ⟨r, hr0, hrmono, ⟨m, hm⟩, hrcover⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab.le hc hcover
  let r' : Fin (m + 1) → ℝ := fun i => r i
  have hr'mono : Monotone r' := fun i j hij => hrmono hij
  obtain ⟨n, t, q, ht, _, ht0, htlast, hseg⟩ :=
    DifferentialGeometry.Geometry.exists_strict_subdiv r' hr'mono
  have hta : t 0 = a := ht0.trans hr0
  have htb : t (Fin.last n) = b := htlast.trans (hm m le_rfl)
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    have heq : (0 : Fin (n + 1)) = Fin.last n := Fin.ext (by simp [hn0])
    have := congrArg t heq
    rw [hta, htb] at this
    exact hab.ne this
  have hlocal (i : Fin n) : ∃ (U : Set ℝ) (L : E →L[ℝ] ℝ),
      IsOpen U ∧ Icc (t i.castSucc) (t i.succ) ⊆ U ∧
        ‖L‖ = 1 ∧ ∀ x ∈ U ∩ Icc a b, 0 < L (v x) := by
    obtain ⟨x, hx⟩ := hrcover (q i).val
    obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp (hc x)
    refine ⟨U, f x, hU, ?_, hf x, ?_⟩
    · intro y hy
      rw [(hseg i).1, (hseg i).2] at hy
      have hyab : y ∈ Icc a b :=
        ⟨(r (q i).val).property.1.trans hy.1, hy.2.trans (r ((q i).val + 1)).property.2⟩
      have hyc : (⟨y, hyab⟩ : Icc a b) ∈ c x := hx hy
      rw [← heq] at hyc
      exact hyc
    · intro y hy
      have hyc : (⟨y, hy.2⟩ : Icc a b) ∈ c x := by
        rw [← heq]
        exact hy.1
      exact hyc
  choose U L hU using hlocal
  exact ⟨n, t, U, L, hn, ht, hta, htb, hU⟩

theorem strictMonoOn_chord_interpolation
    {a b : ℝ} (hab : a < b) {γ v : ℝ → E} (L : E →L[ℝ] ℝ)
    (hγ : ContinuousOn γ (Icc a b))
    (hdγ : ∀ x ∈ Ioo a b, HasDerivAt γ (v x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 < L (v x))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun x => L (AffineMap.lineMap (γ x)
      (AffineMap.lineMap (γ a) (γ b) ((x - a) / (b - a))) τ)) (Icc a b) := by
  have hmono : StrictMonoOn (fun x => L (γ x)) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) (L.continuous.comp_continuousOn hγ)
    intro x hx
    rw [interior_Icc] at hx
    rw [(L.hasFDerivAt.comp_hasDerivAt x (hdγ x hx)).deriv]
    exact hpos x hx
  have hends : L (γ a) < L (γ b) := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  rcases eq_or_lt_of_le hτ.1 with hzero | hτpos
  · subst τ
    simpa only [AffineMap.lineMap_apply_zero] using hmono
  intro x hx y hy hxy
  have hcurve := hmono hx hy hxy
  have hratio : (x - a) / (b - a) < (y - a) / (b - a) :=
    div_lt_div_of_pos_right (sub_lt_sub_right hxy a) (sub_pos.mpr hab)
  have hchord : (x - a) / (b - a) * (L (γ b) - L (γ a)) + L (γ a) <
      (y - a) / (b - a) * (L (γ b) - L (γ a)) + L (γ a) :=
    by linarith only [mul_lt_mul_of_pos_right hratio (sub_pos.mpr hends)]
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul]
  have hweighted := add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left hcurve.le (sub_nonneg.mpr hτ.2))
    (mul_lt_mul_of_pos_left hchord hτpos)
  nlinarith

theorem injOn_chord_interpolation
    {a b : ℝ} (hab : a < b) {γ v : ℝ → E} (L : E →L[ℝ] ℝ)
    (hγ : ContinuousOn γ (Icc a b))
    (hdγ : ∀ x ∈ Ioo a b, HasDerivAt γ (v x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 < L (v x))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    InjOn (fun x => AffineMap.lineMap (γ x)
      (AffineMap.lineMap (γ a) (γ b) ((x - a) / (b - a))) τ) (Icc a b) := by
  intro x hx y hy heq
  exact (strictMonoOn_chord_interpolation hab L hγ hdγ hpos hτ).injOn hx hy (congrArg L heq)

theorem deriv_chord_interpolation_ne_zero
    {a b : ℝ} (hab : a < b) {γ v : ℝ → E} (L : E →L[ℝ] ℝ)
    (hγ : ContinuousOn γ (Icc a b))
    (hdγ : ∀ x ∈ Ioo a b, HasDerivAt γ (v x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 < L (v x))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo a b) :
    deriv (fun y => AffineMap.lineMap (γ y)
      (AffineMap.lineMap (γ a) (γ b) ((y - a) / (b - a))) τ) x ≠ 0 := by
  have hmono : StrictMonoOn (fun y => L (γ y)) (Icc a b) := by
    simpa only [AffineMap.lineMap_apply_zero] using
      strictMonoOn_chord_interpolation hab L hγ hdγ hpos (left_mem_Icc.mpr zero_le_one)
  have hends : 0 < L (γ b) - L (γ a) :=
    sub_pos.mpr (hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
  have hchord : HasDerivAt
      (fun y => AffineMap.lineMap (γ a) (γ b) ((y - a) / (b - a)))
      ((b - a)⁻¹ • (γ b - γ a)) x := by
    simpa only [Function.comp_def, one_div, id_eq] using
      (AffineMap.hasDerivAt_lineMap (a := γ a) (b := γ b)).scomp x
        (((hasDerivAt_id x).sub_const a).div_const (b - a))
  have hd : HasDerivAt (fun y => AffineMap.lineMap (γ y)
      (AffineMap.lineMap (γ a) (γ b) ((y - a) / (b - a))) τ)
      ((1 - τ) • v x + τ • ((b - a)⁻¹ • (γ b - γ a))) x := by
    convert ((hdγ x hx).const_smul (1 - τ)).add (hchord.const_smul τ) using 1
    ext y
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply]
  rw [hd.deriv]
  have hchordpos : 0 < (b - a)⁻¹ * (L (γ b) - L (γ a)) :=
    mul_pos (inv_pos.mpr (sub_pos.mpr hab)) hends
  have hproject : 0 < L ((1 - τ) • v x + τ • ((b - a)⁻¹ • (γ b - γ a))) := by
    simp only [map_add, map_smul, map_sub, smul_eq_mul]
    rcases lt_or_eq_of_le hτ.2 with hlt | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) (hpos x hx))
        (mul_nonneg hτ.1 hchordpos.le)
    · simpa only [sub_self, zero_mul, one_mul, zero_add] using hchordpos
  intro hzero
  rw [hzero, map_zero] at hproject
  exact lt_irrefl 0 hproject

theorem exists_strict_subdivision_chord_interpolation
    {a b : ℝ} (hab : a < b) {γ v : ℝ → E}
    (hγ : ContinuousOn γ (Icc a b))
    (hdγ : ∀ x ∈ Ioo a b, HasDerivAt γ (v x) x)
    (hv : ContinuousOn v (Icc a b)) (hvne : ∀ x ∈ Icc a b, v x ≠ 0) :
    ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (U : Fin n → Set ℝ)
      (L : Fin n → E →L[ℝ] ℝ),
      0 < n ∧ StrictMono t ∧ t 0 = a ∧ t (Fin.last n) = b ∧
      ∀ i, IsOpen (U i) ∧ Icc (t i.castSucc) (t i.succ) ⊆ U i ∧
        ‖L i‖ = 1 ∧ (∀ x ∈ U i ∩ Icc a b, 0 < L i (v x)) ∧
        ∀ τ ∈ Icc (0 : ℝ) 1,
          let H := fun x => AffineMap.lineMap (γ x)
            (AffineMap.lineMap (γ (t i.castSucc)) (γ (t i.succ))
              ((x - t i.castSucc) / (t i.succ - t i.castSucc))) τ
          InjOn H (Icc (t i.castSucc) (t i.succ)) ∧
            ∀ x ∈ Ioo (t i.castSucc) (t i.succ), deriv H x ≠ 0 := by
  obtain ⟨n, t, U, L, hn, ht, hta, htb, hlocal⟩ :=
    exists_strict_subdivision_positive_functionals hab hv hvne
  refine ⟨n, t, U, L, hn, ht, hta, htb, ?_⟩
  intro i
  obtain ⟨hU, hcover, hnorm, hpositive⟩ := hlocal i
  refine ⟨hU, hcover, hnorm, hpositive, ?_⟩
  intro τ hτ
  have hai : a ≤ t i.castSucc := by
    rw [← hta]
    exact ht.monotone (Fin.zero_le _)
  have hib : t i.succ ≤ b := by
    rw [← htb]
    exact ht.monotone (Fin.le_last _)
  have hsub : Icc (t i.castSucc) (t i.succ) ⊆ Icc a b := Icc_subset_Icc hai hib
  have hder : ∀ x ∈ Ioo (t i.castSucc) (t i.succ), HasDerivAt γ (v x) x :=
    fun x hx => hdγ x (Ioo_subset_Ioo hai hib hx)
  have hpos : ∀ x ∈ Ioo (t i.castSucc) (t i.succ), 0 < L i (v x) :=
    fun x hx => hpositive x
      ⟨hcover (Ioo_subset_Icc_self hx), hsub (Ioo_subset_Icc_self hx)⟩
  have hti : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
  exact ⟨injOn_chord_interpolation hti (L i) (hγ.mono hsub) hder hpos hτ,
    fun x hx => deriv_chord_interpolation_ne_zero hti (L i) (hγ.mono hsub) hder hpos hτ hx⟩

theorem norm_slope_sub_le_of_hasDerivWithinAt
    {a b ε : ℝ} (hab : a < b) {γ v : ℝ → E} {w : E}
    (hγ : ∀ x ∈ Icc a b, HasDerivWithinAt γ (v x) (Icc a b) x)
    (hv : ∀ x ∈ Icc a b, ‖v x - w‖ ≤ ε) :
    ‖slope γ a b - w‖ ≤ ε := by
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (fun y => γ y - y • w) (v x - w) (Icc a b) x := by
    convert (hγ x hx).sub ((hasDerivAt_id x).smul_const w).hasDerivWithinAt using 1
    · funext y
      rfl
    · simp only [one_smul]
  have hbound := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hv (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
  have halgebra : slope γ a b - w =
      (b - a)⁻¹ • ((γ b - b • w) - (γ a - a • w)) := by
    rw [slope_def_module]
    rw [show (γ b - b • w) - (γ a - a • w) =
      (γ b - γ a) - (b - a) • w by rw [sub_smul]; abel]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.ne'), one_smul]
  rw [halgebra, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr hab))]
  calc
    (b - a)⁻¹ * ‖γ b - b • w - (γ a - a • w)‖ ≤
        (b - a)⁻¹ * (ε * ‖b - a‖) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (sub_nonneg.mpr hab.le))
    _ = ε := by
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)]
      field_simp [sub_ne_zero.mpr hab.ne']

theorem exists_uniform_slope_approximation
    {a b : ℝ} {γ v : ℝ → E}
    (hγ : ∀ x ∈ Icc a b, HasDerivWithinAt γ (v x) (Icc a b) x)
    (hv : ContinuousOn v (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ Icc a b, ∀ w ∈ Icc a b,
      u < w → w - u < δ → ∀ x ∈ Icc u w, ‖slope γ u w - v x‖ ≤ ε := by
  obtain ⟨δ, hδ, hunif⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hv) ε hε
  refine ⟨δ, hδ, fun u hu w hw huw hmesh x hx => ?_⟩
  have hsub : Icc u w ⊆ Icc a b := Icc_subset_Icc hu.1 hw.2
  apply norm_slope_sub_le_of_hasDerivWithinAt huw
    (fun y hy => (hγ y (hsub hy)).mono hsub)
  intro y hy
  have h := hunif y (hsub hy) x (hsub hx) ((Real.dist_le_of_mem_Icc hy hx).trans_lt hmesh)
  simpa only [dist_eq_norm] using h.le

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/CurveSubdivision.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/SmoothCorner.lean ======
section


open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def smoothCorner (ε : ℝ) (p v w : E) (t : ℝ) : E :=
  p + t • v + Real.smoothMax ε t 0 • (w - v)

namespace smoothCorner

theorem contDiff (ε : ℝ) (p v w : E) : ContDiff ℝ ∞ (smoothCorner ε p v w) :=
  (contDiff_const.add (contDiff_id.smul contDiff_const)).add
    (((Real.smoothMax.contDiff ε).comp (contDiff_id.prodMk contDiff_const)).smul contDiff_const)

theorem hasDerivAt (ε : ℝ) (p v w : E) (t : ℝ) :
    HasDerivAt (smoothCorner ε p v w)
      ((1 - deriv (fun x => Real.smoothMax ε x 0) t) • v +
        deriv (fun x => Real.smoothMax ε x 0) t • w) t := by
  have hs : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothMax ε x 0) :=
    ((Real.smoothMax.contDiff ε).comp (contDiff_id.prodMk contDiff_const) :)
  have hd := ((hasDerivAt_id t).smul_const v).const_add p |>.add
    ((hs.differentiable (by simp) t).hasDerivAt.smul_const (w - v))
  convert hd using 1
  · rfl
  · simp only [one_smul, smul_sub, sub_smul]
    abel

theorem deriv (ε : ℝ) (p v w : E) (t : ℝ) :
    _root_.deriv (smoothCorner ε p v w) t =
      (1 - _root_.deriv (fun x => Real.smoothMax ε x 0) t) • v +
        _root_.deriv (fun x => Real.smoothMax ε x 0) t • w :=
  (hasDerivAt ε p v w t).deriv

theorem deriv_mem_segment (ε : ℝ) (p v w : E) (t : ℝ) :
    _root_.deriv (smoothCorner ε p v w) t ∈ segment ℝ v w := by
  rw [deriv, segment_eq_image_lineMap]
  exact ⟨_, Real.smoothMax.deriv_left_mem_Icc ε t 0, AffineMap.lineMap_apply_module _ _ _⟩

theorem norm_deriv_sub_le (ε : ℝ) (p v w q : E) {r : ℝ}
    (hv : ‖v - q‖ ≤ r) (hw : ‖w - q‖ ≤ r) (t : ℝ) :
    ‖_root_.deriv (smoothCorner ε p v w) t - q‖ ≤ r := by
  rw [← dist_eq_norm]
  apply (Metric.mem_closedBall.mp ?_)
  exact (convex_closedBall q r).segment_subset
    (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hv)
    (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw)
    (deriv_mem_segment ε p v w t)

theorem eq_left {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ -ε) (p v w : E) :
    smoothCorner ε p v w t = p + t • v := by
  have ht0 : t ≤ 0 := by linarith
  rw [smoothCorner, Real.smoothMax.eq_max_of_le hε (by
    rw [sub_zero, abs_of_nonpos ht0]
    linarith), max_eq_right ht0, zero_smul, add_zero]

theorem eq_right {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) (p v w : E) :
    smoothCorner ε p v w t = p + t • w := by
  have ht0 : 0 ≤ t := hε.le.trans ht
  rw [smoothCorner, Real.smoothMax.eq_max_of_le hε (by
    simpa only [sub_zero, abs_of_nonneg ht0] using ht), max_eq_left ht0, smul_sub]
  abel

theorem norm_sub_le {ε : ℝ} (hε : 0 < ε) (p v w : E) (t : ℝ) :
    ‖smoothCorner ε p v w t - (if t ≤ 0 then p + t • v else p + t • w)‖ ≤
      ε * ‖w - v‖ := by
  have hid : smoothCorner ε p v w t -
      (if t ≤ 0 then p + t • v else p + t • w) =
      (Real.smoothMax ε t 0 - max t 0) • (w - v) := by
    by_cases ht : t ≤ 0
    · rw [ite_eq_left ht, max_eq_right ht, sub_zero, smoothCorner]
      abel
    · rw [ite_eq_right ht, max_eq_left (le_of_not_ge ht), smoothCorner]
      simp only [sub_smul, smul_sub]
      abel
  rw [hid, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothMax.sub_max_mem_Icc hε t 0).1]
  exact mul_le_mul_of_nonneg_right (Real.smoothMax.sub_max_mem_Icc hε t 0).2 (norm_nonneg _)

theorem deriv_ne_zero (ε : ℝ) (p v w : E) (L : E →L[ℝ] ℝ)
    (hv : 0 < L v) (hw : 0 < L w) (t : ℝ) :
    _root_.deriv (smoothCorner ε p v w) t ≠ 0 := by
  have hd := deriv_mem_segment ε p v w t
  have hpos : 0 < L (_root_.deriv (smoothCorner ε p v w) t) :=
    ((convex_Ioi (0 : ℝ)).linear_preimage L.toLinearMap).segment_subset hv hw hd
  intro hz
  simp only [hz, map_zero, lt_self_iff_false] at hpos

theorem strictMono_comp (ε : ℝ) (p v w : E) (L : E →L[ℝ] ℝ)
    (hv : 0 < L v) (hw : 0 < L w) :
    StrictMono (fun t => L (smoothCorner ε p v w t)) := by
  apply strictMono_of_deriv_pos
  intro t
  change 0 < _root_.deriv (L ∘ smoothCorner ε p v w) t
  rw [(L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt ε p v w t)).deriv]
  have hmem := deriv_mem_segment ε p v w t
  rw [deriv] at hmem
  exact ((convex_Ioi (0 : ℝ)).linear_preimage L.toLinearMap).segment_subset hv hw hmem

theorem injective (ε : ℝ) (p v w : E) (L : E →L[ℝ] ℝ)
    (hv : 0 < L v) (hw : 0 < L w) : Function.Injective (smoothCorner ε p v w) := by
  intro s t hst
  exact (strictMono_comp ε p v w L hv hw).injective (congrArg L hst)

theorem map_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →ᵃ[ℝ] F) (ε : ℝ) (p v w : E) (t : ℝ) :
    f (smoothCorner ε p v w t) =
      smoothCorner ε (f p) (f.linear v) (f.linear w) t := by
  have hmap (q : E) (u : E) : f (q + u) = f q + f.linear u := by
    simpa only [vadd_eq_add, add_comm] using f.map_vadd q u
  simp only [smoothCorner, hmap, map_smul, map_sub]

end smoothCorner
end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/SmoothCorner.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/PolygonalRounding.lean ======
section


open Set Filter
open scoped ContDiff Topology NNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def roundedPolygonalCurve (h ε : ℝ) (p : ℤ → E) (t : ℝ) : E :=
  let k : ℤ := ⌊t / h + 1 / 2⌋
  smoothCorner ε (p k) (h⁻¹ • (p k - p (k - 1)))
    (h⁻¹ • (p (k + 1) - p k)) (t - k * h)

namespace roundedPolygonalCurve

theorem eq_corner_of_mem_Ico {h : ℝ} (hh : 0 < h)
    (ε : ℝ) (p : ℤ → E) (k : ℤ) {t : ℝ}
    (ht : t ∈ Ico ((k : ℝ) * h - h / 2) ((k : ℝ) * h + h / 2)) :
    roundedPolygonalCurve h ε p t =
      smoothCorner ε (p k) (h⁻¹ • (p k - p (k - 1)))
        (h⁻¹ • (p (k + 1) - p k)) (t - k * h) := by
  have hfloor : ⌊t / h + 1 / 2⌋ = k := by
    apply Int.floor_eq_iff.mpr
    constructor
    · rw [← sub_le_iff_le_add, le_div_iff₀ hh]
      nlinarith [ht.1]
    · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hh]
      nlinarith [ht.2]
  simp only [roundedPolygonalCurve, hfloor]

theorem eq_affine {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (p : ℤ → E) (k : ℤ) {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) * h + ε) (((k : ℝ) + 1) * h - ε)) :
    roundedPolygonalCurve h ε p t =
      p k + ((t - k * h) / h) • (p (k + 1) - p k) := by
  let j : ℤ := ⌊t / h + 1 / 2⌋
  have hlow : k ≤ j := by
    apply Int.le_floor.mpr
    rw [← sub_le_iff_le_add, le_div_iff₀ hh]
    nlinarith [ht.1]
  have hhigh : j < k + 2 := by
    apply Int.floor_lt.mpr
    push_cast
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ hh]
    nlinarith [ht.2]
  have hj : j = k ∨ j = k + 1 := by omega
  rcases hj with hj | hj
  · change smoothCorner ε (p j) (h⁻¹ • (p j - p (j - 1)))
      (h⁻¹ • (p (j + 1) - p j)) (t - j * h) = _
    rw [hj, smoothCorner.eq_right hε (by linarith [ht.1]), smul_smul, div_eq_mul_inv]
  · change smoothCorner ε (p j) (h⁻¹ • (p j - p (j - 1)))
      (h⁻¹ • (p (j + 1) - p j)) (t - j * h) = _
    rw [hj, smoothCorner.eq_left hε (by push_cast; linarith [ht.2])]
    simp only [add_sub_cancel_right, Int.cast_add, Int.cast_one, smul_smul]
    rw [show (t - ((k : ℝ) + 1) * h) * h⁻¹ = (t - k * h) / h - 1 by
      field_simp
      ring]
    simp only [sub_smul, one_smul, smul_sub]
    abel

theorem eq_corner_of_mem_Icc {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hεh : ε ≤ h / 2) (p : ℤ → E) (k : ℤ) {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) * h - h / 2) ((k : ℝ) * h + h / 2)) :
    roundedPolygonalCurve h ε p t =
      smoothCorner ε (p k) (h⁻¹ • (p k - p (k - 1)))
        (h⁻¹ • (p (k + 1) - p k)) (t - k * h) := by
  rcases ht.2.lt_or_eq with ht' | ht'
  · exact eq_corner_of_mem_Ico hh ε p k ⟨ht.1, ht'⟩
  · rw [eq_affine hh hε p k ⟨by linarith, by nlinarith⟩,
      smoothCorner.eq_right hε (by linarith), smul_smul, div_eq_mul_inv]

theorem image_Icc {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hεh : ε ≤ h / 2) (p : ℤ → E) (k : ℤ) :
    roundedPolygonalCurve h ε p '' Icc ((k : ℝ) * h - h / 2) ((k : ℝ) * h + h / 2) =
      smoothCorner ε (p k) (h⁻¹ • (p k - p (k - 1)))
        (h⁻¹ • (p (k + 1) - p k)) '' Icc (-h / 2) (h / 2) := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - k * h, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      (eq_corner_of_mem_Icc hh hε hεh p k ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t + k * h, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [eq_corner_of_mem_Icc hh hε hεh p k ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      add_sub_cancel_right]

theorem range_eq_iUnion_image_Icc {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hεh : ε ≤ h / 2) (p : ℤ → E) :
    range (roundedPolygonalCurve h ε p) =
      ⋃ k : ℤ, smoothCorner ε (p k) (h⁻¹ • (p k - p (k - 1)))
        (h⁻¹ • (p (k + 1) - p k)) '' Icc (-h / 2) (h / 2) := by
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    let k : ℤ := ⌊t / h + 1 / 2⌋
    have hlow : (k : ℝ) * h - h / 2 ≤ t := by
      have hf := Int.floor_le (t / h + 1 / 2)
      have hhf := (le_div_iff₀ hh).mp (show (k : ℝ) - 1 / 2 ≤ t / h by linarith)
      nlinarith
    have hhigh : t < (k : ℝ) * h + h / 2 := by
      have hf := Int.lt_floor_add_one (t / h + 1 / 2)
      have hhf := (div_lt_iff₀ hh).mp (show t / h < (k : ℝ) + 1 / 2 by linarith)
      nlinarith
    exact mem_iUnion.mpr ⟨k, image_Icc hh hε hεh p k ▸
      mem_image_of_mem (roundedPolygonalCurve h ε p) ⟨hlow, hhigh.le⟩⟩
  · intro hq
    obtain ⟨k, hk⟩ := mem_iUnion.mp hq
    rw [← image_Icc hh hε hεh p k] at hk
    exact image_subset_range _ _ hk

theorem range_eq_iUnion_image_Icc_zmod {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hεh : ε ≤ h / 2) {n : ℕ} (p : ZMod n → E) :
    range (roundedPolygonalCurve h ε (fun k : ℤ => p k)) =
      ⋃ i : ZMod n, smoothCorner ε (p i) (h⁻¹ • (p i - p (i - 1)))
        (h⁻¹ • (p (i + 1) - p i)) '' Icc (-h / 2) (h / 2) := by
  rw [range_eq_iUnion_image_Icc hh hε hεh]
  simp only [Int.cast_sub, Int.cast_one, Int.cast_add]
  exact (ZMod.intCast_surjective (n := n)).iUnion_comp
    (fun i : ZMod n => smoothCorner ε (p i) (h⁻¹ • (p i - p (i - 1)))
      (h⁻¹ • (p (i + 1) - p i)) '' Icc (-h / 2) (h / 2))

private theorem eventually_eq_corner {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hεh : ε < h / 2) (p : ℤ → E) (t : ℝ) :
    let j : ℤ := ⌊t / h + 1 / 2⌋
    roundedPolygonalCurve h ε p =ᶠ[𝓝 t]
      fun u => smoothCorner ε (p j) (h⁻¹ • (p j - p (j - 1)))
        (h⁻¹ • (p (j + 1) - p j)) (u - j * h) := by
  let j : ℤ := ⌊t / h + 1 / 2⌋
  have hlow : (j : ℝ) * h - h / 2 ≤ t := by
    have hf := Int.floor_le (t / h + 1 / 2)
    have hhf := (le_div_iff₀ hh).mp (show (j : ℝ) - 1 / 2 ≤ t / h by linarith)
    nlinarith
  have hhigh : t < (j : ℝ) * h + h / 2 := by
    have hf := Int.lt_floor_add_one (t / h + 1 / 2)
    have hhf := (div_lt_iff₀ hh).mp (show t / h < (j : ℝ) + 1 / 2 by linarith)
    nlinarith
  by_cases ht : (j : ℝ) * h - h / 2 < t
  · filter_upwards [Ioo_mem_nhds ht hhigh] with u hu
    exact eq_corner_of_mem_Ico hh ε p j ⟨hu.1.le, hu.2⟩
  · have hteq : t = (j : ℝ) * h - h / 2 := le_antisymm (le_of_not_gt ht) hlow
    have htleft : (((j - 1 : ℤ) : ℝ)) * h + ε < t := by
      rw [hteq, Int.cast_sub, Int.cast_one]
      nlinarith
    have htright : t < (j : ℝ) * h - ε := by rw [hteq]; linarith
    filter_upwards [Ioo_mem_nhds htleft htright] with u hu
    rw [eq_affine hh hε p (j - 1) ⟨hu.1.le, by
      simpa only [Int.cast_sub, Int.cast_one, sub_add_cancel] using hu.2.le⟩]
    rw [smoothCorner.eq_left hε (by linarith [hu.2])]
    simp only [sub_add_cancel, Int.cast_sub, Int.cast_one, smul_smul]
    rw [show (u - ((j : ℝ) - 1) * h) / h = (u - j * h) * h⁻¹ + 1 by
      field_simp
      ring]
    simp only [add_smul, one_smul, smul_sub]
    abel

theorem contDiff {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (hεh : ε < h / 2)
    (p : ℤ → E) : ContDiff ℝ ∞ (roundedPolygonalCurve h ε p) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let j : ℤ := ⌊t / h + 1 / 2⌋
  have hs : ContDiff ℝ ∞ (fun u : ℝ =>
      smoothCorner ε (p j) (h⁻¹ • (p j - p (j - 1)))
        (h⁻¹ • (p (j + 1) - p j)) (u - j * h)) :=
    (smoothCorner.contDiff ε (p j) (h⁻¹ • (p j - p (j - 1)))
      (h⁻¹ • (p (j + 1) - p j))).comp (contDiff_id.sub contDiff_const)
  exact hs.contDiffAt.congr_of_eventuallyEq (eventually_eq_corner hh hε hεh p t)

theorem deriv_mem_segment {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (hεh : ε < h / 2)
    (p : ℤ → E) (t : ℝ) :
    let j : ℤ := ⌊t / h + 1 / 2⌋
    deriv (roundedPolygonalCurve h ε p) t ∈
      segment ℝ (h⁻¹ • (p j - p (j - 1))) (h⁻¹ • (p (j + 1) - p j)) := by
  let j : ℤ := ⌊t / h + 1 / 2⌋
  rw [(eventually_eq_corner hh hε hεh p t).deriv_eq]
  have hd := (smoothCorner.hasDerivAt ε (p j) (h⁻¹ • (p j - p (j - 1)))
    (h⁻¹ • (p (j + 1) - p j)) (t - j * h)).scomp t
    ((hasDerivAt_id t).sub_const (j * h))
  change deriv (smoothCorner ε (p j) (h⁻¹ • (p j - p (j - 1)))
    (h⁻¹ • (p (j + 1) - p j)) ∘ fun x : ℝ => id x - j * h) t ∈ _
  rw [hd.deriv, one_smul]
  rw [segment_eq_image_lineMap]
  exact ⟨_, Real.smoothMax.deriv_left_mem_Icc ε (t - j * h) 0,
    AffineMap.lineMap_apply_module _ _ _⟩

theorem norm_deriv_sub_le {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (hεh : ε < h / 2)
    (p : ℤ → E) (t : ℝ) (q : E) {r : ℝ} :
    let j : ℤ := ⌊t / h + 1 / 2⌋
    ‖h⁻¹ • (p j - p (j - 1)) - q‖ ≤ r →
    ‖h⁻¹ • (p (j + 1) - p j) - q‖ ≤ r →
    ‖deriv (roundedPolygonalCurve h ε p) t - q‖ ≤ r := by
  intro j hv hw
  rw [← dist_eq_norm]
  apply Metric.mem_closedBall.mp
  exact (convex_closedBall q r).segment_subset
    (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hv)
    (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw)
    (deriv_mem_segment hh hε hεh p t)

theorem norm_sub_vertex_le {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (p : ℤ → E) (t : ℝ) {M : ℝ} :
    let j : ℤ := ⌊t / h + 1 / 2⌋
    ‖h⁻¹ • (p j - p (j - 1))‖ ≤ M →
    ‖h⁻¹ • (p (j + 1) - p j)‖ ≤ M →
    ‖roundedPolygonalCurve h ε p t - p j‖ ≤ (h / 2 + 2 * ε) * M := by
  intro j hv hw
  have hM : 0 ≤ M := (norm_nonneg _).trans hv
  have hlow : (j : ℝ) * h - h / 2 ≤ t := by
    have hf := Int.floor_le (t / h + 1 / 2)
    have hhf := (le_div_iff₀ hh).mp (show (j : ℝ) - 1 / 2 ≤ t / h by linarith)
    nlinarith
  have hhigh : t < (j : ℝ) * h + h / 2 := by
    have hf := Int.lt_floor_add_one (t / h + 1 / 2)
    have hhf := (div_lt_iff₀ hh).mp (show t / h < (j : ℝ) + 1 / 2 by linarith)
    nlinarith
  have habs : |t - j * h| ≤ h / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  let v := h⁻¹ • (p j - p (j - 1))
  let w := h⁻¹ • (p (j + 1) - p j)
  let a := if t - j * h ≤ 0 then p j + (t - j * h) • v else p j + (t - j * h) • w
  have ha : ‖a - p j‖ ≤ h / 2 * M := by
    dsimp only [a]
    split_ifs
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul habs hv (norm_nonneg _) (half_pos hh).le
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul habs hw (norm_nonneg _) (half_pos hh).le
  have hbound := smoothCorner.norm_sub_le hε (p j) v w (t - j * h)
  have hwv : ‖w - v‖ ≤ 2 * M := (norm_sub_le w v).trans (by linarith)
  calc
    ‖roundedPolygonalCurve h ε p t - p j‖ ≤ ‖roundedPolygonalCurve h ε p t - a‖ + ‖a - p j‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε * (2 * M) + h / 2 * M := add_le_add
      (hbound.trans (mul_le_mul_of_nonneg_left hwv hε.le)) ha
    _ = (h / 2 + 2 * ε) * M := by ring

theorem norm_sub_le_of_lipschitz {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    {γ : ℝ → E} {C : ℝ≥0} (hγ : LipschitzWith C γ) (t : ℝ) :
    ‖roundedPolygonalCurve h ε (fun k : ℤ => γ (k * h)) t - γ t‖ ≤
      (h + 2 * ε) * C := by
  let j : ℤ := ⌊t / h + 1 / 2⌋
  have hslopes (k : ℤ) : ‖h⁻¹ • (γ ((k + 1 : ℤ) * h) - γ (k * h))‖ ≤ C := by
    have hb := hγ.dist_le_mul (((k + 1 : ℤ) : ℝ) * h) ((k : ℝ) * h)
    rw [dist_eq_norm, Real.dist_eq, Int.cast_add, Int.cast_one,
      show ((k : ℝ) + 1) * h - k * h = h by ring, abs_of_pos hh] at hb
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    calc
      h⁻¹ * ‖γ ((k + 1 : ℤ) * h) - γ (k * h)‖ ≤ h⁻¹ * ((C : ℝ) * h) :=
        mul_le_mul_of_nonneg_left
          (by simpa only [Int.cast_add, Int.cast_one] using hb) (inv_pos.mpr hh).le
      _ = C := by field_simp
  have hv : ‖h⁻¹ • (γ (j * h) - γ ((j - 1 : ℤ) * h))‖ ≤ C := by
    simpa only [sub_add_cancel] using hslopes (j - 1)
  have hw := hslopes j
  have hnear := norm_sub_vertex_le hh hε (fun k : ℤ => γ (k * h)) t hv hw
  have hlow : (j : ℝ) * h - h / 2 ≤ t := by
    have hf := Int.floor_le (t / h + 1 / 2)
    have hhf := (le_div_iff₀ hh).mp (show (j : ℝ) - 1 / 2 ≤ t / h by linarith)
    nlinarith
  have hhigh : t < (j : ℝ) * h + h / 2 := by
    have hf := Int.lt_floor_add_one (t / h + 1 / 2)
    have hhf := (div_lt_iff₀ hh).mp (show t / h < (j : ℝ) + 1 / 2 by linarith)
    nlinarith
  have hvertex : ‖γ (j * h) - γ t‖ ≤ C * (h / 2) := by
    have hb := hγ.dist_le_mul ((j : ℝ) * h) t
    rw [dist_eq_norm, Real.dist_eq] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith, by linarith⟩) C.coe_nonneg)
  calc
    ‖roundedPolygonalCurve h ε (fun k : ℤ => γ (k * h)) t - γ t‖ ≤
        ‖roundedPolygonalCurve h ε (fun k : ℤ => γ (k * h)) t - γ (j * h)‖ +
          ‖γ (j * h) - γ t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (h / 2 + 2 * ε) * C + C * (h / 2) := add_le_add hnear hvertex
    _ = (h + 2 * ε) * C := by ring

theorem exists_uniform_deriv_approximation {γ v : ℝ → E}
    (hd : ∀ t, HasDerivAt γ (v t) t) (hv : UniformContinuous v)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, ∀ ε ∈ Ioo (0 : ℝ) (h / 2), ∀ t : ℝ,
      ‖deriv (roundedPolygonalCurve h ε (fun k : ℤ => γ (k * h))) t - v t‖ ≤ r := by
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.mp hv r hr
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro h hh ε hε t
  let j : ℤ := ⌊t / h + 1 / 2⌋
  have hlow : (j : ℝ) * h - h / 2 ≤ t := by
    have hf := Int.floor_le (t / h + 1 / 2)
    have hhf := (le_div_iff₀ hh.1).mp (show (j : ℝ) - 1 / 2 ≤ t / h by linarith)
    nlinarith
  have hhigh : t < (j : ℝ) * h + h / 2 := by
    have hf := Int.lt_floor_add_one (t / h + 1 / 2)
    have hhf := (div_lt_iff₀ hh.1).mp (show t / h < (j : ℝ) + 1 / 2 by linarith)
    nlinarith
  have hvar (x : ℝ) (hx : x ∈ Icc (((j : ℝ) - 1) * h) (((j : ℝ) + 1) * h)) :
      ‖v x - v t‖ ≤ r := by
    rw [← dist_eq_norm]
    apply (show dist (v x) (v t) < r from hunif ?_).le
    rw [Real.dist_eq]
    apply abs_lt.mpr
    constructor <;> nlinarith [hx.1, hx.2, hh.2]
  apply norm_deriv_sub_le hh.1 hε.1 hε.2 (fun k : ℤ => γ (k * h)) t (v t)
  · have hb := norm_slope_sub_le_of_hasDerivWithinAt
      (γ := γ) (v := v) (w := v t) (ε := r)
      (show ((j : ℝ) - 1) * h < (j : ℝ) * h by nlinarith [hh.1])
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => hvar x ⟨hx.1, by nlinarith [hx.2, hh.1]⟩)
    simpa only [slope_def_module, Int.cast_sub, Int.cast_one,
      show (j : ℝ) * h - (j - 1) * h = h by ring] using hb
  · have hb := norm_slope_sub_le_of_hasDerivWithinAt
      (γ := γ) (v := v) (w := v t) (ε := r)
      (show (j : ℝ) * h < ((j : ℝ) + 1) * h by nlinarith [hh.1])
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => hvar x ⟨by nlinarith [hx.1, hh.1], hx.2⟩)
    simpa only [slope_def_module, Int.cast_add, Int.cast_one,
      show ((j : ℝ) + 1) * h - j * h = h by ring] using hb

theorem periodic {h : ℝ} (hh : h ≠ 0) (ε : ℝ) {p : ℤ → E} {n : ℤ}
    (hp : Function.Periodic p n) :
    Function.Periodic (roundedPolygonalCurve h ε p) ((n : ℝ) * h) := by
  intro t
  have hshift : (t + (n : ℝ) * h) / h + 1 / 2 = (t / h + 1 / 2) + n := by
    field_simp
    ring
  have hp' : ∀ k : ℤ, p (k + n) = p k := hp
  dsimp only [roundedPolygonalCurve]
  rw [hshift, Int.floor_add_intCast]
  simp only [show ∀ k : ℤ, k + n - 1 = (k - 1) + n by omega,
    show ∀ k : ℤ, k + n + 1 = (k + 1) + n by omega, hp', Int.cast_add]
  congr 1
  ring

end roundedPolygonalCurve
end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/PolygonalRounding.lean ======
