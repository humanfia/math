import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Flow
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.RoundingModel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Tube

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.roundTime, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:34-35, lib 73afa41051ce.
/-- The flow time carrying the corner point with `u - v = s` to the rounded surface. -/
noncomputable def roundTime (ε s : ℝ) : ℝ := (roundedAbs ε s - |s|) / 2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.roundTime_nonneg, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:37-40, lib 73afa41051ce.
theorem roundTime_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ roundTime ε s := by
  have := abs_le_roundedAbs hε s
  unfold roundTime
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.roundTime_le, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:42-45, lib 73afa41051ce.
theorem roundTime_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) : roundTime ε s ≤ ε / 2 := by
  have := roundedAbs_le_abs_add hε s
  unfold roundTime
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.roundTime_eq_zero, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:47-50, lib 73afa41051ce.
theorem roundTime_eq_zero {ε s : ℝ} (hε : 0 < ε) (hs : ε ≤ |s|) : roundTime ε s = 0 := by
  unfold roundTime
  rw [roundedAbs_eq_abs hε hs]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.continuous_roundTime, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:52-53, lib 73afa41051ce.
theorem continuous_roundTime {ε : ℝ} (hε : 0 < ε) : Continuous (roundTime ε) :=
  ((contDiff_roundedAbs hε).continuous.sub continuous_abs).div_const 2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.roundG_shift, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:55-59, lib 73afa41051ce.
theorem roundG_shift (ε a b t : ℝ) :
    roundG ε (a + t) (b + t) = a + b + 2 * t - roundedAbs ε (a - b) := by
  unfold roundG
  rw [show a + t - (b + t) = a - b by ring]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.round_corner_bounds, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:61-68, lib 73afa41051ce.
/-- The real form of the corner condition. -/
theorem round_corner_bounds {a b : ℝ} (h : (a = 0 ∧ 0 ≤ b) ∨ (b = 0 ∧ 0 ≤ a)) :
    a + b = |a - b| ∧ 0 ≤ a ∧ 0 ≤ b ∧ a ≤ |a - b| ∧ b ≤ |a - b| := by
  rcases h with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
  · rw [zero_sub, abs_neg, abs_of_nonneg hb]
    exact ⟨by ring, le_rfl, hb, hb, le_rfl⟩
  · rw [sub_zero, abs_of_nonneg ha]
    exact ⟨by ring, ha, le_rfl, le_rfl, ha⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.roundG_corner, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:70-76, lib 73afa41051ce.
/-- Flowing a corner point for the time `roundTime` lands on the rounded surface. -/
theorem roundG_corner {ε a b : ℝ} (h : (a = 0 ∧ 0 ≤ b) ∨ (b = 0 ∧ 0 ≤ a)) :
    roundG ε (a + roundTime ε (a - b)) (b + roundTime ε (a - b)) = 0 := by
  rw [roundG_shift]
  have := (round_corner_bounds h).1
  unfold roundTime
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.round_corner_of_roundG, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:78-91, lib 73afa41051ce.
/-- Flowing a point of the rounded surface back for the time `roundTime` lands on the
corner. -/
theorem round_corner_of_roundG {ε a b : ℝ} (h : roundG ε a b = 0) :
    (a - roundTime ε (a - b) = 0 ∧ 0 ≤ b - roundTime ε (a - b)) ∨
      (b - roundTime ε (a - b) = 0 ∧ 0 ≤ a - roundTime ε (a - b)) := by
  unfold roundG at h
  unfold roundTime
  rcases le_total b a with hab | hab
  · right
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    constructor <;> linarith
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    constructor <;> linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.round_corner_small, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:93-98, lib 73afa41051ce.
/-- A corner point near the edge has both coordinates small. -/
theorem round_corner_small {ε a b : ℝ} (h : (a = 0 ∧ 0 ≤ b) ∨ (b = 0 ∧ 0 ≤ a))
    (hs : |a - b| < ε) : |a| < ε ∧ |b| < ε := by
  obtain ⟨-, ha, hb, ha', hb'⟩ := round_corner_bounds h
  rw [abs_of_nonneg ha, abs_of_nonneg hb]
  exact ⟨lt_of_le_of_lt ha' hs, lt_of_le_of_lt hb' hs⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.round_small_of_roundG, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:100-110, lib 73afa41051ce.
/-- A point of the rounded surface inside the strip has both coordinates small. -/
theorem round_small_of_roundG {ε a b : ℝ} (hε : 0 < ε) (h : roundG ε a b = 0)
    (hs : |a - b| < ε) : |a| < 3 * ε / 2 ∧ |b| < 3 * ε / 2 := by
  have h0 := roundTime_nonneg hε (a - b)
  have h1 := roundTime_le hε (a - b)
  have hc := round_corner_of_roundG h
  have hb := round_corner_bounds hc
  rw [show a - roundTime ε (a - b) - (b - roundTime ε (a - b)) = a - b by ring] at hb
  obtain ⟨-, ha, hb, ha', hb'⟩ := hb
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  constructor <;> linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.round_locallyCompactSpace, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:114-131, lib 73afa41051ce.
/-- A space with a local homeomorphism to `E` is locally compact. -/
theorem round_locallyCompactSpace {Y : Type*} [TopologicalSpace Y] {q : Y → E}
    (hq : IsLocalHomeomorph q) : LocallyCompactSpace Y := by
  refine ⟨fun x n hn => ?_⟩
  obtain ⟨e, hxe, -⟩ := hq x
  have h1 : e '' (e.source ∩ n) ∈ 𝓝 (e x) :=
    e.image_mem_nhds hxe (inter_mem (e.open_source.mem_nhds hxe) hn)
  obtain ⟨K, hK, hKsub, hKc⟩ := local_compact_nhds h1
  have hKt : K ⊆ e.target := fun k hk => by
    obtain ⟨z, hz, rfl⟩ := hKsub hk
    exact e.map_source hz.1
  refine ⟨e.symm '' K, ?_, ?_, hKc.image_of_continuousOn (e.continuousOn_symm.mono hKt)⟩
  · have := e.symm.image_mem_nhds (e.map_source hxe) hK
    rwa [e.left_inv hxe] at this
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hKsub hk
    rw [e.left_inv hz.1]
    exact hz.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TubeFunctions.round_continuousOn, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:133-154, lib 73afa41051ce.
/-- Tube functions are continuous on their domain. -/
theorem TubeFunctions.round_continuousOn {Y : Type*} [TopologicalSpace Y] {q : Y → E}
    {W : Set Y} {u v : Y → ℝ} (h : TubeFunctions q W u v) :
    ContinuousOn u W ∧ ContinuousOn v W := by
  have key : ∀ f : Y → ℝ, (∀ y ∈ W, ∃ e : OpenPartialHomeomorph Y E, y ∈ e.source ∧
      ContDiffOn ℝ ∞ (f ∘ e.symm) e.target) → ContinuousOn f W := by
    intro f hf y hy
    obtain ⟨e, hye, hfe⟩ := hf y hy
    have h1 : ContinuousAt ((f ∘ e.symm) ∘ e) y :=
      ContinuousAt.comp (hfe.continuousOn.continuousAt
        (e.open_target.mem_nhds (e.map_source hye))) (e.continuousAt hye)
    have h2 : (f ∘ e.symm) ∘ e =ᶠ[𝓝 y] f := by
      filter_upwards [e.open_source.mem_nhds hye] with z hz
      simp [e.left_inv hz]
    exact (h1.congr h2).continuousWithinAt
  constructor
  · refine key u fun y hy => ?_
    obtain ⟨e, hye, -, -, hu, -, -⟩ := h.2 y hy
    exact ⟨e, hye, hu⟩
  · refine key v fun y hy => ?_
    obtain ⟨e, hye, -, -, -, hv, -⟩ := h.2 y hy
    exact ⟨e, hye, hv⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.round_exists_zone, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:156-178, lib 73afa41051ce.
/-- Near the compact zero set, small values of `u` and `v` only occur close to it. -/
theorem round_exists_zone {Y : Type*} [TopologicalSpace Y] {W Γ V₀ V₁ : Set Y}
    {u v : Y → ℝ} (huc : ContinuousOn u W) (hvc : ContinuousOn v W)
    (hzero : ∀ x ∈ W, u x = 0 → v x = 0 → x ∈ Γ) (hc : IsCompact (closure V₀))
    (hcW : closure V₀ ⊆ W) (hV₁ : IsOpen V₁) (hΓV₁ : Γ ⊆ V₁) :
    ∃ δ > 0, ∀ x ∈ V₀, |u x| < δ → |v x| < δ → x ∈ V₁ := by
  have hK : IsCompact (closure V₀ \ V₁) := hc.diff hV₁
  have hf : ContinuousOn (fun x => |u x| + |v x|) (closure V₀ \ V₁) :=
    (huc.mono (sdiff_subset.trans hcW)).abs.add (hvc.mono (sdiff_subset.trans hcW)).abs
  have hpos : ∀ x ∈ closure V₀ \ V₁, 0 < |u x| + |v x| := by
    intro x hx
    by_contra hle'
    have hle := not_lt.mp hle'
    have hu' := abs_nonneg (u x)
    have hv' := abs_nonneg (v x)
    have hu0 : u x = 0 := abs_eq_zero.mp (by linarith)
    have hv0 : v x = 0 := abs_eq_zero.mp (by linarith)
    exact hx.2 (hΓV₁ (hzero x (hcW hx.1) hu0 hv0))
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_forall_le' hf hpos
  refine ⟨δ / 2, half_pos hδ, fun x hx hux hvx => ?_⟩
  by_contra hx1
  have h1 := hδK x ⟨subset_closure hx, hx1⟩
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.round_exists_tube, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:180-203, lib 73afa41051ce.
/-- Short flow lines from a compact set stay in a given neighbourhood of it. -/
theorem round_exists_tube {Y : Type*} [TopologicalSpace Y] {W₁ K V : Set Y} {T : ℝ}
    {Φ : Y → ℝ → Y} (hW₁ : IsOpen W₁) (hT : 0 < T)
    (hΦc : ContinuousOn (fun p : Y × ℝ => Φ p.1 p.2) (W₁ ×ˢ Icc (-T) T))
    (hΦ0 : ∀ y ∈ W₁, Φ y 0 = y) (hK : IsCompact K) (hKW₁ : K ⊆ W₁) (hV : IsOpen V)
    (hKV : K ⊆ V) :
    ∃ δ > 0, ∀ x ∈ K, ∀ t : ℝ, |t| ≤ δ → Φ x t ∈ V := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K, Φ y t ∈ V := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    have hmem : W₁ ×ˢ Icc (-T) T ∈ 𝓝 (y, (0 : ℝ)) :=
      prod_mem_nhds (hW₁.mem_nhds (hKW₁ hy)) (Icc_mem_nhds (by linarith) hT)
    have hca : ContinuousAt (fun p : Y × ℝ => Φ p.1 p.2) (y, 0) := hΦc.continuousAt hmem
    have hcs : ContinuousAt ((fun p : Y × ℝ => Φ p.1 p.2) ∘ Prod.swap) ((0 : ℝ), y) :=
      ContinuousAt.comp (f := Prod.swap) hca continuous_swap.continuousAt
    have hV' : V ∈ 𝓝 (((fun p : Y × ℝ => Φ p.1 p.2) ∘ Prod.swap) ((0 : ℝ), y)) := by
      show V ∈ 𝓝 (Φ y 0)
      rw [hΦ0 y (hKW₁ hy)]
      exact hV.mem_nhds (hKV hy)
    exact hcs.preimage_mem_nhds hV'
  obtain ⟨ρ, hρ, hρV⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ρ / 2, half_pos hρ, fun x hx t ht => hρV ?_ x hx⟩
  rw [Real.dist_eq, sub_zero]
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.round_exists_smooth_chart, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:209-248, lib 73afa41051ce.
/- Adapted from this tree, o273 session x0477, `exists_smooth_chart_of_contDiffOn` in
   Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/NormalCrossingChart.lean. -/
/-- Inverse function theorem chart of a map smooth on an open set, with source inside that set,
the map itself as forward map and smooth inverse on the whole target. -/
theorem round_exists_smooth_chart {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : X → Z} {W : Set X}
    (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) {a : X} (ha : a ∈ W) {A : X ≃L[ℝ] Z}
    (hA : HasFDerivAt F (A : X →L[ℝ] Z) a) :
    ∃ e : OpenPartialHomeomorph X Z, a ∈ e.source ∧ e.source ⊆ W ∧ (∀ p, e p = F p) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hFa : ContDiffAt ℝ ∞ F a := hF.contDiffAt (hW.mem_nhds ha)
  let e₀ := hFa.toOpenPartialHomeomorph F hA (by simp)
  have ha₀ : a ∈ e₀.source := hFa.mem_toOpenPartialHomeomorph_source hA (by simp)
  -- points of `W` where the derivative is invertible
  let O := {p | p ∈ W ∧ (fderiv ℝ F p).IsInvertible}
  have hO : IsOpen O := by
    have hc : ContinuousOn (fderiv ℝ F) W := hF.continuousOn_fderiv_of_isOpen hW (by simp)
    have := hc.isOpen_inter_preimage hW
      (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := X) (F := Z))
    convert this using 1
    ext p
    exact Iff.rfl
  have haO : a ∈ O := ⟨ha, A, hA.fderiv.symm⟩
  let e := e₀.restrOpen O hO
  have he : ∀ p, e p = F p := fun p => rfl
  refine ⟨e, ⟨ha₀, haO⟩, fun p hp => hp.2.1, he, ?_, ?_⟩
  · intro p hp
    exact ((hF p hp.2.1).contDiffAt (hW.mem_nhds hp.2.1)).contDiffWithinAt.congr
      (fun q _ => he q) (he p)
  · intro y hy
    have hp : e.symm y ∈ e.source := e.map_target hy
    obtain ⟨L, hL⟩ := hp.2.2
    have hFd : HasFDerivAt F (fderiv ℝ F (e.symm y)) (e.symm y) :=
      ((hF _ hp.2.1).differentiableWithinAt (by simp)).differentiableAt
        (hW.mem_nhds hp.2.1) |>.hasFDerivAt
    have hed : HasFDerivAt e (L : X →L[ℝ] Z) (e.symm y) := by
      rw [hL]
      exact hFd.congr_of_eventuallyEq (Eventually.of_forall fun q => he q)
    have hec : ContDiffAt ℝ ∞ e (e.symm y) :=
      ((hF _ hp.2.1).contDiffAt (hW.mem_nhds hp.2.1)).congr_of_eventuallyEq
        (Eventually.of_forall fun q => he q)
    exact (e.contDiffAt_symm hy hed hec).contDiffWithinAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.round_exists_equiv, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:250-288, lib 73afa41051ce.
/-- A nonzero functional on `E` is the last coordinate of a linear isomorphism `E ≃ ℂ × ℝ`. -/
theorem round_exists_equiv (L : E →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ (M : E →L[ℝ] ℂ) (A : E ≃L[ℝ] ℂ × ℝ), (A : E →L[ℝ] ℂ × ℝ) = M.prod L := by
  obtain ⟨w, hw⟩ : ∃ w, L w = 1 := by
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, L w₀ ≠ 0 := by
      by_contra hcon
      exact hL (ContinuousLinearMap.ext fun y => not_not.mp fun hy => hcon ⟨y, hy⟩)
    exact ⟨(L w₀)⁻¹ • w₀, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]⟩
  set Ll : E →ₗ[ℝ] ℝ := (L : E →ₗ[ℝ] ℝ) with hLl
  set K : Submodule ℝ E := LinearMap.ker Ll with hK_def
  have hK : Module.finrank ℝ K = 2 := by
    have hr : LinearMap.range Ll = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro c
      exact ⟨c • w, by simp [Ll, hw]⟩
    have := LinearMap.finrank_range_add_finrank_ker Ll
    rw [← hK_def, hr, finrank_top, finrank_euclideanSpace_fin, Module.finrank_self] at this
    omega
  let iso : K ≃ₗ[ℝ] ℂ :=
    LinearEquiv.ofFinrankEq K ℂ (by rw [hK, Complex.finrank_real_complex])
  let P : E →ₗ[ℝ] K := LinearMap.codRestrict K (LinearMap.id - Ll.smulRight w) (by
    intro y
    simp [K, Ll, hw])
  let M : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (iso.toLinearMap ∘ₗ P)
  have hMinj : Function.Injective (M.prod L) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hLy : L y = 0 := congrArg Prod.snd hy
    have hMy : M y = 0 := congrArg Prod.fst hy
    have hPy : P y = 0 := by
      have h1 : iso (P y) = 0 := hMy
      exact (LinearEquiv.map_eq_zero_iff iso).mp h1
    have h2 : (P y : E) = y - L y • w := rfl
    rw [hLy, zero_smul, sub_zero, hPy] at h2
    exact h2.symm
  have hd : Module.finrank ℝ E = Module.finrank ℝ (ℂ × ℝ) := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  exact ⟨M, ((M.prod L).toLinearMap.linearEquivOfInjective hMinj hd).toContinuousLinearEquiv,
    rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TubeFunctions.round_exists_chart, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:290-372, lib 73afa41051ce.
/-- Smooth charts of the level sets of `roundG ε u v`: its differential never vanishes, since
`du` and `dv` are independent and the coefficients of `du` and `dv` sum to `2`. -/
theorem TubeFunctions.round_exists_chart {Y : Type*} [TopologicalSpace Y] {q : Y → E}
    {W : Set Y} {u v : Y → ℝ} (h : TubeFunctions q W u v) {ε : ℝ} (hε : 0 < ε)
    {Wa : Set Y} (hWa : IsOpen Wa) (hWaW : Wa ⊆ W) {x : Y} (hx : x ∈ Wa) :
    ∃ (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen O ∧ x ∈ O ∧ O ⊆ Wa ∧ InjOn q O ∧ q '' O = φ.source ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ y ∈ O, (φ (q y)).2 = roundG ε (u y) (v y) := by
  obtain ⟨e, hxe, -, heq, hu, hv, hli⟩ := h.2 x (hWaW hx)
  set U : E → ℝ := u ∘ e.symm with hU_def
  set V : E → ℝ := v ∘ e.symm with hV_def
  set S : Set E := e.target ∩ e.symm ⁻¹' Wa with hS_def
  have hS : IsOpen S := e.isOpen_inter_preimage_symm hWa
  have hξ₀t : q x ∈ e.target := by rw [← heq x hxe]; exact e.map_source hxe
  have hξ₀S : q x ∈ S := ⟨hξ₀t, by
    show e.symm (q x) ∈ Wa
    rw [← heq x hxe, e.left_inv hxe]
    exact hx⟩
  have hSt : S ⊆ e.target := inter_subset_left
  -- the rounded function in the chart
  set g : E → ℝ := fun ξ => roundG ε (U ξ) (V ξ) with hg_def
  have hgc : ContDiffOn ℝ ∞ g e.target := by
    have : g = fun ξ => U ξ + V ξ - roundedAbs ε (U ξ - V ξ) := rfl
    rw [this]
    exact (hu.add hv).sub ((contDiff_roundedAbs hε).comp_contDiffOn (hu.sub hv))
  -- its differential at `q x`
  have hdU : HasFDerivAt U (fderiv ℝ U (q x)) (q x) :=
    ((hu.contDiffAt (e.open_target.mem_nhds hξ₀t)).differentiableAt (by simp)).hasFDerivAt
  have hdV : HasFDerivAt V (fderiv ℝ V (q x)) (q x) :=
    ((hv.contDiffAt (e.open_target.mem_nhds hξ₀t)).differentiableAt (by simp)).hasFDerivAt
  set r' : ℝ := deriv (roundedAbs ε) (U (q x) - V (q x)) with hr'_def
  have hr : HasDerivAt (roundedAbs ε) r' (U (q x) - V (q x)) :=
    ((contDiff_roundedAbs hε).differentiable (by simp) _).hasDerivAt
  set dg : E →L[ℝ] ℝ := fderiv ℝ U (q x) + fderiv ℝ V (q x) -
    r' • (fderiv ℝ U (q x) - fderiv ℝ V (q x)) with hdg_def
  have hcomp : HasFDerivAt (fun ξ => roundedAbs ε (U ξ - V ξ))
      (r' • (fderiv ℝ U (q x) - fderiv ℝ V (q x))) (q x) :=
    hr.comp_hasFDerivAt (f := fun ξ => U ξ - V ξ) (q x) (hdU.sub hdV)
  have hdg : HasFDerivAt g dg (q x) := by
    show HasFDerivAt (fun ξ => U ξ + V ξ - roundedAbs ε (U ξ - V ξ)) dg (q x)
    exact (hdU.add hdV).sub hcomp
  have hdg0 : dg ≠ 0 := by
    intro h0
    have h1 : (1 - r') • fderiv ℝ U (q x) + (1 + r') • fderiv ℝ V (q x) = 0 := by
      rw [← h0, hdg_def]
      module
    have h2 := LinearIndependent.pair_iff.1 (hli (q x) hξ₀t) _ _ h1
    linarith [h2.1, h2.2]
  obtain ⟨M, A, hA⟩ := round_exists_equiv dg hdg0
  set Fm : E → ℂ × ℝ := fun ξ => (M ξ, g ξ) with hFm_def
  have hFc : ContDiffOn ℝ ∞ Fm S := M.contDiff.contDiffOn.prodMk (hgc.mono hSt)
  have hFd : HasFDerivAt Fm (A : E →L[ℝ] ℂ × ℝ) (q x) := by
    rw [hA]
    exact M.hasFDerivAt.prodMk hdg
  obtain ⟨φ, hξφ, hφS, hφF, hφs, hφs'⟩ := round_exists_smooth_chart hS hFc hξ₀S hFd
  refine ⟨e.source ∩ e ⁻¹' φ.source, φ, e.isOpen_inter_preimage φ.open_source, ⟨hxe, ?_⟩,
    ?_, ?_, ?_, hφs, hφs', ?_⟩
  · show e x ∈ φ.source
    rw [heq x hxe]
    exact hξφ
  · rintro y ⟨hye, hyφ⟩
    have h1 : e.symm (e y) ∈ Wa := (hφS hyφ).2
    rwa [e.left_inv hye] at h1
  · intro y₁ hy₁ y₂ hy₂ hq12
    apply e.injOn hy₁.1 hy₂.1
    rw [heq _ hy₁.1, heq _ hy₂.1, hq12]
  · ext ξ
    constructor
    · rintro ⟨y, ⟨hye, hyφ⟩, rfl⟩
      rw [← heq y hye]
      exact hyφ
    · intro hξ
      have hξt := hSt (hφS hξ)
      refine ⟨e.symm ξ, ⟨e.map_target hξt, ?_⟩, ?_⟩
      · show e (e.symm ξ) ∈ φ.source
        rw [e.right_inv hξt]
        exact hξ
      · rw [← heq _ (e.map_target hξt), e.right_inv hξt]
  · rintro y ⟨hye, -⟩
    rw [hφF]
    show roundG ε (u (e.symm (q y))) (v (e.symm (q y))) = _
    rw [← heq y hye, e.left_inv hye]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TubeFunctions.exists_rounding, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Rounding.lean:376-563, lib 73afa41051ce.
theorem TubeFunctions.exists_rounding {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E}
    (hq : IsLocalHomeomorph q) {W : Set Y} {u v : Y → ℝ} (h : TubeFunctions q W u v)
    {Γ : Set Y} (hΓ : IsCompact Γ) (hΓW : Γ ⊆ W) (hΓuv : ∀ x ∈ Γ, u x = 0 ∧ v x = 0)
    (hzero : ∀ x ∈ W, u x = 0 → v x = 0 → x ∈ Γ)
    {N : Set Y} (hN : IsOpen N) (hΓN : Γ ⊆ N) :
    ∃ (ε : ℝ) (F Wa : Set Y) (R : Y → Y),
      0 < ε ∧ IsCompact F ∧ IsOpen Wa ∧ Γ ⊆ interior F ∧ F ⊆ Wa ∧ Wa ⊆ W ∩ N ∧
      (∀ y ∈ Wa, y ∉ interior F → R y = y) ∧
      ContinuousOn R (corner u v ∩ Wa) ∧
      InjOn R (corner u v ∩ Wa) ∧
      (∀ y ∈ corner u v ∩ F, R y ∈ F) ∧
      (∀ y ∈ corner u v ∩ Wa, roundG ε (u (R y)) (v (R y)) = 0) ∧
      (∀ x ∈ Wa, roundG ε (u x) (v x) = 0 → ∃ y ∈ corner u v ∩ Wa, R y = x) ∧
      (∀ y ∈ corner u v ∩ Wa, R y ≠ y →
        y ∈ interior F ∧ R y ∈ interior F ∧ 0 < u (R y) ∧ 0 < v (R y)) ∧
      (∀ x ∈ Wa, roundG ε (u x) (v x) = 0 →
        ∃ (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
          IsOpen O ∧ x ∈ O ∧ O ⊆ Wa ∧ InjOn q O ∧ q '' O = φ.source ∧
          ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
          ∀ y ∈ O, ((φ (q y)).2 = 0 ↔ roundG ε (u y) (v y) = 0)) := by
  classical
  have : LocallyCompactSpace Y := round_locallyCompactSpace hq
  obtain ⟨huc, hvc⟩ := h.round_continuousOn
  -- the unit flow near `Γ`
  obtain ⟨W₁, W₂, T, Φ, hW₁, hW₂, hΓW₂, hW₂W₁, hW₁W, hT, hΦc, hΦ0, hΦuv, hΦinv, hΦW₁⟩ :=
    h.exists_flow hq hΓ hΓW
  -- two nested neighbourhoods of `Γ` with compact closures
  obtain ⟨V₀, hV₀, hΓV₀, hV₀cl, hV₀c⟩ :=
    exists_open_between_and_isCompact_closure hΓ (hW₂.inter hN) (subset_inter hΓW₂ hΓN)
  obtain ⟨V₁, hV₁, hΓV₁, hV₁cl, hV₁c⟩ := exists_open_between_and_isCompact_closure hΓ hV₀ hΓV₀
  have hV₀W₂ : V₀ ⊆ W₂ := fun y hy => (hV₀cl (subset_closure hy)).1
  have hV₀N : V₀ ⊆ N := fun y hy => (hV₀cl (subset_closure hy)).2
  have hV₀W₁ : V₀ ⊆ W₁ := hV₀W₂.trans hW₂W₁
  have hV₀W : V₀ ⊆ W := hV₀W₁.trans hW₁W
  have hclW : closure V₀ ⊆ W := fun y hy => hW₁W (hW₂W₁ (hV₀cl hy).1)
  have hV₁int : V₁ ⊆ interior (closure V₁) := interior_maximal subset_closure hV₁
  -- small values of `u, v` in `V₀` only occur in `V₁`
  obtain ⟨δ, hδ, hZ⟩ := round_exists_zone huc hvc hzero hV₀c hclW hV₁ hΓV₁
  -- short flow lines from `closure V₁` stay in `V₀`
  obtain ⟨δ', hδ', hTube⟩ :=
    round_exists_tube hW₁ hT hΦc hΦ0 hV₁c (hV₁cl.trans hV₀W₁) hV₀ hV₁cl
  set ε : ℝ := min (δ / 2) (min T δ') with hε_def
  have hε : 0 < ε := lt_min (half_pos hδ) (lt_min hT hδ')
  have hεδ : ε ≤ δ / 2 := min_le_left _ _
  have hεT : ε ≤ T := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ' : ε ≤ δ' := (min_le_right _ _).trans (min_le_right _ _)
  -- the flow times
  set τ : Y → ℝ := fun y => roundTime ε (u y - v y) with hτ_def
  have hτ0 : ∀ y, 0 ≤ τ y := fun y => roundTime_nonneg hε _
  have hτle : ∀ y, τ y ≤ ε / 2 := fun y => roundTime_le hε _
  have hτI : ∀ y, τ y ∈ Icc (-T) T := fun y =>
    ⟨by linarith [hτ0 y], by linarith [hτle y]⟩
  have hτI' : ∀ y, -τ y ∈ Icc (-T) T := fun y =>
    ⟨by linarith [hτle y], by linarith [hτ0 y]⟩
  have hτδ' : ∀ y, |τ y| ≤ δ' := fun y => by
    rw [abs_of_nonneg (hτ0 y)]
    linarith [hτle y]
  -- corner points near the edge lie in `V₁`
  have hcornerV₁ : ∀ y ∈ corner u v ∩ V₀, |u y - v y| < ε → y ∈ V₁ := by
    intro y hy hs
    obtain ⟨h1, h2⟩ := round_corner_small hy.1 hs
    exact hZ y hy.2 (by linarith) (by linarith)
  have hτzero : ∀ y ∈ corner u v ∩ V₀, y ∉ V₁ → τ y = 0 := by
    intro y hy hy1
    apply roundTime_eq_zero hε
    by_contra hlt
    exact hy1 (hcornerV₁ y hy (not_le.mp hlt))
  -- the map
  set R : Y → Y := fun y => if y ∈ V₁ then Φ y (τ y) else y with hR_def
  have hRc : ∀ y ∈ corner u v ∩ V₀, R y = Φ y (τ y) := by
    intro y hy
    by_cases hy1 : y ∈ V₁
    · simp only [R, ite_eq_left hy1]
    · simp only [R, ite_eq_right hy1]
      rw [hτzero y hy hy1, hΦ0 y (hV₀W₁ hy.2)]
  have hRuv : ∀ y ∈ corner u v ∩ V₀, u (R y) = u y + τ y ∧ v (R y) = v y + τ y := by
    intro y hy
    rw [hRc y hy]
    exact ⟨(hΦuv y (hV₀W₁ hy.2) (τ y) (hτI y)).2.1, (hΦuv y (hV₀W₁ hy.2) (τ y) (hτI y)).2.2⟩
  have hmoved : ∀ y ∈ corner u v ∩ V₀, R y ≠ y →
      y ∈ interior (closure V₁) ∧ R y ∈ interior (closure V₁) ∧ 0 < u (R y) ∧
        0 < v (R y) := by
    intro y hy hRy
    have hy1 : y ∈ V₁ := by
      by_contra hy1
      exact hRy (by simp only [R, ite_eq_right hy1])
    have hτpos : 0 < τ y := by
      rcases (hτ0 y).lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        apply hRy
        rw [hRc y hy, ← h1, hΦ0 y (hV₀W₁ hy.2)]
    have hs : |u y - v y| < ε := by
      by_contra hle
      have h1 : τ y = 0 := roundTime_eq_zero hε (not_lt.mp hle)
      linarith
    obtain ⟨hu1, hv1⟩ := round_corner_small hy.1 hs
    obtain ⟨-, hu0, hv0, -, -⟩ := round_corner_bounds hy.1
    have hu1' := (abs_lt.mp hu1).2
    have hv1' := (abs_lt.mp hv1).2
    have hRV₀ : R y ∈ V₀ := by
      rw [hRc y hy]
      exact hTube y (subset_closure hy1) (τ y) (hτδ' y)
    obtain ⟨hRu, hRv⟩ := hRuv y hy
    have hτle' := hτle y
    have hRV₁ : R y ∈ V₁ := by
      apply hZ (R y) hRV₀
      · rw [hRu, abs_of_nonneg (by linarith)]
        linarith
      · rw [hRv, abs_of_nonneg (by linarith)]
        linarith
    refine ⟨hV₁int hy1, hV₁int hRV₁, ?_, ?_⟩
    · rw [hRu]
      linarith
    · rw [hRv]
      linarith
  refine ⟨ε, closure V₁, V₀, R, hε, hV₁c, hV₀, hΓV₁.trans hV₁int, hV₁cl,
    fun y hy => ⟨hV₀W hy, hV₀N hy⟩, ?_, ?_, ?_, ?_, ?_, ?_, hmoved, ?_⟩
  · -- `R` is the identity off `interior F`
    intro y _ hy
    have hy1 : y ∉ V₁ := fun hy1 => hy (hV₁int hy1)
    simp only [R, ite_eq_right hy1]
  · -- continuity
    have hτc : ContinuousOn τ V₀ :=
      (continuous_roundTime hε).comp_continuousOn ((huc.mono hV₀W).sub (hvc.mono hV₀W))
    have h1 : ContinuousOn (fun y => (y, τ y)) V₀ := continuousOn_id.prodMk hτc
    have h2 : ContinuousOn (fun y => Φ y (τ y)) V₀ :=
      hΦc.comp h1 (fun y hy => ⟨hV₀W₁ hy, hτI y⟩)
    exact (h2.mono inter_subset_right).congr fun y hy => hRc y hy
  · -- injectivity
    intro y₁ hy₁ y₂ hy₂ heq
    have hs : u y₁ - v y₁ = u y₂ - v y₂ := by
      have h1 := hRuv y₁ hy₁
      have h2 := hRuv y₂ hy₂
      have h3 : u (R y₁) - v (R y₁) = u (R y₂) - v (R y₂) := by rw [heq]
      rw [h1.1, h1.2, h2.1, h2.2] at h3
      linarith
    have hτ : τ y₁ = τ y₂ := by simp only [τ, hs]
    have e1 : Φ (R y₁) (-τ y₁) = y₁ := by
      rw [hRc y₁ hy₁]
      exact hΦinv y₁ (hV₀W₁ hy₁.2) (τ y₁) (hτI y₁) (hΦW₁ y₁ (hV₀W₂ hy₁.2) (τ y₁) (hτI y₁))
    have e2 : Φ (R y₂) (-τ y₂) = y₂ := by
      rw [hRc y₂ hy₂]
      exact hΦinv y₂ (hV₀W₁ hy₂.2) (τ y₂) (hτI y₂) (hΦW₁ y₂ (hV₀W₂ hy₂.2) (τ y₂) (hτI y₂))
    rw [← e1, ← e2, heq, hτ]
  · -- `R` maps `corner ∩ F` into `F`
    intro y hy
    by_cases hRy : R y = y
    · rw [hRy]
      exact hy.2
    · exact interior_subset (hmoved y ⟨hy.1, hV₁cl hy.2⟩ hRy).2.1
  · -- the image lies on the rounded surface
    intro y hy
    rw [(hRuv y hy).1, (hRuv y hy).2]
    exact roundG_corner hy.1
  · -- every point of the rounded surface is reached
    intro x hx hg
    have hxW₁ : x ∈ W₁ := hV₀W₁ hx
    have hΦx := hΦuv x hxW₁ (-τ x) (hτI' x)
    have hyc : Φ x (-τ x) ∈ corner u v := by
      have hc := round_corner_of_roundG hg
      show (u (Φ x (-τ x)) = 0 ∧ 0 ≤ v (Φ x (-τ x))) ∨
        (v (Φ x (-τ x)) = 0 ∧ 0 ≤ u (Φ x (-τ x)))
      rw [hΦx.2.1, hΦx.2.2]
      simpa only [← sub_eq_add_neg] using hc
    have hyV₀ : Φ x (-τ x) ∈ V₀ := by
      by_cases ht : τ x = 0
      · rw [ht, neg_zero, hΦ0 x hxW₁]
        exact hx
      · have hs : |u x - v x| < ε := by
          by_contra hle
          exact ht (roundTime_eq_zero hε (not_lt.mp hle))
        obtain ⟨h1, h2⟩ := round_small_of_roundG hε hg hs
        have hxV₁ : x ∈ V₁ := hZ x hx (by linarith) (by linarith)
        exact hTube x (subset_closure hxV₁) (-τ x) (by rw [abs_neg]; exact hτδ' x)
    have hsy : u (Φ x (-τ x)) - v (Φ x (-τ x)) = u x - v x := by
      rw [hΦx.2.1, hΦx.2.2]
      ring
    have hτy : τ (Φ x (-τ x)) = τ x := by simp only [τ, hsy]
    refine ⟨Φ x (-τ x), ⟨hyc, hyV₀⟩, ?_⟩
    rw [hRc _ ⟨hyc, hyV₀⟩, hτy]
    have := hΦinv x hxW₁ (-τ x) (hτI' x) (hΦW₁ x (hV₀W₂ hx) (-τ x) (hτI' x))
    rwa [neg_neg] at this
  · -- smooth charts of the rounded surface
    intro x hx _
    obtain ⟨O, φ, hO, hxO, hOW, hinj, himg, hs, hs', hφ⟩ :=
      h.round_exists_chart hε hV₀ hV₀W hx
    exact ⟨O, φ, hO, hxO, hOW, hinj, himg, hs, hs', fun y hy => by rw [hφ y hy]⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
