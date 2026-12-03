import ChallengeDeps
import Submission.Lib.IHarmTransform

/-!
# Basic operations and normalization for infinity-harmonic functions

The challenge definition is expressed as two directional viscosity subsolutions. Affine
range transformations, domain translations and dilations preserve it. Pairwise oscillation
bounds give normalized functions; the zero oscillation case is locally constant. The final
lemma reduces the complete interior estimate to the estimate for the normalized family.

Adapted from: here:root
Written from the supplied proof, reference NOTES H4 and H6.
-/

open Filter
open scoped Topology

namespace Submission.Lib.IHarmBasic
open Submission.Seed.IHarm Submission.Lib.IHarmTransform

lemma infinityHarmonic_iff_dirSubsolution {d : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsInfinityHarmonic U u ↔ ContinuousOn u U ∧
      IsDirSubsolution (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm U u ∧
      IsDirSubsolution (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm U
        (fun y => -u y) := by
  let ξ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
  have hdir : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      IsDirSubsolution (fun L => ξ (-L)) U g ↔ IsDirSubsolution ξ U g := by
    intro g
    have h := dirSubsolution_smul_direction_iff (ξ := ξ) (U := U) (g := g)
      (fun _ => (-1 : ℝ)) (fun _ => by norm_num)
    simpa [ξ] using h
  constructor
  · intro hu
    refine ⟨hu.1, ?_, ?_⟩
    · intro z hz φ hφ htouch hupper
      exact (hu.2 z hz φ hφ htouch).1 hupper
    · apply (hdir (fun y => -u y)).mp
      apply dirSubsolution_neg_iff.mpr
      intro z hz φ hφ htouch hlower
      exact (hu.2 z hz φ hφ htouch).2 hlower
  · rintro ⟨hc, hsub, hneg⟩
    refine ⟨hc, ?_⟩
    intro z hz φ hφ htouch
    constructor
    · intro hupper
      exact hsub z hz φ hφ htouch hupper
    · intro hlower
      have h := dirSubsolution_neg_iff.mp ((hdir (fun y => -u y)).mpr hneg)
      exact h z hz φ hφ htouch hlower


lemma infinityHarmonic_neg {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsInfinityHarmonic U u) :
    IsInfinityHarmonic U (fun y => -u y) := by
  rcases (infinityHarmonic_iff_dirSubsolution U u).mp hu with ⟨hc, hsub, hneg⟩
  apply (infinityHarmonic_iff_dirSubsolution U _).mpr
  exact ⟨hc.neg, hneg, by simpa only [neg_neg] using hsub⟩

lemma infinityHarmonic_pos_smul_add {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsInfinityHarmonic U u) {c : ℝ}
    (hc : 0 < c) (b : ℝ) : IsInfinityHarmonic U (fun y => c * u y + b) := by
  let ξ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
  rcases (infinityHarmonic_iff_dirSubsolution U u).mp hu with ⟨hcont, hsub, hneg⟩
  have hscale : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, IsDirSubsolution ξ U g →
      IsDirSubsolution ξ U (fun y => c * g y) := by
    intro g hg
    apply (dirSubsolution_smul_direction_iff (fun _ => c⁻¹)
      (fun _ => inv_ne_zero hc.ne')).mp
    simpa [ξ, smul_eq_mul] using dirSubsolution_pos_smul hg hc
  have hadd : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (b : ℝ), IsDirSubsolution ξ U g →
      IsDirSubsolution ξ U (fun y => g y + b) := by
    intro g b hg
    simpa using dirSubsolution_add_affine hg 0 b
  apply (infinityHarmonic_iff_dirSubsolution U _).mpr
  refine ⟨(hcont.const_smul c).add_const b, hadd _ b (hscale u hsub), ?_⟩
  have h := hadd _ (-b) (hscale (fun y => -u y) hneg)
  simpa only [mul_neg, neg_add, sub_eq_add_neg] using h

lemma infinityHarmonic_translation {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsInfinityHarmonic U u)
    (b : EuclideanSpace ℝ (Fin d)) :
    IsInfinityHarmonic ((fun y => y + b) ⁻¹' U) (fun y => u (y + b)) := by
  let ξ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
  rcases (infinityHarmonic_iff_dirSubsolution U u).mp hu with ⟨hcont, hsub, hneg⟩
  have ht : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, IsDirSubsolution ξ U g →
      IsDirSubsolution ξ ((fun y => y + b) ⁻¹' U) (fun y => g (y + b)) := by
    intro g hg
    simpa using dirSubsolution_affine_pullback hg
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) b
  apply (infinityHarmonic_iff_dirSubsolution _ _).mpr
  refine ⟨?_, ht u hsub, ht (fun y => -u y) hneg⟩
  exact hcont.comp (continuous_id.add continuous_const).continuousOn (fun _ hx => hx)


lemma infinityHarmonic_const {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    IsInfinityHarmonic U (fun _ => c) := by
  refine ⟨continuous_const.continuousOn, ?_⟩
  intro z hz φ hφ htouch
  constructor
  · intro hupper
    apply Submission.Lib.IHarmCalculus.fderiv2_nonneg_of_localMin hφ
    change ∀ᶠ y in 𝓝 z, φ z ≤ φ y
    simpa only [htouch] using hupper
  · intro hlower
    apply Submission.Lib.IHarmCalculus.fderiv2_nonpos_of_localMax hφ
    change ∀ᶠ y in 𝓝 z, φ y ≤ φ z
    simpa only [htouch] using hlower

lemma infinityHarmonic_smul_add {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsInfinityHarmonic U u) (c b : ℝ) :
    IsInfinityHarmonic U (fun y => c * u y + b) := by
  rcases lt_trichotomy 0 c with hc | hc | hc
  · exact infinityHarmonic_pos_smul_add hu hc b
  · simpa only [← hc, zero_mul, zero_add] using infinityHarmonic_const U b
  · have h := infinityHarmonic_pos_smul_add (infinityHarmonic_neg hu) (neg_pos.mpr hc) b
    simpa only [neg_mul_neg] using h

lemma infinityHarmonic_dilation {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsInfinityHarmonic U u)
    (r : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    IsInfinityHarmonic ((fun y => r • y + b) ⁻¹' U) (fun y => u (r • y + b)) := by
  by_cases hr : r = 0
  · simpa only [hr, zero_smul, zero_add] using
      infinityHarmonic_const ((fun _ : EuclideanSpace ℝ (Fin d) => b) ⁻¹' U) (u b)
  let E := EuclideanSpace ℝ (Fin d)
  let ξ := (InnerProductSpace.toDual ℝ E).symm
  let M : E ≃L[ℝ] E := (Units.mk0 r hr) • ContinuousLinearEquiv.refl ℝ E
  have hM (y : E) : M y = r • y := by simp [M]
  have hM' (y : E) : M.symm y = r⁻¹ • y := by simp [M]
  have hL (L : E →L[ℝ] ℝ) : L.comp M.symm.toContinuousLinearMap = r⁻¹ • L := by
    ext y
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hM', smul_eq_mul]
  have hξ (L : E →L[ℝ] ℝ) : M.symm (ξ (L.comp M.symm.toContinuousLinearMap)) =
      (r⁻¹ * r⁻¹) • ξ L := by
    rw [hL, hM', map_smul, smul_smul]
  rcases (infinityHarmonic_iff_dirSubsolution U u).mp hu with ⟨hcont, hsub, hneg⟩
  have ht : ∀ g : E → ℝ, IsDirSubsolution ξ U g →
      IsDirSubsolution ξ ((fun y => r • y + b) ⁻¹' U) (fun y => g (r • y + b)) := by
    intro g hg
    apply (dirSubsolution_smul_direction_iff (fun _ => r⁻¹ * r⁻¹)
      (fun _ => mul_ne_zero (inv_ne_zero hr) (inv_ne_zero hr))).mp
    have h := dirSubsolution_affine_pullback hg M b
    simpa only [hξ, hM] using h
  apply (infinityHarmonic_iff_dirSubsolution _ _).mpr
  refine ⟨?_, ht u hsub, ht (fun y => -u y) hneg⟩
  exact hcont.comp (continuous_id.const_smul r |>.add continuous_const).continuousOn
    (fun _ hx => hx)


lemma oscillation_nonneg {X : Type*} {s : Set X} {u : X → ℝ} (hs : s.Nonempty)
    (ha : BddAbove (u '' s)) (hb : BddBelow (u '' s)) :
    0 ≤ sSup (u '' s) - sInf (u '' s) := by
  obtain ⟨x, hx⟩ := hs
  exact sub_nonneg.mpr ((csInf_le hb (Set.mem_image_of_mem u hx)).trans
    (le_csSup ha (Set.mem_image_of_mem u hx)))

lemma oscillation_pairwise_le {X : Type*} {s : Set X} {u : X → ℝ}
    (ha : BddAbove (u '' s)) (hb : BddBelow (u '' s)) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    u x - u y ≤ sSup (u '' s) - sInf (u '' s) := by
  have h1 := le_csSup ha (Set.mem_image_of_mem u hx)
  have h2 := csInf_le hb (Set.mem_image_of_mem u hy)
  linarith

lemma oscillation_zero_eqOn_const {X : Type*} {s : Set X} {u : X → ℝ}
    (ha : BddAbove (u '' s)) (hb : BddBelow (u '' s))
    (ho : sSup (u '' s) - sInf (u '' s) = 0) {x : X} (hx : x ∈ s) :
    Set.EqOn u (fun _ => u x) s := by
  intro y hy
  have h1 := oscillation_pairwise_le ha hb hx hy
  have h2 := oscillation_pairwise_le ha hb hy hx
  linarith

lemma differentiableAt_gradient_zero_of_oscillation_zero {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : IsOpen U) (ha : BddAbove (u '' U)) (hb : BddBelow (u '' U))
    (ho : sSup (u '' U) - sInf (u '' U) = 0) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    DifferentiableAt ℝ u x ∧ gradient u x = 0 := by
  have heq : u =ᶠ[𝓝 x] fun _ => u x := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact oscillation_zero_eqOn_const ha hb ho hx hy
  have hd : HasFDerivAt u (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x := (hasFDerivAt_const (u x) x).congr_of_eventuallyEq heq
  refine ⟨hd.differentiableAt, ?_⟩
  rw [gradient, hd.fderiv, map_zero]

lemma infinityHarmonic_normalize {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsInfinityHarmonic (Metric.ball 0 1) u)
    (ha : BddAbove (u '' Metric.ball 0 1)) (hb : BddBelow (u '' Metric.ball 0 1))
    (ho : 0 < sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1)) :
    IsInfinityHarmonic (Metric.ball 0 1)
      (fun y => (u y - u 0) / (sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1))) ∧
    (u 0 - u 0) / (sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1)) = 0 ∧
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (u x - u 0) / (sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1)) -
        (u y - u 0) / (sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1)) ≤ 1 := by
  let M := sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1)
  have hfun : (fun y => (u y - u 0) / M) = fun y => M⁻¹ * u y + (-M⁻¹ * u 0) := by
    funext y
    simp only [div_eq_mul_inv]
    ring
  refine ⟨?_, by simp, ?_⟩
  · change IsInfinityHarmonic (Metric.ball 0 1) (fun y => (u y - u 0) / M)
    rw [hfun]
    exact infinityHarmonic_pos_smul_add hu (inv_pos.mpr ho) _
  · intro x hx y hy
    have h := (div_le_one ho).mpr (oscillation_pairwise_le ha hb hx hy)
    convert h using 1; ring


lemma infinityHarmonic_estimates_of_normalized {d : ℕ} (α C : ℝ)
    (hest : ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
      IsInfinityHarmonic (Metric.ball 0 1) v → v 0 = 0 →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, v x - v y ≤ 1) →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), DifferentiableAt ℝ v x) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ‖gradient v x‖ ≤ C) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ‖gradient v x - gradient v y‖ ≤ C * ‖x - y‖ ^ α))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : IsInfinityHarmonic (Metric.ball 0 1) u)
    (ha : BddAbove (u '' Metric.ball 0 1)) (hb : BddBelow (u '' Metric.ball 0 1)) :
    let osc := sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1)
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), DifferentiableAt ℝ u x) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ‖gradient u x‖ ≤ C * osc) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ‖gradient u x - gradient u y‖ ≤ C * osc * ‖x - y‖ ^ α) := by
  let M := sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1)
  change (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), DifferentiableAt ℝ u x) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ‖gradient u x‖ ≤ C * M) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ‖gradient u x - gradient u y‖ ≤ C * M * ‖x - y‖ ^ α)
  have hM : 0 ≤ M := oscillation_nonneg ⟨0, by simp⟩ ha hb
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (by norm_num)
  by_cases hzero : M = 0
  · have hz : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        DifferentiableAt ℝ u x ∧ gradient u x = 0 := by
      intro x hx
      exact differentiableAt_gradient_zero_of_oscillation_zero Metric.isOpen_ball ha hb hzero
        (hball hx)
    refine ⟨fun x hx => (hz x hx).1, ?_, ?_⟩
    · intro x hx
      simp only [(hz x hx).2, hzero, mul_zero, norm_zero, le_refl]
    · intro x hx y hy
      simp only [(hz x hx).2, (hz y hy).2, hzero, mul_zero, zero_mul, sub_self, norm_zero, le_refl]
  have hpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hzero)
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun y => (u y - u 0) / M
  have hn := infinityHarmonic_normalize hu ha hb hpos
  rcases hest v hn.1 hn.2.1 hn.2.2 with ⟨hvdiff, hvnorm, hvholder⟩
  have hF : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      HasFDerivAt u (M • fderiv ℝ v x) x := by
    intro x hx
    apply ((hvdiff x hx).hasFDerivAt.const_smul M |>.add_const (u 0)).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro y
    dsimp [v]
    field_simp [hzero]; ring
  have hgrad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      gradient u x = M • gradient v x := by
    intro x hx
    rw [gradient, (hF x hx).fderiv, map_smul]
    rfl
  refine ⟨fun x hx => (hF x hx).differentiableAt, ?_, ?_⟩
  · intro x hx
    rw [hgrad x hx, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    calc
      M * ‖gradient v x‖ ≤ M * C := mul_le_mul_of_nonneg_left (hvnorm x hx) hM
      _ = C * M := mul_comm _ _
  · intro x hx y hy
    rw [hgrad x hx, hgrad y hy, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    calc
      M * ‖gradient v x - gradient v y‖ ≤ M * (C * ‖x - y‖ ^ α) :=
        mul_le_mul_of_nonneg_left (hvholder x hx y hy) hM
      _ = C * M * ‖x - y‖ ^ α := by ring

end Submission.Lib.IHarmBasic
