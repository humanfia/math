import Mathlib

/-!
# Local Lipschitz inverses of a real function at points of nonzero derivative

For `g : ℝ → ℝ`, almost every point `u` at which `g` is differentiable with `deriv g u ≠ 0`
has a globally Lipschitz function `H` with `H (g u) = u`, `H' (g u) = (deriv g u)⁻¹`, and
satisfying any prescribed property `Q H` that holds almost everywhere for every Lipschitz `H`.

The proof covers the set of such points by countably many patches on which `g` is injective
with a Lipschitz inverse; the inverse is extended to a Lipschitz function `G` on `ℝ`. On a patch,
the bad points lie in the `G`-image of a null set or among the (countably many) isolated points
of the patch.
-/

noncomputable section

namespace Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-- Lipschitz images of null sets in `ℝ` are null. -/
private theorem aeLocInv_image_null {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) {s : Set ℝ}
    (hs : volume s = 0) : volume (G '' s) = 0 := by
  have h := hG.hausdorffMeasure_image_le zero_le_one s
  rw [hausdorffMeasure_real, hs, mul_zero] at h
  exact nonpos_iff_eq_zero.1 h

/-- The conclusion holds almost everywhere on a set `E` on which `g` has a globally Lipschitz
left inverse `G`. -/
private theorem aeLocInv_on_patch {g : ℝ → ℝ} (E : Set ℝ) (G : ℝ → ℝ) {K : ℝ≥0}
    (hG : LipschitzWith K G) (hGE : ∀ u ∈ E, G (g u) = u)
    (Q : (ℝ → ℝ) → ℝ → Prop) (hQ : ∀ H : ℝ → ℝ, (∃ K' : ℝ≥0, LipschitzWith K' H) → ∀ᵐ t, Q H t) :
    ∀ᵐ u, u ∈ E → DifferentiableAt ℝ g u → deriv g u ≠ 0 →
      ∃ H : ℝ → ℝ, (∃ K' : ℝ≥0, LipschitzWith K' H) ∧ H (g u) = u ∧
        HasDerivAt H (deriv g u)⁻¹ (g u) ∧ Q H (g u) := by
  set Nset : Set ℝ := {t | ¬ (Q G t ∧ DifferentiableAt ℝ G t)} with hNset
  have hN : volume Nset = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hQ G ⟨K, hG⟩, hG.ae_differentiableAt] with t h1 h2
    simp [hNset, h1, h2]
  have h1 : ∀ᵐ u, u ∉ G '' Nset :=
    measure_eq_zero_iff_ae_notMem.1 (aeLocInv_image_null hG hN)
  have h2 : ∀ᵐ u, u ∉ {x | x ∈ E ∧ 𝓝[E ∩ Ioi x] x = ⊥} :=
    measure_eq_zero_iff_ae_notMem.1
      ((countable_setOfPred_isolated_right_within (s := E)).measure_zero volume)
  filter_upwards [h1, h2] with u hu1 hu2 huE hdiff hne
  have hGu : G (g u) = u := hGE u huE
  have hgu : Q G (g u) ∧ DifferentiableAt ℝ G (g u) := by
    by_contra h
    exact hu1 ⟨g u, h, hGu⟩
  obtain ⟨hQu, hGd⟩ := hgu
  refine ⟨G, ⟨K, hG⟩, hGu, ?_, hQu⟩
  have hacc : (𝓝[E ∩ Ioi u] u).NeBot := by
    rw [neBot_iff]
    intro h
    exact hu2 ⟨huE, h⟩
  have huniq : UniqueDiffWithinAt ℝ E u := by
    rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin]
    exact hacc.mono (nhdsWithin_mono _ (fun x hx => ⟨hx.1, hx.2.ne'⟩))
  have hcomp : HasDerivAt (G ∘ g) (deriv G (g u) * deriv g u) u :=
    hGd.hasDerivAt.comp u hdiff.hasDerivAt
  have hid : HasDerivWithinAt (G ∘ g) 1 E u :=
    (hasDerivAt_id u).hasDerivWithinAt.congr (fun x hx => hGE x hx) hGu
  have heq : deriv G (g u) * deriv g u = 1 :=
    huniq.eq_deriv _ hcomp.hasDerivWithinAt hid
  have hinv : deriv G (g u) = (deriv g u)⁻¹ := eq_inv_of_mul_eq_one_left heq
  rw [← hinv]
  exact hGd.hasDerivAt

/-- The patches: points `u ∈ [j/(N+1), (j+1)/(N+1))` with `|deriv g u| > 2/(k+1)` at which `g`
is approximated by its tangent line up to `|v - u|/(k+1)` for `|v - u| < 1/(N+1)`. -/
private def aeLocInvPatch (g : ℝ → ℝ) (k N : ℕ) (j : ℤ) : Set ℝ :=
  {u | (j : ℝ) / ((N : ℝ) + 1) ≤ u ∧ u < ((j : ℝ) + 1) / ((N : ℝ) + 1) ∧
    2 / ((k : ℝ) + 1) < |deriv g u| ∧
    ∀ v, |v - u| < 1 / ((N : ℝ) + 1) → |g v - g u - deriv g u * (v - u)| ≤ |v - u| / ((k : ℝ) + 1)}

/-- Every point of differentiability with nonzero derivative lies in some patch. -/
private theorem aeLocInv_mem_patch {g : ℝ → ℝ} {u : ℝ} (hd : DifferentiableAt ℝ g u)
    (hne : deriv g u ≠ 0) : ∃ i : ℕ × ℕ × ℤ, u ∈ aeLocInvPatch g i.1 i.2.1 i.2.2 := by
  have hpos : 0 < |deriv g u| := abs_pos.2 hne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 / |deriv g u| < k := exists_nat_gt _
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk' : 2 / ((k : ℝ) + 1) < |deriv g u| := by
    rw [div_lt_iff₀ hk1]
    rw [div_lt_iff₀ hpos] at hk
    nlinarith
  have hlo := (hasDerivAt_iff_isLittleO.1 hd.hasDerivAt).def (c := 1 / ((k : ℝ) + 1))
    (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hlo
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ⟨(k, N, ⌊u * ((N : ℝ) + 1)⌋), ?_, ?_, hk', ?_⟩
  · rw [div_le_iff₀ hN1]
    exact Int.floor_le _
  · rw [lt_div_iff₀ hN1]
    exact Int.lt_floor_add_one _
  · intro v hv
    have := hball (show dist v u < δ by rw [Real.dist_eq]; linarith)
    simp only [Real.norm_eq_abs, smul_eq_mul] at this
    calc |g v - g u - deriv g u * (v - u)| = |g v - g u - (v - u) * deriv g u| := by
          rw [mul_comm]
      _ ≤ 1 / ((k : ℝ) + 1) * |v - u| := this
      _ = |v - u| / ((k : ℝ) + 1) := by ring

/-- On a patch, `g` is injective with a `(k+1)`-Lipschitz inverse. -/
private theorem aeLocInv_patch_dist_le {g : ℝ → ℝ} {k N : ℕ} {j : ℤ} {u u' : ℝ}
    (hu : u ∈ aeLocInvPatch g k N j) (hu' : u' ∈ aeLocInvPatch g k N j) :
    |u' - u| ≤ ((k : ℝ) + 1) * |g u' - g u| := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  obtain ⟨h1', h2', -, -⟩ := hu'
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have e : ((j : ℝ) + 1) / ((N : ℝ) + 1) = (j : ℝ) / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by
    ring
  have hlt : |u' - u| < 1 / ((N : ℝ) + 1) := by
    rw [abs_lt]
    constructor <;> linarith
  have happrox := h4 u' hlt
  have key : |deriv g u * (u' - u)| ≤ |g u' - g u| + |u' - u| / ((k : ℝ) + 1) := by
    have e2 : deriv g u * (u' - u) = (g u' - g u) - (g u' - g u - deriv g u * (u' - u)) := by
      ring
    rw [e2]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul] at key
  have h5 : 2 / ((k : ℝ) + 1) * |u' - u| ≤ |deriv g u| * |u' - u| :=
    mul_le_mul_of_nonneg_right h3.le (abs_nonneg _)
  have h6 : |u' - u| / ((k : ℝ) + 1) ≤ |g u' - g u| := by
    have e3 : 2 / ((k : ℝ) + 1) * |u' - u| = 2 * (|u' - u| / ((k : ℝ) + 1)) := by ring
    linarith
  rw [div_le_iff₀ hk1] at h6
  linarith

/-- On each patch, `g` has a globally Lipschitz left inverse. -/
private theorem aeLocInv_patch_inverse (g : ℝ → ℝ) (k N : ℕ) (j : ℤ) :
    ∃ G : ℝ → ℝ, LipschitzWith ((k : ℝ≥0) + 1) G ∧ ∀ u ∈ aeLocInvPatch g k N j, G (g u) = u := by
  set E := aeLocInvPatch g k N j with hE
  have hinj : InjOn g E := by
    intro u hu u' hu' h
    have := aeLocInv_patch_dist_le hu hu'
    rw [h, sub_self, abs_zero, mul_zero] at this
    have h0 := abs_nonpos_iff.1 this
    linarith [sub_eq_zero.1 h0]
  have hlip : LipschitzOnWith ((k : ℝ≥0) + 1) (Function.invFunOn g E) (g '' E) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
    rw [hinj.leftInvOn_invFunOn hu, hinj.leftInvOn_invFunOn hu', Real.dist_eq, Real.dist_eq]
    push_cast
    exact aeLocInv_patch_dist_le hu' hu
  obtain ⟨G, hG, hEq⟩ := hlip.extend_real
  refine ⟨G, hG, fun u hu => ?_⟩
  rw [← hEq (mem_image_of_mem g hu), hinj.leftInvOn_invFunOn hu]

theorem ae_exists_local_inverse {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (Q : (ℝ → ℝ) → ℝ → Prop) (hQ : ∀ H : ℝ → ℝ, (∃ K' : ℝ≥0, LipschitzWith K' H) → ∀ᵐ t, Q H t) :
    ∀ᵐ u, DifferentiableAt ℝ g u → deriv g u ≠ 0 →
      ∃ H : ℝ → ℝ, (∃ K' : ℝ≥0, LipschitzWith K' H) ∧ H (g u) = u ∧
        HasDerivAt H (deriv g u)⁻¹ (g u) ∧ Q H (g u) := by
  -- The Lipschitz hypothesis on `g` is not needed for this argument.
  have _ := hg
  have hall : ∀ᵐ u, ∀ i : ℕ × ℕ × ℤ, u ∈ aeLocInvPatch g i.1 i.2.1 i.2.2 →
      DifferentiableAt ℝ g u → deriv g u ≠ 0 →
      ∃ H : ℝ → ℝ, (∃ K' : ℝ≥0, LipschitzWith K' H) ∧ H (g u) = u ∧
        HasDerivAt H (deriv g u)⁻¹ (g u) ∧ Q H (g u) := by
    refine ae_all_iff.2 (fun i => ?_)
    obtain ⟨G, hG, hGE⟩ := aeLocInv_patch_inverse g i.1 i.2.1 i.2.2
    exact aeLocInv_on_patch _ G hG hGE Q hQ
  filter_upwards [hall] with u hu hd hne
  obtain ⟨i, hi⟩ := aeLocInv_mem_patch hd hne
  exact hu i hi hd hne

end Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces
