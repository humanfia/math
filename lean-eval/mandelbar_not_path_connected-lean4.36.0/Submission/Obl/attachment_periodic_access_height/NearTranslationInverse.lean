import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.NearTranslation

/-!
# Near-translations of convex sets are invertible

Let `g` be holomorphic on the open `δ`-neighbourhood of a convex set `R`, with
`‖g u - (u + v)‖ ≤ ε` there and `4ε < δ`. By the Cauchy estimate `‖g' - 1‖ ≤ 2ε/δ < 1/2` on the
`δ/2`-neighbourhood, which is convex, so `g` is injective there (mean value inequality); every
point of `R + v` has a preimage in it (`exists_preimage_of_near_translation`), and the inverse is
holomorphic and moves points by at most `ε` (`near_translation_inverse`).
-/

open Complex Filter Topology Set Function Metric

namespace Submission.Obl.attachment_periodic_access_height

lemma closedBall_subset_thickening_of_mem_thickening {R : Set ℂ} {δ : ℝ} {u : ℂ}
    (hu : u ∈ thickening (δ / 2) R) : closedBall u (δ / 2) ⊆ thickening δ R := by
  intro w hw
  rw [mem_thickening_iff] at hu ⊢
  obtain ⟨z, hz, hdz⟩ := hu
  refine ⟨z, hz, ?_⟩
  calc dist w z ≤ dist w u + dist u z := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := by linarith [mem_closedBall.mp hw]
    _ = δ := by ring

theorem norm_deriv_sub_one_le_of_near_translation {g : ℂ → ℂ} {v : ℂ} {R : Set ℂ} {δ ε : ℝ}
    (hδ : 0 < δ) (hg : DifferentiableOn ℂ g (thickening δ R))
    (hclose : ∀ u ∈ thickening δ R, ‖g u - (u + v)‖ ≤ ε) :
    ∀ u ∈ thickening (δ / 2) R, ‖deriv g u - 1‖ ≤ 2 * ε / δ := by
  intro u hu
  have hsub := closedBall_subset_thickening_of_mem_thickening hu
  set h : ℂ → ℂ := fun w => g w - (w + v) with hh
  have hhd : DifferentiableOn ℂ h (thickening δ R) :=
    hg.sub ((differentiableOn_id).add (differentiableOn_const v))
  have hδ2 : 0 < δ / 2 := by linarith
  have hcl : DiffContOnCl ℂ h (ball u (δ / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball u hδ2.ne']
    exact hhd.mono hsub
  have hC : ∀ z ∈ sphere u (δ / 2), ‖h z‖ ≤ ε := fun z hz =>
    hclose z (hsub (sphere_subset_closedBall hz))
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ2 hcl hC
  have hgd : DifferentiableAt ℂ g u :=
    (hg u (hsub (mem_closedBall_self hδ2.le))).differentiableAt
      (isOpen_thickening.mem_nhds (hsub (mem_closedBall_self hδ2.le)))
  have hderiv : deriv h u = deriv g u - 1 := by
    have : HasDerivAt h (deriv g u - (1 + 0)) u :=
      hgd.hasDerivAt.sub ((hasDerivAt_id u).add (hasDerivAt_const u v))
    rw [this.deriv]
    ring
  rw [hderiv] at hcauchy
  calc ‖deriv g u - 1‖ ≤ ε / (δ / 2) := hcauchy
    _ = 2 * ε / δ := by field_simp

theorem near_translation_inverse {g : ℂ → ℂ} {v : ℂ} {R : Set ℂ} (hR : Convex ℝ R) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 ≤ ε) (h4 : 4 * ε < δ)
    (hg : DifferentiableOn ℂ g (thickening δ R))
    (hclose : ∀ u ∈ thickening δ R, ‖g u - (u + v)‖ ≤ ε) :
    InjOn g (thickening (δ / 2) R) ∧
    ∃ ginv : ℂ → ℂ, IsOpen (g '' thickening (δ / 2) R) ∧
      DifferentiableOn ℂ ginv (g '' thickening (δ / 2) R) ∧
      (∀ y, y - v ∈ R → y ∈ g '' thickening (δ / 2) R) ∧
      (∀ y ∈ g '' thickening (δ / 2) R, ginv y ∈ thickening (δ / 2) R ∧ g (ginv y) = y ∧
        ‖ginv y - (y - v)‖ ≤ ε) ∧
      (∀ u ∈ thickening (δ / 2) R, ginv (g u) = u) := by
  have hδ2 : 0 < δ / 2 := by linarith
  have hsub : thickening (δ / 2) R ⊆ thickening δ R := thickening_mono (by linarith) R
  have hconv : Convex ℝ (thickening (δ / 2) R) := hR.thickening _
  -- injectivity
  have hder := norm_deriv_sub_one_le_of_near_translation hδ hg hclose
  set h : ℂ → ℂ := fun w => g w - (w + v) with hh
  have hhd : ∀ u ∈ thickening (δ / 2) R, DifferentiableAt ℂ h u := fun u hu =>
    ((hg u (hsub hu)).differentiableAt (isOpen_thickening.mem_nhds (hsub hu))).sub
      (differentiableAt_id.add (differentiableAt_const v))
  have hhder : ∀ u ∈ thickening (δ / 2) R, ‖deriv h u‖ ≤ 2 * ε / δ := by
    intro u hu
    have hgd : DifferentiableAt ℂ g u :=
      (hg u (hsub hu)).differentiableAt (isOpen_thickening.mem_nhds (hsub hu))
    have : HasDerivAt h (deriv g u - (1 + 0)) u :=
      hgd.hasDerivAt.sub ((hasDerivAt_id u).add (hasDerivAt_const u v))
    rw [this.deriv, add_zero]
    exact hder u hu
  have hq : 2 * ε / δ < 1 := by rw [div_lt_one hδ]; linarith
  have hinj : InjOn g (thickening (δ / 2) R) := by
    intro u₁ hu₁ u₂ hu₂ he
    have hmv := hconv.norm_image_sub_le_of_norm_deriv_le hhd hhder hu₁ hu₂
    have e : h u₂ - h u₁ = -(u₂ - u₁) := by simp only [hh]; rw [he]; ring
    rw [e, norm_neg] at hmv
    have hn : ‖u₂ - u₁‖ = 0 := by
      have h0 : 0 ≤ ‖u₂ - u₁‖ := norm_nonneg _
      by_contra hne
      have hpos : 0 < ‖u₂ - u₁‖ := lt_of_le_of_ne h0 (Ne.symm hne)
      have : 2 * ε / δ * ‖u₂ - u₁‖ < ‖u₂ - u₁‖ := by
        calc 2 * ε / δ * ‖u₂ - u₁‖ < 1 * ‖u₂ - u₁‖ := mul_lt_mul_of_pos_right hq hpos
          _ = ‖u₂ - u₁‖ := one_mul _
      linarith
    rw [norm_eq_zero, sub_eq_zero] at hn
    exact hn.symm
  refine ⟨hinj, ?_⟩
  obtain ⟨ginv, hopen, hmaps, hleft, hright, hginvd⟩ :=
    exists_holomorphic_inverse isOpen_thickening (hg.mono hsub) hinj
  refine ⟨ginv, hopen, hginvd, ?_, ?_, hleft⟩
  · intro y hy
    have hball : closedBall (y - v) (δ / 2) ⊆ thickening δ R := by
      intro w hw
      rw [mem_thickening_iff]
      exact ⟨y - v, hy, lt_of_le_of_lt (mem_closedBall.mp hw) (by linarith)⟩
    obtain ⟨u, hu, hgu⟩ := exists_preimage_of_near_translation (hg.mono hball) hε
      (by linarith) (fun u hu => hclose u (hball hu)) y
      (by rw [sub_add_cancel, sub_self, norm_zero]; linarith)
    refine ⟨u, ?_, hgu⟩
    rw [mem_thickening_iff]
    exact ⟨y - v, hy, hu⟩
  · intro y hy
    refine ⟨hmaps hy, hright y hy, ?_⟩
    have h1 := hclose (ginv y) (hsub (hmaps hy))
    rw [hright y hy] at h1
    calc ‖ginv y - (y - v)‖ = ‖y - (ginv y + v)‖ := by
          rw [← norm_neg]; congr 1; ring
      _ ≤ ε := h1

end Submission.Obl.attachment_periodic_access_height
