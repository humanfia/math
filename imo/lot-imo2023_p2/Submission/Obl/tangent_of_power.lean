import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.tangent_of_power`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.tangent_of_power`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/tangent_of_power/`
belong to this obligation.
-/

namespace Submission.Obl.tangent_of_power

open scoped RealInnerProductSpace

variable {V : Type*} {Pt : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt]

/-- **Power of a point in inner-product form.** If `b` and `d` lie on the sphere `s` and `y`
lies on the line through `b` and `d`, then `⟪y - b, y - d⟫` is the power of `y` with respect
to `s`, i.e. the squared distance from `y` to the centre minus the squared radius. -/
lemma inner_vsub_vsub_eq_dist_sq_sub_radius_sq {s : EuclideanGeometry.Sphere Pt} {b d y : Pt}
    (hb : b ∈ s) (hd : d ∈ s) (hy : y ∈ line[ℝ, b, d]) :
    inner ℝ (y -ᵥ b) (y -ᵥ d) = dist y s.center ^ 2 - s.radius ^ 2 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  have hyb : y -ᵥ b = t • (d -ᵥ b) := by rw [← ht, AffineMap.lineMap_vsub_left]
  have hyd : y -ᵥ d = (1 - t) • (b -ᵥ d) := by rw [← ht, AffineMap.lineMap_vsub_right]
  have hyt : t • (d -ᵥ b) +ᵥ b = y := by rw [← ht, AffineMap.lineMap_apply]
  have hb' : dist b s.center = s.radius := EuclideanGeometry.mem_sphere.mp hb
  have hd' : dist d s.center = s.radius := EuclideanGeometry.mem_sphere.mp hd
  have hdist₁ := EuclideanGeometry.dist_smul_vadd_sq t (d -ᵥ b) b s.center
  have hdist : dist y s.center ^ 2 =
      ⟪d -ᵥ b, d -ᵥ b⟫ * t ^ 2 + 2 * ⟪d -ᵥ b, b -ᵥ s.center⟫ * t +
        ⟪b -ᵥ s.center, b -ᵥ s.center⟫ := by
    rw [pow_two, ← hyt, hdist₁]
    ring
  have hinner : inner ℝ (y -ᵥ b) (y -ᵥ d) = t * (t - 1) * ⟪d -ᵥ b, d -ᵥ b⟫ := by
    rw [hyb, hyd, ← neg_vsub_eq_vsub_rev d b]
    rw [real_inner_smul_left, real_inner_smul_right, inner_neg_right]
    ring
  have hbb : ⟪b -ᵥ s.center, b -ᵥ s.center⟫ = s.radius ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub, hb']
  have hdd : ⟪d -ᵥ s.center, d -ᵥ s.center⟫ = s.radius ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub, hd']
  have hvv : ⟪d -ᵥ b, d -ᵥ b⟫ =
      ⟪d -ᵥ s.center, d -ᵥ s.center⟫ - 2 * ⟪d -ᵥ s.center, b -ᵥ s.center⟫ +
        ⟪b -ᵥ s.center, b -ᵥ s.center⟫ := by
    rw [← vsub_sub_vsub_cancel_right d b s.center, real_inner_self_eq_norm_sq,
      norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hvb : ⟪d -ᵥ b, b -ᵥ s.center⟫ =
      ⟪d -ᵥ s.center, b -ᵥ s.center⟫ - ⟪b -ᵥ s.center, b -ᵥ s.center⟫ := by
    rw [← vsub_sub_vsub_cancel_right d b s.center, inner_sub_left]
  have hA : ⟪d -ᵥ b, d -ᵥ b⟫ = -2 * ⟪d -ᵥ b, b -ᵥ s.center⟫ := by
    linarith [hbb, hdd, hvv, hvb]
  rw [hinner, hdist, hA, hbb]
  ring

end Submission.Obl.tangent_of_power

theorem Submission.tangent_of_power : ∀ (V : Type*) (Pt : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] (ω : EuclideanGeometry.Sphere Pt) (P B D Y : Pt) (tang : AffineSubspace ℝ Pt), B ∈ (ω : Set Pt) → D ∈ (ω : Set Pt) → P ∈ (ω : Set Pt) → ω.radius ≠ 0 → Y ∈ line[ℝ, B, D] → inner ℝ (Y -ᵥ B) (Y -ᵥ D) = inner ℝ (Y -ᵥ P) (Y -ᵥ P) → Module.finrank ℝ tang.direction = 1 → EuclideanGeometry.Sphere.IsTangentAt ω P tang → Y ∈ (tang : Set Pt) := by
  intro V Pt _ _ _ _ hfin ω P B D Y tang hB hD hP hr hY hinner hrank htang
  have hp_eq : dist P ω.center = ω.radius := EuclideanGeometry.mem_sphere.mp hP
  have hpower : inner ℝ (Y -ᵥ B) (Y -ᵥ D) = dist Y ω.center ^ 2 - ω.radius ^ 2 :=
    Submission.Obl.tangent_of_power.inner_vsub_vsub_eq_dist_sq_sub_radius_sq hB hD hY
  have hnorm : inner ℝ (Y -ᵥ P) (Y -ᵥ P) = dist Y P ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub]
  have hP' : dist P ω.center ^ 2 = ω.radius ^ 2 := by rw [hp_eq]
  rw [hpower, hnorm] at hinner
  have hdist : dist Y ω.center ^ 2 = dist P ω.center ^ 2 + dist Y P ^ 2 := by
    linarith [hinner, hP']
  have hmem : Y ∈ ω.orthRadius P :=
    EuclideanGeometry.Sphere.dist_sq_eq_iff_mem_orthRadius.mp hdist
  have hfr : Module.finrank ℝ tang.direction + 1 = Module.finrank ℝ V := by
    rw [hrank, hfin.out]
  have htang_eq : tang = ω.orthRadius P :=
    htang.eq_orthRadius_of_finrank_add_one_eq hr hfr
  rwa [htang_eq]
