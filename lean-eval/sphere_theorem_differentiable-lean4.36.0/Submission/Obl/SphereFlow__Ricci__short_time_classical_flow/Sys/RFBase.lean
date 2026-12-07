import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Basic
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Integral
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Euclid
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreA
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1Defs

/-!
# Regularized family: basic facts (dimension `d`)

`d`-dimensional port of o071's `An/RegFamilyBase.lean` (same names, namespace `Sys.RF`).

Elementary facts about the atlas (the charts cover `M`, smooth functions are continuous), the
mollifier `J` and the reference integral as continuous linear maps on `C(M, ℝ)`, and linearity
of chart derivatives of `J`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

namespace RF

section Atlas

variable {d : ℕ} {M : Type*} [TopologicalSpace M] (A : Atlas d M)

theorem exists_sigma_ne (x : M) : ∃ i, A.σ i x ≠ 0 := by
  by_contra h
  push Not at h
  have := A.σ_sum x
  simp [h] at this

theorem mem_source_of_mem_tsupport {i : A.ι} {x : M} (h : x ∈ tsupport (A.σ i)) :
    x ∈ (A.ch i).source :=
  A.σ_supp i h

theorem mem_source_of_ne {i : A.ι} {x : M} (h : A.σ i x ≠ 0) : x ∈ (A.ch i).source :=
  A.σ_supp i (subset_tsupport _ h)

theorem exists_mem_tsupport (x : M) : ∃ i, x ∈ tsupport (A.σ i) := by
  obtain ⟨i, hi⟩ := exists_sigma_ne A x
  exact ⟨i, subset_tsupport _ hi⟩

theorem hat_ch {i : A.ι} {x : M} (hx : x ∈ (A.ch i).source) (f : M → ℝ) :
    A.hat i f (A.ch i x) = f x := by
  simp [Atlas.hat, (A.ch i).left_inv hx]

theorem continuous_of_smooth {f : M → ℝ} (hf : A.Smooth f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i, hi⟩ := exists_sigma_ne A x
  have hx := mem_source_of_ne A hi
  have h1 : ContinuousOn (f ∘ (A.ch i).symm) (A.ch i).target := (hf i).continuousOn
  have h2 : ContinuousOn ((f ∘ (A.ch i).symm) ∘ A.ch i) (A.ch i).source :=
    h1.comp (A.ch i).continuousOn (fun y hy => (A.ch i).map_source hy)
  have h3 : ContinuousOn f (A.ch i).source :=
    h2.congr (fun y hy => by simp [(A.ch i).left_inv hy])
  exact h3.continuousAt ((A.ch i).open_source.mem_nhds hx)

theorem sigma_smooth' (i : A.ι) : A.Smooth (A.σ i) := fun j => A.σ_smooth j i

theorem sigma_continuous (i : A.ι) : Continuous (A.σ i) :=
  continuous_of_smooth A (sigma_smooth' A i)

theorem sigma_sq_le_one (i : A.ι) (x : M) : A.σ i x ^ 2 ≤ 1 := by
  rw [← A.σ_sum x]
  exact Finset.single_le_sum (f := fun j => A.σ j x ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem sigma_abs_le_one (i : A.ι) (x : M) : |A.σ i x| ≤ 1 := by
  have h := sigma_sq_le_one A i x
  rw [abs_le]
  constructor <;> nlinarith [A.σ_nonneg i x]

theorem smooth_add {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) : A.Smooth (f + g) :=
  fun i => (hf i).add (hg i)

theorem smooth_sub {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) : A.Smooth (f - g) :=
  fun i => (hf i).sub (hg i)

theorem hat_add (i : A.ι) (f g : M → ℝ) : A.hat i (f + g) = A.hat i f + A.hat i g := rfl

theorem hat_sub (i : A.ι) (f g : M → ℝ) : A.hat i (f - g) = A.hat i f - A.hat i g := rfl

theorem hat_smul (i : A.ι) (c : ℝ) (f : M → ℝ) : A.hat i (c • f) = c • A.hat i f := rfl

/-- A smooth function is `C^n` at every point of a chart target, in that chart. -/
theorem smooth_contDiffAt {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) {z : Rn d}
    (hz : z ∈ (A.ch i).target) (n : WithTop ℕ∞) (hn : n ≤ ∞) :
    ContDiffAt ℝ n (A.hat i f) z :=
  ((hf i).contDiffAt ((A.ch i).open_target.mem_nhds hz)).of_le hn

theorem nat_le_infty (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast le_top

/-- The image in chart `i` of the support of `σ i`: a compact subset of the chart target. -/
def Katlas (i : A.ι) : Set (Rn d) := A.ch i '' tsupport (A.σ i)

theorem Katlas_subset (i : A.ι) : Katlas A i ⊆ (A.ch i).target := by
  rintro _ ⟨x, hx, rfl⟩
  exact (A.ch i).map_source (A.σ_supp i hx)

theorem Katlas_compact [CompactSpace M] (i : A.ι) : IsCompact (Katlas A i) := by
  apply (isClosed_tsupport (A.σ i)).isCompact.image_of_continuousOn
  exact (A.ch i).continuousOn.mono (A.σ_supp i)

end Atlas

section J

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

theorem J_add' (ε : ℝ) (f g : M → ℝ) : A.J ε (f + g) = A.J ε f + A.J ε g := by
  simpa using J_linear A ε f g 1

theorem J_zero' (ε : ℝ) : A.J ε 0 = 0 := by
  have h := J_linear A ε 0 0 1
  simp only [smul_zero, add_zero, one_smul] at h
  exact left_eq_add.mp h

theorem J_smul' (ε : ℝ) (c : ℝ) (f : M → ℝ) : A.J ε (c • f) = c • A.J ε f := by
  have h := J_linear A ε 0 f c
  simpa [J_zero'] using h

theorem J_sub' (ε : ℝ) (f g : M → ℝ) : A.J ε (f - g) = A.J ε f - A.J ε g := by
  have h := J_linear A ε f g (-1)
  simpa [sub_eq_add_neg] using h

/-- Sup bound for `J ε` at a fixed scale, from `J_deriv_le` with `m = 0`. -/
theorem J_sup {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ, Continuous f →
    ∀ B : ℝ, (∀ x, |f x| ≤ B) → ∀ x, |A.J ε f x| ≤ C * B := by
  obtain ⟨C, hC⟩ := J_deriv_le A hε 0
  refine ⟨max C 0, le_max_right _ _, fun f hf B hB x => ?_⟩
  obtain ⟨i, hi⟩ := exists_mem_tsupport A x
  have h := hC f hf B hB i x hi
  rw [norm_iteratedFDeriv_zero, hat_ch A (A.σ_supp i hi), Real.norm_eq_abs] at h
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB0)

/-- `J ε` as a linear map on `C(M, ℝ)`. -/
noncomputable def Jlin (ε : ℝ) (hε : 0 < ε) : C(M, ℝ) →ₗ[ℝ] C(M, ℝ) where
  toFun f := ⟨A.J ε f, J_continuous A hε f f.continuous⟩
  map_add' f g := by
    ext x
    simp [J_add']
  map_smul' c f := by
    ext x
    simp [J_smul']

/-- `J ε` as a continuous linear map on `C(M, ℝ)`. -/
noncomputable def Jclm (ε : ℝ) (hε : 0 < ε) : C(M, ℝ) →L[ℝ] C(M, ℝ) :=
  (Jlin A ε hε).mkContinuousOfExistsBound (by
    obtain ⟨C, hC0, hC⟩ := J_sup A hε
    refine ⟨C, fun f => ?_⟩
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    have := hC f f.continuous ‖f‖ (fun y => by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y) x
    simpa [Jlin, Real.norm_eq_abs] using this)

theorem Jclm_apply (ε : ℝ) (hε : 0 < ε) (f : C(M, ℝ)) :
    ⇑(Jclm A ε hε f) = A.J ε ⇑f := rfl

/-- The reference integral as a linear map on `C(M, ℝ)`. -/
noncomputable def Ilin : C(M, ℝ) →ₗ[ℝ] ℝ where
  toFun f := A.integral f
  map_add' f g := by simpa using integral_add A f g f.continuous g.continuous
  map_smul' c f := by simpa using integral_smul A c f

/-- The reference integral as a continuous linear functional on `C(M, ℝ)`. -/
noncomputable def Iclm : C(M, ℝ) →L[ℝ] ℝ :=
  (Ilin A).mkContinuousOfExistsBound (by
    obtain ⟨C, hC0, hC⟩ := integral_abs_le A
    refine ⟨C, fun f => ?_⟩
    have := hC f f.continuous ‖f‖ (fun y => by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y)
    simpa [Ilin, Real.norm_eq_abs] using this)

theorem Iclm_apply (f : C(M, ℝ)) : Iclm A f = A.integral ⇑f := rfl

/-- `J ε` of a continuous function is smooth, as a `C^n` germ in every chart target. -/
theorem J_contDiffAt {ε : ℝ} (hε : 0 < ε) (f : C(M, ℝ)) (i : A.ι) {z : Rn d}
    (hz : z ∈ (A.ch i).target) (n : WithTop ℕ∞) (hn : n ≤ ∞) :
    ContDiffAt ℝ n (A.hat i (A.J ε f)) z :=
  smooth_contDiffAt A (J_smooth A hε f f.continuous) i hz n hn

/-- Chart derivatives of `J ε` are additive in the function. -/
theorem iteratedFDeriv_J_add {ε : ℝ} (hε : 0 < ε) (i : A.ι) (m : ℕ) (f g : C(M, ℝ))
    {z : Rn d} (hz : z ∈ (A.ch i).target) :
    iteratedFDeriv ℝ m (A.hat i (A.J ε ⇑(f + g))) z =
      iteratedFDeriv ℝ m (A.hat i (A.J ε f)) z + iteratedFDeriv ℝ m (A.hat i (A.J ε g)) z := by
  rw [ContinuousMap.coe_add, J_add', hat_add]
  exact iteratedFDeriv_add_apply (J_contDiffAt A hε f i hz _ (nat_le_infty m))
    (J_contDiffAt A hε g i hz _ (nat_le_infty m))

/-- Chart derivatives of `J ε` are homogeneous in the function. -/
theorem iteratedFDeriv_J_smul {ε : ℝ} (hε : 0 < ε) (i : A.ι) (m : ℕ) (c : ℝ) (f : C(M, ℝ))
    {z : Rn d} (hz : z ∈ (A.ch i).target) :
    iteratedFDeriv ℝ m (A.hat i (A.J ε ⇑(c • f))) z =
      c • iteratedFDeriv ℝ m (A.hat i (A.J ε f)) z := by
  rw [ContinuousMap.coe_smul, J_smul', hat_smul]
  exact iteratedFDeriv_const_smul_apply (J_contDiffAt A hε f i hz _ (nat_le_infty m))

/-- Chart derivatives of `J ε` are subtractive in the function. -/
theorem iteratedFDeriv_J_sub {ε : ℝ} (hε : 0 < ε) (i : A.ι) (m : ℕ) (f g : C(M, ℝ))
    {z : Rn d} (hz : z ∈ (A.ch i).target) :
    iteratedFDeriv ℝ m (A.hat i (A.J ε ⇑(f - g))) z =
      iteratedFDeriv ℝ m (A.hat i (A.J ε f)) z - iteratedFDeriv ℝ m (A.hat i (A.J ε g)) z := by
  rw [ContinuousMap.coe_sub, J_sub', hat_sub]
  exact iteratedFDeriv_sub_apply (J_contDiffAt A hε f i hz _ (nat_le_infty m))
    (J_contDiffAt A hε g i hz _ (nat_le_infty m))

/-- `J_deriv_le` with a nonnegative constant, in terms of the sup norm. -/
theorem J_deriv_le' {ε : ℝ} (hε : 0 < ε) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : C(M, ℝ)) (i : A.ι),
    ∀ x ∈ tsupport (A.σ i), ‖iteratedFDeriv ℝ m (A.hat i (A.J ε f)) (A.ch i x)‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := J_deriv_le A hε m
  refine ⟨max C 0, le_max_right _ _, fun f i x hx => ?_⟩
  have h := hC f f.continuous ‖f‖ (fun y => by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y) i x hx
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end J

end RF

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
