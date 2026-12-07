import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskNormal
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.FrameConnection
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.PartialChart

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram SurfaceFrame partialChartField contMDiffOn_partialChartField partialChartField_apply)

noncomputable def symmetricFrameFirst (A B C : ℝ) : ℝ × ℝ :=
  let s := Real.sqrt (A * C - B ^ 2)
  let l := Real.sqrt (A + C + 2 * s)
  ((C + s) / (s * l), -B / (s * l))

noncomputable def symmetricFrameSecond (A B C : ℝ) : ℝ × ℝ :=
  let s := Real.sqrt (A * C - B ^ 2)
  let l := Real.sqrt (A + C + 2 * s)
  (-B / (s * l), (A + s) / (s * l))

lemma symmetricFrame_pairings {A B C : ℝ} (hA : 0 < A)
    (hD : 0 < A * C - B ^ 2) (v : ℝ × ℝ) :
    let s := Real.sqrt (A * C - B ^ 2)
    let l := Real.sqrt (A + C + 2 * s)
    planarMetricPairing A B C (symmetricFrameFirst A B C) v =
      ((A + s) * v.1 + B * v.2) / l ∧
    planarMetricPairing A B C (symmetricFrameSecond A B C) v =
      (B * v.1 + (C + s) * v.2) / l := by
  dsimp only
  let s := Real.sqrt (A * C - B ^ 2)
  let l := Real.sqrt (A + C + 2 * s)
  have hs : 0 < s := Real.sqrt_pos.mpr hD
  have hC : 0 < C := by nlinarith [sq_nonneg B]
  have hl : 0 < l := Real.sqrt_pos.mpr (by positivity)
  have hsq : s ^ 2 = A * C - B ^ 2 := Real.sq_sqrt hD.le
  change planarMetricPairing A B C ((C + s) / (s * l), -B / (s * l)) v = _ ∧
    planarMetricPairing A B C (-B / (s * l), (A + s) / (s * l)) v = _
  dsimp only [planarMetricPairing]
  constructor
  · change A * ((C + s) / (s * l)) * v.1 +
      B * ((C + s) / (s * l) * v.2 + -B / (s * l) * v.1) +
      C * (-B / (s * l)) * v.2 = ((A + s) * v.1 + B * v.2) / l
    field_simp
    linear_combination -v.1 * hsq
  · change A * (-B / (s * l)) * v.1 +
      B * (-B / (s * l) * v.2 + (A + s) / (s * l) * v.1) +
      C * ((A + s) / (s * l)) * v.2 = (B * v.1 + (C + s) * v.2) / l
    field_simp
    linear_combination -v.2 * hsq

lemma symmetricFrame_orthonormal {A B C : ℝ} (hA : 0 < A)
    (hD : 0 < A * C - B ^ 2) :
    planarMetricPairing A B C (symmetricFrameFirst A B C) (symmetricFrameFirst A B C) = 1 ∧
    planarMetricPairing A B C (symmetricFrameSecond A B C) (symmetricFrameSecond A B C) = 1 ∧
    planarMetricPairing A B C (symmetricFrameFirst A B C) (symmetricFrameSecond A B C) = 0 := by
  let s := Real.sqrt (A * C - B ^ 2)
  let l := Real.sqrt (A + C + 2 * s)
  have hs : 0 < s := Real.sqrt_pos.mpr hD
  have hC : 0 < C := by nlinarith [sq_nonneg B]
  have hl : 0 < l := Real.sqrt_pos.mpr (by positivity)
  have hsq : s ^ 2 = A * C - B ^ 2 := Real.sq_sqrt hD.le
  have hlq : l ^ 2 = A + C + 2 * s := Real.sq_sqrt (by positivity)
  have hid : (A + s) * (C + s) - B ^ 2 = s * l ^ 2 := by
    rw [hlq]
    nlinarith [hsq]
  refine ⟨?_, ?_, ?_⟩
  · rw [(symmetricFrame_pairings hA hD _).1]
    change ((A + s) * ((C + s) / (s * l)) + B * (-B / (s * l))) / l = 1
    field_simp
    nlinarith [hid]
  · rw [(symmetricFrame_pairings hA hD _).2]
    change (B * (-B / (s * l)) + (C + s) * ((A + s) / (s * l))) / l = 1
    field_simp
    nlinarith [hid]
  · rw [(symmetricFrame_pairings hA hD _).1]
    change ((A + s) * (-B / (s * l)) + B * ((A + s) / (s * l))) / l = 0
    field_simp
    ring

lemma inner_linearCombination_eq_planarMetricPairing
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P Q : V) (v w : ℝ × ℝ) :
    inner ℝ (v.1 • P + v.2 • Q) (w.1 • P + w.2 • Q) =
      planarMetricPairing (inner ℝ P P) (inner ℝ P Q) (inner ℝ Q Q) v w := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    planarMetricPairing]
  rw [real_inner_comm Q P]
  ring

lemma symmetric_coframe_det {A B C : ℝ} (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
    let s := Real.sqrt (A * C - B ^ 2)
    let l := Real.sqrt (A + C + 2 * s)
    ((A + s) / l) * ((C + s) / l) - (B / l) * (B / l) = s := by
  intro s l
  have htrace : 0 < A + C + 2 * s := (positive_symmetric_metric_frame hA hD).1
  have hl : 0 < l := Real.sqrt_pos.mpr htrace
  have hsq : s ^ 2 = A * C - B ^ 2 := Real.sq_sqrt hD.le
  have hlq : l ^ 2 = A + C + 2 * s := Real.sq_sqrt htrace.le
  field_simp
  rw [hlq]
  nlinarith [hsq]

section Manifold

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Symmetric orthonormalization preserves the orientation of the input basis. -/
noncomputable def symmetricSurfaceFrame {U : Set M} (hU : IsOpen U)
    (P Q : (x : M) → TangentSpace I x)
    (hP : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (P x)) U)
    (hQ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Q x)) U)
    (hA : ∀ x ∈ U, 0 < inner ℝ (P x) (P x))
    (hD : ∀ x ∈ U, 0 < inner ℝ (P x) (P x) * inner ℝ (Q x) (Q x) -
      inner ℝ (P x) (Q x) ^ 2) : SurfaceFrame (I := I) U := by
  let A := fun x => inner ℝ (P x) (P x)
  let B := fun x => inner ℝ (P x) (Q x)
  let C := fun x => inner ℝ (Q x) (Q x)
  let s := fun x => Real.sqrt (A x * C x - B x ^ 2)
  let l := fun x => Real.sqrt (A x + C x + 2 * s x)
  have hAs : ContMDiffOn I 𝓘(ℝ) ∞ A U := contMDiffOn_inner_fields hU hP hP
  have hBs : ContMDiffOn I 𝓘(ℝ) ∞ B U := contMDiffOn_inner_fields hU hP hQ
  have hCs : ContMDiffOn I 𝓘(ℝ) ∞ C U := contMDiffOn_inner_fields hU hQ hQ
  have hC (x) (hx : x ∈ U) : 0 < C x := by
    have := hD x hx
    have := hA x hx
    dsimp [A, B, C] at *
    nlinarith [sq_nonneg (inner ℝ (P x) (Q x))]
  have hs (x) (hx : x ∈ U) : 0 < s x := Real.sqrt_pos.mpr (hD x hx)
  have hl (x) (hx : x ∈ U) : 0 < l x :=
    Real.sqrt_pos.mpr (add_pos (add_pos (hA x hx) (hC x hx)) (mul_pos (by norm_num) (hs x hx)))
  have hss : ContMDiffOn I 𝓘(ℝ) ∞ s U := by
    intro x hx
    exact ((Real.contDiffAt_sqrt (hD x hx).ne').contMDiffAt.comp x
      (((hAs.mul hCs).sub (hBs.pow 2)).contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt
  have hls : ContMDiffOn I 𝓘(ℝ) ∞ l U := by
    intro x hx
    exact ((Real.contDiffAt_sqrt (ne_of_gt
      (add_pos (add_pos (hA x hx) (hC x hx)) (mul_pos (by norm_num) (hs x hx))))).contMDiffAt.comp x
      (((hAs.add hCs).add (contMDiffOn_const.mul hss)).contMDiffAt
        (hU.mem_nhds hx))).contMDiffWithinAt
  have hd : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => s x * l x) U := hss.mul hls
  have hd0 (x) (hx : x ∈ U) : s x * l x ≠ 0 := mul_ne_zero (hs x hx).ne' (hl x hx).ne'
  have ha := (hCs.add hss).div₀ hd hd0
  have hb := hBs.neg.div₀ hd hd0
  have hc := (hAs.add hss).div₀ hd hd0
  refine ⟨fun x => (symmetricFrameFirst (A x) (B x) (C x)).1 • P x +
      (symmetricFrameFirst (A x) (B x) (C x)).2 • Q x,
    fun x => (symmetricFrameSecond (A x) (B x) (C x)).1 • P x +
      (symmetricFrameSecond (A x) (B x) (C x)).2 • Q x,
    (ha.smul_section hP).add_section (hb.smul_section hQ),
    (hb.smul_section hP).add_section (hc.smul_section hQ), ?_⟩
  intro x hx
  simp only [inner_linearCombination_eq_planarMetricPairing]
  exact symmetricFrame_orthonormal (hA x hx) (hD x hx)

theorem exists_symmetricSurfaceFrame {U : Set M} (hU : IsOpen U)
    (P Q : (x : M) → TangentSpace I x)
    (hP : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (P x)) U)
    (hQ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Q x)) U)
    (hA : ∀ x ∈ U, 0 < inner ℝ (P x) (P x))
    (hD : ∀ x ∈ U, 0 < inner ℝ (P x) (P x) * inner ℝ (Q x) (Q x) -
      inner ℝ (P x) (Q x) ^ 2) :
    ∃ s : SurfaceFrame (I := I) U, ∀ x ∈ U, ∀ v : ℝ × ℝ,
      let A := inner ℝ (P x) (P x)
      let B := inner ℝ (P x) (Q x)
      let C := inner ℝ (Q x) (Q x)
      let d := Real.sqrt (A * C - B ^ 2)
      let l := Real.sqrt (A + C + 2 * d)
      inner ℝ (s.first x) (v.1 • P x + v.2 • Q x) = ((A + d) * v.1 + B * v.2) / l ∧
      inner ℝ (s.second x) (v.1 • P x + v.2 • Q x) = (B * v.1 + (C + d) * v.2) / l := by
  refine ⟨symmetricSurfaceFrame hU P Q hP hQ hA hD, ?_⟩
  intro x hx v
  change inner ℝ ((symmetricFrameFirst _ _ _).1 • P x +
      (symmetricFrameFirst _ _ _).2 • Q x) (v.1 • P x + v.2 • Q x) = _ ∧
    inner ℝ ((symmetricFrameSecond _ _ _).1 • P x +
      (symmetricFrameSecond _ _ _).2 • Q x) (v.1 • P x + v.2 • Q x) = _
  simp only [inner_linearCombination_eq_planarMetricPairing]
  exact symmetricFrame_pairings (hA x hx) (hD x hx) v

lemma partialChart_principal_minors
    (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)
    {x : M} (hx : x ∈ φ.target) :
    let P := partialChartField φ ((1, 0) : ℝ × ℝ)
    let Q := partialChartField φ ((0, 1) : ℝ × ℝ)
    0 < inner ℝ (P x) (P x) ∧
    0 < inner ℝ (P x) (P x) * inner ℝ (Q x) (Q x) - inner ℝ (P x) (Q x) ^ 2 := by
  have hAt (p : ℝ × ℝ) (hp : p ∈ φ.source) :
      0 < inner ℝ (partialChartField φ (1, 0) (φ p)) (partialChartField φ (1, 0) (φ p)) ∧
      0 < inner ℝ (partialChartField φ (1, 0) (φ p)) (partialChartField φ (1, 0) (φ p)) *
          inner ℝ (partialChartField φ (0, 1) (φ p)) (partialChartField φ (0, 1) (φ p)) -
        inner ℝ (partialChartField φ (1, 0) (φ p)) (partialChartField φ (0, 1) (φ p)) ^ 2 := by
    rw [partialChartField_apply φ hp, partialChartField_apply φ hp]
    have hi := ((φ.isLocalDiffeomorphAt _ _ _ hp).isInvertible_mfderiv (by simp)).injective
    refine ⟨?_, gram_det_pos_of_injective (I := I) RiemannianBundle.g _ hi⟩
    apply real_inner_self_pos.mpr
    intro hz
    have hzero := hi (hz.trans (map_zero _).symm)
    change ((1 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) at hzero
    norm_num at hzero
  obtain ⟨p, hp, rfl⟩ := φ.toPartialEquiv.surjOn hx
  exact hAt p hp

/-- The oriented orthonormal frame obtained by the symmetric square root. -/
def IsSymmetricChartFrame
    (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)
    (s : SurfaceFrame (I := I) φ.target) : Prop :=
    ∀ p ∈ φ.source, ∀ v : ℝ × ℝ,
      let A := diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0)
      let B := diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1)
      let C := diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1)
      let d := Real.sqrt (A * C - B ^ 2)
      let l := Real.sqrt (A + C + 2 * d)
      inner ℝ (s.first (φ p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v) =
        ((A + d) * v.1 + B * v.2) / l ∧
      inner ℝ (s.second (φ p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v) =
        (B * v.1 + (C + d) * v.2) / l

set_option backward.isDefEq.respectTransparency false in
/-- A single orthonormal frame on the entire target of a planar disk chart,
whose coframe is the positive symmetric square root of its metric matrix. -/
theorem exists_partialChart_surfaceFrame
    (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞) :
    ∃ s : SurfaceFrame (I := I) φ.target, IsSymmetricChartFrame φ s := by
  let P := partialChartField φ ((1, 0) : ℝ × ℝ)
  let Q := partialChartField φ ((0, 1) : ℝ × ℝ)
  obtain ⟨s, hs⟩ := exists_symmetricSurfaceFrame φ.open_target P Q
    (contMDiffOn_partialChartField φ _) (contMDiffOn_partialChartField φ _)
    (fun x hx => (partialChart_principal_minors φ hx).1)
    (fun x hx => (partialChart_principal_minors φ hx).2)
  refine ⟨s, ?_⟩
  intro p hp v
  have h := hs (φ p) (φ.map_source hp) v
  dsimp only [P, Q] at h
  rw [partialChartField_apply φ hp, partialChartField_apply φ hp] at h
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) := by ext <;> simp
  have hL : mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v =
      v.1 • mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (1, 0) +
        v.2 • mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (0, 1) := by
    conv_lhs => rw [hv]
    exact map_add _ _ _ |>.trans (by rw [map_smul, map_smul])
  rw [hL]
  exact h

end Manifold

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
