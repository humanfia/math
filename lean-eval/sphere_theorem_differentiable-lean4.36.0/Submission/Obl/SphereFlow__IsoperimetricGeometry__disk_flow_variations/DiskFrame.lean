import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskRegularity
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskTurning

open Set MeasureTheory
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))

lemma diskGram_pos {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1) {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < diskGram g F p v v := by
  apply g.pos
  intro hz
  exact hv (hF.2.2 p hp (hz.trans (map_zero _).symm))

set_option backward.isDefEq.respectTransparency false in
lemma diskGram_expand (F : ℝ × ℝ → M) (p v : ℝ × ℝ) :
    diskGram g F p v v = diskGram g F p (1, 0) (1, 0) * v.1 ^ 2 +
      2 * diskGram g F p (1, 0) (0, 1) * v.1 * v.2 +
      diskGram g F p (0, 1) (0, 1) * v.2 ^ 2 := by
  let L : (ℝ × ℝ) →L[ℝ] TangentSpace I (F p) :=
    mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) := by ext <;> simp
  have hL : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    calc
      L v = L (v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1)) := congrArg L hv
      _ = _ := by rw [L.map_add, L.map_smul, L.map_smul]
  change g.inner (F p) (L v) (L v) = _
  rw [hL]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [g.symm (F p) (L (0, 1)) (L (1, 0))]
  change _ = g.inner (F p) (L (1, 0)) (L (1, 0)) * v.1 ^ 2 +
    2 * g.inner (F p) (L (1, 0)) (L (0, 1)) * v.1 * v.2 +
    g.inner (F p) (L (0, 1)) (L (0, 1)) * v.2 ^ 2
  ring

/-- The positive symmetric square root of the disk metric, up to a common
positive scalar factor. The scalar factor does not affect boundary angles. -/
noncomputable def diskFrameVector (F : ℝ × ℝ → M) (p v : ℝ × ℝ) : ℝ × ℝ :=
  let A := diskGram g F p (1, 0) (1, 0)
  let B := diskGram g F p (1, 0) (0, 1)
  let C := diskGram g F p (0, 1) (0, 1)
  let s := Real.sqrt (A * C - B ^ 2)
  ((A + s) * v.1 + B * v.2, B * v.1 + (C + s) * v.2)

theorem diskFrameVector_norm_sq {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1) (v : ℝ × ℝ) :
    (diskFrameVector g F p v).1 ^ 2 + (diskFrameVector g F p v).2 ^ 2 =
      (diskGram g F p (1, 0) (1, 0) + diskGram g F p (0, 1) (0, 1) +
        2 * Real.sqrt (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
          diskGram g F p (1, 0) (0, 1) ^ 2)) * diskGram g F p v v := by
  have hA := diskGram_pos g hF hp (v := (1, 0)) (by norm_num)
  have hdet := gram_det_pos_of_injective g _ (hF.2.2 p hp)
  have h := (positive_symmetric_metric_frame hA hdet).2.2.2 v.1 v.2
  rw [diskGram_expand g F p v]
  exact h

variable [IsManifold I ∞ M]
  (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
    (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))

include hg in
theorem contDiff_diskGram_circle {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    (v w : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun θ => diskGram g F (Real.cos θ, Real.sin θ) v w) := by
  have hc : ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞
      (fun θ => (Real.cos θ, Real.sin θ)) :=
    (Real.contDiff_cos.prodMk Real.contDiff_sin).contMDiff
  have hs := (contMDiffOn_diskGram g hg hF v w).comp_contMDiff hc (fun θ => by
    change Real.cos θ ^ 2 + Real.sin θ ^ 2 < 2
    nlinarith [Real.sin_sq_add_cos_sq θ])
  exact hs.contDiff

include hg in
set_option maxHeartbeats 20000000 in
/-- The actual frame induced by an admissible disk turns exactly once along
its boundary. This is independent of the background metric's curvature. -/
theorem diskFrameVector_boundary_turning {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) :
    let a := fun θ => (diskFrameVector g F (Real.cos θ, Real.sin θ)
      (-Real.sin θ, Real.cos θ)).1
    let b := fun θ => (diskFrameVector g F (Real.cos θ, Real.sin θ)
      (-Real.sin θ, Real.cos θ)).2
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (a θ * deriv b θ - b θ * deriv a θ) / (a θ ^ 2 + b θ ^ 2)) = 2 * Real.pi := by
  let A := fun θ => diskGram g F (Real.cos θ, Real.sin θ) (1, 0) (1, 0)
  let B := fun θ => diskGram g F (Real.cos θ, Real.sin θ) (1, 0) (0, 1)
  let C := fun θ => diskGram g F (Real.cos θ, Real.sin θ) (0, 1) (0, 1)
  let s := fun θ => Real.sqrt (A θ * C θ - B θ ^ 2)
  have hc (θ : ℝ) : Real.cos θ ^ 2 + Real.sin θ ^ 2 ≤ 1 :=
    (Real.cos_sq_add_sin_sq θ).le
  have hA : ContDiff ℝ ∞ A := contDiff_diskGram_circle g hg hF _ _
  have hB : ContDiff ℝ ∞ B := contDiff_diskGram_circle g hg hF _ _
  have hC : ContDiff ℝ ∞ C := contDiff_diskGram_circle g hg hF _ _
  have hAp (θ : ℝ) : 0 < A θ :=
    diskGram_pos g hF (hc θ) (v := (1, 0)) (by norm_num)
  have hdet (θ : ℝ) : 0 < A θ * C θ - B θ ^ 2 :=
    gram_det_pos_of_injective g _ (hF.2.2 _ (hc θ))
  have hs : ContDiff ℝ ∞ s := ((hA.mul hC).sub (hB.pow 2)).sqrt
    (fun θ => (hdet θ).ne')
  have heA : (A + s) (2 * Real.pi) = (A + s) 0 := by
    simp [A, B, C, s]
  have heB : B (2 * Real.pi) = B 0 := by simp [B]
  have heC : (C + s) (2 * Real.pi) = (C + s) 0 := by
    simp [A, B, C, s]
  exact integral_angularSpeed_symmetric_frame
    ((hA.add hs).of_le (by simp)) (hB.of_le (by simp)) ((hC.add hs).of_le (by simp))
    heA heB heC
    (fun θ _ => (positive_symmetric_metric_frame (hAp θ) (hdet θ)).2.1)
    (fun θ _ => (positive_symmetric_metric_frame (hAp θ) (hdet θ)).2.2.1)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
