import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.FrameCoordinates
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskCurvatureDensity
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskBoundaryFrame

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram SurfaceFrame)

lemma planar_coframe_determinant (a b : (ℝ × ℝ) →L[ℝ] ℝ) (v w : ℝ × ℝ) :
    a v * b w - a w * b v =
      (a (1, 0) * b (0, 1) - a (0, 1) * b (1, 0)) * (v.1 * w.2 - v.2 * w.1) := by
  have he (l : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) :
      l v = v.1 * l (1, 0) + v.2 * l (0, 1) := by
    have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) := by ext <;> simp
    calc
      _ = l (v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1)) := congrArg l hv
      _ = _ := by rw [map_add, map_smul, map_smul]; rfl
  rw [he a v, he a w, he b v, he b w]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable {φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞}
  {s : SurfaceFrame (I := I) φ.target}

set_option backward.isDefEq.respectTransparency false in
theorem IsSymmetricChartFrame.area_orientation_apply (hs : IsSymmetricChartFrame φ s)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) (v w : ℝ × ℝ) :
    inner ℝ (s.first (φ p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v) *
        inner ℝ (s.second (φ p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p w) -
      inner ℝ (s.first (φ p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p w) *
        inner ℝ (s.second (φ p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v) =
    Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
      diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
      diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2) *
        (v.1 * w.2 - v.2 * w.1) := by
  rw [← hs.area_orientation hp]
  exact planar_coframe_determinant
    ((innerSL ℝ (s.first (φ p))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p))
    ((innerSL ℝ (s.second (φ p))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p)) v w

set_option backward.isDefEq.respectTransparency false in
theorem IsSymmetricChartFrame.normal_coordinates (hs : IsSymmetricChartFrame φ s)
    (hdim : Module.finrank ℝ E = 2) {p : ℝ × ℝ} (hp : p ∈ φ.source)
    (v : ℝ × ℝ)
    (hort : diskGram (I := I) RiemannianBundle.g φ p v (-p.2, p.1) = 0)
    (hl : 0 < Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (-p.2, p.1) (-p.2, p.1)))
    (hflux : Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
      diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
      diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2) * (v.1 * p.1 + v.2 * p.2) =
      Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (-p.2, p.1) (-p.2, p.1))) :
    let L := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p
    let l := Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (-p.2, p.1) (-p.2, p.1))
    inner ℝ (s.first (φ p)) (L v) = inner ℝ (s.second (φ p)) (L (-p.2, p.1)) / l ∧
      inner ℝ (s.second (φ p)) (L v) = -inner ℝ (s.first (φ p)) (L (-p.2, p.1)) / l := by
  intro L l
  have hsq := Real.sq_sqrt (Real.sqrt_pos.mp hl).le
  have htt := (SurfaceFrame.inner_eq (s := s)) hdim (φ.map_source hp) (L (-p.2, p.1)) (L (-p.2, p.1))
  have hnt := (SurfaceFrame.inner_eq (s := s)) hdim (φ.map_source hp) (L v) (L (-p.2, p.1))
  have hdet := hs.area_orientation_apply hp v (-p.2, p.1)
  have hdet' : inner ℝ (s.first (φ p)) (L v) * inner ℝ (s.second (φ p)) (L (-p.2, p.1)) -
      inner ℝ (s.second (φ p)) (L v) * inner ℝ (s.first (φ p)) (L (-p.2, p.1)) = l := by
    calc
      _ = Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
          diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
          diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2) *
          (v.1 * p.1 + v.2 * p.2) := by convert hdet using 1 <;> ring
      _ = l := hflux
  apply oriented_normal_coordinates hl ?_ ?_ hdet'
  · change l ^ 2 = inner ℝ (L (-p.2, p.1)) (L (-p.2, p.1)) at hsq
    nlinarith [htt]
  · change inner ℝ (L v) (L (-p.2, p.1)) = 0 at hort
    nlinarith [hnt]

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
