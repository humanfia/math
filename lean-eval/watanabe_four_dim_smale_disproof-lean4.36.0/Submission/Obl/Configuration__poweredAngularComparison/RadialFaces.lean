import Submission.Obl.Configuration__poweredAngularComparison.SimpleFaces
import Submission.Obl.Configuration__poweredAngularComparison.FaceNormal

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter Topology NormedSpace
open Submission.Lib TetrahedronIntegral AngularPairBoundary DiskGraphCalculus CubicalGraphStokes GraphCutoffFlux
open scoped ContDiff

noncomputable section

private theorem pin_closed (k : Fin 16) {z : Z} (hz : z ∈ box 3) : pin k z ∈ closedBox 3 := by
  have H := box_closed hz
  constructor
  · intro j
    change 0 ≤ pin k z j
    rw [pin_apply]
    split_ifs
    · exact le_rfl
    · exact H.1 j
  · intro j
    change pin k z j ≤ upper 3 j
    rw [pin_apply]
    split_ifs
    · exact (H.1 j).trans (H.2 j)
    · exact H.2 j

private theorem pin_simple (k : Fin 16) {z : Z} (hz : z ∈ box 3) : Simple k (scales (pin k z)) :=
  ⟨by simp [pinned_ratios],fun j h ↦ by simp [pinned_ratios,h,pos_scales hz]⟩

private theorem continuous_normal (B : OrderedGapStokes.Field) (hB : Continuous B) (i : Fin 19) :
    Continuous (normalCoefficients B i) := continuous_const.mul
  ((ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).continuous.comp hB)

private theorem normal_congr {A B : OrderedGapStokes.Field} (i : Fin 19) {z : Z} (h : A z = B z) :
    normalCoefficients A i z = normalCoefficients B i z := by simp only [normalCoefficients,h]

private theorem zero_on_closed_face (B : OrderedGapStokes.Field) (hB : Continuous B) (k : Fin 16)
    (h : ∀ y ∈ box 3, normalCoefficients B (k.natAdd 3) (pin k y) = 0) {z : Z}
    (hz : z ∈ closedBox 3) (hzero : scales z k = 0) : normalCoefficients B (k.natAdd 3) z = 0 := by
  let g := normalCoefficients B (k.natAdd 3)
  have hc : Continuous g := continuous_normal _ hB _
  have hn := extension_value (B := g ∘ pin k) (L := fun _ ↦ (0 : ℝ)) (T := fun _ ↦ (0 : ℝ)) (m := 3)
    hz (hc.comp (smooth_pin k).continuous).continuousAt continuousAt_const (fun {y} hy ↦ h y hy) Filter.EventuallyEq.rfl
  change g (pin k z) = 0 at hn
  rwa [pin_fixed hzero] at hn

private theorem canonical_zero {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}
    {O : OrderedGapStokes.Order} (F : EdgeExtensions (chartOrder O) A) (H : Traces p A K) :
    OrderedGapStokes.ZeroFaces O (assemble F.edge) := by
  intro k hk z hz hzero
  refine zero_on_closed_face (assemble F.edge) (smooth_assemble F.smooth).continuous k ?_ hz hzero
  intro y hy
  have hs := pin_simple k hy
  apply normalCoeff_zero (F := F.edge) hs.1
  exact simple_face_zero F H (pin_closed k hy) hs hk

theorem zero_radial_faces {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}
    (H : Traces p A K) (O : OrderedGapStokes.Order) (B : OrderedGapStokes.Field)
    (hB : OrderedGapStokes.Extends O (OrderedGapStokes.graph A) B) : OrderedGapStokes.ZeroFaces O B := by
  obtain ⟨F⟩ := edgeExtensions_nonempty (chartOrder O) H.toSmoothExterior
  intro k hk z hz hzero
  have hv := F.value H.toSmoothExterior hB hz
  rw [normal_congr (A := B) (B := assemble F.edge) (k.natAdd 3) hv]
  exact canonical_zero F H k hk z hz hzero

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
