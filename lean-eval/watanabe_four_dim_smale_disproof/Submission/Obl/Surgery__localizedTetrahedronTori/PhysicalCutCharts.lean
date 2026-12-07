import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalColorGeometry

/-! Residual stationary chart changes after dividing out a smooth reference
extension. Across the common edge the two residual permutations commute.
The raw flag is locally constant throughout every opposite room. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PairChoice RawAssembly PhysicalSurgerySystem Set Filter Topology
open Submission.Lib.TetrahedronIntegral
open scoped Manifold ContDiff
noncomputable section

variable (S : PhysicalSurgerySystem.System)

theorem compact_enlarged (i : Fin 4) (c : LeafColor) : IsCompact ((placed S i).enlarged c) := by
  rw [enlarged_eq]
  exact (DrilledPages.compact_piece ..).image (S.disk.chart i).continuous

theorem smooth_read_off {i : Fin 4} {c : LeafColor} {x : E} (hx : x ∉ (placed S i).enlarged c) :
    ContDiffAt ℝ ∞ (placed S i).read x := by
  obtain ⟨f,hf,h⟩ := (placed S i).complete c
  exact hf.contDiffAt.congr_of_eventuallyEq (h.eventuallyEq_of_mem ((compact_enlarged S i c).isClosed.isOpen_compl.mem_nhds hx))

theorem Selection.neighbor_germ (F : Selection S) (i : Fin 4) (c : LeafColor) {y : E}
    (hy : y ∈ neighbor S i c) :
    (fun z ↦ (F.flags i).val ((placed S i).read z)) =ᶠ[𝓝 y] fun _ ↦ c.bits := by
  have h := F.germ i c _ (Or.inr ⟨y,hy,rfl⟩)
  exact (smooth_read_off S (disjoint_left.mp (neighbor_disjoint S i c) hy)).continuousAt h

/-- The residual cut equals the inverse smooth reference extension after the true cut. -/
def residual (i : Fin 4) (c : LeafColor) := (placed S i).motion c.bits (true,0)

theorem residual_fixed (i : Fin 4) (c : LeafColor) {x : E} (hx : x ∉ (placed S i).enlarged c) :
    residual S i c x = x := by
  have h : c.protects c.bits.1 c.bits.2 := by cases c <;> first | rfl | exact Or.inl rfl
  exact (placed S i).keeps c c.bits h (true,0) x (Or.inr hx)

theorem residual_preserves (i : Fin 4) (c : LeafColor) {x : E} (hx : x ∈ (placed S i).enlarged c) :
    residual S i c x ∈ (placed S i).enlarged c := by
  by_contra h
  have he : residual S i c x = x := (residual S i c).injective (residual_fixed S i c h)
  rw [he] at h
  exact h hx

theorem residual_commute {i j : Fin 4} {c d : LeafColor}
    (hi : opposite i c = j) (hj : opposite j d = i) (x : E) :
    residual S i c (residual S j d x) = residual S j d (residual S i c x) := by
  have h := enlarged_disjoint S hi hj
  by_cases hx : x ∈ (placed S i).enlarged c
  · rw [residual_fixed S j d (disjoint_left.mp h hx),
      residual_fixed S j d (disjoint_left.mp h (residual_preserves S i c hx))]
  · by_cases hy : x ∈ (placed S j).enlarged d
    · rw [residual_fixed S i c hx,residual_fixed S i c (disjoint_right.mp h (residual_preserves S j d hy))]
    · simp only [residual_fixed S i c hx,residual_fixed S j d hy]

/-- The full physical single-switch coordinate is smooth after passing to
the residual coordinate. -/
def completion (i : Fin 4) (c : LeafColor) : E ≃ₘ[ℝ] E :=
  let e := chart S.stationary S.moving S.disk i
  (e.symm.trans (S.staticFamily.extMap c.bits.1 c.bits.2)).trans e

theorem read_placed (i : Fin 4) (x : E) : (placed S i).read x =
    chart S.stationary S.moving S.disk i ((localKernel S i).read ((chart S.stationary S.moving S.disk i).symm x)) := rfl

theorem motion_placed (i : Fin 4) (w : ℝ × ℝ) (t : Time) (x : E) : (placed S i).motion w t x =
    chart S.stationary S.moving S.disk i ((localKernel S i).motion w t ((chart S.stationary S.moving S.disk i).symm x)) := rfl

theorem completion_apply (i : Fin 4) (c : LeafColor) (x : E) :
    completion S i c x = chart S.stationary S.moving S.disk i (S.staticFamily.extMap c.bits.1 c.bits.2
      ((chart S.stationary S.moving S.disk i).symm x)) := rfl

theorem read_residual (i : Fin 4) (hi : i.val ≤ 1) (c : LeafColor) (x : E) :
    (placed S i).read x = completion S i c (residual S i c x) := by
  rw [read_placed,completion_apply,residual,motion_placed,Diffeomorph.symm_apply_apply]
  simp only [localKernel,hi,ite_true]
  let u := (chart S.stationary S.moving S.disk i).symm x
  have h : (static S.staticFamily).motion c.bits (true,0) u =
      (S.staticFamily.extMap c.bits.1 c.bits.2).symm (S.staticFamily.exterior u) := rfl
  rw [h,Diffeomorph.apply_symm_apply]
  rfl

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
