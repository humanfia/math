import Mathlib

-- Adapted from: here:o017

/-! # Smooth manifolds from local hypersurface charts -/

namespace Submission.Lib.SmoothZeroSurface

open Set Filter Function Topology
open scoped Manifold ContDiff Topology

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Ambient smooth coordinates in which the subset is the zero slice. -/
structure SliceChart (I : ModelWithCorners ℝ E H) (S : Set M) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] where
  e : OpenPartialHomeomorph M (ℝ × P)
  smooth : ContMDiffOn I 𝓘(ℝ, ℝ × P) ∞ e e.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, ℝ × P) I ∞ e.symm e.target
  zero : ∀ y ∈ e.source, y ∈ S ↔ (e y).1 = 0

namespace SliceChart
variable {S : Set M} (D : SliceChart I S P)

private noncomputable def fromPlane (x : S) (v : P) : S := by
  classical
  exact if h : (0, v) ∈ D.e.target then
    ⟨D.e.symm (0, v), (D.zero _ (D.e.map_target h)).2 (by rw [D.e.right_inv h])⟩ else x

private theorem fromPlane_val (x : S) {v : P} (h : (0, v) ∈ D.e.target) :
    (D.fromPlane x v : M) = D.e.symm (0, v) := by simp [fromPlane, h]

/-- Restriction of an ambient slice chart to the subset with its induced topology. -/
noncomputable def toChart (x : S) : OpenPartialHomeomorph S P where
  toFun y := (D.e y.1).2
  invFun := D.fromPlane x
  source := Subtype.val ⁻¹' D.e.source
  target := (fun v : P => ((0 : ℝ), v)) ⁻¹' D.e.target
  map_source' y hy := by
    have he := D.e.map_source hy
    have h := (D.zero _ hy).1 y.2
    simpa [← h] using he
  map_target' v hv := by
    change (D.fromPlane x v : M) ∈ D.e.source
    rw [D.fromPlane_val x hv]
    exact D.e.map_target hv
  left_inv' y hy := by
    have h : (0, (D.e y.1).2) = D.e y.1 := by exact Prod.ext ((D.zero _ hy).1 y.2).symm rfl
    have hm : (0, (D.e y.1).2) ∈ D.e.target := h ▸ D.e.map_source hy
    apply Subtype.ext
    rw [D.fromPlane_val x hm, h, D.e.left_inv hy]
  right_inv' v hv := by rw [D.fromPlane_val x hv, D.e.right_inv hv]
  open_source := D.e.open_source.preimage continuous_subtype_val
  open_target := D.e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := (D.e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).snd
  continuousOn_invFun := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (D.e.symm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => h)).congr (fun v hv => D.fromPlane_val x hv)

theorem toChart_symm_val (x : S) {v : P} (h : v ∈ (D.toChart x).target) :
    ((D.toChart x).symm v : M) = D.e.symm (0, v) := D.fromPlane_val x h

private theorem smooth_transition (D' : SliceChart I S P) (x x' : S) :
    ContDiffOn ℝ ∞ ((D.toChart x).symm.trans (D'.toChart x'))
      ((D.toChart x).symm.trans (D'.toChart x')).source := by
  let s := ((D.toChart x).symm.trans (D'.toChart x')).source
  have hin : MapsTo (fun v : P => ((0 : ℝ), v)) s D.e.target := fun _ hv => hv.1
  have hout : MapsTo (fun v : P => D.e.symm (0, v)) s D'.e.source := fun v hv => by
    change D.e.symm (0, v) ∈ D'.e.source
    rw [← D.toChart_symm_val x hv.1]
    exact hv.2
  have hc := D.smooth_symm.comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun v : P => ((0 : ℝ), v))).contMDiff.contMDiffOn hin
  have h := (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := P)).contMDiff.comp_contMDiffOn
    (D'.smooth.comp hc hout)
  apply h.contDiffOn.congr
  intro v hv
  change (D'.e ((D.toChart x).symm v : M)).2 = (D'.e (D.e.symm (0, v))).2
  rw [D.toChart_symm_val x hv.1]

end SliceChart

/-- Ambient smooth zero-slice charts endow a subset with a smooth structure for which
its inclusion is a smooth immersion. -/
theorem smooth_structure_of_slice_charts {S : Set M} (D : (x : S) → SliceChart I S P)
    (hx : ∀ x : S, x.1 ∈ (D x).e.source) :
    ∃ (_ : ChartedSpace P S) (_ : IsManifold 𝓘(ℝ, P) ∞ S),
      ContMDiff 𝓘(ℝ, P) I ∞ (Subtype.val : S → M) ∧
      ∀ x, Injective (mfderiv 𝓘(ℝ, P) I (Subtype.val : S → M) x) := by
  classical
  let T (x : S) := (D x).toChart x
  let C : ChartedSpace P S := ⟨range T, T, fun x => hx x, fun x => mem_range_self x⟩
  let : ChartedSpace P S := C
  have hG : HasGroupoid S (contDiffGroupoid ∞ 𝓘(ℝ, P)) := by
    constructor
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simpa only [contDiffPregroupoid, mfld_simps] using
      And.intro ((D x).smooth_transition (D y) x y) ((D y).smooth_transition (D x) y x)
  have hman : IsManifold 𝓘(ℝ, P) ∞ S := @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ _ hG
  have smooth : ContMDiff 𝓘(ℝ, P) I ∞ (Subtype.val : S → M) := by
    intro x
    have hT : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, P) ∞ (T x) x := (contMDiffOn_chart (I := 𝓘(ℝ, P))
      (x := x)).contMDiffAt ((T x).open_source.mem_nhds (hx x))
    have hpair := (contMDiffAt_const (c := (0 : ℝ))).prodMk_space hT
    have hzero y (hy : y ∈ (T x).source) : (0, T x y) = (D x).e y.1 :=
      Prod.ext ((D x).zero _ hy |>.mp y.2).symm rfl
    have htx : (0, T x x) ∈ (D x).e.target := hzero x (hx x) ▸ (D x).e.map_source (hx x)
    apply (((D x).smooth_symm.contMDiffAt ((D x).e.open_target.mem_nhds htx)).comp x hpair).congr_of_eventuallyEq
    filter_upwards [(T x).open_source.eventually_mem (show x ∈ (T x).source from hx x)] with y hy
    exact ((congrArg (D x).e.symm (hzero y hy)).trans ((D x).e.left_inv hy)).symm
  refine ⟨C, hman, smooth, fun x v w hvw => ?_⟩
  let g (y : M) := ((D x).e y).2
  have hg : ContMDiffAt I 𝓘(ℝ, P) ∞ g x.1 :=
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := P)).contMDiff.contMDiffAt.comp x.1
      ((D x).smooth.contMDiffAt ((D x).e.open_source.mem_nhds (hx x)))
  apply (mdifferentiable_chart (I := 𝓘(ℝ, P)) x).mfderiv_injective (x := x) (hx x)
  change mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) (g ∘ Subtype.val) x v = mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) (g ∘ Subtype.val) x w
  rw [mfderiv_comp x (hg.mdifferentiableAt (by simp)) (smooth x |>.mdifferentiableAt (by simp))]
  exact congrArg (mfderiv I 𝓘(ℝ, P) g x.1) hvw

end Submission.Lib.SmoothZeroSurface
