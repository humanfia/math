import Mathlib
import ChallengeDeps

open Set Function Filter Metric Topology LeanEval.KnotTheory
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

/-- A chart of a smooth sheet, including a possible boundary. The allowed
plane parameters have unique derivatives even at their boundary. -/
structure DiskSheetChart (S : Set R3) where
  chart : OpenPartialHomeomorph R3 (ℂ × ℝ)
  forward : ContDiffOn ℝ ∞ chart chart.source
  backward : ContDiffOn ℝ ∞ chart.symm chart.target
  allowed : Set ℂ
  unique : UniqueDiffOn ℝ allowed
  member : ∀ x ∈ chart.source, x ∈ S ↔ (chart x).2 = 0 ∧ (chart x).1 ∈ allowed

private theorem inverse_chart_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : OpenPartialHomeomorph E F)
    (forward : ContDiffOn ℝ ∞ e e.source) (backward : ContDiffOn ℝ ∞ e.symm e.target)
    {x : E} (hx : x ∈ e.source) (v : E) :
    fderiv ℝ e.symm (e x) (fderiv ℝ e x v) = v := by
  have eq : e.symm ∘ e =ᶠ[𝓝 x] id := Filter.mem_of_superset (e.open_source.mem_nhds hx) fun y hy => e.left_inv hy
  have chain := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((backward.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp))
    ((forward.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)),fderiv_id] at chain
  exact DFunLike.congr_fun chain v

namespace DiskSheetChart

variable {S : Set R3} (D : DiskSheetChart S)

def height (x : R3) : ℝ := (D.chart x).2

def form (x : R3) : R3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ D.chart x)

theorem height_smooth : ContDiffOn ℝ ∞ D.height D.chart.source := D.forward.snd

theorem height_deriv {x : R3} (hx : x ∈ D.chart.source) : HasFDerivAt D.height (D.form x) x :=
  (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp x
    ((D.forward.contDiffAt (D.chart.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

theorem invert_deriv {x : R3} (hx : x ∈ D.chart.source) (v : R3) :
    fderiv ℝ D.chart.symm (D.chart x) (fderiv ℝ D.chart x v) = v :=
  inverse_chart_derivative D.chart D.forward D.backward hx v

theorem deriv_invert {x : R3} (hx : x ∈ D.chart.source) (v : ℂ × ℝ) :
    fderiv ℝ D.chart x (fderiv ℝ D.chart.symm (D.chart x) v) = v := by
  simpa only [OpenPartialHomeomorph.symm_symm,D.chart.left_inv hx] using
    inverse_chart_derivative D.chart.symm D.backward D.forward (D.chart.map_source hx) v

theorem form_surjective {x : R3} (hx : x ∈ D.chart.source) : Surjective (D.form x) := by
  intro t
  exact ⟨fderiv ℝ D.chart.symm (D.chart x) (0,t),congrArg Prod.snd (D.deriv_invert hx (0,t))⟩

theorem form_continuous : ContinuousOn D.form D.chart.source := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hc := ((D.height_smooth.contDiffAt (D.chart.open_source.mem_nhds hx)).continuousAt_fderiv (by simp))
  apply hc.congr_of_eventuallyEq
  exact Filter.mem_of_superset (D.chart.open_source.mem_nhds hx) fun y hy => (D.height_deriv hy).fderiv.symm

/-- At an edge point the half-plane still detects both tangent directions.
Consequently every smooth function vanishing on the sheet has differential
annihilating the tangent plane of this chart. -/
theorem tangent_le_kernel {x : R3} (hx : x ∈ D.chart.source) (xs : x ∈ S)
    {f : R3 → ℝ} (df : DifferentiableAt ℝ f x) (zero : ∀ᶠ y in 𝓝 x, y ∈ S → f y = 0) :
    (D.form x).ker ≤ (fderiv ℝ f x).ker := by
  let i := ContinuousLinearMap.inl ℝ ℂ ℝ
  let a := (D.chart x).1
  obtain ⟨hz,ha⟩ := (D.member x hx).mp xs
  have center : i a = D.chart x := Prod.ext rfl hz.symm
  have target : i a ∈ D.chart.target := center ▸ D.chart.map_source hx
  have base : D.chart.symm (i a) = x := center ▸ D.chart.left_inv hx
  have dback := ((D.backward.contDiffAt (D.chart.open_target.mem_nhds target)).differentiableAt (by simp)).hasFDerivAt
  have dp := dback.comp a i.hasFDerivAt
  have df' : DifferentiableAt ℝ f (D.chart.symm (i a)) := base ▸ df
  have dh := df'.hasFDerivAt.comp a dp
  have ev : ∀ᶠ u in 𝓝 a, i u ∈ D.chart.target := i.continuous.continuousAt (D.chart.open_target.mem_nhds target)
  have ev' : ∀ᶠ u in 𝓝 a, D.chart.symm (i u) ∈ S → f (D.chart.symm (i u)) = 0 :=
    dp.continuousAt (base ▸ zero)
  have agree : f ∘ D.chart.symm ∘ i =ᶠ[𝓝[D.allowed] a] (fun _ => 0) := by
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds,ev'.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hfu hua
    apply hfu
    apply (D.member _ (D.chart.map_target hu)).mpr
    rw [D.chart.right_inv hu]
    exact ⟨rfl,hua⟩
  have dz := (agree.hasFDerivWithinAt_iff_of_mem ha).mp dh.hasFDerivWithinAt
  have eq := (dz.fderivWithin (D.unique a ha)).symm.trans
    ((hasFDerivAt_const (0:ℝ) a).hasFDerivWithinAt.fderivWithin (D.unique a ha))
  intro w hw
  have last : (fderiv ℝ D.chart x w).2 = 0 := hw
  have back : i (fderiv ℝ D.chart x w).1 = fderiv ℝ D.chart x w := Prod.ext rfl last.symm
  have out := DFunLike.congr_fun eq (fderiv ℝ D.chart x w).1
  change fderiv ℝ f (D.chart.symm (i a)) (fderiv ℝ D.chart.symm (i a) (i (fderiv ℝ D.chart x w).1)) = 0 at out
  change fderiv ℝ f x w = 0
  simpa only [base,back,center,D.chart.left_inv hx,D.invert_deriv hx] using out

theorem common_kernel (G : DiskSheetChart S) {x : R3} (hx : x ∈ D.chart.source)
    (gx : x ∈ G.chart.source) (xs : x ∈ S) : (D.form x).ker = (G.form x).ker := by
  have one (A B : DiskSheetChart S) (ha : x ∈ A.chart.source) (hb : x ∈ B.chart.source) :
      (A.form x).ker ≤ (B.form x).ker := by
    rw [←(B.height_deriv hb).fderiv]
    apply A.tangent_le_kernel ha xs (B.height_deriv hb).differentiableAt
    exact Filter.mem_of_superset (B.chart.open_source.mem_nhds hb) fun y hy ys => ((B.member y hy).mp ys).1
  exact le_antisymm (one D G hx gx) (one G D gx hx)

end DiskSheetChart
end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
