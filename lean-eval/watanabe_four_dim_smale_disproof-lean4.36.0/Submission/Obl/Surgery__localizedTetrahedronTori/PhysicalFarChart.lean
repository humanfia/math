import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalFar
import Submission.Obl.Surgery__localizedTetrahedronTori.PairMapPolar
import Submission.Lib.FramedTorusCharts

/-! In smooth coordinates the physical exterior field is a slice of the
actual pair map at a single far partner. In particular no smoothness of
the transition through either stationary cut is needed in raw coordinates. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels.Selection
open PhysicalSurgerySystem PairMapPolar Set Filter Topology Function
open Submission.Lib TetrahedronIntegral
open scoped ContDiff

noncomputable section

variable {S : PhysicalSurgerySystem.System} (F : Selection S)
  (clock : Base → Fin 4 → Time) (read write : Base × E → E)

def coordPair (f : Base × E → E) (q : Base) (p : E × E) := (f (q,p.1),f (q,p.2))

def chartPair (z : PairChart) : E × E :=
  coordPair write z.1 (F.rawSystem.pair (clock z.1) (coordPair read z.1 z.2))

def chartFar (z : Base × E) : E := write (z.1,F.rawFar (clock z.1) (read z))

def FixedCollar (f : Base × E → E) : Prop := ∀ q (x : E), 1/2 < ‖x‖ → f (q,x) = x

variable {read write} (hr : FixedCollar read) (hw : FixedCollar write)
include hr hw in
theorem chartFar_fixed : FixedCollar (F.chartFar clock read write) := by
  intro q x hx
  unfold chartFar
  rw [hr _ _ hx,F.rawFar_collar (clock q) hx.le,hw _ _ hx]

include hr in
theorem chartPair_exterior : ∃ R > (1:ℝ), ∀ z : PairChart, R < max ‖z.2.1‖ ‖z.2.2‖ →
    F.chartPair clock read write z = coordPair (F.chartFar clock read write) z.1 z.2 := by
  obtain ⟨R,hR,h⟩ := F.exterior_pair
  refine ⟨R,hR,fun z hz ↦ ?_⟩
  have hc : R < max ‖read (z.1,z.2.1)‖ ‖read (z.1,z.2.2)‖ := by
    rcases lt_max_iff.mp hz with a | a
    · rw [hr z.1 z.2.1 (by linarith)]
      exact a.trans_le (le_max_left ..)
    · rw [hr z.1 z.2.2 (by linarith)]
      exact a.trans_le (le_max_right ..)
  exact congrArg (coordPair write z.1) (h (clock z.1) (coordPair read z.1 z.2) hc)

include hr hw in
theorem chartPair_fixed (q : Base) (x y : E) (hx : 1/2 < ‖x‖) (hy : 1/2 < ‖y‖) :
    F.chartPair clock read write (q,x,y) = (x,y) := by
  simp only [chartPair,coordPair,RawAssembly.System.pair]
  rw [hr q x hx,hr q y hy,F.point_collar (clock q) hx.le y,F.point_collar (clock q) hy.le x,hw q x hx,hw q y hy]

include hr in
theorem smooth_chartFar (hs : ContDiff ℝ ∞ (F.chartPair clock read write)) :
    ContDiff ℝ ∞ (F.chartFar clock read write) := by
  obtain ⟨R,hR,h⟩ := F.chartPair_exterior clock (write := write) hr
  obtain ⟨a,ha⟩ := exists_norm_eq E (show 0 ≤ R + 1 by linarith)
  let ins (v : Base × E) : PairChart := (v.1,v.2,a)
  have hi : ContDiff ℝ ∞ ins := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have eq : F.chartFar clock read write = Prod.fst ∘ F.chartPair clock read write ∘ ins := by
    funext v
    have hv : R < max ‖v.2‖ ‖a‖ := lt_max_of_lt_right (by linarith)
    exact (congrArg Prod.fst (h (ins v) hv)).symm
  rw [eq]
  exact contDiff_fst.comp (hs.comp hi)

include hr hw in
theorem normal_collar (hs : ContDiff ℝ ∞ (F.chartPair clock read write))
    (q : Base) {x : E} (hx : 1/2 < ‖x‖) :
    normal (F.chartPair clock read write) (q,x) = ContinuousLinearMap.id ℝ E := by
  rw [normal_slice hs q x]
  have h : (fun y ↦ gap (F.chartPair clock read write) (q,x,y)) =ᶠ[𝓝 x] fun y ↦ y-x := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1/2:ℝ))) (continuous_norm (E := E))).mem_nhds hx] with y hy
    unfold gap
    rw [F.chartPair_fixed clock hr hw q x y hx hy]
  rw [h.fderiv_eq]
  exact ((hasFDerivAt_id x).sub_const x).fderiv

include hr in
theorem exterior_angular (hs : ContDiff ℝ ∞ (F.chartPair clock read write))
    (hd : ∀ z : PairChart, z.2.1 ≠ z.2.2 → (F.chartPair clock read write z).1 ≠
      (F.chartPair clock read write z).2) :
    ∃ R > (1:ℝ), ∀ z : PairChart, z.2.1 ≠ z.2.2 → R < max ‖z.2.1‖ ‖z.2.2‖ →
      interior (angular (F.chartPair clock read write)) z =
        pull (FramedTorusCharts.chord (F.chartFar clock read write)) DiskAngular.normalizedAngular z := by
  obtain ⟨R,hR,h⟩ := F.chartPair_exterior clock (write := write) hr
  refine ⟨R,hR,fun z hn he ↦ ?_⟩
  rw [interior_angular hs (fun _ _ ↦ rfl) hd hn]
  apply map_germ
  have hc : Continuous (fun z : PairChart ↦ max ‖z.2.1‖ ‖z.2.2‖) :=
    (continuous_fst.comp continuous_snd).norm.max (continuous_snd.comp continuous_snd).norm
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds he] with w hw'
  exact congrArg (fun v : E × E ↦ v.2 - v.1) (h w hw')

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels.Selection
