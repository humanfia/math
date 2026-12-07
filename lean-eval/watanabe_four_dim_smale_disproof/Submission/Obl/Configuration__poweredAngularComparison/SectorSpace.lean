import Submission.Obl.Configuration__poweredAngularComparison.PhysicalTraces
import Submission.Obl.Configuration__poweredAngularComparison.ScaleLimits
import Submission.Obl.Configuration__poweredAngularComparison.ChartMeasure
import Mathlib.Geometry.Manifold.PartitionOfUnity

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter Topology NormedSpace
open Submission.Lib TetrahedronIntegral TetrahedronDegree
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff Manifold

noncomputable section

abbrev Z := Coords 19
def clock (z : Z) := front 3 z 0
def base (z : Z) : Base := (front 3 z 1,front 3 z 2)
abbrev scales : Z → Ratios := ratios 3

theorem smooth_clock : ContDiff ℝ ∞ clock := contDiff_apply ℝ _ _
theorem smooth_base : ContDiff ℝ ∞ base := (contDiff_apply ℝ _ _).prodMk (contDiff_apply ℝ _ _)
theorem smooth_scales : ContDiff ℝ ∞ scales := smooth_ratios 3

def closedBox (m : ℕ) := Icc (0 : Coords (m+16)) (upper m)

theorem closure_box (m : ℕ) : closure (box m) = closedBox m := by
  change closure (Set.pi univ (fun i ↦ Ioo 0 (upper m i))) = _
  rw [closure_pi_set]
  ext x
  have hp (i : Fin (m+16)) : 0 < upper m i := by
    cases i using Fin.addCases <;> simp [upper]
  simp only [closure_Ioo (hp _).ne,closedBox,Set.mem_pi,Set.mem_univ,true_implies,mem_Icc]
  exact forall_and

theorem closedBox_mem {m : ℕ} {z : Coords (m+16)} (h : z ∈ closedBox m) :
    (∀ i, front m z i ∈ Icc 0 1) ∧ ∀ i, ratios m z i ∈ Icc 0 2 := by
  constructor
  · intro i
    exact ⟨h.1 (i.castAdd 16),by simpa [front,upper] using h.2 (i.castAdd 16)⟩
  · intro i
    exact ⟨h.1 (i.natAdd m),by simpa [ratios,upper] using h.2 (i.natAdd m)⟩

theorem base_mem {z : Z} (h : z ∈ closedBox 3) : base z ∈ square :=
  ⟨(closedBox_mem h).1 1,(closedBox_mem h).1 2⟩
theorem scales_nonneg {z : Z} (h : z ∈ closedBox 3) (i : Fin 16) : 0 ≤ scales z i := ((closedBox_mem h).2 i).1
theorem pos_scales {z : Z} (h : z ∈ box 3) (i : Fin 16) : 0 < scales z i := ((mem_box.mp h).2 i).1
theorem box_closed {m : ℕ} : box m ⊆ closedBox m := (closure_box m) ▸ subset_closure

/-- Local form coefficients that agree on an open box admit a single C¹
extension when each point of its closure has a smooth representative. -/
theorem patch_box {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {A : Coords (m+16) → F} (hloc : ∀ x ∈ closedBox m, ∃ f : Coords (m+16) → F,
      ContDiffAt ℝ ∞ f x ∧ f =ᶠ[𝓝[box m] x] A) :
    ∃ B : Coords (m+16) → F, ContDiff ℝ 1 B ∧ EqOn B A (box m) := by
  classical
  let t (x : Coords (m+16)) : Set F := if x ∈ box m then {A x} else univ
  have ht (x) : Convex ℝ (t x) := by unfold t; split_ifs; exacts [convex_singleton _,convex_univ]
  obtain ⟨B,hB⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓘(ℝ, Coords (m+16))) (n := 1) ht (by
    intro x
    by_cases hx : x ∈ closedBox m
    · obtain ⟨f,hs,he⟩ := hloc x hx
      have h₁ := (hs.of_le (m := 1) (by simp)).eventually (by simp)
      have hh : ∀ᶠ y in 𝓝 x, y ∈ box m → f y = A y := eventually_nhdsWithin_iff.mp he
      let U := {y | ContDiffAt ℝ 1 f y ∧ (y ∈ box m → f y = A y)}
      exact ⟨U,h₁.and hh,f,contMDiffOn_iff_contDiffOn.mpr (fun y hy ↦ hy.1.contDiffWithinAt),
        fun y hy ↦ by by_cases h : y ∈ box m <;> simp [t,h,hy.2]⟩
    · have hO : (closedBox m)ᶜ ∈ 𝓝 x := isClosed_Icc.isOpen_compl.mem_nhds hx
      exact ⟨_,hO,fun _ ↦ (0 : F),contMDiffOn_const,fun y hy ↦ by
        have hn : y ∉ box m := fun h ↦ hy (box_closed h)
        simp [t,hn]⟩)
  refine ⟨B,contMDiff_iff_contDiff.mp B.contMDiff,fun x hx ↦ ?_⟩
  simpa [t,hx] using hB x

def rawPair (O : Order) (v w : Fin 5) (z : Z) : MovingPair :=
  (clock z,base z,position O v (scales z),position O w (scales z))

def finiteLift (O : Order) (v w : Fin 5) (z : Z) : Cylinder :=
  ((clock z,base z,radius O v w (scales z),normalize (unitVector O v w (scales z))),rationalPoint O v (scales z))

theorem smooth_rawPair (O : Order) (v w : Fin 5) {z : Z} (hs : ∀ i, 0 < scales z i) :
    ContDiffAt ℝ ∞ (rawPair O v w) z :=
  smooth_clock.contDiffAt.prodMk (smooth_base.contDiffAt.prodMk
    (((smoothAt_position O v hs).comp z smooth_scales.contDiffAt).prodMk
      ((smoothAt_position O w hs).comp z smooth_scales.contDiffAt)))

theorem smooth_finiteLift (O : Order) {v w : Fin 5} (hn : v ≠ w) {z : Z} (hs : ∀ i, 0 ≤ scales z i)
    (hv : denominator O 0 v (scales z) ≠ 0) (he : denominator O v w (scales z) ≠ 0) :
    ContDiffAt ℝ ∞ (finiteLift O v w) z := by
  have hU := ((smooth_unitVector O v w).comp smooth_scales).contDiffAt (x := z)
  have hnorm := (smooth_normalize (unitVector_ne O hn hs)).comp (f := unitVector O v w ∘ scales) z hU
  have hr := (smoothAt_radius O hn hs he).comp z smooth_scales.contDiffAt
  exact (smooth_clock.contDiffAt.prodMk (smooth_base.contDiffAt.prodMk (hr.prodMk hnorm))).prodMk
    ((smoothAt_rationalPoint O v hv).comp z smooth_scales.contDiffAt)

theorem lift_eq (O : Order) (v w : Fin 5) {z : Z} (hs : ∀ i, 0 < scales z i) :
    pairCylinder (rawPair O v w z) = finiteLift O v w z := by
  simp only [pairCylinder,pairModel,chartModel,pairPolar,rawPair,modelTime,finiteLift,
    norm_diff O v w hs,normalize_diff O v w hs,rationalPoint_eq O v hs]

theorem eventually_positive {z : Z} (hs : ∀ i, 0 < scales z i) :
    ∀ᶠ y in 𝓝 z, ∀ i, 0 < scales y i :=
  eventually_all.mpr fun i ↦ (((continuous_apply i).comp smooth_scales.continuous).continuousAt.eventually_const_lt (hs i))

variable {p : SmoothLoop} (G : DirectionMap p) (w : Propagator p)

def rawEdge (O : Order) (i j : Fin 5) := pull (rawPair O i j) (ClutchingCylinder.pairForm (physicalForm G w))
def finiteEdge (O : Order) (i j : Fin 5) := pull (finiteLift O i j) (symmetricForm G w)

theorem rawEdge_finite (O : Order) {i j : Fin 5} (hn : i ≠ j) {z : Z} (hs : ∀ k, 0 < scales z k) :
    rawEdge G w O i j z = finiteEdge G w O i j z := by
  let f := rawPair O i j
  have h := position_ne O hn hs
  change pull f _ z = _
  rw [pull_eq_of_value f (physicalForm_pair G w (z := f z) h),
    pull_compose _ ((smooth_rawPair O i j hs).differentiableAt (by simp)) ((smooth_pairCylinder (y := f z) h).differentiableAt (by simp))]
  have he : pairCylinder ∘ f =ᶠ[𝓝 z] finiteLift O i j := (eventually_positive hs).mono fun _ hy ↦ lift_eq O i j hy
  dsimp only [f] at he
  simp only [pull,finiteEdge,he.self_of_nhds,he.fderiv_eq]

theorem finiteEdge_smooth (O : Order) {i j : Fin 5} (hn : i ≠ j) {z : Z} (hz : z ∈ closedBox 3)
    (hi : denominator O 0 i (scales z) ≠ 0) (hj : denominator O 0 j (scales z) ≠ 0) :
    ContDiffAt ℝ ∞ (finiteEdge G w O i j) z := by
  have hs := scales_nonneg hz
  have hF := (symmetricForm_regular G w (z := finiteLift O i j z)
    ⟨base_mem hz,radius_nonneg O i j hs,(normalize_eq_zero_iff _).not.mpr (unitVector_ne O hn hs)⟩).1
  exact smoothAt_pull hF (smooth_finiteLift O hn hs hi (den_finite_anchored O hi hj))

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
