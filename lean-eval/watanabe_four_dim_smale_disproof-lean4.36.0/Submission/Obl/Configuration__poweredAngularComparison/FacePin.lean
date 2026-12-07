import Submission.Obl.Configuration__poweredAngularComparison.ChartExtension
import Submission.Obl.Configuration__poweredAngularComparison.CutScales

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter Topology NormedSpace
open Submission.Lib TetrahedronIntegral AngularPairBoundary DiskGraphCalculus CubicalGraphStokes GraphCutoffFlux
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

def pinMap (k : Fin 16) : Z →L[ℝ] Z := ContinuousLinearMap.pi fun j ↦
  if j = k.natAdd 3 then 0 else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 19 ↦ ℝ) j

def pin (k : Fin 16) : Z → Z := pinMap k

theorem pin_apply (k : Fin 16) (z : Z) (j : Fin 19) : pin k z j = if j = k.natAdd 3 then 0 else z j := by
  unfold pin pinMap
  rw [ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

theorem smooth_pin (k : Fin 16) : ContDiff ℝ ∞ (pin k) := (pinMap k).contDiff

theorem pin_fixed {k : Fin 16} {z : Z} (h : scales z k = 0) : pin k z = z := by
  ext j
  rw [pin_apply]
  split_ifs with he
  · subst j
    exact h.symm
  · rfl

theorem pinned_ratios (k : Fin 16) (z : Z) (j : Fin 16) : scales (pin k z) j = if j = k then 0 else scales z j := by
  have he : j.natAdd 3 = k.natAdd 3 ↔ j = k := by
    constructor
    · intro h
      apply Fin.ext
      have := congrArg Fin.val h
      change 3+j.val = 3+k.val at this
      omega
    · exact congrArg (Fin.natAdd 3)
  simp only [scales,ratios,pin_apply,he]

theorem simple_near {k : Fin 16} {z : Z} (hs : Simple k (scales z)) : ∀ᶠ y in 𝓝 z, Simple k (scales (pin k y)) := by
  have h (j : Fin 16) : ∀ᶠ y in 𝓝 z, j ≠ k → 0 < scales y j := by
    by_cases hj : j = k
    · simp [hj]
    · exact (((continuous_apply j).comp smooth_scales.continuous).continuousAt.eventually_const_lt (hs.2 j hj)).mono
        fun _ hy _ ↦ hy
  filter_upwards [eventually_all.mpr h] with y hy
  exact ⟨by simp [pinned_ratios],fun j hj ↦ by simpa [pinned_ratios,hj] using hy j hj⟩

def upperVertex (O : Order) (k : Fin 16) (i : Fin 4) (z : Z) := highPos O k i.succ (scales (pin k z))
def lowerVertex (O : Order) (k : Fin 16) (i : Fin 4) (z : Z) := lowPos O k i.succ (scales (pin k z))

theorem smooth_upperVertex (O : Order) {k : Fin 16} {z : Z} (hs : Simple k (scales z)) (i : Fin 4) :
    ContDiffAt ℝ ∞ (upperVertex O k i) z := by
  have hr : Simple k (scales (pin k z)) := by rwa [pin_fixed hs.1]
  exact (smoothAt_highPos O hr i.succ).comp (f := scales ∘ pin k) z (smooth_scales.comp (smooth_pin k)).contDiffAt

theorem smooth_lowerVertex (O : Order) {k : Fin 16} {z : Z} (hs : Simple k (scales z)) (i : Fin 4) :
    ContDiffAt ℝ ∞ (lowerVertex O k i) z := by
  have hr : Simple k (scales (pin k z)) := by rwa [pin_fixed hs.1]
  exact (smoothAt_lowPos O hr i.succ).comp (f := scales ∘ pin k) z (smooth_scales.comp (smooth_pin k)).contDiffAt

def pinnedTime (k : Fin 16) := clock ∘ pin k
def pinnedBase (k : Fin 16) := base ∘ pin k

theorem upperVertex_eq (O : Order) {k : Fin 16} {i j : Fin 4} (h : small O k i.succ j.succ) :
    upperVertex O k j = upperVertex O k i := funext fun _ ↦ highPos_eq O h _

theorem upperVertex_ne (O : Order) {k : Fin 16} {i j : Fin 4} (hn : i ≠ j) (h : ¬small O k i.succ j.succ)
    {z : Z} (hs : Simple k (scales z)) : upperVertex O k j z ≠ upperVertex O k i z := by
  change highPos O k j.succ (scales (pin k z)) ≠ highPos O k i.succ (scales (pin k z))
  rw [pin_fixed hs.1]
  exact fun he ↦ h ((highPos_eq_iff O (Fin.succ_injective _ |>.ne hn) hs).mp he)

theorem lowerVertex_ne (O : Order) {k : Fin 16} {i j : Fin 4} (hn : i ≠ j) (h : small O k i.succ j.succ)
    {z : Z} (hs : Simple k (scales z)) : lowerVertex O k j z ≠ lowerVertex O k i z := by
  intro he
  change lowPos O k j.succ (scales (pin k z)) = lowPos O k i.succ (scales (pin k z)) at he
  rw [pin_fixed hs.1] at he
  exact smul_ne_zero (cutScale_pos O hs i.succ j.succ).ne'
    (unitVector_ne O ((Fin.succ_injective _).ne hn) (simple_nonneg hs))
    ((lowPos_sub O hs h).symm.trans (sub_eq_zero.mpr he))

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
