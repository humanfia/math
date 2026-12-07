import Submission.Obl.Configuration__poweredAngularComparison.SectorExterior
import Submission.Lib.AngularPairBoundary

namespace Submission.Obl.Configuration__poweredAngularComparison

open Set Filter Topology NormedSpace
open Submission.Lib TetrahedronIntegral TetrahedronDegree AngularPairBoundary
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem args_smooth {a : X → ℝ} {v : X → E} {x : X} (ha : ContDiffAt ℝ ∞ a x)
    (hv : ContDiffAt ℝ ∞ v x) (hn : v x ≠ 0) : ContDiffAt ℝ ∞ (directionArguments a v) x :=
  ha.prodMk ((smooth_normalize hn).comp x hv)

theorem pull_movingAngle (K : ThreeForm (ℝ × E)) {f : Y → X} {a : X → ℝ} {v : X → E} {y : Y}
    (hf : DifferentiableAt ℝ f y) (ha : ContDiffAt ℝ ∞ a (f y)) (hv : ContDiffAt ℝ ∞ v (f y))
    (hn : v (f y) ≠ 0) : pull f (angular K a v) y = angular K (a ∘ f) (v ∘ f) y := by
  change pull f (fun x ↦ (1/2 : ℝ) • (pull (directionArguments a v) K x +
    pull (directionArguments a (fun t ↦ -v t)) K x)) y = _
  rw [pull_smul,pull_add,pull_compose _ hf ((args_smooth ha hv hn).differentiableAt (by simp)),
    pull_compose _ hf ((args_smooth ha hv.neg (neg_ne_zero.mpr hn)).differentiableAt (by simp))]
  rfl

theorem movingAngle_eq (K : ThreeForm (ℝ × E)) (a : X → ℝ) {v w : X → E} {x : X}
    (h : (NormedSpace.normalize ∘ v) =ᶠ[𝓝 x] NormedSpace.normalize ∘ w) : angular K a v x = angular K a w x := by
  have h₁ : directionArguments a v =ᶠ[𝓝 x] directionArguments a w := h.mono fun y hy ↦ Prod.ext rfl hy
  have h₂ : directionArguments a (fun y ↦ -v y) =ᶠ[𝓝 x] directionArguments a (fun y ↦ -w y) := by
    filter_upwards [h] with y hy
    apply Prod.ext (by rfl)
    simpa only [directionArguments,normalize_neg,Function.comp_apply] using congrArg Neg.neg hy
  change (1/2 : ℝ) • (pull (directionArguments a v) K x + pull (directionArguments a (fun y ↦ -v y)) K x) = _
  rw [pull_germ h₁,pull_germ h₂]
  rfl

theorem movingAngle_neg (K : ThreeForm (ℝ × E)) (a : X → ℝ) (v : X → E) :
    angular K a (fun y ↦ -v y) = angular K a v := by
  funext x
  simp only [angular,Pi.smul_apply,Pi.add_apply,neg_neg,add_comm]

theorem smooth_movingAngle {K : ThreeForm (ℝ × E)} {a : X → ℝ} {v : X → E} {x : X}
    (ha : ContDiffAt ℝ ∞ a x) (hv : ContDiffAt ℝ ∞ v x) (hn : v x ≠ 0)
    (hK : ∀ u : E, ‖u‖ = 1 → ContDiffAt ℝ ∞ K (a x,u)) : ContDiffAt ℝ ∞ (angular K a v) x := by
  have H {r : X → E} (hs : ContDiffAt ℝ ∞ r x) (hr : r x ≠ 0) :
      ContDiffAt ℝ ∞ (pull (directionArguments a r) K) x :=
    smoothAt_pull (hK _ (norm_normalize hr)) (args_smooth ha hs hr)
  exact contDiffAt_const.smul ((H hv hn).add (H hv.neg (neg_ne_zero.mpr hn)))

namespace GapSector

variable {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}

def polarSector (O : Order) (v w : Fin 5) (z : Z) : ℝ × PolarChart :=
  (clock z,base z,rationalPoint O v (scales z),radius O v w (scales z),normalize (unitVector O v w (scales z)))

def edgePull (O : Order) (i j : Fin 5) (A : ThreeForm (ℝ × PolarChart)) :=
  pull (rawPair O i j) (ClutchingCylinder.pairForm A)

theorem smooth_polarSector (O : Order) {i j : Fin 5} (hn : i ≠ j) {z : Z} (hc : z ∈ closedBox 3)
    (hi : ¬pole O i z) (hj : ¬pole O j z) : ContDiffAt ℝ ∞ (polarSector O i j) z := by
  let reorder (y : Cylinder) : ℝ × PolarChart := (y.1.1,y.1.2.1,y.2,y.1.2.2.1,y.1.2.2.2)
  have h : ContDiff ℝ ∞ reorder := by unfold reorder; fun_prop
  exact h.contDiffAt.comp z (smooth_finiteLift O hn (scales_nonneg hc) hi (den_finite_anchored O hi hj))

theorem edgePull_finite (O : Order) (i j : Fin 5) (hn : i ≠ j) {z : Z} (hs : ∀ k, 0 < scales z k) :
    edgePull O i j A z = pull (polarSector O i j) A z := by
  change pull (rawPair O i j) (pull pairLift A) z = _
  rw [pull_compose _ ((smooth_rawPair O i j hs).differentiableAt (by simp))
    ((smooth_pairLift (y := rawPair O i j z) (position_ne O hn hs)).differentiableAt (by simp))]
  apply pull_germ
  filter_upwards [eventually_positive hs] with y hy
  simp only [Function.comp_apply,rawPair,pairLift,pairPolar,polarSector,rationalPoint_eq O i hy,
    norm_diff O i j hy,normalize_diff O i j hy]

theorem angular_far_germ (H : SmoothExterior p A K) (O : Order) {c : Z} (hc : c ∈ closedBox 3) {i j : Fin 5}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (h : pole O i c ∨ pole O j c) :
    edgePull O i j A =ᶠ[𝓝[box 3] c] angular K clock (farVector p O c i j) := by
  obtain ⟨R,hR,HE⟩ := H.exterior
  have hfar : ∀ᶠ z in 𝓝 c, z ∈ box 3 → R < max ‖position O i (scales z)‖ ‖position O j (scales z)‖ := by
    rcases h with hp | hp
    · filter_upwards [smooth_scales.continuous.continuousAt.eventually (escape_norm O hi hp R)] with y hy hb
      exact lt_max_of_lt_left (hy (pos_scales hb))
    · filter_upwards [smooth_scales.continuous.continuousAt.eventually (escape_norm O hj hp R)] with y hy hb
      exact lt_max_of_lt_right (hy (pos_scales hb))
  have hne := (smooth_farVector p O c i j).continuousAt.eventually_ne (farVector_ne p O hc hij h)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hfar,eventually_eventually_nhds.mpr (actual_farVector p O hi hj h),hne] with z hz hA hnon hbox
  have hs := pos_scales hbox
  have ht := (closedBox_mem (box_closed hbox)).1 0
  have Hval := HE (rawPair O i j z) ht (base_mem (box_closed hbox)) (position_ne O hij hs) (hz hbox)
  have hn : exteriorDifference p (rawPair O i j z).2 ≠ 0 :=
    (hA.self_of_nhds hbox) ▸ smul_ne_zero (level_pos hs _ _).ne' hnon
  rw [edgePull,pull_eq_of_value (rawPair O i j) Hval,pull_movingAngle K
    ((smooth_rawPair O i j hs).differentiableAt (by simp)) contDiffAt_fst ((smooth_exteriorDifference p).comp contDiff_snd).contDiffAt hn]
  apply movingAngle_eq
  filter_upwards [hA,(box_isOpen 3).mem_nhds hbox] with y hy hby
  exact (congrArg NormedSpace.normalize (hy hby)).trans (normalize_smul_of_pos (level_pos (pos_scales hby) _ _) _)

theorem exists_edgeExtension (H : SmoothExterior p A K) (O : Order) {i j : Fin 5}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    ∃ B : ThreeForm Z, ContDiff ℝ 1 B ∧ EqOn B (edgePull O i j A) (box 3) := by
  apply patch_box
  intro z hz
  by_cases h : pole O i z ∨ pole O j z
  · exact ⟨angular K clock (farVector p O z i j),
      smooth_movingAngle smooth_clock.contDiffAt (smooth_farVector p O z i j) (farVector_ne p O hz hij h)
        (H.smooth_angular _ ((closedBox_mem hz).1 0)),
      (angular_far_germ H O hz hi hj hij h).symm⟩
  · refine ⟨pull (polarSector O i j) A,smoothAt_pull
      (H.smooth _ ((closedBox_mem hz).1 0) _ (base_mem hz) (radius_nonneg O i j (scales_nonneg hz))
        (norm_normalize (unitVector_ne O hij (scales_nonneg hz))))
      (smooth_polarSector O hij hz (fun hh ↦ h (Or.inl hh)) (fun hh ↦ h (Or.inr hh))),?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (edgePull_finite O i j hij (pos_scales hy)).symm

theorem extension_value {F : Type*} [NormedAddCommGroup F] {m : ℕ} {B L T : Coords (m+16) → F} {z : Coords (m+16)}
    (hz : z ∈ closedBox m) (hB : ContinuousAt B z) (hL : ContinuousAt L z) (hBT : EqOn B T (box m))
    (hLT : L =ᶠ[𝓝[box m] z] T) : B z = L z := by
  have hz' : z ∈ closure (box m) := (closure_box m).symm ▸ hz
  have := mem_closure_iff_nhdsWithin_neBot.mp hz'
  have h : B =ᶠ[𝓝[box m] z] L := by
    filter_upwards [self_mem_nhdsWithin,hLT] with y hy he
    exact (hBT hy).trans he.symm
  exact tendsto_nhds_unique ((hB.tendsto.mono_left nhdsWithin_le_nhds).congr' h) hL.continuousWithinAt

end GapSector
end
end Submission.Obl.Configuration__poweredAngularComparison
