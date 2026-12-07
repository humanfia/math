import Submission.Obl.Configuration__poweredAngularComparison.DirectionForm

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral
open Submission.Obl.Configuration__existsClutchingPropagator Filter Topology
open scoped ContDiff

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def timeDifference (d : ℕ) (a b : X → ℝ) (u : X → E) : ThreeForm X :=
  directionForm d a u - directionForm d b u

theorem timeDifference_near_zero (d : ℕ) {a b : X → ℝ} (u : X → E) {x : X} (he : a =ᶠ[𝓝 x] b) :
    timeDifference d a b u =ᶠ[𝓝 x] 0 := by
  filter_upwards [he.eventually_nhds] with y hy
  exact sub_eq_zero.mpr (directionForm_times_eq d u hy)

theorem timeDifference_regular (d : ℕ) {a b : X → ℝ} {u : X → E} {x : X}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hu : (ContDiffAt ℝ ∞ u x ∧ u x ≠ 0) ∨ a =ᶠ[𝓝 x] b) :
    ContDiffAt ℝ ∞ (timeDifference d a b u) x ∧ extDeriv (timeDifference d a b u) x = 0 := by
  rcases hu with ⟨hs,hn⟩ | he
  · obtain ⟨h₁,hd₁⟩ := directionForm_regular d ha hs hn
    obtain ⟨h₂,hd₂⟩ := directionForm_regular d hb hs hn
    exact ⟨h₁.sub h₂,closed_sub (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)) hd₁ hd₂⟩
  · have hz := timeDifference_near_zero d u he
    exact ⟨contDiffAt_const.congr_of_eventuallyEq hz, hz.extDeriv_eq.trans (by
      simp [extDeriv,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply])⟩

theorem pull_timeDifference (d : ℕ) {f : Y → X} {a b : X → ℝ} {u : X → E} {y : Y}
    (hf : DifferentiableAt ℝ f y) (ha : ContDiffAt ℝ ∞ a (f y)) (hb : ContDiffAt ℝ ∞ b (f y))
    (hu : (ContDiffAt ℝ ∞ u (f y) ∧ u (f y) ≠ 0) ∨ a =ᶠ[𝓝 (f y)] b) :
    pull f (timeDifference d a b u) y = timeDifference d (a ∘ f) (b ∘ f) (u ∘ f) y := by
  rcases hu with ⟨hs,hn⟩ | he
  · change pull f (fun z ↦ directionForm d a u z - directionForm d b u z) y = _
    rw [pull_sub, pull_directionForm d hf ha hs hn, pull_directionForm d hf hb hs hn]
    rfl
  · have he' := he.comp_tendsto hf.continuousAt
    unfold pull
    rw [(timeDifference_near_zero d u he).self_of_nhds,
      (timeDifference_near_zero d (u ∘ f) he').self_of_nhds]
    ext1
    rfl

/-- The local direction is followed up to the intermediate time, and the
exterior direction from the intermediate time to the final time. -/
def changeOfAngle (d : ℕ) (t m : X → ℝ) (localDir exteriorDir : X → E) : ThreeForm X :=
  timeDifference d m (fun _ ↦ 0) localDir + timeDifference d t m exteriorDir

theorem changeOfAngle_regular (d : ℕ) {t m : X → ℝ} {v e : X → E} {x : X} (ht : ContDiffAt ℝ ∞ t x)
    (hm : ContDiffAt ℝ ∞ m x) (hv : ContDiffAt ℝ ∞ v x) (hn : v x ≠ 0)
    (he : (ContDiffAt ℝ ∞ e x ∧ e x ≠ 0) ∨ t =ᶠ[𝓝 x] m) :
    ContDiffAt ℝ ∞ (changeOfAngle d t m v e) x ∧ extDeriv (changeOfAngle d t m v e) x = 0 := by
  obtain ⟨hs,hd⟩ := timeDifference_regular d hm (b := fun _ ↦ 0) contDiffAt_const (Or.inl ⟨hv,hn⟩)
  obtain ⟨hs',hd'⟩ := timeDifference_regular d ht hm he
  exact ⟨hs.add hs',(extDeriv_add (hs.differentiableAt (by simp))
    (hs'.differentiableAt (by simp))).trans (by rw [hd,hd',add_zero])⟩

theorem pull_changeOfAngle (d : ℕ) {f : Y → X} {t m : X → ℝ} {v e : X → E} {y : Y}
    (hf : DifferentiableAt ℝ f y) (ht : ContDiffAt ℝ ∞ t (f y)) (hm : ContDiffAt ℝ ∞ m (f y))
    (hv : ContDiffAt ℝ ∞ v (f y)) (hn : v (f y) ≠ 0)
    (he : (ContDiffAt ℝ ∞ e (f y) ∧ e (f y) ≠ 0) ∨ t =ᶠ[𝓝 (f y)] m) :
    pull f (changeOfAngle d t m v e) y =
      changeOfAngle d (t ∘ f) (m ∘ f) (v ∘ f) (e ∘ f) y := by
  change pull f (fun z ↦ timeDifference d m _ v z + timeDifference d t m e z) y = _
  rw [pull_add, pull_timeDifference d hf hm (b := fun _ ↦ 0) contDiffAt_const (Or.inl ⟨hv,hn⟩),
    pull_timeDifference d hf ht hm he]
  rfl

theorem changeOfAngle_short (d : ℕ) {t m : X → ℝ} (v e : X → E) {x : X} (h : m =ᶠ[𝓝 x] t) :
    changeOfAngle d t m v e x = timeDifference d t (fun _ ↦ 0) v x := by
  simp only [changeOfAngle, timeDifference, Pi.add_apply, Pi.sub_apply]
  rw [directionForm_times_eq d v h, directionForm_times_eq d e h]
  abel

theorem changeOfAngle_long (d : ℕ) {t m : X → ℝ} (v e : X → E) {x : X} (h : m =ᶠ[𝓝 x] fun _ ↦ 0) :
    changeOfAngle d t m v e x = timeDifference d t (fun _ ↦ 0) e x := by
  simp only [changeOfAngle, timeDifference, Pi.add_apply, Pi.sub_apply]
  rw [directionForm_times_eq d v h, directionForm_times_eq d e h]
  abel

theorem changeOfAngle_agree (d : ℕ) {t m : X → ℝ} {v e : X → E} {x : X} {S : Set X}
    (hx : x ∈ S) (hU : UniqueDiffWithinAt ℝ S x) (ht : ContDiffAt ℝ ∞ t x)
    (hm : ContDiffAt ℝ ∞ m x) (hv : ContDiffAt ℝ ∞ v x) (he : ContDiffAt ℝ ∞ e x)
    (hn : v x ≠ 0) (hn' : e x ≠ 0) (h : (NormedSpace.normalize ∘ v) =ᶠ[𝓝[S] x] (NormedSpace.normalize ∘ e)) :
    changeOfAngle d t m v e x = timeDifference d t (fun _ ↦ 0) e x := by
  simp only [changeOfAngle, timeDifference, Pi.add_apply, Pi.sub_apply]
  rw [directionForm_congr d hx hU hm hm hv he hn hn' Filter.EventuallyEq.rfl h,
      directionForm_congr d hx hU (a := fun _ ↦ 0) contDiffAt_const contDiffAt_const hv he hn hn' Filter.EventuallyEq.rfl h]
  abel

end
end Submission.Obl.Configuration__poweredAngularComparison
