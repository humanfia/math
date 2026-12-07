import Submission.Lib.BandedUnlink
import Submission.Obl.Piccirillo__matchSplitRims.Parameters

namespace Submission.Obl.Piccirillo__bandedUnlinkOfHandleMovie

open LeanEval.KnotTheory Function Set
open Submission.Lib.RibbonSurface Submission.Lib.RibbonBoundary Submission.Lib.BandedUnlink
open Submission.Obl.Piccirillo__matchSplitRims (unitCircle_range unitCircle_simpleLoop)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk (unitVec_reg)
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
open scoped ContDiff

/-- Used only on the domain circle, to reverse the inner clocks. -/
private def flip (p : Plane) : Plane := (p.1,-p.2)

private theorem flip_flip (p : Plane) : flip (flip p) = p := by simp [flip]

private theorem flip_circle {p : Plane} (hp : p ∈ circle1) : flip p ∈ circle1 := by
  change p.1 ^ 2 + (-p.2) ^ 2 = 1
  simpa using (show p.1 ^ 2 + p.2 ^ 2 = 1 from hp)

private noncomputable def chart {d : ℕ} : Option (Fin d) → Plane → Plane
  | none => id
  | some i => hole i ∘ flip

private theorem chart_smooth {d : ℕ} (i : Option (Fin d)) : ContDiff ℝ ∞ (chart i) := by
  cases i with
  | none => exact contDiff_id
  | some i => exact (hole_smooth i).comp (contDiff_fst.prodMk contDiff_snd.neg)

private theorem chart_regular {d : ℕ} (i : Option (Fin d)) (p : Plane) : RegularAt (chart i) p := by
  cases i with
  | none => exact regularAt_id p
  | some i =>
    have hf : RegularAt flip p := regularAt_of_leftInverse (g := flip)
      (contDiffAt_fst.prodMk contDiffAt_snd.neg) (by unfold flip; fun_prop)
      (Filter.Eventually.of_forall flip_flip)
    exact (RegularAt.mk (hole_smooth i).contDiffAt (hole_reg i (flip p))).comp hf

private theorem chart_injective {d : ℕ} (i : Option (Fin d)) : Injective (chart i) := by
  cases i with
  | none => exact injective_id
  | some i => exact (hole_injective i).comp (show LeftInverse flip flip from flip_flip).injective

private theorem inner_patch {d : ℕ} (i : Fin d) {p : Plane} (hp : p ∈ circle1) :
    chart (some i) p ∈ patchDisk i 7 :=
  patchDisk_mono i (by norm_num : (4 : ℝ) ≤ 7)
    (((hole_rim i _).mp ⟨flip p, flip_circle hp, rfl⟩).le)

private theorem different_charts {d : ℕ} {i j : Option (Fin d)} (h : i ≠ j)
    {p q : Plane} (hp : p ∈ circle1) (hq : q ∈ circle1) : chart i p ≠ chart j q := by
  intro e
  cases i with
  | none =>
    cases j with
    | none => exact h rfl
    | some j =>
      apply circle_out hp
      change chart (none : Option (Fin d)) p ∈ openDisk
      rw [e]
      exact patchDisk_interior j (inner_patch j hq)
  | some i =>
    cases j with
    | none =>
      apply circle_out hq
      change chart (none : Option (Fin d)) q ∈ openDisk
      rw [← e]
      exact patchDisk_interior i (inner_patch i hp)
    | some j =>
      exact disjoint_left.mp (patchDisk_disjoint (fun he => h (congrArg some he)))
        (inner_patch i hp) (e.symm ▸ inner_patch j hq)

private theorem chart_mem {d : ℕ} (i : Option (Fin d)) {p : Plane} (hp : p ∈ circle1) :
    chart i p ∈ domain d ∧ chart i p ∈ rim d := by
  cases i with
  | none =>
    refine ⟨domain_iff.mpr ⟨(show p.1 ^ 2 + p.2 ^ 2 = 1 from hp).le, fun j => ?_⟩, Or.inl hp⟩
    by_contra! h
    exact circle_out hp (patchDisk_interior j (patchDisk_mono j (by norm_num : (4 : ℝ) ≤ 7) h.le))
  | some i =>
    have member : chart (some i) p ∈ hole i '' circle1 := ⟨_,flip_circle hp,rfl⟩
    have patch := inner_patch i hp
    refine ⟨domain_iff.mpr ⟨openDisk_sub (patchDisk_interior i patch), fun j => ?_⟩,
      Or.inr (mem_iUnion_of_mem i member)⟩
    rcases eq_or_ne i j with rfl | hij
    · exact ((hole_rim _ _).mp member).ge
    · by_contra! h
      exact disjoint_left.mp (patchDisk_disjoint hij) patch
        (patchDisk_mono j (by norm_num : (4 : ℝ) ≤ 7) h.le)

private theorem clock_regular (t : ℝ) : RegularAt unitCircle t := by
  let k := 2 * Real.pi
  have hk : k ≠ 0 := by dsimp [k]; positivity
  have scale : RegularAt (fun s : ℝ => k * s) t :=
    regularAt_of_leftInverse (g := fun s => s / k) (by fun_prop) (by fun_prop)
      (Filter.Eventually.of_forall fun s => by simp [mul_div_cancel_left₀ _ hk])
  exact (unitVec_reg _).comp scale

private theorem rims_eq {d : ℕ} (g : Plane → R3) (i : Option (Fin d)) :
    rims d g false i = g ∘ chart i ∘ unitCircle := by
  cases i with
  | none => rfl
  | some i =>
    funext t
    simp [rims, chart, flip, unitCircle, Function.comp_def]

/-- An immersed realization agreeing with an embedded constant-height level on
the rim has the required pointwise marked stationary boundary motion. -/
theorem stationary_rims {d : ℕ} {F : Plane → R3 × ℝ} {g : Plane → R3}
    (emb : InjOn F (domain d)) (s : ContDiff ℝ ∞ g)
    (reg : ∀ x ∈ domain d, Injective (fderiv ℝ g x))
    (floor : ∀ x ∈ domain d, x ∈ rim d → (F x).2 = 0)
    (agree : EqOn g (Prod.fst ∘ F) {x ∈ domain d | (F x).2 = 0}) :
    LinkMotion (rims d (Prod.fst ∘ F) false) (rims d g false) := by
  have onCircle (t : ℝ) : unitCircle t ∈ circle1 := unitCircle_range ▸ mem_range_self t
  have zero (i : Option (Fin d)) (t : ℝ) : (F (chart i (unitCircle t))).2 = 0 :=
    floor _ (chart_mem i (onCircle t)).1 (chart_mem i (onCircle t)).2
  have matchRim (i : Option (Fin d)) (t : ℝ) :
      g (chart i (unitCircle t)) = (F (chart i (unitCircle t))).1 :=
    agree ⟨(chart_mem i (onCircle t)).1,zero i t⟩
  have separate {i j : Option (Fin d)} {t u : ℝ}
      (e : g (chart i (unitCircle t)) = g (chart j (unitCircle u))) :
      chart i (unitCircle t) = chart j (unitCircle u) :=
    emb (chart_mem i (onCircle t)).1 (chart_mem j (onCircle u)).1
      (Prod.ext ((matchRim i t).symm.trans (e.trans (matchRim j u))) ((zero i t).trans (zero j u).symm))
  refine ⟨fun _ i => g ∘ chart i ∘ unitCircle, ?_, ?_, ?_, fun _ _ => ⟨?_, ?_⟩⟩
  · funext i t
    rw [rims_eq]
    exact matchRim i t
  · funext i
    exact (rims_eq g i).symm
  · intro i
    exact (s.comp ((chart_smooth i).comp (show ContDiff ℝ ∞ unitCircle by unfold unitCircle; fun_prop))).comp contDiff_snd
  · intro i
    refine ⟨(unitCircle_simpleLoop.per.comp (chart i)).comp g, ?_, fun t => ?_⟩
    · intro t ht u hu e
      exact unitCircle_simpleLoop.inj ht hu (chart_injective i (separate e))
    · have hc : RegularAt (chart i ∘ unitCircle) t :=
        (chart_regular i _).comp (f := unitCircle) (clock_regular t)
      have hr : RegularAt (g ∘ chart i ∘ unitCircle) t :=
        (RegularAt.mk s.contDiffAt (reg _ (chart_mem i (onCircle t)).1)).comp
          (f := chart i ∘ unitCircle) hc
      exact (hr.inj.ne (one_ne_zero : (1 : ℝ) ≠ 0)).trans_eq (map_zero _)
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨t, rfl⟩ ⟨u, eq⟩
    exact different_charts hij (onCircle t) (onCircle u) (separate eq.symm)

end Submission.Obl.Piccirillo__bandedUnlinkOfHandleMovie
