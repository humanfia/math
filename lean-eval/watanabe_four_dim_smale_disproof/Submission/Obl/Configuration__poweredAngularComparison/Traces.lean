import Submission.Lib.TetrahedronDegree
import Submission.Obl.Configuration__existsClutchingPropagator.Geometry
import Mathlib.Analysis.Quaternion

/-!
# Traces of the powered angular pullback

A direction map specifies values on the faces. Equality of the restricted
three-forms follows by differentiating these values in the face coordinates.
The square and interval have unique derivatives even at their endpoints.
-/

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open NormedSpace Set Filter Topology
open scoped ContDiff

noncomputable section

theorem poweredDirection_eq (d : ℕ) (x : E) :
    poweredDirection d x = Quaternion.linearIsometryEquivTuple
      (Quaternion.linearIsometryEquivTuple.symm (normalize x) ^ d) := rfl

theorem smoothAt_poweredDirection (d : ℕ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (poweredDirection d) x := by
  simp only [funext (poweredDirection_eq d)]
  exact Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    (((Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.contDiffAt).comp x
      (smooth_normalize hx)).pow d)

def powerAngular (d : ℕ) : ThreeForm E := pull (poweredDirection d) normalizedAngular

def angularPullback {p : SmoothLoop} (G : DirectionMap p) : ThreeForm PolarChart :=
  pull G.toFun normalizedAngular

variable {p : SmoothLoop} (G : DirectionMap p)

theorem smooth_angularPullback {z : PolarChart} (hq : z.1 ∈ square)
    (hr : 0 ≤ z.2.2.1) (hu : ‖z.2.2.2‖ = 1) : ContDiffAt ℝ ∞ (angularPullback G) z :=
  smoothAt_pull (smooth_normalizedAngular (norm_ne_zero_iff.mp (by rw [G.unit z hq hr hu]; exact one_ne_zero)))
    (G.smooth z hq hr hu)

theorem closed_angularPullback {z : PairChart} (hq : z.1 ∈ square) (hn : z.2.1 ≠ z.2.2) :
    extDeriv (interior (angularPullback G)) z = 0 := by
  have hu : ‖(pairPolar z).2.2.2‖ = 1 := norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hn.symm)
  have hs := G.smooth (pairPolar z) hq (norm_nonneg _) hu
  have hG : G.toFun (pairPolar z) ≠ 0 := by
    intro he
    simpa [he] using G.unit (pairPolar z) hq (norm_nonneg _) hu
  exact closed_pull (smoothAt_pairPolar hn) (smooth_angularPullback G hq (norm_nonneg _) hu)
    (closed_pull hs (smooth_normalizedAngular hG) (extDeriv_normalizedAngular hG))

theorem smooth_onPair {z : PairChart} (hq : z.1 ∈ square) (hn : z.2.1 ≠ z.2.2) :
    ContDiffAt ℝ ∞ (onPair G.toFun) z :=
  (G.smooth (pairPolar z) hq (norm_nonneg _)
    (norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hn.symm))).comp z (smoothAt_pairPolar hn)

theorem pull_interior_angularPullback {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → PairChart} {x : X} (hf : DifferentiableAt ℝ f x)
    (hq : (f x).1 ∈ square) (hn : (f x).2.1 ≠ (f x).2.2) :
    pull f (interior (angularPullback G)) x = pull (onPair G.toFun ∘ f) normalizedAngular x := by
  rw [← pull_compose normalizedAngular hf ((smooth_onPair G hq hn).differentiableAt (by simp))]
  apply congrArg (fun a : PairChart [⋀^Fin 3]→L[ℝ] ℝ ↦ a.compContinuousLinearMap (fderiv ℝ f x))
  exact pull_compose _ ((smoothAt_pairPolar hn).differentiableAt (by simp))
    ((G.smooth (pairPolar (f x)) hq (norm_nonneg _)
      (norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hn.symm))).differentiableAt (by simp))

theorem pull_eq_within {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set X} {x : X} {f g : X → Y}
    (hx : x ∈ S) (hS : UniqueDiffWithinAt ℝ S x) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (he : f =ᶠ[𝓝[S] x] g) (η : ThreeForm Y) :
    pull f η x = pull g η x := by
  have hv := he.self_of_nhdsWithin hx
  have hd := he.fderivWithin_eq (𝕜 := ℝ) hv
  rw [hf.fderivWithin hS, hg.fderivWithin hS] at hd
  simp only [pull, hv, hd]

private theorem unique_square_pairs : UniqueDiffOn ℝ (square ×ˢ (univ : Set (E × E))) :=
  ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod uniqueDiffOn_univ

private theorem distinct_open : IsOpen {z : E × E | z.1 ≠ z.2} :=
  isOpen_ne_fun continuous_fst continuous_snd

theorem symmetric_angularPullback {z : PairChart} (hq : z.1 ∈ square) (hn : z.2.1 ≠ z.2.2) :
    pull (fun y : PairChart ↦ (y.1, y.2.swap)) (interior (angularPullback G)) z =
      interior (angularPullback G) z := by
  let f (y : PairChart) := (y.1,y.2.swap)
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun y : PairChart ↦ (y.1,y.2.2,y.2.1))
    fun_prop
  rw [pull_interior_angularPullback G (f := f) (hf.differentiable (by simp) z) hq hn.symm]
  change _ = pull pairPolar (pull G.toFun normalizedAngular) z
  rw [pull_compose _ ((smoothAt_pairPolar hn).differentiableAt (by simp))
    ((G.smooth (pairPolar z) hq (norm_nonneg _)
      (norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hn.symm))).differentiableAt (by simp))]
  apply pull_eq_within (S := square ×ˢ univ) ⟨hq, trivial⟩ (unique_square_pairs _ ⟨hq,trivial⟩)
    (((smooth_onPair G (z := f z) hq hn.symm).comp z hf.contDiffAt).differentiableAt (by simp))
    ((smooth_onPair G hq hn).differentiableAt (by simp))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((distinct_open.preimage (continuous_snd (X := Base))).mem_nhds hn)] with y hy hne
  exact G.symmetric y hy.1 hne

private theorem powered_smul {c : ℝ} (hc : 0 < c) (d : ℕ) (v : E) :
    poweredDirection d (c • v) = poweredDirection d v := by
  simp only [poweredDirection_eq,normalize_smul_of_pos hc]

theorem collision_angularPullback {z : PairChart} (hq : z.1 ∈ square) (hn : z.2.2 ≠ 0) :
    pull (fun w : PairChart ↦ (w.1,w.2.1,0,normalize w.2.2)) (angularPullback G) z =
      pull (fun w : PairChart ↦ p.frame (w.1,w.2.1) w.2.2) (powerAngular G.degree) z := by
  let ins (y : PairChart) : PolarChart := (y.1, y.2.1, 0, normalize y.2.2)
  let dir (y : PairChart) := p.frame (y.1,y.2.1) y.2.2
  have hi : ContDiffAt ℝ ∞ ins z := contDiffAt_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk
      (contDiffAt_const.prodMk ((smooth_normalize hn).comp (f := fun w : PairChart ↦ w.2.2) z (contDiff_snd.comp contDiff_snd).contDiffAt)))
  have hd : ContDiff ℝ ∞ dir := (p.smooth_frame.comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply (contDiff_snd.comp contDiff_snd)
  have hdn : dir z ≠ 0 := fun he ↦ hn (frame_injective p hq _ (he.trans (map_zero _).symm))
  have hG := G.smooth (ins z) hq le_rfl (norm_normalize_eq_one_iff.mpr hn)
  have hP := smoothAt_poweredDirection G.degree hdn
  change pull ins (pull G.toFun normalizedAngular) z =
    pull dir (pull (poweredDirection G.degree) normalizedAngular) z
  rw [pull_compose _ (hi.differentiableAt (by simp)) (hG.differentiableAt (by simp)),
    pull_compose _ (hd.differentiable (by simp) _) (hP.differentiableAt (by simp))]
  apply pull_eq_within (S := square ×ˢ univ) ⟨hq,trivial⟩ (unique_square_pairs _ ⟨hq,trivial⟩)
    ((hG.comp z hi).differentiableAt (by simp)) ((hP.comp z hd.contDiffAt).differentiableAt (by simp))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((continuous_snd.comp continuous_snd).continuousAt.eventually_ne hn)] with y hy hu
  change G.toFun (y.1,y.2.1,0,normalize y.2.2) = poweredDirection G.degree (dir y)
  rw [G.collision y.1 hy.1 y.2.1 (normalize y.2.2) (norm_normalize_eq_one_iff.mpr (show y.2.2 ≠ 0 from hu))]
  change poweredDirection _ (p.frame (y.1,y.2.1) (‖y.2.2‖⁻¹ • y.2.2)) = _
  rw [map_smul]
  exact powered_smul (inv_pos.mpr (norm_pos_iff.mpr hu)) _ _

/-- The powered value prescription on a side gives the full tangential
trace, including the derivative with respect to the side parameter. -/
theorem side_angularPullback {side : ℝ → Base} {g : ℝ × E → E}
    (hs : ContDiff ℝ ∞ side) (hg : ContDiff ℝ ∞ g)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, side t ∈ square)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (fun x ↦ g (t,x)))
    (hside : SideValue G.degree G.toFun side g) {z : ℝ × E × E}
    (ht : z.1 ∈ Icc 0 1) (hn : z.2.1 ≠ z.2.2) :
    pull (fun y : ℝ × E × E ↦ (side y.1,y.2)) (interior (angularPullback G)) z =
      pull (fun y : ℝ × E × E ↦ g (y.1,y.2.2) - g (y.1,y.2.1)) (powerAngular G.degree) z := by
  let ins (y : ℝ × E × E) := (side y.1,y.2)
  let dir (y : ℝ × E × E) := g (y.1,y.2.2) - g (y.1,y.2.1)
  have hi : ContDiff ℝ ∞ ins := (hs.comp contDiff_fst).prodMk contDiff_snd
  have hd : ContDiff ℝ ∞ dir := by unfold dir; fun_prop
  have hP := smoothAt_poweredDirection G.degree (x := dir z)
    (sub_ne_zero.mpr ((hinj _ ht).ne hn.symm))
  have hq : (ins z).1 ∈ square := hb z.1 ht
  change pull ins (interior (angularPullback G)) z = pull dir (powerAngular G.degree) z
  rw [pull_interior_angularPullback G (hi.differentiable (by simp) _) hq hn, powerAngular,
    pull_compose _ (hd.differentiable (by simp) _) (hP.differentiableAt (by simp))]
  apply pull_eq_within (S := Icc 0 1 ×ˢ univ) ⟨ht,trivial⟩
    (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) z ⟨ht,trivial⟩)
    (((smooth_onPair G hq hn).comp z hi.contDiffAt).differentiableAt (by simp))
    ((hP.comp z hd.contDiffAt).differentiableAt (by simp))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((distinct_open.preimage (continuous_snd (X := ℝ))).mem_nhds hn)] with y hy hne
  exact hside y.1 hy.1 _ _ hne

theorem exterior_angularPullback : ∃ R > (1 : ℝ), ∀ z : PairChart,
    z.1 ∈ square → z.2.1 ≠ z.2.2 → R < max ‖z.2.1‖ ‖z.2.2‖ →
      interior (angularPullback G) z = pull (exteriorDifference p) (powerAngular G.degree) z := by
  obtain ⟨R,hR,hfar⟩ := G.exterior
  refine ⟨R,hR,?_⟩
  intro z hq hn hm
  have hP0 : exteriorDifference p z ≠ 0 := by
    intro he
    have hv := G.unit (pairPolar z) hq (norm_nonneg _)
      (norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hn.symm))
    change ‖onPair G.toFun z‖ = 1 at hv
    rw [hfar z hq hn hm, he, poweredDirection_eq] at hv
    rw [NormedSpace.normalize_zero_eq_zero,map_zero,zero_pow G.degree_pos.ne',map_zero,norm_zero] at hv
    exact zero_ne_one hv
  have hd := (smooth_exteriorDifference p).contDiffAt (x := z)
  have hP := smoothAt_poweredDirection G.degree hP0
  change pull pairPolar (pull G.toFun normalizedAngular) z =
    pull (exteriorDifference p) (pull (poweredDirection G.degree) normalizedAngular) z
  rw [pull_compose _ ((smoothAt_pairPolar hn).differentiableAt (by simp))
    ((G.smooth (pairPolar z) hq (norm_nonneg _)
      (norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hn.symm))).differentiableAt (by simp)),
    pull_compose _ (hd.differentiableAt (by simp)) (hP.differentiableAt (by simp))]
  apply pull_eq_within (S := square ×ˢ univ) ⟨hq,trivial⟩ (unique_square_pairs _ ⟨hq,trivial⟩)
    ((smooth_onPair G hq hn).differentiableAt (by simp)) ((hP.comp z hd).differentiableAt (by simp))
  have hc : Continuous (fun y : PairChart ↦ max ‖y.2.1‖ ‖y.2.2‖) := by fun_prop
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((distinct_open.preimage (continuous_snd (X := Base))).mem_nhds hn),
    nhdsWithin_le_nhds (hc.continuousAt.eventually_const_lt hm)] with y hy hne hmax
  exact hfar y hy.1 hne hmax

end
end Submission.Obl.Configuration__poweredAngularComparison
