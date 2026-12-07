-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Geometry/FlatRims.lean.
-- Adapted from o108/x0322 964a44b, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/FlatRims.lean.
-- Adapted from this LOT tree, o030 at c6c4a31, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/FlatRims.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.UpperClocks
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Geometry.PolyhedralWindows
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Geometry.ArcClearance

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.PolyhedralWindows

open SpatialBands
open Function Set LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface Submission.Lib.RibbonBoundary
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__inscribedPolygonRoundings (period period_pos)
open scoped ContDiff

noncomputable section

-- The period conversion is adapted from this LOT tree, o030 c6c4a31, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/LinkMotion.lean.
private theorem scaled_deriv {f : ℝ → R3} (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (fun s => f (s / period)) t = (1/period) • deriv f (t/period) :=
  ((hf _).hasDerivAt.scomp t ((hasDerivAt_id t).div_const period)).deriv

private def normalizedKnot (f : ℝ → R3) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : Periodic f 1) (hi : InjOn f (Ico 0 1)) (hd : ∀ t, deriv f t ≠ 0) : Knot where
  curve t := f (t/period)
  smooth := hf.comp (contDiff_id.div_const period)
  periodic t := by rw [add_div,div_self period_pos.ne',hp]
  injOn := fun _ hx _ hy h => (div_left_inj₀ period_pos.ne').mp (hi
    ⟨div_nonneg hx.1 period_pos.le,(div_lt_one period_pos).mpr hx.2⟩
    ⟨div_nonneg hy.1 period_pos.le,(div_lt_one period_pos).mpr hy.2⟩ h)
  immersion t := by rw [scaled_deriv (hf.differentiable (by decide)) t]; exact smul_ne_zero (one_div_ne_zero period_pos.ne') (hd _)

private theorem clock_smooth {d : ℕ} (k : Option (Fin d)) : ContDiff ℝ ∞ (rimParameter k) := by
  have circle : ContDiff ℝ ∞ unitCircle := by unfold unitCircle; fun_prop
  cases k with
  | none => exact circle
  | some i => exact (Piccirillo__exciseMinimaOfMorseDisk.hole_smooth i).comp (circle.comp contDiff_neg)

private theorem clock_simple {d : ℕ} (k : Option (Fin d)) : InjOn (rimParameter k) (Ico 0 1) := by
  intro s hs t ht eq
  obtain ⟨z,e⟩ := (rimParameter_eq_iff k s t).mp eq
  have neg : (-1:ℤ) < z := by exact_mod_cast (show (-1:ℝ) < z by linarith [hs.1,ht.2])
  have pos : z < (1:ℤ) := by exact_mod_cast (show (z:ℝ) < 1 by linarith [ht.1,hs.2])
  simpa [show z = 0 by omega] using e

def placed {d : ℕ} (B : Presentation d) (H : AmbientIsotopy) (k : Option (Fin d)) (t : ℝ) :=
  H.H 1 (B.spatial (rimParameter k t))

theorem placed_smooth {d : ℕ} (B : Presentation d) (H : AmbientIsotopy) (k : Option (Fin d)) :
    ContDiff ℝ ∞ (placed B H k) := H.smooth.comp (contDiff_const.prodMk (B.smooth.comp (clock_smooth k)))

/-- The oriented smooth knot carrying one rim of a placed spatial presentation.
Scaling its original period-one parameter gives the challenge knot period. -/
def placedKnot {d : ℕ} (B : Presentation d) (H : AmbientIsotopy) (k : Option (Fin d)) : Knot :=
  normalizedKnot (placed B H k) (placed_smooth B H k) ((rimParameter_periodic k).comp (H.H 1 ∘ B.spatial))
    (by
      intro s hs t ht eq
      apply clock_simple k hs ht
      exact ((SpatialBands.spatial_inj_spine B).mono (show rim d ⊆ SpatialBands.spine B from subset_union_left)) (rimParameter_mem k s).2 (rimParameter_mem k t).2
        ((show LeftInverse (H.Hinv 1) (H.H 1) from H.inv_left 1).injective eq))
    (by
      intro t
      have sh : ContDiff ℝ ∞ (H.H 1) := H.smooth.comp (contDiff_const.prodMk contDiff_id)
      have si : ContDiff ℝ ∞ (H.Hinv 1) := H.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
      have inj := (regularAt_of_leftInverse (f := H.H 1) (g := H.Hinv 1) (x := B.spatial (rimParameter k t))
        sh.contDiffAt (si.differentiable (by decide) _) (Filter.Eventually.of_forall (H.inv_left 1))).inj
      have dk := ((clock_smooth k).differentiable (by decide) t).hasDerivAt
      have db := (B.smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t dk
      have full := (sh.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t db
      rw [show deriv (placed B H k) t = _ from full.deriv]
      exact (inj.ne ((B.immersion _ (rimParameter_mem k t).1).ne (tangent_ne k t) |>.trans_eq (map_zero _))).trans_eq (map_zero _))

theorem placedKnot_curve {d : ℕ} (B : Presentation d) (H : AmbientIsotopy) (k : Option (Fin d)) (t : ℝ) :
    (placedKnot B H k).curve t = placed B H k (t/period) := rfl

/-- In the chosen boundary orientation, an increasing horizontal side exits
at the high-x end of the rectangle; a decreasing side exits at the low-x end. -/
def exitsHigh {d : ℕ} (B : Presentation d) (i : Fin B.bands) (side : Bool) :=
  !(xor side (reverseBandWindow B i))

def normal (high : Bool) : R3 →L[ℝ] ℝ :=
  if high then EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  else -EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0

private theorem speed_unscaled {d : ℕ} (B : Presentation d) (H : AmbientIsotopy)
    (rev : Fin B.bands → Bool) (place : ∀ i, ∀ p ∈ strip, H.H 1 (B.spatial (B.band i p)) = flat i (rev i) p)
    (i : Fin B.bands) (side : Bool) (k : Option (Fin d)) (t u : ℝ) (hu : u ∈ Icc (0:ℝ) 1)
    (touch : B.band i (u,sideLevel side) = rimParameter k t) :
    0 < deriv (normal (exitsHigh B i side) ∘ placed B H k) t := by
  let y := sideLevel side
  let A := fderiv ℝ (B.band i) (u,y)
  let N := normal (exitsHigh B i side)
  let g (p : Plane) := N (H.H 1 (B.spatial p))
  let D := fderiv ℝ g (rimParameter k t)
  have sm : ContDiff ℝ ∞ g := N.contDiff.comp (H.smooth.comp (contDiff_const.prodMk B.smooth))
  have dg : HasFDerivAt g D (B.band i (u,y)) := touch ▸ (sm.differentiable (by decide) _).hasFDerivAt
  have db := ((B.bandSmooth i).differentiable (by decide) (u,y)).hasFDerivAt
  have dh := dg.comp_hasDerivAt u (db.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u y)))
  let σ : ℝ := if exitsHigh B i side then 1 else -1
  have hy : y ∈ Icc (0:ℝ) 1 := by cases side <;> simp [y,sideLevel]
  have coord (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : g (B.band i (v,y)) = σ*(radius i+v) := by
    change N (H.H 1 (B.spatial (B.band i (v,y)))) = _
    rw [place i _ ⟨hv,hy⟩]
    cases h : exitsHigh B i side <;> simp [σ,N,normal,h,flat,BraidClosure.mkR3]
  have line : HasDerivAt (fun v : ℝ => σ*(radius i+v)) σ u := by
    simpa using ((hasDerivAt_id u).const_add (radius i)).const_mul σ
  have eq : D (A (1,0)) = σ := by
    have alt : HasDerivWithinAt (g ∘ fun v => B.band i (v,y)) σ (Icc (0:ℝ) 1) u :=
      line.hasDerivWithinAt.congr (fun v hv => coord v hv) (coord u hu)
    exact (dh.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one _ hu)).symm.trans
      (alt.derivWithin (uniqueDiffOn_Icc_zero_one _ hu))
  obtain ⟨c,dc,hc⟩ := edge_tangent B i k t u hu side touch
  have dt := (sm.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
    ((clock_smooth k).differentiable (by decide) t).hasDerivAt
  change 0 < deriv (g ∘ rimParameter k) t
  rw [dt.deriv,dc,map_smul]
  change 0 < c*D (A (1,0))
  rw [eq]
  cases side <;> cases h : reverseBandWindow B i <;> simpa [σ,exitsHigh,h,sideDir] using hc

theorem exit_speed {d : ℕ} (B : Presentation d) (H : AmbientIsotopy)
    (rev : Fin B.bands → Bool) (place : ∀ i, ∀ p ∈ strip, H.H 1 (B.spatial (B.band i p)) = flat i (rev i) p)
    (i : Fin B.bands) (side : Bool) (k : Option (Fin d)) (t u : ℝ) (hu : u ∈ Icc (0:ℝ) 1)
    (touch : B.band i (u,sideLevel side) = rimParameter k (t/period)) :
    0 < deriv (normal (exitsHigh B i side) ∘ (placedKnot B H k).curve) t := by
  let g := normal (exitsHigh B i side) ∘ placed B H k
  have hg : Differentiable ℝ g := (normal _).differentiable.comp ((placed_smooth B H k).differentiable (by decide))
  have der := (hg (t/period)).hasDerivAt.comp t ((hasDerivAt_id t).div_const period)
  change 0 < deriv (g ∘ fun s => id s/period) t
  rw [der.deriv]
  exact mul_pos (speed_unscaled B H rev place i side k _ u hu touch) (div_pos zero_lt_one period_pos)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.PolyhedralWindows
