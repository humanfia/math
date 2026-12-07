-- Adapted from this LOT tree, o011 3406c20, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Geometry/PolyhedralWindows.lean.
-- Adapted from o108/x0322 964a44b, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/PolyhedralWindows.lean.
-- Adapted from this LOT tree, o030 at 508f422, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/PolyhedralWindows.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.BandPlacement.FiniteRegions
import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Coordinates
import Submission.Lib.BandedUnlink
import Submission.Lib.BraidSaddleMoves.SaddleBox

/-! A polyhedral realization of the marked bands. Both resolutions and the
four rays from the saddle center are actual straight segments in space. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.PolyhedralWindows

open Set Function LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface
open BandPlacement (match_region_families)
open Submission.Lib.BraidSaddleMoves (coordinates)
open Submission.Lib.BraidSaddleMoves.SaddleBox (mk_cont mk_ext)
open scoped ContDiff Topology
noncomputable section

def radius (i : ℕ) : ℝ := 3+4*(i:ℝ)
def page (i : ℕ) : ℝ := 4*(i:ℝ)
def height (rev : Bool) (v : ℝ) : ℝ := if rev then 1-v else v

/-- A continuous piecewise linear saddle on the centered square. It agrees
with the product of the coordinates everywhere on the boundary. -/
def saddle (U V : ℝ) := (|U+V| - |U-V|)/2

theorem saddle_scale {t : ℝ} (ht : 0 ≤ t) (U V : ℝ) :
    saddle (t*U) (t*V) = t*saddle U V := by
  simp only [saddle,← mul_add,← mul_sub,abs_mul,abs_of_nonneg ht]
  ring

theorem saddle_boundary {U V : ℝ} (hu : U ∈ Icc (-1:ℝ) 1) (hv : V ∈ Icc (-1:ℝ) 1)
    (edge : U = -1 ∨ U = 1 ∨ V = -1 ∨ V = 1) : saddle U V = U*V := by
  rcases edge with rfl | rfl | rfl | rfl <;>
    simp only [saddle,abs_eq_max_neg,max_def] <;> split_ifs <;> linarith [hu.1,hu.2,hv.1,hv.2]

theorem saddle_bound {U V : ℝ} (hu : |U| ≤ 1) : |saddle U V| ≤ 1 := by
  have a := abs_sub_abs_le_abs_sub (U+V) (V-U)
  have b := abs_sub_abs_le_abs_sub (V-U) (U+V)
  rw [abs_sub_comm V U] at a b
  rw [show U+V-(V-U) = 2*U by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  rw [show V-U-(U+V) = -(2*U) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  exact abs_le.mpr ⟨by dsimp [saddle]; linarith,by dsimp [saddle]; linarith⟩

def flat (i : ℕ) (rev : Bool) (p : Plane) : R3 :=
  mkR3 (radius i+p.1) (page i*(radius i+p.1)) (height rev p.2)

def bend (i : ℕ) (U V : ℝ) : ℝ := ((2*radius i+1)*saddle U V + V)/2

def window (i : ℕ) (rev : Bool) (p : Plane) : R3 :=
  let z := height rev p.2
  mkR3 (radius i+p.1) (page i*(radius i+p.1)-bend i (2*p.1-1) (2*z-1)) z

theorem radius_pos (i : ℕ) : 0 < radius i := by dsimp [radius]; positivity

theorem flat_smooth (i : ℕ) (rev : Bool) : ContDiff ℝ ∞ (flat i rev) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases j <;> cases rev <;> dsimp [flat,height,mkR3] <;> fun_prop

private def readFlat (i : ℕ) (rev : Bool) (x : R3) : Plane :=
  (x 0-radius i,height rev (x 2))

private theorem read_flat (i : ℕ) (rev : Bool) (p : Plane) : readFlat i rev (flat i rev p) = p := by
  cases rev <;> simp [readFlat,flat,height,coordinates]

private theorem read_smooth (i : ℕ) (rev : Bool) : ContDiff ℝ ∞ (readFlat i rev) := by
  have c (j : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).contDiff (n := (⊤:ℕ∞))
  cases rev <;> first
    | exact ((c 0).sub contDiff_const).prodMk (c 2)
    | exact ((c 0).sub contDiff_const).prodMk (contDiff_const.sub (c 2))

/-- A smooth placement with planar rectangles, preparatory to the piecewise linear shear. -/
theorem flat_bands {d : ℕ} (B : Presentation d) (rev : Fin B.bands → Bool) :
    ∃ H : AmbientIsotopy, ∀ i, ∀ p ∈ strip, H.H 1 (B.spatial (B.band i p)) = flat i (rev i) p := by
  have finj : Injective (fun z : Fin B.bands × strip => flat z.1 (rev z.1) z.2) := by
    rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ eq
    have e := congrArg (fun z : R3 => z 0) eq
    change radius i+x.1 = radius j+y.1 at e
    have ij : i=j := by
      rcases lt_trichotomy i.val j.val with lt | ss | gt
      · have ij : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt lt
        dsimp [radius] at e
        linarith [hx.1.2,hy.1.1]
      · exact Fin.ext ss
      · have ji : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt gt
        dsimp [radius] at e
        linarith [hx.1.1,hy.1.2]
    subst j
    have xy : x=y := by simpa only [read_flat] using congrArg (readFlat i (rev i)) eq
    exact Prod.ext rfl (Subtype.ext xy)
  have radial (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (p : Plane) (hp : p ∈ strip) : r • p ∈ strip :=
    ⟨⟨mul_nonneg hr.1 hp.1.1,(mul_le_mul_of_nonneg_left hp.1.2 hr.1).trans (by simpa using hr.2)⟩,
     ⟨mul_nonneg hr.1 hp.2.1,(mul_le_mul_of_nonneg_left hp.2.2 hr.1).trans (by simpa using hr.2)⟩⟩
  apply match_region_families (K := strip) (isCompact_Icc.prod isCompact_Icc)
    (show (0:Plane) ∈ strip from ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩) radial
    (fun i => B.spatial ∘ B.band i) (fun i => flat i (rev i))
    (fun i => B.smooth.comp (B.bandSmooth i)) (fun i => flat_smooth i (rev i))
    B.embeddedBands finj
  · intro i p hp
    rw [fderiv_comp _ (B.smooth.differentiable (by decide) _) ((B.bandSmooth i).differentiable (by decide) _)]
    exact (B.immersion _ (B.bandLocation i p hp).1).comp (B.bandRegular i p hp)
  · intro i p _
    exact (Piccirillo__sliceOfTraceEmbedding.regularAt_of_leftInverse
      (g := readFlat i (rev i)) (flat_smooth i (rev i)).contDiffAt
      ((read_smooth i (rev i)).differentiable (by decide) _)
      (Filter.Eventually.of_forall (read_flat i (rev i)))).inj

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.PolyhedralWindows
