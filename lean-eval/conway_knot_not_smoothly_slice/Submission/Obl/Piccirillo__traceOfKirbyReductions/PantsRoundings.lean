import Submission.Obl.Piccirillo__traceOfKirbyReductions.RadialMovie
import Submission.Obl.Piccirillo__traceOfKirbyReductions.SmoothCuffEndpoints
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Folds
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Placement

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Metric Filter LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.KirbyPants Submission.Lib.ProjectedCurveSmoothing
open Submission.Lib.PantsSmoothing
open Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
  (cuffPlane base base_compact cuffPlane_mem productMap middleWindow regular_secants_of_pants place_base)
open Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants (compact_secants approximate_sheet straightSheet)
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding (RegularAt regularAt_of_leftInverse)
open scoped Topology ContDiff unitInterval NNReal

noncomputable section

/-- Choose a single regular physical sheet and compare its circular cuffs
with the actual four small roundings of the labelled folded surface. -/
theorem rounded_pants_sheet {D : Set R3} {C : Fin 3 → Set R3} (E : EmbeddedPants D (C 0) (C 1) (C 2))
    (hD : IsClosed D) (p : PolygonClocks (Fin.cons D C)) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ r →
      ∃ (G : Plane → R3) (S : Set R3), ContDiff ℝ ∞ G ∧ InjOn G base ∧
        (∀ x ∈ base, Injective (fderiv ℝ G x)) ∧ Disjoint (G '' base) S ∧
        CarriesIn univ (fun i => range (mollify φ (p.curve i))) (Fin.cons S (fun i => G '' (cuffPlane i '' circle1))) := by
  obtain ⟨V,folds⟩ := regular_secants_of_pants E
  obtain ⟨X,Y,se,si,a,b,c,placed⟩ := place_base V
  let e := productMap X Y
  have matched : MatchesRectangles e := ⟨a,b,c⟩
  let K := e '' base
  have ck : IsCompact K := base_compact.image e.continuous
  have kb : K.Nonempty := ⟨_,mem_image_of_mem e (cuffPlane_mem 0 (u := (1,0)) (by norm_num [circle1]))⟩
  have inside : K ⊆ interior realPants \ (V : Set Plane) := placed.image_subset
  have sub : K ⊆ realPants := fun x hx => interior_subset (inside hx).1
  have inj : InjOn E.f K := (injOn_iff_injective.mpr E.embedding.injective).mono sub
  have clear : Disjoint (E.f '' K) D := E.disjoint.mono_left (image_mono sub)
  have sec (x) (hx : x ∈ K) : RegularSecantsAt E.f x := by
    obtain ⟨r,A,B,hr,_,full,ch⟩ := folds x (inside hx).1 (inside hx).2
    exact ⟨r,A,B,hr,full,ch⟩
  obtain ⟨ext,L,_,_,he,eq,_,_,_⟩ := compact_secants ck kb sec
  have lip : LipschitzOnWith L E.f K := LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by
    rw [← eq hx,← eq hy]; exact he.dist_le_mul x y)
  obtain ⟨g,_,_,m,gap,sg,rg,_,_,hm,hgap,B⟩ := approximate_sheet ck kb hD inj clear sec
  have last : straightSheet E.f g 1 = g := by funext x; simp [straightSheet]
  have gInj : InjOn g K := by
    intro x hx y hy same
    have bound := (B 1).1 x hx y hy
    rw [last,same,dist_self] at bound
    exact dist_le_zero.mp (by by_contra! pos; exact (mul_pos hm pos).not_ge bound)
  have inK : MapsTo e base K := fun _ hx => mem_image_of_mem e hx
  let G := g ∘ e
  have sG : ContDiff ℝ ∞ G := sg.comp se
  have iG : InjOn G base := gInj.comp e.injective.injOn inK
  have eReg (x : Plane) : RegularAt e x := regularAt_of_leftInverse (g := ⇑e.symm) se.contDiffAt
    (si.differentiable (by simp) _) (Eventually.of_forall e.left_inv)
  have rG (x) (hx : x ∈ base) : Injective (fderiv ℝ G x) :=
    ((show RegularAt g (e x) from ⟨sg.contDiffAt,rg _ (inK hx)⟩).comp (eReg x)).inj
  let U (i : Fin 3) := e '' (middleWindow i).rim
  have inc (i : Fin 3) : U i ⊆ K := image_mono (fun x hx => by
    have h := radial_mem_base 0 hx
    simpa [radialStep] using h)
  have free (t : I) : Disjoint (straightSheet E.f g t '' K) D := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ d
    have gap' := (B t).2 x hx _ d
    rw [dist_self] at gap'
    exact hgap.not_ge gap'
  obtain ⟨q,windows⟩ := rounded_rectangular_cuffs E hD X Y matched p
  obtain ⟨k,sheet⟩ := sheet_replacement_rounds E sub lip U inc q g sg hm (fun t => (B t).1) free
  have red : range (q.curve 0) = D := q.image 0
  have clearG : Disjoint (G '' base) (range (q.curve 0)) := by
    rw [red,show G '' base = g '' K from image_comp ..,← last]; exact free 1
  obtain ⟨J,jim,apart,circles⟩ := smooth_radial_rounds e se si k (q.regular 0) G sG iG rG clearG
  have start : (fun i => G ∘ e.symm ∘ (k i).curve) = (fun i => g ∘ (k i).curve) := by
    funext i s; simp [G]
  rw [start] at circles
  obtain ⟨r,hr,round⟩ := windows.trans (sheet.trans circles)
  have jClear (i : Fin 3) : Disjoint (range (q.curve 0)) (range (J i).curve) := by
    rw [jim]; apply clearG.symm.mono_right
    exact image_mono (image_subset_iff.mpr fun u hu => cuffPlane_mem i hu)
  obtain ⟨u,hu,restore⟩ := restore_smooth_cuffs (q.regular 0) J jClear apart
  obtain ⟨v,hv,close⟩ := mollification_close (q.regular 0).cont (q.regular 0).per (half_pos hgap)
  refine ⟨min r (min u v),lt_min hr (lt_min hu hv),fun φ small => ?_⟩
  let S := range (mollify φ (q.curve 0))
  have cmp : CarriesIn univ (fun i => range (mollify φ (p.curve i)))
      (Fin.cons S (fun i => range (J i).curve)) :=
    (round φ (small.trans (min_le_left ..))).trans
      (restore φ (small.trans ((min_le_right ..).trans (min_le_left ..))))
  refine ⟨G,S,sG,iG,rG,disjoint_left.mpr ?_,by simpa only [jim] using cmp⟩
  rintro _ ⟨x,hx,rfl⟩ ⟨s,eq⟩
  have orig : q.curve 0 s ∈ D := red.le (mem_range_self s)
  have sep := (B 1).2 (e x) (inK hx) _ orig
  rw [last] at sep
  have near := close φ (small.trans ((min_le_right ..).trans (min_le_right ..))) s
  rw [eq] at near
  change dist (g (e x)) (q.curve 0 s) ≤ gap/2 at near
  linarith

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
