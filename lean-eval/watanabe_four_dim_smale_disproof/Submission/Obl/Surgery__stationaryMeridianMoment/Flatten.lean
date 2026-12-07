import Submission.Obl.Surgery__stationaryMeridianMoment.PrismFaces
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.Unswitched

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Flatten

open Submission.Lib.SurgeryVertex Submission.Lib.StaticSurgeryCoordinates
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open Coordinates Excursion Readouts Area.StaticVertexFields MeridianForm PrismFaces Set Filter MeasureTheory
open scoped ContDiff Topology unitInterval
noncomputable section

variable (S : Stationary) (F : S.Flags)

def physical (p : Page) (c : Leaf) := S.position F true p c
theorem smooth_physical (c : Leaf) : ContDiff ℝ ∞ (fun p ↦ physical S F p c) := position_smooth S F true c

def selected (u : ℝ) (x : Local 4) : Target :=
  let v := physical S F (pagePoint x)
  (leftRaw (u,v .tunnel),rightRaw (u,v .peg),pointRaw S (u,v .mark))

def family (z : Local 5) : Target :=
  let v := fun c ↦ point S F c (input z)
  eval S F (z 0) (v .tunnel) (v .peg) (v .mark)

theorem smooth_family : ContDiff ℝ ∞ (family S F) := smooth_eval S F (projection 0).contDiff
  ((smooth_point S F .tunnel).comp smooth_input) ((smooth_point S F .peg).comp smooth_input)
  ((smooth_point S F .mark).comp smooth_input)

theorem eq_germ {X : Type} [TopologicalSpace X] {x : X} {u : X → ℝ} {a b c : X → V}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hc : ContinuousAt c x)
    (h₁ : 2*epsilon S F .tunnel < clearance false .tunnel (a x))
    (h₂ : 2*epsilon S F .peg < clearance false .peg (b x))
    (h₃ : 2*epsilon S F .mark < clearance false .mark (c x)) :
    (fun y ↦ eval S F (u y) (a y) (b y) (c y)) =ᶠ[𝓝 x]
      fun y ↦ (leftRaw (u y,a y),rightRaw (u y,b y),pointRaw S (u y,c y)) := by
  filter_upwards [((clearance_cont .tunnel).continuousAt.comp ha).eventually (lt_mem_nhds h₁),
    ((clearance_cont .peg).continuousAt.comp hb).eventually (lt_mem_nhds h₂),
    ((clearance_cont .mark).continuousAt.comp hc).eventually (lt_mem_nhds h₃)] with y h₁ h₂ h₃
  exact eval_eq S F h₁ h₂ h₃

theorem unit_germ {X : Type} [TopologicalSpace X] {x : X} {u : X → ℝ} {a b c : X → V}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hc : ContinuousAt c x)
    (h₁ : 2*epsilon S F .tunnel < clearance false .tunnel (a x))
    (h₂ : 2*epsilon S F .peg < clearance false .peg (b x))
    (h₃ : 2*epsilon S F .mark < clearance false .mark (c x)) :
    ∀ᶠ y in 𝓝 x, UnitValues (eval S F (u y) (a y) (b y) (c y)) := by
  filter_upwards [((clearance_cont .tunnel).continuousAt.comp ha).eventually (lt_mem_nhds h₁),
    ((clearance_cont .peg).continuousAt.comp hb).eventually (lt_mem_nhds h₂),
    ((clearance_cont .mark).continuousAt.comp hc).eventually (lt_mem_nhds h₃)] with y h₁ h₂ h₃
  exact eval_unit S F h₁ h₂ h₃

theorem safe_physical {p : Page} (hp : p ∈ body false S.push.r S.push.R) (c : Leaf) :
    2*epsilon S F c < clearance false c (physical S F p c) :=
  safe S F hp c ⟨_,level_mem _⟩

theorem common_smooth : ContDiff ℝ ∞ (fun p : Page ↦ eval S F p.1 p.2 p.2 p.2) :=
  smooth_eval S F contDiff_fst contDiff_snd contDiff_snd contDiff_snd

theorem closed {z : Local 5} (hh : 0 ≤ (input z).1) : extDeriv (pull (family S F) form) z = 0 := by
  have hf (c : Leaf) : Continuous (fun y ↦ point S F c (input y)) :=
    (smooth_point S F c).continuous.comp smooth_input.continuous
  by_cases hp : input z ∈ body false S.push.r S.push.R
  · have ht := hp.1.1.2
    have h c : 2*epsilon S F c < clearance false c (point S F c (input z)) := by
      rw [lower S F c (by linarith : (input z).1 ≤ 4/3)]
      exact safe_physical S F hp c
    exact unit_closed (smooth_family S F).contDiffAt
      (unit_germ S F (hf _).continuousAt (hf _).continuousAt (hf _).continuousAt (h _) (h _) (h _))
  · obtain ⟨g,hg,he⟩ := common_off S F hh hp
    apply Box.closed_through (smooth_family S F).contDiffAt (Y := Page) (by rw [dimPage]; decide)
      (g := fun y ↦ (y 0,g (input y)))
      (((projection 0).contDiff.prodMk (hg.comp smooth_input)).differentiable (by simp) _)
      ((common_smooth S F).differentiable (by simp) _)
    filter_upwards [smooth_input.continuous.continuousAt.eventually he] with y hy
    simp only [family,hy,Function.comp_apply]

theorem face_zero (t : ℝ) (x : Local 4) : Box.face 0 t x 0 = t :=
  Fin.insertNth_apply_same ..
theorem face_input (t : ℝ) (x : Local 4) : input (Box.face 0 t x) = pagePoint x := by
  have e : Fin.tail (Box.face 0 t x) = x := by
    funext i
    exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (0 : Fin 5) t x i
  exact congrArg pagePoint e

theorem slice_eq (u : ℝ) (x : Local 4) : Box.slice (family S F) 0 u x =
    eval S F u (point S F .tunnel (pagePoint x)) (point S F .peg (pagePoint x))
      (point S F .mark (pagePoint x)) := by
  simp only [Box.slice, Function.comp_apply, family, face_zero, face_input]

theorem slice_germ (u : ℝ) {x : Local 4} (hx : x ∈ domain S) :
    Box.slice (family S F) 0 u =ᶠ[𝓝 x] selected S F u := by
  have hp : pagePoint x ∈ body false S.push.r S.push.R := hx
  have h c := safe_physical S F hp c
  have hc c := ((smooth_physical S F c).continuous.comp smooth_page.continuous).continuousAt (x := x)
  have he := eq_germ S F (u := fun _ ↦ u) (hc _) (hc _) (hc _) (h _) (h _) (h _)
  have ht : (pagePoint x).1 ≤ 1 := hp.1.1.2
  filter_upwards [smooth_page.continuous.continuousAt.eventually
    (lower_germ S F (p := pagePoint x) (by linarith)),he] with y hy he
  rw [slice_eq,hy,hy,hy]
  exact he

theorem value_congr {f g : Local 4 → Target} {x : Local 4} (he : f =ᶠ[𝓝 x] g) :
    Box.value f x = Box.value g x := by
  unfold Box.value pull
  rw [he.eq_of_nhds,he.fderiv_eq]

theorem endIntegral (u : ℝ) :
    Box.integral (baseLow S) (baseHigh S 2) (Box.slice (family S F) 0 u) =
      ∫ x in domain S, Box.value (selected S F u) x := by
  rw [PrismFaces.restrict (by norm_num : (1:ℝ) ≤ 2) _ ?_]
  · exact setIntegral_congr_fun (measurable_domain S) fun _ hx ↦ value_congr (slice_germ S F u hx)
  · intro x hx ho
    obtain ⟨g,hg,he⟩ := common_off S F hx.1 ho
    apply Box.value_zero (Y := V) (by rw [dimV]; decide)
      ((hg.comp smooth_page).differentiable (by simp) x)
      ((smooth_eval S F (u := fun _ : V ↦ u) contDiff_const contDiff_id contDiff_id contDiff_id).differentiable (by simp) _)
    filter_upwards [smooth_page.continuous.continuousAt.eventually he] with y hy
    simp only [slice_eq,hy,Function.comp_apply,id_eq]

theorem invariance : (∫ x in domain S, Box.value (selected S F 1) x) =
    ∫ x in domain S, Box.value (selected S F 0) x := by
  rw [← endIntegral S F 1, ← endIntegral S F 0]
  apply PrismFaces.transport (by norm_num) (smooth_family S F)
      (fun z hz ↦ closed S F (hz.1 4)) (fun u v ↦ eval S F u v v v)
  · intro z hz
    have he := far S F (p := input z) (hp := by unfold bound at hz; linarith [S.push.positive])
    simp only [family,he]
  · intro lo hi
    apply congrArg (Box.integral lo hi)
    funext x
    let v : V := WithLp.toLp 2 ((⟨x 1,x 2⟩ : ℂ),x 3)
    have e (t : ℝ) : input (Box.face 4 t x) = (t,v) := rfl
    have e' (t : ℝ) : Box.face 4 t x 0 = x 0 := rfl
    simp only [Box.slice, Function.comp_apply, family, e, e', Excursion.finish,Excursion.start]

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Flatten
