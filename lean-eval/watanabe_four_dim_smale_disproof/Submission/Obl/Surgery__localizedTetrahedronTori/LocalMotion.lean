import Submission.Obl.Surgery__localizedTetrahedronTori.Monodromy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.GroupTheory.Perm.Support

/-! Place a compactly supported smooth motion in an ambient open coordinate
chart, extending by the identity across the boundary of the chart. The
isotopy and its endpoint can have different supports. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori

open Submission.Lib.TetrahedronIntegral Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

variable (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure SmoothPlacement where
  chart : OpenPartialHomeomorph X Y
  source : chart.source = univ
  smooth : ContDiff ℝ ∞ chart
  smooth_inv : ContDiffOn ℝ ∞ chart.symm chart.target

/-- A smooth ambient filling of a boundary motion, with a common compact support. -/
structure CompactMotion (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  path : ℝ → X ≃ₘ[ℝ] X
  smooth : ContDiff ℝ ∞ (fun z : ℝ × X ↦ path z.1 z.2)
  smooth_inv : ContDiff ℝ ∞ (fun z : ℝ × X ↦ (path z.1).symm z.2)
  start : path 0 = Diffeomorph.refl _ _ _
  supported : ∃ K : Set X, IsCompact K ∧ ∀ t x, x ∉ K → path t x = x

namespace SmoothPlacement

variable {X Y} (e : SmoothPlacement X Y)

theorem in_target (x : X) : e.chart x ∈ e.chart.target :=
  e.chart.map_source (e.source.symm ▸ mem_univ x)

theorem inverse_left (x : X) : e.chart.symm (e.chart x) = x :=
  e.chart.left_inv (e.source.symm ▸ mem_univ x)

theorem smoothAt_inverse {y : Y} (h : y ∈ e.chart.target) : ContDiffAt ℝ ∞ e.chart.symm y :=
  (e.smooth_inv y h).contDiffAt (e.chart.open_target.mem_nhds h)

def placeMap (f : X → X) (y : Y) : Y := by
  classical
  exact if y ∈ e.chart.target then e.chart (f (e.chart.symm y)) else y

theorem placeMap_inside (f : X → X) {y : Y} (h : y ∈ e.chart.target) :
    e.placeMap f y = e.chart (f (e.chart.symm y)) := ite_eq_left h

theorem placeMap_chart (f : X → X) (x : X) : e.placeMap f (e.chart x) = e.chart (f x) := by
  rw [e.placeMap_inside f (e.in_target x),e.inverse_left]

theorem placeMap_fixed {f : X → X} {K : Set X} (h : ∀ x ∉ K, f x = x) {y : Y}
    (hy : y ∉ e.chart '' K) : e.placeMap f y = y := by
  by_cases ht : y ∈ e.chart.target
  · have hx : e.chart.symm y ∉ K := fun hx ↦ hy ⟨_,hx,e.chart.right_inv ht⟩
    rw [e.placeMap_inside _ ht,h _ hx,e.chart.right_inv ht]
  · exact ite_eq_right ht

theorem smooth_placeMap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → X → X} (hf : ContDiff ℝ ∞ f.uncurry)
    {K : Set X} (hK : IsCompact K) (h : ∀ p x, x ∉ K → f p x = x) :
    ContDiff ℝ ∞ (fun z : P × Y ↦ e.placeMap (f z.1) z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z.2 ∈ e.chart.target
  · have hn := (e.chart.open_target.preimage continuous_snd).mem_nhds hz
    have he := e.smooth.contDiffAt.comp z (hf.contDiffAt.comp (f := fun w : P × Y ↦ (w.1,e.chart.symm w.2))
      z (contDiffAt_fst.prodMk ((e.smoothAt_inverse hz).comp z contDiffAt_snd)))
    apply he.congr_of_eventuallyEq
    filter_upwards [hn] with w hw
    exact e.placeMap_inside _ hw
  · have he : z.2 ∉ e.chart '' K := fun ⟨x,_,hx⟩ ↦ hz (hx ▸ e.in_target x)
    have hn := ((hK.image e.smooth.continuous).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds he
    apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [hn] with w hw
    exact e.placeMap_fixed (h w.1) hw

private theorem placeMap_inverse (f : Equiv.Perm X) (y : Y) :
    e.placeMap f.symm (e.placeMap f y) = y := by
  by_cases hy : y ∈ e.chart.target
  · rw [e.placeMap_inside _ hy,e.placeMap_chart,Equiv.symm_apply_apply,e.chart.right_inv hy]
  · simp [placeMap,hy]

def placeDiffeomorph (f : X ≃ₘ[ℝ] X) {K : Set X} (hK : IsCompact K) (h : ∀ x ∉ K, f x = x) :
    Y ≃ₘ[ℝ] Y where
  toFun := e.placeMap f
  invFun := e.placeMap f.symm
  left_inv := e.placeMap_inverse f.toEquiv
  right_inv := e.placeMap_inverse f.toEquiv.symm
  contMDiff_toFun := by
    have H := e.smooth_placeMap (f := fun (_ : ℝ) x ↦ f x) (f.contDiff.comp contDiff_snd) hK (fun _ ↦ h)
    exact (H.comp (f := fun y : Y ↦ ((0:ℝ),y)) (by fun_prop)).contMDiff
  contMDiff_invFun := by
    have hi (x : X) (hx : x ∉ K) : f.symm x = x :=
      (congrArg f.symm (h x hx).symm).trans (f.symm_apply_apply x)
    have H := e.smooth_placeMap (f := fun (_ : ℝ) x ↦ f.symm x) (f.symm.contDiff.comp contDiff_snd)
      hK (fun _ ↦ hi)
    exact (H.comp (f := fun y : Y ↦ ((0:ℝ),y)) (by fun_prop)).contMDiff

def placeMotion (F : CompactMotion X) : CompactMotion Y := by
  let K := F.supported.choose
  have hk : IsCompact K := F.supported.choose_spec.1
  have h := F.supported.choose_spec.2
  refine {
    path := fun t ↦ e.placeDiffeomorph (F.path t) hk (h t)
    smooth := e.smooth_placeMap (f := fun t x ↦ F.path t x) F.smooth hk h
    smooth_inv := e.smooth_placeMap (f := fun t x ↦ (F.path t).symm x) F.smooth_inv hk ?_
    start := ?_
    supported := ⟨e.chart '' K,hk.image e.smooth.continuous,fun t _ hy ↦ e.placeMap_fixed (h t) hy⟩ }
  · intro t x hx
    exact (congrArg (F.path t).symm (h t x hx).symm).trans ((F.path t).symm_apply_apply x)
  · ext1 y
    change e.placeMap (F.path 0) y = y
    rw [F.start]
    by_cases hy : y ∈ e.chart.target
    · exact (e.placeMap_inside _ hy).trans (e.chart.right_inv hy)
    · exact ite_eq_right hy

theorem placeMotion_apply (F : CompactMotion X) (t : ℝ) (y : Y) :
    (e.placeMotion F).path t y = e.placeMap (F.path t) y := rfl

theorem placeMotion_at_chart (F : CompactMotion X) (t : ℝ) (x : X) :
    (e.placeMotion F).path t (e.chart x) = e.chart (F.path t x) := e.placeMap_chart _ x

/-- The embedded motions commute at the endpoint when only their endpoint
supports are disjoint. Their ambient fillings may intersect. -/
theorem commute_endpoints {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    (e' : SmoothPlacement X' Y) (F : CompactMotion X) (G : CompactMotion X')
    {K : Set X} {L : Set X'} (hF : ∀ x ∉ K, F.path 1 x = x) (hG : ∀ x ∉ L, G.path 1 x = x)
    (hd : Disjoint (e.chart '' K) (e'.chart '' L)) :
    Function.Commute ((e.placeMotion F).path 1) ((e'.placeMotion G).path 1) := by
  let f := ((e.placeMotion F).path 1).toEquiv
  let g := ((e'.placeMotion G).path 1).toEquiv
  have he : Equiv.Perm.Disjoint f g := by
    intro y
    by_cases hy : y ∈ e.chart '' K
    · exact Or.inr (e'.placeMap_fixed hG (fun h ↦ Set.disjoint_left.mp hd hy h))
    · exact Or.inl (e.placeMap_fixed hF hy)
  exact fun y ↦ DFunLike.congr_fun he.commute.eq y

theorem isotopy_of_bounded_chart (e : SmoothPlacement X E) (F : CompactMotion X)
    {r : ℝ} (hr : r < 1) (hb : ∀ x : X, ‖e.chart x‖ ≤ r) :
    Nonempty (MonodromyIsotopy ((e.placeMotion F).path 1)) := by
  let G := e.placeMotion F
  refine ⟨⟨G.path,G.smooth,G.smooth_inv,G.start,rfl,r,hr,fun t _ x hx ↦ ?_⟩⟩
  by_cases h : x ∈ e.chart.target
  · exact (not_le_of_gt hx ((e.chart.right_inv h) ▸ hb (e.chart.symm x))).elim
  · exact ite_eq_right h

end SmoothPlacement
end
end Submission.Obl.Surgery__localizedTetrahedronTori
