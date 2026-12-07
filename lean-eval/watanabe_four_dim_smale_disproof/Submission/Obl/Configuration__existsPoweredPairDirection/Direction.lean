import Submission.Obl.Configuration__existsPoweredPairDirection.Smoothing

namespace Submission.Obl.Configuration__existsPoweredPairDirection

open Submission.Lib TetrahedronIntegral TetrahedronDegree
open Submission.Obl.Configuration__existsClutchingPropagator
open NormedSpace Metric Filter Topology
open scoped ContDiff unitInterval

noncomputable section

def pairBase (q : Base) (x y : E) : TruncationSpace := (q, center x y, ‖y-x‖/2)

def normalizedField {p : SmoothLoop} (F : SmoothField p) (z : PolarChart) := normalize (F.map (midChart z))

theorem onPair_field {p : SmoothLoop} (F : SmoothField p) (q : Base) (x y : E) :
    onPair (normalizedField F) (q,x,y) = normalize (F.map (pairBase q x y, normalize (y-x))) := by
  unfold onPair normalizedField midChart pairBase center
  dsimp only
  rw [half_smul_normalize]

theorem ends_pairBase (q : Base) (x y : E) :
    ends (pairBase q x y) (normalize (y-x)) = (q,x,y) := by
  unfold ends pairBase center
  dsimp only
  rw [half_smul_normalize]
  congr 2 <;> module

theorem field_on_boundary_pair {p : SmoothLoop} (F : SmoothField p) {q : Base} (hq : q ∈ square)
    {x y : E} (hne : x ≠ y) (hf : forced (pairBase q x y))
    (hb : boundaryVector p (pairBase q x y) (normalize (y-x)) =
      outer p (pairBase q x y) (normalize (y-x))) :
    onPair (normalizedField F) (q,x,y) = poweredDirection F.degree (exteriorDifference p (q,x,y)) := by
  have hd : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have he := smul_outer p (v := pairBase q x y) hq (normalize (y-x))
  rw [ends_pairBase] at he
  rw [onPair_field, F.boundary (pairBase q x y) _ hq (by change 0 ≤ ‖y-x‖/2; positivity) hf,
    normalize_rawPower, hb, ← he, poweredDirection_smul]
  change 0 < 2 * (‖y-x‖/2)
  positivity

def directionMapOfField {p : SmoothLoop} (F : SmoothField p) : DirectionMap p where
  degree := F.degree
  degree_pos := F.positive
  degree_even := F.even
  toFun := normalizedField F
  smooth z hq hr hu := by
    obtain ⟨q,x,r,u⟩ := z
    let z : PolarChart := (q,x,r,u)
    have hn : F.map (midChart z) ≠ 0 :=
      F.nonzero (midChart z).1 (midChart z).2 hq (div_nonneg hr (by norm_num)) hu
    exact (smooth_normalize hn).comp (f := F.map ∘ midChart) z
      ((F.smooth (midChart z) hq).comp z smooth_midChart.contDiffAt)
  unit z hq hr hu :=
    norm_normalize (F.nonzero (midChart z).1 (midChart z).2 hq (div_nonneg hr (by norm_num)) hu)
  symmetric := by
    rintro ⟨q,x,y⟩ hq _
    change onPair (normalizedField F) (q,y,x) = onPair (normalizedField F) (q,x,y)
    rw [onPair_field, onPair_field]
    dsimp only [pairBase]
    rw [center_swap x y, ← neg_sub y x, norm_neg, normalize_neg]
    exact congrArg NormedSpace.normalize (F.symmetric (pairBase q x y) (normalize (y-x)) hq)
  collision := by
    intro q hq x u _
    change normalize (F.map ((q,x+(0/2:ℝ) • u, 0/2),u)) = _
    rw [zero_div, zero_smul, add_zero, F.boundary (q,x,0) u hq le_rfl (by simp [forced]),
      normalize_rawPower,boundaryVector_collision p hq]
  exterior := by
    refine ⟨15,by norm_num,?_⟩
    rintro ⟨q,x,y⟩ hq hne hR
    let v := pairBase q x y
    have h : 10 ≤ ‖v.2.1‖ ∨ 4 ≤ v.2.2 := by
      change 15 < max ‖x‖ ‖y‖ at hR
      have hl : ‖(1/2:ℝ) • (y-x)‖ = ‖y-x‖/2 := by rw [norm_smul]; norm_num; ring
      have hx := norm_sub_le (center x y) ((1/2:ℝ) • (y-x))
      rw [show center x y - (1/2:ℝ) • (y-x) = x by simp [center],hl] at hx
      have hy := norm_add_le (center x y) ((1/2:ℝ) • (y-x))
      rw [show center x y + (1/2:ℝ) • (y-x) = y by unfold center; module, hl] at hy
      change 10 ≤ ‖center x y‖ ∨ 4 ≤ ‖y-x‖/2
      grind
    apply field_on_boundary_pair F hq hne
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact boundaryVector_far p hq (by change 0 ≤ ‖y-x‖/2; positivity)
        (norm_normalize (sub_ne_zero.mpr hne.symm)) h
  bottom := by
    intro t ht x y hne
    let t' : I := ⟨t,ht⟩
    have hq : (0,t) ∈ square := ⟨⟨le_rfl,zero_le_one⟩,ht⟩
    rw [field_on_boundary_pair F hq hne (Or.inl rfl)]
    · simp [exteriorDifference]
    · dsimp only [pairBase]
      rw [boundaryVector_bottom p t']
      simp [outer]
  top := by
    intro t ht x y hne
    let t' : I := ⟨t,ht⟩
    have hq : (1,t) ∈ square := ⟨⟨zero_le_one,le_rfl⟩,ht⟩
    rw [field_on_boundary_pair F hq hne (Or.inr (Or.inl rfl))]
    · simp [exteriorDifference]
    · dsimp only [pairBase]
      rw [boundaryVector_top p t']
      simp [outer,t']
  left := by
    intro s hs x y hne
    let s' : I := ⟨s,hs⟩
    have hq : (s,0) ∈ square := ⟨hs,⟨le_rfl,zero_le_one⟩⟩
    have hm : motionAt p 0 = id := motion_at_based_time p p.path.source
    have hev (w : E) : p.motion (0,w) = w := congrFun hm w
    rw [field_on_boundary_pair F hq hne (Or.inr (Or.inr (Or.inl rfl)))]
    · simp [exteriorDifference,hev]
    · change boundaryVector p (((s':ℝ),((0:I):ℝ)),_,_) _ = _
      rw [boundaryVector_based p p.path.source]
      simp [outer,pairBase,hm,chordDerivative,← add_smul]
  right := by
    intro s hs x y hne
    let s' : I := ⟨s,hs⟩
    have hq : (s,1) ∈ square := ⟨hs,⟨zero_le_one,le_rfl⟩⟩
    have hm : motionAt p 1 = id := motion_at_based_time p p.path.target
    have hev (w : E) : p.motion (1,w) = w := congrFun hm w
    rw [field_on_boundary_pair F hq hne (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
    · simp [exteriorDifference,hev]
    · change boundaryVector p (((s':ℝ),((1:I):ℝ)),_,_) _ = _
      rw [boundaryVector_based p p.path.target]
      simp [outer,pairBase,hm,chordDerivative,← add_smul]

theorem exists_of_powerFilling (h : PowerFilling) (p : SmoothLoop) : Nonempty (DirectionMap p) :=
  (smoothField_of_filling h p).map directionMapOfField

end
end Submission.Obl.Configuration__existsPoweredPairDirection
