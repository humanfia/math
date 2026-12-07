-- Adapted from o050, session x0264, Submission/Obl/Piccirillo__handleAtlasesOfPantsSlide/SquareCuffs.lean (1c72bc7).
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion.RadialMarking
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion.Cuffs
import Submission.Lib.KirbyPants

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion

open Set Metric Function LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.PantsBlock
open Submission.Lib.KirbyPants (realRim realRectangle realInside)
open Submission.Lib.MarkedHandles (redCircle compIsotopy)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk

noncomputable section

/-- The sup-norm level set is the rectangular rim in the planar coordinates. -/
def squareCuff (i : Fin 3) : Set Plane :=
  {x | ‖x-center i‖ = if i = 2 then 3 else 3/4}

theorem squareCuff_eq (i : Fin 3) :
    squareCuff i = ![realRim (-11/4) (-5/4) (-3/4) (3/4),
      realRim (5/4) (11/4) (-3/4) (3/4), realRim (-3) 3 (-3) 3] i := by
  ext x
  obtain ⟨x,y⟩ := x
  fin_cases i <;>
    norm_num [squareCuff,center,Prod.norm_def,Real.norm_eq_abs,realRim,realRectangle,realInside,
      le_antisymm_iff, max_le_iff, ← not_lt, max_lt_iff, abs_le, abs_lt] <;> grind

private def halfSide (i : Fin 3) : ℝ := if i = 2 then 3 else 3/4
private def innerBound (i : Fin 3) : ℝ := if i = 2 then 29/10 else 2/3
private def outerBound (i : Fin 3) : ℝ := if i = 2 then 22/5 else 6/5
private def tubeShell (i : Fin 3) := cuffShell (center i) (innerBound i) (outerBound i)
private def squareAt (i : Fin 3) := (fun x : Plane => (x,(0:ℝ))) '' squareCuff i
private def roundAt (i : Fin 3) := (fun u : Plane => collarPoint i u 0) '' circle1

private theorem direction_bounds (u : CuffAngle) : 7/10 < ‖(u:Plane)‖ ∧ ‖(u:Plane)‖ ≤ 1 := by
  let x := (u : Plane).1
  let y := (u : Plane).2
  have h : x^2+y^2 = 1 := u.2
  change 7/10 < max |x| |y| ∧ max |x| |y| ≤ 1
  constructor
  · by_contra! hn
    obtain ⟨hx,hy⟩ := max_le_iff.mp hn
    have xx := sq_le_sq₀ (abs_nonneg x) (show 0 ≤ (7:ℝ)/10 by norm_num) |>.mpr hx
    have yy := sq_le_sq₀ (abs_nonneg y) (show 0 ≤ (7:ℝ)/10 by norm_num) |>.mpr hy
    rw [sq_abs] at xx yy
    linarith
  · apply max_le <;> apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp <;>
      simp only [sq_abs,one_pow] <;> nlinarith [sq_nonneg x,sq_nonneg y]

private theorem sq_graph (i : Fin 3) :
    range (fun u : CuffAngle => (center i + (halfSide i / ‖(u:Plane)‖) • (u:Plane), (0:ℝ))) =
      squareAt i := by
  have s : 0 < halfSide i := by unfold halfSide; split <;> norm_num
  ext p
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨_,?_,rfl⟩
    change ‖center i + (halfSide i / ‖(u:Plane)‖) • (u:Plane) - center i‖ = halfSide i
    have pos : 0 < ‖(u:Plane)‖ := lt_trans (by norm_num : (0:ℝ) < 7/10) (direction_bounds u).1
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (div_nonneg s.le pos.le),
      div_mul_cancel₀ _ pos.ne']
  · rintro ⟨x,(hx : ‖x-center i‖ = halfSide i),rfl⟩
    let v := x - center i
    have hv : v ≠ 0 := fun h => s.ne' (by simpa [v,h] using hx.symm)
    have hr : 0 < radius v := (radius_nonneg v).lt_of_ne' (fun h => hv (radius_eq_zero.mp h))
    let u : CuffAngle := ⟨direction v,direction_mem hr⟩
    have back : radius v • (u:Plane) = v := smul_direction v
    have rad : radius v * ‖(u:Plane)‖ = halfSide i := by
      rw [← Real.norm_of_nonneg hr.le, ← norm_smul, back]
      exact hx
    have nu : ‖(u:Plane)‖ ≠ 0 := (lt_trans (by norm_num : (0:ℝ) < 7/10) (direction_bounds u).1).ne'
    have hd : halfSide i / ‖(u:Plane)‖ = radius v := (div_eq_iff nu).mpr rad.symm
    refine ⟨u,Prod.ext ?_ rfl⟩
    change center i + (halfSide i / ‖(u:Plane)‖) • (u:Plane) = x
    rw [hd,back]
    dsimp [v]
    abel

private theorem shell_inside (i : Fin 3) : tubeShell i ⊆ block := by
  rintro ⟨x,z⟩ ⟨⟨lo,hi⟩,ht⟩
  obtain ⟨s₀,s₁,s₂⟩ := distance_bounds x
  change (innerBound i ≤ rimDistance i x) at lo
  change (rimDistance i x ≤ outerBound i) at hi
  change radius x ≤ 9/2 ∧ 1/2 ≤ rimDistance 0 x ∧ 1/2 ≤ rimDistance 1 x ∧ |z| ≤ 1
  have hz := abs_le.mpr ht
  have h2 : rimDistance 2 x = radius x := by simp [rimDistance,center]
  fin_cases i <;> norm_num [innerBound,outerBound,h2] at lo hi <;>
    exact ⟨by linarith,by linarith,by linarith,hz⟩

private theorem graph_radius_bounds (i : Fin 3) (u : CuffAngle) :
    halfSide i / ‖(u:Plane)‖ ∈ Ioo (innerBound i) (outerBound i) := by
  have un : 0 < ‖(u:Plane)‖ := lt_trans (by norm_num : (0:ℝ) < 7/10) (direction_bounds u).1
  have h := direction_bounds u
  change innerBound i < halfSide i / _ ∧ halfSide i / _ < outerBound i
  rw [lt_div_iff₀ un,div_lt_iff₀ un]
  unfold innerBound halfSide outerBound
  split <;> constructor <;> linarith [h.1,h.2]

private theorem mark_one_square (P : Chart) (i : Fin 3) :
    ∃ A : TopAmbientIsotopy, A.H 1 '' (P.coord '' roundAt i) = P.coord '' squareAt i ∧
      ∀ t, EqOn (A.H t) id (P.coord '' tubeShell i)ᶜ := by
  let ρ (u : CuffAngle) := halfSide i / ‖(u:Plane)‖
  have un (u : CuffAngle) : 0 < ‖(u:Plane)‖ := lt_trans (by norm_num : (0:ℝ) < 7/10) (direction_bounds u).1
  have cρ : Continuous ρ := continuous_const.div continuous_subtype_val.norm (fun u => (un u).ne')
  have rpos : 0 < innerBound i := by unfold innerBound; split <;> norm_num
  have base : baseRadius i ∈ Ioo (innerBound i) (outerBound i) := by
    unfold baseRadius innerBound outerBound; split <;> norm_num
  obtain ⟨A,hA,fix⟩ := mark_radial_graph P.coord (center i) rpos base ρ cρ (graph_radius_bounds i)
    ((shell_inside i).trans P.definedOn)
  refine ⟨A,?_,fix⟩
  have hR : roundAt i = range (fun u : CuffAngle => (center i+baseRadius i • (u:Plane),(0:ℝ))) := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,(collarPoint_zero i u).symm⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u,u.2,collarPoint_zero i u⟩
  rw [hR,← sq_graph i,← range_comp,← range_comp,← range_comp]
  exact congrArg range (funext hA)

private theorem round_in (i : Fin 3) : roundAt i ⊆ tubeShell i := by
  rintro _ ⟨u,hu,rfl⟩
  change collarPoint i u 0 ∈ tubeShell i
  rw [collarPoint_zero]
  change radius (center i + baseRadius i • u - center i) ∈ Icc _ _ ∧ (0:ℝ) ∈ Icc _ _
  rw [add_sub_cancel_left,radius_smul,mem_circle.mp hu,mul_one]
  unfold innerBound baseRadius outerBound
  split <;> norm_num

private theorem square_in (i : Fin 3) : squareAt i ⊆ tubeShell i := by
  rw [← sq_graph]
  rintro _ ⟨u,rfl⟩
  have hr := graph_radius_bounds i u
  have h0 : 0 < innerBound i := by unfold innerBound; split <;> norm_num
  change radius (center i + _ • (u:Plane) - center i) ∈ Icc _ _ ∧ (0:ℝ) ∈ Icc _ _
  rw [add_sub_cancel_left,radius_smul,mem_circle.mp u.2,abs_of_pos (h0.trans hr.1),mul_one]
  exact ⟨⟨hr.1.le,hr.2.le⟩,by norm_num⟩

private theorem round_away {i j : Fin 3} (hij : i < j) : Disjoint (tubeShell i) (roundAt j) := by
  apply disjoint_left.mpr
  rintro _ ⟨hr,_⟩ ⟨u,hu,rfl⟩
  let x := (collarPoint j u 0).1
  change rimDistance i x ∈ Icc (innerBound i) (outerBound i) at hr
  have h : rimDistance j x = baseRadius j := by
    simpa only [x,cuffRadius,Prod.fst_zero,mul_zero,zero_div,add_zero] using
      distance_collarPoint j hu (v := 0) (by norm_num)
  have ⟨a,b,c⟩ := distance_bounds x
  have h2 : rimDistance 2 x = radius x := by simp [rimDistance,center]
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    norm_num [innerBound,outerBound,baseRadius,h2] at h hr <;> linarith [hr.2]

private theorem small_square_radius (i : Fin 3) (hi : i ≠ 2) {x : Plane} (hx : x ∈ squareCuff i) :
    radius x < 29/10 := by
  rcases x with ⟨x,y⟩
  rw [squareCuff_eq] at hx
  have box : |x| ≤ 11/4 ∧ |y| ≤ 3/4 := by
    fin_cases i <;> norm_num at hi <;>
      norm_num [realRim,realRectangle,realInside,abs_le] at hx ⊢ <;> grind
  have a := (sq_le_sq₀ (abs_nonneg x) (show 0 ≤ (11:ℝ)/4 by norm_num)).mpr box.1
  have b := (sq_le_sq₀ (abs_nonneg y) (show 0 ≤ (3:ℝ)/4 by norm_num)).mpr box.2
  rw [sq_abs] at a b
  have H := radius_sq (x,y)
  change radius (x,y)^2 = x^2+y^2 at H
  nlinarith

private theorem square_away {i j : Fin 3} (hij : i < j) : Disjoint (squareAt i) (tubeShell j) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨hr,_⟩
  change rimDistance j x ∈ Icc (innerBound j) (outerBound j) at hr
  by_cases hj : j = 2
  · subst j
    have bound := small_square_radius i (ne_of_lt hij) hx
    have h : rimDistance 2 x = radius x := by simp [rimDistance,center]
    norm_num [innerBound,outerBound,h] at hr
    exact bound.not_ge hr.1
  · have hs := (square_in i ⟨x,hx,rfl⟩).1
    change rimDistance i x ∈ Icc (innerBound i) (outerBound i) at hs
    have h := (distance_bounds x).1
    have im : i = 0 := by omega
    have jm : j = 1 := by omega
    subst i
    subst j
    norm_num [innerBound,outerBound] at hr hs
    linarith [hr.2,hs.2]

/-- In a single product chart the two inner circles move to squares of half-side 3/4
and the outer circle moves to the square of half-side 3. Every stage stays off red. -/
theorem mark_square_cuffs (P : Chart) :
    ∃ A : TopAmbientIsotopy, (∀ t, EqOn (A.H t) id redCircle) ∧
      ∀ i, A.H 1 '' range (P.knot i).curve =
        (fun x : Plane => P.coord (x,(0:ℝ))) '' squareCuff i := by
  choose H move fix using mark_one_square P
  have fixed {i : Fin 3} {S : Set (Plane × ℝ)} (sub : S ⊆ block)
      (sep : Disjoint (tubeShell i) S) : ∀ t, EqOn ((H i).H t) id (P.coord '' S) := by
    intro t y hy
    apply fix i t
    rintro ⟨p,hp,ep⟩
    obtain ⟨q,hq,eq⟩ := hy
    have equal := P.coord.injOn (P.definedOn (shell_inside i hp)) (P.definedOn (sub hq)) (ep.trans eq.symm)
    exact disjoint_left.mp sep hp (equal ▸ hq)
  have before {i j : Fin 3} (h : i < j) :
      (H i).H 1 '' (P.coord '' roundAt j) = P.coord '' roundAt j :=
    (fixed ((round_in j).trans (shell_inside j)) (round_away h) 1).image_eq_self
  have after {i j : Fin 3} (h : i < j) :
      (H j).H 1 '' (P.coord '' squareAt i) = P.coord '' squareAt i :=
    (fixed ((square_in i).trans (shell_inside i)) (square_away h).symm 1).image_eq_self
  have red (i : Fin 3) (t : ℝ) : EqOn ((H i).H t) id redCircle := by
    intro y hy
    apply fix i t
    intro h
    exact disjoint_left.mp P.avoidsRed (image_mono (shell_inside i) h) hy
  let A := compIsotopy (H 2) (compIsotopy (H 1) (H 0))
  refine ⟨A,?_,fun i => ?_⟩
  · intro t x hx
    change (H 2).H t ((H 1).H t ((H 0).H t x)) = x
    simp only [red 0 t hx,id_eq,red 1 t hx,red 2 t hx]
  · have cuff := P.cuff i
    rw [← cuff,show (fun u => P.coord (collarPoint i u 0)) '' circle1 = P.coord '' roundAt i from
      (image_image ..).symm,show (fun x : Plane => P.coord (x,(0:ℝ))) '' squareCuff i =
      P.coord '' squareAt i from (image_image ..).symm]
    change ((H 2).H 1 ∘ (H 1).H 1 ∘ (H 0).H 1) '' _ = _
    rw [image_comp,image_comp]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · rw [move 0,after (i := 0) (j := 1) (by decide),after (i := 0) (j := 2) (by decide)]
    · rw [before (i := 0) (j := 1) (by decide),move 1,after (i := 1) (j := 2) (by decide)]
    · rw [before (i := 0) (j := 2) (by decide),before (i := 1) (j := 2) (by decide),move 2]

theorem squareCuff_in_block (i : Fin 3) {x : Plane} (hx : x ∈ squareCuff i) :
    (x,(0:ℝ)) ∈ block :=
  shell_inside i (square_in i ⟨x,hx,rfl⟩)

end
end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion
