import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PairedLoop

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function
open Schoenflies (Plane IsArcBetween IsPolygonal IsJordanCurve)
open MeridianBall (triangle)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

/-- The four marked arcs of a simple polygon on a common parameter disk.
Its long arcs are strictly separated, and the other two remain in the two
prescribed cap planes. -/
structure CapPolygon (A : Set Plane) (H : Plane → ℝ) (σ : A → ℝ) (l r : ℝ) where
  first : CapCrossing A H l r
  second : CapCrossing A H l r
  separator : ℝ
  below : ∀ x : A, x.val ∈ first.carrier → σ x < separator
  above : ∀ x : A, x.val ∈ second.carrier → separator < σ x
  bottom : Set Plane
  top : Set Plane
  bottom_arc : IsArcBetween bottom second.left first.left
  top_arc : IsArcBetween top first.right second.right
  bottom_poly : IsPolygonal bottom
  top_poly : IsPolygonal top
  bottom_height : ∀ z ∈ bottom, H z = l
  top_height : ∀ z ∈ top, H z = r
  jordan : IsJordanCurve ((first.carrier ∪ top) ∪ (second.carrier ∪ bottom))
  polygonal : IsPolygonal ((first.carrier ∪ top) ∪ (second.carrier ∪ bottom))
  inside : (first.carrier ∪ top) ∪ (second.carrier ∪ bottom) ⊆ interior A

/-- A marked disk with a median raised into the upper collar has a
polygon joining its two PL caps along two strictly separated arcs. Only
the two collar intervals need finite height formulas. -/
theorem cap_polygon_of_height (p : AffineBasis (Fin 3) ℝ Plane) (F : C(triangle p,Plane))
    (fix : ∀ x : triangle p, x.val ∈ frontier (triangle p) → F x = x.val)
    (H : C(Plane,ℝ)) {a b c d lo hi : ℝ} (ab : a < b) (bc : b ≤ c) (cd : c < d)
    (los : 0 < lo) (interval : lo < hi) (his : hi < 1)
    (rim : ∀ z ∈ frontier (triangle p), H z ≤ a)
    (topper : ∀ x : triangle p, F x ∈ middleFibers p lo hi → d ≤ H x.val)
    (lowF highF : Finset (Plane →ᵃ[ℝ] ℝ))
    (lowAff : ∀ x : triangle p, H x.val ∈ Ioo a b → ∃ L ∈ lowF, H x.val = L x.val)
    (highAff : ∀ x : triangle p, H x.val ∈ Ioo c d → ∃ L ∈ highF, H x.val = L x.val) :
    ∃ l ∈ Ioo a b, ∃ r ∈ Ioo c d, Nonempty (CapPolygon (triangle p) H (fun x => p.coord 2 (F x)) l r) := by
  let A := triangle p
  let h := H.restrict A
  have lowRim (x : A) (hz : x.val ∈ frontier A) : h x ≤ a := rim x.val hz
  obtain ⟨l,hl,L,_,inL,eqL⟩ := regular_cap_level_between p h ab lowRim lowF lowAff
  obtain ⟨r,hr,R,_,inR,eqR⟩ := regular_cap_level_between p h cd
    (fun x hz => (lowRim x hz).trans (ab.le.trans bc)) highF highAff
  have lr : l < r := hl.2.trans (bc.trans_lt hr.1)
  let σ (x : A) := p.coord 2 (F x)
  have allStrips := fun u v lu uv vh => crossing_in_strip p F fix H lr los his
    (fun z hz => (rim z hz).trans hl.1.le) (fun x hx => hr.2.le.trans (topper x hx)) (u := u) (v := v) lu uv vh
  obtain ⟨J,j,K,k,C,D,s,cl,dl,cr,dr,below,above⟩ := two_crossings_on_same_rims interval σ allStrips L R
    (fun z hz eq => (eqL ⟨z,hz⟩).1 eq) (fun z hz eq => (eqR ⟨z,hz⟩).1 eq)
  have jLevel (z : Plane) (hz : z ∈ J.carrier) : H z = l :=
    (eqL ⟨z,interior_subset (inL J j hz)⟩).2 ⟨J,j,hz⟩
  have kLevel (z : Plane) (hz : z ∈ K.carrier) : H z = r :=
    (eqR ⟨z,interior_subset (inR K k hz)⟩).2 ⟨K,k,hz⟩
  have apart : Disjoint C.carrier D.carrier := disjoint_left.mpr fun z hz ht =>
    (below ⟨z,C.inside hz⟩ hz).asymm (above _ ht)
  obtain ⟨B,bsub,T,tsub,bf,tf,ba,ta,jordan,poly⟩ := join_crossings_on_rims lr C D apart J K
    jLevel kLevel cl dl cr dr
  have ins (X : CapCrossing A H l r) : X.carrier ⊆ interior A := by
    intro z hz
    by_contra ho
    have small := rim z ⟨subset_closure (X.inside hz),ho⟩
    by_cases eq : z = X.left
    · have Hval := (congrArg H eq).trans X.left_height
      linarith [hl.1]
    by_cases endpt : z = X.right
    · have Hval := (congrArg H endpt).trans X.right_height
      linarith [hl.1]
    linarith [(X.between z hz eq endpt).1,hl.1]
  exact ⟨l,hl,r,hr,⟨⟨C,D,s,below,above,B,T,ba,ta,bf,tf,
    fun z hz => jLevel z (bsub hz),fun z hz => kLevel z (tsub hz),jordan,poly,
    union_subset (union_subset (ins C) (tsub.trans (inR K k)))
      (union_subset (ins D) (bsub.trans (inL J j)))⟩⟩⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
