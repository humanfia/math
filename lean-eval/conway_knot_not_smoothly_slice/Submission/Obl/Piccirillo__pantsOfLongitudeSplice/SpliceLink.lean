import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.Complement
import Submission.Lib.KirbySplice

/-! The three circuits in a longitude splice and their signed edge chains. -/

namespace Submission.Obl.Piccirillo__pantsOfLongitudeSplice

open Set Submission.Lib.KirbyBands Submission.Lib.KirbyPictures Submission.Lib.KirbySplice
open Submission.Obl.Piccirillo__zeroLinkOfBalancedCone (fills)

def pathEdges (x : Point) (m : Loop) (y : Point) : List Edge :=
  (x :: m).zip (m ++ [y])

theorem pathEdges_cons (x z y : Point) (m : Loop) :
    pathEdges x (z::m) y = (x,z) :: pathEdges z m y := rfl

theorem pathEdges_snoc (x z y : Point) (m : Loop) :
    pathEdges x (m++[z]) y = pathEdges x m z ++ [(z,y)] := by
  induction m generalizing x with
  | nil => rfl
  | cons b m ih => exact congrArg ((x,b) :: ·) (ih b)

theorem pathEdges_reverse (x y : Point) (m : Loop) :
    pathEdges y m.reverse x = (pathEdges x m y).reverse.map Prod.swap := by
  induction m generalizing x with
  | nil => rfl
  | cons b m ih =>
    simp [List.reverse_cons,pathEdges_snoc,pathEdges_cons,ih]

theorem edges_circuit (x y : Point) (a b : Loop) :
    edges (circuit x y a b) = pathEdges x a y ++ pathEdges y b.reverse x := by
  have rot : ((x::a) ++ y::b.reverse).rotate 1 = (a++[y]) ++ (b.reverse++[x]) := by
    simp [List.rotate_cons_succ]
  simp only [circuit,edges,rot,pathEdges]
  exact List.zip_append (by simp)

theorem carrier_pathEdges (x y : Point) (m : Loop) : carrier (pathEdges x m y) = arc x y m := by
  have eqn : pathEdges x m y = (x::(m++[y])).zip (m++[y]) := by
    induction m generalizing x with
    | nil => rfl
    | cons z m ih => exact congrArg ((x,z) :: ·) (ih z)
  exact congrArg carrier eqn

theorem locus_circuit (x y : Point) (a b : Loop) :
    locus (circuit x y a b) = arc x y a ∪ arc x y b := by
  rw [← carrier_pathEdges,← carrier_pathEdges]
  unfold locus
  rw [edges_circuit,pathEdges_reverse]
  ext z
  simp [carrier,List.mem_append,or_and_right,exists_or,segment_symm (𝕜 := ℚ)]

noncomputable def edgeChain (l : List Edge) : Edge →₀ ℤ :=
  (l.map fun e => orientedEdge e.1 e.2).sum

theorem circuit_chain (x y : Point) (a b : Loop) : edgeChain (edges (circuit x y a b)) =
    edgeChain (pathEdges x a y) - edgeChain (pathEdges x b y) := by
  rw [edges_circuit,pathEdges_reverse]
  simp only [edgeChain,List.map_append,List.sum_append,List.map_map,List.map_reverse,List.sum_reverse]
  rw [sub_eq_add_neg,List.sum_neg]
  simp [orientedEdge,Function.comp_def,List.map_map,Prod.swap]

theorem balancedCone_congr_right {u v w : Loop} (h : BalancedCone u v) (hw : Simple w)
    (hl : locus w = locus v) : BalancedCone u w := by
  have hz : ZeroLink u w := by
    simpa only [ZeroLink,hl] using Submission.Piccirillo.zeroLinkOfBalancedCone u v h
  exact balancedCone_of_zeroLink h.1 hw (hl ▸ h.2.2.1) hz

theorem balancedCone_congr_left {u v w : Loop} (h : BalancedCone u v) (hw : Simple w)
    (hl : locus w = locus u) : BalancedCone w v :=
  balancedCone_swap (balancedCone_congr_right (balancedCone_swap h) hw hl)

/-- The returning arc cancels in the difference of the two moving-cuff chains.
The equality-of-locus hypotheses permit arbitrary subdivisions and either orientation. -/
theorem detour_balanced_stationary {r k p q : Loop} (valid : (Diagram.mk r q k).Valid)
    (h : Detour r k p q) : BalancedCone k q := by
  obtain ⟨v,x,y,a,b,t,_,_,_,hab,hat,hbt,lh,lp,lq,hkh,hpk⟩ := h
  have H := balancedCone_congr_right hkh hab lh
  have P := balancedCone_congr_left hpk hat lp
  have hzH := Submission.Piccirillo.zeroLinkOfBalancedCone _ _ (balancedCone_swap H)
  have hzP := Submission.Piccirillo.zeroLinkOfBalancedCone _ _ P
  change edgeChain (edges (circuit x y a b)) ∈ fills (locus k) at hzH
  change edgeChain (edges (circuit x y a t)) ∈ fills (locus k) at hzP
  rw [circuit_chain] at hzH hzP
  have hzQ : ZeroLink (circuit x y b t) k := by
    change edgeChain (edges (circuit x y b t)) ∈ fills (locus k)
    rw [circuit_chain]
    convert (fills (locus k)).sub_mem hzP hzH using 1
    abel
  exact balancedCone_congr_right
    (balancedCone_of_reverse_zeroLink hbt hkh.1 (lq ▸ valid.2.2.2.2.2) hzQ)
    valid.2.1 lq.symm

end Submission.Obl.Piccirillo__pantsOfLongitudeSplice
