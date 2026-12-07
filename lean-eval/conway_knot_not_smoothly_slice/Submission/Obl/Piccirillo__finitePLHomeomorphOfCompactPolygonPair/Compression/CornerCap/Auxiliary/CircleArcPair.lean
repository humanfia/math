-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/CircleArcPair.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceCircleFinitePosition

/-! Two unit intervals glued at both endpoints give the additive circle of period two. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.ConicalPointsAmbientSmoothing

open Set Function Topology
open scoped unitInterval
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCircleFinitePosition

/-- The two arcs of a circle have the same fibers as any pair of embedded arcs
with common endpoints and disjoint relative interiors. -/
theorem circle_of_two_arcs {X : Type*} [TopologicalSpace X] [T2Space X]
    (b c : C(I,X)) (hb : Injective b) (hc : Injective c) (h0 : b 0 = c 0) (h1 : b 1 = c 1)
    (cross : ∀ u v, b u = c v → u = 0 ∨ u = 1) :
    Nonempty (Circle ≃ₜ ↥(range b ∪ range c)) := by
  let A := AddCircle (2 : ℝ)
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let u : C(I,A) := ⟨fun t => ((t : ℝ) : A),(AddCircle.continuous_mk' 2).comp continuous_subtype_val⟩
  let v : C(I,A) := ⟨fun t => ((2 - (t : ℝ) : ℝ) : A),
    (AddCircle.continuous_mk' 2).comp (continuous_const.sub continuous_subtype_val)⟩
  have left (z : I) : (z : ℝ) ∈ Ico 0 (0+2 : ℝ) := ⟨z.property.1,by linarith [z.property.2]⟩
  have right (z : I) : 2 - (z : ℝ) ∈ Ioc 0 (0+2 : ℝ) :=
    ⟨by linarith [z.property.2],by linarith [z.property.1]⟩
  have iu : Injective u := fun x y h => Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico
    (p := (2:ℝ)) (a := 0) (left x) (left y)).mp h)
  have iv : Injective v := by
    intro x y h
    have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (2:ℝ)) (a := 0) (right x) (right y)).mp h
    exact Subtype.ext (by linarith)
  have zero : u 0 = v 0 := by
    change ((0 : ℝ) : A) = ((2 - 0 : ℝ) : A)
    rw [sub_zero,AddCircle.coe_period]
    rfl
  have one : u 1 = v 1 := congrArg (fun r : ℝ => (r : A)) (by norm_num)
  have meet (x y : I) (eq : u x = v y) : x = 0 ∨ x = 1 := by
    by_cases y0 : y = 0
    · subst y
      exact Or.inl (iu (eq.trans zero.symm))
    have pos : (0 : ℝ) < y := (bot_lt_iff_ne_bot.mpr y0 : (0 : I) < y)
    have yr : 2-(y:ℝ) ∈ Ico 0 (0+2 : ℝ) := ⟨(right y).1.le,by linarith⟩
    have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (2:ℝ)) (a := 0) (left x) yr).mp eq
    exact Or.inr (Subtype.ext (by change (x : ℝ) = 1; linarith [x.property.2,y.property.2]))
  have cover : range u ∪ range v = univ := by
    apply eq_univ_of_forall
    intro x
    let r := AddCircle.equivIco (2:ℝ) 0 x
    have value : ((r.val : ℝ) : A) = x := AddCircle.coe_equivIco (p := (2:ℝ)) (a := 0)
    by_cases hr : r.val ≤ 1
    · exact Or.inl ⟨⟨r.val,r.property.1,hr⟩,value⟩
    · let t : I := ⟨2-r.val,by linarith [r.property.2],by linarith⟩
      refine Or.inr ⟨t,?_⟩
      change ((2-(2-r.val) : ℝ) : A) = x
      rwa [sub_sub_cancel]
  obtain ⟨e,_⟩ := exists_homeomorph_arcPair u v b c iu iv hb hc zero one h0 h1 meet cross
  exact ⟨(AddCircle.homeomorphCircle (two_ne_zero : (2:ℝ) ≠ 0)).symm.trans
    ((Homeomorph.Set.univ A).symm.trans ((Homeomorph.setCongr cover.symm).trans e))⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.ConicalPointsAmbientSmoothing
