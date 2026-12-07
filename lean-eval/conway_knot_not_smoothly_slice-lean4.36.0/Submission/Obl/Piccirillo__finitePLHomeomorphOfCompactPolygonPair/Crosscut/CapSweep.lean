import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.EndCap
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.ConeChart

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function Metric AffineMap LeanEval.KnotTheory
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Lib.PolygonalMoves (TriangleMove)
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)

noncomputable section

namespace EndCap
variable {δ : ℝ} (E : EndCap δ)

def bend (a b : R3) : R3 → R3 := capShear a b E.far E.level (capSlope a b)
def innerRay (a b : R3) : Set R3 := E.bend a b '' side (capTip b E.far) a
def outerRay (a b : R3) : Set R3 := E.bend a b '' side (capTip b E.far) b
def connector (a b : R3) : Set R3 := E.innerRay a b ∪ E.outerRay a b

theorem connector_side {a b : R3} (dp : 0 < δ) (al : a 1 = E.level) (bl : b 1 = E.level) :
    ∀ x ∈ E.connector a b, E.pole*E.level ≤ E.pole*x 1 := by
  have ray (z : R3) (hz : z 1 = E.level) (x : R3) (hx : x ∈ E.bend a b '' side (capTip b E.far) z) :
      E.pole*E.level ≤ E.pole*x 1 := by
    obtain ⟨q,hq,rfl⟩ := hx
    change q ∈ segment ℝ (capTip b E.far) z at hq
    rw [segment_eq_image_lineMap] at hq
    obtain ⟨t,ht,rfl⟩ := hq
    have y : E.bend a b (lineMap (capTip b E.far) z t) 1 = E.height t :=
      (ray_coord b z E.far t 1).trans (by rw [hz]; rfl)
    exact y ▸ E.cap_side dp ht.2
  exact fun x hx => hx.elim (ray a al x) (ray b bl x)

/-- Sweep a planar cap connector across a single bent cone. Only the moving
cone has to lie in the finite-affine polar chart. The complementary physical
arc can extend through the entire tube. -/
theorem sweep (h : R3 ≃ₜ R3) (dp : 0 < δ) {a b : R3} {B R : Set R3}
    (arc : PolyArc a b B) (band : B ⊆ thinBox δ) (flat : ∀ z ∈ B, z 1 = E.level)
    (aa : a ∈ B) (bb : b ∈ B) (order : a 0 < b 0)
    (F : Finset (R3 →ᵃ[ℝ] R3)) (sel : ∀ z ∈ ball (point 0 E.pole 0) (4*δ), ∃ L ∈ F, h z = L z)
    (rest : PolyArc (h b) (h a) R) (inward : ∀ x ∈ R, E.pole*(h.symm x) 1 ≤ E.pole*E.level)
    (touch : ∀ x ∈ R, (h.symm x) 1 = E.level → x = h a ∨ x = h b) :
    Relation.EqvGen TriangleMove ((h '' B) ∪ R) ((h '' E.connector a b) ∪ R) ∧
      PolyArc (h a) (h b) (h '' E.connector a b) := by
  classical
  obtain ⟨f,cf,ff,fi,im,fa,fb⟩ := arc_clock arc
  let tip := capTip b E.far
  let warp := E.bend a b
  let cone := conePoint tip f
  let g := h ∘ warp ∘ cone
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t ∈ B := im ▸ mem_image_of_mem f ht
  have v (x : R3) (hx : x ∈ coneDomain) : warp (cone x) ∈ ball (point 0 E.pole 0) (4*δ) := by
    obtain ⟨t,s⟩ := cone_parameters hx
    exact E.bent_in_ball dp (band aa) (band bb) (band (mem _ s)) (flat _ (mem _ s)) t
  have wi : Injective warp := capShear_injective a b E.far E.level (capSlope_pos order).le
  have cg : ContinuousOn g coneDomain := h.continuous.comp_continuousOn
    ((capShear_continuous ..).comp_continuousOn (cone_continuous tip cf ff))
  have ic : InjOn cone coneDomain := cone_injective tip fi (fun t ht => flat _ (mem t ht))
    (Ne.symm (E.different dp))
  have ig : InjOn g coneDomain := fun x hx y hy eq => ic hx hy (wi (h.injective eq))
  obtain ⟨G,_,gh⟩ := cone_formulas tip ff
  obtain ⟨Z,zh⟩ := (capShear_formulas a b E.far E.level (capSlope a b)).comp (show Formulas cone from ⟨G,gh⟩)
  let formula := Finset.image₂ AffineMap.comp F Z
  have gf (x : R3) (hx : x ∈ coneDomain) : ∃ L ∈ formula, g x = L x := by
    obtain ⟨M,hM,m⟩ := zh x
    obtain ⟨A,hA,e⟩ := sel _ (v x hx)
    exact ⟨_,Finset.mem_image₂.mpr ⟨A,hA,M,hM,rfl⟩,e.trans (congrArg A m)⟩
  obtain ⟨da,db,dc,ind⟩ := base_frame
  have inDisk := disk_le coneDomain_convex da db dc
  have atA : g baseA = h a := by
    have e : cone baseA = a := by simpa only [lineMap_apply_zero,fa] using cone_base_values tip f 0
    change h (warp (cone baseA)) = h a
    rw [e,show warp a = a from capShear_base a b (E.different dp) (flat a aa)]
  have atB : g baseB = h b := by
    have e : cone baseB = b := by simpa only [lineMap_apply_one,fb] using cone_base_values tip f 1
    change h (warp (cone baseB)) = h b
    rw [e,show warp b = b from capShear_base a b (E.different dp) (flat b bb)]
  have src : g '' side baseA baseB = h '' B := by
    rw [show g = h ∘ warp ∘ cone from rfl,image_comp,image_comp,(cone_sides tip f).1,im]
    exact congrArg (h '' ·) (image_congr (g := id) (fun z hz => capShear_base a b (E.different dp) (flat z hz)) |>.trans (image_id B))
  have dst : g '' side baseA 0 ∪ g '' side 0 baseB = h '' E.connector a b := by
    obtain ⟨_,sa,sb⟩ := cone_sides tip f
    rw [fa,show side a tip = side tip a from segment_symm ..] at sa
    rw [fb] at sb
    simp only [g,image_comp,cone,sa,sb,connector,innerRay,outerRay,image_union,tip,warp]
  have ca : PolyArc (g 0) (g baseA) (g '' side baseA 0) :=
    (DiskSweep.arc_of_formula_selection cg ig formula gf ind.rotate.rotate.ne.symm (coneDomain_convex.segment_subset da dc)).symm
  have cb := DiskSweep.arc_of_formula_selection cg ig formula gf ind.rotate.ne.symm (coneDomain_convex.segment_subset dc db)
  have joined := ca.symm.join cb (fun x hx hy => by
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,eq⟩ := hy
    have vu := ig (coneDomain_convex.segment_subset dc db hv) (coneDomain_convex.segment_subset da dc hu) eq
    exact congrArg g (ind.corner u hu (vu ▸ hv)))
  rw [atA,atB,dst] at joined
  refine ⟨?_,joined⟩
  have sweep := DiskSweep.sweep_chart coneDomain_convex cg ig formula gf da db dc ind R
    (atA ▸ atB ▸ rest) (fun x hx hxD => by
      obtain ⟨u,hu,rfl⟩ := hxD
      have cm := cone_parameters (inDisk hu)
      have height : (h.symm (g u)) 1 = E.height (u 1) := by
        change (h.symm (h (warp (cone u)))) 1 = _
        rw [h.symm_apply_apply]
        exact (ray_coord b (f (u 0/u 1)) E.far (u 1) 1).trans (by rw [flat _ (mem _ cm.2)]; rfl)
      have bound := inward (g u) hx
      rw [height,← E.height_one] at bound
      have endT : u 1 = 1 := le_antisymm cm.1.2 (le_of_not_gt (fun lt => (E.height_decreases dp lt).not_ge bound))
      have ends := touch _ hx (height.trans (endT ▸ E.height_one))
      rwa [atA,atB])
  rwa [src,dst] at sweep

end EndCap
end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
