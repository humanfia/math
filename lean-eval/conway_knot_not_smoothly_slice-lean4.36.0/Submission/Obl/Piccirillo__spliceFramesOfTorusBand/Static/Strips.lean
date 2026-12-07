-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at 42d917d,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/Static/Strips.lean.
-- Adapted from o143/x0318, commit 52d5e45, Strips.lean.
import Submission.Obl.Piccirillo__adjustAcrossPolygonCollar.StripCharts

/-! Transport a polygon movie through a piecewise affine change of coordinates.
The base polygon parametrizes both rims of the moving strip. This allows its
image at either end to have additional bends in the new coordinates. -/

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Static

open Set AffineMap Submission.Lib.KirbyBands Submission.Lib.SpliceCollar
open Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

noncomputable section

structure Strip (p : Loop) where
  f : Point × ℚ → Point
  pieces : PiecewiseOn f (cylinder p)
  inj : InjOn f (cylinder p)

namespace Strip

variable {p : Loop} (T : Strip p) (V : View p)

def rimImage (X : Set Point) (t : ℚ) := T.f '' (X ×ˢ {t})
def sideImage (x : Point) := T.f '' ({x} ×ˢ unitI)

private def panel : Panel ∅ where
  domain := box
  convex := box_convex
  f := T.f ∘ Prod.map V.g V.h
  pieces := T.pieces.comp V.pl V.lands
  inj := T.inj.comp (fun _ hx _ hy e =>
    Prod.ext (V.base_inj hx.1 hy.1 (congrArg Prod.fst e)) (V.time_inj (congrArg Prod.snd e))) V.lands
  clear := disjoint_empty _

private theorem chartImage (S W : Set ℚ) :
    Prod.map V.g V.h '' (S ×ˢ W) = (V.g '' S) ×ˢ (V.h '' W) := prod_image_image_eq.symm

private theorem horizontalImage (t : ℚ) :
    (T.panel V).edge (0,t) (1,t) = T.rimImage V.span (V.h t) := by
  simp only [Panel.edge,panel,horizontal,image_comp,View.span,rimImage,chartImage,image_singleton]

private theorem verticalImage (t : ℚ) :
    (T.panel V).edge (t,0) (t,1) = T.sideImage (V.g t) := by
  simp only [Panel.edge,panel,vertical,image_comp,sideImage,chartImage,image_singleton,V.full]

private theorem rimArc (t : ℚ) (ht : t ∈ unitI) :
    Arc (T.f (V.g 0,V.h t)) (T.f (V.g 1,V.h t)) (T.rimImage V.span (V.h t)) := by
  rw [← T.horizontalImage V t]
  exact (T.panel V).arc (a := (0,t)) (b := (1,t)) ⟨by norm_num [unitI],ht⟩
    ⟨by norm_num [unitI],ht⟩ (fun e => zero_ne_one (α := ℚ) (congrArg Prod.fst e))

private theorem pushArc {Y : Set Point} (hy : Y ⊆ locus p)
    (meet : ∀ x ∈ V.span, x ∈ Y → x = V.g 0 ∨ x = V.g 1)
    (arc : Arc (T.f (V.g 1,V.h 0)) (T.f (V.g 0,V.h 0)) (T.rimImage Y (V.h 0))) :
    reach ∅ (T.rimImage Y (V.h 0) ∪ T.rimImage V.span (V.h 0)) =
      reach ∅ (T.rimImage Y (V.h 0) ∪ T.sideImage (V.g 0) ∪
        T.rimImage V.span (V.h 1) ∪ T.sideImage (V.g 1)) := by
  have h0 : (0 : ℚ) ∈ unitI := ⟨le_rfl,zero_le_one⟩
  have h1 : (1 : ℚ) ∈ unitI := ⟨zero_le_one,le_rfl⟩
  have im0 : V.h 0 ∈ unitI := V.full ▸ mem_image_of_mem V.h h0
  have sweep := (T.panel V).rectangle rfl arc (by
    rintro x hx ⟨⟨y,t⟩,⟨hy',ht⟩,he⟩
    have e := T.inj (show (y,t) ∈ cylinder p from ⟨hy hy',
      (show t = V.h 0 from ht) ▸ im0⟩) (V.lands hx) he
    have f : y = V.g x.1 := congrArg Prod.fst e
    have g : x.2 = 0 := (V.time_inj ((show t = V.h 0 from ht).symm.trans (congrArg Prod.snd e))).symm
    rcases meet _ (mem_image_of_mem _ hx.1) (f ▸ hy') with eq | eq
    · exact Or.inl (Prod.ext (V.base_inj hx.1 h0 eq) g)
    · exact Or.inr (Prod.ext (V.base_inj hx.1 h1 eq) g))
  rw [(T.panel V).edge_comm br tr] at sweep
  simpa only [bl,br,tl,tr,T.horizontalImage,T.verticalImage] using sweep

/-- Both rims of an embedded piecewise affine annulus have the same reachable
starting polygons. The proof cuts the annulus into two rectangles, sweeping
one upwards and the other downwards as in o140's based collar. -/
theorem rimReach (hp : Simple p) :
    reach ∅ (T.rimImage (locus p) 0) = reach ∅ (T.rimImage (locus p) 1) := by
  let n : ℚ := p.length
  have n₁ : 1 < n := by dsimp [n]; exact_mod_cast (show 1 < p.length by have := hp.1; omega)
  let up := AffineMap.id ℚ ℚ
  let down : ℚ →ᵃ[ℚ] ℚ := lineMap (1:ℚ) 0
  have up_full : up '' unitI = unitI := image_id _
  have down_full : down '' unitI = unitI := by
    rw [show down '' unitI = segment ℚ (1:ℚ) 0 from line_unit 1 0,segment_symm,segment_eq_Icc zero_le_one]
  let U := intervalView hp 0 1 le_rfl n₁.le zero_lt_one (Or.inr n₁) up up_full Function.injective_id
  let V := intervalView hp 1 n zero_le_one le_rfl n₁ (Or.inl zero_lt_one) down down_full
    (lineMap_injective ℚ one_ne_zero)
  have ug₀ : U.g 0 = clock p 0 := by change clock p (lineMap (0:ℚ) 1 0) = _; rw [lineMap_apply_zero]
  have ug₁ : U.g 1 = clock p 1 := by change clock p (lineMap (0:ℚ) 1 1) = _; rw [lineMap_apply_one]
  have vg₀ : V.g 0 = clock p 1 := by change clock p (lineMap (1:ℚ) n 0) = _; rw [lineMap_apply_zero]
  have vg₁ : V.g 1 = clock p 0 := by
    change clock p (lineMap (1:ℚ) n 1) = _; rw [lineMap_apply_one]; exact clock_wrap p
  have uh₀ : U.h 0 = 0 := rfl
  have uh₁ : U.h 1 = 1 := rfl
  have vh₀ : V.h 0 = 1 := lineMap_apply_zero ..
  have vh₁ : V.h 1 = 0 := lineMap_apply_one ..
  have us : U.span = clock p '' Icc 0 1 := interval_span ..
  have vs : V.span = clock p '' Icc 1 n := interval_span ..
  have both : U.span ∪ V.span = locus p := by
    rw [us,vs,← image_union,Icc_union_Icc_eq_Icc zero_le_one n₁.le]; exact clock_locus (by have := hp.1; omega)
  have contact : ∀ x ∈ U.span, x ∈ V.span → x = clock p 0 ∨ x = clock p 1 := by
    rw [us,vs]
    rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,e⟩
    rcases clock_coincide hp ⟨ht.1,ht.2.trans n₁.le⟩ ⟨zero_le_one.trans hu.1,hu.2⟩ e.symm with eq|⟨eq,_⟩|⟨eq,_⟩
    · exact Or.inr (congrArg (clock p) (le_antisymm ht.2 (eq ▸ hu.1)))
    · exact Or.inl (congrArg (clock p) eq)
    · change t = n at eq; exact False.elim (n₁.not_ge (eq ▸ ht.2))
  have one : (1:ℚ) ∈ unitI := ⟨zero_le_one,le_rfl⟩
  have a := T.rimArc U 1 one
  have b := T.rimArc V 1 one
  simp only [ug₀,ug₁,uh₁] at a
  simp only [vg₀,vg₁,vh₁] at b
  have s := T.pushArc U V.span_sub (by simpa only [ug₀,ug₁] using contact)
    (by simpa only [ug₀,ug₁,uh₀] using b)
  have t := T.pushArc V U.span_sub (fun x hv hu => by rw [vg₀,vg₁]; exact (contact x hu hv).symm)
    (by simpa only [vg₀,vg₁,vh₀] using a)
  simp only [ug₀,ug₁,uh₀,uh₁,vg₀,vg₁,vh₀,vh₁] at s t
  have eqn (w : ℚ) : T.rimImage U.span w ∪ T.rimImage V.span w = T.rimImage (locus p) w := by
    rw [rimImage,rimImage,rimImage,← image_union,← union_prod,both]
  rw [union_comm (T.rimImage V.span 0),eqn] at s
  rw [eqn] at t
  exact s.trans ((by ac_rfl : _ = _).trans t.symm)

end Strip

end
end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Static
