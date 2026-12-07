-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at 42d917d,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/Static/Charts.lean.
-- Adapted from o143/x0318, commit 52d5e45, Charts.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Static.Cover
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Static.Transport

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Static

open Set AffineMap Function Submission.Lib.KirbyBands
open Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

noncomputable section

def Face.ids (f : Face) := [f.a,f.b,f.c]

theorem Face.mem_region (f : Face) (p : ℕ → Plane) {i : ℕ} (hi : i ∈ f.ids) :
    p i ∈ f.region p := by
  apply subset_convexHull
  simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl <;> simp [corners]

theorem Face.hull_le {f : Face} {p : ℕ → Plane} {S : Set Plane} (hc : Convex ℚ S)
    (h : ∀ i ∈ f.ids, p i ∈ S) : f.region p ⊆ S := by
  apply convexHull_min _ hc
  rintro x (rfl|rfl|hx)
  · exact h _ (by simp [ids])
  · exact h _ (by simp [ids])
  · obtain rfl : x = p f.c := hx
    exact h _ (by simp [ids])

def area (a b c : Plane) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

def areaForm (a b : Plane) : Plane →ᵃ[ℚ] ℚ :=
  (b.1-a.1) • (AffineMap.snd-AffineMap.const ℚ _ a.2) -
  (b.2-a.2) • (AffineMap.fst-AffineMap.const ℚ _ a.1)

def affineOnFace (a b c d e f : Plane) : Plane →ᵃ[ℚ] Plane :=
  let v := area a b c
  AffineMap.const ℚ _ d +
    ((LinearMap.toSpanSingleton ℚ Plane ((1/v) • (e-d))).toAffineMap.comp (areaForm c a)) +
    ((LinearMap.toSpanSingleton ℚ Plane ((1/v) • (f-d))).toAffineMap.comp (areaForm a b))

theorem affineOnFace_vertices (a b c d e f : Plane) (h : area a b c ≠ 0) :
    affineOnFace a b c d e f a = d ∧ affineOnFace a b c d e f b = e ∧
    affineOnFace a b c d e f c = f := by
  have cyc : area c a b = area a b c := by unfold area; ring
  have value (x) : affineOnFace a b c d e f x =
      d + (area c a x / area a b c) • (e-d) + (area a b x / area a b c) • (f-d) := by
    change d + (area c a x) • ((1 / area a b c) • (e-d)) +
      (area a b x) • ((1 / area a b c) • (f-d)) = _
    simp [smul_smul,div_eq_mul_inv]
  have zeros (x y : Plane) : area x y x = 0 ∧ area x y y = 0 := by simp [area,mul_comm]
  simp only [value, (zeros _ _).1,(zeros _ _).2,cyc,div_self h,zero_div,zero_smul,one_smul,add_zero]
  exact ⟨trivial, by abel, by abel⟩

def Face.chart (f : Face) (p q : ℕ → Plane) :=
  affineOnFace (p f.a) (p f.b) (p f.c) (q f.a) (q f.b) (q f.c)

def RegularFaces (p : ℕ → Plane) (fs : List Face) := ∀ f ∈ fs, area (p f.a) (p f.b) (p f.c) ≠ 0

theorem Face.chart_at {fs p} (reg : RegularFaces p fs) (q) {f : Face} (hf : f ∈ fs) {i}
    (hi : i ∈ f.ids) : f.chart p q (p i) = q i := by
  obtain ⟨a,b,c⟩ := affineOnFace_vertices _ _ _ (q f.a) (q f.b) (q f.c) (reg f hf)
  simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl <;> assumption

theorem Face.chart_range {fs p} (reg : RegularFaces p fs) (q) {f : Face} (hf : f ∈ fs) :
    f.chart p q '' f.region p = f.region q := by
  unfold region; rw [image_convexHull]
  simp [corners, f.chart_at reg q hf (by simp [ids] : f.a ∈ f.ids),
    f.chart_at reg q hf (by simp [ids] : f.b ∈ f.ids), f.chart_at reg q hf (by simp [ids] : f.c ∈ f.ids)]

def Coherent (fs : List Face) (p q : ℕ → Plane) :=
  ∀ f ∈ fs, ∀ g ∈ fs, EqOn (f.chart p q) (g.chart p q) (f.region p ∩ g.region p)

/-- An affine equality holds on the exposed edge or vertex whenever it holds
at all corners on the supporting line. -/
theorem exposed {f : Face} {p : ℕ → Plane} {L : Plane →ᵃ[ℚ] ℚ} {A B : Plane →ᵃ[ℚ] Plane}
    (h : ∀ i ∈ f.ids, 0 ≤ L (p i) ∧ (L (p i) = 0 → A (p i) = B (p i))) {x}
    (hx : x ∈ f.region p) : 0 ≤ L x ∧ (L x = 0 → A x = B x) := by
  apply f.hull_le (S := {z | 0 ≤ L z ∧ (L z = 0 → A z = B z)}) _ h hx
  apply convex_iff_openSegment_subset.mpr
  intro u hu v hv z hz
  obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap (𝕜 := ℚ) u v ▸ hz
  change 0 ≤ L (lineMap u v t) ∧ _
  rw [apply_lineMap,lineMap_apply_ring]
  have hpos := sub_pos.mpr ht.2
  refine ⟨add_nonneg (mul_nonneg hpos.le hu.1) (mul_nonneg ht.1.le hv.1),fun he => ?_⟩
  have eqs := (add_eq_zero_iff_of_nonneg (mul_nonneg hpos.le hu.1) (mul_nonneg ht.1.le hv.1)).mp he
  rw [apply_lineMap,apply_lineMap, hu.2 ((mul_eq_zero.mp eqs.1).resolve_left hpos.ne'),
    hv.2 ((mul_eq_zero.mp eqs.2).resolve_left ht.1.ne')]

theorem chart_agree_of_cut {fs p q} (hp : RegularFaces p fs) {f g : Face} (hf : f ∈ fs) (hg : g ∈ fs)
    (L : Plane →ᵃ[ℚ] ℚ)
    (left : ∀ i ∈ f.ids, 0 ≤ L (p i) ∧ (L (p i) = 0 → i ∈ g.ids))
    (right : ∀ i ∈ g.ids, L (p i) ≤ 0) :
    EqOn (f.chart p q) (g.chart p q) (f.region p ∩ g.region p) := by
  intro x hx
  have hh := exposed (L := L) (A := f.chart p q) (B := g.chart p q)
    (fun i hi => ⟨(left _ hi).1, fun he => (Face.chart_at hp q hf hi).trans
      (Face.chart_at hp q hg ((left _ hi).2 he)).symm⟩) hx.1
  have hle : L x ≤ 0 := g.hull_le ((convex_Iic (0:ℚ)).affine_preimage L) right hx.2
  exact hh.2 (le_antisymm hle hh.1)

def chartMap (fs : List Face) (p q : ℕ → Plane) (x : Plane) : Plane := by
  classical
  exact if h : ∃ f ∈ fs, x ∈ f.region p then h.choose.chart p q x else x

theorem chartMap_on {fs p q} (h : Coherent fs p q) {f : Face} (hf : f ∈ fs) :
    EqOn (chartMap fs p q) (f.chart p q) (f.region p) := by
  intro x hx
  have ex : ∃ f ∈ fs, x ∈ f.region p := ⟨f,hf,hx⟩
  simpa only [chartMap,dite_eq_left ex] using h _ ex.choose_spec.1 _ hf ⟨ex.choose_spec.2,hx⟩

structure Window where
  l : ℚ
  r : ℚ
  b : ℚ
  t : ℚ

def Window.inside (W : Window) := Ioo W.l W.r ×ˢ Ioo W.b W.t

/-- A collar of fixed triangles at the outside square makes the two charts
extend by the identity everywhere outside the square. -/
def FixedBorder (W : Window) (fs : List Face) (p q : ℕ → Plane) :=
  ∀ f ∈ fs, (∀ i ∈ f.ids, p i = q i) ∨ ∀ i ∈ f.ids, p i ∈ W.inside

private theorem convex_equalizer (A B : Plane →ᵃ[ℚ] Plane) : Convex ℚ {x | A x = B x} := by
  apply convex_iff_openSegment_subset.mpr
  intro a ha b hb z hz
  obtain ⟨t,_,rfl⟩ := openSegment_eq_image_lineMap (𝕜 := ℚ) a b ▸ hz
  change A (lineMap a b t) = B (lineMap a b t)
  rw [apply_lineMap,apply_lineMap,show A a = B a from ha,show A b = B b from hb]

theorem chartMap_fixed {W fs p q} (reg : RegularFaces p fs) (coh : Coherent fs p q)
    (border : FixedBorder W fs p q) {x} (hx : x ∉ W.inside) : chartMap fs p q x = x := by
  classical
  by_cases h : ∃ f ∈ fs, x ∈ f.region p
  · obtain ⟨f,hf,hm⟩ := h
    rw [chartMap_on coh hf hm]
    rcases border f hf with eqs|inside
    · apply f.hull_le (S := {z | f.chart p q z = AffineMap.id ℚ Plane z}) _ _ hm
      · exact convex_equalizer _ _
      · intro i hi
        exact (Face.chart_at reg q hf hi).trans (eqs i hi).symm
    · exact False.elim (hx (f.hull_le ((convex_Ioo _ _).prod (convex_Ioo _ _)) inside hm))
  · simp [chartMap,h]

theorem chartMap_leftInv {W fs p q} (rp : RegularFaces p fs) (rq : RegularFaces q fs)
    (hp : Coherent fs p q) (hq : Coherent fs q p)
    (cover : ∀ x ∈ W.inside, ∃ f ∈ fs, x ∈ f.region p)
    (border : FixedBorder W fs q p) : LeftInverse (chartMap fs q p) (chartMap fs p q) := by
  intro x
  by_cases ex : ∃ f ∈ fs, x ∈ f.region p
  · obtain ⟨f,hf,hx⟩ := ex
    rw [chartMap_on hp hf hx,chartMap_on hq hf (Face.chart_range rp q hf ▸ mem_image_of_mem _ hx)]
    apply f.hull_le (S := {z | ((f.chart q p).comp (f.chart p q)) z = AffineMap.id ℚ Plane z}) _ _ hx
    · exact convex_equalizer _ _
    · intro i hi
      exact (congrArg (f.chart q p) (Face.chart_at rp q hf hi)).trans (Face.chart_at rq p hf hi)
  · have outside : x ∉ W.inside := fun hx => ex (cover x hx)
    rw [show chartMap fs p q x = x by simp [chartMap,ex]]
    exact chartMap_fixed rq hq border outside

def Window.walls (W : Window) : List (Plane →ᵃ[ℚ] ℚ) :=
  [AffineMap.const ℚ _ W.l - AffineMap.fst,AffineMap.fst - AffineMap.const ℚ _ W.r,
   AffineMap.const ℚ _ W.b - AffineMap.snd,AffineMap.snd - AffineMap.const ℚ _ W.t]

private theorem Window.outside (W : Window) (x : Plane) :
    x ∉ W.inside ↔ ∃ L ∈ W.walls, 0 ≤ L x := by
  simp [inside,walls]
  grind

theorem chartMap_pieces {W fs p q} (reg : RegularFaces p fs) (h : Coherent fs p q)
    (border : FixedBorder W fs p q) (cover : ∀ x ∈ W.inside, ∃ f ∈ fs, x ∈ f.region p) :
    PiecewiseOn (chartMap fs p q) univ := by
  classical
  have cells (f : Face) : ∃ ws : Finset (Walls Plane), ∀ x ∈ f.region p,
      ∃ w ∈ ws, x ∈ cell w ∧ cell w ⊆ f.region p := by
    simpa [Face.corners,Face.region] using hull_cells ({p f.a,p f.b,p f.c} : Finset Plane)
  choose ws hws using cells
  let charts (f : Face) := (ws f).image (fun w => (w,f.chart p q))
  let extra (L : Plane →ᵃ[ℚ] ℚ) : Walls Plane × (Plane →ᵃ[ℚ] Plane) := ({L},AffineMap.id ℚ Plane)
  refine ⟨(fs.toFinset.biUnion charts) ∪ (W.walls.toFinset.image extra),?_⟩
  intro x _
  by_cases inside : x ∈ W.inside
  · obtain ⟨f,hf,hx⟩ := cover _ inside
    obtain ⟨w,hw,hm,hs⟩ := hws _ _ hx
    exact ⟨(w,_), Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨f,List.mem_toFinset.mpr hf,Finset.mem_image_of_mem _ hw⟩),hm,
      fun _ hz => chartMap_on h hf (hs hz.2)⟩
  · obtain ⟨L,hL,hn⟩ := (W.outside x).mp inside
    refine ⟨extra L,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hL)),
      by simpa [extra,cell] using hn,?_⟩
    intro y hy
    exact chartMap_fixed reg h border ((W.outside _).mpr ⟨L,hL,hy.2 _ (Finset.mem_singleton_self _)⟩)

def projectXY : Point →ₗ[ℚ] Plane := (LinearMap.proj 0).prod (LinearMap.proj 1)
def projectZ : Point →ₗ[ℚ] ℚ := LinearMap.proj 2
def embedXY : Plane →ₗ[ℚ] Point :=
  (LinearMap.fst ℚ ℚ ℚ).smulRight ![1,0,0] + (LinearMap.snd ℚ ℚ ℚ).smulRight ![0,1,0]
def embedZ : ℚ →ₗ[ℚ] Point := LinearMap.toSpanSingleton ℚ Point ![0,0,1]

def liftChart (h : Plane → Plane) (x : Point) := embedXY (h (projectXY x)) + embedZ (projectZ x)

theorem lift_apply (h : Plane → Plane) (x : Point) :
    liftChart h x = ![(h (projectXY x)).1,(h (projectXY x)).2,x 2] := by
  ext i; fin_cases i <;> simp [liftChart,embedXY,embedZ,projectZ]

theorem lift_inj {h : Plane → Plane} (inj : Injective h) : Injective (liftChart h) := by
  intro x y e
  rw [lift_apply,lift_apply] at e
  have hxy := inj (Prod.ext (congrFun e 0) (congrFun e 1))
  ext i; fin_cases i
  · exact congrArg Prod.fst hxy
  · exact congrArg Prod.snd hxy
  · exact congrFun e 2

theorem lift_pieces {h : Plane → Plane} (pl : PiecewiseOn h univ) :
    PiecewiseOn (liftChart h) univ := by
  classical
  obtain ⟨ps,hp⟩ := pl
  let lift (p : Walls Plane × (Plane →ᵃ[ℚ] Plane)) :=
    (p.1.image (fun L => L.comp projectXY.toAffineMap),
      embedXY.toAffineMap.comp (p.2.comp projectXY.toAffineMap) + (embedZ.comp projectZ).toAffineMap)
  have lands (p) (x : Point) : x ∈ cell (lift p).1 ↔ projectXY x ∈ cell p.1 := by
    simp [lift,cell]
  refine ⟨ps.image lift,?_⟩
  intro x _
  obtain ⟨p,hp',hc,he⟩ := hp (projectXY x) trivial
  refine ⟨lift p,Finset.mem_image_of_mem _ hp',(lands _ _).mpr hc,?_⟩
  intro y hy
  exact congrArg (fun z => embedXY z + embedZ (projectZ y)) (he ⟨trivial,(lands _ _).mp hy.2⟩)

theorem meshReach {W fs p q} (rp : RegularFaces p fs) (rq : RegularFaces q fs)
    (cp : Coherent fs p q) (cq : Coherent fs q p)
    (bp : FixedBorder W fs p q) (bq : FixedBorder W fs q p)
    (cover : ∀ x ∈ W.inside, ∃ f ∈ fs, x ∈ f.region p) {k : Loop} (hk : Simple k) :
    reach ∅ (locus k) = reach ∅ ((liftChart (chartMap fs p q)) '' locus k) := by
  have H := chartReach hk (AffineMap.id ℚ Point) (liftChart (chartMap fs p q))
    (affinePieces _ univ) (lift_pieces (chartMap_pieces rp cp bp cover)) injective_id
    (lift_inj (chartMap_leftInv rp rq cp cq cover bq).injective) (b := W.r) (by
      intro x hx
      have out : projectXY x ∉ W.inside := fun h => hx.not_gt h.1.2
      rw [lift_apply,chartMap_fixed rp cp bp out]
      ext i; fin_cases i <;> rfl)
  simpa only [AffineMap.coe_id,image_id] using H

end
end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Static
