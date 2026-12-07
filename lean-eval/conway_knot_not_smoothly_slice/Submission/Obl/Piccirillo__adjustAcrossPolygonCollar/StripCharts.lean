import Submission.Obl.Piccirillo__adjustAcrossPolygonCollar.Rectangle

namespace Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

open Set AffineMap Submission.Lib.KirbyBands Submission.Lib.SpliceCollar

noncomputable section

def row {p s} (C : Collar p s) (X : Set Point) (t : ℚ) := C.map '' (X ×ˢ {t})
def seam {p s} (C : Collar p s) (x : Point) := C.map '' ({x} ×ˢ unitI)

/-- A rectangle over part of the base loop. The vertical clock allows either
rim to serve as the starting side of the sweep. -/
structure View (p : Loop) where
  g : ℚ → Point
  h : ℚ → ℚ
  base_mem : MapsTo g unitI (locus p)
  base_inj : InjOn g unitI
  full : h '' unitI = unitI
  time_inj : Function.Injective h
  pl : PiecewiseOn (Prod.map g h) box

private theorem maps_unit {f : ℚ → ℚ} (hf : f '' unitI = unitI) : MapsTo f unitI unitI :=
  fun _ ht => hf ▸ mem_image_of_mem f ht

theorem line_unit (u v : ℚ) : lineMap u v '' unitI = segment ℚ u v :=
  (segment_eq_image_lineMap ..).symm

private theorem affine_piece {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F]
    [Module ℚ F] (A : E →ᵃ[ℚ] F) (S : Set E) : PiecewiseOn A S := by
  classical
  exact ⟨{(∅,A)},fun _ _ => ⟨(∅,A),by simp,by simp [cell],fun _ _ => rfl⟩⟩

/-- Use the polygon clock on any proper subinterval of one circuit. -/
def intervalView {p : Loop} (hp : Simple p) (u v : ℚ) (hu : 0 ≤ u) (hv : v ≤ p.length)
    (lt : u < v) (proper : 0 < u ∨ v < p.length)
    (h : ℚ →ᵃ[ℚ] ℚ) (full : h '' unitI = unitI) (inj : Function.Injective h) : View p := by
  let g := lineMap (k := ℚ) u v
  have img : g '' unitI = Icc u v := (line_unit u v).trans (segment_eq_Icc lt.le)
  have gm : MapsTo g unitI (Icc u v) := fun _ hz => img ▸ mem_image_of_mem _ hz
  have bounds {t : ℚ} (ht : t ∈ Icc u v) : t ∈ Icc 0 (p.length : ℚ) :=
    ⟨hu.trans ht.1,ht.2.trans hv⟩
  have n : 0 < p.length := by have := hp.1; omega
  refine ⟨clock p ∘ g,h,fun _ ht => clock_mem n (bounds (gm ht)),?_,full,inj,?_⟩
  · intro x hx y hy eq
    apply lineMap_injective ℚ lt.ne
    have gx := gm hx
    have gy := gm hy
    rcases clock_coincide hp (bounds gx) (bounds gy) eq with e|⟨e₁,e₂⟩|⟨e₁,e₂⟩
    · exact e
    · rcases proper with h|h <;> linarith [gx.1,gy.2]
    · rcases proper with h|h <;> linarith [gx.2,gy.1]
  · let A := g.prodMap h
    have hm : MapsTo A box (band p) := fun _ hz => ⟨bounds (gm hz.1),maps_unit full hz.2⟩
    have eq : Prod.map (clock p ∘ g) (⇑h) = wrap p ∘ A := by
      funext z; cases z; rfl
    rw [eq]
    exact PiecewiseOn.comp (f := ⇑A) (g := wrap p) (wrap_piecewise n) (affine_piece A box) hm

namespace View

variable {p s : Loop} (V : View p) (C : Collar p s) {O : Set Point}

def span := V.g '' unitI

theorem span_sub : V.span ⊆ locus p := image_subset_iff.mpr V.base_mem

theorem lands : MapsTo (Prod.map V.g V.h) box (cylinder p) :=
  fun _ hz => ⟨V.base_mem hz.1,maps_unit V.full hz.2⟩

def panel (clear : Disjoint (C.map '' cylinder p) O) : Panel O where
  domain := box
  convex := box_convex
  f := C.map ∘ Prod.map V.g V.h
  pieces := (collar_piecewise C).comp V.pl V.lands
  inj := C.injective.comp (fun x hx y hy he => Prod.ext (V.base_inj hx.1 hy.1 (congrArg Prod.fst he))
    (V.time_inj (congrArg Prod.snd he))) V.lands
  clear := clear.mono_left (by rw [image_comp]; exact image_mono V.lands.image_subset)

variable (clear : Disjoint (C.map '' cylinder p) O)

private theorem map_prod (S T : Set ℚ) :
    Prod.map V.g V.h '' (S ×ˢ T) = (V.g '' S) ×ˢ (V.h '' T) :=
  prod_image_image_eq.symm

theorem horizontal_edge (t : ℚ) :
    (V.panel C clear).edge (0,t) (1,t) = row C V.span (V.h t) := by
  simp only [Panel.edge,panel,horizontal,image_comp,row,span,V.map_prod,image_singleton]

theorem vertical_edge (t : ℚ) :
    (V.panel C clear).edge (t,0) (t,1) = seam C (V.g t) := by
  simp only [Panel.edge,panel,vertical,image_comp,seam,V.map_prod,image_singleton,V.full]

include clear in
theorem row_arc (t : ℚ) (ht : t ∈ unitI) :
    Arc (C.map (V.g 0,V.h t)) (C.map (V.g 1,V.h t)) (row C V.span (V.h t)) := by
  rw [← V.horizontal_edge C clear t]
  exact (V.panel C clear).arc (a := (0,t)) (b := (1,t)) ⟨by norm_num [unitI],ht⟩ ⟨by norm_num [unitI],ht⟩
    (by intro e; have := congrArg Prod.fst e; exact zero_ne_one (α := ℚ) this)

include clear in
/-- Sweep in this rectangle with a horizontal arc of the other rectangle held fixed. -/
theorem push {Y : Set Point} (hy : Y ⊆ locus p)
    (meet : ∀ x ∈ V.span, x ∈ Y → x = V.g 0 ∨ x = V.g 1)
    (hR : Arc (C.map (V.g 1,V.h 0)) (C.map (V.g 0,V.h 0)) (row C Y (V.h 0))) :
    reach O (row C Y (V.h 0) ∪ row C V.span (V.h 0)) =
      reach O (row C Y (V.h 0) ∪ seam C (V.g 0) ∪ row C V.span (V.h 1) ∪ seam C (V.g 1)) := by
  let P := V.panel C clear
  have mem0 : (0:ℚ) ∈ unitI := ⟨le_rfl,zero_le_one⟩
  have mem1 : (1:ℚ) ∈ unitI := ⟨zero_le_one,le_rfl⟩
  have boundary := P.rectangle rfl hR (by
    intro x hx h
    obtain ⟨⟨z,t⟩,⟨hz,ht⟩,eq⟩ := h
    obtain rfl : t = V.h 0 := ht
    have eq' := C.injective (show (z,V.h 0) ∈ cylinder p from ⟨hy hz,maps_unit V.full mem0⟩)
      (V.lands hx) eq
    have e₁ : z = V.g x.1 := congrArg Prod.fst eq'
    have e₂ : x.2 = 0 := (V.time_inj (congrArg Prod.snd eq')).symm
    rcases meet _ (mem_image_of_mem _ hx.1) (e₁ ▸ hz) with h₀|h₁
    · exact Or.inl (Prod.ext (V.base_inj hx.1 mem0 h₀) e₂)
    · exact Or.inr (Prod.ext (V.base_inj hx.1 mem1 h₁) e₂))
  rw [P.edge_comm br tr] at boundary
  simpa only [P,bl,tl,br,tr,V.horizontal_edge C clear,V.vertical_edge C clear] using boundary

end View

theorem interval_span {p : Loop} (hp : Simple p) (u v hu hv lt proper h full inj) :
    (intervalView (p := p) hp u v hu hv lt proper h full inj).span = clock p '' Icc u v := by
  change (clock p ∘ lineMap u v) '' unitI = _
  rw [image_comp,line_unit,segment_eq_Icc lt.le]

theorem row_union {p s} (C : Collar p s) (X Y : Set Point) (t : ℚ) :
    row C X t ∪ row C Y t = row C (X ∪ Y) t := by
  rw [row,row,row,union_prod,image_union]

theorem bottom_row {p s} (C : Collar p s) : row C (locus p) 0 = locus p := by
  ext x; constructor
  · rintro ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
    obtain rfl : t = 0 := ht
    rwa [C.base _ hz]
  · intro hx
    exact ⟨(x,0),⟨hx,rfl⟩,C.base _ hx⟩

end
end Submission.Obl.Piccirillo__adjustAcrossPolygonCollar
