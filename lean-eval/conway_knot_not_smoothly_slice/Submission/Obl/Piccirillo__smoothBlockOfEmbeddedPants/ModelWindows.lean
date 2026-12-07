import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Rectangles
import Submission.Lib.PantsSmoothing

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants

open Set Function LeanEval.KnotTheory Submission.Lib.KirbyPants Submission.Lib.PantsSmoothing

noncomputable section

def Window.ofRat (a b c d : ℚ) (hab : a < b) (hcd : c < d) : Window :=
  ⟨a,b,c,d,by exact_mod_cast hab,by exact_mod_cast hcd⟩

def originalWindow : Fin 3 → Window := ![
  Window.ofRat (-9/4) (-7/4) (-1/4) (1/4) (by norm_num) (by norm_num),
  Window.ofRat (7/4) (9/4) (-1/4) (1/4) (by norm_num) (by norm_num),
  Window.ofRat (-5) 5 (-5) 5 (by norm_num) (by norm_num)]

def middleWindow : Fin 3 → Window := ![
  Window.ofRat (-11/4) (-5/4) (-3/4) (3/4) (by norm_num) (by norm_num),
  Window.ofRat (5/4) (11/4) (-3/4) (3/4) (by norm_num) (by norm_num),
  Window.ofRat (-3) 3 (-3) 3 (by norm_num) (by norm_num)]

private def destination : Fin 3 → Window := ![
  Window.ofRat 1 2 1 2 (by norm_num) (by norm_num),
  Window.ofRat 3 4 1 2 (by norm_num) (by norm_num),
  Window.ofRat 0 5 0 3 (by norm_num) (by norm_num)]

private def small (i : Fin 3) := if i = 2 then middleWindow i else originalWindow i
private def large (i : Fin 3) := if i = 2 then originalWindow i else middleWindow i

def Window.nested (u v : Window) : Prop := v.l < u.l ∧ u.r < v.r ∧ v.b < u.b ∧ u.t < v.t

theorem Window.inner_rim_subset (u v : Window) (h : u.nested v) : u.rim ⊆ u.band v := by
  rintro ⟨x,y⟩ ⟨⟨⟨hl,hr⟩,hb,ht⟩,out⟩
  exact ⟨⟨⟨h.1.le.trans hl,hr.trans h.2.1.le⟩,h.2.2.1.le.trans hb,ht.trans h.2.2.2.le⟩,out⟩

theorem Window.outer_rim_subset (u v : Window) (h : u.nested v) : v.rim ⊆ u.band v := by
  rintro ⟨x,y⟩ ⟨inV,out⟩
  exact ⟨inV,fun ⟨⟨hl,hr⟩,hb,ht⟩ => out ⟨⟨h.1.trans hl,hr.trans h.2.1⟩,
    h.2.2.1.trans hb,ht.trans h.2.2.2⟩⟩

private theorem model_nested (i : Fin 3) : (small i).nested (large i) := by
  fin_cases i <;> norm_num [Window.nested,small,large,middleWindow,originalWindow,Window.ofRat]

private abbrev modelPants :=
  (originalWindow 2).closed \ ((originalWindow 0).inside ∪ (originalWindow 1).inside)
private abbrev band (i : Fin 3) := (small i).band (large i)

private theorem band_in (i : Fin 3) : band i ⊆ modelPants := by
  rintro ⟨x,y⟩ hp
  fin_cases i <;>
    norm_num [band,modelPants,Window.band,small,large,middleWindow,originalWindow,
      Window.ofRat,Window.closed,Window.inside,mem_prod,mem_Icc,mem_Ioo,mem_sdiff] at hp ⊢ <;> grind

private theorem bands_disjoint {i j : Fin 3} (hne : i ≠ j) : Disjoint (band i) (band j) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hi hj
  fin_cases i <;> fin_cases j <;> norm_num at hne <;>
    norm_num [band,Window.band,small,large,middleWindow,originalWindow,Window.ofRat,
      Window.closed,Window.inside,mem_prod,mem_Icc,mem_Ioo,mem_sdiff] at hi hj <;> grind

private theorem ends_in (i : Fin 3) :
    (middleWindow i).rim ⊆ band i ∧ (originalWindow i).rim ⊆ band i := by
  have left := (small i).inner_rim_subset _ (model_nested i)
  have right := (small i).outer_rim_subset _ (model_nested i)
  by_cases h : i = 2
  · simpa only [band,small,large,ite_eq_left h] using And.intro left right
  · simpa only [band,small,large,ite_eq_right h] using And.intro right left

def Window.map (w : Window) (X Y : ℝ ≃o ℝ) : Window :=
  ⟨X w.l,X w.r,Y w.b,Y w.t,X.strictMono w.lr,Y.strictMono w.bt⟩

abbrev productMap (X Y : ℝ ≃o ℝ) := X.toHomeomorph.prodCongr Y.toHomeomorph

theorem Window.map_closed (w : Window) (X Y : ℝ ≃o ℝ) :
    (productMap X Y) '' w.closed = (w.map X Y).closed := by
  change Prod.map X Y '' _ ×ˢ _ = _
  rw [prodMap_image_prod,X.image_Icc,Y.image_Icc]
  rfl

theorem Window.map_inside (w : Window) (X Y : ℝ ≃o ℝ) :
    (productMap X Y) '' w.inside = (w.map X Y).inside := by
  change Prod.map X Y '' _ ×ˢ _ = _
  rw [prodMap_image_prod,X.image_Ioo,Y.image_Ioo]
  rfl

theorem Window.map_rim (w : Window) (X Y : ℝ ≃o ℝ) :
    (productMap X Y) '' w.rim = (w.map X Y).rim := by
  rw [Window.rim,image_sdiff (productMap X Y).injective,Window.map_closed,Window.map_inside]
  rfl

theorem Window.map_band (u v : Window) (X Y : ℝ ≃o ℝ) :
    (productMap X Y) '' u.band v = (u.map X Y).band (v.map X Y) := by
  rw [Window.band,image_sdiff (productMap X Y).injective,Window.map_closed,Window.map_inside]
  rfl

theorem Window.interior_closed (w : Window) : interior w.closed = w.inside := by
  simp only [closed,inside,interior_prod_eq,interior_Icc]

private theorem maps_windows (e : RealPlane ≃ₜ RealPlane) (matched : MatchesRectangles e)
    (i : Fin 3) : e '' (originalWindow i).closed = (destination i).closed := by
  fin_cases i
  · exact matched.1
  · exact matched.2.1
  · exact matched.2.2

private theorem maps_holes (e : RealPlane ≃ₜ RealPlane) (matched : MatchesRectangles e)
    (i : Fin 3) : e '' (originalWindow i).inside = (destination i).inside := by
  rw [← Window.interior_closed,← Window.interior_closed,e.image_interior,maps_windows e matched]

private theorem maps_pants (e : RealPlane ≃ₜ RealPlane) (matched : MatchesRectangles e) :
    e '' modelPants = realPants := by
  rw [modelPants,image_sdiff e.injective,image_union,maps_windows e matched,
    maps_holes e matched,maps_holes e matched]
  rfl

private theorem maps_label {Q : Set R3} {C : Fin 3 → Set R3} (E : EmbeddedPants Q (C 0) (C 1) (C 2))
    (e : RealPlane ≃ₜ RealPlane) (matched : MatchesRectangles e) (i : Fin 3) :
    E.f '' (e '' (originalWindow i).rim) = C i := by
  rw [Window.rim,image_sdiff e.injective,maps_windows e matched,maps_holes e matched]
  fin_cases i
  · exact E.old_eq
  · exact E.fixed_eq
  · exact E.outer_eq

/-- For a product coordinate placement, all intermediate square cuffs are
rectangular. Sweep them to the prescribed PL cuffs relative to the obstacle. -/
theorem rectangular_marking {Q : Set R3} {C : Fin 3 → Set R3}
    (E : EmbeddedPants Q (C 0) (C 1) (C 2)) (closedQ : IsClosed Q)
    (X Y : ℝ ≃o ℝ) (matched : MatchesRectangles (productMap X Y)) :
    ∃ H : TopAmbientIsotopy, EqOn (H.H 1) id Q ∧
      ∀ i, H.H 1 '' (E.f '' (productMap X Y '' (middleWindow i).rim)) = C i := by
  let e := productMap X Y
  let f := E.f ∘ e
  have patch := pants_patch E
  have inc : MapsTo e modelPants realPants := mapsTo_iff_image_subset.mpr (maps_pants e matched).le
  have inj : InjOn f modelPants := patch.inj.comp e.injective.injOn inc
  have cont : ContinuousOn f modelPants := patch.cont.comp e.continuous.continuousOn inc
  have safe (i : Fin 3) : Disjoint (f '' band i) Q :=
    E.disjoint.mono_left (by rw [image_comp]; exact image_mono (inc.mono_left (band_in i)).image_subset)
  let rest (i : Fin 3) : Set R3 := ⋃ j : Fin 3, if j = i then ∅ else f '' band j
  have cr (i) : IsClosed (rest i) := by
    apply isClosed_iUnion_of_finite
    intro j
    split
    · exact isClosed_empty
    · exact (((small j).band_compact (large j)).image_of_continuousOn (cont.mono (band_in j))).isClosed
  have covered {i j : Fin 3} (hne : j ≠ i) : f '' band j ⊆ rest i := fun x hx =>
    mem_iUnion.mpr ⟨j,by simpa only [ite_eq_right hne] using hx⟩
  have sep (i : Fin 3) : Disjoint (f '' band i) (Q ∪ rest i) := by
    apply disjoint_left.mpr
    rintro x hx (hq | ho)
    · exact disjoint_left.mp (safe i) hx hq
    · obtain ⟨p,hp,rfl⟩ := hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp ho
      by_cases he : j = i
      · simp [he] at hj
      · obtain ⟨q,hq,eq⟩ : f p ∈ f '' band j := by simpa [he] using hj
        have eq' := inj (band_in j hq) (band_in i hp) eq
        exact disjoint_left.mp (bands_disjoint he) hq (eq' ▸ hp)
  have step (i : Fin 3) :
      Moves f (Q ∪ rest i) (middleWindow i).rim (originalWindow i).rim := by
    have hn := model_nested i
    let u := (small i).map X Y
    let v := (large i).map X Y
    have hb : e '' band i = u.band v := Window.map_band ..
    have move := Window.expand patch u v
      ⟨X.strictMono hn.1,X.strictMono hn.2.1,Y.strictMono hn.2.2.1,Y.strictMono hn.2.2.2⟩
      (hb ▸ (inc.mono_left (band_in i)).image_subset) _ (closedQ.union (cr i))
      (by simpa only [f,image_comp,hb] using sep i)
    have m : Moves f (Q ∪ rest i) (small i).rim (large i).rim := by
      simpa only [Moves,f,image_comp,e,Window.map_rim,u,v] using move
    by_cases he : i = 2
    · simpa only [small,large,ite_eq_left he] using m
    · simpa only [small,large,ite_eq_right he] using m.symm
  choose H fixed move using step
  have hQ (i : Fin 3) : EqOn ((H i).H 1) id Q := (fixed i).mono subset_union_left
  have before {i j : Fin 3} (h : i ≠ j) :
      (H i).H 1 '' (f '' (middleWindow j).rim) = f '' (middleWindow j).rim :=
    ((fixed i).mono ((image_mono (ends_in j).1).trans ((covered h.symm).trans subset_union_right))).image_eq_self
  have after {i j : Fin 3} (h : i ≠ j) :
      (H i).H 1 '' (f '' (originalWindow j).rim) = f '' (originalWindow j).rim :=
    ((fixed i).mono ((image_mono (ends_in j).2).trans ((covered h.symm).trans subset_union_right))).image_eq_self
  let G := Submission.Lib.MarkedHandles.compIsotopy (H 2) (Submission.Lib.MarkedHandles.compIsotopy (H 1) (H 0))
  refine ⟨G,?_,fun i => ?_⟩
  · intro x hx
    change (H 2).H 1 ((H 1).H 1 ((H 0).H 1 x)) = x
    simp only [hQ 0 hx,hQ 1 hx,hQ 2 hx,id_eq]
  · rw [← maps_label E e matched i]
    change ((H 2).H 1 ∘ (H 1).H 1 ∘ (H 0).H 1) '' (E.f '' (e '' (middleWindow i).rim)) =
      E.f '' (e '' (originalWindow i).rim)
    rw [← image_comp E.f e,← image_comp E.f e]
    change ((H 2).H 1 ∘ (H 1).H 1 ∘ (H 0).H 1) '' (f '' (middleWindow i).rim) = f '' (originalWindow i).rim
    rw [image_comp,image_comp]
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · rw [move 0,after (i := 1) (j := 0) (by decide),after (i := 2) (j := 0) (by decide)]
    · rw [before (i := 0) (j := 1) (by decide),move 1,after (i := 2) (j := 1) (by decide)]
    · rw [before (i := 0) (j := 2) (by decide),before (i := 1) (j := 2) (by decide),move 2]

end
end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
