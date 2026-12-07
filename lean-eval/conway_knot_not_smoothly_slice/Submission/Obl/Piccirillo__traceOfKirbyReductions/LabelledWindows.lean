import Submission.Obl.Piccirillo__traceOfKirbyReductions.WindowExchange
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.ModelWindows

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyPants Submission.Lib.PantsSmoothing
open Submission.Obl.Piccirillo__projectVertexStep (RegularParameter)
open Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants (Window middleWindow originalWindow productMap)

noncomputable section

/-- Regular polygonal clocks for a labelled disjoint link. -/
structure PolygonClocks {n : ℕ} (S : Fin n → Set R3) where
  curve : Fin n → ℝ → R3
  regular : ∀ i, RegularParameter (curve i)
  straight : ∀ i, LinearGerms (curve i)
  image : ∀ i, range (curve i) = S i
  apart : Pairwise fun i j => Disjoint (S i) (S j)

private theorem exchange_label {n : ℕ} {S : Fin n → Set R3} (p : PolygonClocks S)
    (i : Fin n) {Q T : Set R3} (step : ArcExchanges Q (S i) T)
    (rest : ∀ j ≠ i, S j ⊆ Q) :
    ∃ q : PolygonClocks (update S i T), EquivalentRounds univ p.curve q.curve := by
  have inside (j : Fin n) : range (p.curve j) ⊆ S i ∪ Q := by
    rw [p.image]
    by_cases eq : j = i
    · exact eq ▸ subset_union_left
    · exact (rest j eq).trans subset_union_right
  obtain ⟨e,fix,act,reg,pl,apart,round⟩ := step.lift _ p.regular p.straight
    (fun i j h => by dsimp only; rw [p.image,p.image]; exact p.apart h) inside
  have im (j : Fin n) : range (e ∘ p.curve j) = update S i T j := by
    rw [range_comp,p.image]
    by_cases h : j = i
    · simpa [h] using act
    · rw [update_of_ne h]; exact (fix.mono (rest j h)).image_eq_self
  exact ⟨⟨_,reg,pl,im,fun i j h => by simpa only [← im] using apart h⟩,round⟩

private theorem exchange_labels {n : ℕ} {S T Q : Fin n → Set R3} (p : PolygonClocks S)
    (step : ∀ i, ArcExchanges (Q i) (S i) (T i))
    (rest : ∀ i j, j ≠ i → S j ⊆ Q i ∧ T j ⊆ Q i) :
    ∃ q : PolygonClocks T, EquivalentRounds univ p.curve q.curve := by
  let stage (k : ℕ) (j : Fin n) := if j.val < k then T j else S j
  have run (k : ℕ) (h : k ≤ n) : ∃ q : PolygonClocks (stage k), EquivalentRounds univ p.curve q.curve := by
    induction k with
    | zero =>
      have id : stage 0 = S := by funext j; simp [stage]
      rw [id]
      exact ⟨p,retime_link _ _ p.regular p.regular (fun _ => rfl)
        (fun i j ne => by dsimp only; rw [p.image,p.image]; exact p.apart ne) isOpen_univ (fun _ => subset_univ _)⟩
    | succ k ih =>
      let i : Fin n := ⟨k,h⟩
      obtain ⟨q,m⟩ := ih (by omega)
      have a : stage k i = S i := by simp [stage,i]
      have others (j : Fin n) (ne : j ≠ i) : stage k j ⊆ Q i := by
        dsimp only [stage]
        split
        · exact (rest i j ne).2
        · exact (rest i j ne).1
      obtain ⟨w,m'⟩ := exchange_label q i (a ▸ step i) others
      have eq : update (stage k) i (T i) = stage (k+1) := by
        funext j
        by_cases he : j = i
        · subst j; simp [i,stage]
        · have ne : j.val ≠ k := fun eq => he (Fin.ext eq)
          simp only [update_of_ne he,stage]
          by_cases l : j.val < k
          · simp [l, Nat.lt_succ_of_lt l]
          · simp [l,show ¬ j.val < k+1 by omega]
      exact eq ▸ (show ∃ a : PolygonClocks (update (stage k) i (T i)), EquivalentRounds univ p.curve a.curve from ⟨w,m.trans m'⟩)
  have last : stage n = T := by funext j; simp [stage,j.isLt]
  exact last ▸ run n le_rfl

-- The three model annuli and their placement are those in the accepted
-- smoothBlockOfEmbeddedPants.ModelWindows proof of rectangular_marking.
private def destination : Fin 3 → Window := ![
  Window.ofRat 1 2 1 2 (by norm_num) (by norm_num),
  Window.ofRat 3 4 1 2 (by norm_num) (by norm_num),
  Window.ofRat 0 5 0 3 (by norm_num) (by norm_num)]

private def small (i : Fin 3) := if i = 2 then middleWindow i else originalWindow i
private def large (i : Fin 3) := if i = 2 then originalWindow i else middleWindow i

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

/-- Move the three boundary curves simultaneously onto the intermediate
rectangles. The first label follows the given obstacle throughout. -/
theorem rounded_rectangular_cuffs {D : Set R3} {C : Fin 3 → Set R3}
    (E : EmbeddedPants D (C 0) (C 1) (C 2)) (closedD : IsClosed D)
    (X Y : ℝ ≃o ℝ) (matched : MatchesRectangles (productMap X Y))
    (p : PolygonClocks (Fin.cons D C)) :
    ∃ q : PolygonClocks (Fin.cons D (fun i => E.f '' (productMap X Y '' (middleWindow i).rim))),
      EquivalentRounds univ p.curve q.curve := by
  let e := productMap X Y
  let f := E.f ∘ e
  have patch := pants_sheet_exchanges E
  have inc : MapsTo e modelPants realPants := mapsTo_iff_image_subset.mpr (maps_pants e matched).le
  have inj : InjOn f modelPants := patch.injective.comp e.injective.injOn inc
  have cont : ContinuousOn f modelPants := patch.continuous.comp e.continuous.continuousOn inc
  have safe (i : Fin 3) : Disjoint (f '' band i) D :=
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
  have sep (i : Fin 3) : Disjoint (f '' band i) (D ∪ rest i) := by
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
  let T (i : Fin 3) := E.f '' (e '' (middleWindow i).rim)
  let protect (i : Fin 3) := D ∪ rest i
  have steps (i : Fin 3) : ArcExchanges (protect i) (C i) (T i) := by
    have hn := model_nested i
    let u := (small i).map X Y
    let v := (large i).map X Y
    have hb : e '' band i = u.band v := Window.map_band ..
    have move := nested_window_exchanges patch u v
      ⟨X.strictMono hn.1,X.strictMono hn.2.1,Y.strictMono hn.2.2.1,Y.strictMono hn.2.2.2⟩
      (hb ▸ (inc.mono_left (band_in i)).image_subset) (closedD.union (cr i))
      (by simpa only [f,image_comp,hb] using sep i)
    have m : ArcExchanges (protect i) (E.f '' (e '' (small i).rim)) (E.f '' (e '' (large i).rim)) := by
      simpa only [protect,e,Window.map_rim,u,v] using move
    rw [← maps_label E e matched i]
    by_cases he : i = 2
    · simpa only [small,large,T,ite_eq_left he] using m.symm
    · simpa only [small,large,T,ite_eq_right he] using m
  apply exchange_labels (Q := Fin.cons univ protect) p
  · exact Fin.cases ArcExchanges.refl steps
  · intro i
    refine Fin.cases (fun j _ => ⟨subset_univ _,subset_univ _⟩) (fun i => ?_) i
    refine Fin.cases (fun _ => ⟨subset_union_left,subset_union_left⟩) (fun j ne => ?_)
    have h : j ≠ i := fun eq => ne (congrArg Fin.succ eq)
    change C j ⊆ D ∪ rest i ∧ T j ⊆ D ∪ rest i
    rw [← maps_label E e matched j]
    change E.f '' (e '' (originalWindow j).rim) ⊆ _ ∧ E.f '' (e '' (middleWindow j).rim) ⊆ _
    rw [← image_comp,← image_comp]
    exact ⟨(image_mono (ends_in j).2).trans ((covered h).trans subset_union_right),
      (image_mono (ends_in j).1).trans ((covered h).trans subset_union_right)⟩

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
