import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Edit
import Submission.Lib.SpliceCollar
import Submission.Lib.KirbyMovieChecks.Cells

namespace Submission.Obl.Piccirillo__correctCollarFramingOnReturn

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
open AffineMap

noncomputable section

abbrev I : Set ℚ := Icc 0 1

abbrev rect (l r : ℚ) : Set Plane := Icc l r ×ˢ I

section
variable {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]

def TriOn (f : E → Point) (S : Set E) : Prop :=
  ∃ fs : List (Fin 3 → E),
    (∀ z, z ∈ S ↔ ∃ t ∈ fs, z ∈ convexHull ℚ (range t)) ∧
    ∀ t ∈ fs, ∃ A : E →ᵃ[ℚ] Point, EqOn f A (convexHull ℚ (range t))

theorem TriOn.congr {f g : E → Point} {S} (h : TriOn f S) (he : EqOn g f S) : TriOn g S := by
  obtain ⟨fs,hcov,aff⟩ := h
  refine ⟨fs,hcov,fun t ht => ?_⟩
  obtain ⟨A,hA⟩ := aff t ht
  exact ⟨A,fun z hz => (he ((hcov _).2 ⟨_,ht,hz⟩)).trans (hA hz)⟩

theorem TriOn.union {f : E → Point} {S T} (h : TriOn f S) (k : TriOn f T) : TriOn f (S ∪ T) := by
  obtain ⟨a,ca,fa⟩ := h
  obtain ⟨b,cb,fb⟩ := k
  exact ⟨a++b,fun z => by simp [ca z,cb z,or_and_right,exists_or],
    fun t ht => (List.mem_append.mp ht).elim (fa t) (fb t)⟩

theorem TriOn.image {f : E → Point} {g : F → Point} {S} (h : TriOn f S)
    (J : E →ᵃ[ℚ] F) (K : F →ᵃ[ℚ] E) (inv : ∀ x ∈ S, K (J x) = x)
    (eqn : ∀ x ∈ S, g (J x) = f x) : TriOn g (J '' S) := by
  obtain ⟨fs,cover,aff⟩ := h
  have hull (t : Fin 3 → E) :
      convexHull ℚ (range (J ∘ t)) = J '' convexHull ℚ (range t) := by
    rw [range_comp,J.image_convexHull]
  refine ⟨fs.map (fun t => J ∘ t),?_,?_⟩
  · intro y
    simp only [List.mem_map,exists_exists_and_eq_and,hull]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨t,ht,hxt⟩ := (cover _).1 hx
      exact ⟨_,ht,x,hxt,rfl⟩
    · rintro ⟨t,ht,x,hx,rfl⟩
      exact ⟨_,(cover _).2 ⟨_,ht,hx⟩,rfl⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    obtain ⟨A,hA⟩ := aff s hs
    refine ⟨A.comp K,?_⟩
    rw [hull]
    rintro _ ⟨x,hx,rfl⟩
    have hS := (cover x).2 ⟨_,hs,hx⟩
    simp only [comp_apply,inv _ hS,eqn _ hS,hA hx]

private def lower : Fin 3 → Plane := ![(0,0),(1,0),(1,1)]
private def upper : Fin 3 → Plane := ![(0,0),(0,1),(1,1)]

private theorem lower_mem (t h : ℚ) : (t,h) ∈ convexHull ℚ (range lower) ↔
    (t,h) ∈ rect 0 1 ∧ h ≤ t := by
  rw [Submission.Lib.KirbyMovieChecks.Cell.hull_weights]
  constructor
  · rintro ⟨w,hw,hs,he⟩
    rw [Fin.sum_univ_three] at hs he
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg Prod.snd he
    simp [lower] at e₁ e₂
    exact ⟨⟨⟨by linarith [hw 1,hw 2],by linarith [hw 0]⟩,⟨by linarith [hw 2],by linarith [hw 0,hw 1]⟩⟩,
      by linarith [hw 1]⟩
  · rintro ⟨⟨⟨t₀,t₁⟩,h₀,h₁⟩,ht⟩
    refine ⟨![1-t,t-h,h],?_,?_,?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
    · ext <;> simp [Fin.sum_univ_three,lower]

private theorem upper_mem (t h : ℚ) : (t,h) ∈ convexHull ℚ (range upper) ↔
    (t,h) ∈ rect 0 1 ∧ t ≤ h := by
  let J : Plane →ᵃ[ℚ] Plane := AffineMap.snd.prod AffineMap.fst
  have eqn : upper = J ∘ lower := by funext i; fin_cases i <;> rfl
  rw [eqn, range_comp, ← J.image_convexHull]
  have eq : (t,h) ∈ J '' convexHull ℚ (range lower) ↔ (h,t) ∈ convexHull ℚ (range lower) := by
    constructor
    · rintro ⟨⟨a,b⟩,hb,he⟩
      change (b,a) = (t,h) at he
      cases he
      exact hb
    · exact fun hm => ⟨_,hm,rfl⟩
  rw [eq,lower_mem]
  exact and_congr_left fun _ => and_comm

/-- Split a ruled rectangle along the diagonal from the lower left to the upper right. -/
theorem panel_faces (f : E × ℚ → Point) (a b : E)
    (A B : E × ℚ →ᵃ[ℚ] Point)
    (low : ∀ t ∈ I, ∀ h ∈ I, h ≤ t → f (lineMap a b t,h) = A (lineMap a b t,h))
    (high : ∀ t ∈ I, ∀ h ∈ I, t ≤ h → f (lineMap a b t,h) = B (lineMap a b t,h)) :
    TriOn f (segment ℚ a b ×ˢ I) := by
  let J := (lineMap (k := ℚ) a b).prodMap (AffineMap.id ℚ ℚ)
  have hull (c : Fin 3 → Plane) :
      convexHull ℚ (range (J ∘ c)) = J '' convexHull ℚ (range c) := by
    rw [range_comp,J.image_convexHull]
  refine ⟨[J ∘ lower,J ∘ upper],?_,?_⟩
  · rintro ⟨x,h⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,hull]
    constructor
    · rintro ⟨hx,hh⟩
      obtain ⟨t,ht,rfl⟩ := segment_eq_image_lineMap (𝕜 := ℚ) a b ▸ hx
      rcases le_total h t with hc | hc
      · exact Or.inl ⟨(t,h),(lower_mem ..).2 ⟨⟨ht,hh⟩,hc⟩,rfl⟩
      · exact Or.inr ⟨(t,h),(upper_mem ..).2 ⟨⟨ht,hh⟩,hc⟩,rfl⟩
    · rintro (⟨⟨t,v⟩,ht,he⟩|⟨⟨t,v⟩,ht,he⟩)
      all_goals
        first | replace ht := (lower_mem ..).1 ht | replace ht := (upper_mem ..).1 ht
        rw [← he]
        exact ⟨segment_eq_image_lineMap (𝕜 := ℚ) a b ▸ ⟨t,ht.1.1,rfl⟩,ht.1.2⟩
  · intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl <;> rw [hull]
    · refine ⟨A,?_⟩
      rintro _ ⟨⟨t,h⟩,ht,rfl⟩
      obtain ⟨⟨ht,hh⟩,hle⟩ := (lower_mem ..).1 ht
      exact low t ht h hh hle
    · refine ⟨B,?_⟩
      rintro _ ⟨⟨t,h⟩,ht,rfl⟩
      obtain ⟨⟨ht,hh⟩,hle⟩ := (upper_mem ..).1 ht
      exact high t ht h hh hle

end

def sweepAffine (w : Point) : Point × ℚ →ᵃ[ℚ] Point :=
  (LinearMap.fst ℚ Point ℚ + (LinearMap.snd ℚ Point ℚ).smulRight w).toAffineMap

theorem sweep_faces (w : Point) (es : List Edge) : TriOn (sweep w) (carrier es ×ˢ I) := by
  induction es with
  | nil => exact ⟨[],by simp [carrier],by simp⟩
  | cons e es ih =>
    rw [Submission.Obl.Piccirillo__reducesOfPolygonalPictures.carrier_cons,union_prod]
    exact (panel_faces (sweep w) e.1 e.2 (sweepAffine w) (sweepAffine w)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)).union ih

end
end Submission.Obl.Piccirillo__correctCollarFramingOnReturn
