-- Adapted from: here:o025
import Submission.Lib.LeeDigon.Geometry
import Submission.Lib.LeeSaddles.LocalForm

/-! The extra circle in a horizontally smoothed digon. The local merge and split each
have a signed identity block with respect to the labeling of the small circle. -/

namespace Submission.Lib.LeeDigon.Digon.Opening

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Lib.LeeSaddles (countTrue countTrue_reindex)

noncomputable section

variable {d : Diagram} {B : Digon d} {s t : Resolution d} (O : B.Opening s t)

/-- The circle of the opened resolution that contains the four saddle corners. -/
def baseCircle : Circle t := circleOf t (O.outer, B.strand)

theorem inside_base {p : Node d} (h : B.inside p) : circleOf t p = O.baseCircle := by
  obtain ⟨j,k⟩ := p
  obtain ⟨rfl,hk⟩ := h
  exact (O.inner_open hk B.hit).trans (O.slide _)

theorem incident_base {p : Node d} (hp : incident O.side p) : circleOf t p = O.baseCircle := by
  rcases p with ⟨j,k⟩
  obtain ⟨hl,hk⟩ := hp
  have hk' := (O.side_hit _).mp hk
  have hj : j = B.second ∨ j = O.outer := by
    rcases hl with hl | hl
    · exact O.ends.elim (fun h => Or.inr (hl.trans h.1)) (fun h => Or.inl (hl.trans h.1))
    · have he : j = step O.side := Fin.ext hl
      exact O.ends.elim (fun h => Or.inl (he.trans h.2)) (fun h => Or.inr (he.trans h.2))
  rcases hj with rfl | rfl
  · exact O.inside_base ⟨rfl,hk'⟩
  exact O.outer_open hk' B.hit

private theorem corner_nodes : incident O.side (B.second,B.strand) ∧
    incident O.side (O.outer,B.strand) := by
  have hit := (O.side_hit _).mpr B.hit
  rcases O.ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨Or.inr (congrArg Fin.val h₂.symm),hit⟩,⟨Or.inl h₁.symm,hit⟩⟩
  exact ⟨⟨Or.inl h₁.symm,hit⟩,⟨Or.inr (congrArg Fin.val h₂.symm),hit⟩⟩

private def Miss (r : Resolution d) (p : Node d) : Prop :=
  ∀ q, incident O.side q → circleOf r p ≠ circleOf r q

private theorem miss_open (p : Node d) : O.Miss t p ↔ circleOf t p ≠ O.baseCircle := by
  constructor
  · intro h
    exact h _ O.corner_nodes.2
  · intro h q hq
    exact fun he => h (he.trans (O.incident_base hq))

private theorem miss_closed (p : Node d) : O.Miss s p ↔ circleOf t p ≠ O.baseCircle := by
  have hi : B.inside (B.second,B.strand) := ⟨rfl,B.hit⟩
  have ho : ¬B.inside (O.outer,B.strand) := fun h => O.outer_ne h.1
  constructor
  · intro h he
    by_cases hp : B.inside p
    · apply h _ O.corner_nodes.1 (O.circles.injective _)
      rw [O.circles_inside hp, O.circles_inside hi]
    · apply h _ O.corner_nodes.2 (O.circles.injective _)
      rw [O.circles_outside hp, O.circles_outside ho, he]
      rfl
  · intro h q hq he
    have hp : ¬B.inside p := fun h' => h (O.inside_base h')
    have eq := congrArg O.circles he
    rw [O.circles_outside hp] at eq
    by_cases hq' : B.inside q
    · rw [O.circles_inside hq'] at eq
      contradiction
    rw [O.circles_outside hq'] at eq
    exact h ((Option.some.inj eq).trans (O.incident_base hq))

/-- Extend an enhanced labeling by a chosen value on the small circle. -/
def extend (l : Bool) (x : Circle t → Bool) : Circle s → Bool :=
  fun c => (O.circles c).elim l x

private theorem outside_eq (l : Bool) (x : Circle t → Bool) (p : Node d)
    (hp : circleOf t p ≠ O.baseCircle) : O.extend l x (circleOf s p) = x (circleOf t p) := by
  simp [extend, O.circles_outside (fun hi => hp (O.inside_base hi))]

private theorem agree (l : Bool) (x y : Circle t → Bool) (r : Resolution d)
    (hm : ∀ p, O.Miss r p ↔ circleOf t p ≠ O.baseCircle) :
    (∀ p, O.Miss r p → O.extend l x (circleOf s p) = y (circleOf t p)) ↔
    ∀ c ≠ O.baseCircle, x c = y c := by
  constructor
  · intro H c hc
    induction c using Quot.ind with
    | _ p => exact (O.outside_eq _ _ _ hc).symm.trans (H p ((hm p).mpr hc))
  · intro H p hp
    exact (O.outside_eq _ _ _ ((hm p).mp hp)).trans (H _ ((hm p).mp hp))

private theorem countTrue_sum {I : Type} [Fintype I] (x : I → Bool) :
    countTrue x = ∑ i, (x i).toNat := by
  classical
  rw [countTrue, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_congr rfl (fun i _ => by cases x i <;> rfl)

include O in
theorem card_circles : Nat.card (Circle s) = Nat.card (Circle t) + 1 := by
  let _ : Fintype (Circle t) := Fintype.ofFinite _
  rw [Nat.card_congr O.circles, Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

theorem xCount_extend (l : Bool) (x : Circle t → Bool) :
    xCount ⟨s,O.extend l x⟩ = xCount ⟨t,x⟩ + l.toNat := by
  let _ : Fintype (Circle t) := Fintype.ofFinite _
  change countTrue (fun c => (O.circles c).elim l x) = countTrue x + l.toNat
  rw [countTrue_reindex O.circles (fun c => c.elim l x), countTrue_sum, countTrue_sum,
    Fintype.sum_option, add_comm]
  rfl

private theorem label_ext {I : Type} [Finite I] (p : I) {x y : I → Bool}
    (ha : ∀ c ≠ p, x c = y c) (hp : countTrue x % 2 = countTrue y % 2) : x = y := by
  classical
  let _ : Fintype I := Fintype.ofFinite _
  rw [countTrue_sum, countTrue_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase Finset.univ (fun i => (y i).toNat) (Finset.mem_univ p)] at hp
  have he : ∑ i ∈ Finset.univ.erase p, (x i).toNat = ∑ i ∈ Finset.univ.erase p, (y i).toNat :=
    Finset.sum_congr rfl (fun i hi => congrArg Bool.toNat (ha _ (Finset.ne_of_mem_erase hi)))
  rw [he] at hp
  funext c
  by_cases hc : c = p
  · subst c
    cases hx : x p <;> cases hy : y p <;> simp [hx,hy] at hp ⊢ <;> omega
  exact ha _ hc

/-- The component of the digon merge with the small circle labeled by 1 is the
identity under the geometric identification. -/
theorem saddle_unit (x y : Circle t → Bool) :
    saddleLabels O.side ⟨s,O.extend false x⟩ ⟨t,y⟩ ↔ x = y := by
  have h := O.agree false x y s O.miss_closed
  unfold Miss at h
  unfold saddleLabels
  dsimp only
  rw [h, O.card_circles, O.xCount_extend]
  simp only [Bool.toNat_false, add_zero, true_and, add_assoc]
  constructor
  · rintro ⟨ha,hp | ⟨hh,_⟩⟩
    · exact label_ext _ ha hp
    · omega
  · rintro rfl
    simp

/-- Projecting the digon split onto label X extracts its identity component. -/
theorem saddle_counit (x y : Circle t → Bool) :
    saddleLabels O.side ⟨t,y⟩ ⟨s,O.extend true x⟩ ↔ x = y := by
  have h := O.agree true x y t O.miss_open
  unfold Miss at h
  unfold saddleLabels
  simp_rw [eq_comm (a := y _) (b := O.extend _ _ _)]
  rw [h, O.card_circles, O.xCount_extend]
  simp only [Bool.toNat_true, true_and]
  constructor
  · rintro ⟨ha, ⟨hh,_⟩ | hp⟩
    · omega
    · apply label_ext _ ha
      change xCount ⟨t,x⟩ % 2 = xCount ⟨t,y⟩ % 2
      omega
  · rintro rfl
    exact ⟨fun _ _ => rfl, Or.inr (by omega)⟩

/-- Labeling the closed resolution amounts to independently labeling the small
circle and the circles of the opened resolution. -/
def labelEquiv : (Bool × (Circle t → Bool)) ≃ (Circle s → Bool) where
  toFun v := O.extend v.1 v.2
  invFun l := (l (O.circles.symm none), fun c => l (O.circles.symm (some c)))
  left_inv := by rintro ⟨b,l⟩; simp [extend]
  right_inv := by
    intro l
    funext c
    obtain ⟨c,rfl⟩ := O.circles.symm.surjective c
    cases c <;> simp [extend]

theorem quantum_extend (l : Bool) (x : Circle t → Bool) :
    quantumDegree ⟨s,O.extend l x⟩ = quantumDegree ⟨t,x⟩ +
      1 - 2 * l.toNat + ones s - ones t := by
  delta quantumDegree
  dsimp only
  rw [O.card_circles, O.xCount_extend]
  push_cast
  ring

open scoped Classical in
private theorem coefficient_at {r r' : Resolution d} {j : Crossing d} (he : cubeEdge j r r')
    (x : Circle r → Bool) (y : Circle r' → Bool) :
    coefficient ⟨r,x⟩ ⟨r',y⟩ =
      (if saddleLabels j ⟨r,x⟩ ⟨r',y⟩ then
        (-1 : ℚ) ^ Nat.card {i // i < j ∧ r i = true} else 0) := by
  classical
  delta coefficient
  rw [Finset.sum_eq_single j]
  · simp [he]
  · intro i _ hi
    have hn : ¬ cubeEdge i r r' := fun h => by simpa [h.1,h.2.1] using he.2.2 i hi
    simp [hn]
  · simp

open scoped Classical in
theorem coefficient_unit (he : cubeEdge O.side s t) (x y : Circle t → Bool) :
    coefficient ⟨s,O.extend false x⟩ ⟨t,y⟩ = if x = y then
      (-1 : ℚ) ^ Nat.card {i // i < O.side ∧ s i = true} else 0 := by
  rw [coefficient_at he, O.saddle_unit]

open scoped Classical in
theorem coefficient_counit (he : cubeEdge O.side t s) (x y : Circle t → Bool) :
    coefficient ⟨t,y⟩ ⟨s,O.extend true x⟩ = if x = y then
      (-1 : ℚ) ^ Nat.card {i // i < O.side ∧ t i = true} else 0 := by
  rw [coefficient_at he, O.saddle_counit]

end
end Submission.Lib.LeeDigon.Digon.Opening
