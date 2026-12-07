import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.Contacts
import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.Interval

/-! A triangle and the oriented boundary of a second triangle have reciprocal intersection counts. -/

namespace Submission.Obl.Piccirillo__pantsOfLongitudeSplice.TrianglePair

open Submission.Lib.KirbyBands

private abbrev Index := Fin 3 ⊕ Fin 3
private abbrev State := Index → ℚ

private def Solution (A B : Triangle) (x : State) := Meet A B (x ∘ Sum.inl) (x ∘ Sum.inr)

private def direction (A B : Triangle) : State := Sum.elim (speed A B) (-speed B A)
private def value (A B : Triangle) : Index → ℤ := Sum.elim (flux A B) (-flux B A)

private theorem shift_sol {A B : Triangle} {x : State} (m : Solution A B x) (t : ℚ) :
    Solution A B (fun i => x i + t*direction A B i) := by
  have H := m.shift t
  change Meet A B (x ∘ Sum.inl + t • speed A B) (fun j => x (.inr j) + t * (-speed B A j))
  convert H using 2
  simp [Function.comp_def, sub_eq_add_neg]

private structure Event (A B : Triangle) (i : Index) where
  x : State
  sol : Solution A B x
  zero : x i = 0
  pos : ∀ j, j ≠ i → 0 < x j
  transverse : direction A B i ≠ 0
  sign : value A B i = if 0 < direction A B i then 1 else -1
  unique : ∀ y, Solution A B y → y i = 0 → y = x

private theorem event_of_value {A B : Triangle} (i : Index) (h : value A B i ≠ 0) :
    Nonempty (Event A B i) := by
  cases i with
  | inl i =>
    obtain ⟨C⟩ := contact_of_flux h
    refine ⟨⟨Sum.elim C.w C.z,C.meet,C.zero,?_,C.transverse,C.value,?_⟩⟩
    · rintro (j|j) hj
      · exact C.left_pos j (fun e => hj (congrArg Sum.inl e))
      · exact C.right_pos j
    · intro y hy hz
      obtain ⟨h₁,h₂⟩ := C.unique _ _ hy hz
      funext j
      cases j with
      | inl k => exact congrFun h₁ k
      | inr k => exact congrFun h₂ k
  | inr i =>
    obtain ⟨C⟩ := contact_of_flux ((neg_ne_zero.mp h) : flux B A i ≠ 0)
    refine ⟨⟨Sum.elim C.z C.w,C.meet.symm,C.zero,?_,neg_ne_zero.mpr C.transverse,?_,?_⟩⟩
    · rintro (j|j) hj
      · exact C.right_pos j
      · exact C.left_pos j (fun e => hj (congrArg Sum.inr e))
    · change -(flux B A i) = if 0 < -speed B A i then 1 else -1
      rw [C.value]
      rcases lt_or_gt_of_ne C.transverse with hn|hp <;> simp [*,not_lt_of_gt]
    · intro y hy hz
      obtain ⟨h₁,h₂⟩ := C.unique _ _ hy.symm hz
      funext j
      cases j with
      | inl k => exact congrFun h₂ k
      | inr k => exact congrFun h₁ k

private theorem value_ne_of_zero {A B : Triangle} (h₁ : Regular A B) (h₂ : Regular B A)
    {x : State} (hy : Solution A B x) (hx : ∀ i, 0 ≤ x i) (i : Index) (h : x i = 0) :
    value A B i ≠ 0 := by
  cases i with
  | inl i => exact flux_ne_of_zero h₁ hy (fun k => hx (.inl k)) (fun k => hx (.inr k)) h
  | inr i => exact neg_ne_zero.mpr (flux_ne_of_zero h₂ hy.symm (fun k => hx (.inr k)) (fun k => hx (.inl k)) h)

private theorem event_line {A B : Triangle} {i : Index} (E : Event A B i)
    {y : State} (hy : Solution A B y) : ∃ t : ℚ, ∀ j, E.x j + t * direction A B j = y j := by
  let t := -y i / direction A B i
  have he := E.unique _ (shift_sol hy t) (by simp [t,E.transverse])
  exact ⟨-t,fun j => by have h := congrFun he j; linarith⟩

/-- Each transverse endpoint of the intersection segment lies on a unique side.
Its two endpoint contributions have opposite signs in the barycentric solution line. -/
theorem boundary_reciprocity (A B : Triangle) (h₁ : Regular A B) (h₂ : Regular B A) :
    ∑ i, flux A B i = ∑ i, flux B A i := by
  suffices H : ∑ i, value A B i = 0 by
    apply sub_eq_zero.mp
    simpa [Fintype.sum_sum_type,value,← sub_eq_add_neg] using H
  by_cases h : ∀ i, value A B i = 0
  · simp [h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨E⟩ := event_of_value i hi
  apply sum_endpoint_signs E.x (direction A B) (value A B)
  · intro j
    by_cases hj : j = i
    · simp [hj,E.zero]
    · exact (E.pos j hj).le
  · simp only [direction,Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,Pi.neg_apply,Finset.sum_neg_distrib]
    simp only [Fin.sum_univ_three]
    change total (speed A B) + -total (speed B A) = 0
    simp [total_speed]
  · exact ⟨i,E.transverse⟩
  · intro k hk
    obtain ⟨F⟩ := event_of_value k hk
    obtain ⟨t,ht⟩ := event_line E F.sol
    refine ⟨t,fun j => ?_, (ht k).trans F.zero⟩
    rw [ht]
    by_cases hj : j = k
    · simp [hj,F.zero]
    · exact (F.pos j hj).le
  · intro t ht k hk
    let y : State := fun j => E.x j + t * direction A B j
    have hy : Solution A B y := shift_sol E.sol t
    obtain ⟨F⟩ := event_of_value k (value_ne_of_zero h₁ h₂ hy ht k hk)
    have he := F.unique y hy hk
    refine ⟨F.transverse,F.sign,fun j hj => ?_⟩
    change 0 < y j
    rw [he]
    exact F.pos j hj

end Submission.Obl.Piccirillo__pantsOfLongitudeSplice.TrianglePair
