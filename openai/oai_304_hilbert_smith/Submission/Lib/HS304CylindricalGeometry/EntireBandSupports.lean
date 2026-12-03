-- Adapted from: here:o223
import Submission.Lib.HS304CylindricalGeometry.ClosedStacks
import Submission.Lib.HS304CylindricalGeometry.ClosedSupportSubcomplex

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Set
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace BandSupports

/-- The exact support of a section inside a given set. -/
def sectionSupport {X : Type*} (S : Set (X × ℝ)) (r : X → ℝ) : Set X :=
  {x | (x, r x) ∈ S}

theorem isClosed_sectionSupport {X : Type*} [TopologicalSpace X]
    (S : Set (X × ℝ)) (hS : IsClosed S) (r : C(X, ℝ)) : IsClosed (sectionSupport S r) :=
  hS.preimage (continuous_id.prodMk r.continuous)

/-- Parameters over which a closed set contains an entire closed interval. -/
def entire {X : Type*} (S : Set (X × ℝ)) (l u : X → ℝ) : Set X :=
  {x | ∀ t, l x ≤ t → t ≤ u x → (x, t) ∈ S}

/-- Whole-band support stays closed even where the band collapses. -/
theorem isClosed_entire {X : Type*} [TopologicalSpace X]
    (S : Set (X × ℝ)) (hS : IsClosed S) (l u : C(X, ℝ))
    (hlu : ∀ x, l x ≤ u x) : IsClosed (entire S l u) := by
  have heq : entire S l u =
      ⋂ a : unitInterval, {x | (x, l x + a.val * (u x - l x)) ∈ S} := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr fun a => hx _
        (closedBandParam l u hlu (x, a)).property.1
        (closedBandParam l u hlu (x, a)).property.2
    · intro hx t hlt htu
      obtain ⟨⟨y, a⟩, hya⟩ := closedBandParam_surjective l u hlu ⟨(x, t), hlt, htu⟩
      have hy : y = x := congrArg (fun z => z.val.1) hya
      subst y
      have ht : l x + a.val * (u x - l x) = t := congrArg (fun z => z.val.2) hya
      exact ht ▸ mem_iInter.mp hx a
  rw [heq]
  apply isClosed_iInter
  intro a
  exact hS.preimage (continuous_id.prodMk
    (l.continuous.add (continuous_const.mul (u.continuous.sub l.continuous))))

/-- Entire singleton bands recover the exact section support. -/
theorem mem_entire_degenerate {X : Type*} (S : Set (X × ℝ)) (l u : X → ℝ)
    (x : X) (hlu : l x = u x) : x ∈ entire S l u ↔ (x, l x) ∈ S := by
  constructor
  · intro hx
    exact hx _ le_rfl hlu.le
  · intro hx t hlt htu
    have ht : t = l x := le_antisymm (hlu ▸ htu) hlt
    exact ht.symm ▸ hx

/-- A closed fibre that contains the open interval also contains its
endpoints. No separation assumption on the parameter space is needed. -/
theorem entire_of_open_interval {X : Type*} [TopologicalSpace X]
    (S : Set (X × ℝ)) (hS : IsClosed S) (x : X) (a b : ℝ) (hab : a < b)
    (hin : ∀ t, a < t → t < b → (x, t) ∈ S) :
    ∀ t, a ≤ t → t ≤ b → (x, t) ∈ S := by
  have hc : IsClosed {t : ℝ | (x, t) ∈ S} :=
    hS.preimage (continuous_const.prodMk continuous_id)
  have hs : Ioo a b ⊆ {t : ℝ | (x, t) ∈ S} := fun t ht => hin t ht.1 ht.2
  have hclosure := closure_minimal hs hc
  rw [closure_Ioo hab.ne] at hclosure
  exact fun t hat htb => hclosure ⟨hat, htb⟩

/-- On a noncollapsed gap, one interior member determines the whole closed
band whenever membership is constant in the open gap. -/
theorem entire_of_interior_member {X : Type*} [TopologicalSpace X]
    (S : Set (X × ℝ)) (hS : IsClosed S) (l u : X → ℝ) (x : X) (t : ℝ)
    (hlt : l x < t) (htu : t < u x) (ht : (x, t) ∈ S)
    (hconstant : ∀ a b, l x < a → a < u x → l x < b → b < u x →
      ((x, a) ∈ S ↔ (x, b) ∈ S)) : x ∈ entire S l u := by
  exact entire_of_open_interval S hS x (l x) (u x) (hlt.trans htu)
    (fun a hla hau => (hconstant t a hlt htu hla hau).mp ht)

/-- Whole-band supports are invariant when the membership of every
normalized interval point is invariant. This includes collision fibres. -/
theorem entire_invariant {X : Type*} [TopologicalSpace X]
    (S : Set (X × ℝ)) (l u : C(X, ℝ)) (hlu : ∀ x, l x ≤ u x)
    (x y : X)
    (hinv : ∀ a : unitInterval,
      ((x, l x + a.val * (u x - l x)) ∈ S ↔
        (y, l y + a.val * (u y - l y)) ∈ S)) :
    x ∈ entire S l u ↔ y ∈ entire S l u := by
  have hforall (x : X) : x ∈ entire S l u ↔
      ∀ a : unitInterval, (x, l x + a.val * (u x - l x)) ∈ S := by
    constructor
    · intro hx a
      exact hx _ (closedBandParam l u hlu (x, a)).property.1
        (closedBandParam l u hlu (x, a)).property.2
    · intro hx t hlt htu
      obtain ⟨⟨z, a⟩, hza⟩ := closedBandParam_surjective l u hlu ⟨(x, t), hlt, htu⟩
      have hz : z = x := congrArg (fun z => z.val.1) hza
      subst z
      have ht : l x + a.val * (u x - l x) = t := congrArg (fun z => z.val.2) hza
      exact ht ▸ hx a
  rw [hforall x, hforall y]
  exact forall_congr' hinv

/-- Between the extreme members of a finite list, a real number is either
one listed value or lies strictly between two consecutive listed values. -/
theorem eq_or_between {k : ℕ} (r : Fin (k + 2) → ℝ) (t : ℝ)
    (hlo : r 0 ≤ t) (hhi : t ≤ r (Fin.last (k + 1))) :
    (∃ i, t = r i) ∨ ∃ j : Fin (k + 1), r j.castSucc < t ∧ t < r j.succ := by
  classical
  by_cases heq : ∃ i, t = r i
  · exact Or.inl heq
  right
  let C : Finset (Fin (k + 2)) := Finset.univ.filter fun i => r i ≤ t
  have hC : C.Nonempty := ⟨0, by simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlo⟩
  let i := C.max' hC
  have hi : r i ≤ t := (Finset.mem_filter.mp (C.max'_mem hC)).2
  have hilt : i.val < k + 1 := by
    by_contra h
    have hiLast : i = Fin.last (k + 1) := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    exact heq ⟨i, le_antisymm (hiLast ▸ hhi) hi⟩
  let j : Fin (k + 1) := ⟨i.val, hilt⟩
  have hji : j.castSucc = i := Fin.ext rfl
  refine ⟨j, ?_, ?_⟩
  · rw [hji]
    exact lt_of_le_of_ne hi (fun h => heq ⟨i, h.symm⟩)
  · apply lt_of_not_ge
    intro hj
    have hjC : j.succ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have hle : j.succ ≤ i := C.le_max' _ hjC
    have hv : j.val + 1 ≤ i.val := hle
    change i.val + 1 ≤ i.val at hv
    omega

/-- A bounded closed fibre with constant membership on each open gap is
exactly a union of selected entire closed bands and selected level sections. -/
theorem mem_iff_sections_or_entire_bands {X : Type*} [TopologicalSpace X] {k : ℕ}
    (S : Set (X × ℝ)) (hS : IsClosed S) (r : Fin (k + 2) → X → ℝ)
    (hbound : ∀ x t, (x, t) ∈ S → r 0 x ≤ t ∧ t ≤ r (Fin.last (k + 1)) x)
    (hgap : ∀ x (j : Fin (k + 1)) a b,
      r j.castSucc x < a → a < r j.succ x →
      r j.castSucc x < b → b < r j.succ x → ((x, a) ∈ S ↔ (x, b) ∈ S))
    (x : X) (t : ℝ) :
    (x, t) ∈ S ↔
      (∃ i, x ∈ sectionSupport S (r i) ∧ t = r i x) ∨
      ∃ j : Fin (k + 1), x ∈ entire S (r j.castSucc) (r j.succ) ∧
        r j.castSucc x ≤ t ∧ t ≤ r j.succ x := by
  constructor
  · intro ht
    rcases eq_or_between (fun i => r i x) t (hbound x t ht).1 (hbound x t ht).2 with
      hlevel | ⟨j, hlt, htu⟩
    · obtain ⟨i, hi⟩ := hlevel
      refine Or.inl ⟨i, ?_, hi⟩
      change (x, r i x) ∈ S
      simpa only [hi] using ht
    · exact Or.inr ⟨j,
        entire_of_interior_member S hS (r j.castSucc) (r j.succ) x t hlt htu ht (hgap x j),
        hlt.le, htu.le⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, hlt, htu⟩)
    · exact hi
    · exact hj t hlt htu

/-- Closed whole-band supports constant on parameter times open coefficient
faces are precisely fixed subcomplexes of the coefficient base. -/
theorem exists_entire_subcomplex {B : Type} [TopologicalSpace B] [Nonempty B] {n : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n))
    (S : Set ((B × realization K) × ℝ)) (hS : IsClosed S)
    (l u : C(B × realization K, ℝ)) (hlu : ∀ z, l z ≤ u z)
    (hinv : ∀ (b c : B) (x y : realization K),
      x.val.weights.support = y.val.weights.support →
        ((b, x) ∈ entire S l u ↔ (c, y) ∈ entire S l u)) :
    ∃ D : PreAbstractSimplicialComplex (Fin n), D ≤ K ∧
      ∀ (b : B) (x : realization K), (b, x) ∈ entire S l u ↔ x.val ∈ realization D :=
  exists_subcomplex_of_closed_parameter_support_invariant K (entire S l u)
    (isClosed_entire S hS l u hlu) hinv

end BandSupports

end

end Submission.Lib.HS304CylindricalGeometry
