import Submission.Obl.DeploymentCompression.Distance

set_option autoImplicit false

namespace Submission.Obl.DeploymentCompression

open MeasureTheory Set

variable {Z : Type*} [MeasurableSpace Z]

/-- A Borel forest on the classes outside an invariant root set. -/
structure Descent (S Q : Setoid Z) (Y : Set Z) where
  rank : Z → ℕ
  parent : Z → Z
  measurable_rank : Measurable rank
  measurable_parent : Measurable parent
  rank_zero : ∀ x, rank x = 0 ↔ x ∈ Y
  parent_fixed : ∀ x ∈ Y, parent x = x
  rank_parent : ∀ x ∉ Y, rank (parent x) + 1 = rank x
  parent_rel : ∀ x, Q.r x (parent x)
  invariant : IsInvariant S Y
  parent_class : ∀ x y, S.r x y → x ∉ Y → parent x = parent y

namespace Descent

variable {S Q : Setoid Z} {Y : Set Z} (D : Descent S Q Y)

def root (x : Z) : Z := D.parent^[D.rank x] x

theorem measurable_root : Measurable D.root := by
  have hm : Measurable (fun p : Z × ℕ => D.parent^[p.2] p.1) :=
    measurable_from_prod_countable_left (fun n => D.measurable_parent.iterate n)
  exact hm.comp (measurable_id.prodMk D.measurable_rank)

theorem root_eq_self {x : Z} (hx : x ∈ Y) : D.root x = x := by
  simp only [root, (D.rank_zero x).mpr hx, Function.iterate_zero_apply]

theorem rank_parent_all (x : Z) : D.rank (D.parent x) = D.rank x - 1 := by
  by_cases hx : x ∈ Y
  · rw [D.parent_fixed x hx, (D.rank_zero x).mpr hx]
  · have := D.rank_parent x hx
    omega

theorem rank_iterate (n : ℕ) (x : Z) : D.rank (D.parent^[n] x) = D.rank x - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', D.rank_parent_all, ih]
    omega

theorem root_mem (x : Z) : D.root x ∈ Y := by
  apply (D.rank_zero _).mp
  simpa only [root, Nat.sub_self] using D.rank_iterate (D.rank x) x

theorem root_parent (x : Z) : D.root (D.parent x) = D.root x := by
  by_cases hx : x ∈ Y
  · rw [D.parent_fixed x hx]
  · conv_rhs => unfold root
    rw [← D.rank_parent x hx, Function.iterate_succ_apply]
    rfl

theorem root_rel (x : Z) : Q.r x (D.root x) := by
  have h : ∀ n, Q.r x (D.parent^[n] x) := by
    intro n
    induction n with
    | zero => exact Q.refl x
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Q.trans ih (D.parent_rel _)
  exact h _

theorem root_class {x y : Z} (hxy : S.r x y) : S.r (D.root x) (D.root y) := by
  by_cases hx : x ∈ Y
  · rw [D.root_eq_self hx, D.root_eq_self ((D.invariant hxy).mp hx)]
    exact hxy
  · have he : D.root x = D.root y := by
      rw [← D.root_parent x, ← D.root_parent y, D.parent_class x y hxy hx]
    exact he ▸ S.refl (D.root x)

end Descent

end Submission.Obl.DeploymentCompression
