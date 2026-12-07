import Submission.Lib.PlanarCurvature
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! The numerical corner count for faces indexed by cycles of a permutation. -/

namespace Submission.Obl.RankFaceCurvature

open scoped BigOperators

noncomputable section

variable {D : Type*}

abbrev Faces (φ : Equiv.Perm D) := Quotient (Equiv.Perm.SameCycle.setoid φ)

def faceOf (φ : Equiv.Perm D) (d : D) : Faces φ := Quotient.mk _ d

abbrev Darts (φ : Equiv.Perm D) (f : Faces φ) := {d : D // faceOf φ d = f}

theorem faceOf_next (φ : Equiv.Perm D) (d : D) : faceOf φ (φ d) = faceOf φ d := by
  apply Quotient.sound
  exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl φ d)

def next (φ : Equiv.Perm D) (f : Faces φ) : Equiv.Perm (Darts φ f) :=
  φ.subtypePerm (fun d => by rw [faceOf_next])

theorem next_val (φ : Equiv.Perm D) (f : Faces φ) (i : Darts φ f) :
    (next φ f i).val = φ i.val := rfl

theorem previous_val (φ : Equiv.Perm D) (f : Faces φ) (i : Darts φ f) :
    ((next φ f).symm i).val = φ.symm i.val := rfl

variable [Fintype D]

/-- Two-periodicity propagates around a permutation cycle. -/
theorem periodTwo_of_sameCycle (φ : Equiv.Perm D) {a b : D}
    (same : φ.SameCycle a b) (period : φ (φ a) = a) : φ (φ b) = b := by
  obtain ⟨k, rfl⟩ := same.exists_nat_pow_eq
  clear same
  induction k with
  | zero => simpa using period
  | succ k ih =>
    simpa only [pow_succ', Equiv.Perm.mul_apply] using congrArg φ ih

variable [DecidableEq D]

local instance faceDecidableEq (φ : Equiv.Perm D) : DecidableEq (Faces φ) :=
  Classical.decEq _

/-- A representative corner of each face. -/
def representative (φ : Equiv.Perm D) (f : Faces φ) : Darts φ f :=
  ⟨f.out, Quotient.out_eq f⟩

theorem two_le_face_card (φ : Equiv.Perm D) (no_fixed : ∀ i, φ i ≠ i) (f : Faces φ) :
    2 ≤ Fintype.card (Darts φ f) := by
  classical
  let i := representative φ f
  have hi : i ≠ next φ f i := by
    intro h
    exact no_fixed i.val (congrArg Subtype.val h).symm
  calc
    2 = ({i, next φ f i} : Finset (Darts φ f)).card := by simp [hi]
    _ ≤ Fintype.card (Darts φ f) := Finset.card_le_univ _

theorem three_le_face_card (φ : Equiv.Perm D) (no_fixed : ∀ i, φ i ≠ i) (f : Faces φ)
    (no_two : ∀ i : Darts φ f, φ (φ i.val) ≠ i.val) :
    3 ≤ Fintype.card (Darts φ f) := by
  classical
  let i := representative φ f
  have hi : i ≠ next φ f i := by
    intro h
    exact no_fixed i.val (congrArg Subtype.val h).symm
  have hj : next φ f i ≠ next φ f (next φ f i) := by
    intro h
    exact no_fixed (φ i.val) (congrArg Subtype.val h).symm
  have hk : i ≠ next φ f (next φ f i) := by
    intro h
    exact no_two i (congrArg Subtype.val h).symm
  calc
    3 = ({i, next φ f i, next φ f (next φ f i)} : Finset (Darts φ f)).card := by
      simp [hi, hj, hk]
    _ ≤ Fintype.card (Darts φ f) := Finset.card_le_univ _

/-- The paper's corner weights: outer and bigon corners have weight zero. -/
def weight {N : ℕ} (q : D → Option (Fin N)) (φ : Equiv.Perm D) (i : D) : ℝ :=
  if q i = none then 0 else if φ (φ i) = i then 0
  else if q (φ.symm i) = none then (if q (φ i) = none then 1 else 1 / 2)
  else if q (φ i) = none then 1 / 2 else 1 / 3

/-- Each cycle satisfies the face inequality, including two-corner faces. -/
theorem face_bound {N : ℕ} (q : D → Option (Fin N)) (φ : Equiv.Perm D)
    (no_fixed : ∀ i, φ i ≠ i) (f : Faces φ) :
    ∑ i : Darts φ f, weight q φ i.val ≤ (Fintype.card (Darts φ f) : ℝ) - 2 := by
  classical
  by_cases hb : ∃ i : Darts φ f, φ (φ i.val) = i.val
  · obtain ⟨i, hi⟩ := hb
    have hp : ∀ j : Darts φ f, φ (φ j.val) = j.val := by
      intro j
      apply periodTwo_of_sameCycle φ _ hi
      exact Quotient.eq.mp (i.property.trans j.property.symm)
    have hz : ∑ i : Darts φ f, weight q φ i.val = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [weight, hp j]
    rw [hz]
    have hc : (2 : ℝ) ≤ (Fintype.card (Darts φ f) : ℝ) := by
      exact_mod_cast two_le_face_card φ no_fixed f
    linarith
  · have hp : ∀ i : Darts φ f, φ (φ i.val) ≠ i.val := by
      intro i hi
      exact hb ⟨i, hi⟩
    let outer : Finset (Darts φ f) := Finset.univ.filter (fun i => q i.val = none)
    have hd : ∀ i : Darts φ f, (next φ f).symm i ≠ next φ f i := by
      intro i hi
      have h := congrArg (fun j : Darts φ f => φ j.val) hi
      simp only [previous_val, next_val, Equiv.apply_symm_apply] at h
      exact hp i h.symm
    have he : ∀ i : Darts φ f, weight q φ i.val =
        Submission.Lib.PlanarCurvature.faceCornerCost outer (next φ f).symm (next φ f) i := by
      intro i
      simp only [weight, hp i, if_false, Submission.Lib.PlanarCurvature.faceCornerCost,
        outer, Finset.mem_filter, Finset.mem_univ, true_and, previous_val, next_val]
    simp_rw [he]
    exact Submission.Lib.PlanarCurvature.face_cost_bound outer (next φ f).symm (next φ f)
      hd (three_le_face_card φ no_fixed f hp)

/-- Euler summation for a dart permutation with no monogon faces. -/
theorem curvature {N E : ℕ} (q : D → Option (Fin N)) (φ : Equiv.Perm D)
    (darts : Fintype.card D = 2 * E)
    (euler : N + Nat.card (Faces φ) = E + 1)
    (no_fixed : ∀ i, φ i ≠ i) :
    (2 : ℝ) ≤ ∑ v : Fin N, (2 - ∑ i : D, if q i = some v then weight q φ i else 0) := by
  classical
  let _ : Fintype (Faces φ) := Fintype.ofFinite _
  let length : Faces φ → ℕ := fun f => Fintype.card (Darts φ f)
  let cost : Fin N → ℝ := fun v => ∑ i : D, if q i = some v then weight q φ i else 0
  let faceCost : Faces φ → ℝ := fun f => ∑ i : Darts φ f, weight q φ i.val
  have balance : ∑ v, cost v = ∑ f, faceCost f := by
    calc
      ∑ v, cost v = ∑ i : D, weight q φ i := by
        dsimp only [cost]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        cases hq : q i with
        | none => simp [hq, weight]
        | some v => simp
      _ = ∑ f, faceCost f := (Fintype.sum_fiberwise (faceOf φ) (weight q φ)).symm
  have perimeter : ∑ f, length f = 2 * E := by
    calc
      ∑ f, length f = Fintype.card D := by
        rw [← Fintype.card_sigma]
        exact Fintype.card_congr (Equiv.sigmaFiberEquiv (faceOf φ))
      _ = 2 * E := darts
  have euler' : Fintype.card (Fin N) + Fintype.card (Faces φ) = E + 1 := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card]
    exact euler
  exact Submission.Lib.PlanarCurvature.curvature_from_faces E length cost faceCost
    balance perimeter euler' (face_bound q φ no_fixed)

end

end Submission.Obl.RankFaceCurvature

theorem Submission.RankFaceCurvature : ∀ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
    (N : ℕ) (q : D → Option (Fin N)) (φ : Equiv.Perm D) (E : ℕ),
    (fun (C : D → ℝ) => Fintype.card D = 2 * E →
      N + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) = E + 1 →
      (∀ i, φ i ≠ i) → (2 : ℝ) ≤ Finset.univ.sum (fun v : Fin N =>
        2 - Finset.univ.sum (fun i : D => if q i = some v then C i else 0)))
    (fun i => if q i = none then 0 else if φ (φ i) = i then 0
      else if q (φ.symm i) = none then (if q (φ i) = none then 1 else 1 / 2)
      else if q (φ i) = none then 1 / 2 else 1 / 3) := by
  intro D _ _ N q φ E hd heuler hno
  exact Submission.Obl.RankFaceCurvature.curvature q φ hd heuler hno
