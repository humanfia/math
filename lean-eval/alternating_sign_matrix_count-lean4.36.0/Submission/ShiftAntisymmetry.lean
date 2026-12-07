import Submission.GeneralizedTriangle

namespace Submission.Helpers

lemma generalizedInterlacingSum_neg
    (n : ℕ) (bottom : Fin (n + 1) → ℤ)
    (f : (Fin n → ℤ) → ℤ) :
    generalizedInterlacingSum n bottom (fun row => -f row) =
      -generalizedInterlacingSum n bottom f := by
  simpa using generalizedInterlacingSum_smul n bottom (-1) f

lemma generalizedInterlacingSum_sub
    (n : ℕ) (bottom : Fin (n + 1) → ℤ)
    (f g : (Fin n → ℤ) → ℤ) :
    generalizedInterlacingSum n bottom (fun row => f row - g row) =
      generalizedInterlacingSum n bottom f -
        generalizedInterlacingSum n bottom g := by
  simp only [sub_eq_add_neg, generalizedInterlacingSum_add,
    generalizedInterlacingSum_neg]

lemma generalizedInterlacingSum_finset_sum
    {α : Type*} [DecidableEq α] (s : Finset α)
    (n : ℕ) (bottom : Fin (n + 1) → ℤ)
    (f : α → (Fin n → ℤ) → ℤ) :
    generalizedInterlacingSum n bottom
        (fun row => ∑ i ∈ s, f i row) =
      ∑ i ∈ s, generalizedInterlacingSum n bottom (f i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, generalizedInterlacingSum_zero_fun]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, generalizedInterlacingSum_add, ih]

lemma generalizedInterlacingSum_extendedSum_comm
    (n : ℕ) (bottom : Fin (n + 1) → ℤ) (a b : ℤ)
    (f : ℤ → (Fin n → ℤ) → ℤ) :
    generalizedInterlacingSum n bottom
        (fun row => extendedSum a b (fun x => f x row)) =
      extendedSum a b (fun x =>
        generalizedInterlacingSum n bottom (f x)) := by
  by_cases hab : a ≤ b
  · simp_rw [extendedSum_of_le hab]
    exact generalizedInterlacingSum_finset_sum
      (Finset.Icc a b) n bottom f
  · have hba : b < a := lt_of_not_ge hab
    simp_rw [extendedSum_of_gt hba]
    rw [generalizedInterlacingSum_neg]
    congr 1
    exact generalizedInterlacingSum_finset_sum
      (Finset.Ioo b a) n bottom f

lemma generalizedInterlacingSum_comm
    (m n : ℕ)
    (left : Fin (m + 1) → ℤ) (right : Fin (n + 1) → ℤ)
    (f : (Fin m → ℤ) → (Fin n → ℤ) → ℤ) :
    generalizedInterlacingSum m left (fun l =>
        generalizedInterlacingSum n right (f l)) =
      generalizedInterlacingSum n right (fun r =>
        generalizedInterlacingSum m left (fun l => f l r)) := by
  induction m with
  | zero =>
      simp only [generalizedInterlacingSum_zero]
  | succ m ih =>
      let initial : Fin (m + 1) → ℤ := Fin.init left
      let pivot : ℤ := initial (Fin.last m)
      let endpoint : ℤ := left (Fin.last (m + 1))
      let lowered : Fin (m + 1) → ℤ :=
        Function.update initial (Fin.last m) (pivot - 1)
      change
        generalizedInterlacingSum m initial (fun l =>
            extendedSum (pivot + 1) endpoint (fun x =>
              generalizedInterlacingSum n right
                (fun r => f (Fin.snoc l x) r))) +
          generalizedInterlacingSum m lowered (fun l =>
            generalizedInterlacingSum n right
              (fun r => f (Fin.snoc l pivot) r)) =
        generalizedInterlacingSum n right (fun r =>
          generalizedInterlacingSum m initial (fun l =>
              extendedSum (pivot + 1) endpoint (fun x =>
                f (Fin.snoc l x) r)) +
            generalizedInterlacingSum m lowered (fun l =>
              f (Fin.snoc l pivot) r))
      rw [generalizedInterlacingSum_add]
      have hfirst :
          generalizedInterlacingSum m initial (fun l =>
              extendedSum (pivot + 1) endpoint (fun x =>
                generalizedInterlacingSum n right
                  (fun r => f (Fin.snoc l x) r))) =
            generalizedInterlacingSum n right (fun r =>
              generalizedInterlacingSum m initial (fun l =>
                extendedSum (pivot + 1) endpoint (fun x =>
                  f (Fin.snoc l x) r))) := by
        rw [generalizedInterlacingSum_extendedSum_comm]
        simp_rw [ih]
        rw [← generalizedInterlacingSum_extendedSum_comm]
        apply generalizedInterlacingSum_congr
        intro r
        rw [generalizedInterlacingSum_extendedSum_comm]
      rw [hfirst, ih]

lemma extendedSum_remove_ends (x y : ℤ) (f : ℤ → ℤ) :
    extendedSum x (y - 1) f - extendedSum (x + 1) y f =
      f x - f y := by
  have hlower := extendedSum_lower_step x y f
  have hupper := extendedSum_upper_step x (y - 1) f
  rw [show y - 1 + 1 = y by ring] at hupper
  linarith

lemma extendedSum_square_shiftAntisym
    (f : ℤ → ℤ → ℤ)
    (hanti : ∀ x y,
      f x y + f (x + 1) (y + 1) - f x (y + 1) =
        -(f y x + f (y + 1) (x + 1) - f y (x + 1)))
    (x y : ℤ) :
    extendedSum (y + 1) x (fun w =>
        extendedSum (x + 1) y (fun z => f z w)) +
      extendedSum x (y - 1) (fun z => f z y) +
      extendedSum y (x - 1) (fun z => f z x) = 0 := by
  let H : ℤ → ℤ → ℤ := fun z w =>
    f z w + f (z + 1) (w + 1) - f z (w + 1)
  have hH (z w : ℤ) : H z w = -H w z := hanti z w
  let square : ℤ :=
    extendedSum x (y - 1) (fun z =>
      extendedSum x (y - 1) (fun w => H z w))
  have hsquare_neg : square = -square := by
    calc
      square =
          extendedSum x (y - 1) (fun z =>
            extendedSum x (y - 1) (fun w => -H w z)) := by
              apply congrArg (extendedSum x (y - 1))
              funext z
              apply congrArg (extendedSum x (y - 1))
              funext w
              exact hH z w
      _ = -extendedSum x (y - 1) (fun z =>
            extendedSum x (y - 1) (fun w => H w z)) := by
              simp only [extendedSum_neg]
      _ = -square := by
              rw [extendedSum_comm]
  have hsquare : square = 0 := by omega
  let s00 : ℤ :=
    extendedSum x (y - 1) (fun z =>
      extendedSum x (y - 1) (fun w => f z w))
  let s11 : ℤ :=
    extendedSum (x + 1) y (fun z =>
      extendedSum (x + 1) y (fun w => f z w))
  let s01 : ℤ :=
    extendedSum x (y - 1) (fun z =>
      extendedSum (x + 1) y (fun w => f z w))
  have hsquare_expand : square = s00 + s11 - s01 := by
    dsimp only [square, H, s00, s11, s01]
    simp_rw [extendedSum_sub, extendedSum_add]
    have hinner (z : ℤ) :
        extendedSum x (y - 1) (fun w => f z (w + 1)) =
          extendedSum (x + 1) y (fun w => f z w) := by
      simpa only [show y - 1 + 1 = y by ring] using
        (extendedSum_shift x (y - 1) 1 (fun w => f z w)).symm
    have hshift11 :
        extendedSum x (y - 1) (fun z =>
            extendedSum x (y - 1) (fun w => f (z + 1) (w + 1))) =
          extendedSum (x + 1) y (fun z =>
            extendedSum (x + 1) y (fun w => f z w)) := by
      calc
        _ = extendedSum x (y - 1) (fun z =>
              extendedSum (x + 1) y (fun w => f (z + 1) w)) := by
                apply congrArg (extendedSum x (y - 1))
                funext z
                exact hinner (z + 1)
        _ = _ := by
              simpa only [show y - 1 + 1 = y by ring] using
                (extendedSum_shift x (y - 1) 1
                  (fun z => extendedSum (x + 1) y
                    (fun w => f z w))).symm
    have hshift01 :
        extendedSum x (y - 1) (fun z =>
            extendedSum x (y - 1) (fun w => f z (w + 1))) =
          extendedSum x (y - 1) (fun z =>
            extendedSum (x + 1) y (fun w => f z w)) := by
      apply congrArg (extendedSum x (y - 1))
      funext z
      exact hinner z
    rw [hshift11, hshift01]
  have hs00_sub_s01 :
      s00 - s01 =
        extendedSum x (y - 1) (fun z => f z x - f z y) := by
    dsimp only [s00, s01]
    rw [← extendedSum_sub]
    apply congrArg (extendedSum x (y - 1))
    funext z
    exact extendedSum_remove_ends x y (f z)
  have hs11 :
      s11 + extendedSum x (y - 1) (fun z => f z x - f z y) = 0 := by
    have hsq0 : s00 + s11 - s01 = 0 := by
      rw [← hsquare_expand, hsquare]
    linarith
  have hreverse :
      extendedSum (y + 1) x (fun w =>
          extendedSum (x + 1) y (fun z => f z w)) =
        -s11 := by
    calc
      _ = -extendedSum (x + 1) y (fun w =>
            extendedSum (x + 1) y (fun z => f z w)) := by
              simpa only [show y + 1 - 1 = y by ring] using
                extendedSum_reverse (y + 1) x (fun w =>
                  extendedSum (x + 1) y (fun z => f z w))
      _ = -s11 := by
            dsimp only [s11]
            rw [extendedSum_comm]
  rw [hreverse]
  have hlast :
      extendedSum y (x - 1) (fun z => f z x) =
        -extendedSum x (y - 1) (fun z => f z x) := by
    simpa only [show y - 1 = y - 1 by rfl,
      show x - 1 + 1 = x by ring] using
        extendedSum_reverse y (x - 1) (fun z => f z x)
  rw [hlast]
  rw [extendedSum_sub] at hs11
  linarith

lemma generalizedInterlacingSum_cons_difference
    (n : ℕ) (tail : Fin (n + 1) → ℤ) (a b : ℤ)
    (f : (Fin (n + 1) → ℤ) → ℤ) :
    generalizedInterlacingSum (n + 1) (Fin.cons a tail) f -
        generalizedInterlacingSum (n + 1) (Fin.cons b tail) f =
      extendedSum a (b - 1) (fun x =>
        generalizedInterlacingSum n tail
          (fun row => f (Fin.cons x row))) := by
  let P : ℤ → Prop := fun z =>
    generalizedInterlacingSum (n + 1) (Fin.cons a tail) f -
        generalizedInterlacingSum (n + 1) (Fin.cons z tail) f =
      extendedSum a (z - 1) (fun x =>
        generalizedInterlacingSum n tail
          (fun row => f (Fin.cons x row)))
  change P b
  refine Int.inductionOn' b a ?_ ?_ ?_
  · dsimp only [P]
    simp
  · intro k hak ih
    dsimp only [P] at ih ⊢
    have hstep := generalizedInterlacingSum_cons_step n tail k f
    have hupper := extendedSum_upper_step a (k - 1) (fun x =>
      generalizedInterlacingSum n tail
        (fun row => f (Fin.cons x row)))
    rw [show k - 1 + 1 = k by ring] at hupper
    rw [show k + 1 - 1 = k by ring]
    linarith
  · intro k hka ih
    dsimp only [P] at ih ⊢
    have hstep :=
      generalizedInterlacingSum_cons_step n tail (k - 1) f
    rw [show k - 1 + 1 = k by ring] at hstep
    have hupper := extendedSum_upper_step a (k - 2) (fun x =>
      generalizedInterlacingSum n tail
        (fun row => f (Fin.cons x row)))
    rw [show k - 2 + 1 = k - 1 by ring] at hupper
    rw [show k - 1 - 1 = k - 2 by ring]
    linarith

def shiftAntisymValue
    {n : ℕ} (f : (Fin (n + 2) → ℤ) → ℤ)
    (x y : ℤ) (tail : Fin n → ℤ) : ℤ :=
  f (Fin.cons x (Fin.cons y tail)) +
    f (Fin.cons (x + 1) (Fin.cons (y + 1) tail)) -
    f (Fin.cons x (Fin.cons (y + 1) tail))

def IsShiftAntisymmetric
    (n : ℕ) (f : (Fin (n + 2) → ℤ) → ℤ) : Prop :=
  ∀ (x y : ℤ) (tail : Fin n → ℤ),
    shiftAntisymValue f x y tail =
      -shiftAntisymValue f y x tail

lemma generalizedInterlacingSum_shiftAntisymValue
    (n : ℕ) (f : (Fin (n + 2) → ℤ) → ℤ)
    (x y : ℤ) (tail : Fin (n + 1) → ℤ) :
    shiftAntisymValue
        (generalizedInterlacingSum (n + 2) · f) x y tail =
      generalizedInterlacingSum (n + 1) (Fin.cons (y + 1) tail)
          (fun row =>
            extendedSum (x + 1) y (fun z => f (Fin.cons z row))) +
        generalizedInterlacingSum n tail (fun row =>
          extendedSum x (y - 1) (fun z =>
            f (Fin.cons z (Fin.cons y row)))) := by
  simp only [shiftAntisymValue]
  rw [generalizedInterlacingSum_left_matching,
    generalizedInterlacingSum_left_matching,
    generalizedInterlacingSum_left_matching]
  have hcons_one (a b : ℤ) :
      (Fin.cons a (Fin.cons b tail) : Fin (n + 3) → ℤ) 1 = b := rfl
  simp only [Fin.tail_cons, Fin.cons_zero, hcons_one]
  have houter :
      generalizedInterlacingSum (n + 1) (Fin.cons y tail)
          (fun row => extendedSum x y
            (fun z => f (Fin.cons z row))) =
        generalizedInterlacingSum (n + 1) (Fin.cons (y + 1) tail)
            (fun row => extendedSum x y
              (fun z => f (Fin.cons z row))) +
          generalizedInterlacingSum n tail (fun row =>
            extendedSum x y (fun z =>
              f (Fin.cons z (Fin.cons y row)))) :=
    generalizedInterlacingSum_cons_step n tail y _
  rw [houter]
  have hfirst (row : Fin (n + 1) → ℤ) :
      extendedSum (x + 1) (y + 1) (fun z => f (Fin.cons z row)) -
          extendedSum x (y + 1) (fun z => f (Fin.cons z row)) =
        -f (Fin.cons x row) := by
    rw [extendedSum_lower_step x (y + 1)]
    ring
  have hsecond (row : Fin n → ℤ) :
      extendedSum x y (fun z => f (Fin.cons z (Fin.cons y row))) -
          f (Fin.cons y (Fin.cons y row)) =
        extendedSum x (y - 1)
          (fun z => f (Fin.cons z (Fin.cons y row))) := by
    have hupper := extendedSum_upper_step x (y - 1)
      (fun z => f (Fin.cons z (Fin.cons y row)))
    rw [show y - 1 + 1 = y by ring] at hupper
    linarith
  have hthird (row : Fin (n + 1) → ℤ) :
      extendedSum x y (fun z => f (Fin.cons z row)) -
          f (Fin.cons x row) =
        extendedSum (x + 1) y (fun z => f (Fin.cons z row)) := by
    rw [extendedSum_lower_step x y]
    ring
  have hbc :
      generalizedInterlacingSum (n + 1) (Fin.cons (y + 1) tail)
          (fun row => extendedSum (x + 1) (y + 1)
            (fun z => f (Fin.cons z row))) -
        generalizedInterlacingSum (n + 1) (Fin.cons (y + 1) tail)
          (fun row => extendedSum x (y + 1)
            (fun z => f (Fin.cons z row))) =
      -generalizedInterlacingSum (n + 1) (Fin.cons (y + 1) tail)
        (fun row => f (Fin.cons x row)) := by
    rw [← generalizedInterlacingSum_sub]
    simp_rw [hfirst]
    exact generalizedInterlacingSum_neg (n + 1)
      (Fin.cons (y + 1) tail) _
  have hright1 :
      generalizedInterlacingSum (n + 1) (Fin.cons (y + 1) tail)
          (fun row => extendedSum x y
            (fun z => f (Fin.cons z row))) -
        generalizedInterlacingSum (n + 1) (Fin.cons (y + 1) tail)
          (fun row => f (Fin.cons x row)) =
      generalizedInterlacingSum (n + 1) (Fin.cons (y + 1) tail)
        (fun row => extendedSum (x + 1) y
          (fun z => f (Fin.cons z row))) := by
    rw [← generalizedInterlacingSum_sub]
    apply generalizedInterlacingSum_congr
    exact hthird
  have hright2 :
      generalizedInterlacingSum n tail (fun row =>
          extendedSum x y (fun z =>
            f (Fin.cons z (Fin.cons y row)))) -
        generalizedInterlacingSum n tail
          (fun row => f (Fin.cons y (Fin.cons y row))) =
      generalizedInterlacingSum n tail (fun row =>
        extendedSum x (y - 1) (fun z =>
          f (Fin.cons z (Fin.cons y row)))) := by
    rw [← generalizedInterlacingSum_sub]
    apply generalizedInterlacingSum_congr
    exact hsecond
  linarith

lemma generalizedInterlacingSum_preserves_shiftAntisymmetry
    (n : ℕ) (f : (Fin (n + 2) → ℤ) → ℤ)
    (hanti : IsShiftAntisymmetric n f) :
    IsShiftAntisymmetric (n + 1)
      (generalizedInterlacingSum (n + 2) · f) := by
  intro x y tail
  rw [generalizedInterlacingSum_shiftAntisymValue,
    generalizedInterlacingSum_shiftAntisymValue]
  let q : (Fin (n + 1) → ℤ) → ℤ := fun row =>
    extendedSum (x + 1) y (fun z => f (Fin.cons z row))
  change
    generalizedInterlacingSum (n + 1) (Fin.cons (y + 1) tail) q +
        generalizedInterlacingSum n tail (fun row =>
          extendedSum x (y - 1) (fun z =>
            f (Fin.cons z (Fin.cons y row)))) =
      -(generalizedInterlacingSum (n + 1) (Fin.cons (x + 1) tail)
            (fun row =>
              extendedSum (y + 1) x (fun z => f (Fin.cons z row))) +
        generalizedInterlacingSum n tail (fun row =>
          extendedSum y (x - 1) (fun z =>
            f (Fin.cons z (Fin.cons x row)))))
  have hq (row : Fin (n + 1) → ℤ) :
      extendedSum (y + 1) x (fun z => f (Fin.cons z row)) = -q row := by
    simpa only [q, show y + 1 - 1 = y by ring] using
      extendedSum_reverse (y + 1) x
        (fun z => f (Fin.cons z row))
  simp_rw [hq, generalizedInterlacingSum_neg]
  have hdiff :=
    generalizedInterlacingSum_cons_difference n tail (y + 1) (x + 1) q
  rw [show x + 1 - 1 = x by ring] at hdiff
  have hpoint (row : Fin n → ℤ) :
      extendedSum (y + 1) x (fun w => q (Fin.cons w row)) +
          extendedSum x (y - 1) (fun z =>
            f (Fin.cons z (Fin.cons y row))) +
          extendedSum y (x - 1) (fun z =>
            f (Fin.cons z (Fin.cons x row))) = 0 := by
    dsimp only [q]
    exact extendedSum_square_shiftAntisym
      (fun z w => f (Fin.cons z (Fin.cons w row)))
      (fun z w => hanti z w row) x y
  have hsum :
      generalizedInterlacingSum n tail (fun row =>
        extendedSum (y + 1) x (fun w => q (Fin.cons w row)) +
          extendedSum x (y - 1) (fun z =>
            f (Fin.cons z (Fin.cons y row))) +
          extendedSum y (x - 1) (fun z =>
            f (Fin.cons z (Fin.cons x row)))) = 0 := by
    calc
      _ = generalizedInterlacingSum n tail (fun _ => 0) := by
            apply generalizedInterlacingSum_congr
            exact hpoint
      _ = 0 := generalizedInterlacingSum_zero_fun n tail
  simp only [generalizedInterlacingSum_add] at hsum
  have hcomm :
      generalizedInterlacingSum n tail (fun row =>
          extendedSum (y + 1) x (fun w => q (Fin.cons w row))) =
        extendedSum (y + 1) x (fun w =>
          generalizedInterlacingSum n tail
            (fun row => q (Fin.cons w row))) :=
    generalizedInterlacingSum_extendedSum_comm n tail (y + 1) x
      (fun w row => q (Fin.cons w row))
  linarith

lemma generalizedTriangleCount_isShiftAntisymmetric :
    ∀ n : ℕ, IsShiftAntisymmetric n (generalizedTriangleCount (n + 2))
  | 0 => by
      intro x y tail
      have htail : tail = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      subst tail
      simp only [shiftAntisymValue]
      change
        generalizedTriangleCount 2 (Fin.cons x (Fin.cons y Fin.elim0)) +
              generalizedTriangleCount 2
                (Fin.cons (x + 1) (Fin.cons (y + 1) Fin.elim0)) -
            generalizedTriangleCount 2
              (Fin.cons x (Fin.cons (y + 1) Fin.elim0)) =
          -(generalizedTriangleCount 2 (Fin.cons y (Fin.cons x Fin.elim0)) +
                generalizedTriangleCount 2
                  (Fin.cons (y + 1) (Fin.cons (x + 1) Fin.elim0)) -
              generalizedTriangleCount 2
                (Fin.cons y (Fin.cons (x + 1) Fin.elim0)))
      simp only [generalizedTriangleCount_two]
      change
        (y - x + 1) + ((y + 1) - (x + 1) + 1) -
            ((y + 1) - x + 1) =
          -((x - y + 1) + ((x + 1) - (y + 1) + 1) -
            ((x + 1) - y + 1))
      ring
  | n + 1 =>
      generalizedInterlacingSum_preserves_shiftAntisymmetry n
        (generalizedTriangleCount (n + 2))
        (generalizedTriangleCount_isShiftAntisymmetric n)

end Submission.Helpers
