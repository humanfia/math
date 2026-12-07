import Submission.DefectReduction
import Submission.ShiftBoundary

namespace Submission.Helpers

def secondShiftAntisymValue
    {n : ℕ} (f : (Fin (n + 3) → ℤ) → ℤ)
    (a x y : ℤ) (tail : Fin n → ℤ) : ℤ :=
  shiftAntisymValue (fun row => f (Fin.cons a row)) x y tail

def IsSecondShiftAntisymmetric
    (n : ℕ) (f : (Fin (n + 3) → ℤ) → ℤ) : Prop :=
  ∀ (a x y : ℤ) (tail : Fin n → ℤ),
    secondShiftAntisymValue f a x y tail =
      -secondShiftAntisymValue f a y x tail

lemma reverseNeg_three_cons
    (a x y : ℤ) :
    reverseNeg (Fin.cons a (Fin.cons x (Fin.cons y Fin.elim0))) =
      Fin.cons (-y) (Fin.cons (-x) (Fin.cons (-a) Fin.elim0)) := by
  funext i
  fin_cases i <;> rfl

lemma reverseNeg_two_cons
    (x y : ℤ) :
    reverseNeg (Fin.cons x (Fin.cons y Fin.elim0)) =
      Fin.cons (-y) (Fin.cons (-x) Fin.elim0) := by
  funext i
  fin_cases i <;> rfl

lemma reverseNeg_preserves_shiftAntisymmetry_two
    (f : (Fin 2 → ℤ) → ℤ)
    (hanti : IsShiftAntisymmetric 0 f) :
    IsShiftAntisymmetric 0 (fun row => f (reverseNeg row)) := by
  intro x y tail
  have htail : tail = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  subst tail
  have h := hanti (-y - 1) (-x - 1) Fin.elim0
  simp only [shiftAntisymValue] at h ⊢
  simp_rw [reverseNeg_two_cons]
  ring_nf at h ⊢
  exact h

lemma generalizedInterlacingSum_two_preserves_last_shiftAntisymmetry
    (f : (Fin 2 → ℤ) → ℤ)
    (hanti : IsShiftAntisymmetric 0 f) :
    IsSecondShiftAntisymmetric 0
      (generalizedInterlacingSum 2 · f) := by
  let rf : (Fin 2 → ℤ) → ℤ := fun row => f (reverseNeg row)
  have hrf : IsShiftAntisymmetric 0 rf :=
    reverseNeg_preserves_shiftAntisymmetry_two f hanti
  have hsum :
      IsShiftAntisymmetric 1
        (generalizedInterlacingSum 2 · rf) :=
    generalizedInterlacingSum_preserves_shiftAntisymmetry 0 rf hrf
  intro a x y tail
  have htail : tail = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  subst tail
  have h := hsum (-y - 1) (-x - 1) (Fin.cons (-a) Fin.elim0)
  simp only [secondShiftAntisymValue, shiftAntisymValue]
  have hrewrite (u v : ℤ) :
      generalizedInterlacingSum 2
          (Fin.cons a (Fin.cons u (Fin.cons v Fin.elim0))) f =
        generalizedInterlacingSum 2
          (Fin.cons (-v) (Fin.cons (-u) (Fin.cons (-a) Fin.elim0))) rf := by
    let bottom : Fin 3 → ℤ :=
      Fin.cons a (Fin.cons u (Fin.cons v Fin.elim0))
    calc
      generalizedInterlacingSum 2 bottom f =
          generalizedInterlacingSum 2 bottom
            (fun row => rf (reverseNeg row)) := by
              apply generalizedInterlacingSum_congr
              intro row
              simp only [rf, reverseNeg_reverseNeg]
      _ = generalizedInterlacingSum 2 (reverseNeg bottom) rf :=
        (generalizedInterlacingSum_reverseNeg 2 bottom rf).symm
      _ = generalizedInterlacingSum 2
          (Fin.cons (-v) (Fin.cons (-u) (Fin.cons (-a) Fin.elim0))) rf := by
            rw [show reverseNeg bottom =
                Fin.cons (-v) (Fin.cons (-u) (Fin.cons (-a) Fin.elim0)) by
              exact reverseNeg_three_cons a u v]
  rw [hrewrite x y, hrewrite (x + 1) (y + 1),
    hrewrite x (y + 1), hrewrite y x,
    hrewrite (y + 1) (x + 1), hrewrite y (x + 1)]
  simp only [shiftAntisymValue] at h
  ring_nf at h ⊢
  linarith

def intRow2 (x y : ℤ) : Fin 2 → ℤ :=
  Fin.cons x (Fin.cons y Fin.elim0)

def intRow3 (x y z : ℤ) : Fin 3 → ℤ :=
  Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))

def intRow4 (w x y z : ℤ) : Fin 4 → ℤ :=
  Fin.cons w (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0)))

lemma generalizedInterlacingSum_three_formula
    (f : (Fin 3 → ℤ) → ℤ) (a x y z : ℤ) :
    generalizedInterlacingSum 3 (intRow4 a x y z) f =
      generalizedInterlacingSum 2 (intRow3 a x y) (fun row =>
        extendedSum y z (fun w => f (Fin.snoc row w))) -
      generalizedInterlacingSum 1 (intRow2 a x) (fun row =>
        f (Fin.snoc (Fin.snoc row y) y)) := by
  rw [generalizedInterlacingSum_right_matching]
  have hinit :
      Fin.init (intRow4 a x y z) = intRow3 a x y := by
    funext i
    fin_cases i <;> rfl
  have hinit₂ :
      Fin.init (intRow3 a x y) = intRow2 a x := by
    funext i
    fin_cases i <;> rfl
  have hpenult :
      intRow4 a x y z (Fin.last 2).castSucc = y := rfl
  have hlast :
      intRow4 a x y z (Fin.last 3) = z := rfl
  rw [hinit, hinit₂, hpenult, hlast]

lemma extendedSum_preserves_first_shiftAntisymmetry
    (f : (Fin 3 → ℤ) → ℤ)
    (hanti : IsShiftAntisymmetric 1 f)
    (c d : ℤ) :
    IsShiftAntisymmetric 0 (fun row : Fin 2 → ℤ =>
      extendedSum c d (fun z => f (Fin.snoc row z))) := by
  intro x y tail
  have htail : tail = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  subst tail
  simp only [shiftAntisymValue]
  rw [← extendedSum_add, ← extendedSum_sub,
    ← extendedSum_add, ← extendedSum_sub, ← extendedSum_neg]
  apply congrArg (extendedSum c d)
  funext z
  have hsnoc :
      (Fin.snoc Fin.elim0 z : Fin 1 → ℤ) = Fin.cons z Fin.elim0 := by
    funext i
    fin_cases i
    rfl
  have h := hanti x y (Fin.cons z Fin.elim0)
  simp only [shiftAntisymValue] at h
  simpa only [fin_snoc_cons, hsnoc] using h

lemma generalizedInterlacingSum_two_snoc_formula
    (f : (Fin 3 → ℤ) → ℤ) (a x y r : ℤ) :
    generalizedInterlacingSum 2 (intRow3 a x y)
        (fun row => f (Fin.snoc row r)) =
      generalizedInterlacingSum 1 (intRow2 a x) (fun row =>
        extendedSum x y (fun q => f (Fin.snoc (Fin.snoc row q) r))) -
      f (intRow3 x x r) := by
  rw [generalizedInterlacingSum_right_matching]
  have hinit :
      Fin.init (intRow3 a x y) = intRow2 a x := by
    funext i
    fin_cases i <;> rfl
  have hinit₂ :
      Fin.init (intRow2 a x) = Fin.cons a Fin.elim0 := by
    funext i
    fin_cases i
    rfl
  have hpenult :
      intRow3 a x y (Fin.last 1).castSucc = x := rfl
  have hlast :
      intRow3 a x y (Fin.last 2) = y := rfl
  rw [hinit, hinit₂, hpenult, hlast,
    generalizedInterlacingSum_zero]
  have hrow :
      Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 x) x) r =
        intRow3 x x r := by
    funext i
    fin_cases i <;> rfl
  rw [hrow]

lemma generalizedInterlacingSum_three_middle_decomposition
    (f : (Fin 3 → ℤ) → ℤ) (a x y z : ℤ) :
    secondShiftAntisymValue
        (generalizedInterlacingSum 3 · f) a x y (Fin.cons z Fin.elim0) =
      secondShiftAntisymValue
          (generalizedInterlacingSum 2 ·
            (fun row : Fin 2 → ℤ =>
              extendedSum (y + 1) z (fun w => f (Fin.snoc row w))))
          a x y Fin.elim0 +
        generalizedInterlacingSum 1 (intRow2 a x) (fun row =>
          extendedSum x (y - 1) (fun q =>
            f (Fin.snoc (Fin.snoc row q) y))) -
        f (intRow3 x x y) -
        f (intRow3 (x + 1) (y + 1) (y + 1)) := by
  simp only [secondShiftAntisymValue, shiftAntisymValue]
  change
    generalizedInterlacingSum 3 (intRow4 a x y z) f +
          generalizedInterlacingSum 3 (intRow4 a (x + 1) (y + 1) z) f -
        generalizedInterlacingSum 3 (intRow4 a x (y + 1) z) f =
      _
  rw [generalizedInterlacingSum_three_formula,
    generalizedInterlacingSum_three_formula,
    generalizedInterlacingSum_three_formula]
  have hlower (row : Fin 2 → ℤ) :
      extendedSum y z (fun w => f (Fin.snoc row w)) =
        f (Fin.snoc row y) +
          extendedSum (y + 1) z (fun w => f (Fin.snoc row w)) :=
    extendedSum_lower_step y z _
  simp_rw [hlower, generalizedInterlacingSum_add]
  have hinner (row : Fin 1 → ℤ) :
      extendedSum x y (fun q => f (Fin.snoc (Fin.snoc row q) y)) -
          f (Fin.snoc (Fin.snoc row y) y) =
        extendedSum x (y - 1)
          (fun q => f (Fin.snoc (Fin.snoc row q) y)) := by
    have hupper := extendedSum_upper_step x (y - 1)
      (fun q => f (Fin.snoc (Fin.snoc row q) y))
    rw [show y - 1 + 1 = y by ring] at hupper
    linarith
  have htwo :
      generalizedInterlacingSum 2 (intRow3 a x y)
          (fun row => f (Fin.snoc row y)) -
        generalizedInterlacingSum 1 (intRow2 a x)
          (fun row => f (Fin.snoc (Fin.snoc row y) y)) =
        generalizedInterlacingSum 1 (intRow2 a x) (fun row =>
          extendedSum x (y - 1) (fun q =>
            f (Fin.snoc (Fin.snoc row q) y))) -
          f (intRow3 x x y) := by
    rw [generalizedInterlacingSum_two_snoc_formula]
    have hgis :
        generalizedInterlacingSum 1 (intRow2 a x) (fun row =>
              extendedSum x y (fun q =>
                f (Fin.snoc (Fin.snoc row q) y))) -
            generalizedInterlacingSum 1 (intRow2 a x)
              (fun row => f (Fin.snoc (Fin.snoc row y) y)) =
          generalizedInterlacingSum 1 (intRow2 a x) (fun row =>
            extendedSum x (y - 1) (fun q =>
              f (Fin.snoc (Fin.snoc row q) y))) := by
      rw [← generalizedInterlacingSum_sub]
      apply generalizedInterlacingSum_congr
      exact hinner
    linarith
  have hone :
      generalizedInterlacingSum 1 (intRow2 a (x + 1))
          (fun row => f (Fin.snoc (Fin.snoc row (y + 1)) (y + 1))) =
        generalizedInterlacingSum 1 (intRow2 a x)
            (fun row => f (Fin.snoc (Fin.snoc row (y + 1)) (y + 1))) +
          f (intRow3 (x + 1) (y + 1) (y + 1)) := by
    have h := generalizedInterlacingSum_snoc_step 0
      (Fin.cons a Fin.elim0) x
      (fun row => f (Fin.snoc (Fin.snoc row (y + 1)) (y + 1)))
    have hbottom (u : ℤ) :
        Fin.snoc (Fin.cons a Fin.elim0) u = intRow2 a u := by
      funext i
      fin_cases i <;> rfl
    have hrow :
        Fin.snoc
            (Fin.snoc (Fin.snoc Fin.elim0 (x + 1)) (y + 1)) (y + 1) =
          intRow3 (x + 1) (y + 1) (y + 1) := by
      funext i
      fin_cases i <;> rfl
    rw [hbottom, hbottom, generalizedInterlacingSum_zero, hrow] at h
    exact h
  simp only [intRow3] at htwo hone ⊢
  linear_combination htwo - hone

lemma first_shift_rectangle_boundary
    (f : (Fin 3 → ℤ) → ℤ)
    (hfirst : IsShiftAntisymmetric 1 f) (x y : ℤ) :
    extendedSum (x + 1) y (fun r =>
        extendedSum x (y - 1) (fun q => f (intRow3 r q y))) =
      f (intRow3 y x y) - f (intRow3 y y y) -
        f (intRow3 x x y) + f (intRow3 x y y) := by
  have hanti (r q : ℤ) :
      f (intRow3 r q y) + f (intRow3 (r + 1) (q + 1) y) -
            f (intRow3 r (q + 1) y) =
        -(f (intRow3 q r y) + f (intRow3 (q + 1) (r + 1) y) -
            f (intRow3 q (r + 1) y)) := by
    have h := hfirst r q (Fin.cons y Fin.elim0)
    simpa only [shiftAntisymValue, intRow3] using h
  let square :=
    extendedSum (x + 1) y (fun r =>
      extendedSum (x + 1) y (fun q => f (intRow3 r q y)))
  let edge : ℤ → ℤ := fun r =>
    f (intRow3 r x y) - f (intRow3 r y y)
  have hsquare := extendedSum_square_shiftAntisym
    (fun r q => f (intRow3 r q y)) hanti x y
  have hreverse :
      extendedSum (y + 1) x (fun q =>
          extendedSum (x + 1) y (fun r => f (intRow3 r q y))) =
        -square := by
    calc
      _ = -extendedSum (x + 1) y (fun q =>
            extendedSum (x + 1) y
              (fun r => f (intRow3 r q y))) := by
              simpa only [show y + 1 - 1 = y by ring] using
                extendedSum_reverse (y + 1) x (fun q =>
                  extendedSum (x + 1) y
                    (fun r => f (intRow3 r q y)))
      _ = -square := by
            dsimp only [square]
            rw [extendedSum_comm]
  have hlast :
      extendedSum y (x - 1) (fun r => f (intRow3 r x y)) =
        -extendedSum x (y - 1) (fun r => f (intRow3 r x y)) := by
    simpa only [show x - 1 + 1 = x by ring,
      show y - 1 = y - 1 by rfl] using
        extendedSum_reverse y (x - 1)
          (fun r => f (intRow3 r x y))
  rw [hreverse, hlast] at hsquare
  have hedge :
      extendedSum x (y - 1) (fun r => f (intRow3 r y y)) -
          extendedSum x (y - 1) (fun r => f (intRow3 r x y)) =
        -extendedSum x (y - 1) edge := by
    rw [← extendedSum_sub, ← extendedSum_neg]
    apply congrArg (extendedSum x (y - 1))
    funext r
    dsimp only [edge]
    ring
  have hsquare_edge :
      -square - extendedSum x (y - 1) edge = 0 := by
    linarith [hsquare, hedge]
  have hrectangle :
      extendedSum (x + 1) y (fun r =>
          extendedSum x (y - 1) (fun q => f (intRow3 r q y))) -
          square =
        extendedSum (x + 1) y edge := by
    dsimp only [square]
    rw [← extendedSum_sub]
    apply congrArg (extendedSum (x + 1) y)
    funext r
    rw [extendedSum_remove_ends]
  have hends := extendedSum_remove_ends x y edge
  dsimp only [edge] at hends ⊢
  linear_combination hrectangle - hsquare_edge - hends

lemma generalizedInterlacingSum_two_last_shift_formula
    (p : (Fin 2 → ℤ) → ℤ) (a x y : ℤ) :
    secondShiftAntisymValue
        (generalizedInterlacingSum 2 · p) a x y Fin.elim0 =
      generalizedInterlacingSum 1 (intRow2 a x) (fun row =>
        extendedSum (x + 1) y (fun q => p (Fin.snoc row q))) +
      extendedSum (x + 2) (y + 1)
        (fun q => p (intRow2 (x + 1) q)) := by
  simp only [secondShiftAntisymValue, shiftAntisymValue]
  change
    generalizedInterlacingSum 2 (intRow3 a x y) p +
          generalizedInterlacingSum 2 (intRow3 a (x + 1) (y + 1)) p -
        generalizedInterlacingSum 2 (intRow3 a x (y + 1)) p =
      _
  rw [generalizedInterlacingSum_two_formula,
    generalizedInterlacingSum_two_formula,
    generalizedInterlacingSum_two_formula,
    generalizedInterlacingSum_one_formula]
  norm_num [intRow2, intRow3]
  have hindex (u v : ℤ) :
      (Fin.cons a (Fin.cons u (Fin.cons v Fin.elim0)) :
        Fin 3 → ℤ) 2 = v := rfl
  simp_rw [hindex]
  have hsnoc (r q : ℤ) :
      Fin.snoc (fun _ : Fin 1 => r) q =
        (Fin.cons r (fun _ : Fin 1 => q) : Fin 2 → ℤ) := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hsnoc]
  have hcons (r q : ℤ) :
      (Fin.cons r (Fin.cons q Fin.elim0) : Fin 2 → ℤ) =
        Fin.cons r (fun _ : Fin 1 => q) := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hcons]
  let P : ℤ → ℤ → ℤ := fun r q =>
    p (Fin.cons r (fun _ : Fin 1 => q))
  change
    (extendedSum a x (fun r => extendedSum x y (P r)) - P x x) +
          (extendedSum a (x + 1) (fun r =>
              extendedSum (x + 1) (y + 1) (P r)) -
            P (x + 1) (x + 1)) -
        (extendedSum a x (fun r => extendedSum x (y + 1) (P r)) -
          P x x) =
      extendedSum a x (fun r => extendedSum (x + 1) y (P r)) +
        extendedSum (x + 2) (y + 1) (P (x + 1))
  have hupper (r : ℤ) :
      extendedSum x y (P r) - extendedSum x (y + 1) (P r) =
        -P r (y + 1) := by
    rw [extendedSum_upper_step]
    ring
  have hlower (r : ℤ) :
      extendedSum (x + 1) (y + 1) (P r) =
        P r (x + 1) + extendedSum (x + 2) (y + 1) (P r) := by
    simpa only [show x + 1 + 1 = x + 2 by omega] using
      extendedSum_lower_step (x + 1) (y + 1) (P r)
  have houter :
      extendedSum a x (fun r => extendedSum x y (P r)) -
          extendedSum a x (fun r => extendedSum x (y + 1) (P r)) =
        -extendedSum a x (fun r => P r (y + 1)) := by
    rw [← extendedSum_sub]
    simp_rw [hupper]
    exact extendedSum_neg a x (fun r => P r (y + 1))
  have hsplit :
      extendedSum a (x + 1) (fun r =>
          extendedSum (x + 1) (y + 1) (P r)) =
        extendedSum a (x + 1) (fun r => P r (x + 1)) +
          extendedSum a (x + 1) (fun r =>
            extendedSum (x + 2) (y + 1) (P r)) := by
    rw [← extendedSum_add]
    apply congrArg (extendedSum a (x + 1))
    funext r
    exact hlower r
  have hinner (r : ℤ) :
      extendedSum (x + 1) y (P r) -
          extendedSum (x + 2) (y + 1) (P r) =
        P r (x + 1) - P r (y + 1) := by
    have hlo := extendedSum_lower_step (x + 1) y (P r)
    have hup := extendedSum_upper_step (x + 2) y (P r)
    rw [show x + 1 + 1 = x + 2 by ring] at hlo
    linarith
  have hmain :
      extendedSum a x (fun r => extendedSum (x + 1) y (P r)) =
        extendedSum a x (fun r =>
            extendedSum (x + 2) (y + 1) (P r)) +
          extendedSum a x (fun r => P r (x + 1)) -
          extendedSum a x (fun r => P r (y + 1)) := by
    have h :
        extendedSum a x (fun r => extendedSum (x + 1) y (P r)) -
            extendedSum a x (fun r =>
              extendedSum (x + 2) (y + 1) (P r)) =
          extendedSum a x (fun r =>
            P r (x + 1) - P r (y + 1)) := by
      rw [← extendedSum_sub]
      apply congrArg (extendedSum a x)
      funext r
      exact hinner r
    rw [extendedSum_sub] at h
    linarith
  have hstepP :
      extendedSum a (x + 1) (fun r => P r (x + 1)) =
        extendedSum a x (fun r => P r (x + 1)) +
          P (x + 1) (x + 1) :=
    extendedSum_upper_step a x _
  have hstepR :
      extendedSum a (x + 1) (fun r =>
          extendedSum (x + 2) (y + 1) (P r)) =
        extendedSum a x (fun r =>
            extendedSum (x + 2) (y + 1) (P r)) +
          extendedSum (x + 2) (y + 1) (P (x + 1)) :=
    extendedSum_upper_step a x _
  linear_combination houter + hsplit - hmain + hstepP + hstepR

lemma middle_shift_rectangle_boundary
    (f : (Fin 3 → ℤ) → ℤ)
    (hmiddle : IsSecondShiftAntisymmetric 0 f) (x y : ℤ) :
    extendedSum (y + 2) (x + 1) (fun q =>
        extendedSum (x + 1) y (fun w =>
          f (intRow3 (y + 1) q w))) =
      -extendedSum x (y - 1) (fun q =>
          f (intRow3 (y + 1) q y) -
            f (intRow3 (y + 1) q x)) -
        extendedSum (x + 1) y (fun w =>
          f (intRow3 (y + 1) (y + 1) w) -
            f (intRow3 (y + 1) (x + 1) w)) := by
  let g : ℤ → ℤ → ℤ := fun q w =>
    f (intRow3 (y + 1) q w)
  have hanti (q w : ℤ) :
      g q w + g (q + 1) (w + 1) - g q (w + 1) =
        -(g w q + g (w + 1) (q + 1) - g w (q + 1)) := by
    have h := hmiddle (y + 1) q w Fin.elim0
    simpa only [secondShiftAntisymValue, shiftAntisymValue, g, intRow3]
      using h
  have hsquare := extendedSum_square_shiftAntisym g hanti x y
  have hreverse :
      extendedSum (y + 1) x (fun w =>
          extendedSum (x + 1) y (fun q => g q w)) =
        -extendedSum (x + 1) y (fun w =>
          extendedSum (x + 1) y (fun q => g q w)) := by
    simpa only [show y + 1 - 1 = y by ring] using
      extendedSum_reverse (y + 1) x (fun w =>
        extendedSum (x + 1) y (fun q => g q w))
  have hright :
      extendedSum y (x - 1) (fun q => g q x) =
        -extendedSum x (y - 1) (fun q => g q x) := by
    simpa only [show x - 1 + 1 = x by ring,
      show y - 1 = y - 1 by rfl] using
      extendedSum_reverse y (x - 1) (fun q => g q x)
  rw [hreverse, hright] at hsquare
  have hcomm :
      extendedSum (x + 1) y (fun w =>
          extendedSum (x + 1) y (fun q => g q w)) =
        extendedSum (x + 1) y (fun q =>
          extendedSum (x + 1) y (fun w => g q w)) :=
    (extendedSum_comm (x + 1) y (x + 1) y g).symm
  have hcore :
      -extendedSum (x + 1) y (fun q =>
          extendedSum (x + 1) y (fun w => g q w)) =
        -extendedSum x (y - 1) (fun q => g q y - g q x) := by
    rw [hcomm] at hsquare
    rw [extendedSum_sub]
    linarith
  let G : ℤ → ℤ := fun q =>
    extendedSum (x + 1) y (fun w => g q w)
  have hshift :
      extendedSum (x + 2) (y + 1) G =
        extendedSum (x + 1) y G - G (x + 1) + G (y + 1) := by
    have hlower := extendedSum_lower_step (x + 1) (y + 1) G
    have hupper := extendedSum_upper_step (x + 1) y G
    rw [show x + 1 + 1 = x + 2 by ring] at hlower
    linarith
  have houter :
      extendedSum (y + 2) (x + 1) G =
        -extendedSum (x + 2) (y + 1) G := by
    simpa only [show y + 2 - 1 = y + 1 by ring,
      show x + 1 + 1 = x + 2 by ring] using
      extendedSum_reverse (y + 2) (x + 1) G
  dsimp only [G] at hshift houter ⊢
  dsimp only [g] at hcore hshift houter ⊢
  simp only [extendedSum_sub] at hcore ⊢
  linear_combination houter - hshift + hcore

set_option maxHeartbeats 1000000 in
lemma generalizedInterlacingSum_three_preserves_middle_shiftAntisymmetry
    (f : (Fin 3 → ℤ) → ℤ)
    (hfirst : IsShiftAntisymmetric 1 f)
    (hmiddle : IsSecondShiftAntisymmetric 0 f) :
    IsSecondShiftAntisymmetric 1
      (generalizedInterlacingSum 3 · f) := by
  intro a x y tail
  let z := tail 0
  have htail : tail = Fin.cons z Fin.elim0 := by
    funext i
    fin_cases i
    rfl
  rw [htail]
  rw [generalizedInterlacingSum_three_middle_decomposition,
    generalizedInterlacingSum_three_middle_decomposition]
  let pY : (Fin 2 → ℤ) → ℤ := fun row =>
    extendedSum (y + 1) z (fun w => f (Fin.snoc row w))
  have hpY : IsShiftAntisymmetric 0 pY :=
    extendedSum_preserves_first_shiftAntisymmetry f hfirst (y + 1) z
  have hmainY :=
    generalizedInterlacingSum_two_preserves_last_shiftAntisymmetry pY hpY
      a x y Fin.elim0
  dsimp only [pY] at hmainY
  let pX : (Fin 2 → ℤ) → ℤ := fun row =>
    extendedSum (x + 1) z (fun w => f (Fin.snoc row w))
  let pD : (Fin 2 → ℤ) → ℤ := fun row =>
    extendedSum (x + 1) y (fun w => f (Fin.snoc row w))
  have hpconcat (row : Fin 2 → ℤ) :
      pX row = pD row + pY row := by
    dsimp only [pX, pD, pY]
    exact extendedSum_concat (x + 1) y z
      (fun w => f (Fin.snoc row w))
  have hmainDiff :
      secondShiftAntisymValue
          (generalizedInterlacingSum 2 · pX) a y x Fin.elim0 =
        secondShiftAntisymValue
            (generalizedInterlacingSum 2 · pD) a y x Fin.elim0 +
          secondShiftAntisymValue
            (generalizedInterlacingSum 2 · pY) a y x Fin.elim0 := by
    rw [show pX = fun row => pD row + pY row by
      funext row
      exact hpconcat row]
    simp only [secondShiftAntisymValue, shiftAntisymValue]
    simp only [generalizedInterlacingSum_add]
    ring
  dsimp only [pX] at hmainDiff
  rw [hmainDiff,
    generalizedInterlacingSum_two_last_shift_formula pD a y x]
  dsimp only [pD]
  dsimp only [pY]
  rw [hmainY]
  ring_nf
  let A : (Fin 1 → ℤ) → ℤ := fun row =>
    extendedSum x (y - 1) (fun q =>
      f (Fin.snoc (Fin.snoc row q) y))
  let B : (Fin 1 → ℤ) → ℤ := fun row =>
    extendedSum y (x - 1) (fun q =>
      f (Fin.snoc (Fin.snoc row q) x))
  let C : (Fin 1 → ℤ) → ℤ := fun row =>
    extendedSum (y + 1) x (fun q =>
      extendedSum (x + 1) y (fun w =>
        f (Fin.snoc (Fin.snoc row q) w)))
  have hpoint (row : Fin 1 → ℤ) : C row + A row + B row = 0 := by
    have hanti (q w : ℤ) :
        f (Fin.snoc (Fin.snoc row q) w) +
              f (Fin.snoc (Fin.snoc row (q + 1)) (w + 1)) -
            f (Fin.snoc (Fin.snoc row q) (w + 1)) =
          -(f (Fin.snoc (Fin.snoc row w) q) +
                f (Fin.snoc (Fin.snoc row (w + 1)) (q + 1)) -
              f (Fin.snoc (Fin.snoc row w) (q + 1))) := by
      have hrow : row = Fin.cons (row 0) Fin.elim0 := by
        funext i
        fin_cases i
        rfl
      rw [hrow]
      have h := hmiddle (row 0) q w Fin.elim0
      simp only [secondShiftAntisymValue, shiftAntisymValue] at h
      have hs (u v : ℤ) :
          Fin.snoc (Fin.snoc Fin.elim0 u) v = intRow2 u v := by
        funext i
        fin_cases i <;> rfl
      simpa only [fin_snoc_cons, hs, intRow2] using h
    have hsquare := extendedSum_square_shiftAntisym
      (fun q w => f (Fin.snoc (Fin.snoc row q) w)) hanti y x
    dsimp only [A, B, C]
    rw [extendedSum_comm] at hsquare
    linarith [hsquare]
  have hsum :
      generalizedInterlacingSum 1 (intRow2 a y)
          (fun row => C row + A row + B row) = 0 := by
    calc
      _ = generalizedInterlacingSum 1 (intRow2 a y)
          (fun _ => 0) := by
            apply generalizedInterlacingSum_congr
            exact hpoint
      _ = 0 := generalizedInterlacingSum_zero_fun 1 (intRow2 a y)
  simp only [generalizedInterlacingSum_add] at hsum
  have hAdiff :
      generalizedInterlacingSum 1 (intRow2 a x) A -
          generalizedInterlacingSum 1 (intRow2 a y) A =
        -extendedSum (x + 1) y (fun r =>
          extendedSum x (y - 1) (fun q => f (intRow3 r q y))) := by
    rw [generalizedInterlacingSum_one_formula,
      generalizedInterlacingSum_one_formula]
    have hlast (u : ℤ) :
        intRow2 a u 1 = u := rfl
    rw [hlast, hlast]
    simp only [intRow2, Fin.cons_zero]
    have hrow (r q : ℤ) :
        Fin.snoc (Fin.snoc (fun _ : Fin 1 => r) q) y =
          intRow3 r q y := by
      funext i
      fin_cases i <;> rfl
    simp_rw [A, hrow]
    rw [extendedSum_concat a x y]
    ring
  dsimp only [A, B, C] at hsum
  dsimp only [A] at hAdiff ⊢
  have hrectFirst := first_shift_rectangle_boundary f hfirst x y
  have hrectMiddle := middle_shift_rectangle_boundary f hmiddle x y
  have hfirstBoundary : RankThreeFirstShift f := by
    intro u v w
    have h := hfirst u v (Fin.cons w Fin.elim0)
    simpa only [shiftAntisymValue, rankThreeRow] using h
  have hmiddleBoundary : RankThreeMiddleShift f := by
    intro u v w
    have h := hmiddle u v w Fin.elim0
    simpa only [secondShiftAntisymValue, shiftAntisymValue, rankThreeRow]
      using h
  have hboundary :=
    rankThreeShiftBoundary f hfirstBoundary hmiddleBoundary x y
  have hsnoc (u q w : ℤ) :
      Fin.snoc (intRow2 u q) w = intRow3 u q w := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hsnoc]
  simp only [intRow3] at hAdiff ⊢
  simp only [intRow3] at hrectFirst hrectMiddle
  simp only [rankThreeRow] at hboundary
  ring_nf at hsum hAdiff hrectFirst hrectMiddle hboundary ⊢
  linear_combination hsum + hAdiff - hrectFirst + hrectMiddle + hboundary

end Submission.Helpers
