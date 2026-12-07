import Submission.ShiftAntisymmetry

namespace Submission.Helpers

def rankThreeRow (x y z : ℤ) : Fin 3 → ℤ :=
  Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))

def RankThreeFirstShift
    (f : (Fin 3 → ℤ) → ℤ) : Prop :=
  ∀ x y z,
    f (rankThreeRow x y z) +
          f (rankThreeRow (x + 1) (y + 1) z) -
        f (rankThreeRow x (y + 1) z) =
      -(f (rankThreeRow y x z) +
            f (rankThreeRow (y + 1) (x + 1) z) -
          f (rankThreeRow y (x + 1) z))

def RankThreeMiddleShift
    (f : (Fin 3 → ℤ) → ℤ) : Prop :=
  ∀ a x y,
    f (rankThreeRow a x y) +
          f (rankThreeRow a (x + 1) (y + 1)) -
        f (rankThreeRow a x (y + 1)) =
      -(f (rankThreeRow a y x) +
            f (rankThreeRow a (y + 1) (x + 1)) -
          f (rankThreeRow a y (x + 1)))

lemma rankThreeShiftBoundary
    (f : (Fin 3 → ℤ) → ℤ)
    (hfirst : RankThreeFirstShift f)
    (hmiddle : RankThreeMiddleShift f)
    (x y : ℤ) :
    -f (rankThreeRow (x + 1) (y + 1) (y + 1)) -
          extendedSum x (y - 1) (fun q =>
            f (rankThreeRow (y + 1) q y) -
              f (rankThreeRow (y + 1) q x)) -
        extendedSum (x + 1) y (fun w =>
          f (rankThreeRow (y + 1) (y + 1) w) -
            f (rankThreeRow (y + 1) (x + 1) w)) -
      f (rankThreeRow y y x) -
      f (rankThreeRow (y + 1) (x + 1) (x + 1)) -
      f (rankThreeRow y x y) +
      f (rankThreeRow y y y) -
      f (rankThreeRow x y y) = 0 := by
  let F : ℤ → ℤ → ℤ → ℤ := fun a b c =>
    f (rankThreeRow a b c)
  change
    -F (x + 1) (y + 1) (y + 1) -
          extendedSum x (y - 1) (fun q =>
            F (y + 1) q y - F (y + 1) q x) -
        extendedSum (x + 1) y (fun w =>
          F (y + 1) (y + 1) w - F (y + 1) (x + 1) w) -
      F y y x - F (y + 1) (x + 1) (x + 1) -
      F y x y + F y y y - F x y y = 0
  have hf (a b c : ℤ) :
      F a b c + F (a + 1) (b + 1) c - F a (b + 1) c =
        -(F b a c + F (b + 1) (a + 1) c - F b (a + 1) c) := by
    exact hfirst a b c
  have hm (a b c : ℤ) :
      F a b c + F a (b + 1) (c + 1) - F a b (c + 1) =
        -(F a c b + F a (c + 1) (b + 1) - F a c (b + 1)) := by
    exact hmiddle a b c
  have hdiagFirst (a z : ℤ) :
      F a a z + F (a + 1) (a + 1) z - F a (a + 1) z = 0 := by
    have h := hf a a z
    linarith
  have hdiagMiddle (a b : ℤ) :
      F a b b + F a (b + 1) (b + 1) - F a b (b + 1) = 0 := by
    have h := hm a b b
    linarith
  have hdiagonal :
      ∀ a : ℤ,
        F (a + 1) (a + 1) (a + 1) = -F a a a := by
    intro a
    have h₁ := hdiagMiddle a a
    have h₂ := hdiagFirst a (a + 1)
    linarith
  have hshift (g : ℤ → ℤ) :
      extendedSum x (y - 1) (fun q => g (q + 1)) =
        extendedSum (x + 1) y g := by
    simpa only [show y - 1 + 1 = y by ring] using
      (extendedSum_shift x (y - 1) 1 g).symm
  have hsumY :
      extendedSum x (y - 1) (fun q => F (y + 1) q y) =
        -F (y + 1) y x + F (y + 1) y y +
          F (y + 1) x (y + 1) - F (y + 1) y (y + 1) -
          extendedSum (x + 1) y (fun w => F (y + 1) (y + 1) w) := by
    have hpoint (q : ℤ) :
        F (y + 1) q y =
          -F (y + 1) y q - F (y + 1) (y + 1) (q + 1) +
            F (y + 1) y (q + 1) -
            F (y + 1) (q + 1) (y + 1) +
            F (y + 1) q (y + 1) := by
      have h := hm (y + 1) q y
      linarith
    rw [show (fun q => F (y + 1) q y) = fun q =>
        -F (y + 1) y q - F (y + 1) (y + 1) (q + 1) +
          F (y + 1) y (q + 1) -
          F (y + 1) (q + 1) (y + 1) +
          F (y + 1) q (y + 1) by
      funext q
      exact hpoint q]
    simp only [extendedSum_add, extendedSum_sub, extendedSum_neg]
    rw [hshift (F (y + 1) (y + 1)), hshift (F (y + 1) y)]
    have hshiftRight :=
      hshift (fun q => F (y + 1) q (y + 1))
    rw [hshiftRight]
    have h₁ := extendedSum_remove_ends x y (fun q => F (y + 1) y q)
    have h₂ := extendedSum_remove_ends x y (fun q => F (y + 1) q (y + 1))
    linarith
  have hsumX :
      extendedSum x (y - 1) (fun q => F (y + 1) q x) =
        -F (y + 1) x x + F (y + 1) x y -
          extendedSum (x + 1) y (fun w => F (y + 1) (x + 1) w) +
          F (y + 1) x (x + 1) - F (y + 1) y (x + 1) := by
    have hpoint (q : ℤ) :
        F (y + 1) q x =
          -F (y + 1) x q - F (y + 1) (x + 1) (q + 1) +
            F (y + 1) x (q + 1) -
            F (y + 1) (q + 1) (x + 1) +
            F (y + 1) q (x + 1) := by
      have h := hm (y + 1) q x
      linarith
    rw [show (fun q => F (y + 1) q x) = fun q =>
        -F (y + 1) x q - F (y + 1) (x + 1) (q + 1) +
          F (y + 1) x (q + 1) -
          F (y + 1) (q + 1) (x + 1) +
          F (y + 1) q (x + 1) by
      funext q
      exact hpoint q]
    simp only [extendedSum_add, extendedSum_sub, extendedSum_neg]
    rw [hshift (F (y + 1) (x + 1)), hshift (F (y + 1) x)]
    have hshiftRight :=
      hshift (fun q => F (y + 1) q (x + 1))
    rw [hshiftRight]
    have h₁ := extendedSum_remove_ends x y (fun q => F (y + 1) x q)
    have h₂ := extendedSum_remove_ends x y (fun q => F (y + 1) q (x + 1))
    linarith
  have hboundary :
      extendedSum x (y - 1) (fun q =>
            F (y + 1) q y - F (y + 1) q x) +
          extendedSum (x + 1) y (fun w =>
            F (y + 1) (y + 1) w - F (y + 1) (x + 1) w) =
        -F (y + 1) y x + F (y + 1) y y +
          F (y + 1) x (y + 1) - F (y + 1) y (y + 1) +
          F (y + 1) x x - F (y + 1) x y -
          F (y + 1) x (x + 1) + F (y + 1) y (x + 1) := by
    rw [extendedSum_sub, extendedSum_sub, hsumY, hsumX]
    ring
  have hmiddleBoundary := hm (y + 1) x y
  have hsymShift :
      F (x + 1) (y + 1) (y + 1) +
          F (y + 1) (x + 1) (y + 1) +
          F (y + 1) (y + 1) (x + 1) =
        -(F x y y + F y x y + F y y x) := by
    have h₁ := hdiagMiddle x y
    have h₂ := hm y x y
    have h₃ := hf x y (y + 1)
    have h₄ := hdiagFirst y (x + 1)
    linarith
  have hxdiag := hdiagMiddle (y + 1) x
  have hydiag := hdiagMiddle (y + 1) y
  have hallDiag := hdiagonal y
  linarith [hboundary, hmiddleBoundary, hxdiag, hydiag, hallDiag, hsymShift]

end Submission.Helpers
