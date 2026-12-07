-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ProductShape.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorShape

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ProductPhase

open DiskValue Vectors

/-- Signed product comparison using a shared table of common faces for the
three pairs. The middle matching determines the support on output colors. -/
def cachedCompare (n b f g : ℕ) (O U V : ColorShape) (terms : List (ℕ × ℤ)) : Bool :=
  let w := O.count
  let cols := @O.column n
  let input := (ColorShape.weights cols U.faces).add (ColorShape.weights cols V.faces)
  let out := ColorShape.weights cols O.faces
  let p := (input.total-out.total)/2
  let support := fitsMask w cols b
  let phase := ((ColorShape.negative cols f U.faces ^^^ ColorShape.negative cols g V.faces) ^^^
    input.black.2) ^^^ out.black.2
  let expected := branch w support (signed w phase ((2:ℤ)^p)) (const w (0:ℤ))
  decide (input.total = out.total + 2*p) &&
    ((support &&& (input.black.1 ^^^ out.black.1)) == 0) &&
    agrees (ColorShape.polynomial w cols O.faces terms) expected

theorem cachedCompare_eq {n a b c : ℕ} {O U V : ColorShape} (o : O.Correct n a c)
    (u : U.Correct n a b) (v : V.Correct n b c) (f g : ℕ) (terms : List (ℕ × ℤ)) :
    cachedCompare n b f g O U V terms =
      compare O.count (@O.column n) a b c f g terms := by
  unfold cachedCompare compare
  simp only [ColorShape.weights_eq o,ColorShape.weights_eq u,ColorShape.weights_eq v,
    ColorShape.negative_eq u,ColorShape.negative_eq v,ColorShape.polynomial_eq o]

/-- The three compact records certify exactly the check used to interpret
one occupied product slot. -/
theorem of_cachedCompare {n a b c f g : ℕ} {ts : List (ℕ × ℤ)} {O U V : ColorShape}
    (o : O.Correct n a c) (u : U.Correct n a b) (v : V.Correct n b c) (small : O.count ≤ 8)
    (ok : cachedCompare n b f g O U V ts = true) : vertical n a b c f g ts = true := by
  rw [cachedCompare_eq o u v,ColorShape.column_eq o,o.size] at ok
  simp only [vertical,show (Cover.geometry n a c).roots.size ≤ 8 from o.size ▸ small,
    ite_true,o.cover,Bool.true_and]
  exact ok

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ProductPhase
