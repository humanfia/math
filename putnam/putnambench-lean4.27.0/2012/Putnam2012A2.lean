import Mathlib

open Matrix

/--
Let $*$ be a commutative and associative binary operation on a set $S$. Assume that for every $x$ and $y$ in $S$, there exists $z$ in $S$ such that $x*z=y$. (This $z$ may depend on $x$ and $y$.) Show that if $a,b,c$ are in $S$ and $a*c=b*c$, then $a=b$.
-/
theorem putnam_2012_a2
(S : Type*) [CommSemigroup S]
(a b c : S)
(hS : ∀ x y : S, ∃ z : S, x * z = y)
(habc : a * c = b * c)
: a = b :=
by
  obtain ⟨e, hae⟩ := hS a a
  obtain ⟨d, hd⟩ := hS a e
  have he_idem : e * e = e := by
    calc
      e * e = (a * d) * e := by rw [hd]
      _ = (a * e) * d := by ac_rfl
      _ = a * d := by rw [hae]
      _ = e := hd
  have he_left (x : S) : e * x = x := by
    obtain ⟨y, hy⟩ := hS e x
    calc
      e * x = e * (e * y) := by rw [hy]
      _ = (e * e) * y := by ac_rfl
      _ = e * y := by rw [he_idem]
      _ = x := hy
  have he_right (x : S) : x * e = x := by
    simpa [mul_comm] using he_left x
  obtain ⟨r, hr⟩ := hS c e
  calc
    a = a * e := (he_right a).symm
    _ = a * (c * r) := by rw [hr]
    _ = (a * c) * r := by ac_rfl
    _ = (b * c) * r := by rw [habc]
    _ = b * (c * r) := by ac_rfl
    _ = b * e := by rw [hr]
    _ = b := he_right b
