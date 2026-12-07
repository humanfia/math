import Submission.Tower.IsEverywhereUnramifiedExtras
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Descending unramifiedness from a quadratic base change

Suppose `D/L` is Galois cubic and `E/L` is Galois quadratic, and both embed
in a common number field `R`.  If `R/E` is everywhere unramified, then
`D/L` is everywhere unramified.  At finite places the ramification index of
`D/L` divides both three and the quadratic ramification index.  At infinite
places a ramified real place would force the odd-degree Galois group to have
even cardinality.
-/

namespace Submission.Tower.Cohomology

open NumberField

set_option linter.style.haveILetI false

/-- Unramifiedness descends from a quadratic base change to a Galois cubic
subextension of the common overfield. -/
theorem cubic_unramified_of_quadratic_baseChange
    (L E D R : Type)
    [Field L] [NumberField L]
    [Field E] [NumberField E]
    [Field D] [NumberField D]
    [Field R] [NumberField R]
    [Algebra L E] [Algebra L D] [Algebra L R]
    [Algebra E R] [Algebra D R]
    [IsScalarTower L E R] [IsScalarTower L D R]
    [FiniteDimensional L E] [FiniteDimensional L D]
    [IsGalois L E] [IsGalois L D]
    (hEdegree : Module.finrank L E = 2)
    (hDdegree : Module.finrank L D = 3)
    (hRE : IsEverywhereUnramified E R) :
    IsEverywhereUnramified L D := by
  refine IsEverywhereUnramified.of_local L D ?_ ?_
  · intro p P hp hp0 hP
    letI : p.IsPrime := hp
    let P' : p.primesOver (𝓞 D) := ⟨P, hP⟩
    letI : P.IsPrime := Ideal.primesOver.isPrime p P'
    letI : P.LiesOver p := Ideal.primesOver.liesOver p P'
    obtain ⟨Q'⟩ := Ideal.nonempty_primesOver (R := 𝓞 D) (S := 𝓞 R) P
    let Q : Ideal (𝓞 R) := Q'
    letI : Q.IsPrime := Ideal.primesOver.isPrime P Q'
    letI : Q.LiesOver P := Ideal.primesOver.liesOver P Q'
    letI : Q.LiesOver p := Ideal.LiesOver.trans Q P p
    let W : Ideal (𝓞 E) := Q.under (𝓞 E)
    letI : Q.LiesOver W := by
      dsimp [W]
      exact Ideal.over_under Q
    letI : W.IsPrime := by
      dsimp [W]
      exact Ideal.IsPrime.under (𝓞 E) Q
    letI : W.LiesOver p := by
      dsimp [W]
      exact Ideal.under_liesOver_of_liesOver (B := 𝓞 E) (𝔓 := Q) (p := p)
    have hWmem : W ∈ p.primesOver (𝓞 E) := ⟨inferInstance, inferInstance⟩
    have hW0 : W ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hp0 hWmem
    have hQmem : Q ∈ W.primesOver (𝓞 R) := ⟨inferInstance, inferInstance⟩
    have hQunr : Q.ramificationIdx (𝓞 E) = 1 :=
      hRE.unramified_at_finite W Q inferInstance hW0 hQmem
    have hQtower : Q.ramificationIdx (𝓞 L) =
        W.ramificationIdx (𝓞 L) := by
      rw [Ideal.ramificationIdx_tower
        (R := 𝓞 L) (S := 𝓞 E) (T := 𝓞 R) (q := W) (r := Q),
        hQunr, mul_one]
    have hPdvdQ : P.ramificationIdx (𝓞 L) ∣
        Q.ramificationIdx (𝓞 L) :=
      Ideal.ramificationIdx_below_dvd P Q
    have hfundE :=
      Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
        (p := p) (B := 𝓞 E) (G := Gal(E/L))
    rw [IsGalois.card_aut_eq_finrank L E, hEdegree] at hfundE
    have hEinDvd : p.ramificationIdxIn (𝓞 E) ∣ 2 := by
      refine ⟨(p.primesOver (𝓞 E)).ncard * p.inertiaDegIn (𝓞 E), ?_⟩
      calc
        2 = (p.primesOver (𝓞 E)).ncard *
            (p.ramificationIdxIn (𝓞 E) * p.inertiaDegIn (𝓞 E)) :=
          hfundE.symm
        _ = p.ramificationIdxIn (𝓞 E) *
            ((p.primesOver (𝓞 E)).ncard * p.inertiaDegIn (𝓞 E)) := by
          ring
    have hWdvdTwo : W.ramificationIdx (𝓞 L) ∣ 2 := by
      rw [← Ideal.ramificationIdxIn_eq_ramificationIdx
        (p := p) (P := W) (G := Gal(E/L))]
      exact hEinDvd
    have hPdvdTwo : P.ramificationIdx (𝓞 L) ∣ 2 :=
      hPdvdQ.trans (hQtower ▸ hWdvdTwo)
    have hfundD :=
      Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
        (p := p) (B := 𝓞 D) (G := Gal(D/L))
    rw [IsGalois.card_aut_eq_finrank L D, hDdegree] at hfundD
    have hDinDvd : p.ramificationIdxIn (𝓞 D) ∣ 3 := by
      refine ⟨(p.primesOver (𝓞 D)).ncard * p.inertiaDegIn (𝓞 D), ?_⟩
      calc
        3 = (p.primesOver (𝓞 D)).ncard *
            (p.ramificationIdxIn (𝓞 D) * p.inertiaDegIn (𝓞 D)) :=
          hfundD.symm
        _ = p.ramificationIdxIn (𝓞 D) *
            ((p.primesOver (𝓞 D)).ncard * p.inertiaDegIn (𝓞 D)) := by
          ring
    have hPdvdThree : P.ramificationIdx (𝓞 L) ∣ 3 := by
      rw [← Ideal.ramificationIdxIn_eq_ramificationIdx
        (p := p) (P := P) (G := Gal(D/L))]
      exact hDinDvd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hPdvdTwo with
      hPone | hPtwo
    · exact hPone
    · exfalso
      rw [hPtwo] at hPdvdThree
      norm_num at hPdvdThree
  · intro w hw w' hw'
    have hunr : w'.IsUnramified L := by
      by_contra hram
      have heven : Even (Module.finrank L D) :=
        w'.even_finrank_of_not_isUnramified hram
      rw [hDdegree] at heven
      rcases heven with ⟨k, hk⟩
      omega
    exact (NumberField.InfinitePlace.isUnramified_iff.mp hunr).resolve_right
      (NumberField.InfinitePlace.not_isComplex_iff_isReal.mpr (hw' ▸ hw))

end Submission.Tower.Cohomology
