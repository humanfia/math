import Submission.Lib.ModularPolynomialChart.Expansions
namespace Submission.Lib.ModularPolynomialChart
open UpperHalfPlane Submission.Lib.PrimeModularPolynomial
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (e : R →+* ℂ)
private abbrev toFrac := algebraMap R⟦X⟧ (FractionRing R⟦X⟧)
/-- The Laurent series x represents g when multiplying both sides by a power
of q gives an everywhere convergent power series. -/
def HasLaurentExpansion (x : FractionRing R⟦X⟧) (g : ℍ → ℂ) : Prop :=
  ∃ (n : ℕ) (s : R⟦X⟧), toFrac s = toFrac (PowerSeries.X : R⟦X⟧)^n * x ∧
    HasNomeExpansion e s (q^n * g)
variable {e} {x y : FractionRing R⟦X⟧} {g h : ℍ → ℂ}
theorem HasNomeExpansion.toLaurent {s : R⟦X⟧} (hs : HasNomeExpansion e s g) :
    HasLaurentExpansion e (toFrac s) g :=
  ⟨0, s, by simp, by simpa using hs⟩
theorem HasLaurentExpansion.zero : HasLaurentExpansion e 0 0 :=
  by simpa only [map_zero, Pi.zero_def] using (HasNomeExpansion.const (e := e) 0).toLaurent
theorem HasLaurentExpansion.one : HasLaurentExpansion e 1 1 :=
  by simpa only [map_one, Pi.one_def] using (HasNomeExpansion.const (e := e) 1).toLaurent
theorem HasLaurentExpansion.add (hx : HasLaurentExpansion e x g)
    (hy : HasLaurentExpansion e y h) : HasLaurentExpansion e (x+y) (g+h) := by
  obtain ⟨n, s, hs, hsg⟩ := hx
  obtain ⟨m, t, ht, hth⟩ := hy
  refine ⟨n+m, PowerSeries.X^m * s + PowerSeries.X^n * t, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, hs, ht, pow_add]
    ring
  · have hX := HasNomeExpansion.X (e := e)
    convert ((hX.pow m).mul hsg).add ((hX.pow n).mul hth) using 1
    rw [pow_add]
    ring
theorem HasLaurentExpansion.neg (hx : HasLaurentExpansion e x g) :
    HasLaurentExpansion e (-x) (-g) := by
  obtain ⟨n, s, hs, hsg⟩ := hx
  exact ⟨n, -s, by rw [map_neg, hs, mul_neg], by simpa only [mul_neg] using hsg.neg⟩
theorem HasLaurentExpansion.mul (hx : HasLaurentExpansion e x g)
    (hy : HasLaurentExpansion e y h) : HasLaurentExpansion e (x*y) (g*h) := by
  obtain ⟨n, s, hs, hsg⟩ := hx
  obtain ⟨m, t, ht, hth⟩ := hy
  refine ⟨n+m, s*t, ?_, ?_⟩
  · rw [map_mul, hs, ht, pow_add]
    ring
  · convert hsg.mul hth using 1
    rw [pow_add]
    ring
theorem HasLaurentExpansion.eq_zero_iff [IsDomain R] (he : Function.Injective e)
    (hx : HasLaurentExpansion e x g) : x = 0 ↔ g = 0 := by
  obtain ⟨n, s, hs, hsg⟩ := hx
  have hX : toFrac (PowerSeries.X : R⟦X⟧) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
  have hq (τ : ℍ) : q τ ≠ 0 := Complex.exp_ne_zero _
  constructor
  · intro hx
    have hzero : s = 0 := (map_eq_zero_iff toFrac (IsFractionRing.injective R⟦X⟧ (FractionRing R⟦X⟧))).mp (by simpa [hx] using hs)
    have hfun := (hsg.eq_zero_iff he).mp hzero
    funext τ
    exact (mul_eq_zero.mp (congrFun hfun τ)).resolve_left (pow_ne_zero _ (hq τ))
  · intro hg
    have hzero := (hsg.eq_zero_iff he).mpr (by simp [hg])
    exact (mul_eq_zero.mp (by simpa only [hzero, map_zero] using hs.symm)).resolve_left (pow_ne_zero _ hX)
/-- Paired formal expansions and functions form a ring. In particular any
integral polynomial relation among the functions holds among their expansions. -/
def laurentPairs (e : R →+* ℂ) : Subring (FractionRing R⟦X⟧ × (ℍ → ℂ)) where
  carrier := {z | HasLaurentExpansion e z.1 z.2}
  zero_mem' := HasLaurentExpansion.zero
  one_mem' := HasLaurentExpansion.one
  neg_mem' ha := HasLaurentExpansion.neg ha
  add_mem' ha hb := HasLaurentExpansion.add ha hb
  mul_mem' ha hb := HasLaurentExpansion.mul ha hb
/-- Evaluation of P(Y,X) with Y in the coefficient ring. -/
def bivarEval {A : Type*} [CommRing A] (P : Polynomial (Polynomial ℤ)) (u v : A) : A :=
  P.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom A) u) v
theorem map_bivarEval {A B : Type*} [CommRing A] [CommRing B] (F : A →+* B)
    (P : Polynomial (Polynomial ℤ)) (u v : A) :
    F (bivarEval P u v) = bivarEval P (F u) (F v) := by
  unfold bivarEval
  rw [Polynomial.hom_eval₂]
  have H : F.comp (Polynomial.eval₂RingHom (Int.castRingHom A) u) =
      Polynomial.eval₂RingHom (Int.castRingHom B) (F u) := by
    apply RingHom.ext
    intro a
    change F (a.eval₂ _ _) = a.eval₂ _ _
    rw [Polynomial.hom_eval₂]
    exact congrArg (fun k : ℤ →+* B => a.eval₂ k (F u)) (Subsingleton.elim _ _)
  rw [H]
theorem HasLaurentExpansion.of_bivarEval (hx : HasLaurentExpansion e x g)
    (hy : HasLaurentExpansion e y h) (P : Polynomial (Polynomial ℤ)) :
    HasLaurentExpansion e (bivarEval P x y) (bivarEval P g h) := by
  let S := laurentPairs e
  let u : S := ⟨(x,g), hx⟩
  let v : S := ⟨(y,h), hy⟩
  let a := (RingHom.fst (FractionRing R⟦X⟧) (ℍ → ℂ)).comp S.subtype
  let b := (RingHom.snd (FractionRing R⟦X⟧) (ℍ → ℂ)).comp S.subtype
  have hz : HasLaurentExpansion e (a (bivarEval P u v)) (b (bivarEval P u v)) :=
    (bivarEval P u v).property
  rw [map_bivarEval, map_bivarEval] at hz
  exact hz
end
end Submission.Lib.ModularPolynomialChart
