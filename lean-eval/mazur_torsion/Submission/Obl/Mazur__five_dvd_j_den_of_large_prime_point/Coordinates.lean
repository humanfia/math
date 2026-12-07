import Mathlib
namespace Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {G : Type*} [AddCommGroup G] {R S : Type*} [CommRing R] [CommRing S]
/-- The addition, subtraction, and duplication identities for the abscissas of a subgroup
of a short Weierstrass curve. All the points in each identity are affine. -/
structure AbscissaRelations (a b : R) (x : G → R) : Prop where
  neighbors (i j : G) (hi : i ≠ 0) (hj : j ≠ 0) (hsub : i - j ≠ 0) (hadd : i + j ≠ 0) :
    (x i - x j)^2 * (x (i+j) + x (i-j)) =
      2 * (x i + x j) * (x i * x j + a) + 4*b ∧
    (x i - x j)^2 * (x (i+j) * x (i-j)) =
      (x i * x j - a)^2 - 4*b*(x i + x j)
  double (i : G) (hi : i ≠ 0) (hii : i + i ≠ 0) :
    4 * (x i ^ 3 + a * x i + b) * x (i+i) = (x i ^ 2 - a)^2 - 8*b*x i
theorem AbscissaRelations.map {a b : R} {x : G → R} (h : AbscissaRelations a b x)
    (f : R →+* S) : AbscissaRelations (f a) (f b) (fun i => f (x i)) where
  neighbors i j hi hj hsub hadd := by
    obtain ⟨hs, hp⟩ := h.neighbors i j hi hj hsub hadd
    exact ⟨by simpa [map_ofNat] using congrArg f hs, by simpa [map_ofNat] using congrArg f hp⟩
  double i hi hii := by simpa [map_ofNat] using congrArg f (h.double i hi hii)
theorem AbscissaRelations.of_map {a b : R} {x : G → R} (f : R →+* S)
    (hf : Function.Injective f) (h : AbscissaRelations (f a) (f b) (fun i => f (x i))) :
    AbscissaRelations a b x where
  neighbors i j hi hj hsub hadd := by
    obtain ⟨hs, hp⟩ := h.neighbors i j hi hj hsub hadd
    exact ⟨hf (by simpa [map_ofNat] using hs), hf (by simpa [map_ofNat] using hp)⟩
  double i hi hii := hf (by simpa [map_ofNat] using h.double i hi hii)
variable {K : Type*} [Field K]
/-- Rescale all abscissas by the same nonzero scalar. This only uses the weights of
the coefficients, so it also works when the scalar has no square root in the field. -/
theorem AbscissaRelations.rescale {a b : K} {x : G → K} (h : AbscissaRelations a b x)
    {d : K} (hd : d ≠ 0) :
    AbscissaRelations (a / d^2) (b / d^3) (fun i => x i / d) where
  neighbors i j hi hj hsub hadd := by
    obtain ⟨hs, hp⟩ := h.neighbors i j hi hj hsub hadd
    constructor
    · field_simp [hd]
      linear_combination hs
    · field_simp [hd]
      linear_combination hp
  double i hi hii := by
    have hh := h.double i hi hii
    field_simp [hd]
    linear_combination hh
/-- Use zero as a placeholder for the abscissa of the identity. The addition identities
only involve the abscissas of nonidentity points. -/
def abscissa {E : WeierstrassCurve K} : E.toAffine.Point → K
  | .zero => 0
  | .some u _ _ => u
private theorem abscissa_some {E : WeierstrassCurve K} {x y : K} (h : E.toAffine.Nonsingular x y) :
    abscissa (some x y h) = x := rfl
private theorem sym2x_affine {E : WeierstrassCurve K} (P Q : E.toAffine.Point)
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    P.sym2x Q = ![abscissa P * abscissa Q, abscissa P + abscissa Q, 1] := by
  cases P <;> cases Q <;> simp_all [abscissa, ← zero_def]
theorem abscissa_eq_iff {E : WeierstrassCurve K} {P Q : E.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) : abscissa P = abscissa Q ↔ P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some u v k => exact X_eq_iff
/-- Polynomial relations on the abscissas pulled back along an embedded subgroup. -/
theorem abscissaRelations_of_embedding [DecidableEq K] {E : WeierstrassCurve K} [E.IsShortNF]
    (f : G →+ E.toAffine.Point) (hf : Function.Injective f) :
    AbscissaRelations E.a₄ E.a₆ (fun i => abscissa (f i)) where
  neighbors i j hi hj hsub hadd := by
    have hn {k : G} (hk : k ≠ 0) : f k ≠ 0 := fun he => hk (hf (he.trans f.map_zero.symm))
    have hs : f i + f j ≠ 0 := by rw [← map_add]; exact hn hadd
    have hd : f i - f j ≠ 0 := by rw [← map_sub]; exact hn hsub
    obtain ⟨t, -, ht⟩ := sym2x_add_sub_eq_addSubMap_sym2x (f i) (f j)
    rw [sym2x_affine _ _ hs hd] at ht
    rcases hp : f i with _ | ⟨x, y, h⟩
    · exact (hn hi hp).elim
    rcases hq : f j with _ | ⟨u, v, k⟩
    · exact (hn hj hq).elim
    rw [hp, hq, addSubMap_sym2x_some_some] at ht
    simp only [map_add, map_sub, hp, hq, abscissa_some]
    have h₂ := congrFun ht 2
    have h₁ := congrFun ht 1
    have h₀ := congrFun ht 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one] at h₂ h₁ h₀
    rw [h₂, E.b₂_of_isShortNF, E.b₄_of_isShortNF, E.b₆_of_isShortNF] at h₁
    rw [h₂, E.b₄_of_isShortNF, E.b₆_of_isShortNF, E.b₈_of_isShortNF] at h₀
    exact ⟨by linear_combination h₁, by linear_combination h₀⟩
  double i hi hii := by
    have hn : f i ≠ 0 := fun h => hi (hf (h.trans f.map_zero.symm))
    have hd : f i + f i ≠ 0 := by
      rw [← map_add]
      exact fun h => hii (hf (h.trans f.map_zero.symm))
    rw [map_add]
    rcases hp : f i with _ | ⟨u, v, h⟩
    · exact (hn hp).elim
    rw [hp] at hd
    have hv : v ≠ E.toAffine.negY u v := fun hh => hd (add_self_of_Y_eq hh)
    have hx := congrFun (xRep_add_self_of_Y_ne h hv) 0
    have hden := (den_duplication_eq_zero_iff h.1).not.mpr hv
    obtain ⟨w, s, hs, he⟩ : ∃ (w s : K) (hs : E.toAffine.Nonsingular w s),
        some u v h + some u v h = some w s hs := by
      cases he : some u v h + some u v h with
      | zero => exact (hd he).elim
      | some w s hs => exact ⟨_, _, _, rfl⟩
    rw [he] at hx ⊢
    change w = _ / _ at hx
    have hh := (eq_div_iff hden).mp hx
    rw [E.b₂_of_isShortNF, E.b₄_of_isShortNF, E.b₆_of_isShortNF, E.b₈_of_isShortNF] at hh
    dsimp only [abscissa]
    linear_combination hh
end Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point
