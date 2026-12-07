import Submission.Lib.Velu
import Submission.Lib.VeluSevenChart.Chord
namespace Submission.Lib.VeluSevenSecant
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Polynomial Filter Submission.Lib.Velu Submission.Lib.VeluSevenChart
variable {K : Type*} [Field K]
private noncomputable def fiberPoly (t k : K) : K[X] :=
  let i := q₁ t
  let j := q₂ t
  let d := X * (X - C i) * (X - C j)
  let term (q : K) (e : K[X]) := e ^ 2 * (C (vt (qa t) (qb t) q)*(X-C q) + C (vu (qa t) (qb t) (qc t) q))
  (X-C k)*d^2 + term 0 ((X-C i)*(X-C j)) + term i (X*(X-C j)) + term j (X*(X-C i))
private theorem fiberPoly_degree (t k : K) : (fiberPoly t k).natDegree = 7 := by
  let i := q₁ t
  let j := q₂ t
  let d : K[X] := X * (X - C i) * (X - C j)
  let lead := (X-C k)*d^2
  have hn : lead.natDegree = 7 := by
    simp [lead, d, Polynomial.natDegree_mul, Polynomial.natDegree_pow, X_sub_C_ne_zero]
  let low := fiberPoly t k - lead
  have hl : low.natDegree ≤ 5 := by
    dsimp only [low, fiberPoly, lead, d, i, j]
    rw [show ∀ p q r s : K[X], p + q + r + s - p = q+r+s by intros; abel]
    compute_degree
  have : fiberPoly t k = lead + low := by dsimp [low]; abel
  rw [this, natDegree_add_eq_left_of_natDegree_lt (by omega), hn]
private theorem mem_fiber_roots {t x k : K} (hd : den t x ≠ 0) (he : imageX t x = k) :
    x ∈ (fiberPoly t k).roots := by
  have hn : fiberPoly t k ≠ 0 := fun h => by simpa [h] using fiberPoly_degree t k
  apply (mem_roots hn).mpr
  have hh := (div_eq_iff (pow_ne_zero 2 hd)).mp he
  simp only [IsRoot, fiberPoly, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  dsimp [xNum, den, numTerm] at hh
  linear_combination hh
def xp {E : WeierstrassCurve K} (T : E.toAffine.Point) := (coords T).1
private theorem xp_finite {E : WeierstrassCurve K} (a : K) :
    {T : E.toAffine.Point | xp T = a}.Finite := by
  refine ((Set.finite_singleton (0 : E.toAffine.Point)).union (finite_preimage_xRep0 a)).subset ?_
  rintro (_ | ⟨x,y,h⟩) he
  · exact Or.inl rfl
  · exact Or.inr he
private theorem xp_finite_preimage {E : WeierstrassCurve K} {s : Set K} (hs : s.Finite) :
    (xp (E := E) ⁻¹' s).Finite := by
  rw [← Set.biUnion_preimage_singleton]
  exact hs.biUnion fun a _ => xp_finite a
private theorem xp_eq_cases {E : WeierstrassCurve K} {P Q : E.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (he : xp P = xp Q) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some z v g => exact X_eq_iff.mp he
variable [DecidableEq K] [CharZero K] {E : WeierstrassCurve K}
private theorem finite_double_zero : {Q : E.toAffine.Point | Q+Q = 0}.Finite := by
  let p : K[X] := 4*X^3+C E.b₂*X^2+2*C E.b₄*X+C E.b₆
  have hd : p.natDegree = 3 := by dsimp [p]; compute_degree!
  have hn : p ≠ 0 := fun h => by simp [h] at hd
  refine ((Set.finite_singleton (0 : E.toAffine.Point)).union
    (xp_finite_preimage (finite_setOfPred_isRoot hn))).subset ?_
  rintro (_ | ⟨x,y,h⟩) hq
  · exact Or.inl rfl
  · right
    have he := (some.inj (eq_neg_of_add_eq_zero_left hq)).2
    simpa [p, IsRoot, xp, coords] using (den_duplication_eq_zero_iff h.1).mpr he
private theorem finite_double_preimage {s : Set E.toAffine.Point} (hs : s.Finite) :
    ((fun Q => Q+Q) ⁻¹' s).Finite := by
  rw [← Set.biUnion_preimage_singleton]
  apply hs.biUnion
  intro a _
  by_cases ha : ∃ b : E.toAffine.Point, b+b = a
  · obtain ⟨b,rfl⟩ := ha
    refine (finite_double_zero.image (fun Q => Q+b)).subset ?_
    intro Q (hQ : Q+Q = b+b)
    exact ⟨Q-b, by change (Q-b)+(Q-b) = 0; abel_nf at *; grind, sub_add_cancel ..⟩
  · apply Set.finite_empty.subset
    exact fun Q (hq : Q+Q = a) => ha ⟨Q,hq⟩
variable (H : AddSubgroup E.toAffine.Point) [Fintype H]
variable (t : K) (hcard : Fintype.card H = 7)
variable (f : E.toAffine.Point → K)
variable (hinv : ∀ Q (h : H), f (Q+h.val) = f Q)
variable (hf : ∀ Q ∉ H, den t (xp Q) ≠ 0 ∧ f Q = imageX t (xp Q))
omit [CharZero K] in
include hf in
private theorem finite_fiber (k : K) : {Q : E.toAffine.Point | f Q = k}.Finite := by
  classical
  refine ((Set.toFinite (H : Set E.toAffine.Point)).union
    (xp_finite_preimage (fiberPoly t k).roots.toFinset.finite_toSet)).subset ?_
  intro Q he
  by_cases hQ : Q ∈ H
  · exact Or.inl hQ
  · obtain ⟨hd, hx⟩ := hf Q hQ
    exact Or.inr (Multiset.mem_toFinset.mpr (mem_fiber_roots hd (hx.symm.trans he)))
omit [CharZero K] in
include hinv hf hcard in
private theorem same_fiber {Q V : E.toAffine.Point} (hQ : Q ∉ H) (h₂ : Q+Q ∉ H)
    (hV : V ∉ H) (he : f V = f Q) : ∃ h : H, V = Q+h.val ∨ V = -(Q+h.val) := by
  classical
  let xs (h : H) := xp (Q+h.val)
  have hout (h : H) : Q+h.val ∉ H := fun hp => hQ ((H.add_mem_cancel_right h.property).mp hp)
  have nonzero {W : E.toAffine.Point} (hn : W ∉ H) : W ≠ 0 := fun e => hn (e ▸ H.zero_mem)
  have hi : Function.Injective xs := by
    intro h k hh
    rcases xp_eq_cases (nonzero (hout h)) (nonzero (hout k)) hh with hh | hh
    · exact Subtype.ext (add_left_cancel hh)
    · exfalso
      apply h₂
      have heq : Q+Q = -(h.val+k.val) := by
        have := eq_neg_iff_add_eq_zero.mp hh
        apply eq_neg_iff_add_eq_zero.mpr
        convert this using 1; abel
      exact heq ▸ H.neg_mem (H.add_mem h.property k.property)
  let roots := (fiberPoly t (f Q)).roots.toFinset
  have hs : Finset.univ.image xs ⊆ roots := by
    intro a ha
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hd,hx⟩ := hf _ (hout h)
    exact Multiset.mem_toFinset.mpr (mem_fiber_roots hd (hx.symm.trans (hinv Q h)))
  have hfull : Finset.univ.image xs = roots := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, hcard]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (fiberPoly_degree ..).le)
  obtain ⟨hd,hx⟩ := hf V hV
  have hmem : xp V ∈ roots := Multiset.mem_toFinset.mpr (mem_fiber_roots hd (hx.symm.trans he))
  rw [← hfull] at hmem
  obtain ⟨h, -, hh⟩ := Finset.mem_image.mp hmem
  exact ⟨h,xp_eq_cases (nonzero hV) (nonzero (hout h)) hh.symm⟩
include hinv hf hcard in
theorem generic_abscissas (P : E.toAffine.Point) (hP : P ∉ H) :
    ∀ᶠ Q in cofinite, Q ∉ H ∧ P+Q ∉ H ∧ f P ≠ f Q ∧ f P ≠ f (P+Q) ∧ f Q ≠ f (P+Q) := by
  have ha : ∀ᶠ Q : E.toAffine.Point in cofinite, Q ∉ H := by
    apply eventually_cofinite.mpr
    simpa using Set.toFinite (H : Set E.toAffine.Point)
  have hb : ∀ᶠ Q in cofinite, f P ≠ f Q := by
    apply eventually_cofinite.mpr
    simpa [eq_comm (a := f P)] using finite_fiber H t f hf (f P)
  have doubleAvoid (s : Set E.toAffine.Point) (hs : s.Finite) :
      ∀ᶠ Q in cofinite, Q+Q ∉ s := by
    apply eventually_cofinite.mpr
    simpa only [not_not] using (show {Q | Q+Q ∈ s}.Finite from finite_double_preimage hs)
  have hs : ((fun V => P+V) ⁻¹' (H : Set E.toAffine.Point)).Finite :=
    Set.Finite.preimage (add_right_injective P).injOn (Set.toFinite _)
  filter_upwards [ha, (add_right_injective P).tendsto_cofinite.eventually ha, hb,
    (add_right_injective P).tendsto_cofinite.eventually hb, doubleAvoid _ (Set.toFinite (H : Set E.toAffine.Point)),
    doubleAvoid _ hs] with Q hQ hPQ h₁ h₂ h₃ h₄
  refine ⟨hQ, hPQ, h₁, h₂, ?_⟩
  intro he
  obtain ⟨h, hh | hh⟩ := same_fiber H t hcard f hinv hf hQ h₃ hPQ he.symm
  · have e : P = h.val := add_right_cancel (hh.trans (add_comm ..))
    exact hP (e ▸ h.property)
  · apply h₄
    have e : P+(Q+Q) = -h.val := by
      apply eq_neg_iff_add_eq_zero.mpr
      convert eq_neg_iff_add_eq_zero.mp hh using 1; abel
    change P+(Q+Q) ∈ H
    rw [e]
    exact H.neg_mem h.property
end Submission.Lib.VeluSevenSecant
