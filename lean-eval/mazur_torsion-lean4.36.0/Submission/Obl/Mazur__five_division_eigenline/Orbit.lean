import Submission.Lib.TateNormalForm
namespace Submission.Obl.Mazur__five_division_eigenline
open WeierstrassCurve WeierstrassCurve.Affine
open Submission.Lib.TateNormalForm
variable {K : Type*} [Field K] [DecidableEq K] {t : K} (ht : t ≠ 0)
private theorem marked_relations [(tateCurve t t).IsElliptic] :
    ∃ hB : (tateCurve t t).toAffine.Nonsingular t (t^2),
      2 • tatePoint t t ht = Point.some t (t^2) hB ∧ 5 • tatePoint t t ht = 0 := by
  let W := (tateCurve t t).toAffine
  have hB : W.Nonsingular t (t^2) := by
    apply equation_iff_nonsingular.mp
    rw [equation_iff]
    change _ + (1-t)*t*t^2 + -t*t^2 = t^3 + -t*t^2 + 0*t + 0
    ring
  have hn : (0 : K) ≠ W.negY 0 0 := by simpa [W, tateCurve] using ht.symm
  have htan : W.slope 0 0 0 0 = 0 := by rw [slope_of_Y_ne rfl hn]; simp [W, tateCurve]
  have h2 : 2 • tatePoint t t ht = Point.some t (t^2) hB := by
    rw [two_nsmul, tatePoint, Point.add_self_of_Y_ne hn, Point.some.injEq]
    rw [htan]
    simp [W, tateCurve, addY]
    ring
  have hsec : W.slope t 0 (t^2) 0 = t := by
    rw [slope_of_X_ne ht]
    simp [field]
  have h3 : Point.some _ _ hB + tatePoint t t ht = -Point.some _ _ hB := by
    rw [tatePoint, Point.add_of_X_ne ht, Point.neg_some, Point.some.injEq, hsec]
    simp only [addY, negAddY, negY, addX, W, tateCurve]
    constructor <;> ring
  refine ⟨hB, h2, ?_⟩
  rw [← h2] at h3
  calc
    5 • tatePoint t t ht = (2 • tatePoint t t ht + tatePoint t t ht) + 2 • tatePoint t t ht := by abel
    _ = 0 := by rw [h3, neg_add_cancel]
private theorem coordinates_of_translate {x y u v : K}
    (h : (tateCurve t t).toAffine.Nonsingular x y)
    (h' : (tateCurve t t).toAffine.Nonsingular u v) (hx : x ≠ 0)
    (he : Point.some u v h' = Point.some x y h + tatePoint t t ht) :
    (u, v) = tateStep t t (x, y) := by
  let W := (tateCurve t t).toAffine
  rw [tatePoint, Point.add_of_X_ne hx, Point.some.injEq, slope_of_X_ne hx, sub_zero, sub_zero] at he
  obtain ⟨hu, hv⟩ := he
  have hu' : u = t * y / x^2 := by
    have hxy := (W.equation_iff ..).mp h.1
    change y^2 + (1-t)*x*y + -t*y = x^3 + -t*x^2 + 0*x + 0 at hxy
    rw [hu]
    change (y/x)^2 + (1-t)*(y/x) - -t - x - 0 = _
    field_simp
    linear_combination hxy
  apply Prod.ext hu'
  change v = t - (y / x + 1 - t) * (t * y / x^2)
  rw [← hu']
  unfold addY negAddY at hv
  rw [← hu] at hv
  simp only [negY, tateCurve] at hv
  rw [hv]
  field_simp
  ring
/-- Coordinates of the marked-point orbit. The extra point in the zero-sum relation is S. -/
structure Orbit (t : K) (ht : t ≠ 0) (x y : K) where
  X : Fin 5 → K
  Y : Fin 5 → K
  startX : X 0 = x
  startY : Y 0 = y
  nonsingular : ∀ i, (tateCurve t t).toAffine.Nonsingular (X i) (Y i)
  injective : Function.Injective X
  nonzero : ∀ i, X i ≠ 0
  ne_param : ∀ i, X i ≠ t
  step : ∀ i, (X (i+1), Y (i+1)) = tateStep t t (X i, Y i)
  sum : tatePoint t t ht + ∑ i, Point.some _ _ (nonsingular i) = 0
theorem exists_orbit [(tateCurve t t).IsElliptic] {x y : K} (h : (tateCurve t t).toAffine.Nonsingular x y)
    (h5 : 5 • Point.some x y h = -tatePoint t t ht) : Nonempty (Orbit t ht x y) := by
  let S := tatePoint t t ht
  let A := Point.some x y h
  let P := fun i : Fin 5 => A + i.val • S
  obtain ⟨hB, h2, hS⟩ := marked_relations ht
  change 2 • S = _ at h2
  change 5 • S = 0 at hS
  change 5 • A = -S at h5
  have hS0 : S ≠ 0 := Point.some_ne_zero _
  have hS2 : 2 • S ≠ 0 := h2 ▸ Point.some_ne_zero _
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hord : addOrderOf S = 5 := addOrderOf_eq_prime hS hS0
  have hP (i : Fin 5) : 5 • P i = -S := by
    simp [P, smul_comm (5 : ℕ) i.val S, hS, h5]
  have aff (i : Fin 5) : ∃ u v, ∃ H : (tateCurve t t).toAffine.Nonsingular u v, Point.some u v H = P i := by
    cases hi : P i with
    | zero => exact (hS0 (by simpa [hi, ← Point.zero_def] using (hP i).symm)).elim
    | some u v H => exact ⟨u, v, H, rfl⟩
  choose u v H hPt using aff
  have hstart : Point.some _ _ (H 0) = A := by simpa [P] using hPt 0
  have hsmall (i : Fin 5) (Q : (tateCurve t t).toAffine.Point) (hQ : 5 • Q = 0) :
      P i ≠ Q ∧ P i ≠ -Q := by
    constructor <;> intro he <;> have he' := hP i <;> rw [he] at he' <;>
      simp_all
  have hx0 (i : Fin 5) : u i ≠ 0 := by
    intro hu
    have hh := (Point.X_eq_iff (h₁ := H i) (h₂ := tate_nonsingular t t ht)).mp hu
    change Point.some _ _ (H i) = S ∨ Point.some _ _ (H i) = -S at hh
    rw [hPt] at hh
    exact hh.elim (hsmall i S hS).1 (hsmall i S hS).2
  have hxT (i : Fin 5) : u i ≠ t := by
    intro hu
    have hh := (Point.X_eq_iff (h₁ := H i) (h₂ := hB)).mp hu
    rw [hPt, ← h2] at hh
    have hQ : 5 • (2 • S) = 0 := by rw [smul_comm, hS, nsmul_zero]
    exact hh.elim (hsmall i _ hQ).1 (hsmall i _ hQ).2
  refine ⟨⟨u, v, (Point.some.inj hstart).1, (Point.some.inj hstart).2, H, ?_, hx0, hxT, ?_, ?_⟩⟩
  · intro i j hij
    have hh := (Point.X_eq_iff (h₁ := H i) (h₂ := H j)).mp hij
    rw [hPt, hPt] at hh
    rcases hh with he | he
    · have hm := nsmul_inj_mod.mp (add_left_cancel he)
      rwa [hord, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, ← Fin.ext_iff] at hm
    · have he' := hP i
      rw [he, smul_neg, hP, neg_neg] at he'
      exact (hS2 (by simpa only [two_nsmul] using (congrArg (· + S) he').trans (neg_add_cancel S))).elim
  · intro i
    apply coordinates_of_translate ht _ _ (hx0 i)
    rw [hPt, hPt]
    dsimp only [P]
    rw [Fin.val_add]
    change A + ((i.val + 1) % 5) • S = (A + i.val • S) + S
    have hmod := mod_addOrderOf_nsmul S (i.val + 1)
    rw [hord] at hmod
    rw [hmod, succ_nsmul, add_assoc]
  · simp_rw [hPt]
    change S + ∑ i : Fin 5, (A + i.val • S) = 0
    calc
      _ = 5 • A + S + 2 • (5 • S) := by simp [Fin.sum_univ_succ]; abel
      _ = 0 := by rw [h5, hS]; simp
end Submission.Obl.Mazur__five_division_eigenline
