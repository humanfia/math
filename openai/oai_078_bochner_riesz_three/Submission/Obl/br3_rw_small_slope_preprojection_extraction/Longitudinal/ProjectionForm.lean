/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/ProjectionForm.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Lib.BR3Incidence

/-!
# The projection form of an incidence estimate

An incidence estimate for configurations at one scale is also a bound for
projections. Through every point `x` of a set `X` take, for each slope `a` of a
common slope set `E`, the line of slope `a` whose intercept is
`x 1 - a * x 0` rounded down to the grid `ρ ℤ`. These lines form a
configuration, and their union has exactly one element for each slope and each
occupied bin `⌊(x 1 - a * x 0) / ρ⌋`.

The hypothesis `ScaleEstimate` is the inner part of the frozen predicate `G`
at a fixed scale and input loss, with the output written as a function of the
common fiber cardinality.
-/

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane)

/-- The frozen incidence estimate at the scale `ρ` and input loss `η`, with
output `F m` for configurations of common fiber cardinality `m`. -/
def ScaleEstimate (ρ η s d : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ P : Finset Plane, P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
    (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card) →
    ∀ (m : ℕ) (T : Plane → Finset Plane), 0 < m →
      (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
        (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
        (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
            ρ ^ (-η) * r ^ s * (T x).card) ∧
        (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) →
      F m ≤ ((P.biUnion T).card : ℝ)

lemma abs_sub_coord_le_dist (x y : Plane) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  have := PiLp.dist_apply_le x y i
  rwa [Real.dist_eq] at this

/-- The line parameter with slope `a` and intercept `ρ * k`. -/
noncomputable def gridLine (ρ a : ℝ) (k : ℤ) : Plane := !₂[a, ρ * k]

@[simp] lemma gridLine_zero (ρ a : ℝ) (k : ℤ) : gridLine ρ a k 0 = a := by
  simp [gridLine]

@[simp] lemma gridLine_one (ρ a : ℝ) (k : ℤ) : gridLine ρ a k 1 = ρ * k := by
  simp [gridLine]

/-- The bin of the projection of `x` along slope `a` at resolution `ρ`. -/
noncomputable def projBin (ρ a : ℝ) (x : Plane) : ℤ := ⌊(x 1 - a * x 0) / ρ⌋

/-- The rounded line of slope `a` through `x`. -/
noncomputable def roundedLine (ρ a : ℝ) (x : Plane) : Plane :=
  gridLine ρ a (projBin ρ a x)

lemma roundedLine_zero (ρ a : ℝ) (x : Plane) : roundedLine ρ a x 0 = a := by
  simp [roundedLine]

lemma gridLine_injective {ρ a : ℝ} (hρ : ρ ≠ 0) : Function.Injective (gridLine ρ a) := by
  intro k k' h
  have h1 := congrArg (fun l : Plane => l 1) h
  simp only [gridLine_one] at h1
  exact_mod_cast mul_left_cancel₀ hρ h1

lemma roundedLine_incident {ρ a : ℝ} (hρ : 0 < ρ) (x : Plane) :
    |x 1 - (roundedLine ρ a x) 0 * x 0 - (roundedLine ρ a x) 1| ≤ ρ := by
  simp only [roundedLine, gridLine_zero, gridLine_one, projBin]
  set y := x 1 - a * x 0
  have h1 : (⌊y / ρ⌋ : ℝ) ≤ y / ρ := Int.floor_le _
  have h2 : y / ρ < ⌊y / ρ⌋ + 1 := Int.lt_floor_add_one _
  have h1' : ρ * ⌊y / ρ⌋ ≤ y := by
    have := mul_le_mul_of_nonneg_left h1 hρ.le
    rwa [mul_div_cancel₀ _ hρ.ne'] at this
  have h2' : y < ρ * ⌊y / ρ⌋ + ρ := by
    have := mul_lt_mul_of_pos_left h2 hρ
    rwa [mul_div_cancel₀ _ hρ.ne', mul_add, mul_one] at this
  rw [abs_le]
  constructor <;> linarith

lemma roundedLine_bound {ρ a : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) (ha : |a| ≤ 1 / 2)
    {x : Plane} (hx : |x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 2) :
    |(roundedLine ρ a x) 0| ≤ 1 ∧ |(roundedLine ρ a x) 1| ≤ 1 := by
  have h0 : (roundedLine ρ a x) 0 = a := roundedLine_zero ρ a x
  refine ⟨by rw [h0]; linarith, ?_⟩
  have hinc := roundedLine_incident (a := a) hρ x
  rw [h0] at hinc
  have hax : |a * x 0| ≤ 1 / 4 := by
    rw [abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg (x 0)]
  have h3 : |x 1 - a * x 0| ≤ 3 / 4 := (abs_sub _ _).trans (by linarith [hx.2])
  have h4 := abs_sub (x 1 - a * x 0) (x 1 - a * x 0 - (roundedLine ρ a x) 1)
  rw [show x 1 - a * x 0 - (x 1 - a * x 0 - (roundedLine ρ a x) 1) =
    (roundedLine ρ a x) 1 by ring] at h4
  linarith

/-- The rounded lines through `x` with slopes in `E`. -/
noncomputable def roundedFamily (ρ : ℝ) (E : Finset ℝ) (x : Plane) : Finset Plane :=
  E.image (fun a => roundedLine ρ a x)

lemma roundedLine_injOn {ρ : ℝ} (x : Plane) (E : Finset ℝ) :
    Set.InjOn (fun a => roundedLine ρ a x) E := by
  intro a _ a' _ h
  have h0 := congrArg (fun l : Plane => l 0) h
  simpa [roundedLine] using h0

lemma roundedFamily_card (ρ : ℝ) (E : Finset ℝ) (x : Plane) :
    (roundedFamily ρ E x).card = E.card :=
  Finset.card_image_of_injOn (roundedLine_injOn x E)

/-- The union of the rounded families has one element per slope and occupied bin. -/
lemma card_biUnion_roundedFamily {ρ : ℝ} (hρ : ρ ≠ 0) (X : Finset Plane) (E : Finset ℝ) :
    (X.biUnion (roundedFamily ρ E)).card =
      ∑ a ∈ E, (X.image (projBin ρ a)).card := by
  classical
  have hunion : X.biUnion (roundedFamily ρ E) =
      E.biUnion (fun a => (X.image (projBin ρ a)).image (gridLine ρ a)) := by
    ext l
    simp only [Finset.mem_biUnion, roundedFamily, Finset.mem_image, roundedLine]
    constructor
    · rintro ⟨x, hx, a, ha, rfl⟩
      exact ⟨a, ha, projBin ρ a x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨a, ha, k, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, a, ha, rfl⟩
  rw [hunion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.card_image_of_injective _ (gridLine_injective hρ)
  · intro a _ a' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hl'
    have h0 := congrArg (fun l : Plane => l 0) hk'
    simp only [gridLine_zero] at h0
    exact hne h0.symm

/-- **Projection form.** An incidence estimate at one scale bounds the sum over a
common slope set of the numbers of occupied projection bins. -/
theorem projection_bound_of_scaleEstimate {ρ η s d : ℝ} {F : ℕ → ℝ}
    (hG : ScaleEstimate ρ η s d F) (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (X : Finset Plane) (E : Finset ℝ) (hX : X.Nonempty) (hE : E.Nonempty)
    (hXb : ∀ x ∈ X, |x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 2)
    (hXsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ρ ≤ dist x y)
    (hXnc : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((X.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * X.card)
    (hEb : ∀ a ∈ E, |a| ≤ 1 / 2)
    (hEsep : ∀ a ∈ E, ∀ a' ∈ E, a ≠ a' → ρ ≤ |a - a'|)
    (hEnc : ∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
      ((E.filter (fun a => |a - t| ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * E.card) :
    F E.card ≤ ∑ a ∈ E, ((X.image (projBin ρ a)).card : ℝ) := by
  classical
  have hcard : 0 < E.card := Finset.card_pos.mpr hE
  have key := hG X hX (fun x hx => ⟨(hXb x hx).1.trans (by norm_num),
    (hXb x hx).2.trans (by norm_num)⟩) hXsep hXnc E.card (roundedFamily ρ E) hcard ?_
  · rw [card_biUnion_roundedFamily hρ.ne'] at key
    exact_mod_cast key
  intro x hx
  refine ⟨roundedFamily_card ρ E x, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    exact roundedLine_bound hρ hρ4 (hEb a ha) (hXb x hx)
  · intro l hl l' hl' hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hl'
    have haa : a ≠ a' := fun h => hne (by rw [h])
    have h1 := hEsep a ha a' ha' haa
    have h2 := abs_sub_coord_le_dist (roundedLine ρ a x) (roundedLine ρ a' x) 0
    rw [roundedLine_zero, roundedLine_zero] at h2
    linarith
  · intro z r hr hr1
    have hsub : (roundedFamily ρ E x).filter (fun l => dist l z ≤ r) ⊆
        (E.filter (fun a => |a - z 0| ≤ r)).image (fun a => roundedLine ρ a x) := by
      intro l hl
      rw [Finset.mem_filter] at hl
      obtain ⟨hl1, hlz⟩ := hl
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl1
      refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, rfl⟩
      have h2 := abs_sub_coord_le_dist (roundedLine ρ a x) z 0
      rw [roundedLine_zero] at h2
      exact h2.trans hlz
    have h1 : (((roundedFamily ρ E x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
        (E.filter (fun a => |a - z 0| ≤ r)).card := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [roundedFamily_card]
    exact h1.trans (hEnc (z 0) r hr hr1)
  · intro l hl
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
    exact roundedLine_incident hρ x

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
