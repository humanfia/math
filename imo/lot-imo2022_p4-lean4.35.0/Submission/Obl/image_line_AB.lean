import Mathlib
import ChallengeDeps
import Submission.Obl.order_dichotomy
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Submission.image_line_AB`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.image_line_AB`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/image_line_AB/`
belong to this obligation.
-/

namespace Submission.Obl.image_line_AB

open scoped Affine

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

/-- If `x -ᵥ p₁` is a multiple of `p₂ -ᵥ p₁`, then `x` lies on the line through `p₁` and `p₂`. -/
lemma mem_line_of_vsub_eq_smul {p₁ p₂ x : Pt} {s : ℝ}
    (h : x -ᵥ p₁ = s • (p₂ -ᵥ p₁)) : x ∈ line[ℝ, p₁, p₂] := by
  have h' : (x -ᵥ p₁) +ᵥ p₁ ∈ line[ℝ, p₁, p₂] := by
    rw [vadd_left_mem_affineSpan_pair]
    exact ⟨s, h.symm⟩
  rwa [vsub_vadd] at h'

/-- If the vector `P -ᵥ Q` is a nonzero vector on the same ray as `R -ᵥ Q`, then `R` lies on
the line through `P` and `Q`. -/
lemma mem_line_of_sameRay_vsub {P Q R : Pt}
    (h : SameRay ℝ (P -ᵥ Q) (R -ᵥ Q)) (hPQ : P -ᵥ Q ≠ 0) : R ∈ line[ℝ, P, Q] := by
  obtain ⟨r, -, hr⟩ := h.exists_nonneg_left hPQ
  have hmem : (R -ᵥ Q) +ᵥ Q ∈ line[ℝ, Q, P] := by
    rw [vadd_left_mem_affineSpan_pair]
    exact ⟨r, hr⟩
  rwa [vsub_vadd, Submission.Obl.angle_aqc_eq_dsa.line_swap] at hmem

end Submission.Obl.image_line_AB

theorem Submission.image_line_AB : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] {A B C D E T Q S : Pt}, ((line[ℝ, A, B]).SSameSide C D ∧ (line[ℝ, A, B]).SSameSide D E) → ((line[ℝ, B, C]).SSameSide D E ∧ (line[ℝ, B, C]).SSameSide E A) → ((line[ℝ, C, D]).SSameSide E A ∧ (line[ℝ, C, D]).SSameSide A B) → ((line[ℝ, D, E]).SSameSide A B ∧ (line[ℝ, D, E]).SSameSide B C) → ((line[ℝ, E, A]).SSameSide B C ∧ (line[ℝ, E, A]).SSameSide C D) → dist B C = dist D E → ((line[ℝ, A, B]).SSameSide T C ∧ (line[ℝ, B, C]).SSameSide T D ∧ (line[ℝ, C, D]).SSameSide T E ∧ (line[ℝ, D, E]).SSameSide T A ∧ (line[ℝ, E, A]).SSameSide T B) → dist T B = dist T D → dist T C = dist T E → (EuclideanGeometry.angle B T C = EuclideanGeometry.angle D T E ∧ EuclideanGeometry.angle T B C = EuclideanGeometry.angle T D E ∧ EuclideanGeometry.angle T C B = EuclideanGeometry.angle T E D) → EuclideanGeometry.angle A B T = EuclideanGeometry.angle T E A → Q ∈ line[ℝ, A, B] → Q ∈ line[ℝ, C, T] → S ∈ line[ℝ, A, E] → S ∈ line[ℝ, D, T] → (line[ℝ, A, T]).SOppSide B E → (line[ℝ, C, T]).SOppSide B D → (line[ℝ, D, T]).SOppSide C E → ∀ (φ : V →ₗ[ℝ] V) (t : ℝ), 0 < t → φ (B -ᵥ T) = E -ᵥ T → φ (C -ᵥ T) = t • (D -ᵥ T) → (∀ x : V, ‖φ x‖ = (dist T E / dist T B) * ‖x‖) → EuclideanGeometry.oangle A B T = EuclideanGeometry.oangle T E A → (∀ x y : V, EuclideanGeometry.o.oangle (φ x) (φ y) = - EuclideanGeometry.o.oangle x y) → ∀ X : Pt, X ∈ line[ℝ, A, B] → (φ (X -ᵥ T) +ᵥ T) ∈ line[ℝ, A, E] := by
  intro V Pt _ _ _ _ _ _ A B C D E T Q S
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    φ t ht hφB hφC hφnorm hang hrev X hX
  -- ## Two non-membership facts from the strict separation hypotheses
  have hT_AB : T ∉ line[ℝ, A, B] := h7.1.left_notMem
  have hT_DE : T ∉ line[ℝ, D, E] := h7.2.2.2.1.left_notMem
  -- ## The direction of `φ (A - B)` is the direction of `A - E`
  have hdir : ∃ c : ℝ, φ (A -ᵥ B) = c • (A -ᵥ E) := by
    by_cases hAE : A -ᵥ E = 0
    · -- ## `A = E`: the angle hypothesis forces `A = B`
      have hzero : EuclideanGeometry.o.oangle (A -ᵥ B) (T -ᵥ B) = 0 := by
        have h := hang
        rw [show EuclideanGeometry.oangle A B T =
            EuclideanGeometry.o.oangle (A -ᵥ B) (T -ᵥ B) from rfl,
          show EuclideanGeometry.oangle T E A =
            EuclideanGeometry.o.oangle (T -ᵥ E) (A -ᵥ E) from rfl,
          hAE, EuclideanGeometry.o.oangle_zero_right] at h
        exact h
      have hsr : SameRay ℝ (A -ᵥ B) (T -ᵥ B) :=
        (EuclideanGeometry.o.oangle_eq_zero_iff_sameRay).mp hzero
      by_cases hAB : A -ᵥ B = 0
      · exact ⟨0, by rw [hAB, map_zero, zero_smul]⟩
      · exact absurd
          (Submission.Obl.image_line_AB.mem_line_of_sameRay_vsub (P := A) (Q := B) (R := T) hsr hAB)
          hT_AB
    · -- ## `A ≠ E`
      by_cases hAB : A -ᵥ B = 0
      · exact ⟨0, by rw [hAB, map_zero, zero_smul]⟩
      · -- ## `E ≠ T`, hence `-(E - T) ≠ 0`
        have he : E -ᵥ T ≠ 0 := by
          rintro h
          have hET : E = T := vsub_eq_zero_iff_eq.mp h
          exact hT_DE (by rw [← hET]; exact right_mem_affineSpan_pair ℝ D E)
        -- ## `φ (A - B) ≠ 0`
        have hx : φ (A -ᵥ B) ≠ 0 := by
          rintro hx0
          have h := hrev (A -ᵥ B) (T -ᵥ B)
          rw [hx0, EuclideanGeometry.o.oangle_zero_left] at h
          have hzero : EuclideanGeometry.o.oangle (A -ᵥ B) (T -ᵥ B) = 0 :=
            neg_eq_zero.mp h.symm
          exact hT_AB
            (Submission.Obl.image_line_AB.mem_line_of_sameRay_vsub (P := A) (Q := B) (R := T)
              ((EuclideanGeometry.o.oangle_eq_zero_iff_sameRay).mp hzero) hAB)
        -- ## The angle `∡(φ (A - B), -(E - T))`
        have hstep1 : EuclideanGeometry.o.oangle (φ (A -ᵥ B)) (-(E -ᵥ T))
            = - EuclideanGeometry.o.oangle (A -ᵥ B) (T -ᵥ B) := by
          have h := hrev (A -ᵥ B) (T -ᵥ B)
          have hφTB : φ (T -ᵥ B) = -(E -ᵥ T) := by
            rw [← neg_vsub_eq_vsub_rev, map_neg, hφB]
          rwa [hφTB] at h
        -- ## `∡ABT = ∡(-(E - T), A - E)`
        have hay : EuclideanGeometry.o.oangle (A -ᵥ B) (T -ᵥ B)
            = EuclideanGeometry.o.oangle (-(E -ᵥ T)) (A -ᵥ E) := by
          have h := hang
          rw [show EuclideanGeometry.oangle A B T =
              EuclideanGeometry.o.oangle (A -ᵥ B) (T -ᵥ B) from rfl,
            show EuclideanGeometry.oangle T E A =
              EuclideanGeometry.o.oangle (T -ᵥ E) (A -ᵥ E) from rfl] at h
          have hTE : T -ᵥ E = -(E -ᵥ T) := by rw [neg_vsub_eq_vsub_rev]
          rw [hTE] at h
          exact h
        -- ## `∡(φ (A - B), -(E - T)) = -∡(-(E - T), A - E)`
        have hstep3 : EuclideanGeometry.o.oangle (φ (A -ᵥ B)) (-(E -ᵥ T))
            = - EuclideanGeometry.o.oangle (-(E -ᵥ T)) (A -ᵥ E) := by
          rw [hstep1, hay]
        -- ## Adding the angle to `A - E` gives zero
        have hsum : EuclideanGeometry.o.oangle (φ (A -ᵥ B)) (A -ᵥ E) = 0 := by
          have hadd := EuclideanGeometry.o.oangle_add (x := φ (A -ᵥ B)) (y := -(E -ᵥ T))
            (z := A -ᵥ E) hx (neg_ne_zero.mpr he) hAE
          rw [hstep3, neg_add_cancel] at hadd
          exact hadd.symm
        have hsr : SameRay ℝ (φ (A -ᵥ B)) (A -ᵥ E) :=
          (EuclideanGeometry.o.oangle_eq_zero_iff_sameRay).mp hsum
        obtain ⟨c, -, hc⟩ := hsr.exists_nonneg_right hAE
        exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hdir
  -- ## The image of a general point of the line `AB`
  obtain ⟨r, hr⟩ :=
    Submission.Obl.order_dichotomy.exists_smul_vsub_of_mem_line (p₁ := A) (p₂ := B) hX
  have hφBA : φ (B -ᵥ A) = -(c • (A -ᵥ E)) := by
    rw [← neg_vsub_eq_vsub_rev, map_neg, hc]
  have hφAT : φ (A -ᵥ T) = c • (A -ᵥ E) + (E -ᵥ T) := by
    rw [← vsub_add_vsub_cancel (p₁ := A) (p₂ := B) (p₃ := T), map_add, hc, hφB]
  have hXv : X -ᵥ T = r • (B -ᵥ A) + (A -ᵥ T) := by
    rw [hr, vsub_add_vsub_cancel (p₁ := X) (p₂ := A) (p₃ := T)]
  have hφX : φ (X -ᵥ T) = (c - r * c) • (A -ᵥ E) + (E -ᵥ T) := by
    rw [hXv, map_add, map_smul, hφBA, hφAT]
    have h1 : r • (-(c • (A -ᵥ E))) = -((r * c) • (A -ᵥ E)) := by
      rw [smul_neg, smul_smul]
    rw [h1, sub_smul]
    abel
  have hvsub : (φ (X -ᵥ T) +ᵥ T) -ᵥ E = (c - r * c) • (A -ᵥ E) := by
    rw [vadd_vsub_assoc, hφX]
    rw [show T -ᵥ E = -(E -ᵥ T) from by rw [neg_vsub_eq_vsub_rev]]
    abel
  have hmem : φ (X -ᵥ T) +ᵥ T ∈ line[ℝ, E, A] :=
    Submission.Obl.image_line_AB.mem_line_of_vsub_eq_smul (p₁ := E) (p₂ := A) hvsub
  rwa [Submission.Obl.angle_aqc_eq_dsa.line_swap] at hmem
