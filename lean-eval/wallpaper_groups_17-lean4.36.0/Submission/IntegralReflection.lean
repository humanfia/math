import Submission.IntegralPointGroup

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- The split integral reflection, whose eigendirections form an integral basis. -/
def splitIntegralReflectionMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; 0, -1]

/--
The nonsplit integral reflection.  Its two integral eigendirections generate
an index-two sublattice.
-/
def nonsplitIntegralReflectionMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; 0, -1]

private theorem integralReflection_normalForm_of_fixedVector
    (A : GL (Fin 2) ℤ)
    (htrace : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 0)
    (u₀ u₁ : ℤ) (hu : u₀ ≠ 0 ∨ u₁ ≠ 0)
    (hfix :
      (A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![u₀, u₁] =
        ![u₀, u₁]) :
    ∃ γ : SL(2, ℤ),
      (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
            (A : Matrix (Fin 2) (Fin 2) ℤ) * γ =
          splitIntegralReflectionMatrix ∨
        (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
            (A : Matrix (Fin 2) (Fin 2) ℤ) * γ =
          nonsplitIntegralReflectionMatrix := by
  have hgcdPos : 0 < Int.gcd u₀ u₁ := by
    apply Nat.pos_of_ne_zero
    intro hgcd
    have hz : u₀ = 0 ∧ u₁ = 0 :=
      Int.gcd_eq_zero_iff.mp hgcd
    exact hu.elim (fun h => h hz.1) (fun h => h hz.2)
  obtain ⟨x, y, hxy, hu₀, hu₁⟩ :=
    Int.exists_gcd_one hgcdPos
  let p : ℤ := Int.gcdA x y
  let q : ℤ := Int.gcdB x y
  have hpq : x * p + y * q = 1 := by
    have hbezout := Int.gcd_eq_gcd_ab x y
    rw [hxy] at hbezout
    simpa [p, q, add_comm, mul_comm] using hbezout.symm
  let P : SL(2, ℤ) :=
    ⟨!![x, -q; y, p], by
      rw [Matrix.det_fin_two]
      simpa [sub_eq_add_neg, mul_comm] using hpq⟩
  have hgcdNe : (Int.gcd u₀ u₁ : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hgcdPos)
  let g : ℤ := Int.gcd u₀ u₁
  have hgNe : g ≠ 0 := by
    simpa only [g] using hgcdNe
  have hu₀g : u₀ = x * g := by
    simpa only [g] using hu₀
  have hu₁g : u₁ = y * g := by
    simpa only [g] using hu₁
  have hfixPrimitive :
      (A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![x, y] = ![x, y] := by
    ext i
    fin_cases i
    · have h := congrFun hfix 0
      simp [Matrix.mulVec_fin_two] at h ⊢
      rw [hu₀g, hu₁g] at h
      apply mul_left_cancel₀ hgNe
      calc
        g *
              ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * x +
                (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * y) =
            (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 *
                (x * g) +
              (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 *
                (y * g) := by ring
        _ = x * g := h
        _ = g * x := by ring
    · have h := congrFun hfix 1
      simp [Matrix.mulVec_fin_two] at h ⊢
      rw [hu₀g, hu₁g] at h
      apply mul_left_cancel₀ hgNe
      calc
        g *
              ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * x +
                (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * y) =
            (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 *
                (x * g) +
              (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 *
                (y * g) := by ring
        _ = y * g := h
        _ = g * y := by ring
  let e₀ : Fin 2 → ℤ := ![1, 0]
  have hPcol :
      (P : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ e₀ = ![x, y] := by
    ext i
    fin_cases i <;>
      simp [P, e₀]
  let C : Matrix (Fin 2) (Fin 2) ℤ :=
    (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
      (A : Matrix (Fin 2) (Fin 2) ℤ) * P
  have hCfix : C *ᵥ e₀ = e₀ := by
    calc
      C *ᵥ e₀ =
          (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
            ((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
              ((P : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ e₀)) := by
            dsimp [C]
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ =
          (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
            ((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![x, y]) := by
            rw [hPcol]
      _ = (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![x, y] := by
            rw [hfixPrimitive]
      _ =
          (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
            ((P : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ e₀) := by
            rw [hPcol]
      _ =
          ((↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
            (P : Matrix (Fin 2) (Fin 2) ℤ)) *ᵥ e₀ := by
            rw [Matrix.mulVec_mulVec]
      _ = e₀ := by
            rw [← Matrix.SpecialLinearGroup.coe_mul]
            have hcancel : P⁻¹ * P = 1 := by group
            rw [hcancel, Matrix.SpecialLinearGroup.coe_one]
            simp
  have htraceC : C.trace = 0 := by
    calc
      C.trace =
          Matrix.trace
            ((P : Matrix (Fin 2) (Fin 2) ℤ) *
              (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
                (A : Matrix (Fin 2) (Fin 2) ℤ)) := by
            exact Matrix.trace_mul_cycle
              (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)
              (A : Matrix (Fin 2) (Fin 2) ℤ)
              (P : Matrix (Fin 2) (Fin 2) ℤ)
      _ = (A : Matrix (Fin 2) (Fin 2) ℤ).trace := by
            rw [← Matrix.SpecialLinearGroup.coe_mul]
            have hcancel : P * P⁻¹ = 1 := by group
            rw [hcancel, Matrix.SpecialLinearGroup.coe_one, one_mul]
      _ = 0 := htrace
  have hC₀₀ : C 0 0 = 1 := by
    have h := congrFun hCfix 0
    simpa [e₀, Matrix.mulVec_fin_two] using h
  have hC₁₀ : C 1 0 = 0 := by
    have h := congrFun hCfix 1
    simpa [e₀, Matrix.mulVec_fin_two] using h
  have hC₁₁ : C 1 1 = -1 := by
    rw [Matrix.trace_fin_two, hC₀₀] at htraceC
    omega
  let k : ℤ := C 0 1
  have hC :
      C = !![1, k; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [k, hC₀₀, hC₁₀, hC₁₁]
  obtain ⟨n, hn | hn⟩ := Int.even_or_odd' k
  · let Q : SL(2, ℤ) :=
      ⟨!![1, -n; 0, 1], by
        simp [Matrix.det_fin_two]⟩
    refine ⟨P * Q, Or.inl ?_⟩
    calc
      (↑(P * Q)⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
            (A : Matrix (Fin 2) (Fin 2) ℤ) * (P * Q) =
          (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * C * Q := by
            simp only [_root_.mul_inv_rev,
              Matrix.SpecialLinearGroup.coe_mul]
            dsimp [C]
            noncomm_ring
      _ = splitIntegralReflectionMatrix := by
            rw [hC, Matrix.SpecialLinearGroup.coe_inv]
            ext i j
            fin_cases i <;> fin_cases j <;>
              (simp [Q, splitIntegralReflectionMatrix, Matrix.mul_apply,
                Fin.sum_univ_two, hn, Matrix.adjugate_fin_two_of]; try ring)
  · let Q : SL(2, ℤ) :=
      ⟨!![1, -n; 0, 1], by
        simp [Matrix.det_fin_two]⟩
    refine ⟨P * Q, Or.inr ?_⟩
    calc
      (↑(P * Q)⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
            (A : Matrix (Fin 2) (Fin 2) ℤ) * (P * Q) =
          (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * C * Q := by
            simp only [_root_.mul_inv_rev,
              Matrix.SpecialLinearGroup.coe_mul]
            dsimp [C]
            noncomm_ring
      _ = nonsplitIntegralReflectionMatrix := by
            rw [hC, Matrix.SpecialLinearGroup.coe_inv]
            ext i j
            fin_cases i <;> fin_cases j <;>
              (simp [Q, nonsplitIntegralReflectionMatrix, Matrix.mul_apply,
                Fin.sum_univ_two, hn, Matrix.adjugate_fin_two_of]; try ring)

/--
Every trace-zero, determinant-minus-one integral `2 × 2` matrix is integrally
conjugate to one of the split or nonsplit reflection shapes.  (The theorem
records existence; parity of the off-diagonal entry separates the two shapes.)
-/
theorem integralReflection_exists_normalForm
    (A : GL (Fin 2) ℤ)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = -1)
    (htrace : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 0) :
    ∃ γ : SL(2, ℤ),
      (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
            (A : Matrix (Fin 2) (Fin 2) ℤ) * γ =
          splitIntegralReflectionMatrix ∨
        (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
            (A : Matrix (Fin 2) (Fin 2) ℤ) * γ =
          nonsplitIntegralReflectionMatrix := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := A
  let a : ℤ := M 0 0
  let b : ℤ := M 0 1
  let c : ℤ := M 1 0
  let d : ℤ := M 1 1
  have hdet' : a * d - b * c = -1 := by
    simpa [M, a, b, c, d, Matrix.det_fin_two] using hdet
  have htrace' : a + d = 0 := by
    simpa [M, a, d, Matrix.trace_fin_two] using htrace
  have hd : d = -a := by omega
  have hquad : a * a + b * c = 1 := by
    rw [hd] at hdet'
    nlinarith [hdet']
  by_cases hdegenerate : 1 + a = 0 ∧ c = 0
  · have ha : a = -1 := by omega
    have hnonzero : b ≠ 0 ∨ 1 - a ≠ 0 := by
      right
      omega
    have hfix :
        M *ᵥ ![b, 1 - a] = ![b, 1 - a] := by
      ext i
      fin_cases i
      · simp only [Matrix.mulVec_fin_two]
        change a * b + b * (1 - a) = b
        ring
      · simp only [Matrix.mulVec_fin_two]
        change c * b + d * (1 - a) = 1 - a
        rw [hdegenerate.2, hd, ha]
        norm_num
    exact
      integralReflection_normalForm_of_fixedVector A htrace
        b (1 - a) hnonzero hfix
  · have hnonzero : 1 + a ≠ 0 ∨ c ≠ 0 := by
      exact not_and_or.mp hdegenerate
    have hfix :
        M *ᵥ ![1 + a, c] = ![1 + a, c] := by
      ext i
      fin_cases i
      · simp only [Matrix.mulVec_fin_two]
        change a * (1 + a) + b * c = 1 + a
        nlinarith [hquad]
      · simp only [Matrix.mulVec_fin_two]
        change c * (1 + a) + d * c = c
        rw [hd]
        ring
    exact
      integralReflection_normalForm_of_fixedVector A htrace
        (1 + a) c hnonzero hfix

/--
The integral trace of a normalized orientation-reversing point-group element
is zero.
-/
theorem normalizedIntegralPointGroupHom_trace_zero_of_det_eq_neg_one
    (G : LeanEval.Geometry.WallpaperGroupsProblem.CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range)
    (hdet :
      LinearMap.det (A.1 : E 2 →ₗ[ℝ] E 2) = -1) :
    (↑(normalizedIntegralPointGroupHom G A) :
        Matrix (Fin 2) (Fin 2) ℤ).trace = 0 := by
  let B : (isometricLinearPartHom G).range :=
    (isometricPointGroupEquivNormalized G).symm A
  have hBA : isometricPointGroupEquivNormalized G B = A :=
    (isometricPointGroupEquivNormalized G).apply_symm_apply A
  have hdetTransfer := isometricToNormalizedPointGroup_det G B
  rw [hBA] at hdetTransfer
  have hdetB :
      LinearMap.det
          (B.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = -1 :=
    hdetTransfer.symm.trans hdet
  have htraceB :
      LinearMap.trace ℝ (E 2)
          (B.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = 0 :=
    linearIsometry_trace_eq_zero_of_det_eq_neg_one B.1 hdetB
  have htraceTransfer := isometricToNormalizedPointGroup_trace G B
  rw [hBA] at htraceTransfer
  have htraceA :
      LinearMap.trace ℝ (E 2)
          (A.1 : E 2 →ₗ[ℝ] E 2) = 0 :=
    htraceTransfer.trans htraceB
  have hcast := normalizedIntegralPointGroupHom_trace_cast G A
  rw [htraceA] at hcast
  exact_mod_cast hcast

/--
The integral determinant of a normalized orientation-reversing point-group
element is `-1`.
-/
theorem normalizedIntegralPointGroupHom_det_eq_neg_one
    (G : LeanEval.Geometry.WallpaperGroupsProblem.CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range)
    (hdet :
      LinearMap.det (A.1 : E 2 →ₗ[ℝ] E 2) = -1) :
    (↑(normalizedIntegralPointGroupHom G A) :
        Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  have hcast := normalizedIntegralPointGroupHom_det_cast G A
  rw [hdet] at hcast
  have hunit :
      ((Matrix.GeneralLinearGroup.det
        (normalizedIntegralPointGroupHom G A) : ℤˣ) : ℤ) = -1 := by
    exact_mod_cast hcast
  simpa using hunit

/--
Every normalized orientation-reversing point-group element has one of the two
integral reflection normal forms after an `SL(2, ℤ)` basis change.
-/
theorem normalizedPointGroup_reflection_exists_integralNormalForm
    (G : LeanEval.Geometry.WallpaperGroupsProblem.CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range)
    (hdet :
      LinearMap.det (A.1 : E 2 →ₗ[ℝ] E 2) = -1) :
    ∃ γ : SL(2, ℤ),
      (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
            (↑(normalizedIntegralPointGroupHom G A) :
              Matrix (Fin 2) (Fin 2) ℤ) * γ =
          splitIntegralReflectionMatrix ∨
        (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
            (↑(normalizedIntegralPointGroupHom G A) :
              Matrix (Fin 2) (Fin 2) ℤ) * γ =
          nonsplitIntegralReflectionMatrix := by
  exact
    integralReflection_exists_normalForm
      (normalizedIntegralPointGroupHom G A)
      (normalizedIntegralPointGroupHom_det_eq_neg_one G A hdet)
      (normalizedIntegralPointGroupHom_trace_zero_of_det_eq_neg_one
        G A hdet)

end

end Submission.Catalogue
