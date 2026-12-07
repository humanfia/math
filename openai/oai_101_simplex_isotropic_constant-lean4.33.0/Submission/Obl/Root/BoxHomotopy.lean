import Submission.Obl.Root.BoxStokes

/-! Integral homotopy invariance, obtained from closed forms and box Stokes. -/

open Set MeasureTheory
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.BoxHomotopy

open BoxStokes

variable {n : ℕ}

/-- The coordinate volume form. -/
noncomputable def coordinateVolume (n : ℕ) : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  { Matrix.detRowAlternating with cont := continuous_id.matrix_det }

/-- The density of the pullback of a weighted coordinate volume form. -/
noncomputable def pullbackDensity (ρ : (Fin n → ℝ) → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  ρ (f x) * (coordinateVolume n).compContinuousLinearMap (fderiv ℝ f x) coordinateVector

/-- An integral representative of local degree; no regular-value choice is needed. -/
noncomputable def degreeIntegral (ρ : (Fin n → ℝ) → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (a b : Fin n → ℝ) : ℝ :=
  ∫ x in Icc a b, pullbackDensity ρ f x

private theorem cons_zero_coordinateVector (i : Fin n) :
    Fin.cons 0 (coordinateVector i) = coordinateVector i.succ := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [coordinateVector, Pi.single_apply]
  · simp [coordinateVector, Pi.single_apply]

/-- The pullback coefficient on a time face is the coefficient of the sliced map. -/
theorem time_face_coefficient
    (ω : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    {H : (Fin (n+1) → ℝ) → (Fin n → ℝ)} (hH : Differentiable ℝ H)
    (t : ℝ) (x : Fin n → ℝ) :
    (ω (H (Fin.cons (α := fun _ : Fin (n+1) => ℝ) t x))).compContinuousLinearMap (fderiv ℝ H (Fin.cons (α := fun _ : Fin (n+1) => ℝ) t x))
      (fun i => coordinateVector i.succ) =
    (ω (H (Fin.cons (α := fun _ : Fin (n+1) => ℝ) t x))).compContinuousLinearMap
      (fderiv ℝ (fun y => H (Fin.cons (α := fun _ : Fin (n+1) => ℝ) t y)) x) coordinateVector := by
  have hs := (hasFDerivAt_const (𝕜 := ℝ) t x).finCons
    (F' := fun _ : Fin (n+1) => ℝ) (hasFDerivAt_id (𝕜 := ℝ) x)
  have hd := (hH (Fin.cons (α := fun _ : Fin (n+1) => ℝ) t x)).hasFDerivAt.comp x hs
  dsimp only [Function.comp_def] at hd
  rw [hd.fderiv]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, ContinuousLinearMap.comp_apply]
  congr 1
  funext i
  congr 1
  exact (cons_zero_coordinateVector i).symm

/-- The weighted Jacobian integral is unchanged by a smooth homotopy whose side
faces avoid the support of the weight. -/
theorem degreeIntegral_eq_of_smooth_homotopy
    {ρ : (Fin n → ℝ) → ℝ} (hρ : Differentiable ℝ ρ)
    {H : (Fin (n+1) → ℝ) → (Fin n → ℝ)} (hH : ContDiff ℝ 2 H)
    (a b : Fin n → ℝ) (hab : a ≤ b)
    (hside : ∀ i : Fin (n+1), i ≠ 0 →
      ∀ x ∈ Icc ((Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 a) ∘ i.succAbove) ((Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 b) ∘ i.succAbove),
        ρ (H (i.insertNth ((Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 a) i) x)) = 0 ∧
        ρ (H (i.insertNth ((Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 b) i) x)) = 0) :
    degreeIntegral ρ (fun x => H (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 x)) a b =
      degreeIntegral ρ (fun x => H (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 x)) a b := by
  let ω := fun y => ρ y • coordinateVolume n
  have hω : Differentiable ℝ ω := hρ.smul_const _
  have h := integral_time_faces_eq hω hH (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 a) (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 b)
    (Fin.cons_le_cons.mpr ⟨zero_le_one, hab⟩)
    (fun i hi x hx => ⟨by simp [ω, (hside i hi x hx).1],
      by simp [ω, (hside i hi x hx).2]⟩)
  simp only [Function.comp_def, Fin.cons_succ, Fin.cons_zero] at h
  simp_rw [time_face_coefficient ω (hH.differentiable (by norm_num))] at h
  exact h

/-- For the identity map, the degree integral is just the mass of the weight. -/
theorem degreeIntegral_id (ρ : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    degreeIntegral ρ id a b = ∫ x in Icc a b, ρ x := by
  unfold degreeIntegral pullbackDensity
  congr 1
  funext x
  rw [fderiv_id]
  change ρ x * Matrix.det (fun i j : Fin n => coordinateVector i j) = ρ x
  have he : (fun i j : Fin n => coordinateVector i j) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [coordinateVector, Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [he, Matrix.det_one, mul_one]

/-- If the map misses the weight's support, its degree integral vanishes. -/
theorem degreeIntegral_eq_zero_of_weight_zero
    {ρ : (Fin n → ℝ) → ℝ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {a b : Fin n → ℝ}
    (h : ∀ x ∈ Icc a b, ρ (f x) = 0) : degreeIntegral ρ f a b = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  simp [pullbackDensity, h x hx]

end Submission.Obl.Root.BoxHomotopy
