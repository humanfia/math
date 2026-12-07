/- Adapted from the same proof tree, o084/x0245 at f32046e90a3ff8a7d45f4e1f0b86209debe219ba. -/
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LinAlg

/-!
# Metric traces of bilinear forms: orthonormal frames, anisotropy, two-point comparison
-/

open Finset

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A positive definite symmetric bilinear form has an orthonormal frame. -/
theorem exists_orthonormal_of_posDef {n : ℕ} (hn : Module.finrank ℝ E = n)
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hGs : ∀ v w, G v w = G w v) (hGp : ∀ v, v ≠ 0 → 0 < G v v) :
    ∃ e : Fin n → E, ∀ i j, G (e i) (e j) = if i = j then 1 else 0 := by
  subst hn
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := G) ⟨hGs⟩
  have hvpos : ∀ i, 0 < G (v i) (v i) := fun i => hGp _ (v.ne_zero i)
  refine ⟨fun i => (Real.sqrt (G (v i) (v i)))⁻¹ • v i, fun i j => ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hvpos i).le, inv_mul_cancel₀ (hvpos i).ne']
  · have h0 : G (v i) (v j) = 0 := hv hij
    rw [h0, mul_zero, mul_zero]

set_option linter.unusedVariables false in
/-- The metric trace of a bilinear form is the sum of its values on an orthonormal frame.
(The symmetry hypothesis `hGs` is not needed: orthonormality alone makes `e` a basis with Gram
matrix `1`.) -/
theorem traceForm_eq_sum_orthonormal {n : ℕ} (hn : Module.finrank ℝ E = n)
    (b : Module.Basis (Fin n) ℝ E) (G B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hGs : ∀ v w, G v w = G w v)
    (e : Fin n → E) (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0) :
    traceForm b (fun v w => G v w) (fun v w => B v w) = ∑ i, B (e i) (e i) := by
  classical
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h := congrArg (G (e j)) hg
    simpa [map_sum, map_smul, he] using h
  let e' : Module.Basis (Fin n) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank' e hli (by simp [hn])
  have he' : ⇑e' = e := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hgram : (Matrix.of fun a c => G (e' a) (e' c)) = 1 := by
    ext a c
    simp [he', he, Matrix.one_apply]
  have hdet : (Matrix.of fun a c => G (e' a) (e' c)).det ≠ 0 := by
    rw [hgram]; simp
  have h1 : traceForm b (fun v w => G v w) (fun v w => B v w) =
      traceForm e' (fun v w => G v w) (fun v w => B v w) :=
    (traceForm_eq_basis e' b G B hdet).symm
  have h2 : traceForm e' (fun v w => G v w) (fun v w => B v w) =
      ∑ i, ∑ j, (Matrix.of fun a c => G (e' a) (e' c))⁻¹ i j * B (e' i) (e' j) := rfl
  rw [h1, h2, hgram, inv_one]
  simp [Matrix.one_apply, he']

/-- Two-sided bounds for a bilinear form from an anisotropy bound on unit vectors: its values
are within `D` of the average `traceForm / n`. -/
theorem form_bounds_of_aniso {n : ℕ} (hn : Module.finrank ℝ E = n) (hn0 : 0 < n)
    (b : Module.Basis (Fin n) ℝ E) (G B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hGs : ∀ v w, G v w = G w v)
    (hGp : ∀ v, v ≠ 0 → 0 < G v v) (D : ℝ)
    (haniso : ∀ v w, G v v = 1 → G w w = 1 → |B v v - B w w| ≤ D) (v : E) :
    B v v ≤ (traceForm b (fun v w => G v w) (fun v w => B v w) / n + D) * G v v ∧
      (traceForm b (fun v w => G v w) (fun v w => B v w) / n - D) * G v v ≤ B v v := by
  obtain ⟨e, he⟩ := exists_orthonormal_of_posDef hn G hGs hGp
  rw [traceForm_eq_sum_orthonormal hn b G B hGs e he]
  by_cases hv : v = 0
  · subst hv
    simp
  have hpos : 0 < G v v := hGp v hv
  have hs0 : 0 < Real.sqrt (G v v) := Real.sqrt_pos.mpr hpos
  have hss : Real.sqrt (G v v) * Real.sqrt (G v v) = G v v := Real.mul_self_sqrt hpos.le
  set s := Real.sqrt (G v v) with hs
  set u := s⁻¹ • v with hu
  have hGu : G u u = 1 := by
    simp only [hu, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, hss, inv_mul_cancel₀ hpos.ne']
  have hBu : B v v = G v v * B u u := by
    simp only [hu, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← hss]
    field_simp
  have hb : ∀ i, |B u u - B (e i) (e i)| ≤ D := fun i =>
    haniso u (e i) hGu (by rw [he]; simp)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hup : ∑ i, B (e i) (e i) ≤ n * (B u u + D) := by
    calc ∑ i, B (e i) (e i) ≤ ∑ _i : Fin n, (B u u + D) :=
          Finset.sum_le_sum fun i _ => by linarith [(abs_le.mp (hb i)).1]
      _ = n * (B u u + D) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlow : n * (B u u - D) ≤ ∑ i, B (e i) (e i) := by
    calc (n : ℝ) * (B u u - D) = ∑ _i : Fin n, (B u u - D) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i, B (e i) (e i) :=
          Finset.sum_le_sum fun i _ => by linarith [(abs_le.mp (hb i)).2]
  have h1 : B u u - D ≤ (∑ i, B (e i) (e i)) / n := by
    rw [le_div_iff₀ hnR]; linarith
  have h2 : (∑ i, B (e i) (e i)) / n ≤ B u u + D := by
    rw [div_le_iff₀ hnR]; linarith
  rw [hBu]
  constructor
  · calc G v v * B u u ≤ G v v * ((∑ i, B (e i) (e i)) / n + D) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos.le
      _ = ((∑ i, B (e i) (e i)) / n + D) * G v v := mul_comm _ _
  · calc ((∑ i, B (e i) (e i)) / n - D) * G v v = G v v * ((∑ i, B (e i) (e i)) / n - D) :=
          mul_comm _ _
      _ ≤ G v v * B u u := mul_le_mul_of_nonneg_left (by linarith) hpos.le

/-- Two metrics, two forms: if every `G₁`-unit value of `B₁` is within `D` of every `G₂`-unit
value of `B₂`, the traces differ by at most `n * D`. -/
theorem abs_traceForm_sub_le {n : ℕ} (hn : Module.finrank ℝ E = n)
    (b : Module.Basis (Fin n) ℝ E) (G₁ G₂ B₁ B₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hG₁s : ∀ v w, G₁ v w = G₁ w v) (hG₁p : ∀ v, v ≠ 0 → 0 < G₁ v v)
    (hG₂s : ∀ v w, G₂ v w = G₂ w v) (hG₂p : ∀ v, v ≠ 0 → 0 < G₂ v v) (D : ℝ)
    (h : ∀ v w, G₁ v v = 1 → G₂ w w = 1 → |B₁ v v - B₂ w w| ≤ D) :
    |traceForm b (fun v w => G₁ v w) (fun v w => B₁ v w) -
        traceForm b (fun v w => G₂ v w) (fun v w => B₂ v w)| ≤ n * D := by
  obtain ⟨e, he⟩ := exists_orthonormal_of_posDef hn G₁ hG₁s hG₁p
  obtain ⟨f, hf⟩ := exists_orthonormal_of_posDef hn G₂ hG₂s hG₂p
  rw [traceForm_eq_sum_orthonormal hn b G₁ B₁ hG₁s e he,
    traceForm_eq_sum_orthonormal hn b G₂ B₂ hG₂s f hf, ← Finset.sum_sub_distrib]
  calc |∑ i, (B₁ (e i) (e i) - B₂ (f i) (f i))|
      ≤ ∑ i, |B₁ (e i) (e i) - B₂ (f i) (f i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, D :=
        Finset.sum_le_sum fun i _ => h _ _ (by rw [he]; simp) (by rw [hf]; simp)
    _ = n * D := by simp

/-- The trace inequality `tr (P A P A) ≤ λ tr (P A)` for `P = G⁻¹`, when `A ≤ λ G` as quadratic
forms. -/
theorem sum_sq_le_mul_trace {n : ℕ} (G A : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (hA : A.PosDef) (lam : ℝ)
    (hlam : ∀ c : Fin n → ℝ, ∑ i, ∑ j, c i * c j * A i j ≤ lam * ∑ i, ∑ j, c i * c j * G i j) :
    ∑ i, ∑ j, ∑ a, ∑ c, G⁻¹ i a * G⁻¹ j c * A i j * A a c ≤ lam * ∑ j, ∑ k, G⁻¹ j k * A j k := by
  classical
  set P := G⁻¹ with hPdef
  have hP : P.PosDef := hG.inv
  have hGP : G * P = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  have hAt : A.transpose = A := by
    have h := hA.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hZ : (P * A * P.transpose).PosDef := by
    have h := hA.mul_mul_conjTranspose_same (B := P)
      (Matrix.vecMul_injective_iff_isUnit.mpr hP.isUnit)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hY : ∀ c : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * (lam * G i j - A i j) := by
    intro c
    have h := hlam c
    have e : ∑ i, ∑ j, c i * c j * (lam * G i j - A i j) =
        lam * ∑ i, ∑ j, c i * c j * G i j - ∑ i, ∑ j, c i * c j * A i j := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    linarith
  have key := sum_mul_nonneg_of_posDef (P * A * P.transpose) (fun i j => lam * G i j - A i j)
    hZ hY
  have hfrob : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      ∑ i, ∑ j, X i j * Y i j = Matrix.trace (X * Y.transpose) := by
    intro X Y
    simp [Matrix.trace, Matrix.mul_apply]
  have h1 : ∑ i, ∑ j, (P * A * P.transpose) i j * A i j =
      ∑ i, ∑ j, ∑ a, ∑ c, P i a * P j c * A i j * A a c := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have h2 : ∑ i, ∑ j, (P * A * P.transpose) i j * G i j = ∑ j, ∑ k, P j k * A j k := by
    rw [hfrob, hfrob, hAt, Matrix.mul_assoc, ← Matrix.transpose_mul, hGP, Matrix.transpose_one,
      Matrix.mul_one]
  have h3 : ∑ i, ∑ j, (P * A * P.transpose) i j * (lam * G i j - A i j) =
      lam * ∑ i, ∑ j, (P * A * P.transpose) i j * G i j -
        ∑ i, ∑ j, (P * A * P.transpose) i j * A i j := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have key' : 0 ≤ ∑ i, ∑ j, (P * A * P.transpose) i j * (lam * G i j - A i j) := key
  rw [h3, h1, h2] at key'
  linarith

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
