import Mathlib

namespace Submission.Obl.SphereFlow__PIC2__flat_extension_model

open scoped ComplexConjugate

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def realBilin (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun x := {
    toFun := fun y => (B x y).re
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

@[simp] theorem realBilin_apply (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (x y : E) :
    realBilin B x y = (B x y).re := rfl

variable [FiniteDimensional ℂ E]

noncomputable def realBilinContinuous (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (realBilin B))

@[simp] theorem realBilinContinuous_apply (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (x y : E) :
    realBilinContinuous B x y = (B x y).re := rfl

/-- A unit Takagi vector for a symmetric complex bilinear form. -/
theorem exists_takagi_vector [Nontrivial E]
    (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (hB : ∀ x y, B x y = B y x) :
    ∃ (u : E) (r : ℝ), ‖u‖ = 1 ∧ ∀ v : E, B u v = (r : ℂ) * inner ℂ u v := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let T : E →ₗ[ℝ] E :=
    (InnerProductSpace.continuousLinearMapOfBilin (realBilinContinuous B)).toLinearMap
  have hT_apply (x y : E) : inner ℝ (T x) y = (B x y).re := by
    exact InnerProductSpace.continuousLinearMapOfBilin_apply _ _ _
  have hT : T.IsSymmetric := by
    intro x y
    rw [hT_apply, real_inner_comm, hT_apply, hB]
  let i : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos⟩
  let u := hT.eigenvectorBasis rfl i
  let r := hT.eigenvalues rfl i
  have hu : ‖u‖ = 1 := (hT.eigenvectorBasis rfl).orthonormal.norm_eq_one i
  have heig : T u = r • u := hT.apply_eigenvectorBasis rfl i
  have hre (v : E) : (B u v).re = r * (inner ℂ u v).re := by
    rw [← hT_apply, heig, real_inner_smul_left, real_inner_eq_re_inner]
    rfl
  refine ⟨u, r, hu, ?_⟩
  intro v
  apply Complex.ext
  · simpa using hre v
  · have h := hre (Complex.I • v)
    simp only [map_smul, inner_smul_right, smul_eq_mul, Complex.I_mul_re] at h
    simpa using h

theorem exists_nonneg_takagi_vector [Nontrivial E]
    (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (hB : ∀ x y, B x y = B y x) :
    ∃ (u : E) (r : ℝ), 0 ≤ r ∧ ‖u‖ = 1 ∧
      ∀ v : E, B u v = (r : ℂ) * inner ℂ u v := by
  obtain ⟨u, r, hu, hur⟩ := exists_takagi_vector B hB
  by_cases hr : 0 ≤ r
  · exact ⟨u, r, hr, hu, hur⟩
  refine ⟨Complex.I • u, -r, by linarith, by simp [norm_smul, hu], ?_⟩
  intro v
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hur, inner_smul_left,
    Complex.ofReal_neg, map_neg, Complex.conj_I]
  ring

/-- Simultaneous Hermitian orthogonality and bilinear diagonalization in dimension at most two. -/
theorem exists_takagi_pair_nonneg (hdim : Module.finrank ℂ E ≤ 2)
    (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (hB : ∀ x y, B x y = B y x) :
    ∃ u v : E, (∀ x : E, ∃ a b : ℂ, a • u + b • v = x) ∧
      inner ℂ u v = 0 ∧ B u v = 0 ∧ (B u u).im = 0 ∧ (B v v).im = 0 ∧
      0 ≤ (B u u).re ∧ 0 ≤ (B v v).re := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · letI := hE
    refine ⟨0, 0, ?_, by simp, by simp, by simp, by simp, by simp, by simp⟩
    intro x
    exact ⟨0, 0, by simp [Subsingleton.elim x 0]⟩
  letI := hE
  obtain ⟨u, r, hr, hu, hur⟩ := exists_nonneg_takagi_vector B hB
  have hu0 : u ≠ 0 := by intro hz; simpa [hz] using hu
  have huu : (B u u).im = 0 := by
    rw [hur, inner_self_eq_norm_sq_to_K, hu]
    simp
  have huu_nonneg : 0 ≤ (B u u).re := by
    rw [hur, inner_self_eq_norm_sq_to_K, hu]
    simpa using hr
  let K : Submodule ℂ E := (Submodule.span ℂ {u})ᗮ
  have hdimK : Module.finrank ℂ K ≤ 1 := by
    have h := (Submodule.span ℂ {u}).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu0] at h
    dsimp [K]
    omega
  have hK : ∃ v : E, v ∈ K ∧ K = Submodule.span ℂ {v} ∧ (B v v).im = 0 ∧ 0 ≤ (B v v).re := by
    rcases subsingleton_or_nontrivial K with hK | hK
    · letI := hK
      have hbot : K = ⊥ := Submodule.subsingleton_iff_eq_bot.mp hK
      exact ⟨0, K.zero_mem, by simpa using hbot, by simp, by simp⟩
    · letI := hK
      have hd : Module.finrank ℂ K = 1 := by
        have hp := Module.finrank_pos (R := ℂ) (M := K)
        omega
      let B' := B.compl₁₂ K.subtype K.subtype
      obtain ⟨v, s, hs, hv, hvr⟩ := exists_nonneg_takagi_vector B' (fun x y => hB x y)
      have hv0 : (v : E) ≠ 0 := by
        intro hz
        have : v = 0 := Subtype.ext hz
        simpa [this] using hv
      refine ⟨v, v.property, eq_span_singleton_of_mem_of_finrank_eq_one hd v.property hv0, ?_⟩
      change (B' v v).im = 0 ∧ 0 ≤ (B' v v).re
      rw [hvr, inner_self_eq_norm_sq_to_K, hv]
      simpa using hs
  obtain ⟨v, hvK, hKv, hvv, hvv_nonneg⟩ := hK
  have huv : inner ℂ u v = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hvK
  refine ⟨u, v, ?_, huv, by simp [hur, huv], huu, hvv, huu_nonneg, hvv_nonneg⟩
  intro x
  apply Submodule.mem_span_pair.mp
  rw [Submodule.span_insert, ← hKv]
  have h := (Submodule.span ℂ {u}).sup_orthogonal_of_hasOrthogonalProjection
  rw [h]
  exact Submodule.mem_top

end

end Submission.Obl.SphereFlow__PIC2__flat_extension_model
