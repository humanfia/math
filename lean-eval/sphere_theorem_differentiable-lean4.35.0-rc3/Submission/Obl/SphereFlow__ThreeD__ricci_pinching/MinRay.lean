import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Defs

/-!
# Minimal Rayleigh quotients and change of basis

* `minRay A G`: the minimal Rayleigh quotient `inf_{c ≠ 0} A(c,c) / G(c,c)` of a symmetric
  matrix `A` with respect to a positive definite `G`; it is attained on `G(c,c) = 1`, bounds
  `A` from below, and depends continuously on `(A, G)`.
* Basis independence: for bilinear forms on a finite-dimensional space, the minimal Rayleigh
  quotient, the metric trace `trOf` and the squared norm `sqOf` computed in a basis do not
  depend on the basis.
-/

namespace Submission.Obl.SphereFlow__ThreeD__ricci_pinching

open Matrix

/-- The minimal Rayleigh quotient of `A` with respect to `G`. -/
noncomputable def minRay {n : ℕ} (A G : Fin n → Fin n → ℝ) : ℝ :=
  ⨅ c : {c : Fin n → ℝ // c ≠ 0}, quadF A c.1 c.1 / quadF G c.1 c.1

private theorem mr_quadF_smul {n : ℕ} (A : Fin n → Fin n → ℝ) (t : ℝ) (c : Fin n → ℝ) :
    quadF A (t • c) (t • c) = t ^ 2 * quadF A c c := by
  simp only [quadF, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem mr_quadF_pos {n : ℕ} {G : Fin n → Fin n → ℝ} (hG : (Matrix.of G).PosDef)
    {c : Fin n → ℝ} (hc : c ≠ 0) : 0 < quadF G c c := by
  have h := hG.dotProduct_mulVec_pos hc
  have e : star c ⬝ᵥ (Matrix.of G *ᵥ c) = quadF G c c := by
    simp only [dotProduct, mulVec, Matrix.of_apply, star_trivial, quadF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rwa [e] at h

private theorem mr_continuous_quadF {n : ℕ} (A : Fin n → Fin n → ℝ) :
    Continuous fun c : Fin n → ℝ => quadF A c c := by
  unfold quadF; fun_prop

private theorem mr_ratio_smul {n : ℕ} (A G : Fin n → Fin n → ℝ) {t : ℝ} (ht : t ≠ 0)
    (c : Fin n → ℝ) :
    quadF A (t • c) (t • c) / quadF G (t • c) (t • c) = quadF A c c / quadF G c c := by
  rw [mr_quadF_smul, mr_quadF_smul, mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

/-- The Rayleigh quotient attains its minimum on the unit sphere, and this is a global minimum
over nonzero vectors. -/
private theorem mr_exists_ratio_min {n : ℕ} (hn : 0 < n) (A G : Fin n → Fin n → ℝ)
    (hG : (Matrix.of G).PosDef) :
    ∃ c₀ ∈ Metric.sphere (0 : Fin n → ℝ) 1, ∀ c : Fin n → ℝ, c ≠ 0 →
      quadF A c₀ c₀ / quadF G c₀ c₀ ≤ quadF A c c / quadF G c c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS : IsCompact (Metric.sphere (0 : Fin n → ℝ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcont : ContinuousOn (fun c => quadF A c c / quadF G c c)
      (Metric.sphere (0 : Fin n → ℝ) 1) := by
    refine (mr_continuous_quadF A).continuousOn.div (mr_continuous_quadF G).continuousOn
      fun c hc => ?_
    exact (mr_quadF_pos hG (ne_zero_of_mem_sphere one_ne_zero ⟨c, hc⟩)).ne'
  obtain ⟨c₀, hc₀S, hc₀⟩ := hS.exists_isMinOn hne hcont
  refine ⟨c₀, hc₀S, fun c hc => ?_⟩
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have h1 : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcn]
  have := (isMinOn_iff.mp hc₀) _ h1
  rwa [mr_ratio_smul A G (inv_ne_zero hcn)] at this

private theorem mr_minRay_spec {n : ℕ} (hn : 0 < n) (A G : Fin n → Fin n → ℝ)
    (hG : (Matrix.of G).PosDef) :
    ∃ c₀ ∈ Metric.sphere (0 : Fin n → ℝ) 1,
      minRay A G = quadF A c₀ c₀ / quadF G c₀ c₀ ∧ (∀ c : Fin n → ℝ, c ≠ 0 →
      quadF A c₀ c₀ / quadF G c₀ c₀ ≤ quadF A c c / quadF G c c) ∧
      BddBelow (Set.range fun c : {c : Fin n → ℝ // c ≠ 0} =>
        quadF A c.1 c.1 / quadF G c.1 c.1) := by
  obtain ⟨c₀, hc₀S, hc₀⟩ := mr_exists_ratio_min hn A G hG
  have hc₀ne : c₀ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨c₀, hc₀S⟩
  have hbdd : BddBelow (Set.range fun c : {c : Fin n → ℝ // c ≠ 0} =>
      quadF A c.1 c.1 / quadF G c.1 c.1) := ⟨_, by rintro _ ⟨c, rfl⟩; exact hc₀ c.1 c.2⟩
  refine ⟨c₀, hc₀S, le_antisymm (ciInf_le hbdd ⟨c₀, hc₀ne⟩) ?_, hc₀, hbdd⟩
  have : Nonempty {c : Fin n → ℝ // c ≠ 0} := ⟨⟨c₀, hc₀ne⟩⟩
  exact le_ciInf fun c => hc₀ c.1 c.2

theorem minRay_mul_le {n : ℕ} (A G : Fin n → Fin n → ℝ) (hG : (Matrix.of G).PosDef)
    (c : Fin n → ℝ) : minRay A G * quadF G c c ≤ quadF A c c := by
  by_cases hc : c = 0
  · subst hc; simp [quadF]
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; exact absurd (Subsingleton.elim c 0) hc
      · exact h
    obtain ⟨c₀, -, -, -, hbdd⟩ := mr_minRay_spec hn A G hG
    have h1 : minRay A G ≤ quadF A c c / quadF G c c := ciInf_le hbdd ⟨c, hc⟩
    rwa [le_div_iff₀ (mr_quadF_pos hG hc)] at h1

theorem exists_minRay {n : ℕ} (hn : 0 < n) (A G : Fin n → Fin n → ℝ)
    (hG : (Matrix.of G).PosDef) :
    ∃ c : Fin n → ℝ, quadF G c c = 1 ∧ quadF A c c = minRay A G := by
  obtain ⟨c₀, hc₀S, heq, -, -⟩ := mr_minRay_spec hn A G hG
  have hc₀ne : c₀ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨c₀, hc₀S⟩
  have hpos := mr_quadF_pos hG hc₀ne
  refine ⟨(Real.sqrt (quadF G c₀ c₀))⁻¹ • c₀, ?_, ?_⟩
  · rw [mr_quadF_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [mr_quadF_smul, inv_pow, Real.sq_sqrt hpos.le, heq, inv_mul_eq_div]

/-- If `A ≥ m G` then `minRay A G ≥ m`. -/
theorem le_minRay {n : ℕ} (hn : 0 < n) (A G : Fin n → Fin n → ℝ) (hG : (Matrix.of G).PosDef)
    (m : ℝ) (h : ∀ c, m * quadF G c c ≤ quadF A c c) : m ≤ minRay A G := by
  obtain ⟨c₀, hc₀S, -⟩ := mr_minRay_spec hn A G hG
  have : Nonempty {c : Fin n → ℝ // c ≠ 0} :=
    ⟨⟨c₀, ne_zero_of_mem_sphere one_ne_zero ⟨c₀, hc₀S⟩⟩⟩
  refine le_ciInf fun c => ?_
  rw [le_div_iff₀ (mr_quadF_pos hG c.2)]
  exact h c.1

theorem continuousOn_minRay {n : ℕ} {X : Type*} [TopologicalSpace X] {s : Set X}
    (A G : X → Fin n → Fin n → ℝ)
    (hA : ∀ i j, ContinuousOn (fun x => A x i j) s) (hG : ∀ i j, ContinuousOn (fun x => G x i j) s)
    (hGpd : ∀ x ∈ s, (Matrix.of (G x)).PosDef) :
    ContinuousOn (fun x => minRay (A x) (G x)) s := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ x, minRay (A x) (G x) = 0 := by
      intro x
      have : IsEmpty {c : Fin 0 → ℝ // c ≠ 0} := ⟨fun c => c.2 (Subsingleton.elim _ _)⟩
      exact Real.iInf_of_isEmpty _
    simp_rw [h0]
    exact continuousOn_const
  · rw [continuousOn_iff_continuous_domRestrict]
    set S := Metric.sphere (0 : Fin n → ℝ) 1 with hSdef
    have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let F : s → S → ℝ := fun x c => quadF (A x) c.1 c.1 / quadF (G x) c.1 c.1
    have key : ∀ x : s, minRay (A x) (G x) = sInf (F x '' Set.univ) := by
      intro x
      obtain ⟨c₀, hc₀S, heq, hc₀, -⟩ := mr_minRay_spec hn (A x) (G x) (hGpd x x.2)
      rw [heq]
      have hl : IsLeast (F x '' Set.univ) (quadF (A x) c₀ c₀ / quadF (G x) c₀ c₀) := by
        refine ⟨⟨⟨c₀, hc₀S⟩, Set.mem_univ _, rfl⟩, ?_⟩
        rintro _ ⟨c, -, rfl⟩
        exact hc₀ c.1 (ne_zero_of_mem_sphere one_ne_zero c)
      exact hl.csInf_eq.symm
    have hAc : ∀ i j, Continuous fun x : s => A x i j := fun i j => (hA i j).domRestrict
    have hGc : ∀ i j, Continuous fun x : s => G x i j := fun i j => (hG i j).domRestrict
    have hF : Continuous (Function.uncurry F) := by
      have hnum : Continuous fun p : s × S => quadF (A p.1) p.2.1 p.2.1 := by
        unfold quadF
        refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => ?_
        exact (((hAc j k).comp continuous_fst).mul
          ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))).mul
          ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd))
      have hden : Continuous fun p : s × S => quadF (G p.1) p.2.1 p.2.1 := by
        unfold quadF
        refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => ?_
        exact (((hGc j k).comp continuous_fst).mul
          ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))).mul
          ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd))
      refine hnum.div hden fun p => ?_
      exact (mr_quadF_pos (hGpd p.1 p.1.2) (ne_zero_of_mem_sphere one_ne_zero p.2)).ne'
    have : s.domRestrict (fun x => minRay (A x) (G x)) = fun x => sInf (F x '' Set.univ) := by
      funext x
      exact key x
    rw [this]
    exact isCompact_univ.continuous_sInf hF

private theorem mr_trOf_eq_trace {n : ℕ} (P A : Matrix (Fin n) (Fin n) ℝ) :
    trOf (fun i j => P i j) (fun i j => A i j) = Matrix.trace (P * Aᵀ) := by
  simp [trOf, Matrix.trace, Matrix.mul_apply]

private theorem mr_sqOf_eq_trace {n : ℕ} (P A : Matrix (Fin n) (Fin n) ℝ) :
    sqOf (fun i j => P i j) (fun i j => A i j) = Matrix.trace (P * A * Pᵀ * Aᵀ) := by
  simp only [sqOf, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem mr_trace_conj {n : ℕ} (X C C' : Matrix (Fin n) (Fin n) ℝ) (hCC' : C * C' = 1) :
    Matrix.trace (C' * X * C) = Matrix.trace X := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hCC', Matrix.mul_one]

private theorem mr_inv_change {n : ℕ} (Gb Ge C C' : Matrix (Fin n) (Fin n) ℝ) (hG : Gb.det ≠ 0)
    (hCC' : C * C' = 1) (hC'C : C' * C = 1) (hGe : Ge = Cᵀ * Gb * C) :
    Ge⁻¹ = C' * Gb⁻¹ * C'ᵀ := by
  have hGG : Gb * Gb⁻¹ = 1 := Matrix.mul_nonsing_inv Gb (isUnit_iff_ne_zero.mpr hG)
  rw [hGe]
  apply Matrix.inv_eq_right_inv
  calc Cᵀ * Gb * C * (C' * Gb⁻¹ * C'ᵀ)
      = Cᵀ * (Gb * (C * C') * Gb⁻¹) * C'ᵀ := by simp only [Matrix.mul_assoc]
    _ = Cᵀ * C'ᵀ := by rw [hCC', Matrix.mul_one, hGG, Matrix.mul_one]
    _ = (C' * C)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = 1 := by rw [hC'C, Matrix.transpose_one]

private theorem mr_trOf_change {n : ℕ} (Gb Bb Ge Be C C' : Matrix (Fin n) (Fin n) ℝ)
    (hG : Gb.det ≠ 0) (hCC' : C * C' = 1) (hC'C : C' * C = 1) (hGe : Ge = Cᵀ * Gb * C)
    (hBe : Be = Cᵀ * Bb * C) :
    trOf (fun i j => Gb⁻¹ i j) (fun i j => Bb i j) =
      trOf (fun i j => Ge⁻¹ i j) (fun i j => Be i j) := by
  rw [mr_trOf_eq_trace, mr_trOf_eq_trace, mr_inv_change Gb Ge C C' hG hCC' hC'C hGe, hBe]
  have hCt : ∀ Y : Matrix (Fin n) (Fin n) ℝ, C'ᵀ * (Cᵀ * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hCC', Matrix.transpose_one, Matrix.one_mul]
  have h : C' * Gb⁻¹ * C'ᵀ * (Cᵀ * Bb * C)ᵀ = C' * (Gb⁻¹ * Bbᵀ) * C := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hCt]
  rw [h, mr_trace_conj _ C C' hCC']

private theorem mr_sqOf_change {n : ℕ} (Gb Bb Ge Be C C' : Matrix (Fin n) (Fin n) ℝ)
    (hG : Gb.det ≠ 0) (hCC' : C * C' = 1) (hC'C : C' * C = 1) (hGe : Ge = Cᵀ * Gb * C)
    (hBe : Be = Cᵀ * Bb * C) :
    sqOf (fun i j => Gb⁻¹ i j) (fun i j => Bb i j) =
      sqOf (fun i j => Ge⁻¹ i j) (fun i j => Be i j) := by
  rw [mr_sqOf_eq_trace, mr_sqOf_eq_trace, mr_inv_change Gb Ge C C' hG hCC' hC'C hGe, hBe]
  have hCt : ∀ Y : Matrix (Fin n) (Fin n) ℝ, C'ᵀ * (Cᵀ * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hCC', Matrix.transpose_one, Matrix.one_mul]
  have hCC : ∀ Y : Matrix (Fin n) (Fin n) ℝ, C * (C' * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, hCC', Matrix.one_mul]
  have h : C' * Gb⁻¹ * C'ᵀ * (Cᵀ * Bb * C) * (C' * Gb⁻¹ * C'ᵀ)ᵀ * (Cᵀ * Bb * C)ᵀ =
      C' * (Gb⁻¹ * Bb * Gb⁻¹ᵀ * Bbᵀ) * C := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hCt, hCC]
  rw [h, mr_trace_conj _ C C' hCC']

section Basis

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

private theorem mr_gram_change (b e : Module.Basis (Fin n) ℝ E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    (Matrix.of fun a c => G (e a) (e c)) =
      (b.toMatrix e)ᵀ * (Matrix.of fun a c => G (b a) (b c)) * b.toMatrix e := by
  have hGb : (Matrix.of fun a c => G (b a) (b c)) = LinearMap.toMatrix₂ b b G := by
    ext a c; simp
  have hGe : (Matrix.of fun a c => G (e a) (e c)) = LinearMap.toMatrix₂ e e G := by
    ext a c; simp
  rw [hGb, hGe, LinearMap.toMatrix₂_mul_basis_toMatrix]

/-- `quadF` of the matrix of a bilinear form in a basis. -/
theorem quadF_basis (b : Module.Basis (Fin n) ℝ E) (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (c d : Fin n → ℝ) :
    quadF (fun i j => A (b i) (b j)) c d = A (∑ i, c i • b i) (∑ j, d j • b j) := by
  unfold quadF
  rw [LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul₂, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- The minimal Rayleigh quotient computed in a basis is the infimum over all nonzero vectors. -/
theorem minRay_basis (b : Module.Basis (Fin n) ℝ E) (A G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    minRay (fun i j => A (b i) (b j)) (fun i j => G (b i) (b j)) =
      ⨅ v : {v : E // v ≠ 0}, A v.1 v.1 / G v.1 v.1 := by
  let eqv : {c : Fin n → ℝ // c ≠ 0} ≃ {v : E // v ≠ 0} :=
    b.equivFun.symm.toEquiv.subtypeEquiv fun c => by
      show c ≠ 0 ↔ b.equivFun.symm c ≠ 0
      exact (LinearEquiv.map_ne_zero_iff _).symm
  rw [← eqv.iInf_comp]
  unfold minRay
  congr 1
  funext c
  simp only [eqv, Equiv.subtypeEquiv_apply, LinearEquiv.coe_toEquiv,
    Module.Basis.equivFun_symm_apply]
  rw [quadF_basis, quadF_basis]

theorem trOf_basis (b e : Module.Basis (Fin n) ℝ E) (G B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hG : (Matrix.of fun i j => G (b i) (b j)).det ≠ 0) :
    trOf (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j) (fun i j => B (b i) (b j)) =
      trOf (fun i j => (Matrix.of fun a c => G (e a) (e c))⁻¹ i j) (fun i j => B (e i) (e j)) :=
  mr_trOf_change (Matrix.of fun a c => G (b a) (b c)) (Matrix.of fun a c => B (b a) (b c))
    (Matrix.of fun a c => G (e a) (e c)) (Matrix.of fun a c => B (e a) (e c))
    (b.toMatrix e) (e.toMatrix b) hG (b.toMatrix_mul_toMatrix_flip e)
    (e.toMatrix_mul_toMatrix_flip b) (mr_gram_change b e G) (mr_gram_change b e B)

theorem sqOf_basis (b e : Module.Basis (Fin n) ℝ E) (G B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hG : (Matrix.of fun i j => G (b i) (b j)).det ≠ 0) :
    sqOf (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j) (fun i j => B (b i) (b j)) =
      sqOf (fun i j => (Matrix.of fun a c => G (e a) (e c))⁻¹ i j) (fun i j => B (e i) (e j)) :=
  mr_sqOf_change (Matrix.of fun a c => G (b a) (b c)) (Matrix.of fun a c => B (b a) (b c))
    (Matrix.of fun a c => G (e a) (e c)) (Matrix.of fun a c => B (e a) (e c))
    (b.toMatrix e) (e.toMatrix b) hG (b.toMatrix_mul_toMatrix_flip e)
    (e.toMatrix_mul_toMatrix_flip b) (mr_gram_change b e G) (mr_gram_change b e B)

end Basis

end Submission.Obl.SphereFlow__ThreeD__ricci_pinching
