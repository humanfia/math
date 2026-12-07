import Mathlib
import ChallengeDeps

/-!
# Linear normalisation: plane QR, reflections, orthonormal frames (B2g toolkit)

Ported from our team's earlier recursive run (Humanifa gap26 recursive, 2026-09-27, workspace
`smooth_knot_has_quadrisecant`, `Submission.lean` at commit `4ffad00`; Lean v4.34) to the pins
(Lean v4.35.0-rc3, Mathlib 5e0c4e5). Proved nodes of the run (integrated commits):
`plane_normalization_orthonormal_triangular_expansion` (2bebca1) with
`plane_qr_unit_vector_orthogonal_recovery` (c1e4a40), `plane_qr_column_residual_ne_zero`
(c5b8c24); `plane_normalization_affine_interpolation` (c83ecd4);
`orthonormal_pair_alignment_reflection_continuousOn` (2cfad3e); `nonantipodal_plane_reflection_data`
(8a456d6), `nonantipodal_orthogonal_affine_path` (51b1974);
`qsec_transverse_orthonormal_triple_expansion` (88d18b3),
`qsec_transverse_spanning_triple_of_independent` (9cf2506);
`qsec_frame_smooth_normalized_projection` (b6a6cd8), `qsec_frame_smooth_cross_completion` (4d8e23c).
Statements and proofs unchanged except for the namespace.

Use in the package route (B2g): an injective linear map `ℝ² → Space` (the derivative of the
disk at its centre, i.e. a small ellipse) has the form `(x, y) ↦ (αx + βy) q₁ + γy q₂` with
`q₁ ⊥ q₂` unit and `α, γ > 0`; the straight-line interpolation to `(x, y) ↦ x e₁ + y e₂` stays
injective (triangular, positive diagonal), and reflections through planes align `(q₁, q₂)` with
the coordinate pair. Smooth orthonormal frames along a curve are available for tube arguments
(B2b/B2e).
-/

open LeanEval.KnotTheory.Quadrisecant

namespace Submission.Seed.Quadrisecant

/-- Normalize the nonzero residual of a vector along a unit vector. -/
theorem plane_qr_unit_vector_orthogonal_recovery :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e v : H),
      ‖e‖ = 1 → v - (inner ℝ e v) • e ≠ 0 →
      ∃ (q : H) (γ : ℝ), 0 < γ ∧ ‖q‖ = 1 ∧ inner ℝ e q = 0 ∧
        v = (inner ℝ e v) • e + γ • q := by
  intro H _ _ e v he hv
  let w := v - (inner ℝ e v) • e
  have hw : w ≠ 0 := hv
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hee : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hew : inner ℝ e w = 0 := by
    dsimp [w]
    rw [inner_sub_right, inner_smul_right, hee, mul_one, sub_self]
  refine ⟨‖w‖⁻¹ • w, ‖w‖, hnorm, norm_smul_inv_norm hw, ?_, ?_⟩
  · rw [inner_smul_right, hew, mul_zero]
  · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnorm), one_smul]
    dsimp [w]
    abel

/-- An injective plane map has a nonzero second-column residual along its first column. -/
theorem plane_qr_column_residual_ne_zero :
    ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (S : (ℝ × ℝ) →ₗ[ℝ] V),
      Function.Injective S → ∀ (q : V) (a b : ℝ), a ≠ 0 →
        S (1, 0) = a • q → S (0, 1) - b • q ≠ 0 := by
  intro V _ _ S hS q a b ha hfirst hzero
  have hsecond : S (0, 1) = b • q := sub_eq_zero.mp hzero
  have heq : a • ((0, 1) : ℝ × ℝ) = b • (1, 0) := by
    apply hS
    rw [map_smul, map_smul, hsecond, hfirst, smul_comm]
  exact ha (by simpa using congrArg Prod.snd heq)

/-- An injective plane map has an orthonormal triangular expansion with positive diagonal. -/
theorem plane_normalization_orthonormal_triangular_expansion
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : (ℝ × ℝ) →ₗ[ℝ] H) (hT : Function.Injective T) :
    ∃ (q₁ q₂ : H) (α β γ : ℝ),
      0 < α ∧ 0 < γ ∧ ‖q₁‖ = 1 ∧ ‖q₂‖ = 1 ∧ inner ℝ q₁ q₂ = 0 ∧
        (∀ x y : ℝ, T (x, y) = (α * x + β * y) • q₁ + (γ * y) • q₂) := by
  have hu : T (1, 0) ≠ 0 := by
    intro hu
    have hpair : ((1, 0) : ℝ × ℝ) = 0 := hT (hu.trans T.map_zero.symm)
    exact one_ne_zero (congrArg Prod.fst hpair)
  let α : ℝ := ‖T (1, 0)‖
  let q₁ : H := α⁻¹ • T (1, 0)
  have hα : 0 < α := norm_pos_iff.mpr hu
  have hq₁ : ‖q₁‖ = 1 := norm_smul_inv_norm hu
  have hfirst : T (1, 0) = α • q₁ := (smul_inv_smul₀ (ne_of_gt hα) _).symm
  let β : ℝ := inner ℝ q₁ (T (0, 1))
  have hresidual := plane_qr_column_residual_ne_zero
    T hT q₁ α β (ne_of_gt hα) hfirst
  obtain ⟨q₂, γ, hγ, hq₂, horth, hsecond⟩ :=
    plane_qr_unit_vector_orthogonal_recovery q₁ (T (0, 1)) hq₁ hresidual
  refine ⟨q₁, q₂, α, β, γ, hα, hγ, hq₁, hq₂, horth, ?_⟩
  intro x y
  have hcoords : (x, y) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  calc
    T (x, y) = x • T (1, 0) + y • T (0, 1) := by
      rw [hcoords, map_add, map_smul, map_smul]
    _ = (α * x + β * y) • q₁ + (γ * y) • q₂ := by
      rw [hfirst, hsecond]
      simp only [β, smul_add, smul_smul, add_smul, mul_comm, add_assoc]

/-- The map with prescribed columns admits a jointly continuous affine interpolation from T. -/
theorem plane_normalization_affine_interpolation :
    ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
      (T : (ℝ × ℝ) →L[ℝ] H) (v₁ v₂ : H),
      ∃ (Q : (ℝ × ℝ) →L[ℝ] H) (C : ℝ → ((ℝ × ℝ) →L[ℝ] H)),
        (∀ u : ℝ × ℝ, Q u = u.1 • v₁ + u.2 • v₂) ∧
        (∀ (s : ℝ) (u : ℝ × ℝ), C s u = (1 - s) • T u + s • Q u) ∧
        Continuous (fun p : ℝ × (ℝ × ℝ) => C p.1 p.2) ∧ C 0 = T ∧ C 1 = Q := by
  intro H _ _ T v₁ v₂
  let Q : (ℝ × ℝ) →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v₁ +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v₂
  let C : ℝ → ((ℝ × ℝ) →L[ℝ] H) := fun s => (1 - s) • T + s • Q
  refine ⟨Q, C, (fun _ => rfl), (fun _ _ => rfl), ?_, ?_, ?_⟩
  · change Continuous (fun p : ℝ × (ℝ × ℝ) => (1 - p.1) • T p.2 + p.1 • Q p.2)
    exact ((continuous_const.sub continuous_fst).smul (T.continuous.comp continuous_snd)).add
      (continuous_fst.smul (Q.continuous.comp continuous_snd))
  · simp [C]
  · simp [C]

/-- Reflection evaluation is jointly continuous when the reflecting vector is nonzero. -/
theorem orthonormal_pair_alignment_reflection_continuousOn :
    ContinuousOn (fun u : Space × Space =>
      (2 * (inner ℝ u.1 u.2 / ‖u.1‖ ^ 2)) • u.1 - u.2)
      {u : Space × Space | u.1 ≠ 0} := by
  have hquot : ContinuousOn (fun u : Space × Space => inner ℝ u.1 u.2 / ‖u.1‖ ^ 2)
      {u : Space × Space | u.1 ≠ 0} :=
    (continuous_fst.inner continuous_snd).continuousOn.div
      (continuous_fst.norm.pow 2).continuousOn
      (fun _ hu => pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
  exact ((continuousOn_const.mul hquot).smul continuous_fst.continuousOn).sub
    continuous_snd.continuousOn

/-- Reflection across the plane orthogonal to a nonzero vector, with its metric properties. -/
theorem nonantipodal_plane_reflection_data :
    ∀ v : Space, v ≠ 0 → ∃ R : Space →L[ℝ] Space,
      (∀ x : Space, R x = x - (2 * inner ℝ v x / inner ℝ v v) • v) ∧
      (∀ x y : Space, inner ℝ (R x) (R y) = inner ℝ x y) ∧
      Isometry R ∧ Function.Involutive R ∧ R v = -v ∧
      (∀ z : Space, inner ℝ v z = 0 → R z = z) := by
  intro v hv
  have hd : inner ℝ v v ≠ 0 := inner_self_ne_zero.mpr hv
  let R : Space →L[ℝ] Space :=
    ContinuousLinearMap.id ℝ Space - ((2 / inner ℝ v v) • innerSL ℝ v).smulRight v
  have hR (x : Space) : R x = x - (2 * inner ℝ v x / inner ℝ v v) • v := by
    change x - ((2 / inner ℝ v v) * inner ℝ v x) • v = _
    rw [div_mul_eq_mul_div]
  have hinner (x y : Space) : inner ℝ (R x) (R y) = inner ℝ x y := by
    rw [hR, hR]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      inner_smul_right, real_inner_comm x v]
    field_simp
    ring
  refine ⟨R, hR, hinner, (R.toLinearMap.isometryOfInner hinner).isometry, ?_, ?_, ?_⟩
  · intro x
    have hflip : inner ℝ v (R x) = -inner ℝ v x := by
      rw [hR, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hd]
      ring
    rw [hR, hflip, mul_neg, neg_div, neg_smul, sub_neg_eq_add, hR, sub_add_cancel]
  · rw [hR, mul_div_cancel_right₀ _ hd, two_smul]
    abel
  · intro z hz
    rw [hR, hz, mul_zero, zero_div, zero_smul, sub_zero]

/-- An affine path orthogonal to a nonzero base vector is continuous and never vanishes. -/
theorem nonantipodal_orthogonal_affine_path :
    ∀ m d : Space, m ≠ 0 → inner ℝ m d = 0 →
      Continuous (fun s : ℝ => m + (s - 1) • d) ∧
        m + ((0 : ℝ) - 1) • d = m - d ∧
        m + ((1 : ℝ) - 1) • d = m ∧
        (∀ s : ℝ, m + (s - 1) • d ≠ 0) := by
  intro m d hm hmd
  refine ⟨continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const),
    ?_, ?_, ?_⟩
  · simp [sub_eq_add_neg]
  · simp
  · intro s hzero
    apply hm
    have hinner := congrArg (fun v : Space => inner ℝ m v) hzero
    simpa only [inner_add_right, inner_smul_right, hmd, mul_zero, add_zero,
      inner_zero_right, inner_self_eq_zero] using hinner

/-- Every vector is the sum of its components along an orthonormal triple in Euclidean space. -/
theorem qsec_transverse_orthonormal_triple_expansion :
    ∀ (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 3)), Orthonormal ℝ ![u₁, u₂, u₃] →
      ∀ x : EuclideanSpace ℝ (Fin 3),
        x = inner ℝ x u₁ • u₁ + inner ℝ x u₂ • u₂ + inner ℝ x u₃ • u₃ := by
  intro u₁ u₂ u₃ horth x
  have hspan : Submodule.span ℝ (Set.range ![u₁, u₂, u₃]) = ⊤ :=
    horth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  let b := OrthonormalBasis.mk horth hspan.ge
  simpa [b, OrthonormalBasis.coe_mk, Fin.sum_univ_three, real_inner_comm]
    using (b.sum_repr' x).symm

/-- An independent triple spans any real vector space generated by a triple. -/
theorem qsec_transverse_spanning_triple_of_independent :
    ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (e v : Fin 3 → V),
      Submodule.span ℝ (Set.range e) = ⊤ → LinearIndependent ℝ v →
        Submodule.span ℝ (Set.range v) = ⊤ := by
  intro V _ _ e v he hv
  let : Module.Finite ℝ V :=
    Module.Finite.of_fg_top (he ▸ Submodule.fg_span (Set.finite_range e))
  exact hv.span_eq_top_of_card_eq_finrank
    (le_antisymm hv.fintype_card_le_finrank (finrank_le_of_span_eq_top he))

/-- Normalizing a unit vector's nonzero normal projection gives a smooth unit normal field. -/
theorem qsec_frame_smooth_normalized_projection :
    ∀ (τ : ℝ → EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) τ →
      (∀ t : ℝ, ‖τ t‖ = 1) → ‖a‖ = 1 →
      (∀ t : ℝ, a ≠ τ t ∧ a ≠ -τ t) →
      let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => a - inner ℝ a (τ t) • τ t
      let n : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => ‖v t‖⁻¹ • v t
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) n ∧
        ∀ t : ℝ, ‖n t‖ = 1 ∧ inner ℝ (τ t) (n t) = 0 := by
  intro τ a hτ hτunit ha havoid v n
  have hv_ne : ∀ t, v t ≠ 0 := by
    intro t hzero
    have hparallel : a = inner ℝ a (τ t) • τ t := sub_eq_zero.mp hzero
    have hsq : inner ℝ a (τ t) ^ 2 = 1 := by
      simpa only [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
        hτunit t, ha, one_pow, mul_one, pow_two] using
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => inner ℝ x x) hparallel.symm
    rcases sq_eq_one_iff.mp hsq with hc | hc
    · exact (havoid t).1 (by simpa only [hc, one_smul] using hparallel)
    · exact (havoid t).2 (by simpa only [hc, neg_one_smul] using hparallel)
  have hv_orthogonal : ∀ t, inner ℝ (τ t) (v t) = 0 := by
    intro t
    dsimp [v]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hτunit t, one_pow, mul_one, real_inner_comm (τ t) a, sub_self]
  have hv : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) v :=
    contDiff_const.sub ((contDiff_const.inner ℝ hτ).smul hτ)
  refine ⟨((hv.norm ℝ hv_ne).inv (fun t => norm_ne_zero_iff.mpr (hv_ne t))).smul hv, ?_⟩
  intro t
  refine ⟨norm_smul_inv_norm (hv_ne t), ?_⟩
  change inner ℝ (τ t) (‖v t‖⁻¹ • v t) = 0
  rw [inner_smul_right, hv_orthogonal t, mul_zero]

/-- The coordinate cross product smoothly completes a pair of orthonormal vector fields. -/
theorem qsec_frame_smooth_cross_completion :
    ∀ u w : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) u →
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) w →
      (∀ t : ℝ, ‖u t‖ = 1 ∧ ‖w t‖ = 1 ∧ inner ℝ (u t) (w t) = 0) →
      let b : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
        !₂[u t 1 * w t 2 - u t 2 * w t 1,
          u t 2 * w t 0 - u t 0 * w t 2,
          u t 0 * w t 1 - u t 1 * w t 0]
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) b ∧
        ∀ t : ℝ, Orthonormal ℝ ![u t, w t, b t] := by
  intro u w hu hw h
  dsimp only
  have hu_coord := (contDiff_piLp 2).mp hu
  have hw_coord := (contDiff_piLp 2).mp hw
  constructor
  · apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact ((hu_coord 1).mul (hw_coord 2)).sub ((hu_coord 2).mul (hw_coord 1))
    · exact ((hu_coord 2).mul (hw_coord 0)).sub ((hu_coord 0).mul (hw_coord 2))
    · exact ((hu_coord 0).mul (hw_coord 1)).sub ((hu_coord 1).mul (hw_coord 0))
  · intro t
    rcases h t with ⟨hu_norm, hw_norm, huw⟩
    let c : EuclideanSpace ℝ (Fin 3) :=
      !₂[u t 1 * w t 2 - u t 2 * w t 1,
        u t 2 * w t 0 - u t 0 * w t 2,
        u t 0 * w t 1 - u t 1 * w t 0]
    change Orthonormal ℝ ![u t, w t, c]
    have hinner (x y : EuclideanSpace ℝ (Fin 3)) :
        inner ℝ x y = dotProduct x y := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have huu : inner ℝ (u t) (u t) = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hww : inner ℝ (w t) (w t) = 1 := by
      rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
    have huc : inner ℝ (u t) c = 0 := by
      rw [hinner]
      exact dot_self_cross (u t) (w t)
    have hwc : inner ℝ (w t) c = 0 := by
      rw [hinner]
      exact dot_cross_self (u t) (w t)
    have hcc : inner ℝ c c = 1 := by
      rw [hinner]
      change dotProduct (crossProduct (u t) (w t)) (crossProduct (u t) (w t)) = 1
      rw [cross_dot_cross, ← hinner, ← hinner, ← hinner, huu, hww, huw,
        one_mul, zero_mul, sub_zero]
    apply orthonormal_iff_ite.mpr
    intro i j
    fin_cases i <;> fin_cases j
    · exact huu
    · exact huw
    · exact huc
    · exact (real_inner_comm _ _).trans huw
    · exact hww
    · exact hwc
    · exact (real_inner_comm _ _).trans huc
    · exact (real_inner_comm _ _).trans hwc
    · exact hcc

end Submission.Seed.Quadrisecant
