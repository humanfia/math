import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.P_norm_relation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.P_norm_relation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/P_norm_relation/`
belong to this obligation.
-/

open scoped InnerProductSpace

namespace Submission.Obl.P_norm_relation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Core two-dimensional computation.  In a real inner product space of dimension two, let
`a`, `n`, `p` be vectors with `a`, `n` linearly independent, `‖a‖ = r`, `‖a - n‖ = R`,
`d = ‖n‖`, and suppose `p` has the two prescribed inner products with `n` and `a`.
Then `‖p‖² (R + r - d) = r d (d + R - r)`. -/
lemma norm_relation_core [Fact (Module.finrank ℝ V = 2)] {a n p : V} {r R d : ℝ}
    (hli : LinearIndependent ℝ ![a, n])
    (ha : ‖a‖ = r) (han : ‖a - n‖ = R) (hd : d = ‖n‖)
    (hp1 : ⟪p, n⟫_ℝ = d * (d + R - r) / 2)
    (hp2 : ⟪p, a⟫_ℝ = -(r * (d + R - r)) / 2) :
    ⟪p, p⟫_ℝ * (R + r - d) = r * d * (d + R - r) := by
  -- Squared norms and the value of `⟪a, n⟫`.
  set AA : ℝ := ⟪a, a⟫_ℝ with hAAdef
  set NN : ℝ := ⟪n, n⟫_ℝ with hNNdef
  set AN : ℝ := ⟪a, n⟫_ℝ with hANdef
  set PA : ℝ := ⟪p, a⟫_ℝ with hPAdef
  set PN : ℝ := ⟪p, n⟫_ℝ with hPNdef
  have hAA : AA = r ^ 2 := by
    rw [hAAdef, real_inner_self_eq_norm_sq, ha]
  have hNN : NN = d ^ 2 := by
    rw [hNNdef, real_inner_self_eq_norm_sq, ← hd]
  have hAN : AN = (r ^ 2 + d ^ 2 - R ^ 2) / 2 := by
    have h1 : ⟪a - n, a - n⟫_ℝ = R ^ 2 := by
      rw [real_inner_self_eq_norm_sq, han]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm a n,
      ← hAAdef, ← hNNdef, ← hANdef] at h1
    linarith
  have hPA : PA = -(r * (d + R - r)) / 2 := by
    rw [hPAdef]; exact hp2
  have hPN : PN = d * (d + R - r) / 2 := by
    rw [hPNdef]; exact hp1
  -- The Gram determinant is nonzero.
  set Δ : ℝ := AA * NN - AN ^ 2 with hΔdef
  have hΔne : Δ ≠ 0 := by
    rw [hΔdef, hAA, hNN]
    intro hΔ
    have ha0 : a ≠ 0 := by simpa using hli.ne_zero 0
    have hr : r ≠ 0 := by
      intro hr0
      exact ha0 (norm_eq_zero.mp (by rw [ha, hr0]))
    have hv : r ^ 2 • n - AN • a = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      have hcalc : ⟪r ^ 2 • n - AN • a, r ^ 2 • n - AN • a⟫_ℝ
          = r ^ 2 * (r ^ 2 * d ^ 2 - AN ^ 2) := by
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm a n, ← hAAdef, ← hNNdef, ← hANdef,
          hAA, hNN]
        ring
      rw [hcalc, hΔ, mul_zero]
    have hcombo : (-AN) • a + r ^ 2 • n = 0 := by
      rw [neg_smul, add_comm, ← sub_eq_add_neg]
      exact hv
    have hpair := (LinearIndependent.pair_iff.mp hli) (-AN) (r ^ 2) hcombo
    exact (pow_ne_zero 2 hr) hpair.2
  -- The coefficients of `p` in the basis `{a, n}`.
  set α : ℝ := (NN * PA - AN * PN) / Δ with hαdef
  set β : ℝ := (AA * PN - AN * PA) / Δ with hβdef
  have hqa : ⟪p - α • a - β • n, a⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm a n, ← hAAdef, ← hANdef, ← hPAdef]
    rw [hαdef, hβdef]
    field_simp
    rw [hΔdef]
    ring
  have hqn : ⟪p - α • a - β • n, n⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      ← hNNdef, ← hANdef, ← hPNdef]
    rw [hαdef, hβdef]
    field_simp
    rw [hΔdef]
    ring
  -- `a` and `n` span the whole space, so a vector orthogonal to both is zero.
  have hspan : Submodule.span ℝ ({a, n} : Set V) = ⊤ := by
    have hcard : Fintype.card (Fin 2) = Module.finrank ℝ V := by
      have hf : Module.finrank ℝ V = 2 := Fact.out
      rw [hf]
      simp
    have h := hli.span_eq_top_of_card_eq_finrank (K := ℝ) (V := V) hcard
    simpa [Set.pair_comm] using h
  have hqmem : p - α • a - β • n ∈ Submodule.span ℝ ({a, n} : Set V) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.mp hqmem
  have hq0 : p - α • a - β • n = 0 := by
    have hqq : ⟪p - α • a - β • n, p - α • a - β • n⟫_ℝ = 0 := by
      nth_rewrite 2 [← hxy]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hqa, hqn]
      ring
    exact inner_self_eq_zero.mp hqq
  have hp_eq : p = α • a + β • n := by
    have h1 : p - α • a = β • n := sub_eq_zero.mp hq0
    rw [← h1]
    abel
  -- Compute `‖p‖²` from the basis expansion.
  have hpp : ⟪p, p⟫_ℝ * Δ = NN * PA ^ 2 - 2 * AN * PA * PN + AA * PN ^ 2 := by
    have hpp_eq : ⟪p, p⟫_ℝ = α * PA + β * PN := by
      have h2 : ⟪p, p⟫_ℝ = ⟪p, α • a + β • n⟫_ℝ := by rw [hp_eq]
      rw [h2, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        ← hPAdef, ← hPNdef]
    rw [hpp_eq, hαdef, hβdef]
    field_simp
    ring
  -- Final polynomial identity.
  have hpoly : (NN * PA ^ 2 - 2 * AN * PA * PN + AA * PN ^ 2) * (R + r - d)
      = r * d * (d + R - r) * Δ := by
    rw [hΔdef, hAA, hNN, hAN, hPA, hPN]
    field_simp
    ring
  have hmul : ⟪p, p⟫_ℝ * (R + r - d) * Δ = r * d * (d + R - r) * Δ := by
    calc ⟪p, p⟫_ℝ * (R + r - d) * Δ = (⟪p, p⟫_ℝ * Δ) * (R + r - d) := by ring
      _ = (NN * PA ^ 2 - 2 * AN * PA * PN + AA * PN ^ 2) * (R + r - d) := by rw [hpp]
      _ = r * d * (d + R - r) * Δ := hpoly
  exact mul_right_cancel₀ hΔne hmul

end Submission.Obl.P_norm_relation

theorem Submission.P_norm_relation : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)], ∀ {M N A C D P : Pt} {Ω Γ : EuclideanGeometry.Sphere Pt}, Ω.center = M → Γ.center = N → Ω.radius < Γ.radius → A ∈ (Ω ∩ Γ : Set Pt) → M ≠ N → C ∈ (line[ℝ, M, N] ∩ Ω : Set Pt) → D ∈ (line[ℝ, M, N] ∩ Γ : Set Pt) → List.Sbtw ℝ [C, M, N, D] → (hACD : AffineIndependent ℝ ![A, C, D]) → inner ℝ (P -ᵥ M) (N -ᵥ M) = ‖N -ᵥ M‖ * (‖N -ᵥ M‖ + Γ.radius - Ω.radius) / 2 → inner ℝ (P -ᵥ M) (A -ᵥ M) = -(Ω.radius * (‖N -ᵥ M‖ + Γ.radius - Ω.radius)) / 2 → inner ℝ (P -ᵥ M) (P -ᵥ M) * (Γ.radius + Ω.radius - ‖N -ᵥ M‖) = Ω.radius * ‖N -ᵥ M‖ * (‖N -ᵥ M‖ + Γ.radius - Ω.radius) := by
  intro V Pt _ _ _ _ _ M N A C D P Ω Γ hΩc hΓc hRlt hA hMN hC hD hSbtw hACD h1 h2
  have hAΩ : dist A M = Ω.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hA.1
    rwa [hΩc] at h
  have hAΓ : dist A N = Γ.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hA.2
    rwa [hΓc] at h
  have ha : ‖A -ᵥ M‖ = Ω.radius := by
    rw [← dist_eq_norm_vsub V A M]
    exact hAΩ
  have han : ‖(A -ᵥ M) - (N -ᵥ M)‖ = Γ.radius := by
    rw [vsub_sub_vsub_cancel_right]
    rw [← dist_eq_norm_vsub V A N]
    exact hAΓ
  have hn : N -ᵥ M ≠ 0 := by
    intro h
    exact hMN (vsub_eq_zero_iff_eq.mp h).symm
  -- `A` cannot lie on the line `MN`: otherwise `A`, `C`, `D` would be collinear.
  have hli : LinearIndependent ℝ ![A -ᵥ M, N -ᵥ M] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases hs : s = 0
    · rw [hs, zero_smul, zero_add] at hst
      rcases smul_eq_zero.mp hst with h | h
      · exact ⟨hs, h⟩
      · exact absurd h hn
    · exfalso
      have hsa : s • (A -ᵥ M) = -(t • (N -ᵥ M)) := by
        rw [eq_neg_iff_add_eq_zero]
        exact hst
      have hae : A -ᵥ M = (-(t * s⁻¹)) • (N -ᵥ M) := by
        calc A -ᵥ M = s⁻¹ • (s • (A -ᵥ M)) := (inv_smul_smul₀ hs _).symm
          _ = s⁻¹ • (-(t • (N -ᵥ M))) := by rw [hsa]
          _ = (-(t * s⁻¹)) • (N -ᵥ M) := by
            rw [smul_neg, smul_smul, ← neg_smul, mul_comm]
      have hCline : C ∈ line[ℝ, M, N] := hC.1
      have hDline : D ∈ line[ℝ, M, N] := hD.1
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hCline hDline
      obtain ⟨cC, hcC⟩ := hCline
      obtain ⟨cD, hcD⟩ := hDline
      have hCv : C -ᵥ M = cC • (N -ᵥ M) := by
        rw [← hcC, AffineMap.lineMap_apply]
        simp
      have hDv : D -ᵥ M = cD • (N -ᵥ M) := by
        rw [← hcD, AffineMap.lineMap_apply]
        simp
      have hcol : Collinear ℝ ({A, C, D} : Set Pt) := by
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨M, N -ᵥ M, ?_⟩
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨-(t * s⁻¹), by rw [eq_vadd_iff_vsub_eq]; exact hae⟩
        · exact ⟨cC, by rw [eq_vadd_iff_vsub_eq]; exact hCv⟩
        · exact ⟨cD, by rw [eq_vadd_iff_vsub_eq]; exact hDv⟩
      exact (affineIndependent_iff_not_collinear_set.mp hACD) hcol
  exact Submission.Obl.P_norm_relation.norm_relation_core (d := ‖N -ᵥ M‖)
    hli ha han rfl h1 h2
