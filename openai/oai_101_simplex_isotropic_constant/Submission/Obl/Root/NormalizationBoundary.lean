import Submission.Obl.Root.NormalizationDomain

/-! Quantitative separation of the normalization homotopy from zero on the boundary. -/

open Set
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.NormalizationBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bounded matrix regions used for continuation are convex. -/
theorem normalizationRegion_convex (l u : ℝ) :
    Convex ℝ (normalizationRegion (ι := ι) l u) := by
  let inclusion : selfAdjoint (Matrix ι ι ℝ) →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfloor := (convex_Ici (𝕜 := ℝ) (l • (1 : Matrix ι ι ℝ))).linear_preimage inclusion
  have hnorm := convex_closedBall (0 : selfAdjoint (Matrix ι ι ℝ)) u
  simpa only [normalizationRegion, inclusion, Metric.closedBall, dist_zero_right,
    LinearMap.coe_mk, AddHom.coe_mk, preimage, mem_Ici, ofPred_and] using hfloor.inter hnorm

/-- A continuous nonzero function on a compact set has a uniform positive norm bound. -/
theorem compact_nonzero_norm_lower_bound {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] {s : Set X} (hs : IsCompact s) {f : X → E}
    (hf : ContinuousOn f s) (hzero : ∀ x ∈ s, f x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ε ≤ ‖f x‖ := by
  by_cases hn : s.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn hn hf.norm
    exact ⟨‖f x‖, norm_pos_iff.mpr (hzero x hx), fun y hy => hmin hy⟩
  · exact ⟨1, zero_lt_one, fun x hx => (hn ⟨x, hx⟩).elim⟩

/-- The common continuation domain has a uniform positive boundary gap. -/
theorem exists_uniform_boundary_gap
    (F : ℝ → selfAdjoint (Matrix ι ι ℝ) → selfAdjoint (Matrix ι ι ℝ))
    {l u : ℝ} (hl : 0 < l)
    (hcontinuous : ContinuousOn (fun z => F z.1 z.2)
      (Icc (0 : ℝ) 1 ×ˢ {P : selfAdjoint (Matrix ι ι ℝ) |
        (P : Matrix ι ι ℝ).PosDef}))
    (hbounds : ∀ t ∈ Icc (0 : ℝ) 1, ∀ P : selfAdjoint (Matrix ι ι ℝ),
      (P : Matrix ι ι ℝ).PosDef → F t P = 0 → P ∈ normalizationRegion l u) :
    ∃ Ω : Set (selfAdjoint (Matrix ι ι ℝ)), IsOpen Ω ∧
      IsCompact (closure Ω) ∧ closure Ω ⊆ {P | (P : Matrix ι ι ℝ).PosDef} ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ P : selfAdjoint (Matrix ι ι ℝ),
        (P : Matrix ι ι ℝ).PosDef → F t P = 0 → P ∈ Ω) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ P ∈ frontier Ω,
        ε ≤ ‖F t P‖ := by
  obtain ⟨Ω, ho, hc, hp, hz, hb⟩ := exists_zero_free_homotopy_domain F hl hbounds
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ frontier Ω) :=
    isCompact_Icc.prod (hc.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hsub : Icc (0 : ℝ) 1 ×ˢ frontier Ω ⊆
      Icc (0 : ℝ) 1 ×ˢ {P : selfAdjoint (Matrix ι ι ℝ) |
        (P : Matrix ι ι ℝ).PosDef} :=
    fun z hz => ⟨hz.1, hp (frontier_subset_closure hz.2)⟩
  obtain ⟨ε, he, hε⟩ := compact_nonzero_norm_lower_bound hcompact
    (hcontinuous.mono hsub) (fun z hz => hb z.1 hz.1 z.2 hz.2)
  exact ⟨Ω, ho, hc, hp, hz, ε, he, fun t ht P hP => hε (t,P) ⟨ht,hP⟩⟩

/-- A perturbation smaller than the boundary gap preserves boundary nonvanishing. -/
theorem boundary_nonzero_of_norm_sub_lt {X E : Type*} [NormedAddCommGroup E]
    {s : Set X} {F G : X → E} {ε : ℝ}
    (hgap : ∀ x ∈ s, ε ≤ ‖F x‖) (hclose : ∀ x ∈ s, ‖G x - F x‖ < ε) :
    ∀ x ∈ s, G x ≠ 0 := by
  intro x hx heq
  have h := hclose x hx
  rw [heq, zero_sub, norm_neg] at h
  exact (not_lt_of_ge (hgap x hx)) h

end Submission.Obl.Root.NormalizationBounds
