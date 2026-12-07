-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SphereSeparation/CornerRounding.lean, DifferentialGeometry/Topology/Embedding/FlatCapRounding.lean, DifferentialGeometry/Topology/Embedding/CompactReplacement.lean, DifferentialGeometry/Topology/Embedding/FlatCap.lean, DifferentialGeometry/Topology/SphereSeparation/FlatCapRoundedRegions.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.AmbientCornerRounding
import Submission.DG.Topology.Manifold.SectorRoundingFrontier
import Submission.DG.Topology.SphereSeparation.ReconstructionRegions
import Submission.DG.Topology.Embedding.CylinderCapRounding
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Separation.Hausdorff
import Submission.DG.Topology.Embedding.CylinderCap
import Submission.DG.Topology.SphereSeparation.Transport

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/CornerRounding.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.SphereSeparation.SphereSides

theorem closure_compactSide_smoothAbsQuadrantSet
    {X P : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace P] [CompactSpace P]
    {S T : Set X} (d : SphereSides S) (d' : SphereSides T)
    (e : OpenPartialHomeomorph X (P × (ℝ × ℝ))) {ε : ℝ} (hε : 0 < ε)
    (hraw : ∀ p ∈ e.target, e.symm p ∈ closure d.compactSide ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hstrip : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e.target)
    (hT : T = (S \ e.source) ∪ e.symm '' (e.target ∩
      {p | Real.smoothAbs ε (p.2.1 - p.2.2) = p.2.1 + p.2.2})) :
    closure d'.compactSide = e.smoothAbsQuadrantSet (closure d.compactSide) ε := by
  let C := e.smoothAbsQuadrantSet (closure d.compactSide) ε
  have hC : IsCompact C :=
    e.isCompact_smoothAbsQuadrantSet hε hraw hstrip d.isCompact_closure_compactSide
  have hreg : closure (interior C) = C :=
    e.closure_interior_smoothAbsQuadrantSet hε hraw hstrip
      (by rw [d.interior_closure_compactSide])
  have hfrontA : frontier (closure d.compactSide) = S := by
    rw [frontier, closure_closure, d.interior_closure_compactSide,
      ← d.isOpen_compactSide.frontier_eq, d.frontier_compactSide]
  have hfront : frontier C = T := by
    rw [e.frontier_smoothAbsQuadrantSet hε hraw hstrip, hfrontA, hT]
  have hne : C.Nonempty := by
    obtain ⟨H, _, _⟩ := e.exists_homeomorph_smoothAbs_quadrant
      d.isCompact_closure_compactSide hε hraw hstrip
    obtain ⟨x, hx⟩ := d.compactSide_nonempty
    exact ⟨(H ⟨x, subset_closure hx⟩).val, (H ⟨x, subset_closure hx⟩).property⟩
  have hne' : (interior C).Nonempty := by
    by_contra hn
    have hz := not_nonempty_iff_eq_empty.mp hn
    rw [hz, closure_empty] at hreg
    exact hne.ne_empty hreg.symm
  have hi : interior C = d'.compactSide := by
    apply d'.eq_compactSide_of_frontier_subset isOpen_interior hne'
      (by rwa [hreg])
    · rw [← hfront]
      exact disjoint_interior_frontier
    · rw [← hfront]
      exact frontier_interior_subset
  rw [← hi, hreg]

theorem closure_compactSide_smoothAbs_reflex
    {X P : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace P] [CompactSpace P]
    {S T : Set X} (d : SphereSides S) (d' : SphereSides T)
    (e : OpenPartialHomeomorph X (P × (ℝ × ℝ))) {ε : ℝ} (hε : 0 < ε)
    (hraw : ∀ p ∈ e.target, e.symm p ∈ closure d.compactSide ↔ p.2.1 ≤ 0 ∨ p.2.2 ≤ 0)
    (hstrip : (univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε ⊆ e.target)
    (hT : T = (S \ e.source) ∪ e.symm '' (e.target ∩
      {p | Real.smoothAbs ε (p.2.1 - p.2.2) = p.2.1 + p.2.2})) :
    closure d'.compactSide = (closure d.compactSide \ e.source) ∪ e.symm ''
      (e.target ∩ {p | p.2.1 + p.2.2 ≤ Real.smoothAbs ε (p.2.1 - p.2.2)}) := by
  have himg : e.symm.IsImage {p : P × (ℝ × ℝ) | p.2.1 ≤ 0 ∨ p.2.2 ≤ 0}
      (closure d.compactSide) := fun p hp => hraw p hp
  have hext := himg.interior.compl
  rw [d.interior_closure_compactSide, ← closure_compl] at hext
  have hmodel : {p : P × (ℝ × ℝ) | p.2.1 ≤ 0 ∨ p.2.2 ≤ 0}ᶜ =
      univ ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by ext p; simp
  rw [hmodel, closure_prod_eq, closure_prod_eq, closure_univ, closure_Ioi] at hext
  have hquad : ∀ p ∈ e.target, e.symm p ∈ d.compactSideᶜ ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
    intro p hp
    simpa only [mem_prod, mem_univ, true_and, mem_Ici, Prod.le_def] using hext hp
  obtain ⟨H, _, _, _, _, _, _, hHquad, hHreflex⟩ := e.exists_homeomorph_smoothAbs_corner hε hstrip
  have hsmall : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆ e.target := by
    intro p hp
    apply hstrip
    refine ⟨mem_univ _, mem_closedBall_zero_iff.mpr ?_⟩
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hp.1, abs_of_nonneg hp.2.1, max_le_iff]
    constructor <;> linarith [hp.1, hp.2.1, hp.2.2]
  have hfront : frontier (H '' closure d.compactSide) = T := by
    have hfrontB : frontier (closure d.compactSide) = S := by
      rw [frontier, closure_closure, d.interior_closure_compactSide,
        ← d.isOpen_compactSide.frontier_eq, d.frontier_compactSide]
    have hfrontA : frontier d.compactSideᶜ = S := by rw [frontier_compl, d.frontier_compactSide]
    rw [← H.image_frontier, hfrontB, ← hfrontA, H.image_frontier, hHquad _ hquad,
      e.frontier_smoothAbsQuadrantSet hε hquad hsmall, hfrontA, ← hT]
  have hreg : closure (interior (H '' closure d.compactSide)) = H '' closure d.compactSide := by
    rw [← H.image_interior, ← H.image_closure, d.interior_closure_compactSide]
  have hi : interior (H '' closure d.compactSide) = d'.compactSide := by
    apply d'.eq_compactSide_of_frontier_subset isOpen_interior
    · rw [← H.image_interior, d.interior_closure_compactSide]
      exact d.compactSide_nonempty.image H
    · rw [hreg]
      exact d.isCompact_closure_compactSide.image H.continuous
    · rw [← hfront]
      exact disjoint_interior_frontier
    · rw [← hfront]
      exact frontier_interior_subset
  rw [← hi, hreg, hHreflex _ hraw]


end DifferentialGeometry.Topology.SphereSeparation.SphereSides
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/CornerRounding.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/FlatCapRounding.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace Diffeomorph

private theorem range_cylinderCap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ} (ha : 0 < a) :
    range (EuclideanGeometry.cylinderCap (E := E) a) =
      EuclideanGeometry.cylinderCap a '' closedBall (0 : E) 1 ∪ sphere (0 : E) 1 ×ˢ Ioi (0 : ℝ) := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : ‖x‖ ≤ 1
    · exact Or.inl ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩
    · have hn : 1 < ‖x‖ := lt_of_not_ge hx
      have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one hn
      rw [EuclideanGeometry.cylinderCap_of_norm_sq_ge a (by nlinarith)]
      refine Or.inr ⟨?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hxpos, inv_mul_cancel₀ hxpos.ne']
      · show 0 < a * (‖x‖ ^ 2 - 1)
        exact mul_pos ha (by nlinarith)
  · rintro (⟨x, _, rfl⟩ | ⟨hp, ht⟩)
    · exact mem_range_self x
    · exact ⟨Real.sqrt (1 + p.2 / a) • p.1,
        EuclideanGeometry.cylinderCap_sqrt_smul ha.ne'
          (by have := div_pos ht ha; linarith) (mem_sphere_zero_iff_norm.mp hp)⟩

private theorem range_cap_replacement
    {M E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e f : M → F} (Ψ : E × ℝ → F) (χ : E → M) {D : Set M} {a : ℝ}
    (hχD : χ '' closedBall (0 : E) 1 = D)
    (hcap : ∀ x ∈ closedBall (0 : E) 1, f (χ x) = Ψ (EuclideanGeometry.cylinderCap a x))
    (hfix : EqOn f e Dᶜ) :
    range f = Ψ '' (EuclideanGeometry.cylinderCap a '' closedBall (0 : E) 1) ∪ e '' Dᶜ := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    by_cases hy : y ∈ D
    · obtain ⟨x, hx, rfl⟩ := hχD.symm.subset hy
      exact Or.inl ⟨EuclideanGeometry.cylinderCap a x, ⟨x, hx, rfl⟩, (hcap x hx).symm⟩
    · exact Or.inr ⟨y, hy, (hfix hy).symm⟩
  · rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨χ x, hcap x hx⟩
    · exact ⟨y, hfix hy⟩

private theorem exists_replacement_rounding_of_pos
    {X E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e f : X → F} (Ψ : (E × ℝ) ≃ₘ[ℝ] F) (χ : E → X)
    {D : Set X} {R b a ε : ℝ} (hR : 1 < R) (ha : 0 < a) (hab : a < b)
    (hε : 0 < ε) (hε1 : ε < 1) (hεb : ε < b)
    (hχD : χ '' closedBall (0 : E) 1 = D)
    (hcap : ∀ x ∈ closedBall (0 : E) 1,
      f (χ x) = Ψ (EuclideanGeometry.cylinderCap a x))
    (hfix : EqOn f e Dᶜ)
    (hret : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
      Ψ p ∈ e '' Dᶜ ↔ ‖p.1‖ = 1 ∧ 0 < p.2) :
    ∃ Φ : F ≃ₘ[ℝ] F,
      range (Φ ∘ f) =
        (range f \ Ψ '' (ball (0 : E) R ×ˢ Ioo (-b) b)) ∪
        Ψ '' {p : E × ℝ | p ∈ ball 0 R ×ˢ Ioo (-b) b ∧
          Real.smoothAbs ε (1 - ‖p.1‖ ^ 2 - p.2) = 1 - ‖p.1‖ ^ 2 + p.2} ∧
      ∃ K : Set F, IsCompact K ∧
        K ⊆ Ψ '' (ball (0 : E) R ×ˢ Ioo (-b) b) ∧
        EqOn Φ id Kᶜ ∧ EqOn Φ.symm id Kᶜ := by
  let U := ball (0 : E) R ×ˢ Ioo (-b) b
  let T : Set (E × ℝ) :=
    {p | Real.smoothAbs ε (1 - ‖p.1‖ ^ 2 - p.2) = 1 - ‖p.1‖ ^ 2 + p.2}
  have hU : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hslab : closedBall (0 : E) 1 ×ˢ Icc (-a) ε ⊆ U := by
    intro p hp
    exact ⟨closedBall_subset_ball hR hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  obtain ⟨H, hHrange, C, hC, hCU, hHfix, hHifix⟩ :=
    Diffeomorph.exists_diffeomorph_cylinderCap_rounding ha hε hε1 hU hslab
  have hHU (p : E × ℝ) : H p ∈ U ↔ p ∈ U := by
    constructor
    · intro hp
      by_contra hn
      have hpc : p ∉ C := fun h => hn (hCU h)
      rw [hHfix hpc] at hp
      exact hn hp
    · intro hp
      by_contra hn
      have hpc : H p ∉ C := fun h => hn (hCU h)
      have hh := hHifix hpc
      rw [H.symm_apply_apply] at hh
      exact hn ((congrArg (fun q => q ∈ U) hh).mp hp)
  have hHinvU (p : E × ℝ) : H.symm p ∈ U ↔ p ∈ U := by
    simpa only [H.apply_symm_apply] using (hHU (H.symm p)).symm
  have hfU (p : E × ℝ) (hp : p ∈ U) :
      Ψ p ∈ range f ↔ p ∈ range (EuclideanGeometry.cylinderCap a) := by
    rw [range_cap_replacement Ψ χ hχD hcap hfix, range_cylinderCap ha]
    simp only [mem_union, mem_prod, mem_Ioi, mem_sphere_zero_iff_norm]
    rw [hret p hp]
    constructor
    · rintro (⟨q, hq, hqp⟩ | hq)
      · exact Or.inl (Ψ.injective hqp ▸ hq)
      · exact Or.inr hq
    · rintro (hq | hq)
      · exact Or.inl ⟨p, hq, rfl⟩
      · exact Or.inr hq
  let Φ := Ψ.symm.trans (H.trans Ψ)
  have hmem (p : E × ℝ) :
      Ψ p ∈ range (Φ ∘ f) ↔ Ψ (H.symm p) ∈ range f := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      have hy' : Ψ (H (Ψ.symm (f y))) = Ψ p := hy
      have hh := congrArg H.symm (Ψ.injective hy')
      rw [H.symm_apply_apply] at hh
      exact (Ψ.apply_symm_apply (f y)).symm.trans (congrArg Ψ hh)
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      change Ψ (H (Ψ.symm (f y))) = Ψ p
      rw [hy, Ψ.symm_apply_apply, H.apply_symm_apply]
  have hlocal (p : E × ℝ) (hp : p ∈ U) :
      Ψ p ∈ range (Φ ∘ f) ↔ p ∈ T := by
    rw [hmem, hfU _ ((hHinvU p).mpr hp)]
    constructor
    · intro hh
      exact hHrange.subset ⟨H.symm p, hh, H.apply_symm_apply p⟩
    · intro hh
      obtain ⟨q, hq, hqp⟩ := hHrange.symm.subset hh
      simpa only [← hqp, H.symm_apply_apply] using hq
  have houter (p : E × ℝ) (hp : p ∉ U) :
      Ψ p ∈ range (Φ ∘ f) ↔ Ψ p ∈ range f := by
    rw [hmem, hHifix (fun h => hp (hCU h))]
    rfl
  refine ⟨Φ, ?_, Ψ '' C, hC.image Ψ.continuous, image_mono hCU, ?_, ?_⟩
  · ext y
    let p := Ψ.symm y
    have hpy : Ψ p = y := Ψ.apply_symm_apply y
    rw [← hpy]
    by_cases hp : p ∈ U
    · rw [hlocal p hp]
      constructor
      · intro hh
        exact Or.inr ⟨p, ⟨hp, hh⟩, rfl⟩
      · rintro (⟨_, hn⟩ | ⟨q, hq, hqp⟩)
        · exact False.elim (hn ⟨p, hp, rfl⟩)
        · exact Ψ.injective hqp ▸ hq.2
    · rw [houter p hp]
      constructor
      · intro hh
        refine Or.inl ⟨hh, ?_⟩
        rintro ⟨q, hq, hqp⟩
        exact hp (Ψ.injective hqp ▸ hq)
      · rintro (⟨hh, _⟩ | ⟨q, hq, hqp⟩)
        · exact hh
        · exact False.elim (hp (Ψ.injective hqp ▸ hq.1))
  · intro y hy
    have hc : Ψ.symm y ∉ C := by
      intro hc
      exact hy ⟨Ψ.symm y, hc, Ψ.apply_symm_apply y⟩
    change Ψ (H (Ψ.symm y)) = y
    rw [hHfix hc, id_eq, Ψ.apply_symm_apply]
  · intro y hy
    have hc : Ψ.symm y ∉ C := by
      intro hc
      exact hy ⟨Ψ.symm y, hc, Ψ.apply_symm_apply y⟩
    change Ψ (H.symm (Ψ.symm y)) = y
    rw [hHifix hc, id_eq, Ψ.apply_symm_apply]

theorem exists_cylinderCap_replacement_rounding
    {X E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e f : X → F} (Ψ : (E × ℝ) ≃ₘ[ℝ] F) (χ : E → X)
    {D : Set X} {R b a ε σ : ℝ} (hR : 1 < R) (ha : 0 < a) (hab : a < b)
    (hε : 0 < ε) (hε1 : ε < 1) (hεb : ε < b) (hσ : σ = 1 ∨ σ = -1)
    (hχD : χ '' closedBall (0 : E) 1 = D)
    (hcap : ∀ x ∈ closedBall (0 : E) 1,
      f (χ x) = Ψ (EuclideanGeometry.cylinderCap (σ * a) x))
    (hfix : EqOn f e Dᶜ)
    (hret : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
      Ψ p ∈ e '' Dᶜ ↔ ‖p.1‖ = 1 ∧ 0 < σ * p.2) :
    ∃ Φ : F ≃ₘ[ℝ] F,
      range (Φ ∘ f) =
        (range f \ Ψ '' (ball (0 : E) R ×ˢ Ioo (-b) b)) ∪
        Ψ '' {p : E × ℝ | p ∈ ball 0 R ×ˢ Ioo (-b) b ∧
          Real.smoothAbs ε (1 - ‖p.1‖ ^ 2 - σ * p.2) = 1 - ‖p.1‖ ^ 2 + σ * p.2} ∧
      ∃ K : Set F, IsCompact K ∧
        K ⊆ Ψ '' (ball (0 : E) R ×ˢ Ioo (-b) b) ∧
        EqOn Φ id Kᶜ ∧ EqOn Φ.symm id Kᶜ := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hcap hret ⊢
    exact exists_replacement_rounding_of_pos Ψ χ hR ha hab hε hε1 hεb hχD hcap hfix hret
  · simp only [neg_one_mul] at hcap hret ⊢
    let J : (E × ℝ) ≃ₘ[ℝ] (E × ℝ) :=
      ((ContinuousLinearEquiv.refl ℝ E).prodCongr
        (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ)).toDiffeomorph
    have hJ (p : E × ℝ) : J p = (p.1, -p.2) := rfl
    have hJJ (p : E × ℝ) : J (J p) = p := by simp only [hJ, neg_neg]
    let Ψ' := J.trans Ψ
    let U := ball (0 : E) R ×ˢ Ioo (-b) b
    have hJU (p : E × ℝ) : J p ∈ U ↔ p ∈ U := by
      change (p.1 ∈ ball 0 R ∧ -p.2 ∈ Ioo (-b) b) ↔ p ∈ U
      constructor <;> intro hp <;> exact ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩
    have hcap' : ∀ x ∈ closedBall (0 : E) 1,
        f (χ x) = Ψ' (EuclideanGeometry.cylinderCap a x) := by
      intro x hx
      change f (χ x) = Ψ ((EuclideanGeometry.cylinderCap a x).1,
        -(EuclideanGeometry.cylinderCap a x).2)
      simpa only [EuclideanGeometry.cylinderCap_neg] using hcap x hx
    have hret' : ∀ p ∈ U, Ψ' p ∈ e '' Dᶜ ↔ ‖p.1‖ = 1 ∧ 0 < p.2 := by
      intro p hp
      change Ψ (p.1, -p.2) ∈ e '' Dᶜ ↔ ‖p.1‖ = 1 ∧ 0 < p.2
      simpa only [hJ, neg_neg] using hret (J p) ((hJU p).mpr hp)
    have hUeq : Ψ' '' U = Ψ '' U := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨J p, (hJU p).mpr hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨J p, (hJU p).mpr hp, ?_⟩
        change Ψ (J (J p)) = Ψ p
        rw [hJJ]
    have hTeq : Ψ' '' {p : E × ℝ | p ∈ U ∧
        Real.smoothAbs ε (1 - ‖p.1‖ ^ 2 - p.2) = 1 - ‖p.1‖ ^ 2 + p.2} =
        Ψ '' {p : E × ℝ | p ∈ U ∧
          Real.smoothAbs ε (1 - ‖p.1‖ ^ 2 - -p.2) = 1 - ‖p.1‖ ^ 2 + -p.2} := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨J p, ⟨(hJU p).mpr hp.1, by simpa only [hJ, neg_neg] using hp.2⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨J p, ⟨(hJU p).mpr hp.1, ?_⟩, ?_⟩
        · simpa only [hJ] using hp.2
        · change Ψ (J (J p)) = Ψ p
          rw [hJJ]
    obtain ⟨Φ, hΦ, K, hK, hKU, hfixΦ, hfixΦi⟩ :=
      exists_replacement_rounding_of_pos Ψ' χ hR ha hab hε hε1 hεb hχD hcap' hfix hret'
    refine ⟨Φ, ?_, K, hK, ?_, hfixΦ, hfixΦi⟩
    · change range (Φ ∘ f) = (range f \ Ψ '' U) ∪ _
      change range (Φ ∘ f) = (range f \ Ψ' '' U) ∪ _ at hΦ
      rw [hUeq, hTeq] at hΦ
      exact hΦ
    · exact hUeq ▸ hKU

theorem exists_flat_cap_rounding
    {X E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e f g : X → F} (Ψ : (E × ℝ) ≃ₘ[ℝ] F) (χ : E → X)
    {D : Set X} {R b a ε σ : ℝ} (hR : 1 < R) (ha : 0 < a) (hab : a < b)
    (hε : 0 < ε) (hε1 : ε < 1) (hεb : ε < b) (hσ : σ = 1 ∨ σ = -1)
    (hχD : χ '' closedBall (0 : E) 1 = D)
    (hcap : ∀ x ∈ closedBall (0 : E) 1,
      f (χ x) = Ψ (EuclideanGeometry.cylinderCap (σ * a) x))
    (hflat : ∀ x ∈ closedBall (0 : E) 1, g (χ x) = Ψ (x, 0))
    (hfix : EqOn f e Dᶜ) (hgfix : EqOn g e Dᶜ)
    (hret : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
      Ψ p ∈ e '' Dᶜ ↔ ‖p.1‖ = 1 ∧ 0 < σ * p.2) :
    ∃ Φ : F ≃ₘ[ℝ] F,
      range (Φ ∘ f) =
        (range g \ Ψ '' (ball (0 : E) R ×ˢ Ioo (-b) b)) ∪
        Ψ '' {p : E × ℝ | p ∈ ball 0 R ×ˢ Ioo (-b) b ∧
          Real.smoothAbs ε (1 - ‖p.1‖ ^ 2 - σ * p.2) = 1 - ‖p.1‖ ^ 2 + σ * p.2} ∧
      ∃ K : Set F, IsCompact K ∧
        K ⊆ Ψ '' (ball (0 : E) R ×ˢ Ioo (-b) b) ∧
        EqOn Φ id Kᶜ ∧ EqOn Φ.symm id Kᶜ := by
  let U := ball (0 : E) R ×ˢ Ioo (-b) b
  have hb : 0 < b := ha.trans hab
  have hcapU (x : E) (hx : x ∈ closedBall 0 1) :
      EuclideanGeometry.cylinderCap (σ * a) x ∈ U := by
    have hn := mem_closedBall_zero_iff.mp hx
    have ht := EuclideanGeometry.cylinderCap_snd_mem_Icc ha.le hn
    refine ⟨mem_ball_zero_iff.mpr ((EuclideanGeometry.norm_cylinderCap_fst_le_one _ _).trans_lt hR), ?_⟩
    rcases hσ with rfl | rfl
    · simp only [one_mul]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · simp only [neg_one_mul, EuclideanGeometry.cylinderCap_neg]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd (x : X) (hx : x ∈ D) : f x ∈ Ψ '' U ∧ g x ∈ Ψ '' U := by
    obtain ⟨y, hy, rfl⟩ := hχD.symm.subset hx
    constructor
    · exact ⟨_, hcapU y hy, (hcap y hy).symm⟩
    · exact ⟨(y, 0), ⟨closedBall_subset_ball hR hy, by linarith, hb⟩, (hflat y hy).symm⟩
  have houter : range f \ Ψ '' U = range g \ Ψ '' U := by
    ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, hn⟩
      have hx : x ∈ Dᶜ := fun hx => hn (hd x hx).1
      exact ⟨⟨x, (hgfix hx).trans (hfix hx).symm⟩, hn⟩
    · rintro ⟨⟨x, rfl⟩, hn⟩
      have hx : x ∈ Dᶜ := fun hx => hn (hd x hx).2
      exact ⟨⟨x, (hfix hx).trans (hgfix hx).symm⟩, hn⟩
  obtain ⟨Φ, hΦ, hK⟩ :=
    exists_cylinderCap_replacement_rounding Ψ χ hR ha hab hε hε1 hεb hσ hχD hcap hfix hret
  exact ⟨Φ, houter ▸ hΦ, hK⟩

end Diffeomorph
end
-- ====== end DifferentialGeometry/Topology/Embedding/FlatCapRounding.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/CompactReplacement.lean ======
section


open Set

namespace Topology.IsEmbedding

variable {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]

theorem exists_replacement_of_isClosed
    {e g : X → Y} (he : IsEmbedding e) {D : Set X} (hD : IsClosed D)
    (hg : ContinuousOn g D) (hginj : InjOn g D)
    (hboundary : EqOn g e (frontier D))
    (hdisj : Disjoint (g '' D) (e '' Dᶜ)) :
    ∃ f : X → Y, IsEmbedding f ∧ EqOn f g D ∧ EqOn f e Dᶜ ∧
      range f = g '' D ∪ e '' Dᶜ := by
  classical
  let f := D.piecewise g e
  have hf : Continuous f := continuous_piecewise hboundary
    (hD.closure_eq.symm ▸ hg) he.continuous.continuousOn
  have hfinj : Function.Injective f := (injective_piecewise_iff D).mpr
    ⟨hginj, he.injective.injOn, fun x hx y hy hxy =>
      disjoint_left.mp hdisj (mem_image_of_mem g hx) ⟨y, hy, hxy.symm⟩⟩
  exact ⟨f, (hf.isClosedEmbedding hfinj).isEmbedding,
    piecewise_eqOn D g e, piecewise_eqOn_compl D g e, range_piecewise D g e⟩

theorem exists_replacement_of_openPartialHomeomorph
    {e : X → Y} (he : IsEmbedding e)
    (φ : OpenPartialHomeomorph Z X) {K : Set Z} (hK : IsCompact K)
    (hKφ : K ⊆ φ.source) {g : Z → Y}
    (hg : ContinuousOn g K) (hginj : InjOn g K)
    (hboundary : ∀ x ∈ frontier K, g x = e (φ x))
    (hdisj : Disjoint (g '' K) (e '' (φ '' K)ᶜ)) :
    ∃ f : X → Y, IsEmbedding f ∧ (∀ x ∈ K, f (φ x) = g x) ∧
      EqOn f e (φ '' K)ᶜ ∧ range f = g '' K ∪ e '' (φ '' K)ᶜ := by
  let _ : T2Space X := he.t2Space
  let D := φ '' K
  have hDc : IsClosed D := (hK.image_of_continuousOn (φ.continuousOn.mono hKφ)).isClosed
  have hDφ : D ⊆ φ.target := fun _ hx => by
    obtain ⟨x, hx, rfl⟩ := hx
    exact φ.map_source (hKφ hx)
  have hφD : φ.IsImage K D := by
    intro x hx
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (φ.injOn (hKφ hy) hx hyx) ▸ hy
    · exact mem_image_of_mem φ
  have hmaps : MapsTo φ.symm D K := by
    intro y hy
    exact (hφD.symm (hDφ hy)).mpr hy
  have hboundary' : EqOn (g ∘ φ.symm) e (frontier D) := by
    intro y hy
    have hyD : y ∈ D := hDc.closure_eq ▸ frontier_subset_closure hy
    have hx := (hφD.symm.frontier (hDφ hyD)).mpr hy
    change g (φ.symm y) = e y
    rw [hboundary (φ.symm y) hx, φ.right_inv (hDφ hyD)]
  have himage : (g ∘ φ.symm) '' D = g '' K := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_image_of_mem g (hmaps hx)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨φ x, mem_image_of_mem φ hx, congrArg g (φ.left_inv (hKφ hx))⟩
  obtain ⟨f, hf, hformula, hfix, hrange⟩ := he.exists_replacement_of_isClosed hDc
    (hg.comp (φ.symm.continuousOn.mono hDφ) hmaps)
    (hginj.comp (φ.symm.injOn.mono hDφ) hmaps)
    hboundary' (himage.symm ▸ hdisj)
  refine ⟨f, hf, ?_, hfix, hrange.trans ?_⟩
  · intro x hx
    exact (hformula (mem_image_of_mem φ hx)).trans (congrArg g (φ.left_inv (hKφ hx)))
  · rw [himage]

end Topology.IsEmbedding
end
-- ====== end DifferentialGeometry/Topology/Embedding/CompactReplacement.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/FlatCap.lean ======
section


open Set Metric

namespace EuclideanGeometry

theorem mem_range_flat_cap_iff
    {X E F : Type*} [NormedAddCommGroup E]
    {e g : X → F} {Ψ : E × ℝ → F} (hΨ : Function.Injective Ψ) (χ : E → X)
    {D : Set X} {U : Set (E × ℝ)} {r σ : ℝ} (hχD : χ '' closedBall (0 : E) r = D)
    (hflat : ∀ x ∈ closedBall (0 : E) r, g (χ x) = Ψ (x, 0))
    (hgfix : EqOn g e Dᶜ)
    (hret : ∀ p ∈ U,
      Ψ p ∈ e '' Dᶜ ↔ ‖p.1‖ = r ∧ 0 < σ * p.2) :
    ∀ p ∈ U,
      Ψ p ∈ range g ↔ (‖p.1‖ ≤ r ∧ p.2 = 0) ∨ (‖p.1‖ = r ∧ 0 < σ * p.2) := by
  intro p hp
  constructor
  · rintro ⟨x, hx⟩
    by_cases hxD : x ∈ D
    · obtain ⟨y, hy, rfl⟩ := hχD.symm.subset hxD
      have he : p = (y, 0) := hΨ (hx.symm.trans (hflat y hy))
      exact Or.inl ⟨by rw [he]; exact mem_closedBall_zero_iff.mp hy, by rw [he]⟩
    · exact Or.inr ((hret p hp).mp ⟨x, hxD, (hgfix hxD).symm.trans hx⟩)
  · rintro (⟨hn, ht⟩ | hh)
    · refine ⟨χ p.1, (hflat p.1 (mem_closedBall_zero_iff.mpr hn)).trans ?_⟩
      congr 1
      exact Prod.ext rfl ht.symm
    · obtain ⟨x, hx, hxp⟩ := (hret p hp).mpr hh
      exact ⟨x, (hgfix hx).trans hxp⟩

end EuclideanGeometry

namespace Topology.IsEmbedding

variable {X Y E : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E]

theorem exists_flat_cap_replacement
    {e : X → Y} (he : IsEmbedding e) {Ψ : E × ℝ → Y} (hΨ : IsEmbedding Ψ)
    (χ : OpenPartialHomeomorph E X) (hχ : closedBall (0 : E) 1 ⊆ χ.source)
    {a : ℝ} {f : X → Y} (hf : Continuous f)
    (hcap : ∀ x ∈ closedBall (0 : E) 1, f (χ x) = Ψ (EuclideanGeometry.cylinderCap a x))
    (hfix : EqOn f e (χ '' closedBall (0 : E) 1)ᶜ)
    (hdisj : Disjoint (Ψ '' (closedBall (0 : E) 1 ×ˢ {0}))
      (e '' (χ '' closedBall (0 : E) 1)ᶜ)) :
    ∃ g : X → Y, IsEmbedding g ∧
      (∀ x ∈ closedBall (0 : E) 1, g (χ x) = Ψ (x, 0)) ∧
      EqOn g e (χ '' closedBall (0 : E) 1)ᶜ ∧
      range g = Ψ '' (closedBall (0 : E) 1 ×ˢ {0}) ∪
        e '' (χ '' closedBall (0 : E) 1)ᶜ := by
  have hχimage : χ.IsImage (closedBall (0 : E) 1) (χ '' closedBall (0 : E) 1) := by
    intro x hx
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (χ.injOn (hχ hy) hx hyx) ▸ hy
    · exact mem_image_of_mem χ
  have hboundary : ∀ x ∈ frontier (closedBall (0 : E) 1), Ψ (x, 0) = e (χ x) := by
    intro x hx
    have hxball := sphere_subset_closedBall (frontier_closedBall_subset_sphere hx)
    have hxfront := (hχimage.frontier (hχ hxball)).mpr hx
    have hxcompl : χ x ∈ closure (χ '' closedBall (0 : E) 1)ᶜ := by
      apply frontier_subset_closure
      rwa [frontier_compl]
    rw [← EuclideanGeometry.cylinderCap_of_norm_eq_one a
      (mem_sphere_zero_iff_norm.mp (frontier_closedBall_subset_sphere hx)), ← hcap x hxball]
    exact hfix.closure hf he.continuous hxcompl
  have himage : (fun x : E => Ψ (x, 0)) '' closedBall 0 1 =
      Ψ '' (closedBall (0 : E) 1 ×ˢ {0}) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨x, hx, rfl⟩
  obtain ⟨g, hg, hformula, hgfix, hgrange⟩ := he.exists_replacement_of_openPartialHomeomorph χ
    (isCompact_closedBall 0 1) hχ
    (hΨ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun x _ y _ hxy => congrArg Prod.fst (hΨ.injective hxy))
    hboundary (himage.symm ▸ hdisj)
  exact ⟨g, hg, hformula, hgfix, himage ▸ hgrange⟩

theorem exists_flat_cap_replacement_of_cylinder_side
    {e : X → Y} (he : IsEmbedding e) {Ψ : E × ℝ → Y} (hΨ : IsEmbedding Ψ)
    (χ : OpenPartialHomeomorph E X) (hχ : closedBall (0 : E) 1 ⊆ χ.source)
    {a R ε σ : ℝ} (hR : 1 < R) (hε : 0 < ε) {f : X → Y} (hf : Continuous f)
    (hcap : ∀ x ∈ closedBall (0 : E) 1, f (χ x) = Ψ (EuclideanGeometry.cylinderCap a x))
    (hfix : EqOn f e (χ '' closedBall (0 : E) 1)ᶜ)
    (hside : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-ε) ε,
      Ψ p ∈ e '' (χ '' closedBall (0 : E) 1)ᶜ → 0 < σ * p.2) :
    ∃ g : X → Y, IsEmbedding g ∧
      (∀ x ∈ closedBall (0 : E) 1, g (χ x) = Ψ (x, 0)) ∧
      EqOn g e (χ '' closedBall (0 : E) 1)ᶜ ∧
      range g = Ψ '' (closedBall (0 : E) 1 ×ˢ {0}) ∪
        e '' (χ '' closedBall (0 : E) 1)ᶜ := by
  apply he.exists_flat_cap_replacement hΨ χ hχ hf hcap hfix
  apply disjoint_left.mpr
  rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ hy
  have ht0 : t = 0 := ht
  subst t
  have hh := hside (x, 0)
    ⟨closedBall_subset_ball hR hx, neg_lt_zero.mpr hε, hε⟩ hy
  simp at hh

theorem exists_two_flat_cap_replacements
    {e : X → Y} (he : IsEmbedding e) {Ψ : E × ℝ → Y} (hΨ : IsEmbedding Ψ)
    (χ : Fin 2 → OpenPartialHomeomorph E X) {D : Fin 2 → Set X}
    {a σ : Fin 2 → ℝ} {R ε : ℝ} (hR : 1 < R) (hε : 0 < ε)
    (hcover : D 0 ∪ D 1 = univ)
    (hinter : e '' (D 0 ∩ D 1) ⊆ Ψ '' (closedBall (0 : E) 1 ×ˢ {0}))
    (hχ : ∀ i, closedBall (0 : E) 1 ⊆ (χ i).source)
    (hχD : ∀ i, χ i '' closedBall (0 : E) 1 = D i)
    {f : Fin 2 → X → Y} (hf : ∀ i, Continuous (f i))
    (hcap : ∀ i, ∀ x ∈ closedBall (0 : E) 1,
      f i (χ i x) = Ψ (EuclideanGeometry.cylinderCap (a i) x))
    (hfix : ∀ i, EqOn (f i) e (D i)ᶜ)
    (hside : ∀ i, ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-ε) ε,
      Ψ p ∈ e '' (D i)ᶜ ↔ ‖p.1‖ = 1 ∧ 0 < σ i * p.2) :
    ∃ g : Fin 2 → X → Y,
      (∀ i, IsEmbedding (g i) ∧
        (∀ x ∈ closedBall (0 : E) 1, g i (χ i x) = Ψ (x, 0)) ∧
        EqOn (g i) e (D i)ᶜ ∧
        (range (g i) = Ψ '' (closedBall (0 : E) 1 ×ˢ {0}) ∪ e '' (D i)ᶜ) ∧
        ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-ε) ε,
          Ψ p ∈ range (g i) ↔
            (‖p.1‖ ≤ 1 ∧ p.2 = 0) ∨ (‖p.1‖ = 1 ∧ 0 < σ i * p.2)) ∧
      range (g 0) ∩ range (g 1) = Ψ '' (closedBall (0 : E) 1 ×ˢ {0}) ∧
      range (g 0) ∪ range (g 1) = range e ∪ Ψ '' (closedBall (0 : E) 1 ×ˢ {0}) := by
  classical
  have hflat (i : Fin 2) : ∃ g : X → Y, IsEmbedding g ∧
      (∀ x ∈ closedBall (0 : E) 1, g (χ i x) = Ψ (x, 0)) ∧
      EqOn g e (D i)ᶜ ∧
      range g = Ψ '' (closedBall (0 : E) 1 ×ˢ {0}) ∪ e '' (D i)ᶜ := by
    have hfix' : EqOn (f i) e (χ i '' closedBall (0 : E) 1)ᶜ := by
      simpa only [hχD] using hfix i
    have hside' : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-ε) ε,
        Ψ p ∈ e '' (χ i '' closedBall (0 : E) 1)ᶜ → 0 < σ i * p.2 := by
      intro p hp hh
      apply ((hside i p hp).mp _).2
      simpa only [hχD] using hh
    have hh := he.exists_flat_cap_replacement_of_cylinder_side hΨ (χ i) (hχ i) hR hε
      (hf i) (hcap i) hfix' hside'
    simpa only [hχD] using hh
  choose g hg using hflat
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hg i).1, (hg i).2.1, (hg i).2.2.1, (hg i).2.2.2, ?_⟩
    exact EuclideanGeometry.mem_range_flat_cap_iff hΨ.injective (χ i) (hχD i)
      (hg i).2.1 (hg i).2.2.1 (hside i)
  · ext z
    rw [(hg 0).2.2.2, (hg 1).2.2.2]
    constructor
    · rintro ⟨hz0 | hz0, hz1 | hz1⟩
      · exact hz0
      · exact hz0
      · exact hz1
      · obtain ⟨x, hx, rfl⟩ := hz0
        obtain ⟨y, hy, hye⟩ := hz1
        have hyx := he.injective hye
        subst y
        have hc : x ∈ D 0 ∪ D 1 := hcover.symm ▸ mem_univ x
        exact False.elim (hc.elim hx hy)
    · exact fun hz => ⟨Or.inl hz, Or.inl hz⟩
  · ext z
    rw [(hg 0).2.2.2, (hg 1).2.2.2]
    constructor
    · rintro ((hz | hz) | (hz | hz))
      · exact Or.inr hz
      · exact Or.inl (image_subset_range _ _ hz)
      · exact Or.inr hz
      · exact Or.inl (image_subset_range _ _ hz)
    · rintro (⟨x, rfl⟩ | hz)
      · by_cases hx0 : x ∈ D 0
        · by_cases hx1 : x ∈ D 1
          · exact Or.inl (Or.inl (hinter (mem_image_of_mem e ⟨hx0, hx1⟩)))
          · exact Or.inr (Or.inr ⟨x, hx1, rfl⟩)
        · exact Or.inl (Or.inr ⟨x, hx0, rfl⟩)
      · exact Or.inl (Or.inl hz)

end Topology.IsEmbedding
end
-- ====== end DifferentialGeometry/Topology/Embedding/FlatCap.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/FlatCapRoundedRegions.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem smoothAbs_corner_eq_iff {ε u t : ℝ} (hε : 0 < ε) (hεu : ε ≤ u) :
    Real.smoothAbs ε (u - t) = u + t ↔ t = 0 := by
  constructor
  · intro h
    have hl := (Real.smoothAbs.sub_abs_mem_Icc hε (u - t)).1
    have ht : 0 ≤ t := by have := le_abs_self (u - t); linarith
    have hs : ε ≤ u + t := by linarith
    have he : Real.smoothAbs ε |u - t| = Real.smoothAbs ε (u + t) := by
      rw [Real.smoothAbs.abs hε.ne', Real.smoothAbs.eq_self_of_le hε hs]
      exact h
    have hab := (Real.smoothAbs.strictMonoOn_Ici hε).injOn
      (show |u - t| ∈ Ici 0 from abs_nonneg (u - t))
      (show u + t ∈ Ici 0 by change 0 ≤ u + t; linarith) he
    rcases le_total 0 (u - t) with hz | hz
    · rw [abs_of_nonneg hz] at hab
      linarith
    · rw [abs_of_nonpos hz] at hab
      linarith
  · rintro rfl
    simp only [sub_zero, add_zero]
    exact Real.smoothAbs.eq_self_of_le hε hεu

private theorem rounded_flat_cap_boundary_in_corner
    {X E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]
    {g k : X → F} (Ψ : (E × ℝ) ≃ₘ[ℝ] F)
    (c : OpenPartialHomeomorph F (P × (ℝ × ℝ)))
    {R b ε σ ρ : ℝ} (hε : 0 < ε) (hερ : ε < ρ) (hσ : σ = 1 ∨ σ = -1)
    (hsource : c.source = Ψ '' {p : E × ℝ | p ∈ ball 0 R ×ˢ Ioo (-b) b ∧ 1 - ρ < ‖p.1‖ ^ 2})
    (hcoord : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b, 1 - ρ < ‖p.1‖ ^ 2 →
      (c (Ψ p)).2 = (1 - ‖p.1‖ ^ 2, σ * p.2))
    (hraw : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
      Ψ p ∈ range g ↔ (‖p.1‖ ≤ 1 ∧ p.2 = 0) ∨ (‖p.1‖ = 1 ∧ 0 < σ * p.2))
    (hrange : range k = (range g \ Ψ '' (ball (0 : E) R ×ˢ Ioo (-b) b)) ∪
      Ψ '' {p : E × ℝ | p ∈ ball 0 R ×ˢ Ioo (-b) b ∧
        Real.smoothAbs ε (1 - ‖p.1‖ ^ 2 - σ * p.2) = 1 - ‖p.1‖ ^ 2 + σ * p.2}) :
    range k = (range g \ c.source) ∪ c.symm '' (c.target ∩
      {p | Real.smoothAbs ε (p.2.1 - p.2.2) = p.2.1 + p.2.2}) := by
  let U := ball (0 : E) R ×ˢ Ioo (-b) b
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have haxis (p : E × ℝ) (hp : p ∈ U) (hz : ‖p.1‖ ^ 2 ≤ 1 - ρ) :
      (Real.smoothAbs ε (1 - ‖p.1‖ ^ 2 - σ * p.2) = 1 - ‖p.1‖ ^ 2 + σ * p.2) ↔
        Ψ p ∈ range g := by
    have hn : ‖p.1‖ < 1 := by nlinarith [norm_nonneg p.1]
    rw [hraw p hp]
    simp only [hn.le, true_and, hn.ne, false_and, or_false]
    exact (smoothAbs_corner_eq_iff hε (by linarith : ε ≤ 1 - ‖p.1‖ ^ 2)).trans
      (mul_eq_zero_iff_left hσne)
  have hcU : c.source ⊆ Ψ '' U := by
    rw [hsource]
    exact image_mono (fun _ hp => hp.1)
  have hlocal (p : E × ℝ) (hp : p ∈ U) (hz : 1 - ρ < ‖p.1‖ ^ 2) :
      Ψ p ∈ c.source ∧
      (Real.smoothAbs ε ((c (Ψ p)).2.1 - (c (Ψ p)).2.2) =
        (c (Ψ p)).2.1 + (c (Ψ p)).2.2 ↔
        Real.smoothAbs ε (1 - ‖p.1‖ ^ 2 - σ * p.2) = 1 - ‖p.1‖ ^ 2 + σ * p.2) := by
    refine ⟨hsource ▸ ⟨p, ⟨hp, hz⟩, rfl⟩, ?_⟩
    rw [hcoord p hp hz]
  rw [hrange]
  ext y
  constructor
  · rintro (⟨hy, hn⟩ | ⟨p, hp, rfl⟩)
    · exact Or.inl ⟨hy, fun h => hn (hcU h)⟩
    · by_cases hz : ‖p.1‖ ^ 2 ≤ 1 - ρ
      · refine Or.inl ⟨(haxis p hp.1 hz).mp hp.2, ?_⟩
        rw [hsource]
        rintro ⟨q, hq, hqp⟩
        have he : q = p := Ψ.injective hqp
        exact (not_lt_of_ge hz) (he ▸ hq.2)
      · have hc := hlocal p hp.1 (lt_of_not_ge hz)
        exact Or.inr ⟨c (Ψ p), ⟨c.map_source hc.1, hc.2.mpr hp.2⟩, c.left_inv hc.1⟩
  · rintro (⟨hy, hn⟩ | ⟨q, hq, rfl⟩)
    · by_cases hU : y ∈ Ψ '' U
      · obtain ⟨p, hp, rfl⟩ := hU
        have hz : ‖p.1‖ ^ 2 ≤ 1 - ρ := by
          by_contra hz
          exact hn (hlocal p hp (lt_of_not_ge hz)).1
        exact Or.inr ⟨p, ⟨hp, (haxis p hp hz).mpr hy⟩, rfl⟩
      · exact Or.inl ⟨hy, hU⟩
    · have hs := c.map_target hq.1
      rw [hsource] at hs
      obtain ⟨p, hp, hpc⟩ := hs
      have he : c (Ψ p) = q := by rw [hpc, c.right_inv hq.1]
      refine Or.inr ⟨p, ⟨hp.1, ?_⟩, hpc⟩
      apply (hlocal p hp.1 hp.2).2.mp
      rw [he]
      exact hq.2

private theorem exists_diffeomorph_flat_cap_rounding_boundary
    {X E F P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace P]
    {e f g : X → F}
    (Ψ : (E × ℝ) ≃ₘ[ℝ] F) (χ : E → X)
    (c : OpenPartialHomeomorph F (P × (ℝ × ℝ)))
    {D : Set X} {R b a ε σ ρ : ℝ} (hR : 1 < R) (ha : 0 < a) (hab : a < b)
    (hε : 0 < ε) (hε1 : ε < 1) (hεb : ε < b) (hερ : ε < ρ) (hσ : σ = 1 ∨ σ = -1)
    (hχD : χ '' closedBall (0 : E) 1 = D)
    (hcap : ∀ x ∈ closedBall (0 : E) 1,
      f (χ x) = Ψ (EuclideanGeometry.cylinderCap (σ * a) x))
    (hflat : ∀ x ∈ closedBall (0 : E) 1, g (χ x) = Ψ (x, 0))
    (hfix : EqOn f e Dᶜ) (hgfix : EqOn g e Dᶜ)
    (hret : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
      Ψ p ∈ e '' Dᶜ ↔ ‖p.1‖ = 1 ∧ 0 < σ * p.2)
    (hsource : c.source = Ψ '' {p : E × ℝ | p ∈ ball 0 R ×ˢ Ioo (-b) b ∧ 1 - ρ < ‖p.1‖ ^ 2})
    (hcoord : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b, 1 - ρ < ‖p.1‖ ^ 2 →
      (c (Ψ p)).2 = (1 - ‖p.1‖ ^ 2, σ * p.2)) :
    ∃ Φ : F ≃ₘ[ℝ] F,
      range (Φ ∘ f) = (range g \ c.source) ∪ c.symm '' (c.target ∩
        {p | Real.smoothAbs ε (p.2.1 - p.2.2) = p.2.1 + p.2.2}) ∧
      ∃ K : Set F, IsCompact K ∧
        K ⊆ Ψ '' (ball (0 : E) R ×ˢ Ioo (-b) b) ∧
        EqOn Φ id Kᶜ ∧ EqOn Φ.symm id Kᶜ := by
  have htrace := EuclideanGeometry.mem_range_flat_cap_iff Ψ.injective χ hχD hflat hgfix hret
  obtain ⟨Φ, hΦ, hK⟩ := Diffeomorph.exists_flat_cap_rounding Ψ χ hR ha hab hε hε1 hεb hσ
    hχD hcap hflat hfix hgfix hret
  have hboundary := rounded_flat_cap_boundary_in_corner Ψ c hε hερ hσ hsource hcoord htrace hΦ
  exact ⟨Φ, hboundary, hK⟩

theorem exists_diffeomorph_flat_cap_rounding_closure
    {X E F P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace P] [CompactSpace P]
    {e f g : X → F} (df : SphereSides (range f)) (dg : SphereSides (range g))
    (Ψ : (E × ℝ) ≃ₘ[ℝ] F) (χ : E → X)
    (c : OpenPartialHomeomorph F (P × (ℝ × ℝ)))
    {D : Set X} {R b a ε σ ρ : ℝ} (hR : 1 < R) (ha : 0 < a) (hab : a < b)
    (hε : 0 < ε) (hε1 : ε < 1) (hεb : ε < b) (hερ : ε < ρ) (hσ : σ = 1 ∨ σ = -1)
    (hχD : χ '' closedBall (0 : E) 1 = D)
    (hcap : ∀ x ∈ closedBall (0 : E) 1,
      f (χ x) = Ψ (EuclideanGeometry.cylinderCap (σ * a) x))
    (hflat : ∀ x ∈ closedBall (0 : E) 1, g (χ x) = Ψ (x, 0))
    (hfix : EqOn f e Dᶜ) (hgfix : EqOn g e Dᶜ)
    (hret : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
      Ψ p ∈ e '' Dᶜ ↔ ‖p.1‖ = 1 ∧ 0 < σ * p.2)
    (hsource : c.source = Ψ '' {p : E × ℝ | p ∈ ball 0 R ×ˢ Ioo (-b) b ∧ 1 - ρ < ‖p.1‖ ^ 2})
    (hcoord : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b, 1 - ρ < ‖p.1‖ ^ 2 →
      (c (Ψ p)).2 = (1 - ‖p.1‖ ^ 2, σ * p.2))
    (hraw : ∀ p ∈ c.target,
      c.symm p ∈ closure dg.compactSide ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hstrip : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      c.target) :
    ∃ Φ : F ≃ₘ[ℝ] F,
      Φ '' closure df.compactSide = c.smoothAbsQuadrantSet (closure dg.compactSide) ε ∧
      ∃ K : Set F, IsCompact K ∧
        K ⊆ Ψ '' (ball (0 : E) R ×ˢ Ioo (-b) b) ∧
        EqOn Φ id Kᶜ ∧ EqOn Φ.symm id Kᶜ := by
  obtain ⟨Φ, hboundary, hK⟩ := exists_diffeomorph_flat_cap_rounding_boundary Ψ χ c hR ha hab
    hε hε1 hεb hερ hσ hχD hcap hflat hfix hgfix hret hsource hcoord
  let d' := df.image Φ.toHomeomorph
  have hrange : Φ '' range f = range (Φ ∘ f) := (Set.range_comp Φ f).symm
  have hround := dg.closure_compactSide_smoothAbsQuadrantSet d' c hε hraw hstrip
    (hrange.trans hboundary)
  have himage : Φ '' closure df.compactSide = closure d'.compactSide := by
    change Φ '' closure df.compactSide = closure (Φ '' df.compactSide)
    exact Φ.toHomeomorph.image_closure df.compactSide
  exact ⟨Φ, himage.trans hround, hK⟩

theorem exists_diffeomorph_flat_cap_reflex_rounding_closure
    {X E F P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace P] [CompactSpace P]
    {e f g : X → F} (df : SphereSides (range f)) (dg : SphereSides (range g))
    (Ψ : (E × ℝ) ≃ₘ[ℝ] F) (χ : E → X)
    (c : OpenPartialHomeomorph F (P × (ℝ × ℝ)))
    {D : Set X} {R b a ε σ ρ : ℝ} (hR : 1 < R) (ha : 0 < a) (hab : a < b)
    (hε : 0 < ε) (hε1 : ε < 1) (hεb : ε < b) (hερ : ε < ρ) (hσ : σ = 1 ∨ σ = -1)
    (hχD : χ '' closedBall (0 : E) 1 = D)
    (hcap : ∀ x ∈ closedBall (0 : E) 1,
      f (χ x) = Ψ (EuclideanGeometry.cylinderCap (σ * a) x))
    (hflat : ∀ x ∈ closedBall (0 : E) 1, g (χ x) = Ψ (x, 0))
    (hfix : EqOn f e Dᶜ) (hgfix : EqOn g e Dᶜ)
    (hret : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
      Ψ p ∈ e '' Dᶜ ↔ ‖p.1‖ = 1 ∧ 0 < σ * p.2)
    (hsource : c.source = Ψ '' {p : E × ℝ | p ∈ ball 0 R ×ˢ Ioo (-b) b ∧ 1 - ρ < ‖p.1‖ ^ 2})
    (hcoord : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b, 1 - ρ < ‖p.1‖ ^ 2 →
      (c (Ψ p)).2 = (1 - ‖p.1‖ ^ 2, σ * p.2))
    (hraw : ∀ p ∈ c.target,
      c.symm p ∈ closure dg.compactSide ↔ p.2.1 ≤ 0 ∨ p.2.2 ≤ 0)
    (hstrip : (univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε ⊆ c.target) :
    ∃ Φ : F ≃ₘ[ℝ] F,
      Φ '' closure df.compactSide = (closure dg.compactSide \ c.source) ∪ c.symm ''
        (c.target ∩ {p | p.2.1 + p.2.2 ≤ Real.smoothAbs ε (p.2.1 - p.2.2)}) ∧
      ∃ K : Set F, IsCompact K ∧
        K ⊆ Ψ '' (ball (0 : E) R ×ˢ Ioo (-b) b) ∧
        EqOn Φ id Kᶜ ∧ EqOn Φ.symm id Kᶜ := by
  obtain ⟨Φ, hboundary, hK⟩ := exists_diffeomorph_flat_cap_rounding_boundary Ψ χ c hR ha hab
    hε hε1 hεb hερ hσ hχD hcap hflat hfix hgfix hret hsource hcoord
  let d' := df.image Φ.toHomeomorph
  have hrange : Φ '' range f = range (Φ ∘ f) := (Set.range_comp Φ f).symm
  have hround := dg.closure_compactSide_smoothAbs_reflex d' c hε hraw hstrip
    (hrange.trans hboundary)
  have himage : Φ '' closure df.compactSide = closure d'.compactSide := by
    change Φ '' closure df.compactSide = closure (Φ '' df.compactSide)
    exact Φ.toHomeomorph.image_closure df.compactSide
  exact ⟨Φ, himage.trans hround, hK⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/FlatCapRoundedRegions.lean ======
