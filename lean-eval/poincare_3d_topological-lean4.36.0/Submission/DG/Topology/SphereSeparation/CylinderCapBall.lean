-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Handle/FlatCapCollarRounding.lean, DifferentialGeometry/Topology/SphereSeparation/FlatCapCorner.lean, DifferentialGeometry/Topology/SphereSeparation/FlatCapCollar.lean, DifferentialGeometry/Topology/SphereSeparation/FlatCapBall.lean, DifferentialGeometry/Topology/SphereSeparation/FlatCapAttachment.lean, DifferentialGeometry/Topology/SphereSeparation/FlatCapAbsorption.lean, DifferentialGeometry/Topology/SphereSeparation/FlatCapBallReconstruction.lean, DifferentialGeometry/Topology/SphereSeparation/CylinderCapBall.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Handle.HalfBallCylinderCollar
import Submission.DG.Topology.Handle.CylinderCorner
import Submission.DG.Topology.Manifold.PartialDiffeomorph
import Submission.DG.Topology.SphereSeparation.FlatCapCylinderSides
import Submission.DG.Topology.SphereSeparation.FlatCapRoundedRegions
import Submission.DG.Topology.Handle.HalfBallComparison
import Submission.DG.Topology.SphereSeparation.CylinderSides
import Submission.DG.Topology.Handle.HalfBallCornerGraph
import Submission.DG.Analysis.InnerProductSpace.EuclideanSplit
import Submission.DG.Topology.Handle.HalfBallAbsorption
import Submission.DG.Topology.SphereSeparation.FlatCapReconstruction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Handle/FlatCapCollarRounding.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Handle

theorem exists_flat_cap_collar_rounding_scale
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (Ψ : (E × ℝ) ≃ₘ[ℝ] F) (v : sphere (0 : E) 1)
    (c : PartialDiffeomorph 𝓘(ℝ, E × ℝ) 𝓘(ℝ, F) (E × ℝ) F ∞)
    (e : PartialDiffeomorph 𝓘(ℝ, F) ((𝓡 n).prod 𝓘(ℝ, ℝ × ℝ))
      F (sphere (0 : E) 1 × (ℝ × ℝ)) ∞)
    {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : 0 < δ)
    (hK : closedBall (0 : E) 1 ×ˢ {(0 : ℝ)} ⊆ c.source)
    (hc : ∀ p, c p = Ψ ((EuclideanGeometry.halfBallCylinderMap p).1, σ⁻¹ * p.2))
    (hsource : Ψ '' (sphere (0 : E) 1 ×ˢ {(0 : ℝ)}) ⊆ e.source)
    (he : ∀ p : E × ℝ, e (Ψ p) =
      (DifferentialGeometry.Topology.Manifold.sphereDirection v p.1,
        (1 - ‖p.1‖ ^ 2, σ * p.2))) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε < 1 / 8 ∧
      {q : sphere (0 : E) 1 × (ℝ × ℝ) | |q.2.1| ≤ ε ∧ |q.2.2| ≤ ε} ⊆
        (c.symm.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.halfBallCorner 1 v)).target ∧
      {q : sphere (0 : E) 1 × (ℝ × ℝ) | |q.2.1| ≤ ε ∧ |q.2.2| ≤ ε} ⊆ e.target ∧
      ∀ q : sphere (0 : E) 1 × (ℝ × ℝ), |q.2.1| ≤ ε → |q.2.2| ≤ ε →
        e.toOpenPartialHomeomorph.symm q = c ((OpenPartialHomeomorph.halfBallCorner 1 v).symm q) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [(Fact.out : Module.finrank ℝ E = n + 1)]
    omega)
  let e₀ := OpenPartialHomeomorph.halfBallCorner 1 v
  let d := c.symm.toOpenPartialHomeomorph.trans e₀
  let N := (d.target ∩ d.symm ⁻¹' e.source) ∩ e.target
  have hN : IsOpen N :=
    (d.continuousOn_symm.isOpen_inter_preimage d.open_target e.open_source).inter e.open_target
  have hzero : univ ×ˢ {(0 : ℝ × ℝ)} ⊆ N := by
    rintro ⟨θ, q⟩ ⟨_, hq⟩
    have hq' : q = 0 := hq
    subst q
    have h₀ : e₀.symm (θ, 0) = (θ.val, 0) := by
      simp [e₀, OpenPartialHomeomorph.halfBallCorner_symm_apply]
    have hdt : (θ, (0 : ℝ × ℝ)) ∈ d.target := by
      refine ⟨?_, ?_⟩
      · change 0 < (1 : ℝ) ^ 2 - 0 - 0 ^ 2
        norm_num
      · change e₀.symm (θ, 0) ∈ c.source
        rw [h₀]
        exact hK ⟨sphere_subset_closedBall θ.property, rfl⟩
    have hds : d.symm (θ, 0) = Ψ (θ.val, 0) := by
      change c (e₀.symm (θ, 0)) = _
      rw [h₀, hc, EuclideanGeometry.halfBallCylinderMap_apply_zero, mul_zero]
    have hes : Ψ (θ.val, 0) ∈ e.source := hsource ⟨(θ.val, 0), ⟨θ.property, rfl⟩, rfl⟩
    have hezero : e (Ψ (θ.val, 0)) = (θ, (0 : ℝ × ℝ)) := by
      rw [he]
      have hdir : DifferentialGeometry.Topology.Manifold.sphereDirection v θ.val = θ := by
        simpa only [one_smul] using
          DifferentialGeometry.Topology.Manifold.sphereDirection_pos_smul v θ zero_lt_one
      simp only [hdir, norm_eq_of_mem_sphere, one_pow, sub_self, mul_zero]
      rfl
    refine ⟨⟨hdt, ?_⟩, hezero ▸ e.map_source hes⟩
    change d.symm (θ, 0) ∈ e.source
    rw [hds]
    exact hes
  obtain ⟨A, B, _, hB, hA, hBzero, hAB⟩ :=
    generalized_tube_lemma (isCompact_univ (X := sphere (0 : E) 1))
      (isCompact_singleton (x := (0 : ℝ × ℝ))) hN hzero
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hB 0 (hBzero (mem_singleton _))
  let ε := min (δ / 2) (min (r / 2) (1 / 16))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hεr : ε < r := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hεsmall : ε < 1 / 8 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have hbox : {q : sphere (0 : E) 1 × (ℝ × ℝ) | |q.2.1| ≤ ε ∧ |q.2.2| ≤ ε} ⊆ N := by
    intro q hq
    apply hAB
    refine ⟨hA (mem_univ _), hrB ?_⟩
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (max_le hq.1 hq.2).trans_lt hεr
  refine ⟨ε, hε, hεδ, hεsmall, fun q hq => (hbox hq).1.1,
    fun q hq => (hbox hq).2, ?_⟩
  intro q hu hv
  have hq := hbox ⟨hu, hv⟩
  have hq₀ : q ∈ e₀.target := hq.1.1.1
  let p := e₀.symm q
  have hp : 3 / 4 ≤ ‖p.1‖ ^ 2 := by
    have heq := OpenPartialHomeomorph.halfBallCorner_symm_norm_sq_add_sq 1 v hq₀
    have ht : p.2 = q.2.2 := rfl
    change ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ^ 2 - q.2.1 at heq
    rw [ht] at heq
    obtain ⟨hl, hh⟩ := abs_le.mp hv
    have hu' := (le_abs_self q.2.1).trans hu
    nlinarith
  have hcompare : e (c p) = q := by
    rw [hc, he]
    change (_, 1 - ‖(EuclideanGeometry.halfBallCylinderMap p).1‖ ^ 2,
      σ * (σ⁻¹ * p.2)) = q
    rw [mul_inv_cancel_left₀ hσ]
    calc
      _ = PartialDiffeomorph.cylinderCorner (n := n) 1 v
          (EuclideanGeometry.halfBallCylinderMap p) := by
            rw [PartialDiffeomorph.cylinderCorner_apply]
            simp only [one_pow]
            rfl
      _ = PartialDiffeomorph.halfBallCorner (n := n) 1 v p :=
        EuclideanGeometry.cylinderCorner_halfBallCylinderMap v hp
      _ = q := e₀.right_inv hq₀
  have hcp : c p ∈ e.source := hq.1.2
  calc
    e.toOpenPartialHomeomorph.symm q = e.toOpenPartialHomeomorph.symm (e (c p)) := by rw [hcompare]
    _ = c p := e.toOpenPartialHomeomorph.left_inv hcp

theorem exists_flat_cap_collar_rounding_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (Ψ : (E × ℝ) ≃ₘ[ℝ] F) (v : sphere (0 : E) 1)
    (c : PartialDiffeomorph 𝓘(ℝ, E × ℝ) 𝓘(ℝ, F) (E × ℝ) F ∞)
    (e : PartialDiffeomorph 𝓘(ℝ, F) ((𝓡 n).prod 𝓘(ℝ, ℝ × ℝ))
      F (sphere (0 : E) 1 × (ℝ × ℝ)) ∞)
    {A : Set F} {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : 0 < δ)
    (hK : closedBall (0 : E) 1 ×ˢ {(0 : ℝ)} ⊆ c.source)
    (hc : ∀ p, c p = Ψ ((EuclideanGeometry.halfBallCylinderMap p).1, σ⁻¹ * p.2))
    (hsource : Ψ '' (sphere (0 : E) 1 ×ˢ {(0 : ℝ)}) ⊆ e.source)
    (he : ∀ p : E × ℝ, e (Ψ p) =
      (DifferentialGeometry.Topology.Manifold.sphereDirection v p.1,
        (1 - ‖p.1‖ ^ 2, σ * p.2)))
    (hcA : c.toOpenPartialHomeomorph.IsImage
      {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} A)
    (hraw : ∀ q ∈ e.target, e.toOpenPartialHomeomorph.symm q ∈ A ↔ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε < 1 / 8 ∧
      {q : sphere (0 : E) 1 × (ℝ × ℝ) | |q.2.1| ≤ ε ∧ |q.2.2| ≤ ε} ⊆
        (c.symm.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.halfBallCorner 1 v)).target ∧
      {q : sphere (0 : E) 1 × (ℝ × ℝ) | |q.2.1| ≤ ε ∧ |q.2.2| ≤ ε} ⊆ e.target ∧
      ∀ η : ℝ, 0 < η → η ≤ ε →
        e.toOpenPartialHomeomorph.smoothAbsQuadrantSet A η =
          (c.symm.toOpenPartialHomeomorph.trans
            (OpenPartialHomeomorph.halfBallCorner 1 v)).smoothAbsQuadrantSet A η ∧
        c.toOpenPartialHomeomorph.IsImage
          {p : E × ℝ | Real.smoothMax η (‖p.1‖ ^ 2 + p.2 ^ 2 - 1) (-p.2) ≤ 0}
          (e.toOpenPartialHomeomorph.smoothAbsQuadrantSet A η) := by
  obtain ⟨ε, hε, hεδ, hεsmall, hboxd, hboxe, hinv⟩ :=
    exists_flat_cap_collar_rounding_scale Ψ v c e hσ hδ hK hc hsource he
  let e₀ := OpenPartialHomeomorph.halfBallCorner 1 v
  let d := c.symm.toOpenPartialHomeomorph.trans e₀
  have hrawd : ∀ q ∈ d.target, d.symm q ∈ A ↔ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 := by
    intro q hq
    change c (e₀.symm q) ∈ A ↔ _
    apply (hcA hq.2).trans
    simpa only [e₀, mem_ofPred_eq, one_pow] using
      OpenPartialHomeomorph.halfBallCorner_symm_mem_halfBall 1 v hq.1
  refine ⟨ε, hε, hεδ, hεsmall, hboxd, hboxe, ?_⟩
  intro η hη hηε
  have hstrip : {q : sphere (0 : E) 1 × (ℝ × ℝ) |
      0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ q.2.1 + q.2.2 ≤ η} ⊆
      {q | |q.2.1| ≤ ε ∧ |q.2.2| ≤ ε} := by
    intro q hq
    change |q.2.1| ≤ ε ∧ |q.2.2| ≤ ε
    rw [abs_of_nonneg hq.1, abs_of_nonneg hq.2.1]
    constructor <;> linarith [hq.1, hq.2.1, hq.2.2]
  have heq : e.toOpenPartialHomeomorph.smoothAbsQuadrantSet A η = d.smoothAbsQuadrantSet A η := by
    apply OpenPartialHomeomorph.smoothAbsQuadrantSet_eq_of_eqOn_symm e.toOpenPartialHomeomorph d
      hη hraw hrawd (hstrip.trans hboxe) (hstrip.trans hboxd)
    intro q hq
    exact hinv q (hstrip hq).1 (hstrip hq).2
  refine ⟨heq, ?_⟩
  have himage := hcA.smoothAbsQuadrantSet e₀ η
  have hmodel := OpenPartialHomeomorph.smoothAbsQuadrantSet_halfBallCorner 1 v hη
    (show η < min 1 ((1 : ℝ) ^ 2) by norm_num; linarith)
  simp only [one_pow] at hmodel
  change c.toOpenPartialHomeomorph.IsImage _ (d.smoothAbsQuadrantSet A η) at himage
  rw [← heq] at himage
  simpa only [e₀, one_pow, hmodel] using himage

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/FlatCapCollarRounding.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/FlatCapCorner.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem exists_vertical_reflection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ J : (E × ℝ) ≃ₘ[ℝ] (E × ℝ),
      (∀ p, J p = (p.1, σ * p.2)) ∧ ∀ p, J.symm p = (p.1, σ * p.2) := by
  rcases hσ with rfl | rfl
  · exact ⟨Diffeomorph.refl 𝓘(ℝ, E × ℝ) (E × ℝ) ∞,
      fun p => by simp, fun p => by simp⟩
  · refine ⟨((ContinuousLinearEquiv.refl ℝ E).prodCongr
      (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ)).toDiffeomorph, ?_, ?_⟩
    · intro p
      change (p.1, -p.2) = (p.1, -1 * p.2)
      rw [neg_one_mul]
    · intro p
      change (p.1, -p.2) = (p.1, -1 * p.2)
      rw [neg_one_mul]

private theorem exists_signed_cylinder_corner_chart
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (Ψ : (E × ℝ) ≃ₘ[ℝ] F) (v : sphere (0 : E) 1)
    {R b ρ σ : ℝ} (hR : 0 < R) (hRρ : R ^ 2 = 1 + ρ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hb : 0 < b) (hσ : σ = 1 ∨ σ = -1) :
    ∃ c : PartialDiffeomorph 𝓘(ℝ, F) ((𝓡 n).prod 𝓘(ℝ, ℝ × ℝ))
        F (sphere (0 : E) 1 × (ℝ × ℝ)) ∞,
      c.source = Ψ '' {p : E × ℝ | p ∈ ball 0 R ×ˢ Ioo (-b) b ∧ 1 - ρ < ‖p.1‖ ^ 2} ∧
      c.target = univ ×ˢ (Ioo (-ρ) ρ ×ˢ Ioo (-b) b) ∧
      (∀ p : E × ℝ, c (Ψ p) =
        (DifferentialGeometry.Topology.Manifold.sphereDirection v p.1,
          (1 - ‖p.1‖ ^ 2, σ * p.2))) ∧
      ∀ ε : ℝ, ε < ρ → ε < b →
        {p : sphere (0 : E) 1 × (ℝ × ℝ) |
          0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆ c.target := by
  obtain ⟨J, hJ, hJi⟩ := exists_vertical_reflection (E := E) hσ
  let d := ((J.trans Ψ).symm.toPartialDiffeomorph).trans
    (PartialDiffeomorph.cylinderCorner (n := n) 1 v)
  let B : Set (sphere (0 : E) 1 × (ℝ × ℝ)) := univ ×ˢ (Ioo (-ρ) ρ ×ˢ Ioo (-b) b)
  have hB : IsOpen B := isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)
  let c := (DifferentialGeometry.Topology.PartialDiffeomorph.restrict d.symm B hB).symm
  have hd (p : E × ℝ) : d (Ψ p) =
      (DifferentialGeometry.Topology.Manifold.sphereDirection v p.1,
        (1 - ‖p.1‖ ^ 2, σ * p.2)) := by
    change PartialDiffeomorph.cylinderCorner (n := n) 1 v (J.symm (Ψ.symm (Ψ p))) = _
    rw [Ψ.symm_apply_apply, hJi, PartialDiffeomorph.cylinderCorner_apply]
    norm_num
  have hds (p : E × ℝ) : Ψ p ∈ d.source ↔ p.1 ≠ 0 := by
    change (True ∧ J.symm (Ψ.symm (Ψ p)) ∈ (PartialDiffeomorph.cylinderCorner (n := n) 1 v).source) ↔ _
    rw [Ψ.symm_apply_apply, hJi, PartialDiffeomorph.cylinderCorner_source]
    simp
  have hdt : d.target = {p | p.2.1 < 1} := by
    change (PartialDiffeomorph.cylinderCorner (n := n) 1 v).target ∩ _ = _
    simp only [PartialDiffeomorph.cylinderCorner_target, one_pow]
    ext p
    change (p.2.1 < 1 ∧ True) ↔ p.2.1 < 1
    simp
  have hBt : B ⊆ d.target := by
    rw [hdt]
    intro p hp
    exact hp.2.1.2.trans_le hρ1
  have hct : c.target = B := by
    change d.target ∩ B = B
    exact inter_eq_right.mpr hBt
  have hcb (p : E × ℝ) : d (Ψ p) ∈ B ↔
      p ∈ ball (0 : E) R ×ˢ Ioo (-b) b ∧ 1 - ρ < ‖p.1‖ ^ 2 := by
    rw [hd]
    change (True ∧ (-ρ < 1 - ‖p.1‖ ^ 2 ∧ 1 - ‖p.1‖ ^ 2 < ρ) ∧
      -b < σ * p.2 ∧ σ * p.2 < b) ↔ _
    have ht : (-b < σ * p.2 ∧ σ * p.2 < b) ↔ (-b < p.2 ∧ p.2 < b) := by
      rcases hσ with rfl | rfl
      · simp only [one_mul]
      · simp only [neg_one_mul]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [ht]
    simp only [true_and, mem_prod, mem_ball_zero_iff, mem_Ioo]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, ht⟩
      exact ⟨⟨by nlinarith [norm_nonneg p.1], ht⟩, by linarith⟩
    · rintro ⟨⟨hn, ht⟩, h₂⟩
      exact ⟨⟨by nlinarith [norm_nonneg p.1], by linarith⟩, ht⟩
  refine ⟨c, ?_, hct, ?_, ?_⟩
  · ext y
    obtain ⟨p, rfl⟩ := Ψ.surjective y
    change (Ψ p ∈ d.source ∧ d (Ψ p) ∈ B) ↔ Ψ p ∈ Ψ '' _
    rw [hds, hcb]
    constructor
    · intro hp
      exact ⟨p, hp.2, rfl⟩
    · rintro ⟨q, hq, hqp⟩
      have he : q = p := Ψ.injective hqp
      subst q
      refine ⟨?_, hq⟩
      intro hz
      have hh := hq.2
      rw [hz, norm_zero] at hh
      nlinarith
  · intro p
    change d (Ψ p) = _
    exact hd p
  · intro ε hερ hεb p hp
    rw [hct]
    exact ⟨mem_univ _, ⟨by linarith [hp.1], by linarith [hp.2.1, hp.2.2]⟩,
      by linarith [hp.2.1], by linarith [hp.1, hp.2.2]⟩

theorem exists_flat_cap_corner_chart
    {X E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {g : X → F} (d : SphereSides (range g))
    (Ψ : (E × ℝ) ≃ₘ[ℝ] F) (v : sphere (0 : E) 1)
    {R b ρ σ : ℝ} (hR : 0 < R) (hRρ : R ^ 2 = 1 + ρ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hb : 0 < b) (hσ : σ = 1 ∨ σ = -1)
    (htrace : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
      Ψ p ∈ range g ↔ (‖p.1‖ ≤ 1 ∧ p.2 = 0) ∨ (‖p.1‖ = 1 ∧ 0 < σ * p.2)) :
    ∃ c : PartialDiffeomorph 𝓘(ℝ, F) ((𝓡 n).prod 𝓘(ℝ, ℝ × ℝ))
        F (sphere (0 : E) 1 × (ℝ × ℝ)) ∞,
      c.source = Ψ '' {p : E × ℝ | p ∈ ball 0 R ×ˢ Ioo (-b) b ∧ 1 - ρ < ‖p.1‖ ^ 2} ∧
      c.target = univ ×ˢ (Ioo (-ρ) ρ ×ˢ Ioo (-b) b) ∧
      (∀ p : E × ℝ, c (Ψ p) =
        (DifferentialGeometry.Topology.Manifold.sphereDirection v p.1,
          (1 - ‖p.1‖ ^ 2, σ * p.2))) ∧
      (∀ ε : ℝ, ε < ρ → ε < b →
        {p : sphere (0 : E) 1 × (ℝ × ℝ) |
          0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆ c.target) ∧
      ((∀ p ∈ c.target, c.toOpenPartialHomeomorph.symm p ∈ closure d.compactSide ↔
          0 ≤ p.2.1 ∧ 0 ≤ p.2.2) ∨
        (∀ p ∈ c.target, c.toOpenPartialHomeomorph.symm p ∈ closure d.compactSide ↔
          p.2.1 ≤ 0 ∨ p.2.2 ≤ 0)) := by
  obtain ⟨c, hcs, hct, hcoord, hstrip⟩ :=
    exists_signed_cylinder_corner_chart (n := n) Ψ v hR hRρ hρ hρ1 hb hσ
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hR1 : 1 < R := by nlinarith
  have hpull (q : sphere (0 : E) 1 × (ℝ × ℝ)) (hq : q ∈ c.target) :
      ∃ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
        Ψ p = c.toOpenPartialHomeomorph.symm q ∧
          q.2 = (1 - ‖p.1‖ ^ 2, σ * p.2) := by
    have hsource := c.toOpenPartialHomeomorph.map_target hq
    change c.toOpenPartialHomeomorph.symm q ∈ c.source at hsource
    rw [hcs] at hsource
    obtain ⟨p, hp, hpq⟩ := hsource
    refine ⟨p, hp.1, hpq, ?_⟩
    have hc := congrArg Prod.snd (hcoord p)
    change (c.toOpenPartialHomeomorph (Ψ p)).2 = _ at hc
    rwa [hpq, c.toOpenPartialHomeomorph.right_inv hq] at hc
  have hside :
      (∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
        Ψ p ∈ closure d.compactSide ↔ ‖p.1‖ ≤ 1 ∧ 0 ≤ σ * p.2) ∨
      (∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
        Ψ p ∈ closure d.compactSide ↔ 1 ≤ ‖p.1‖ ∨ σ * p.2 ≤ 0) := by
    rcases d.toTwoSidedSeparation.closed_sides_in_flat_cap_cylinder Ψ.toHomeomorph
      zero_lt_one hR1 hb hσne htrace with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨c, hcs, hct, hcoord, hstrip, ?_⟩
  rcases hside with hside | hside
  · left
    intro q hq
    obtain ⟨p, hp, hpq, hqcoord⟩ := hpull q hq
    rw [← hpq, hside p hp, hqcoord]
    apply and_congr_left
    intro _
    constructor <;> intro h <;> nlinarith [norm_nonneg p.1]
  · right
    intro q hq
    obtain ⟨p, hp, hpq, hqcoord⟩ := hpull q hq
    rw [← hpq, hside p hp, hqcoord]
    apply or_congr_left
    constructor <;> intro h <;> nlinarith [norm_nonneg p.1]

theorem exists_flat_cap_corner_chart_in_cylinder
    {X E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {g : X → F} (d : SphereSides (range g))
    (Ψ : (E × ℝ) ≃ₘ[ℝ] F) (v : sphere (0 : E) 1)
    {R₀ b σ : ℝ} (hR₀ : 1 < R₀) (hb : 0 < b) (hσ : σ = 1 ∨ σ = -1)
    (htrace : ∀ p ∈ ball (0 : E) R₀ ×ˢ Ioo (-b) b,
      Ψ p ∈ range g ↔ (‖p.1‖ ≤ 1 ∧ p.2 = 0) ∨ (‖p.1‖ = 1 ∧ 0 < σ * p.2)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ R : ℝ, 1 < R ∧ R < R₀ ∧ R ^ 2 = 1 + ρ ∧
      ∃ c : PartialDiffeomorph 𝓘(ℝ, F) ((𝓡 n).prod 𝓘(ℝ, ℝ × ℝ))
          F (sphere (0 : E) 1 × (ℝ × ℝ)) ∞,
        c.source = Ψ '' {p : E × ℝ | p ∈ ball 0 R ×ˢ Ioo (-b) b ∧ 1 - ρ < ‖p.1‖ ^ 2} ∧
        c.target = univ ×ˢ (Ioo (-ρ) ρ ×ˢ Ioo (-b) b) ∧
        (∀ p : E × ℝ, c (Ψ p) =
          (DifferentialGeometry.Topology.Manifold.sphereDirection v p.1,
            (1 - ‖p.1‖ ^ 2, σ * p.2))) ∧
        (∀ ε : ℝ, ε < ρ → ε < b →
          {p : sphere (0 : E) 1 × (ℝ × ℝ) |
            0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆ c.target) ∧
        ((∀ p ∈ c.target, c.toOpenPartialHomeomorph.symm p ∈ closure d.compactSide ↔
            0 ≤ p.2.1 ∧ 0 ≤ p.2.2) ∨
          (∀ p ∈ c.target, c.toOpenPartialHomeomorph.symm p ∈ closure d.compactSide ↔
            p.2.1 ≤ 0 ∨ p.2.2 ≤ 0)) := by
  let ρ := min (1 / 2 : ℝ) ((R₀ ^ 2 - 1) / 2)
  have hgap : 0 < R₀ ^ 2 - 1 := by nlinarith
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hρR : ρ ≤ (R₀ ^ 2 - 1) / 2 := min_le_right _ _
  let R := Real.sqrt (1 + ρ)
  have hR : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hRρ : R ^ 2 = 1 + ρ := Real.sq_sqrt (by linarith)
  have hR1 : 1 < R := by nlinarith
  have hRR₀ : R < R₀ := by nlinarith
  refine ⟨ρ, hρ, hρ1, R, hR1, hRR₀, hRρ, ?_⟩
  apply exists_flat_cap_corner_chart (n := n) d Ψ v hR hRρ hρ hρ1 hb hσ
  intro p hp
  exact htrace p ⟨ball_subset_ball hRR₀.le hp.1, hp.2⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/FlatCapCorner.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/FlatCapCollar.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation.TwoSidedSeparation

theorem exists_flat_cap_collar
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set F} (d : TwoSidedSeparation S) (Ψ : (E × ℝ) ≃ₘ[ℝ] F)
    {R b σ : ℝ} (hR : 1 < R) (hb : 0 < b) (hσ : σ ≠ 0)
    (hS : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
      Ψ p ∈ S ↔ (‖p.1‖ ≤ 1 ∧ p.2 = 0) ∨ (‖p.1‖ = 1 ∧ 0 < σ * p.2)) :
    ∃ c : PartialDiffeomorph 𝓘(ℝ, E × ℝ) 𝓘(ℝ, F) (E × ℝ) F ∞,
      closedBall (0 : E) 1 ×ˢ {(0 : ℝ)} ⊆ c.source ∧
      c.source ⊆ {p | |p.2| < 1 / 4} ∧
      c.target ⊆ Ψ '' (ball (0 : E) R ×ˢ Ioo (-b) b) ∧
      (∀ p, c p = Ψ ((EuclideanGeometry.halfBallCylinderMap p).1, σ⁻¹ * p.2)) ∧
      (∀ x, c (x, 0) = Ψ (x, 0)) ∧
      (c.toOpenPartialHomeomorph.IsImage
        {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} (closure d.positiveSide) ∨
        c.toOpenPartialHomeomorph.IsImage
          {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} (closure d.negativeSide)) := by
  let J := ((ContinuousLinearEquiv.refl ℝ E).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 σ hσ)⁻¹)).toDiffeomorph
  have hJ (p : E × ℝ) : J p = (p.1, σ⁻¹ * p.2) := by
    change (p.1, p.2 * ↑((Units.mk0 σ hσ)⁻¹)) = _
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0, mul_comm]
  obtain ⟨C, hKC, hCs, hCF, _⟩ := PartialDiffeomorph.exists_halfBall_cylinder_collar (E := E)
  let U := ball (0 : E) R ×ˢ Ioo (-b) b
  let V := (J ∘ EuclideanGeometry.halfBallCylinderMap) ⁻¹' U
  have hV : IsOpen V := (isOpen_ball.prod isOpen_Ioo).preimage
    (J.continuous.comp EuclideanGeometry.contDiff_halfBallCylinderMap.continuous)
  let c := (DifferentialGeometry.Topology.PartialDiffeomorph.restrict C V hV).trans
    (J.trans Ψ).toPartialDiffeomorph
  have hcp (p : E × ℝ) : c p = Ψ ((EuclideanGeometry.halfBallCylinderMap p).1, σ⁻¹ * p.2) := by
    change Ψ (J (C p)) = _
    rw [congrFun hCF, hJ]
    rfl
  have hfix (x : E) : c (x, 0) = Ψ (x, 0) := by
    rw [hcp, EuclideanGeometry.halfBallCylinderMap_apply_zero, mul_zero]
  have hphysical (p : E × ℝ) (hp : p ∈ c.source) :
      ((EuclideanGeometry.halfBallCylinderMap p).1, σ⁻¹ * p.2) ∈ U := by
    have hpV : J (EuclideanGeometry.halfBallCylinderMap p) ∈ U := hp.1.2
    rwa [hJ] at hpV
  refine ⟨c, ?_, fun _ hp => hCs hp.1.1, ?_, hcp, hfix, ?_⟩
  · intro p hp
    refine ⟨⟨hKC hp, ?_⟩, mem_univ _⟩
    change J (EuclideanGeometry.halfBallCylinderMap p) ∈ U
    have ht : p.2 = 0 := hp.2
    have he : p = (p.1, 0) := Prod.ext rfl ht
    rw [he, EuclideanGeometry.halfBallCylinderMap_apply_zero, hJ, mul_zero]
    exact ⟨closedBall_subset_ball hR hp.1,
      by change -b < 0 ∧ 0 < b; exact ⟨neg_neg_of_pos hb, hb⟩⟩
  · intro y hy
    refine ⟨((EuclideanGeometry.halfBallCylinderMap (c.symm y)).1, σ⁻¹ * (c.symm y).2),
      hphysical _ (c.map_target hy), ?_⟩
    rw [← hcp]
    exact c.right_inv hy
  · have himage (A : Set F)
        (hside : ∀ p ∈ U, Ψ p ∈ A ↔ ‖p.1‖ ≤ 1 ∧ 0 ≤ σ * p.2) :
        c.toOpenPartialHomeomorph.IsImage
          {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} A := by
      intro p hp
      change c p ∈ A ↔ _
      rw [hcp, hside _ (hphysical p hp)]
      simp only [mul_inv_cancel_left₀ hσ]
      have hn : ‖(EuclideanGeometry.halfBallCylinderMap p).1‖ ≤ 1 ↔
          ‖(EuclideanGeometry.halfBallCylinderMap p).1‖ ^ 2 ≤ 1 := by
        constructor <;> intro h <;> nlinarith [norm_nonneg (EuclideanGeometry.halfBallCylinderMap p).1]
      rw [hn]
      exact EuclideanGeometry.halfBallCylinderMap_mem_cylinder_iff (hCs hp.1.1)
    rcases d.closed_sides_in_flat_cap_cylinder Ψ.toHomeomorph zero_lt_one hR hb hσ hS with
      ⟨hpos, _⟩ | ⟨_, hneg⟩
    · exact Or.inl (himage _ hpos)
    · exact Or.inr (himage _ hneg)

end DifferentialGeometry.Topology.SphereSeparation.TwoSidedSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/FlatCapCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/FlatCapBall.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

variable (m : ℕ)

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩

theorem exists_diffeomorph_halfBall_flat_cap
    {X : Type*} {e f g : X → EuclideanSpace ℝ (Fin ((m + 1) + 1))}
    (df : SphereSides (range f)) (dg : SphereSides (range g))
    (Ψ : (EuclideanSpace ℝ (Fin (m + 1)) × ℝ) ≃ₘ[ℝ]
      EuclideanSpace ℝ (Fin ((m + 1) + 1)))
    (χ : EuclideanSpace ℝ (Fin (m + 1)) → X)
    (D : EuclideanSpace ℝ (Fin ((m + 1) + 1)) ≃ₘ[ℝ]
      EuclideanSpace ℝ (Fin ((m + 1) + 1)))
    {S : Set X} {R b a σ : ℝ} (hR : 1 < R) (ha : 0 < a) (hab : a < b)
    (hσ : σ = 1 ∨ σ = -1)
    (hχS : χ '' closedBall 0 1 = S)
    (hcap : ∀ x ∈ closedBall 0 1, f (χ x) = Ψ (EuclideanGeometry.cylinderCap (σ * a) x))
    (hflat : ∀ x ∈ closedBall 0 1, g (χ x) = Ψ (x, 0))
    (hfix : EqOn f e Sᶜ) (hgfix : EqOn g e Sᶜ)
    (hret : ∀ p ∈ ball 0 R ×ˢ Ioo (-b) b,
      Ψ p ∈ e '' Sᶜ ↔ ‖p.1‖ = 1 ∧ 0 < σ * p.2)
    (hconvex : Ψ (0, σ * b / 2) ∈ closure dg.compactSide)
    (hD : D '' closedBall 0 1 = closure df.compactSide) :
    ∃ F : EuclideanSpace ℝ (Fin ((m + 1) + 1)) ≃ₘ[ℝ]
        EuclideanSpace ℝ (Fin ((m + 1) + 1)),
      F '' {z | ‖z‖ ^ 2 ≤ 1 ∧
        0 ≤ (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1) z).2} = closure dg.compactSide ∧
      ∃ U, IsOpen U ∧
        (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)).symm ''
          (closedBall 0 1 ×ˢ {(0 : ℝ)}) ⊆ U ∧
        EqOn F (fun z => Ψ
          ((EuclideanGeometry.halfBallCylinderMap
            (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1) z)).1,
            σ⁻¹ * (EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1) z).2)) U := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let M := EuclideanSpace ℝ (Fin ((m + 1) + 1))
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)
  let A := closure dg.compactSide
  have hb : 0 < b := ha.trans hab
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have htrace := EuclideanGeometry.mem_range_flat_cap_iff Ψ.injective χ hχS hflat hgfix hret
  have hside : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
      Ψ p ∈ A ↔ ‖p.1‖ ≤ 1 ∧ 0 ≤ σ * p.2 := by
    rcases dg.toTwoSidedSeparation.closed_sides_in_flat_cap_cylinder Ψ.toHomeomorph
      zero_lt_one hR hb hσne htrace with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · have hp : ((0 : E), σ * b / 2) ∈ ball (0 : E) R ×ˢ Ioo (-b) b := by
        refine ⟨mem_ball_self (zero_lt_one.trans hR), ?_⟩
        rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul, mem_Ioo] <;>
          constructor <;> linarith
      have hpos : 0 < σ * (σ * b / 2) := by
        rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> linarith
      have hn := (h (0, σ * b / 2) hp).mp hconvex
      simp only [norm_zero] at hn
      rcases hn with hn | hn <;> linarith
  obtain ⟨c, hKc, hcs, hct, hcp, _, _⟩ :=
    dg.toTwoSidedSeparation.exists_flat_cap_collar Ψ hR hb hσne htrace
  have hcA : c.toOpenPartialHomeomorph.IsImage
      {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} A := by
    intro p hp
    have hphysical : ((EuclideanGeometry.halfBallCylinderMap p).1, σ⁻¹ * p.2) ∈
        ball (0 : E) R ×ˢ Ioo (-b) b := by
      obtain ⟨q, hq, hqc⟩ := hct (c.map_source hp)
      exact Ψ.injective (hqc.trans (hcp p)) ▸ hq
    change c p ∈ A ↔ _
    rw [hcp, hside _ hphysical, mul_inv_cancel_left₀ hσne]
    have hn : ‖(EuclideanGeometry.halfBallCylinderMap p).1‖ ≤ 1 ↔
        ‖(EuclideanGeometry.halfBallCylinderMap p).1‖ ^ 2 ≤ 1 := by
      constructor <;> intro h <;> nlinarith [norm_nonneg (EuclideanGeometry.halfBallCylinderMap p).1]
    rw [hn]
    exact EuclideanGeometry.halfBallCylinderMap_mem_cylinder_iff (hcs hp)
  obtain ⟨v₀, hv₀⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
  let v : sphere (0 : E) 1 := ⟨v₀, hv₀⟩
  obtain ⟨ρ, hρ, _, R', hR', hRR', _, k, hks, _, hkcoord, hkstrip, _⟩ :=
    exists_flat_cap_corner_chart_in_cylinder (n := m) dg Ψ v hR hb hσ htrace
  have hraw : ∀ q ∈ k.target,
      k.toOpenPartialHomeomorph.symm q ∈ A ↔ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 := by
    intro q hq
    have hs := k.toOpenPartialHomeomorph.map_target hq
    change k.toOpenPartialHomeomorph.symm q ∈ k.source at hs
    rw [hks] at hs
    obtain ⟨p, hp, hpq⟩ := hs
    have hqcoord : q.2 = (1 - ‖p.1‖ ^ 2, σ * p.2) := by
      have hcoord := congrArg Prod.snd (hkcoord p)
      change (k.toOpenPartialHomeomorph (Ψ p)).2 = _ at hcoord
      rwa [hpq, k.toOpenPartialHomeomorph.right_inv hq] at hcoord
    rw [← hpq, hside p ⟨ball_subset_ball hRR'.le hp.1.1, hp.1.2⟩, hqcoord]
    apply and_congr_left
    intro _
    constructor <;> intro h <;> nlinarith [norm_nonneg p.1]
  have hseam : Ψ '' (sphere (0 : E) 1 ×ˢ {(0 : ℝ)}) ⊆ k.source := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have ht0 : t = 0 := ht
    subst t
    rw [hks]
    refine ⟨(x, 0), ⟨⟨closedBall_subset_ball hR' (sphere_subset_closedBall hx),
      by exact ⟨neg_neg_of_pos hb, hb⟩⟩, ?_⟩, rfl⟩
    have hxnorm : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
    rw [hxnorm, one_pow]
    linarith
  let δ := min (1 : ℝ) (min b ρ)
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hb hρ)
  obtain ⟨ε, hε, hεδ, hεsmall, hbox, _, hround⟩ :=
    Handle.exists_flat_cap_collar_rounding_eq Ψ v c k hσne hδ hKc hcp hseam hkcoord hcA hraw
  have hε1 : ε < 1 := hεδ.trans_le (min_le_left _ _)
  have hεb : ε < b := hεδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hερ : ε < ρ := hεδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hstripe : {q : sphere (0 : E) 1 × (ℝ × ℝ) |
      0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ q.2.1 + q.2.2 ≤ ε} ⊆ k.target := hkstrip ε hερ hεb
  obtain ⟨Φ, hΦ, _⟩ := exists_diffeomorph_flat_cap_rounding_closure df dg Ψ χ
    k.toOpenPartialHomeomorph hR' ha hab hε hε1 hεb hερ hσ hχS hcap hflat hfix hgfix
    (fun p hp => hret p ⟨ball_subset_ball hRR'.le hp.1, hp.2⟩) hks
    (fun p _ _ => congrArg Prod.snd (hkcoord p)) hraw hstripe
  let C := L.toDiffeomorph.toPartialDiffeomorph.trans c
  let k₀ := OpenPartialHomeomorph.halfBallCorner 1 v
  let k₁ := (C.symm.toOpenPartialHomeomorph.trans L.toHomeomorph.toOpenPartialHomeomorph).trans k₀
  have hk₁ : k₁ = c.symm.toOpenPartialHomeomorph.trans k₀ := by
    apply OpenPartialHomeomorph.ext
    · intro x
      change k₀ (L (L.symm (c.symm x))) = k₀ (c.symm x)
      rw [L.apply_symm_apply]
    · intro q
      change c (L (L.symm (k₀.symm q))) = c (k₀.symm q)
      rw [L.apply_symm_apply]
    · ext x
      change (((x ∈ c.target ∧ True) ∧ True) ∧ L (L.symm (c.symm x)) ∈ k₀.source) ↔
        (x ∈ c.target ∧ c.symm x ∈ k₀.source)
      rw [L.apply_symm_apply]
      tauto
  have hCA : C.toOpenPartialHomeomorph.IsImage
      {z : M | ‖z‖ ^ 2 ≤ 1 ∧ 0 ≤ (L z).2} A := by
    intro z hz
    change c (L z) ∈ A ↔ _
    have hh := hcA hz.2
    change c (L z) ∈ A ↔ ‖(L z).1‖ ^ 2 + (L z).2 ^ 2 ≤ 1 ∧ 0 ≤ (L z).2 at hh
    rw [hh]
    change (_ ∧ _) ↔ ‖z‖ ^ 2 ≤ 1 ∧ 0 ≤ (L z).2
    rw [EuclideanSpace.norm_sq_equivProdLast (m + 1) z]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hKC : L.symm '' (closedBall (0 : E) 1 ×ˢ {(0 : ℝ)}) ⊆ C.source := by
    rintro _ ⟨p, hp, rfl⟩
    change True ∧ L (L.symm p) ∈ c.source
    exact ⟨trivial, by rw [L.apply_symm_apply]; exact hKc hp⟩
  have hstrip : (univ : Set (sphere (0 : E) 1)) ×ˢ closedBall (0 : ℝ × ℝ) ε ⊆ k₁.target := by
    rw [hk₁]
    intro q hq
    apply hbox
    have hh := mem_closedBall_zero_iff.mp hq.2
    rwa [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hh
  have hroundD : (D.trans Φ) '' closedBall 0 1 = k₁.smoothAbsQuadrantSet A ε := by
    calc
      (D.trans Φ) '' closedBall 0 1 = Φ '' (D '' closedBall 0 1) :=
        (image_image (Φ : M → M) (D : M → M) (closedBall 0 1)).symm
      _ = k₁.smoothAbsQuadrantSet A ε := by
        rw [hD, hΦ, (hround ε hε le_rfl).1, hk₁]
  obtain ⟨F, hFA, U, hU, hKU, _, hFC⟩ :=
    C.exists_diffeomorph_halfBall_comparison m (D.trans Φ) v hε
      (hεsmall.trans (by norm_num)) hCA hKC hstrip hroundD
  refine ⟨F, hFA, U, hU, hKU, ?_⟩
  intro z hz
  exact (hFC hz).trans (hcp (L z))

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/FlatCapBall.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/FlatCapAttachment.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_halfBall_attachment_chart_of_nested_flat_caps
    (m : ℕ) (hm : 1 < m)
    {S S₀ S₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (d : SphereSides S) (d₀ : SphereSides S₀) (d₁ : SphereSides S₁)
    (Ψ F : (EuclideanSpace ℝ (Fin m) × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    {R b σ : ℝ} (hR : 1 < R) (hb : 0 < b) (hσ : σ = 1 ∨ σ = -1)
    (hS : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R ×ˢ Ioo (-b) b,
      Ψ p ∈ S ↔ ‖p.1‖ = 1)
    (hS₀ : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R ×ˢ Ioo (-b) b,
      Ψ p ∈ S₀ ↔ (‖p.1‖ ≤ 1 ∧ p.2 = 0) ∨ (‖p.1‖ = 1 ∧ 0 < σ * p.2))
    (hconvex : Ψ (0, σ * b / 2) ∈ closure d₀.compactSide)
    (hnest : d₀.compactSide ⊆ d₁.compactSide)
    (hshared : S₀ ∩ S₁ = Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 ×ˢ {0}))
    (hK : closure d.compactSide =
      closure (interior (closure d₁.compactSide) \ closure d₀.compactSide))
    (hF : F '' {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} = closure d₀.compactSide)
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hDU : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 ×ˢ {(0 : ℝ)} ⊆ U)
    (hFU : EqOn F (fun p => Ψ ((EuclideanGeometry.halfBallCylinderMap p).1, σ⁻¹ * p.2)) U) :
    ∃ c : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ) (𝓡 (m + 1))
        (EuclideanSpace ℝ (Fin m) × ℝ) (EuclideanSpace ℝ (Fin (m + 1))) ∞,
      {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} ⊆ c.source ∧
      c '' {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} = closure d₀.compactSide ∧
      (∀ p ∈ c.source, c p ∈ closure d.compactSide ↔ p.2 ≤ 0) ∧
      c '' (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 ×ˢ {(0 : ℝ)}) =
        closure d.compactSide ∩ closure d₀.compactSide ∧
      (∀ p, c p = F (PartialDiffeomorph.halfBallInversion 1 one_ne_zero p)) := by
  let E := EuclideanSpace ℝ (Fin m)
  let M := EuclideanSpace ℝ (Fin (m + 1))
  let P : Set (E × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2}
  let A := closure d₀.compactSide
  let B := closure d₁.compactSide
  let K := closure d.compactSide
  let D := closedBall (0 : E) 1 ×ˢ {(0 : ℝ)}
  let W := ball (0 : E) R ×ˢ Ioo (-b) b
  let φ : E × ℝ → E × ℝ := fun p => ((EuclideanGeometry.halfBallCylinderMap p).1, σ⁻¹ * p.2)
  have hφ : Continuous φ := EuclideanGeometry.contDiff_halfBallCylinderMap.continuous.fst.prodMk
    (continuous_const.mul continuous_snd)
  have hKsub : K ⊆ (interior A)ᶜ := by
    change closure d.compactSide ⊆ _
    rw [hK, ← closure_compl]
    exact closure_mono (sdiff_subset_compl _ _)
  have hKmem {x : M} (hx : x ∈ interior B) : x ∈ K ↔ x ∉ interior A := by
    constructor
    · exact fun hh => hKsub hh
    · intro hh
      rw [show K = closure (interior B \ A) from hK]
      have hc : x ∈ closure Aᶜ := by rw [closure_compl]; exact hh
      exact isOpen_interior.inter_closure ⟨hx, hc⟩
  have hcenterW : ((0 : E), σ * b / 2) ∈ W := by
    refine ⟨mem_ball_self (zero_lt_one.trans hR), ?_⟩
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul, mem_Ioo] <;>
      constructor <;> linarith
  have hcenterNot : Ψ (0, σ * b / 2) ∉ S₀ := by
    rw [hS₀ _ hcenterW]
    rcases hσ with rfl | rfl <;> simp only [norm_zero, one_mul, neg_one_mul] <;>
      rintro (⟨_, ht⟩ | ⟨hn, _⟩) <;> linarith
  have hcenterA : Ψ (0, σ * b / 2) ∈ interior A := by
    rw [show interior A = d₀.compactSide from d₀.interior_closure_compactSide]
    exact (d₀.closure_compactSide ▸ hconvex).resolve_right hcenterNot
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ E by simpa [E] using hm)
  have hrad : ∀ p ∈ W, Ψ p ∈ K ↔ 1 ≤ ‖p.1‖ := by
    rcases d.radial_sides_of_cylinder_chart Ψ.toHomeomorph hrank hb zero_lt_one hR
        (fun x hx t ht => hS (x, t) ⟨hx, ht⟩) with ⟨_, _, hin⟩ | ⟨_, _, hout⟩
    · have hcK := (hin (0, σ * b / 2) hcenterW).mpr (by simp only [norm_zero]; norm_num)
      exact False.elim (hKsub hcK hcenterA)
    · exact hout
  have hFD : F '' D = Ψ '' D := by
    apply image_congr
    rintro ⟨x, t⟩ hp
    have ht : t = 0 := hp.2
    subst t
    rw [hFU (hDU hp)]
    change Ψ ((EuclideanGeometry.halfBallCylinderMap (x, 0)).1, σ⁻¹ * 0) = Ψ (x, 0)
    rw [EuclideanGeometry.halfBallCylinderMap_apply_zero, mul_zero]
  have hAoutside : A \ Ψ '' D ⊆ interior B := by
    intro x hx
    rw [show interior B = d₁.compactSide from d₁.interior_closure_compactSide]
    have hxB : x ∈ B := closure_mono hnest hx.1
    have hxA : x ∈ d₀.compactSide ∪ S₀ := by rw [← d₀.closure_compactSide]; exact hx.1
    rcases hxA with hx₀ | hx₀
    · exact hnest hx₀
    · have hxB' : x ∈ d₁.compactSide ∪ S₁ := by rw [← d₁.closure_compactSide]; exact hxB
      rcases hxB' with hx₁ | hx₁
      · exact hx₁
      · exact False.elim (hx.2 (hshared.subset ⟨hx₀, hx₁⟩))
  let V := (U ∩ {p : E × ℝ | |p.2| < 1 / 4}) ∩ φ ⁻¹' W
  have hV : IsOpen V := (hU.inter (isOpen_lt continuous_snd.abs continuous_const)).inter
    ((isOpen_ball.prod isOpen_Ioo).preimage hφ)
  have hDV : D ⊆ V := by
    intro p hp
    have ht : p.2 = 0 := hp.2
    refine ⟨⟨hDU hp, by change |p.2| < 1 / 4; rw [ht]; norm_num⟩, ?_⟩
    change φ p ∈ W
    have heq : p = (p.1, 0) := Prod.ext rfl ht
    rw [heq]
    change ((EuclideanGeometry.halfBallCylinderMap (p.1, 0)).1, σ⁻¹ * 0) ∈ W
    rw [EuclideanGeometry.halfBallCylinderMap_apply_zero, mul_zero]
    exact ⟨closedBall_subset_ball hR hp.1, neg_neg_of_pos hb, hb⟩
  have hVK : ∀ p ∈ V, F p ∈ K ↔ 1 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 := by
    intro p hp
    rw [hFU hp.1.1, hrad (φ p) hp.2]
    have hn : 1 ≤ ‖(EuclideanGeometry.halfBallCylinderMap p).1‖ ↔
        1 ≤ ‖(EuclideanGeometry.halfBallCylinderMap p).1‖ ^ 2 := by
      constructor <;> intro hh <;> nlinarith [norm_nonneg (EuclideanGeometry.halfBallCylinderMap p).1]
    exact hn.trans (EuclideanGeometry.halfBallCylinderMap_norm_sq_ge_iff hp.1.2)
  have hPinterior {p : E × ℝ} (ht : 0 < p.2) :
      p ∈ interior P ↔ ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 := by
    let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) m
    have hnorm (q : E × ℝ) : ‖L.symm q‖ ^ 2 = ‖q.1‖ ^ 2 + q.2 ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_equivProdLast_symm m q
    constructor
    · intro hp
      have hsub : P ⊆ L.symm ⁻¹' closedBall 0 1 := by
        intro q hq
        apply mem_closedBall_zero_iff.mpr
        have := hq.1
        rw [← hnorm] at this
        nlinarith [norm_nonneg (L.symm q)]
      have hh := interior_mono hsub hp
      change p ∈ interior (L.symm.toHomeomorph ⁻¹' closedBall (0 : M) 1) at hh
      rw [← L.symm.toHomeomorph.preimage_interior, interior_closedBall (0 : M) one_ne_zero] at hh
      have hh' := mem_ball_zero_iff.mp (Set.mem_preimage.mp hh)
      change ‖L.symm p‖ < 1 at hh'
      rw [← hnorm]
      nlinarith [norm_nonneg (L.symm p)]
    · intro hp
      let O : Set (E × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1 ∧ 0 < q.2}
      have hO : IsOpen O := (isOpen_lt ((continuous_fst.norm.pow 2).add (continuous_snd.pow 2))
        (continuous_const (y := (1 : ℝ)))).inter
          (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd)
      have hOP : O ⊆ P := fun _ hq => ⟨hq.1.le, hq.2.le⟩
      exact hO.subset_interior_iff.mpr hOP ⟨hp, ht⟩
  have hFAinterior (p : E × ℝ) : F p ∈ interior A ↔ p ∈ interior P := by
    have hh := F.toHomeomorph.image_interior P
    change F '' interior P = interior (F '' P) at hh
    rw [show F '' P = A from hF] at hh
    rw [← hh]
    exact F.injective.mem_set_image
  let N := V ∪ ({p : E × ℝ | 0 < p.2} ∩ F ⁻¹' interior B)
  have hN : IsOpen N := hV.union ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_interior.preimage F.continuous))
  have hPN : P ⊆ N := by
    intro p hp
    rcases eq_or_lt_of_le hp.2 with ht | ht
    · apply Or.inl
      apply hDV
      refine ⟨mem_closedBall_zero_iff.mpr ?_, ht.symm⟩
      have := hp.1
      rw [← ht] at this
      nlinarith [norm_nonneg p.1]
    · refine Or.inr ⟨ht, hAoutside ⟨?_, ?_⟩⟩
      · exact hF.subset (mem_image_of_mem F hp)
      · rw [← hFD]
        rintro ⟨q, hq, hqp⟩
        have heq := F.injective hqp
        exact ht.ne' (heq ▸ hq.2)
  have hNK : ∀ p ∈ N, F p ∈ K ↔ 1 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 := by
    intro p hp
    rcases hp with hp | hp
    · exact hVK p hp
    · rw [hKmem hp.2, hFAinterior p, hPinterior hp.1, not_lt]
  let J := PartialDiffeomorph.halfBallInversion (E := E) 1 one_ne_zero
  let c := J.trans (DifferentialGeometry.Topology.PartialDiffeomorph.restrict
    F.toPartialDiffeomorph N hN)
  have hJimage : J '' P = P := by
    simpa only [one_pow] using
      (PartialDiffeomorph.halfBallInversion_image_halfBall (E := E) zero_lt_one)
  have hcapply (p : E × ℝ) : c p = F (J p) := rfl
  have hPc : P ⊆ c.source := by
    intro p hp
    have hpJ : p ∈ J.source := PartialDiffeomorph.mem_halfBallInversion_source_of_snd_nonneg
      zero_lt_one hp.2
    exact ⟨hpJ, mem_univ _, hPN (hJimage.subset (mem_image_of_mem J hp))⟩
  have hcimage : c '' P = A := by
    calc
      c '' P = F '' (J '' P) := by rw [image_image]; rfl
      _ = F '' P := by rw [hJimage]
      _ = A := hF
  have hcK : ∀ p ∈ c.source, c p ∈ K ↔ p.2 ≤ 0 := by
    intro p hp
    have hpN : J p ∈ N := hp.2.2
    rw [hcapply, hNK (J p) hpN]
    simpa only [one_pow] using
      (PartialDiffeomorph.norm_sq_halfBallInversion_ge_iff zero_lt_one hp.1)
  refine ⟨c, hPc, hcimage, hcK, ?_, hcapply⟩
  apply Subset.antisymm
  · rintro x ⟨p, hp, rfl⟩
    have hpP : p ∈ P := by
      have hn := mem_closedBall_zero_iff.mp hp.1
      have ht : p.2 = 0 := hp.2
      constructor <;> simp only [ht] <;> nlinarith [norm_nonneg p.1]
    exact ⟨(hcK p (hPc hpP)).mpr (le_of_eq hp.2),
      hcimage.subset (mem_image_of_mem c hpP)⟩
  · rintro x ⟨hxK, hxA⟩
    obtain ⟨p, hp, rfl⟩ := hcimage.symm.subset hxA
    have ht : p.2 = 0 := le_antisymm ((hcK p (hPc hp)).mp hxK) hp.2
    refine ⟨p, ⟨mem_closedBall_zero_iff.mpr ?_, ht⟩, rfl⟩
    have := hp.1
    rw [ht] at this
    nlinarith [norm_nonneg p.1]

theorem exists_halfBall_deletion_chart_of_disjoint_flat_caps
    (m : ℕ) (hm : 1 < m)
    {S S₀ S₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (d : SphereSides S) (d₀ : SphereSides S₀) (d₁ : SphereSides S₁)
    (Ψ F : (EuclideanSpace ℝ (Fin m) × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    {R b σ : ℝ} (hR : 1 < R) (hb : 0 < b) (hσ : σ = 1 ∨ σ = -1)
    (hS : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R ×ˢ Ioo (-b) b,
      Ψ p ∈ S ↔ ‖p.1‖ = 1)
    (hconvex : Ψ (0, σ * b / 2) ∈ closure d₀.compactSide)
    (hshared : closure d₀.compactSide ∩ closure d₁.compactSide =
      Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 ×ˢ {0}))
    (hK : closure d.compactSide = closure d₀.compactSide ∪ closure d₁.compactSide)
    (hF : F '' {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} = closure d₀.compactSide)
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hDU : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 ×ˢ {(0 : ℝ)} ⊆ U)
    (hFU : EqOn F (fun p => Ψ ((EuclideanGeometry.halfBallCylinderMap p).1, σ⁻¹ * p.2)) U) :
    ∃ c : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ) (𝓡 (m + 1))
        (EuclideanSpace ℝ (Fin m) × ℝ) (EuclideanSpace ℝ (Fin (m + 1))) ∞,
      {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} ⊆ c.source ∧
      c '' {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} = closure d₀.compactSide ∧
      (∀ p ∈ c.source, c p ∈ closure d.compactSide ↔ 0 ≤ p.2) ∧
      (∀ p ∈ c.source, c p ∈ closure d₁.compactSide ↔
        0 ≤ p.2 ∧ 1 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2) ∧
      (∀ p, c p = F (PartialDiffeomorph.halfBallInversion 1 one_ne_zero p)) := by
  let E := EuclideanSpace ℝ (Fin m)
  let P : Set (E × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2}
  let A := closure d₀.compactSide
  let B := closure d₁.compactSide
  let K := closure d.compactSide
  let D := closedBall (0 : E) 1 ×ˢ {(0 : ℝ)}
  let W := ball (0 : E) R ×ˢ Ioo (-b) b
  let φ : E × ℝ → E × ℝ := fun p => ((EuclideanGeometry.halfBallCylinderMap p).1, σ⁻¹ * p.2)
  have hφ : Continuous φ := EuclideanGeometry.contDiff_halfBallCylinderMap.continuous.fst.prodMk
    (continuous_const.mul continuous_snd)
  have hcenterW : ((0 : E), σ * b / 2) ∈ W := by
    refine ⟨mem_ball_self (zero_lt_one.trans hR), ?_⟩
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul, mem_Ioo] <;>
      constructor <;> linarith
  have hcenterK : Ψ (0, σ * b / 2) ∈ K := by
    rw [show K = A ∪ B from hK]
    exact Or.inl hconvex
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ E by simpa [E] using hm)
  have hrad : ∀ p ∈ W, Ψ p ∈ K ↔ ‖p.1‖ ≤ 1 := by
    rcases d.radial_sides_of_cylinder_chart Ψ.toHomeomorph hrank hb zero_lt_one hR
        (fun x hx t ht => hS (x, t) ⟨hx, ht⟩) with ⟨_, _, hin⟩ | ⟨_, _, hout⟩
    · exact hin
    · have hh := (hout (0, σ * b / 2) hcenterW).mp hcenterK
      simp only [norm_zero] at hh
      exact False.elim (by linarith)
  have hFD : F '' D = Ψ '' D := by
    apply image_congr
    rintro ⟨x, t⟩ hp
    have ht : t = 0 := hp.2
    subst t
    rw [hFU (hDU hp)]
    change Ψ ((EuclideanGeometry.halfBallCylinderMap (x, 0)).1, σ⁻¹ * 0) = Ψ (x, 0)
    rw [EuclideanGeometry.halfBallCylinderMap_apply_zero, mul_zero]
  have hFA (p : E × ℝ) : F p ∈ A ↔ p ∈ P := by
    rw [show A = F '' P from hF.symm]
    exact F.injective.mem_set_image
  have hFAB (p : E × ℝ) : F p ∈ A ∩ B ↔ p ∈ D := by
    rw [show A ∩ B = Ψ '' D from hshared, ← hFD]
    exact F.injective.mem_set_image
  let V := (U ∩ {p : E × ℝ | |p.2| < 1 / 4}) ∩ φ ⁻¹' W
  have hV : IsOpen V := (hU.inter (isOpen_lt continuous_snd.abs continuous_const)).inter
    ((isOpen_ball.prod isOpen_Ioo).preimage hφ)
  have hDV : D ⊆ V := by
    intro p hp
    have ht : p.2 = 0 := hp.2
    refine ⟨⟨hDU hp, by change |p.2| < 1 / 4; rw [ht]; norm_num⟩, ?_⟩
    change φ p ∈ W
    have heq : p = (p.1, 0) := Prod.ext rfl ht
    rw [heq]
    change ((EuclideanGeometry.halfBallCylinderMap (p.1, 0)).1, σ⁻¹ * 0) ∈ W
    rw [EuclideanGeometry.halfBallCylinderMap_apply_zero, mul_zero]
    exact ⟨closedBall_subset_ball hR hp.1, neg_neg_of_pos hb, hb⟩
  have hVK : ∀ p ∈ V, F p ∈ K ↔ ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 := by
    intro p hp
    rw [hFU hp.1.1, hrad (φ p) hp.2]
    have hn : ‖(EuclideanGeometry.halfBallCylinderMap p).1‖ ≤ 1 ↔
        ‖(EuclideanGeometry.halfBallCylinderMap p).1‖ ^ 2 ≤ 1 := by
      constructor <;> intro hh <;> nlinarith [norm_nonneg (EuclideanGeometry.halfBallCylinderMap p).1]
    exact hn.trans (EuclideanGeometry.halfBallCylinderMap_norm_sq_le_iff hp.1.2)
  let N := V ∪ ({p : E × ℝ | 0 < p.2} ∩ F ⁻¹' Bᶜ)
  have hN : IsOpen N := hV.union ((isOpen_lt continuous_const continuous_snd).inter
    (isClosed_closure.isOpen_compl.preimage F.continuous))
  have hPN : P ⊆ N := by
    intro p hp
    rcases eq_or_lt_of_le hp.2 with ht | ht
    · apply Or.inl
      apply hDV
      refine ⟨mem_closedBall_zero_iff.mpr ?_, ht.symm⟩
      have := hp.1
      rw [← ht] at this
      nlinarith [norm_nonneg p.1]
    · refine Or.inr ⟨ht, ?_⟩
      intro hh
      exact ht.ne' ((hFAB p).mp ⟨(hFA p).mpr hp, hh⟩).2
  have hNK : ∀ p ∈ N, F p ∈ K ↔ ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 := by
    intro p hp
    rcases hp with hp | hp
    · exact hVK p hp
    · rw [show K = A ∪ B from hK, mem_union, or_iff_left hp.2, hFA]
      exact and_iff_left hp.1.le
  have hNB : ∀ p ∈ N, F p ∈ B ↔ ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ p.2 ≤ 0 := by
    intro p hp
    constructor
    · intro hh
      have hnorm := (hNK p hp).mp (by rw [show K = A ∪ B from hK]; exact Or.inr hh)
      refine ⟨hnorm, ?_⟩
      by_contra ht
      have hpos : 0 < p.2 := lt_of_not_ge ht
      have hzero := ((hFAB p).mp ⟨(hFA p).mpr ⟨hnorm, hpos.le⟩, hh⟩).2
      exact hpos.ne' hzero
    · rintro ⟨hnorm, ht⟩
      by_cases hzero : p.2 = 0
      · apply ((hFAB p).mpr ?_).2
        refine ⟨mem_closedBall_zero_iff.mpr ?_, hzero⟩
        rw [hzero] at hnorm
        nlinarith [norm_nonneg p.1]
      · have hKp := (hNK p hp).mpr hnorm
        rw [show K = A ∪ B from hK] at hKp
        apply hKp.resolve_left
        intro hA
        exact hzero (le_antisymm ht ((hFA p).mp hA).2)
  let J := PartialDiffeomorph.halfBallInversion (E := E) 1 one_ne_zero
  let c := J.trans (DifferentialGeometry.Topology.PartialDiffeomorph.restrict
    F.toPartialDiffeomorph N hN)
  have hJimage : J '' P = P := by
    simpa only [one_pow] using
      (PartialDiffeomorph.halfBallInversion_image_halfBall (E := E) zero_lt_one)
  have hcapply (p : E × ℝ) : c p = F (J p) := rfl
  have hPc : P ⊆ c.source := by
    intro p hp
    exact ⟨PartialDiffeomorph.mem_halfBallInversion_source_of_snd_nonneg zero_lt_one hp.2,
      mem_univ _, hPN (hJimage.subset (mem_image_of_mem J hp))⟩
  have hcimage : c '' P = A := by
    calc
      c '' P = F '' (J '' P) := by rw [image_image]; rfl
      _ = F '' P := by rw [hJimage]
      _ = A := hF
  refine ⟨c, hPc, hcimage, ?_, ?_, hcapply⟩
  · intro p hp
    rw [hcapply, hNK (J p) hp.2.2]
    simpa only [one_pow] using
      (PartialDiffeomorph.norm_sq_halfBallInversion_le_iff zero_lt_one hp.1)
  · intro p hp
    rw [hcapply, hNB (J p) hp.2.2]
    apply Iff.and
    · simpa only [one_pow] using
        (PartialDiffeomorph.norm_sq_halfBallInversion_le_iff zero_lt_one hp.1)
    · simpa only [one_pow] using
        (PartialDiffeomorph.halfBallInversion_snd_nonpos_iff zero_lt_one hp.1)

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/FlatCapAttachment.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/FlatCapAbsorption.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem corner_chart_pullback
    {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]
    (Ψ : (E × ℝ) ≃ₘ[ℝ] F) (e : OpenPartialHomeomorph F (P × (ℝ × ℝ)))
    {R b ρ σ : ℝ}
    (hsource : e.source = Ψ '' {p : E × ℝ | p ∈ ball 0 R ×ˢ Ioo (-b) b ∧ 1 - ρ < ‖p.1‖ ^ 2})
    (hcoord : ∀ p : E × ℝ, (e (Ψ p)).2 = (1 - ‖p.1‖ ^ 2, σ * p.2))
    {q : P × (ℝ × ℝ)} (hq : q ∈ e.target) :
    ∃ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
      e.symm q = Ψ p ∧ q.2 = (1 - ‖p.1‖ ^ 2, σ * p.2) := by
  have hs := e.map_target hq
  rw [hsource] at hs
  obtain ⟨p, hp, heq⟩ := hs
  refine ⟨p, hp.1, heq.symm, ?_⟩
  have hh := hcoord p
  rwa [heq, e.right_inv hq] at hh

variable (m : ℕ)

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩

theorem exists_diffeomorph_flat_cap_absorption
    (hm : 0 < m) {X : Type*}
    {e : X → EuclideanSpace ℝ (Fin ((m + 1) + 1))}
    {f g : Fin 2 → X → EuclideanSpace ℝ (Fin ((m + 1) + 1))}
    (d : SphereSides (range e)) (df : ∀ i, SphereSides (range (f i)))
    (dg : ∀ i, SphereSides (range (g i)))
    (Ψ : (EuclideanSpace ℝ (Fin (m + 1)) × ℝ) ≃ₘ[ℝ]
      EuclideanSpace ℝ (Fin ((m + 1) + 1)))
    (χ : Fin 2 → EuclideanSpace ℝ (Fin (m + 1)) → X)
    (D : EuclideanSpace ℝ (Fin ((m + 1) + 1)) ≃ₘ[ℝ]
      EuclideanSpace ℝ (Fin ((m + 1) + 1)))
    {S : Fin 2 → Set X} {R b σ : ℝ} {a : Fin 2 → ℝ}
    (hR : 1 < R) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b) (hσ : σ = 1 ∨ σ = -1)
    (hχS : ∀ i, χ i '' closedBall 0 1 = S i)
    (hcap : ∀ i, ∀ x ∈ closedBall 0 1,
      f i (χ i x) = Ψ (EuclideanGeometry.cylinderCap ((if i = 0 then σ else -σ) * a i) x))
    (hflat : ∀ i, ∀ x ∈ closedBall 0 1, g i (χ i x) = Ψ (x, 0))
    (hfix : ∀ i, EqOn (f i) e (S i)ᶜ) (hgfix : ∀ i, EqOn (g i) e (S i)ᶜ)
    (hret : ∀ i, ∀ p ∈ ball 0 R ×ˢ Ioo (-b) b,
      Ψ p ∈ e '' (S i)ᶜ ↔ ‖p.1‖ = 1 ∧ 0 < (if i = 0 then σ else -σ) * p.2)
    (hS : ∀ p ∈ ball 0 R ×ˢ Ioo (-b) b, Ψ p ∈ range e ↔ ‖p.1‖ = 1)
    (hshared : range (g 0) ∩ range (g 1) = Ψ '' (closedBall 0 1 ×ˢ {(0 : ℝ)}))
    (hrel : (Disjoint (dg 0).compactSide (dg 1).compactSide ∧
        closure d.compactSide = closure (dg 0).compactSide ∪ closure (dg 1).compactSide ∧
        closure (dg 0).compactSide ∩ closure (dg 1).compactSide =
          Ψ '' (closedBall 0 1 ×ˢ {(0 : ℝ)})) ∨
      ((dg 0).compactSide ⊆ (dg 1).compactSide ∧
        closure d.compactSide = closure (interior (closure (dg 1).compactSide) \ closure (dg 0).compactSide) ∧
        closure (dg 1).compactSide = closure d.compactSide ∪ closure (dg 0).compactSide))
    (hD : D '' closedBall 0 1 = closure (df 0).compactSide) :
    ∃ H : EuclideanSpace ℝ (Fin ((m + 1) + 1)) ≃ₘ[ℝ]
        EuclideanSpace ℝ (Fin ((m + 1) + 1)),
      H '' closure (df 1).compactSide = closure d.compactSide ∧ H '' range (f 1) = range e := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let M := EuclideanSpace ℝ (Fin ((m + 1) + 1))
  have hb : 0 < b := (ha 0).trans (hab 0)
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hnegσ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  have htrace₀ := EuclideanGeometry.mem_range_flat_cap_iff (Ψ := Ψ) Ψ.injective (χ 0) (hχS 0) (hflat 0) (hgfix 0) (hret 0)
  have htrace₁ := EuclideanGeometry.mem_range_flat_cap_iff (Ψ := Ψ) Ψ.injective (χ 1) (hχS 1) (hflat 1) (hgfix 1) (hret 1)
  simp only [ite_true] at htrace₀
  simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false] at htrace₁
  have hside₀ := (dg 0).toTwoSidedSeparation.closed_positiveSide_in_flat_cap_cylinder_of_disjoint_or_subset
    (dg 1).toTwoSidedSeparation Ψ.toHomeomorph zero_lt_one hR hb hσne htrace₀ htrace₁
    (hrel.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  have hpcenter : ((0 : E), σ * b / 2) ∈ ball (0 : E) R ×ˢ Ioo (-b) b := by
    refine ⟨mem_ball_self (zero_lt_one.trans hR), ?_⟩
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul, mem_Ioo] <;> constructor <;> linarith
  have hposcenter : 0 < σ * (σ * b / 2) := by
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> linarith
  have hconvex : Ψ (0, σ * b / 2) ∈ closure (dg 0).compactSide :=
    (hside₀ _ hpcenter).mpr ⟨by simp, hposcenter.le⟩
  obtain ⟨F, hFA, U, hU, hDU, hFU⟩ := exists_diffeomorph_halfBall_flat_cap m (df 0) (dg 0)
    Ψ (χ 0) D hR (ha 0) (hab 0) hσ (hχS 0) (by simpa only [ite_true] using hcap 0)
    (hflat 0) (hfix 0) (hgfix 0) (by simpa only [ite_true] using hret 0) hconvex hD
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) (m + 1)
  let G := L.symm.toDiffeomorph.trans F
  let V := L.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage L.symm.continuous
  have hDV : closedBall (0 : E) 1 ×ˢ {(0 : ℝ)} ⊆ V := by
    intro p hp
    exact hDU (mem_image_of_mem _ hp)
  have hGV : EqOn G (fun p => Ψ ((EuclideanGeometry.halfBallCylinderMap p).1, σ⁻¹ * p.2)) V := by
    intro p hp
    have hh := hFU hp
    change F (L.symm p) = _
    simpa only [L, ContinuousLinearEquiv.apply_symm_apply] using hh
  have hGA : G '' {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} = closure (dg 0).compactSide := by
    rw [← hFA]
    change (F ∘ L.symm) '' _ = _
    rw [image_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      change ‖L.symm p‖ ^ 2 ≤ 1 ∧ 0 ≤ (L (L.symm p)).2
      rw [L.apply_symm_apply]
      have hn := EuclideanSpace.norm_sq_equivProdLast_symm (m + 1) p
      simp only [Real.norm_eq_abs, sq_abs] at hn
      change ‖L.symm p‖ ^ 2 = _ at hn
      rw [hn]
      exact hp
    · intro hz
      refine ⟨L z, ?_, L.symm_apply_apply z⟩
      have hn := EuclideanSpace.norm_sq_equivProdLast (m + 1) z
      simp only [Real.norm_eq_abs, sq_abs] at hn
      change ‖z‖ ^ 2 = ‖(L z).1‖ ^ 2 + (L z).2 ^ 2 at hn
      change ‖z‖ ^ 2 ≤ 1 ∧ 0 ≤ (L z).2 at hz
      rw [hn] at hz
      exact hz
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := (1 : ℝ))).mpr zero_le_one
  obtain ⟨ρ, hρ, hρ1, R', hR', hR'R, hR'ρ, c, hcs, hct, hcoord, hstrip, _⟩ :=
    exists_flat_cap_corner_chart_in_cylinder (n := m) (dg 1) Ψ ⟨v, hv⟩ hR hb hnegσ htrace₁
  have hcoord' (p : E × ℝ) : (c (Ψ p)).2 = (1 - ‖p.1‖ ^ 2, -σ * p.2) := congrArg Prod.snd (hcoord p)
  have hsource : Ψ '' (sphere (0 : E) 1 ×ˢ {(0 : ℝ)}) ⊆ c.source := by
    rintro z ⟨p, hp, rfl⟩
    rw [hcs]
    refine ⟨p, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact sphere_subset_ball hR' hp.1
    · have ht : p.2 = 0 := hp.2
      rw [ht]
      exact ⟨neg_neg_of_pos hb, hb⟩
    · have hn := mem_sphere_zero_iff_norm.mp hp.1
      rw [hn]
      linarith
  have hzero : (univ : Set (sphere (0 : E) 1)) ×ˢ {(0 : ℝ × ℝ)} ⊆ c.target := by
    rw [hct]
    intro p hp
    have hh : p.2 = 0 := hp.2
    exact ⟨mem_univ _, hh ▸ ⟨⟨neg_neg_of_pos hρ, hρ⟩, neg_neg_of_pos hb, hb⟩⟩
  have hret₁ : ∀ p ∈ ball (0 : E) R' ×ˢ Ioo (-b) b,
      Ψ p ∈ e '' (S 1)ᶜ ↔ ‖p.1‖ = 1 ∧ 0 < -σ * p.2 := by
    intro p hp
    simpa only [show (1 : Fin 2) ≠ 0 by decide, ite_false] using
      hret 1 p ⟨ball_subset_ball hR'R.le hp.1, hp.2⟩
  have hcap₁ : ∀ x ∈ closedBall (0 : E) 1,
      f 1 (χ 1 x) = Ψ (EuclideanGeometry.cylinderCap (-σ * a 1) x) := by
    simpa only [show (1 : Fin 2) ≠ 0 by decide, ite_false] using hcap 1
  have hfinish (H : M ≃ₘ[ℝ] M) (hH : H '' closure (df 1).compactSide = closure d.compactSide) :
      H '' range (f 1) = range e := by
    have hfront (d : SphereSides (range e)) : frontier (closure d.compactSide) = range e := by
      rw [frontier, closure_closure, d.interior_closure_compactSide,
        ← d.isOpen_compactSide.frontier_eq, d.frontier_compactSide]
    have hf : frontier (closure (df 1).compactSide) = range (f 1) := by
      rw [frontier, closure_closure, (df 1).interior_closure_compactSide,
        ← (df 1).isOpen_compactSide.frontier_eq, (df 1).frontier_compactSide]
    have hi : H '' frontier (closure (df 1).compactSide) =
        frontier (H '' closure (df 1).compactSide) := H.toHomeomorph.image_frontier _
    rw [hf, hH, hfront d] at hi
    exact hi
  rcases hrel with hdisj | hnest
  · have hside₁ := (dg 1).toTwoSidedSeparation.closed_positiveSide_in_flat_cap_cylinder_of_disjoint_or_subset
      (dg 0).toTwoSidedSeparation Ψ.toHomeomorph zero_lt_one hR hb (neg_ne_zero.mpr hσne)
      htrace₁ (by
        intro p hp
        change Ψ p ∈ range (g 0) ↔ (‖p.1‖ ≤ 1 ∧ p.2 = 0) ∨ (‖p.1‖ = 1 ∧ 0 < - -σ * p.2)
        simpa only [neg_neg] using htrace₀ p hp) (Or.inl hdisj.1.symm)
    change ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
      Ψ p ∈ closure (dg 1).compactSide ↔ ‖p.1‖ ≤ 1 ∧ 0 ≤ -σ * p.2 at hside₁
    have hraw : ∀ q ∈ c.target, c.toOpenPartialHomeomorph.symm q ∈ closure (dg 1).compactSide ↔
        0 ≤ q.2.1 ∧ 0 ≤ q.2.2 := by
      intro q hq
      obtain ⟨p, hp, hqp, hqcoord⟩ := corner_chart_pullback Ψ c.toOpenPartialHomeomorph hcs hcoord' hq
      rw [hqp, hside₁ p ⟨ball_subset_ball hR'R.le hp.1, hp.2⟩, hqcoord]
      apply and_congr_left
      intro _
      constructor <;> intro hh <;> nlinarith [norm_nonneg p.1]
    obtain ⟨k, hPk, hkA, hkK, hkB, hkapply⟩ := exists_halfBall_deletion_chart_of_disjoint_flat_caps
      (m + 1) (by omega) d (dg 0) (dg 1) Ψ G hR hb hσ hS hconvex hdisj.2.2 hdisj.2.1 hGA hV hDV hGV
    have hout (x : M) (hx : x ∉ k.target) : x ∈ closure (dg 1).compactSide ↔ x ∈ closure d.compactSide := by
      have hxA : x ∉ closure (dg 0).compactSide := by
        rw [← hkA]
        rintro ⟨p, hp, rfl⟩
        exact hx (k.map_source (hPk hp))
      rw [hdisj.2.1]
      exact (or_iff_right hxA).symm
    obtain ⟨δ, hδ, hAbs⟩ := Handle.exists_diffeomorph_image_halfBall_rounding Ψ G k
      c.toOpenPartialHomeomorph hσne hPk hkapply hV hDV hGV hsource hcoord' hzero hraw hkK hkB hout
    obtain ⟨ε, hε, hεall⟩ := exists_between (lt_min hδ (lt_min zero_lt_one (lt_min hb hρ)))
    have hεδ := hεall.trans_le (min_le_left _ _)
    have hεrest := hεall.trans_le (min_le_right _ _)
    have hε1 := hεrest.trans_le (min_le_left _ _)
    have hεb := (hεrest.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hερ := (hεrest.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    obtain ⟨A, hA, _⟩ := hAbs ε ⟨hε, hεδ⟩
    obtain ⟨Φ, hΦ, _⟩ := exists_diffeomorph_flat_cap_rounding_closure (df 1) (dg 1)
      Ψ (χ 1) c.toOpenPartialHomeomorph hR' (ha 1) (hab 1) hε hε1 hεb hερ hnegσ
      (hχS 1) hcap₁ (hflat 1) (hfix 1) (hgfix 1) hret₁ hcs (fun p _ _ => hcoord' p)
      hraw (hstrip ε hερ hεb)
    have himage : (Φ.trans A) '' closure (df 1).compactSide = closure d.compactSide := by
      change (A ∘ Φ) '' _ = _
      rw [image_comp, hΦ, hA]
    exact ⟨Φ.trans A, himage, hfinish _ himage⟩
  · have hside₁ : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
        Ψ p ∈ closure (dg 1).compactSide ↔ 1 ≤ ‖p.1‖ ∨ -σ * p.2 ≤ 0 := by
      rcases (dg 1).toTwoSidedSeparation.closed_sides_in_flat_cap_cylinder Ψ.toHomeomorph
        zero_lt_one hR hb (neg_ne_zero.mpr hσne) htrace₁ with hh | hh
      · have hpB := closure_mono hnest.1 hconvex
        have hh' := (hh.1 _ hpcenter).mp hpB
        dsimp at hh'
        have ht : -σ * (σ * b / 2) = -(σ * (σ * b / 2)) := neg_mul _ _
        rw [ht] at hh'
        linarith [hh'.2]
      · exact hh.1
    have hraw : ∀ q ∈ c.target, c.toOpenPartialHomeomorph.symm q ∈ closure (dg 1).compactSide ↔
        q.2.1 ≤ 0 ∨ q.2.2 ≤ 0 := by
      intro q hq
      obtain ⟨p, hp, hqp, hqcoord⟩ := corner_chart_pullback Ψ c.toOpenPartialHomeomorph hcs hcoord' hq
      rw [hqp, hside₁ p ⟨ball_subset_ball hR'R.le hp.1, hp.2⟩, hqcoord]
      apply or_congr_left
      constructor <;> intro hh <;> nlinarith [norm_nonneg p.1]
    obtain ⟨k, hPk, hkA, hkK, _, hkapply⟩ := exists_halfBall_attachment_chart_of_nested_flat_caps
      (m + 1) (by omega) d (dg 0) (dg 1) Ψ G hR hb hσ hS htrace₀ hconvex hnest.1
      hshared hnest.2.1 hGA hV hDV hGV
    have hkB : ∀ p ∈ k.source, k p ∈ closure (dg 1).compactSide ↔
        p.2 ≤ 0 ∨ ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 := by
      intro p hp
      have hmA : k p ∈ closure (dg 0).compactSide ↔
          ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2 := by
        rw [← hkA]
        constructor
        · rintro ⟨q, hq, heq⟩
          have hqp : q = p := k.toOpenPartialHomeomorph.injOn (hPk hq) hp heq
          exact hqp ▸ hq
        · intro hh
          exact mem_image_of_mem _ hh
      rw [hnest.2.2, mem_union, hkK p hp, hmA]
      constructor
      · rintro (hh | ⟨hh, _⟩)
        · exact Or.inl hh
        · exact Or.inr hh
      · rintro (hh | hh)
        · exact Or.inl hh
        · exact (le_total p.2 0).elim Or.inl (fun ht => Or.inr ⟨hh, ht⟩)
    have hout (x : M) (hx : x ∉ k.target) : x ∈ closure (dg 1).compactSide ↔ x ∈ closure d.compactSide := by
      have hxA : x ∉ closure (dg 0).compactSide := by
        rw [← hkA]
        rintro ⟨p, hp, rfl⟩
        exact hx (k.map_source (hPk hp))
      rw [hnest.2.2]
      exact or_iff_left hxA
    obtain ⟨δ, hδ, hAbs⟩ := Handle.exists_diffeomorph_image_halfBall_reflex_rounding Ψ G k
      c.toOpenPartialHomeomorph hσne hPk hkapply hV hDV hGV hsource hcoord' hzero hraw hkK hkB hout
      (by rw [(dg 1).interior_closure_compactSide]) (by rw [d.interior_closure_compactSide])
    obtain ⟨ε, hε, hεall⟩ := exists_between (lt_min hδ (lt_min zero_lt_one (lt_min hb hρ)))
    have hεδ := hεall.trans_le (min_le_left _ _)
    have hεrest := hεall.trans_le (min_le_right _ _)
    have hε1 := hεrest.trans_le (min_le_left _ _)
    have hεb := (hεrest.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hερ := (hεrest.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hfull : (univ : Set (sphere (0 : E) 1)) ×ˢ closedBall (0 : ℝ × ℝ) ε ⊆ c.target := by
      rw [hct]
      intro p hp
      have hn := mem_closedBall_zero_iff.mp hp.2
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hn
      exact ⟨mem_univ _, (abs_lt.mp (hn.1.trans_lt hερ)), (abs_lt.mp (hn.2.trans_lt hεb))⟩
    obtain ⟨A, hA, _⟩ := hAbs ε ⟨hε, hεδ⟩
    obtain ⟨Φ, hΦ, _⟩ := exists_diffeomorph_flat_cap_reflex_rounding_closure (df 1) (dg 1)
      Ψ (χ 1) c.toOpenPartialHomeomorph hR' (ha 1) (hab 1) hε hε1 hεb hερ hnegσ
      (hχS 1) hcap₁ (hflat 1) (hfix 1) (hgfix 1) hret₁ hcs (fun p _ _ => hcoord' p) hraw hfull
    have himage : (Φ.trans A) '' closure (df 1).compactSide = closure d.compactSide := by
      change (A ∘ Φ) '' _ = _
      rw [image_comp, hΦ, hA]
    exact ⟨Φ.trans A, himage, hfinish _ himage⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/FlatCapAbsorption.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/FlatCapBallReconstruction.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_diffeomorph_ball_of_flat_caps (m : ℕ)
    (hm : 0 < m) {X : Type*}
    {e : X → EuclideanSpace ℝ (Fin ((m + 1) + 1))}
    {f g : Fin 2 → X → EuclideanSpace ℝ (Fin ((m + 1) + 1))}
    (d : SphereSides (range e)) (df : ∀ i, SphereSides (range (f i)))
    (dg : ∀ i, SphereSides (range (g i)))
    (Ψ : (EuclideanSpace ℝ (Fin (m + 1)) × ℝ) ≃ₘ[ℝ]
      EuclideanSpace ℝ (Fin ((m + 1) + 1)))
    (χ : Fin 2 → EuclideanSpace ℝ (Fin (m + 1)) → X)
    (D : Fin 2 → EuclideanSpace ℝ (Fin ((m + 1) + 1)) ≃ₘ[ℝ]
      EuclideanSpace ℝ (Fin ((m + 1) + 1)))
    {S : Fin 2 → Set X} {R b σ : ℝ} {a : Fin 2 → ℝ}
    (hR : 1 < R) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b) (hσ : σ = 1 ∨ σ = -1)
    (hχS : ∀ i, χ i '' closedBall 0 1 = S i)
    (hcap : ∀ i, ∀ x ∈ closedBall 0 1,
      f i (χ i x) = Ψ (EuclideanGeometry.cylinderCap ((if i = 0 then σ else -σ) * a i) x))
    (hflat : ∀ i, ∀ x ∈ closedBall 0 1, g i (χ i x) = Ψ (x, 0))
    (hfix : ∀ i, EqOn (f i) e (S i)ᶜ) (hgfix : ∀ i, EqOn (g i) e (S i)ᶜ)
    (hret : ∀ i, ∀ p ∈ ball 0 R ×ˢ Ioo (-b) b,
      Ψ p ∈ e '' (S i)ᶜ ↔ ‖p.1‖ = 1 ∧ 0 < (if i = 0 then σ else -σ) * p.2)
    (hS : ∀ p ∈ ball 0 R ×ˢ Ioo (-b) b, Ψ p ∈ range e ↔ ‖p.1‖ = 1)
    (hshared : range (g 0) ∩ range (g 1) = Ψ '' (closedBall 0 1 ×ˢ {(0 : ℝ)}))
    (hrel : (Disjoint (dg 0).compactSide (dg 1).compactSide ∧
        closure d.compactSide = closure (dg 0).compactSide ∪ closure (dg 1).compactSide ∧
        closure (dg 0).compactSide ∩ closure (dg 1).compactSide =
          Ψ '' (closedBall 0 1 ×ˢ {(0 : ℝ)})) ∨
      ((dg 0).compactSide ⊆ (dg 1).compactSide ∧
        closure d.compactSide = closure (interior (closure (dg 1).compactSide) \ closure (dg 0).compactSide) ∧
        closure (dg 1).compactSide = closure d.compactSide ∪ closure (dg 0).compactSide) ∨
      ((dg 1).compactSide ⊆ (dg 0).compactSide ∧
        closure d.compactSide = closure (interior (closure (dg 0).compactSide) \ closure (dg 1).compactSide) ∧
        closure (dg 0).compactSide = closure d.compactSide ∪ closure (dg 1).compactSide))
    (hD : ∀ i, D i '' closedBall 0 1 = closure (df i).compactSide) :
    ∃ H : EuclideanSpace ℝ (Fin ((m + 1) + 1)) ≃ₘ[ℝ]
        EuclideanSpace ℝ (Fin ((m + 1) + 1)),
      H '' closedBall 0 1 = closure d.compactSide ∧ H '' sphere 0 1 = range e := by
  let M := EuclideanSpace ℝ (Fin ((m + 1) + 1))
  have hfinish (H : M ≃ₘ[ℝ] M) (hH : H '' closedBall 0 1 = closure d.compactSide) :
      H '' sphere 0 1 = range e := by
    have hh : H '' frontier (closedBall 0 1) = frontier (H '' closedBall 0 1) :=
      H.toHomeomorph.image_frontier _
    rw [frontier_closedBall _ one_ne_zero, hH, frontier, closure_closure, d.interior_closure_compactSide,
      ← d.isOpen_compactSide.frontier_eq, d.frontier_compactSide] at hh
    exact hh
  have hforward (hcase :
      (Disjoint (dg 0).compactSide (dg 1).compactSide ∧
        closure d.compactSide = closure (dg 0).compactSide ∪ closure (dg 1).compactSide ∧
        closure (dg 0).compactSide ∩ closure (dg 1).compactSide = Ψ '' (closedBall 0 1 ×ˢ {(0 : ℝ)})) ∨
      ((dg 0).compactSide ⊆ (dg 1).compactSide ∧
        closure d.compactSide = closure (interior (closure (dg 1).compactSide) \ closure (dg 0).compactSide) ∧
        closure (dg 1).compactSide = closure d.compactSide ∪ closure (dg 0).compactSide)) :
      ∃ H : M ≃ₘ[ℝ] M, H '' closedBall 0 1 = closure d.compactSide := by
    obtain ⟨H, hH, _⟩ := exists_diffeomorph_flat_cap_absorption m hm d df dg Ψ χ (D 0)
      hR ha hab hσ hχS hcap hflat hfix hgfix hret hS hshared hcase (hD 0)
    refine ⟨(D 1).trans H, ?_⟩
    change (H ∘ D 1) '' _ = _
    rw [image_comp, hD 1, hH]
  rcases hrel with hdisj | hnest | hnest
  · obtain ⟨H, hH⟩ := hforward (Or.inl hdisj)
    exact ⟨H, hH, hfinish H hH⟩
  · obtain ⟨H, hH⟩ := hforward (Or.inr hnest)
    exact ⟨H, hH, hfinish H hH⟩
  · let τ : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
    have hsign (i : Fin 2) : (if τ i = 0 then σ else -σ) = (if i = 0 then -σ else - -σ) := by
      fin_cases i <;> simp [τ]
    have hnegσ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨H, hH, _⟩ := exists_diffeomorph_flat_cap_absorption m hm d
      (fun i => df (τ i)) (fun i => dg (τ i)) Ψ (fun i => χ (τ i)) (D 1)
      hR (fun i => ha (τ i)) (fun i => hab (τ i)) hnegσ (fun i => hχS (τ i))
      (by intro i x hx; simpa only [hsign] using hcap (τ i) x hx)
      (fun i => hflat (τ i)) (fun i => hfix (τ i)) (fun i => hgfix (τ i))
      (by intro i p hp; simpa only [hsign] using hret (τ i) p hp) hS
      (by simpa [τ, inter_comm] using hshared)
      (Or.inr (by simpa [τ] using hnest))
      (by simpa [τ] using hD 1)
    have hball : ((D 0).trans H) '' closedBall 0 1 = closure d.compactSide := by
      change (H ∘ D 0) '' _ = _
      rw [image_comp, hD 0]
      simpa [τ] using hH
    exact ⟨(D 0).trans H, hball, hfinish _ hball⟩

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem exists_diffeomorph_ball_of_flat_cap_reconstruction
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {b : Fin 2 → ClosedCell 2 → SphereTwo}
    (hb : ∀ i, IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ (b i))
    {η : AddCircle (1 : ℝ) → SphereTwo}
    (hbboundary : ∀ i, range (b i ∘ cellBoundaryInclusion 2) = range η)
    (hcover : range (b 0) ∪ range (b 1) = univ)
    (hinter : range (b 0) ∩ range (b 1) = range η)
    (Ψ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] EuclideanThree)
    {R ε : ℝ} (hR : 1 < R)
    (hS : Ψ ⁻¹' range e ∩ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Icc (-ε) ε) =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-ε) ε)
    (hboundary : e '' range η = Ψ '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}))
    (χ : Fin 2 → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) SphereTwo ∞)
    (hχ : ∀ i, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ (χ i).source)
    (hχD : ∀ i, χ i '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = range (b i))
    {a : Fin 2 → ℝ} {σ : ℝ} (ha : ∀ i, 0 < a i) (haε : ∀ i, a i < ε)
    (hσ : σ = 1 ∨ σ = -1)
    {f g : Fin 2 → SphereTwo → EuclideanThree}
    (hf : ∀ i, IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (f i))
    (hcap : ∀ i, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f i (χ i x) = Ψ (EuclideanGeometry.cylinderCap ((if i = 0 then σ else -σ) * a i) x))
    (hffix : ∀ i, EqOn (f i) e (range (b i))ᶜ)
    (hret : ∀ i, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Ioo (-ε) ε,
      Ψ p ∈ e '' (range (b i))ᶜ ↔ ‖p.1‖ = 1 ∧ 0 < (if i = 0 then σ else -σ) * p.2)
    (hflat : ∀ i, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, g i (χ i x) = Ψ (x, 0))
    (hgfix : ∀ i, EqOn (g i) e (range (b i))ᶜ)
    (hrange : ∀ i, range (g i) = Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}) ∪
      e '' (range (b i))ᶜ)
    (hgin : range (g 0) ∩ range (g 1) =
      Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}))
    (hgun : range (g 0) ∪ range (g 1) = range e ∪
      Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}))
    (D : Fin 2 → EuclideanThree ≃ₘ[ℝ] EuclideanThree)
    (hD : ∀ i, D i '' closedBall 0 1 = closure
      (smoothSphereSidesOpenThreeSpace (f i) (hf i)
        (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides.compactSide) :
    let d := (smoothSphereSidesOpenThreeSpace e he
      (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides
    ∃ H : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
      H '' closedBall 0 1 = closure d.compactSide ∧ H '' sphere 0 1 = range e := by
  let s : Fin 2 → ℝ := fun i => if i = 0 then σ else -σ
  have hs (i : Fin 2) : s i = 1 ∨ s i = -1 := by
    dsimp [s]
    split_ifs
    · exact hσ
    · rcases hσ with rfl | rfl <;> norm_num
  have hsa (i : Fin 2) : s i * a i ≠ 0 :=
    mul_ne_zero (by rcases hs i with hh | hh <;> rw [hh] <;> norm_num) (ha i).ne'
  have hab (i : Fin 2) : |s i * a i| < ε := by
    have habs : |s i| = 1 := by rcases hs i with hh | hh <;> rw [hh] <;> norm_num
    rw [abs_mul, habs, one_mul, abs_of_pos (ha i)]
    exact haε i
  have hside (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2) × ℝ)
      (hp : p ∈ ball 0 R ×ˢ Ioo (-ε) ε) (hh : Ψ p ∈ e '' (range (b i))ᶜ) :
      ‖p.1‖ = 1 ∧ 0 ≤ (s i * a i) * p.2 := by
    have ht := (hret i p hp).mp hh
    refine ⟨ht.1, ?_⟩
    have hn : 0 ≤ a i * (s i * p.2) := mul_nonneg (ha i).le ht.2.le
    nlinarith
  obtain ⟨Φ, C, dg, _, hrel⟩ := exists_flat_cap_reconstruction_regions he hb hbboundary hcover
    hinter Ψ hR hS hboundary χ hχ hχD hsa hab hf hcap hffix hside hflat hgfix hrange hgin hgun
  let d := (smoothSphereSidesOpenThreeSpace e he
    (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides
  let df := fun i => (smoothSphereSidesOpenThreeSpace (f i) (hf i)
    (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides
  have hcyl : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Ioo (-ε) ε,
      Ψ p ∈ range e ↔ ‖p.1‖ = 1 := by
    intro p hp
    have hclosed : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Icc (-ε) ε :=
      ⟨ball_subset_closedBall hp.1, Ioo_subset_Icc_self hp.2⟩
    constructor
    · intro hh
      have hh' := hS.subset ⟨hh, hclosed⟩
      exact mem_sphere_zero_iff_norm.mp hh'.1
    · intro hh
      exact (hS.symm.subset ⟨mem_sphere_zero_iff_norm.mpr hh, hclosed.2⟩).1
  apply exists_diffeomorph_ball_of_flat_caps 1 (by norm_num) d df dg Ψ (fun i => χ i) D hR ha haε hσ hχD
    hcap hflat hffix hgfix hret hcyl hgin _ hD
  rcases hrel with hh | hh | hh
  · exact Or.inl hh
  · exact Or.inr (Or.inl ⟨hh.1.subset, hh.2.2.1, hh.2.2.2.1⟩)
  · exact Or.inr (Or.inr ⟨hh.1.subset, hh.2.2.1, hh.2.2.2.1⟩)

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/FlatCapBallReconstruction.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/CylinderCapBall.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem exists_diffeomorph_ball_of_cylinderCap_replacements
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {b : Fin 2 → ClosedCell 2 → SphereTwo}
    (hb : ∀ i, IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ (b i))
    {η : AddCircle (1 : ℝ) → SphereTwo}
    (hbboundary : ∀ i, range (b i ∘ cellBoundaryInclusion 2) = range η)
    (hcover : range (b 0) ∪ range (b 1) = univ)
    (hinter : range (b 0) ∩ range (b 1) = range η)
    (Ψ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] EuclideanThree)
    {R ε : ℝ} (hR : 1 < R)
    (hS : Ψ ⁻¹' range e ∩ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Icc (-ε) ε) =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-ε) ε)
    (hboundary : e '' range η = Ψ '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}))
    (χ : Fin 2 → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) SphereTwo ∞)
    (hχ : ∀ i, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ (χ i).source)
    (hχD : ∀ i, χ i '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = range (b i))
    {a : Fin 2 → ℝ} {σ : ℝ} (ha : ∀ i, 0 < a i) (haε : ∀ i, a i < ε)
    (hσ : σ = 1 ∨ σ = -1)
    {f : Fin 2 → SphereTwo → EuclideanThree}
    (hf : ∀ i, IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (f i))
    (hcap : ∀ i, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f i (χ i x) = Ψ (EuclideanGeometry.cylinderCap ((if i = 0 then σ else -σ) * a i) x))
    (hffix : ∀ i, EqOn (f i) e (range (b i))ᶜ)
    (hret : ∀ i, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Ioo (-ε) ε,
      Ψ p ∈ e '' (range (b i))ᶜ ↔ ‖p.1‖ = 1 ∧ 0 < (if i = 0 then σ else -σ) * p.2)
    (D : Fin 2 → EuclideanThree ≃ₘ[ℝ] EuclideanThree)
    (hD : ∀ i, D i '' closedBall 0 1 = closure
      (smoothSphereSidesOpenThreeSpace (f i) (hf i)
        (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides.compactSide) :
    let d := (smoothSphereSidesOpenThreeSpace e he
      (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides
    ∃ H : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
      H '' closedBall 0 1 = closure d.compactSide ∧ H '' sphere 0 1 = range e := by
  have hε : 0 < ε := (ha 0).trans (haε 0)
  have hinter' : e '' (range (b 0) ∩ range (b 1)) ⊆
      Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}) := by
    rw [hinter, hboundary]
    exact image_mono (prod_mono sphere_subset_closedBall (Subset.refl _))
  obtain ⟨g, hg, hgin, hgun⟩ := he.isEmbedding.exists_two_flat_cap_replacements
    Ψ.toHomeomorph.isEmbedding (fun i => (χ i).toOpenPartialHomeomorph) hR hε
    hcover hinter' hχ hχD (fun i => (hf i).contMDiff.continuous) hcap hffix hret
  exact exists_diffeomorph_ball_of_flat_cap_reconstruction he hb hbboundary hcover hinter Ψ hR hS
    hboundary χ hχ hχD ha haε hσ hf hcap hffix hret (fun i => (hg i).2.1)
    (fun i => (hg i).2.2.1) (fun i => (hg i).2.2.2.1) hgin hgun D hD

theorem exists_diffeomorph_ball_of_cylinderCap_images
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {b : Fin 2 → ClosedCell 2 → SphereTwo}
    (hb : ∀ i, IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ (b i))
    {η : AddCircle (1 : ℝ) → SphereTwo}
    (hbboundary : ∀ i, range (b i ∘ cellBoundaryInclusion 2) = range η)
    (hcover : range (b 0) ∪ range (b 1) = univ)
    (hinter : range (b 0) ∩ range (b 1) = range η)
    (Ψ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] EuclideanThree)
    {R ε : ℝ} (hR : 1 < R)
    (hS : Ψ ⁻¹' range e ∩ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Icc (-ε) ε) =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-ε) ε)
    (hboundary : e '' range η = Ψ '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}))
    (χ : Fin 2 → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) SphereTwo ∞)
    (hχ : ∀ i, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ (χ i).source)
    (hχD : ∀ i, χ i '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = range (b i))
    {a : Fin 2 → ℝ} {σ : ℝ} (ha : ∀ i, 0 < a i) (haε : ∀ i, a i < ε)
    (hσ : σ = 1 ∨ σ = -1)
    {f : Fin 2 → SphereTwo → EuclideanThree}
    (hf : ∀ i, IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (f i))
    (hcap : ∀ i, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f i (χ i x) = Ψ (EuclideanGeometry.cylinderCap ((if i = 0 then σ else -σ) * a i) x))
    (hffix : ∀ i, EqOn (f i) e (range (b i))ᶜ)
    (hret : ∀ i, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Ioo (-ε) ε,
      Ψ p ∈ e '' (range (b i))ᶜ ↔ ‖p.1‖ = 1 ∧ 0 < (if i = 0 then σ else -σ) * p.2)
    (T D : Fin 2 → EuclideanThree ≃ₘ[ℝ] EuclideanThree)
    (hD : ∀ i, D i '' sphere 0 1 = range (T i ∘ f i)) :
    let d := (smoothSphereSidesOpenThreeSpace e he
      (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides
    ∃ H : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
      H '' closedBall 0 1 = closure d.compactSide ∧ H '' sphere 0 1 = range e := by
  let A : Fin 2 → EuclideanThree ≃ₘ[ℝ] EuclideanThree := fun i => (D i).trans (T i).symm
  have hAsphere (i : Fin 2) : A i '' sphere 0 1 = range (f i) := by
    change ((T i).symm ∘ D i) '' _ = _
    rw [image_comp, hD i, range_comp]
    exact (T i).symm_image_image _
  have hAball (i : Fin 2) : A i '' closedBall 0 1 = closure
      (smoothSphereSidesOpenThreeSpace (f i) (hf i)
        (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides.compactSide := by
    let d := (smoothSphereSidesOpenThreeSpace (f i) (hf i)
      (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides
    let d' := standardUnitSphereSides.image (A i).toHomeomorph
    have hunion : d'.compactSide ∪ d'.endSide = (range (f i))ᶜ := by
      rw [d'.union_eq_compl]
      change (A i '' sphere 0 1)ᶜ = _
      rw [hAsphere i]
    have hside := (d.side_sets_unique_of_core_properties d'.compactSide d'.endSide
      d'.isOpen_compactSide d'.isOpen_endSide d'.isConnected_compactSide d'.isConnected_endSide
      d'.disjoint hunion d'.isCompact_closure_compactSide d'.not_isCompact_closure_endSide).1
    change A i '' ball 0 1 = d.compactSide at hside
    have hclosure : A i '' closure (ball 0 1) = closure (A i '' ball 0 1) :=
      (A i).toHomeomorph.image_closure _
    rw [closure_ball _ one_ne_zero, hside] at hclosure
    exact hclosure
  exact exists_diffeomorph_ball_of_cylinderCap_replacements he hb hbboundary hcover hinter Ψ hR hS hboundary
    χ hχ hχD ha haε hσ hf hcap hffix hret A hAball

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/CylinderCapBall.lean ======
