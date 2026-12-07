-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingFillingQuadrant.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingCrossingSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingTubeFillingRecognition.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34InteriorCrossingNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualCrossingSurfaces.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualCrossingNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualFillingCrossingNeighborhood.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingCircleMarkedCellHits
import Submission.DG.Topology.PiecewiseLinear.BallUnionFrontier
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingNeighborhoodQuadrants
import Submission.DG.Topology.PiecewiseLinear.Section34InteriorCrossingCellChain
import Submission.DG.Topology.PiecewiseLinear.Section34InteriorCrossingCircleSidePages
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingChainDiagram
import Submission.DG.Topology.PiecewiseLinear.Section34ActualCrossingSurfacesTransport
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularBandNeighborhood
import Submission.DG.Topology.PiecewiseLinear.Section34ActualCrossingInModel
import Submission.DG.Topology.PiecewiseLinear.Section34InteriorFillingQuadrantRegions
import Submission.DG.Topology.PiecewiseLinear.Section34ActualFillingRegions
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingModelRegions

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingFillingQuadrant.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem interior_subset_one_side_of_frontier_contact
    {M : Type*} [TopologicalSpace M] {R X : Set M} (hX : IsClosed X)
    (hreg : closure (interior R) = R) (hconn : IsPreconnected (interior R))
    (hcontact : R ∩ frontier X ⊆ frontier R) :
    (interior R ⊆ interior X ∧ R ⊆ X) ∨
      (interior R ⊆ Xᶜ ∧ R ⊆ closure Xᶜ) := by
  have hcover : interior R ⊆ interior X ∪ Xᶜ := by
    intro x hx
    by_cases hxX : x ∈ X
    · exact Or.inl ((mem_interior_iff_notMem_frontier hxX).mpr
        fun hfr => (hcontact ⟨interior_subset hx, hfr⟩).2 hx)
    · exact Or.inr hxX
  rcases hconn.subset_or_subset isOpen_interior hX.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hcover with hin | hout
  · exact Or.inl ⟨hin, hreg ▸ closure_minimal (hin.trans interior_subset) hX⟩
  · exact Or.inr ⟨hout, hreg ▸ closure_mono hout⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem filling_eq_positive_quadrant
    {R U : Set E} {x : E} {φ : E → ℝ × ℝ × ℝ} {ρ : ℝ}
    (hR : IsClosed R) (hU : IsOpen U) (hxU : x ∈ U)
    (hφ : IsPLHomeomorphOn φ U (Metric.ball 0 ρ))
    (hxR : x ∈ closure (interior R))
    (hsub : ∀ y ∈ U, y ∈ R → 0 ≤ (φ y).2.1 ∧ 0 ≤ (φ y).2.2)
    (hfront : ∀ y ∈ U, y ∈ frontier R → (φ y).2.1 = 0 ∨ (φ y).2.2 = 0)
    (havoid : ∀ y ∈ U, y ∈ interior R → (φ y).2.1 ≠ 0 ∧ (φ y).2.2 ≠ 0) :
    ∀ y ∈ U, y ∈ R ↔ 0 ≤ (φ y).2.1 ∧ 0 ≤ (φ y).2.2 := by
  let ψ := Function.invFunOn φ U
  let Q : Set (ℝ × ℝ × ℝ) := Metric.ball 0 ρ ∩ {z | 0 < z.2.1 ∧ 0 < z.2.2}
  have hψc : ContinuousOn ψ (Metric.ball 0 ρ) :=
    hφ.isPiecewiseAffineOn_invFunOn.continuousOn
  have hψU : ∀ z ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ρ, ψ z ∈ U :=
    fun z hz => hφ.symm.bijOn.mapsTo hz
  have hφψ : ∀ z ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ρ, φ (ψ z) = z :=
    fun z hz => hφ.bijOn.invOn_invFunOn.2 hz
  have hQ : IsPreconnected Q := by
    exact ((convex_ball _ _).inter ((convex_halfSpace_gt
      (((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).isLinear) 0).inter
      (convex_halfSpace_gt
        (((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).isLinear) 0))).isPreconnected
  have hdis : Disjoint (ψ '' Q) (frontier R) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ hfr
    have h := hfront (ψ z) (hψU z hz.1) hfr
    rw [hφψ z hz.1] at h
    exact h.elim hz.2.1.ne' hz.2.2.ne'
  have hmeet : ((ψ '' Q) ∩ R).Nonempty := by
    obtain ⟨y, hyU, hyR⟩ := mem_closure_iff_nhds.mp hxR U (hU.mem_nhds hxU)
    have hy := hsub y hyU (interior_subset hyR)
    have hn := havoid y hyU hyR
    refine ⟨y, ⟨φ y, ⟨hφ.bijOn.mapsTo hyU,
      lt_of_le_of_ne hy.1 hn.1.symm, lt_of_le_of_ne hy.2 hn.2.symm⟩,
      hφ.bijOn.invOn_invFunOn.1 hyU⟩, interior_subset hyR⟩
  have hQR : ψ '' Q ⊆ R :=
    IsPreconnected.subset_of_disjoint_frontier
      (hQ.image ψ (hψc.mono inter_subset_left)) hmeet hdis
  intro y hyU
  refine ⟨hsub y hyU, fun hy => ?_⟩
  have hzQ : φ y ∈ closure Q := by
    let f : ℝ → ℝ × ℝ × ℝ := fun t => ((φ y).1, (φ y).2.1 + t, (φ y).2.2 + t)
    have hfc : Continuous f := by fun_prop
    have hlim : Filter.Tendsto f (𝓝[>] 0) (𝓝 (φ y)) := by
      simpa only [f, add_zero, Prod.eta] using
        (hfc.tendsto 0).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hlim
    filter_upwards [hlim.eventually_mem (Metric.isOpen_ball.mem_nhds
      (hφ.bijOn.mapsTo hyU)), self_mem_nhdsWithin] with t ht hpos
    exact ⟨ht, add_pos_of_nonneg_of_pos hy.1 hpos, add_pos_of_nonneg_of_pos hy.2 hpos⟩
  have hmem := (hψc.continuousAt
    (Metric.isOpen_ball.mem_nhds (hφ.bijOn.mapsTo hyU))).continuousWithinAt.mem_closure_image hzQ
  change Function.invFunOn φ U (φ y) ∈ closure (ψ '' Q) at hmem
  rw [hφ.bijOn.invOn_invFunOn.1 hyU] at hmem
  exact closure_minimal hQR hR hmem

private theorem filling_side_of_frontier_plane
    {R X U : Set E} {x : E} {φ : E → ℝ × ℝ × ℝ} {ρ : ℝ}
    (hX : IsClosed X) (hreg : closure (interior R) = R)
    (hconn : IsPreconnected (interior R)) (hcontact : R ∩ frontier X ⊆ frontier R)
    (hU : IsOpen U) (hxU : x ∈ U) (hφ : IsPLHomeomorphOn φ U (Metric.ball 0 ρ))
    (hφx : φ x = 0) (hread : ∀ y ∈ U, y ∈ frontier X ↔ (φ y).2.1 = 0)
    (hxX : x ∈ closure (interior X)) :
    (∀ y ∈ U, y ∈ R → 0 ≤ (φ y).2.1) ∨
      ∀ y ∈ U, y ∈ R → (φ y).2.1 ≤ 0 := by
  have hside := side_of_frontier_plane hU hxU hφ hφx hread hX hxX
  have hRside := interior_subset_one_side_of_frontier_contact hX hreg hconn hcontact
  have hout (hR : R ⊆ closure Xᶜ) : ∀ y ∈ R, y ∉ interior X := by
    intro y hy
    have hh := hR hy
    rwa [closure_compl] at hh
  rcases hside with hpos | hneg
  · rcases hRside with ⟨-, hin⟩ | ⟨-, hex⟩
    · exact Or.inl fun y hy hyR => (hpos y hy).mp (hin hyR)
    · refine Or.inr fun y hy hyR => le_of_not_gt fun hh => ?_
      exact hout hex y hyR ((mem_interior_iff_notMem_frontier
        ((hpos y hy).mpr hh.le)).mpr fun hfr => hh.ne' ((hread y hy).mp hfr))
  · rcases hRside with ⟨-, hin⟩ | ⟨-, hex⟩
    · exact Or.inr fun y hy hyR => (hneg y hy).mp (hin hyR)
    · refine Or.inl fun y hy hyR => le_of_not_gt fun hh => ?_
      exact hout hex y hyR ((mem_interior_iff_notMem_frontier
        ((hneg y hy).mpr hh.le)).mpr fun hfr => hh.ne ((hread y hy).mp hfr))

private theorem exists_signed_coordinate_chart
    [FiniteDimensional ℝ E] {U : Set E} {φ : E → ℝ × ℝ × ℝ} {ρ a b : ℝ}
    (hφ : IsPLHomeomorphOn φ U (Metric.ball 0 ρ))
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ∃ χ : E → ℝ × ℝ × ℝ, IsPLHomeomorphOn χ U (Metric.ball 0 ρ) ∧
      ∀ y, χ y = ((φ y).1, a * (φ y).2.1, b * (φ y).2.2) := by
  have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hbb : b * b = 1 := by rcases hb with rfl | rfl <;> norm_num
  let L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun z => (z.1, a * z.2.1, b * z.2.2)
      invFun := fun z => (z.1, a * z.2.1, b * z.2.2)
      map_add' := fun z w => Prod.ext rfl (Prod.ext (mul_add _ _ _) (mul_add _ _ _))
      map_smul' := fun s z => by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
            <;> ring
      left_inv := fun z => by simp only [← mul_assoc, haa, hbb, one_mul, Prod.eta]
      right_inv := fun z => by simp only [← mul_assoc, haa, hbb, one_mul, Prod.eta] }
  have hLn (z : ℝ × ℝ × ℝ) : ‖L z‖ = ‖z‖ := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [L, Prod.norm_def]
  have hLB : L '' Metric.ball 0 ρ = Metric.ball 0 ρ := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      simpa only [mem_ball_zero_iff, hLn] using hz
    · intro z hz
      exact ⟨L z, by simpa only [mem_ball_zero_iff, hLn] using hz, L.apply_symm_apply z⟩
  have hLφ : IsPLHomeomorphOn (L ∘ φ) U (Metric.ball 0 ρ) := by
    simpa only [hLB] using hφ.trans (isPLHomeomorphOn_linearEquiv L Metric.isOpen_ball)
  exact ⟨L ∘ φ, hLφ, fun _ => rfl⟩

theorem HasPLCrossingAt.exists_quadrant_chart_of_filling [FiniteDimensional ℝ E]
    {R X Y : Set E} {x : E}
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (frontier X)]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (frontier Y)]
    (hcross : HasPLCrossingAt (frontier X) (frontier Y) x)
    (hR : IsClosed R) (hreg : closure (interior R) = R)
    (hconn : IsPreconnected (interior R)) (hX : IsClosed X) (hY : IsClosed Y)
    (hcontactX : R ∩ frontier X ⊆ frontier R)
    (hcontactY : R ∩ frontier Y ⊆ frontier R)
    (hfront : frontier R ⊆ frontier X ∪ frontier Y)
    (hxR : x ∈ R) (hxX : x ∈ frontier X) (hxY : x ∈ frontier Y)
    (hXreg : x ∈ closure (interior X)) (hYreg : x ∈ closure (interior Y)) :
    ∃ (U : Set E) (φ : E → ℝ × ℝ × ℝ) (ρ : ℝ),
      IsOpen U ∧ x ∈ U ∧ 0 < ρ ∧ IsPLHomeomorphOn φ U (Metric.ball 0 ρ) ∧ φ x = 0 ∧
        ∀ y ∈ U, (y ∈ frontier X ↔ (φ y).2.1 = 0) ∧
          (y ∈ frontier Y ↔ (φ y).2.2 = 0) ∧
          (y ∈ R ↔ 0 ≤ (φ y).2.1 ∧ 0 ≤ (φ y).2.2) := by
  obtain ⟨U, φ, ρ, hU, hxU, hρ, hφ, hφx, hread⟩ :=
    hcross.symm.exists_full_plane_coordinate_chart hxY hxX
  have hRX := filling_side_of_frontier_plane hX hreg hconn hcontactX hU hxU hφ hφx
    (fun y hy => (hread y hy).2) hXreg
  let L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) :=
    (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.prodComm ℝ ℝ ℝ)
  have hLn (z : ℝ × ℝ × ℝ) : ‖L z‖ = ‖z‖ := by simp [L, Prod.norm_def, max_comm]
  have hLB : L '' Metric.ball 0 ρ = Metric.ball 0 ρ := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      simpa only [mem_ball_zero_iff, hLn] using hz
    · intro z hz
      exact ⟨L z, by simpa only [mem_ball_zero_iff, hLn] using hz, L.apply_symm_apply z⟩
  have hLφ : IsPLHomeomorphOn (L ∘ φ) U (Metric.ball 0 ρ) := by
    simpa only [hLB] using hφ.trans (isPLHomeomorphOn_linearEquiv L Metric.isOpen_ball)
  have hRY : (∀ y ∈ U, y ∈ R → 0 ≤ (φ y).2.2) ∨
      ∀ y ∈ U, y ∈ R → (φ y).2.2 ≤ 0 :=
    filling_side_of_frontier_plane hY hreg hconn hcontactY hU hxU hLφ
      (by simp only [Function.comp_apply, hφx, map_zero])
      (fun y hy => (hread y hy).1) hYreg
  obtain ⟨a, ha, hapos⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
      ∀ y ∈ U, y ∈ R → 0 ≤ a * (φ y).2.1 := by
    rcases hRX with hpos | hneg
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using hpos⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_mul, neg_nonneg] using hneg⟩
  obtain ⟨b, hb, hbpos⟩ : ∃ b : ℝ, (b = 1 ∨ b = -1) ∧
      ∀ y ∈ U, y ∈ R → 0 ≤ b * (φ y).2.2 := by
    rcases hRY with hpos | hneg
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using hpos⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_mul, neg_nonneg] using hneg⟩
  obtain ⟨χ, hχ, hχread⟩ := exists_signed_coordinate_chart hφ ha hb
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  have hb0 : b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have hχX (y : E) (hy : y ∈ U) : y ∈ frontier X ↔ (χ y).2.1 = 0 := by
    rw [hχread, mul_eq_zero, or_iff_right ha0]
    exact (hread y hy).2
  have hχY (y : E) (hy : y ∈ U) : y ∈ frontier Y ↔ (χ y).2.2 = 0 := by
    rw [hχread, mul_eq_zero, or_iff_right hb0]
    exact (hread y hy).1
  have hquad : ∀ y ∈ U, y ∈ R ↔ 0 ≤ (χ y).2.1 ∧ 0 ≤ (χ y).2.2 := by
    apply filling_eq_positive_quadrant hR hU hxU hχ (hreg.symm ▸ hxR)
    · intro y hy hyR
      rw [hχread]
      exact ⟨hapos y hy hyR, hbpos y hy hyR⟩
    · intro y hy hyfr
      exact (hfront hyfr).imp (hχX y hy).mp (hχY y hy).mp
    · intro y hy hyint
      exact ⟨fun hz => (hcontactX ⟨interior_subset hyint, (hχX y hy).mpr hz⟩).2 hyint,
        fun hz => (hcontactY ⟨interior_subset hyint, (hχY y hy).mpr hz⟩).2 hyint⟩
  refine ⟨U, χ, ρ, hU, hxU, hρ, hχ, ?_, fun y hy => ⟨hχX y hy, hχY y hy, hquad y hy⟩⟩
  simp [hχread, hφx]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingFillingQuadrant.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingCrossingSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem regular_closed_side_topology {E : Type*} [TopologicalSpace E] {X : Set E}
    (hX : IsClosed X) (hreg : closure (interior X) = X) (b : Bool) :
    IsClosed (if b then X else (interior X)ᶜ) ∧
      closure (interior (if b then X else (interior X)ᶜ)) =
        (if b then X else (interior X)ᶜ) ∧
      frontier (if b then X else (interior X)ᶜ) = frontier X := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨isOpen_interior.isClosed_compl, ?_, ?_⟩
    · rw [interior_compl, hreg, closure_compl]
    · rw [frontier_compl, frontier, interior_interior, hreg, frontier, hX.closure_eq]
  · exact ⟨hX, hreg, rfl⟩

theorem exists_closed_side_of_frontier_contact
    {E : Type*} [TopologicalSpace E] {R X : Set E} (hX : IsClosed X)
    (hregR : closure (interior R) = R) (hconnR : IsPreconnected (interior R))
    (hcontact : R ∩ frontier X ⊆ frontier R) :
    ∃ b : Bool, R ⊆ (if b then X else (interior X)ᶜ) := by
  rcases interior_subset_one_side_of_frontier_contact hX hregR hconnR hcontact with
    ⟨-, hin⟩ | ⟨-, hout⟩
  · exact ⟨true, hin⟩
  · refine ⟨false, ?_⟩
    simpa only [Bool.false_eq_true, ↓reduceIte, closure_compl] using hout

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingCrossingSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingTubeFillingRecognition.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private def section34StrictQuadrant (a b : Bool) : Set (ℝ × ℝ) :=
  (if a then Ioc (0 : ℝ) 1 else Ico (-1 : ℝ) 0) ×ˢ
    (if b then Ioc (0 : ℝ) 1 else Ico (-1 : ℝ) 0)

private theorem strict_quadrant_subset (a b : Bool) :
    section34StrictQuadrant a b ⊆ section34CrossingQuadrant a b := by
  cases a <;> cases b <;>
    rintro ⟨x, y⟩ ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem strict_quadrant_nonzero {a b : Bool} {p : ℝ × ℝ}
    (hp : p ∈ section34StrictQuadrant a b) : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  cases a <;> cases b <;> rcases hp with ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩ <;>
    constructor <;> intro h <;> simp_all only <;> linarith

private theorem mem_strict_quadrant_of_nonzero {a b : Bool} {p : ℝ × ℝ}
    (hp : p ∈ section34CrossingQuadrant a b) (hx : p.1 ≠ 0) (hy : p.2 ≠ 0) :
    p ∈ section34StrictQuadrant a b := by
  cases a <;> cases b
  · exact ⟨⟨hp.1.1, lt_of_le_of_ne hp.1.2 hx⟩, hp.2.1, lt_of_le_of_ne hp.2.2 hy⟩
  · exact ⟨⟨hp.1.1, lt_of_le_of_ne hp.1.2 hx⟩, lt_of_le_of_ne hp.2.1 hy.symm, hp.2.2⟩
  · exact ⟨⟨lt_of_le_of_ne hp.1.1 hx.symm, hp.1.2⟩, hp.2.1, lt_of_le_of_ne hp.2.2 hy⟩
  · exact ⟨⟨lt_of_le_of_ne hp.1.1 hx.symm, hp.1.2⟩,
      lt_of_le_of_ne hp.2.1 hy.symm, hp.2.2⟩

private theorem strict_quadrant_convex (a b : Bool) :
    Convex ℝ (section34StrictQuadrant a b) := by
  cases a <;> cases b
  · exact (convex_Ico _ _).prod (convex_Ico _ _)
  · exact (convex_Ico _ _).prod (convex_Ioc _ _)
  · exact (convex_Ioc _ _).prod (convex_Ico _ _)
  · exact (convex_Ioc _ _).prod (convex_Ioc _ _)

private theorem strict_quadrant_closure (a b : Bool) :
    closure (section34StrictQuadrant a b ×ˢ Icc (0 : ℝ) 1) =
      section34CrossingQuadrant a b ×ˢ Icc (0 : ℝ) 1 := by
  cases a <;> cases b <;>
    simp [section34StrictQuadrant, section34CrossingQuadrant, closure_prod_eq,
      closure_Ioc (by norm_num : (0 : ℝ) ≠ 1), closure_Ico (by norm_num : (-1 : ℝ) ≠ 0)]

theorem IsCylindricalDiagram.exists_filling_quadrant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C X Y R : Set E}
    (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ x ∈ spliceSquare, f (x, 0) = f (x, 1))
    (hfirst : f '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2) = C ∩ frontier X)
    (hsecond : f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3) = C ∩ frontier Y)
    (hpages : ∀ i : Fin 4, f '' section34MarkedRibbon i = C ∩
      ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y, frontier Y \ interior X] i)
    (hX : IsClosed X) (hY : IsClosed Y)
    (haxisC : f '' section34MarkedAxis ⊆ interior C)
    (haxisR : f '' section34MarkedAxis ⊆ R)
    (hR : IsClosed R) (hregR : closure (interior R) = R)
    (hconnR : IsPreconnected (interior R))
    (hcontactX : R ∩ frontier X ⊆ frontier R)
    (hcontactY : R ∩ frontier Y ⊆ frontier R)
    (hfrontR : frontier R ⊆ frontier X ∪ frontier Y) :
    ∃ a b : Bool, R ⊆ (if b then X else (interior X)ᶜ) ∧
      R ⊆ (if a then Y else (interior Y)ᶜ) ∧
      f '' (section34CrossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) = C ∩ R := by
  obtain ⟨b, hRX⟩ := exists_closed_side_of_frontier_contact hX hregR hconnR hcontactX
  obtain ⟨a, hRY⟩ := exists_closed_side_of_frontier_contact hY hregR hconnR hcontactY
  have hread := hf.crossing_neighborhood_sign_readings hends hfirst hsecond hpages hX hY
  have hzeroX (p) (hp : p ∈ spliceCylinder) (hx : f p ∈ frontier X) : p.1.2 = 0 :=
    le_antisymm (le_of_not_gt fun h => hx.2 ((hread p hp).1.mpr h))
      ((hread p hp).2.1.mp (hX.frontier_subset hx))
  have hzeroY (p) (hp : p ∈ spliceCylinder) (hy : f p ∈ frontier Y) : p.1.1 = 0 :=
    le_antisymm (le_of_not_gt fun h => hy.2 ((hread p hp).2.2.1.mpr h))
      ((hread p hp).2.2.2.mp (hY.frontier_subset hy))
  have hQsub : section34StrictQuadrant a b ×ˢ Icc (0 : ℝ) 1 ⊆ spliceCylinder :=
    prod_mono ((strict_quadrant_subset a b).trans
      (section34_crossing_quadrant_subset_square a b)) Subset.rfl
  have hdis : Disjoint (f '' (section34StrictQuadrant a b ×ˢ Icc (0 : ℝ) 1))
      (frontier R) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨p, hp, rfl⟩ hfr
    rcases hfrontR hfr with hx | hy
    · exact (strict_quadrant_nonzero hp.1).2 (hzeroX p (hQsub hp) hx)
    · exact (strict_quadrant_nonzero hp.1).1 (hzeroY p (hQsub hp) hy)
  have hmeet : (f '' (section34StrictQuadrant a b ×ˢ Icc (0 : ℝ) 1) ∩ R).Nonempty := by
    have hzero : ((0, 0), (0 : ℝ)) ∈ section34MarkedAxis := by
      norm_num [section34MarkedAxis]
    have hzaxis := mem_image_of_mem f hzero
    have hzR : f ((0, 0), 0) ∈ closure (interior R) := hregR.symm ▸ haxisR hzaxis
    obtain ⟨y, hyC, hyR⟩ := mem_closure_iff_nhds.mp hzR (interior C)
      (isOpen_interior.mem_nhds (haxisC hzaxis))
    have hyimage : y ∈ f '' (section34CrossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) := by
      rw [hf.crossing_neighborhood_quadrant_images hends hfirst hsecond hpages hX hY]
      exact ⟨⟨interior_subset hyC, hRX (interior_subset hyR)⟩, hRY (interior_subset hyR)⟩
    obtain ⟨p, hp, rfl⟩ := hyimage
    have hpC : p ∈ spliceCylinder :=
      ⟨section34_crossing_quadrant_subset_square a b hp.1, hp.2⟩
    have hx : p.1.1 ≠ 0 := by
      intro hz
      have hfY : f p ∈ frontier Y := ⟨subset_closure ((hread p hpC).2.2.2.mpr hz.ge),
        fun h => lt_irrefl (0 : ℝ) (hz ▸ (hread p hpC).2.2.1.mp h)⟩
      exact (hcontactY ⟨interior_subset hyR, hfY⟩).2 hyR
    have hy : p.1.2 ≠ 0 := by
      intro hz
      have hfX : f p ∈ frontier X := ⟨subset_closure ((hread p hpC).2.1.mpr hz.ge),
        fun h => lt_irrefl (0 : ℝ) (hz ▸ (hread p hpC).1.mp h)⟩
      exact (hcontactX ⟨interior_subset hyR, hfX⟩).2 hyR
    exact ⟨f p, ⟨p, ⟨mem_strict_quadrant_of_nonzero hp.1 hx hy, hp.2⟩, rfl⟩,
      interior_subset hyR⟩
  have hQR : f '' (section34StrictQuadrant a b ×ˢ Icc (0 : ℝ) 1) ⊆ R :=
    IsPreconnected.subset_of_disjoint_frontier
      (((strict_quadrant_convex a b).prod (convex_Icc _ _)).isPreconnected.image f
        (hf.isPiecewiseAffineOn.continuousOn.mono hQsub)) hmeet hdis
  have hmap : MapsTo f (section34CrossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) R := by
    have hcont : ContinuousOn f
        (closure (section34StrictQuadrant a b ×ˢ Icc (0 : ℝ) 1)) := by
      rw [strict_quadrant_closure]
      exact hf.isPiecewiseAffineOn.continuousOn.mono
        (prod_mono (section34_crossing_quadrant_subset_square a b) Subset.rfl)
    have hm : MapsTo f (section34StrictQuadrant a b ×ˢ Icc (0 : ℝ) 1) R :=
      fun p hp => hQR (mem_image_of_mem f hp)
    simpa only [strict_quadrant_closure, hR.closure_eq] using hm.closure_of_continuousOn hcont
  refine ⟨a, b, hRX, hRY, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨p, hp, rfl⟩
    exact ⟨hf.image_eq ▸ mem_image_of_mem f
      ⟨section34_crossing_quadrant_subset_square a b hp.1, hp.2⟩, hmap hp⟩
  · rintro y ⟨hyC, hyR⟩
    rw [hf.crossing_neighborhood_quadrant_images hends hfirst hsecond hpages hX hY]
    exact ⟨⟨hyC, hRX hyR⟩, hRY hyR⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingTubeFillingRecognition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34InteriorCrossingNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem inter_eq_on_subset {E : Type*} {C N A B : Set E}
    (hCN : C ⊆ N) (hN : N ∩ A = N ∩ B) : C ∩ A = C ∩ B := by
  have h := congrArg (fun S => C ∩ S) hN
  rwa [← inter_assoc, inter_eq_left.mpr hCN, ← inter_assoc, inter_eq_left.mpr hCN] at h

open Classical in
theorem exists_interior_crossing_circle_neighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K K₀ K₁ : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite K₀.faces] [Finite K₁.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hdim : Module.finrank ℝ E = 3)
    (hK₀ : IsCombinatorialManifoldWithBoundary 2 K₀)
    (hK₁ : IsCombinatorialManifoldWithBoundary 2 K₁)
    (hor₀ : IsOrientable 2 K₀) (hor₁ : IsOrientable 2 K₁)
    {X Y J U : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    (hregX : closure (interior X) = X) (hregY : closure (interior Y) = Y)
    (hfrontX : U ∩ K₀.space = U ∩ frontier X)
    (hfrontY : U ∩ K₁.space = U ∩ frontier Y)
    (hJ : IsPLSphere 1 J) (hJ₀ : J ⊆ K₀.space) (hJ₁ : J ⊆ K₁.space)
    (hBd₀ : Disjoint J (boundaryComplex 2 K₀).space)
    (hBd₁ : Disjoint J (boundaryComplex 2 K₁).space)
    (hJK : J ⊆ interior K.space) (hU : IsOpen U) (hJU : J ⊆ U)
    (htrace : (K₀.space ∩ K₁.space) ∩ U ⊆ J)
    (hcross : ∀ x ∈ J, HasPLCrossingAt K₀.space K₁.space x) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (f : (ℝ × ℝ) × ℝ → E),
      IsSubdivision R K ∧ R.faces.Finite ∧
      (PiecewiseLinear.restrict R J).space = J ∧
      let C := (derivedNeighborhood R (PiecewiseLinear.restrict R J)).space
      IsCylindricalDiagram f spliceSquare C ∧
      (∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) ∧
      f '' section34MarkedAxis = J ∧
      f '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2) = C ∩ frontier X ∧
      f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3) = C ∩ frontier Y ∧
      (∀ i, f '' section34MarkedRibbon i = C ∩
        ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y, frontier Y \ interior X] i) ∧
      C ⊆ U ∧ J ⊆ interior C := by
  obtain ⟨N, W₀, W₁, P, hN, hJN, hNU, -, -, -, -, -, -, -, hNW₀, hNW₁,
      -, -, -, -, -, hP₀, hP₂, hP₁, hP₃, -⟩ :=
    exists_interior_crossing_circle_side_pages K₀ K₁ hK₀ hK₁ hor₀ hor₁ hX hY
      hregX hregY hfrontX hfrontY hJ hJ₀ hJ₁ hBd₀ hBd₁ hU hJU htrace hcross
  have hball₀ : ∀ x ∈ J, ∀ O ∈ 𝓝 x,
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (K₀.space ∩ O) ∧ g c = x := by
    intro x hx O hO
    exact hK₀.exists_surface_ball_chart_of_notMem_boundaryComplex
      (hJ₀ hx) (fun hb => disjoint_left.mp hBd₀ hx hb) hO
  have hball₁ : ∀ x ∈ J, ∀ O ∈ 𝓝 x,
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (K₁.space ∩ O) ∧ g c = x := by
    intro x hx O hO
    exact hK₁.exists_surface_ball_chart_of_notMem_boundaryComplex
      (hJ₁ hx) (fun hb => disjoint_left.mp hBd₁ hx hb) hO
  obtain ⟨R, hRK, hRfin, hJR, ⟨chain⟩⟩ :=
    exists_interior_crossing_cell_chain K hK hdim hJ (subset_inter hJ₀ hJ₁) hJK
      hcross hball₀ hball₁ hN hJN (fun _ hx => htrace ⟨hx.1, hNU hx.2⟩)
  let := hRfin.to_subtype
  have hΓint : (PiecewiseLinear.restrict R J).space ⊆ interior R.space := by
    rw [hJR, hRK.space_eq]
    exact hJK
  have hNX := inter_eq_on_subset hNU hfrontX
  have hNY := inter_eq_on_subset hNU hfrontY
  obtain ⟨f, hf, hends, hpages, haxis, hfirst, hsecond, hCN, hJint⟩ :=
    chain.exists_untwisted_page_diagram (restrict_faces_subset R J) hΓint
      hNX hNY hNW₀ hNW₁ hP₀ hP₂ hP₁ hP₃
      (fun x hx => hcross x (hJR.subset hx))
      (fun x hx => hball₀ x (hJR.subset hx))
      (fun x hx => hball₁ x (hJR.subset hx)) hX hY hregX hregY
  let C := (derivedNeighborhood R (PiecewiseLinear.restrict R J)).space
  have hCW₀ : C ∩ W₀ = C ∩ frontier X :=
    (inter_eq_on_subset hCN hNW₀).symm.trans (inter_eq_on_subset hCN hNX)
  have hCW₁ : C ∩ W₁ = C ∩ frontier Y :=
    (inter_eq_on_subset hCN hNW₁).symm.trans (inter_eq_on_subset hCN hNY)
  refine ⟨R, f, hRK, hRfin, hJR, hf, hends, haxis.trans hJR,
    hfirst.trans (inter_eq_on_subset hCN hNX),
    hsecond.trans (inter_eq_on_subset hCN hNY), ?_, hCN.trans hNU, hJR.symm.subset.trans hJint⟩
  intro i
  rw [hpages i]
  change C ∩ P i = C ∩
    ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y, frontier Y \ interior X] i
  fin_cases i
  · change C ∩ P 0 = C ∩ (frontier X ∩ Y)
    rw [hP₀, ← inter_assoc, hCW₀, inter_assoc]
  · change C ∩ P 1 = C ∩ (frontier Y ∩ X)
    rw [hP₁, ← inter_assoc, hCW₁, inter_assoc]
  · change C ∩ P 2 = C ∩ (frontier X \ interior Y)
    rw [hP₂, ← inter_sdiff_assoc, hCW₀, inter_sdiff_assoc]
  · change C ∩ P 3 = C ∩ (frontier Y \ interior X)
    rw [hP₃, ← inter_sdiff_assoc, hCW₁, inter_sdiff_assoc]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34InteriorCrossingNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualCrossingSurfaces.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}


theorem section34_piercing_circle_annulus_neighborhood
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e) :
    G (ends e).2 '' Bb e ∈ 𝓝ˢ[G (ends e).2 '' CpBd (ends e).2] (Pg e i) ∧
      G (ends e).2 '' Bb e ⊆ interior (G (ends e).1 '' Cc (ends e).1) ∧
      Pg e i ⊆ G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 := by
  have hann := (section34_piercing_annuli hprep hpack e).2
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, hSnCc, -, hAa, hBb, -⟩ := hprep
  obtain ⟨-, -, -, hEq, -, -, -, -, hBB, -, hGcp, -, -, -, -, -, -, hPg, -⟩ := hpack
  have hBCp := (hBb e).1.trans (hCp (ends e).2).boundary_subset
  have hBends := union_subset (hBb e).2.first_subset (hBb e).2.second_subset
  have hJminus : Pg e i ⊆ G (ends e).2 '' Bb e \
      (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e) := by
    have ht := ((hPg e i hi).2).trans inter_subset_right
    rwa [((hGcp (ends e).2).injOn.mono hBCp).image_sdiff_subset hBends, image_union] at ht
  have hBS : G (ends e).2 '' Bb e ⊆ G (ends e).2 '' CpBd (ends e).2 :=
    image_mono (hBb e).1
  have hJS := (hJminus.trans sdiff_subset).trans hBS
  have hcell := (hCp (ends e).2).image (hGcp (ends e).2)
  have hpoint (x : M₂) (hx : x ∈ Pg e i) :
      G (ends e).2 '' Bb e ∈ 𝓝[G (ends e).2 '' CpBd (ends e).2] x :=
    hcell.annulus_mem_nhdsWithin_of_not_mem_ends hann hBS (hJminus hx).1 (hJminus hx).2
  have hnear : G (ends e).2 '' Bb e ∈
      𝓝ˢ[G (ends e).2 '' CpBd (ends e).2] (Pg e i) := by
    have hpre : (Subtype.val : (G (ends e).2 '' CpBd (ends e).2) → M₂) ⁻¹'
        (G (ends e).2 '' Bb e) ∈ 𝓝ˢ (Subtype.val ⁻¹' Pg e i) :=
      mem_nhdsSet_iff_forall.mpr fun x hx =>
        preimage_coe_mem_nhds_subtype.mpr (hpoint x hx)
    have ht := mem_nhdsSet_subtype_iff_nhdsSetWithin.mp hpre
    rwa [Subtype.image_preimage_coe, Subtype.image_preimage_coe,
      inter_eq_right.mpr hBS, inter_eq_right.mpr hJS] at ht
  have hSpCc : Sp e ⊆ G (ends e).1 '' Cc (ends e).1 := by
    rw [(hEq e).1]
    exact image_mono (hSnCc e _ (Or.inl rfl))
  refine ⟨hnear, (hBB e).1.trans (interior_mono hSpCc), ?_⟩
  intro x hx
  exact ⟨image_mono (sdiff_subset.trans ((hAa e).1 ▸ inter_subset_left))
    ((hPg e i hi).2 hx).1, hJS hx⟩

open Classical in
theorem exists_section34_actual_crossing_surfaces_in_model
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hu : IsPLHomeomorphInto 3 u P) (hmodel : u '' P = G (ends e).1 '' Cc (ends e).1) :
    let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
    ∃ (K₀ K₁ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (N : Set (EuclideanSpace ℝ (Fin 3))), ∃ hfin₀ : K₀.faces.Finite,
      ∃ hfin₁ : K₁.faces.Finite,
      let _ : Finite K₀.faces := hfin₀.to_subtype
      let _ : Finite K₁.faces := hfin₁.to_subtype
      IsCombinatorialManifold 2 K₀ ∧ IsCombinatorialManifoldWithBoundary 2 K₁ ∧
      IsOrientable 2 K₀ ∧ IsOrientable 2 K₁ ∧ K₀.space ⊆ P ∧ K₁.space ⊆ interior P ∧
      K₀.space = Function.invFunOn u P '' (G (ends e).1 '' CpBd (ends e).1) ∧
      u '' K₁.space ⊆ G (ends e).2 '' CpBd (ends e).2 ∩ G (ends e).2 '' Bb e ∧
      IsPLSphere 1 (Function.invFunOn u P '' Pg e i) ∧
      Function.invFunOn u P '' Pg e i ⊆ K₀.space ∩ K₁.space ∧
      Disjoint (Function.invFunOn u P '' Pg e i) (boundaryComplex 2 K₀).space ∧
      Disjoint (Function.invFunOn u P '' Pg e i) (boundaryComplex 2 K₁).space ∧
      IsOpen N ∧ Function.invFunOn u P '' Pg e i ⊆ N ∧ N ⊆ interior P ∧
      N ∩ K₀.space = N ∩ u ⁻¹' (G (ends e).1 '' CpBd (ends e).1) ∧
      N ∩ K₁.space = N ∩ u ⁻¹' (G (ends e).2 '' CpBd (ends e).2) ∧
      (K₀.space ∩ K₁.space) ∩ N ⊆ Function.invFunOn u P '' Pg e i := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨hnear, hBint, hJboth⟩ :=
    section34_piercing_circle_annulus_neighborhood hprep hpack e hi
  obtain ⟨-, -, hsub, -, hCp, -, -, -, -, -, -, -, -, -, hAa, hBb, -⟩ := hprep
  obtain ⟨hG, -, -, -, -, -, hbound, -, -, -, hGcp, -, -, -, -, -, htrace, hPg,
    hdisj, -⟩ := hpack
  have hmodel : G (ends e).1 '' Cc (ends e).1 = u '' P := hmodel.symm
  have hfirst := (hCp (ends e).1).image (hGcp (ends e).1)
  have hsecond := (hCp (ends e).2).image (hGcp (ends e).2)
  have hfirstP : G (ends e).1 '' Cp (ends e).1 ⊆ u '' P :=
    hmodel ▸ image_mono (hsub (ends e).1).2.1
  obtain ⟨K₀, hfin₀, -, hK₀, hor₀, hK₀space, hK₀P, hK₀image, hK₀bd⟩ :=
    hu.exists_spherical_surface_complex_in_model hfirst hfirstP
  let _ : Finite K₀.faces := hfin₀.to_subtype
  have hBP : G (ends e).2 '' Bb e ⊆ interior (u '' P) := hmodel ▸ hBint
  have hJP : Pg e i ⊆ interior (u '' P) :=
    fun _ hx => hBP (image_mono sdiff_subset ((hPg e i hi).2 hx).2)
  obtain ⟨K₁, N₁, hfin₁, hK₁, hor₁, hK₁P, hK₁image, hJ, hJK₁, hJbd₁,
    hN₁, hJN₁, hN₁P, hN₁trace⟩ :=
    hu.exists_annular_surface_complex_in_model hsecond (hPg e i hi).1
      (hJboth.trans inter_subset_right) hJP hnear hBP
  let _ : Finite K₁.faces := hfin₁.to_subtype
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hJK₀ : τ '' Pg e i ⊆ K₀.space :=
    hK₀space.symm ▸ image_mono (hJboth.trans inter_subset_left)
  let I := {j : Fin (cnt e) // j.val ≠ i}
  let Z : Set M₂ := ⋃ j : I, Pg e j.val.val
  have hZclosed : IsClosed Z := by
    apply isClosed_iUnion_of_finite
    intro j
    obtain ⟨T, -⟩ := (hPg e j.val.val j.val.isLt).1
    exact T.piece.isCompact.isClosed
  have hJZ : Pg e i ⊆ Zᶜ := by
    intro x hx hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    exact disjoint_left.mp (hdisj e i hi j.val.val j.val.isLt j.property.symm) hx hj
  let N := N₁ ∩ u ⁻¹' Zᶜ
  have hN : IsOpen N :=
    (hu.continuousOn.mono (hN₁P.trans interior_subset)).isOpen_inter_preimage
      hN₁ hZclosed.isOpen_compl
  have hJN : τ '' Pg e i ⊆ N := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hJN₁ ⟨x, hx, rfl⟩, ?_⟩
    change u (τ x) ∉ Z
    rw [hright (interior_subset (hJP hx))]
    exact hJZ hx
  have hNP : N ⊆ interior P := inter_subset_left.trans hN₁P
  have hNfirst : N ∩ K₀.space = N ∩ u ⁻¹' (G (ends e).1 '' CpBd (ends e).1) := by
    apply Subset.antisymm
    · rintro x ⟨hxN, hxK⟩
      exact ⟨hxN, hK₀image ▸ mem_image_of_mem u hxK⟩
    · rintro x ⟨hxN, hxB⟩
      refine ⟨hxN, ?_⟩
      rw [hK₀space]
      exact ⟨u x, hxB, hleft (interior_subset (hNP hxN))⟩
  have hNsecond : N ∩ K₁.space = N ∩ u ⁻¹' (G (ends e).2 '' CpBd (ends e).2) := by
    ext x
    constructor
    · rintro ⟨hxN, hxK⟩
      exact ⟨hxN, (hN₁trace.subset ⟨hxN.1, hxK⟩).2⟩
    · rintro ⟨hxN, hxB⟩
      exact ⟨hxN, (hN₁trace.symm.subset ⟨hxN.1, hxB⟩).2⟩
  refine ⟨K₀, K₁, N, hfin₀, hfin₁, hK₀, hK₁,
    hor₀, hor₁, hK₀P, hK₁P, hK₀space, hK₁image, hJ,
    subset_inter hJK₀ hJK₁, ?_, hJbd₁, hN, hJN, hNP, hNfirst, hNsecond, ?_⟩
  · rw [hK₀bd]
    simp
  · rintro x ⟨⟨hx₀, hx₁⟩, hxN⟩
    have hwhole := (hbound e ⟨(hNfirst.subset ⟨hxN, hx₀⟩).2,
      (hNsecond.subset ⟨hxN, hx₁⟩).2⟩).1
    have huxtrace : u x ∈ G (ends e).1 '' Aa e ∩ G (ends e).2 '' Bb e :=
      ⟨image_mono sdiff_subset hwhole.1, image_mono sdiff_subset hwhole.2⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp ((htrace e).2.subset huxtrace)
    have hji : j = i := by
      by_contra hne
      exact hxN.2 (mem_iUnion.mpr ⟨⟨⟨j, hj⟩, hne⟩, hxj⟩)
    exact ⟨u x, hji ▸ hxj, hleft (interior_subset (hNP hxN))⟩

open Classical in
theorem exists_section34_actual_crossing_surfaces
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e) :
    let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂)
      (K₀ K₁ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (N : Set (EuclideanSpace ℝ (Fin 3))), ∃ hfin₀ : K₀.faces.Finite,
      ∃ hfin₁ : K₁.faces.Finite,
      let _ : Finite K₀.faces := hfin₀.to_subtype
      let _ : Finite K₁.faces := hfin₁.to_subtype
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = G (ends e).1 '' Cc (ends e).1 ∧
      IsCombinatorialManifold 2 K₀ ∧ IsCombinatorialManifoldWithBoundary 2 K₁ ∧
      IsOrientable 2 K₀ ∧ IsOrientable 2 K₁ ∧ K₀.space ⊆ P ∧ K₁.space ⊆ interior P ∧
      K₀.space = Function.invFunOn u P '' (G (ends e).1 '' CpBd (ends e).1) ∧
      u '' K₁.space ⊆ G (ends e).2 '' CpBd (ends e).2 ∩ G (ends e).2 '' Bb e ∧
      IsPLSphere 1 (Function.invFunOn u P '' Pg e i) ∧
      Function.invFunOn u P '' Pg e i ⊆ K₀.space ∩ K₁.space ∧
      Disjoint (Function.invFunOn u P '' Pg e i) (boundaryComplex 2 K₀).space ∧
      Disjoint (Function.invFunOn u P '' Pg e i) (boundaryComplex 2 K₁).space ∧
      IsOpen N ∧ Function.invFunOn u P '' Pg e i ⊆ N ∧ N ⊆ interior P ∧
      N ∩ K₀.space = N ∩ u ⁻¹' (G (ends e).1 '' CpBd (ends e).1) ∧
      N ∩ K₁.space = N ∩ u ⁻¹' (G (ends e).2 '' CpBd (ends e).2) ∧
      (K₀.space ∩ K₁.space) ∩ N ⊆ Function.invFunOn u P '' Pg e i := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨-, hCc, -⟩ := id hprep
  obtain ⟨hG, -⟩ := id hpack
  obtain ⟨P, r, u, hr, hu, hmodel, -⟩ := (hCc (ends e).1).image (hG (ends e).1)
  obtain ⟨K₀, K₁, N, hfin₀, hfin₁, hK⟩ :=
    exists_section34_actual_crossing_surfaces_in_model hprep hpack e hi hu hmodel.symm
  exact ⟨P, u, K₀, K₁, N, hfin₀, hfin₁, ⟨r, hr⟩, hu, hmodel.symm, hK⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualCrossingSurfaces.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualCrossingNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

open Classical in
theorem exists_section34_actual_crossing_neighborhood_in_model
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (hmodel : u '' P = G (ends e).1 '' Cc (ends e).1)
    {O : Set M₂} (hO : IsOpen O) (hJO : Pg e i ⊆ O) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 3)))
      (f : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPolyhedron C ∧ C ⊆ interior P ∧ IsCylindricalDiagram f spliceSquare C ∧
      (∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) ∧
      u '' (f '' section34MarkedAxis) = Pg e i ∧
      u '' (f '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
        u '' C ∩ G (ends e).1 '' CpBd (ends e).1 ∧
      u '' (f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
        u '' C ∩ G (ends e).2 '' CpBd (ends e).2 ∧
      (∀ j : Fin 4, u '' (f '' section34MarkedRibbon j) = u '' C ∩
        ![G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2,
          G (ends e).2 '' CpBd (ends e).2 ∩ G (ends e).1 '' Cp (ends e).1,
          G (ends e).1 '' CpBd (ends e).1 \ interior (G (ends e).2 '' Cp (ends e).2),
          G (ends e).2 '' CpBd (ends e).2 \ interior (G (ends e).1 '' Cp (ends e).1)] j) ∧
      u '' C ⊆ O ∧ Pg e i ⊆ interior (u '' C) := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨K₀, K₁, N, hfin₀, hfin₁, hK₀, hK₁, hor₀, hor₁,
      -, -, -, -, hJ, hJK, hBd₀, hBd₁, hN, hJN, hNP, hNX, hNY, htrace⟩ :=
    exists_section34_actual_crossing_surfaces_in_model hprep hpack e hi hu hmodel
  let _ : Finite K₀.faces := hfin₀.to_subtype
  let _ : Finite K₁.faces := hfin₁.to_subtype
  let τ := Function.invFunOn u P
  let J := τ '' Pg e i
  let A := G (ends e).1 '' Cp (ends e).1
  let B := G (ends e).2 '' Cp (ends e).2
  let X := closure (interior (P ∩ u ⁻¹' A))
  let Y := closure (interior (P ∩ u ⁻¹' B))
  obtain ⟨-, -, -, -, hCp, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGp, -⟩ := id hpack
  have hcellA := (hCp (ends e).1).image (hGp (ends e).1)
  have hcellB := (hCp (ends e).2).image (hGp (ends e).2)
  have hregA : closure (interior A) = A := by
    rw [← hcellA.sdiff_boundary_eq_interior]
    exact hcellA.closure_sdiff_boundary
  have hregB : closure (interior B) = B := by
    rw [← hcellB.sdiff_boundary_eq_interior]
    exact hcellB.closure_sdiff_boundary
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hJP : Pg e i ⊆ u '' P := by
    obtain ⟨hnear, hBint, hJboth⟩ :=
      section34_piercing_circle_annulus_neighborhood hprep hpack e hi
    obtain ⟨W, -, hJW, hWB⟩ := mem_nhdsSetWithin.mp hnear
    intro y hy
    exact hmodel.symm ▸ interior_subset (hBint (hWB ⟨hJW hy, (hJboth hy).2⟩))
  have hJimage : u '' J = Pg e i := by
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      rw [hright (hJP hy)]
      exact hy
    · intro y hy
      exact ⟨τ y, ⟨y, hy, rfl⟩, hright (hJP hy)⟩
  let V := N ∩ u ⁻¹' O
  have hV : IsOpen V :=
    (hu.continuousOn.mono (hNP.trans interior_subset)).isOpen_inter_preimage hN hO
  have hJV : J ⊆ V := fun x hx => ⟨hJN hx, hJO (hJimage.subset ⟨x, hx, rfl⟩)⟩
  have hVP : V ⊆ interior P := inter_subset_left.trans hNP
  have hAX (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ interior P) :
      x ∈ frontier X ↔ u x ∈ G (ends e).1 '' CpBd (ends e).1 := by
    rw [hu.regularized_clipped_region_frontier hregA hx |>.1,
      ← hcellA.boundary_eq_frontier]
  have hBY (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ interior P) :
      x ∈ frontier Y ↔ u x ∈ G (ends e).2 '' CpBd (ends e).2 := by
    rw [hu.regularized_clipped_region_frontier hregB hx |>.1,
      ← hcellB.boundary_eq_frontier]
  have hVX : V ∩ K₀.space = V ∩ frontier X := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1, (hAX x (hVP hx.1)).mpr (hNX.subset ⟨hx.1.1, hx.2⟩).2⟩
    · exact fun hx => ⟨hx.1, (hNX.symm.subset
        ⟨hx.1.1, (hAX x (hVP hx.1)).mp hx.2⟩).2⟩
  have hVY : V ∩ K₁.space = V ∩ frontier Y := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1, (hBY x (hVP hx.1)).mpr (hNY.subset ⟨hx.1.1, hx.2⟩).2⟩
    · exact fun hx => ⟨hx.1, (hNY.symm.subset
        ⟨hx.1.1, (hBY x (hVP hx.1)).mp hx.2⟩).2⟩
  have hcross : ∀ x ∈ J, HasPLCrossingAt K₀.space K₁.space x := by
    intro x hx
    have hxN := hJN hx
    have hc := section34_hasPLCrossingAt_boundary_preimages hprep hpack e hu (hNP hxN)
      ⟨(hNX.subset ⟨hxN, (hJK hx).1⟩).2, (hNY.subset ⟨hxN, (hJK hx).2⟩).2⟩
    apply hc.congr
    · filter_upwards [hN.mem_nhds hxN] with y hy
      exact ⟨fun hm => (hNX.symm.subset ⟨hy, hm⟩).2,
        fun hm => (hNX.subset ⟨hy, hm⟩).2⟩
    · filter_upwards [hN.mem_nhds hxN] with y hy
      exact ⟨fun hm => (hNY.symm.subset ⟨hy, hm⟩).2,
        fun hm => (hNY.subset ⟨hy, hm⟩).2⟩
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 3 K.space := hKP.symm ▸ hP
  obtain ⟨R, f, -, hRfin, -, hf, hends, haxis, hfirst, hsecond, hpages, hCV, hJint⟩ :=
    exists_interior_crossing_circle_neighborhood K K₀ K₁
      hK.isCombinatorialManifoldWithBoundary (by simp)
      hK₀.isCombinatorialManifoldWithBoundary hK₁ hor₀ hor₁ isClosed_closure isClosed_closure
      closure_interior_idem closure_interior_idem hVX hVY hJ
      (hJK.trans inter_subset_left) (hJK.trans inter_subset_right) hBd₀ hBd₁
      (by rw [hKP]; exact hJN.trans hNP) hV hJV
      (fun _ hx => htrace ⟨hx.1, hx.2.1⟩) hcross
  let _ : Finite R.faces := hRfin.to_subtype
  let C := (derivedNeighborhood R (PiecewiseLinear.restrict R J)).space
  let _ : Finite (derivedNeighborhood R (PiecewiseLinear.restrict R J)).faces :=
    (derivedNeighborhood_faces_finite R (PiecewiseLinear.restrict R J)).to_subtype
  have hCP : C ⊆ interior P := hCV.trans hVP
  have himage (S : Set (EuclideanSpace ℝ (Fin 3))) (T : Set M₂)
      (hST : ∀ x ∈ C, x ∈ S ↔ u x ∈ T) : u '' (C ∩ S) = u '' C ∩ T := by
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hxC, hxS⟩, rfl⟩
      exact ⟨⟨x, hxC, rfl⟩, (hST x hxC).mp hxS⟩
    · rintro _ ⟨⟨x, hxC, rfl⟩, hxT⟩
      exact ⟨x, ⟨hxC, (hST x hxC).mpr hxT⟩, rfl⟩
  have hXA (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ C) : x ∈ X ↔ u x ∈ A :=
    (hu.regularized_clipped_region hP.isPolyhedron.isClosed hcellA.isCompact.isClosed hregA).2.2.2
      x (hCP hx)
  have hYB (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ C) : x ∈ Y ↔ u x ∈ B :=
    (hu.regularized_clipped_region hP.isPolyhedron.isClosed hcellB.isCompact.isClosed hregB).2.2.2
      x (hCP hx)
  refine ⟨C, f, isPolyhedron_space _, hCP, hf, hends,
    (congrArg (u '' ·) haxis).trans hJimage, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfirst]
    exact himage _ _ fun x hx => hAX x (hCP hx)
  · rw [hsecond]
    exact himage _ _ fun x hx => hBY x (hCP hx)
  · intro j
    rw [hpages j]
    apply himage
    intro x hx
    fin_cases j
    · exact (hAX x (hCP hx)).and (hYB x hx)
    · exact (hBY x (hCP hx)).and (hXA x hx)
    · exact (hAX x (hCP hx)).and
        (hu.regularized_clipped_region_frontier hregB (hCP hx)).2.not
    · exact (hBY x (hCP hx)).and
        (hu.regularized_clipped_region_frontier hregA (hCP hx)).2.not
  · rintro _ ⟨x, hx, rfl⟩
    exact (hCV hx).2
  · rw [← hJimage, ← hu.image_interior_of_isCompact_subset_interior
      (isPolyhedron_space _).isCompact hCP]
    exact image_mono hJint

open Classical in
theorem exists_section34_actual_crossing_neighborhood
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    {O : Set M₂} (hO : IsOpen O) (hJO : Pg e i ⊆ O) :
    ∃ (P C : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂)
      (f : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = G (ends e).1 '' Cc (ends e).1 ∧
      IsPolyhedron C ∧ C ⊆ interior P ∧ IsCylindricalDiagram f spliceSquare C ∧
      (∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) ∧
      u '' (f '' section34MarkedAxis) = Pg e i ∧
      u '' (f '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
        u '' C ∩ G (ends e).1 '' CpBd (ends e).1 ∧
      u '' (f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
        u '' C ∩ G (ends e).2 '' CpBd (ends e).2 ∧
      (∀ j : Fin 4, u '' (f '' section34MarkedRibbon j) = u '' C ∩
        ![G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2,
          G (ends e).2 '' CpBd (ends e).2 ∩ G (ends e).1 '' Cp (ends e).1,
          G (ends e).1 '' CpBd (ends e).1 \ interior (G (ends e).2 '' Cp (ends e).2),
          G (ends e).2 '' CpBd (ends e).2 \ interior (G (ends e).1 '' Cp (ends e).1)] j) ∧
      u '' C ⊆ O ∧ Pg e i ⊆ interior (u '' C) := by
  obtain ⟨-, hCc, -⟩ := id hprep
  obtain ⟨hG, -⟩ := id hpack
  obtain ⟨P, r, u, hr, hu, hmodel, -⟩ := (hCc (ends e).1).image (hG (ends e).1)
  obtain ⟨C, f, hC⟩ := exists_section34_actual_crossing_neighborhood_in_model
    hprep hpack e hi ⟨r, hr⟩ hu hmodel.symm hO hJO
  exact ⟨P, C, u, f, ⟨r, hr⟩, hu, hmodel.symm, hC⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualCrossingNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualFillingCrossingNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_filling_seam_neighborhood
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (hmodel : u '' P = G (ends e).1 '' Cc (ends e).1)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRP : R.space ⊆ P)
    (hRT : u '' R.space ⊆ Tp e) {D F : Set M₂}
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : G (ends e).1 '' CpBd (ends e).1 ∩ u '' R.space = F)
    (hcontactB : G (ends e).2 '' CpBd (ends e).2 ∩ u '' R.space = D)
    (hJDF : Pg e i ⊆ D ∩ F)
    {O : Set M₂} (hO : IsOpen O) (hJO : Pg e i ⊆ O) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 3)))
      (f : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Bool),
      IsPolyhedron C ∧ C ⊆ interior P ∧ IsCylindricalDiagram f spliceSquare C ∧
      (∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) ∧
      u '' (f '' section34MarkedAxis) = Pg e i ∧
      u '' (f '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
        u '' C ∩ G (ends e).1 '' CpBd (ends e).1 ∧
      u '' (f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
        u '' C ∩ G (ends e).2 '' CpBd (ends e).2 ∧
      (∀ j : Fin 4, u '' (f '' section34MarkedRibbon j) = u '' C ∩
        ![G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2,
          G (ends e).2 '' CpBd (ends e).2 ∩ G (ends e).1 '' Cp (ends e).1,
          G (ends e).1 '' CpBd (ends e).1 \ interior (G (ends e).2 '' Cp (ends e).2),
          G (ends e).2 '' CpBd (ends e).2 \ interior (G (ends e).1 '' Cp (ends e).1)] j) ∧
      u '' C ⊆ O ∧ Pg e i ⊆ interior (u '' C) ∧
      f '' (section34CrossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) = C ∩ R.space := by
  obtain ⟨C, f, hC, hCP, hf, hends, haxis, hfirst, hsecond, hpages, hCO, hJC⟩ :=
    exists_section34_actual_crossing_neighborhood_in_model hprep hpack e hi hP hu hmodel hO hJO
  obtain ⟨-, hX, hY, -, -, -, hclosedR, hregR, hconnR, -, -, hRX, hRY, hfrontR, hJR⟩ :=
    section34_actual_filling_regions hprep hpack e hu hmodel R hR hsolid hRP hRT
      hfront hcontactA hcontactB hJDF
  obtain ⟨-, -, -, -, hCp, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGp, -⟩ := id hpack
  have hcellA := (hCp (ends e).1).image (hGp (ends e).1)
  have hcellB := (hCp (ends e).2).image (hGp (ends e).2)
  have hregA : closure (interior (G (ends e).1 '' Cp (ends e).1)) =
      G (ends e).1 '' Cp (ends e).1 := by
    rw [← hcellA.sdiff_boundary_eq_interior]
    exact hcellA.closure_sdiff_boundary
  have hregB : closure (interior (G (ends e).2 '' Cp (ends e).2)) =
      G (ends e).2 '' Cp (ends e).2 := by
    rw [← hcellB.sdiff_boundary_eq_interior]
    exact hcellB.closure_sdiff_boundary
  have hfirst' := hfirst
  have hsecond' := hsecond
  have hpages' := hpages
  rw [hcellA.boundary_eq_frontier] at hfirst' hpages'
  rw [hcellB.boundary_eq_frontier] at hsecond' hpages'
  obtain ⟨hmfirst, hmsecond, hmpages⟩ := hu.crossing_traces_of_image hP.isPolyhedron.isClosed
    hCP hf hcellA.isCompact.isClosed hcellB.isCompact.isClosed hregA hregB
    hfirst' hsecond' hpages'
  have haxisC : f '' section34MarkedAxis ⊆ C :=
    (image_mono ((section34_marked_axis_subset_ribbon 0).trans
      (section34_marked_ribbon_subset_cylinder 0))).trans hf.image_eq.subset
  have haxisR : f '' section34MarkedAxis ⊆ R.space := by
    intro x hx
    have hux := haxis.subset (mem_image_of_mem u hx)
    have hxR := hJR (mem_image_of_mem (Function.invFunOn u P) hux)
    rwa [hu.injOn.leftInvOn_invFunOn (interior_subset (hCP (haxisC hx)))] at hxR
  have haxisInt : f '' section34MarkedAxis ⊆ interior C := by
    intro x hx
    have hux := hJC (haxis.subset (mem_image_of_mem u hx))
    rw [← hu.image_interior_of_isCompact_subset_interior hC.isCompact hCP] at hux
    obtain ⟨y, hy, heq⟩ := hux
    have hyx := hu.injOn (interior_subset (hCP (interior_subset hy)))
      (interior_subset (hCP (haxisC hx))) heq
    exact hyx ▸ hy
  obtain ⟨a, b, -, -, hquadrant⟩ := hf.exists_filling_quadrant hends hmfirst hmsecond hmpages
    hX hY haxisInt haxisR hclosedR hregR hconnR.isPreconnected hRX hRY hfrontR
  exact ⟨C, f, a, b, hC, hCP, hf, hends, haxis, hfirst, hsecond, hpages, hCO, hJC, hquadrant⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualFillingCrossingNeighborhood.lean ======
