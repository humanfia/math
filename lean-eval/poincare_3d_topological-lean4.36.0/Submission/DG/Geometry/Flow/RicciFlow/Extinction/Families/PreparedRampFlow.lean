-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProjectedFamilies.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductHeightContinuity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampPersistence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/PreparedRampFlow.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Ramps
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductFamilyExistence
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductLiftInvariants
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolutionReduction
import Mathlib.Algebra.Field.Periodic
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Projection
import Submission.DG.Topology.Compactness.TimeInterval
import Submission.DG.Analysis.Calculus.TimeJet.SpatialDerivatives
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.InitialRampBounds
import Submission.DG.Analysis.Calculus.TimeJet.Matching
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.InitialRampLength
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.RampCurvatureBound

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProjectedFamilies.lean ======
section


noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

section

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {P T : Type*} [TopologicalSpace P]
  [TopologicalSpace T] [PathConnectedSpace T]

theorem exists_contractible_regular_family_of_pathConnected
    (R : C(T × P, RegularLoop I Q)) (t₀ : T)
    (initial : RegularFamily (I := I) (Q := Q) P)
    (hinit : ∀ p, R (t₀, p) = (initial p).1) :
    ∃ projected : C(T, RegularFamily (I := I) (Q := Q) P),
      (∀ t p, (projected t p).1 = R (t, p)) ∧
      projected t₀ = initial ∧
      ∀ t, FreeHomotopyClass.mk (contractibleRegularLoopInclusion.comp (projected t)) =
        FreeHomotopyClass.mk (contractibleRegularLoopInclusion.comp initial) := by
  have hctr : ∀ t p, IsContractibleLoop (R (t, p)).toContinuousLoop := by
    intro t p
    have hj := (PathConnectedSpace.joined t₀ t).map
      (regularLoopInclusion.continuous.comp
        (R.continuous.comp (continuous_id.prodMk (continuous_const (y := p)))))
    have hhom := (DifferentialGeometry.Topology.homotopic_iff_joined _ _).mpr hj
    obtain ⟨q, hq⟩ := (initial p).2
    refine ⟨q, hhom.symm.trans ?_⟩
    change ContinuousMap.Homotopic (R (t₀, p)).toContinuousLoop (constantLoops q)
    rw [hinit]
    exact hq
  let lifted : C(T × P, ContractibleRegularLoop (I := I) (Q := Q)) :=
    ⟨fun q => ⟨R q, hctr q.1 q.2⟩, R.continuous.subtype_mk _⟩
  let projected : C(T, RegularFamily (I := I) (Q := Q) P) := lifted.curry
  have hat : projected t₀ = initial := by
    apply ContinuousMap.ext
    intro p
    exact Subtype.ext (hinit p)
  refine ⟨projected, fun _ _ => rfl, hat, fun t => ?_⟩
  apply (FreeHomotopyClass.mk_eq_mk_iff _ _).mpr
  let path : Path t t₀ := PathConnectedSpace.somePath t t₀
  have hh : ContinuousMap.Homotopic (projected t) initial := by
    refine ⟨⟨⟨fun q => lifted (path q.1, q.2),
      lifted.continuous.comp ((path.continuous.comp continuous_fst).prodMk continuous_snd)⟩,
      ?_, ?_⟩⟩
    · intro p
      simp only [path.source]
      rfl
    · intro p
      simp only [path.target]
      exact Subtype.ext (hinit p)
  exact (ContinuousMap.Homotopic.refl contractibleRegularLoopInclusion).comp hh

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

end

section

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem continuous_embedded_spatial_jets_of_smoothCylinder
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {a b : ℝ} (hab : a < b) {P : Type*} [TopologicalSpace P]
    {c : P → CurveMap M}
    (hc : @Continuous P (CurveMap M) inferInstance (smoothCylinderTopology e (Icc a b)) c)
    (hs : ∀ p, (c p).SmoothOn (I := I) (Icc a b)) (m : ℕ) :
    Continuous (fun q : (P × Icc a b) × ℝ =>
      iteratedDeriv m (fun x => e.map ((c q.1.1).lift x q.1.2.1)) q.2) := by
  let J : P × Icc a b → C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin N)) := fun q =>
    ⟨fun x => iteratedDeriv m (fun y => e.map ((c q.1).lift y q.2.1)) x,
      (((e.smooth.comp (contMDiffOn_univ.mp
        ((c q.1).space_slice_contMDiffOn (Icc a b) (hs q.1)
          q.2.1 q.2.2))).contDiff.continuous_iteratedDeriv
            m (by exact_mod_cast le_top)).comp continuous_subtype_val)⟩
  have hJ : Continuous J := by
    refine continuous_iff_continuousAt.mpr fun q => Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨O, hO, hclose⟩ := exists_nhds_slice_jet_close e hab hc hs m q hε
    filter_upwards [hO] with q' hq'
    apply (ContinuousMap.dist_lt_iff hε).mpr
    intro x
    exact (show dist (J q' x) (J q x) < ε from by
      rw [dist_eq_norm]
      exact hclose q' hq' x.1 x.2)
  have hlocal : Continuous (fun q : (P × Icc a b) × Icc (0 : ℝ) 1 => J q.1 q.2) :=
    continuous_eval.comp ((hJ.comp continuous_fst).prodMk continuous_snd)
  apply DifferentialGeometry.Topology.continuous_of_continuousOn_Icc_of_add_one
  · rw [continuousOn_iff_continuous_domRestrict]
    let ι : (univ ×ˢ Icc (0 : ℝ) 1 : Set ((P × Icc a b) × ℝ)) →
        (P × Icc a b) × Icc (0 : ℝ) 1 := fun q =>
      (q.1.1, ⟨q.1.2, q.2.2⟩)
    have hι : Continuous ι :=
      continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
    exact hlocal.comp hι
  · intro q x
    exact DifferentialGeometry.Topology.periodic_iteratedDeriv
      (f := fun y => e.map ((c q.1).lift y q.2.1))
      (fun y => congrArg e.map ((c q.1).lift_add_period q.2.1 y)) m x

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

section

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def regularSlice (c : CurveMap M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (t : J) : Width.RegularLoop I M where
  toContinuousLoop := ⟨fun z => c z t, by
    exact (isQuotientMap_quotient_mk' (s := QuotientAddGroup.leftRel
      (AddSubgroup.zmultiples (1 : ℝ)))).continuous_iff.mpr
        (c.smooth_slice hc t.2).continuous⟩
  contMDiff_lift := (c.smooth_slice hc t.2).of_le (by simp)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [Nonempty M]

theorem exists_regular_family_of_smoothCylinder
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {a b : ℝ} (hab : a < b) {P : Type*} [TopologicalSpace P]
    (c : P → CurveMap M)
    (hc : @Continuous P (CurveMap M) inferInstance (smoothCylinderTopology e (Icc a b)) c)
    (hs : ∀ p, (c p).SmoothOn (I := I) (Icc a b)) :
    ∃ F : C(P × Icc a b, Width.RegularLoop I M),
      (∀ p t z, F (p, t) z = c p z t) ∧
      (∀ p t, ContMDiff 𝓘(ℝ, ℝ) I ∞ (Width.loopLift (F (p, t)).toContinuousLoop)) ∧
      ∀ m : ℕ, Continuous (fun q : (P × Icc a b) × ℝ =>
        iteratedDeriv m (e.map ∘ Width.loopLift (F q.1).toContinuousLoop) q.2) := by
  let F : P × Icc a b → Width.RegularLoop I M := fun q => regularSlice (c q.1) (hs q.1) q.2
  have hF : Continuous F := by
    apply (Width.continuous_regularLoop_iff e F).mpr
    constructor
    · have hj : Continuous (fun q : (P × Icc a b) × ℝ =>
          e.map ((c q.1.1).lift q.2 q.1.2.1)) := by
        simpa only [iteratedDeriv_zero] using
          continuous_embedded_spatial_jets_of_smoothCylinder e hab hc hs 0
      have hq := (_root_.IsOpenQuotientMap.id (X := P × Icc a b)).prodMap
        (QuotientAddGroup.isOpenQuotientMap_mk
          (N := AddSubgroup.zmultiples (1 : ℝ)))
      exact hq.isQuotientMap.continuous_iff.mpr hj
    · simpa only [iteratedDeriv_one, F, regularSlice, CurveMap.lift, ContinuousMap.coe_mk] using
        continuous_embedded_spatial_jets_of_smoothCylinder e hab hc hs 1
  refine ⟨⟨F, hF⟩, fun _ _ _ => rfl, ?_, ?_⟩
  · intro p t
    exact (c p).smooth_slice (hs p) t.2
  · intro m
    exact continuous_embedded_spatial_jets_of_smoothCylinder e hab hc hs m

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

section

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem contDiffOn_productEmbeddedCoordinates
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {c : ProductCurve M} {J : Set ℝ} (hc : c.SmoothOn (I := I) J) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => productEmbeddedCoordinates e c q.1 q.2)
      (univ ×ˢ J) := by
  have hcir : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ =>
      Complex.exp ((2 * Real.pi * c.y q.1 q.2 : ℝ) * Complex.I)) (univ ×ˢ J) := by
    have hy : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ =>
        (2 * Real.pi * c.y q.1 q.2 : ℝ) * Complex.I) (univ ×ˢ J) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((contDiffOn_const (c := 2 * Real.pi)).mul hc.2)).mul contDiffOn_const
    exact Complex.contDiff_exp.comp_contDiffOn hy
  have hpair := (contDiffOn_liftMap e hc.1).prodMk hcir
  apply hpair.congr
  intro q _
  apply Prod.ext
  · rfl
  · dsimp only [productEmbeddedCoordinates]
    rw [← c.lift_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      Circle.coe_exp]
    simp

private theorem projection_jet_norm_sub_le
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {c d : ProductCurve M}
    (hc : c.SmoothOn (I := I) J) (hd : d.SmoothOn (I := I) J)
    (m : ℕ) (q : ℝ × ℝ) (hq : q ∈ univ ×ˢ J) :
    ‖iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => e.map (c.projection.lift q.1 q.2))
        (univ ×ˢ J) q -
      iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => e.map (d.projection.lift q.1 q.2))
        (univ ×ˢ J) q‖ ≤
    ‖iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => productEmbeddedCoordinates e c q.1 q.2)
        (univ ×ˢ J) q -
      iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => productEmbeddedCoordinates e d q.1 q.2)
        (univ ×ˢ J) q‖ := by
  let π := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) ℂ
  have heq (u : ProductCurve M) (hu : u.SmoothOn (I := I) J) :
      iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => e.map (u.projection.lift q.1 q.2))
        (univ ×ˢ J) q =
      π.compContinuousMultilinearMap
        (iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => productEmbeddedCoordinates e u q.1 q.2)
          (univ ×ˢ J) q) :=
    π.iteratedFDerivWithin_comp_left (contDiffOn_productEmbeddedCoordinates e hu q hq)
      (uniqueDiffOn_univ.prod hJ) hq (by exact_mod_cast le_top)
  rw [heq c hc, heq d hd]
  have hsub (L₁ L₂ : (ℝ × ℝ) [×m]→L[ℝ] (EuclideanSpace ℝ (Fin N) × ℂ)) :
      π.compContinuousMultilinearMap L₁ - π.compContinuousMultilinearMap L₂ =
        π.compContinuousMultilinearMap (L₁ - L₂) := by
    ext v
    simp
  rw [hsub]
  exact (π.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _)).trans_eq
      (one_mul _))

theorem continuous_projection_of_smoothProductCylinder
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {P : Type*} [TopologicalSpace P]
    {c : P → ProductCurve M}
    (hc : @Continuous P (ProductCurve M) inferInstance (smoothProductCylinderTopology e J) c)
    (hs : ∀ p, (c p).SmoothOn (I := I) J) :
    @Continuous P (CurveMap M) inferInstance (smoothCylinderTopology e J)
      (fun p => (c p).projection) := by
  let : TopologicalSpace (ProductCurve M) := smoothProductCylinderTopology e J
  let : TopologicalSpace (CurveMap M) := smoothCylinderTopology e J
  apply continuous_iff_continuousAt.mpr
  intro p
  have hcat := hc.continuousAt (x := p)
  simp only [ContinuousAt,
    TopologicalSpace.tendsto_nhds_generateFrom_iff] at hcat
  simp only [ContinuousAt,
    TopologicalSpace.tendsto_nhds_generateFrom_iff]
  rintro s ⟨d, m, ε, hε, rfl⟩ ⟨ρ₀, hρ₀, hb₀⟩
  have hgap : 0 < ε - ρ₀ := sub_pos.mpr hρ₀
  have hW := hcat _ ⟨c p, m, ε - ρ₀, hgap, rfl⟩
    ⟨0, hgap, fun q _ => by simp⟩
  filter_upwards [hW] with p' hp'
  obtain ⟨ρ, hρ, hb⟩ := hp'
  refine ⟨ρ + ρ₀, by linarith, fun q hq => ?_⟩
  have hproj := projection_jet_norm_sub_le e hJ (hs p') (hs p) m q
    ⟨mem_univ _, hq.2⟩
  have htriangle := norm_add_le
    (iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => e.map ((c p').projection.lift q.1 q.2))
        (univ ×ˢ J) q -
      iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => e.map ((c p).projection.lift q.1 q.2))
        (univ ×ˢ J) q)
    (iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => e.map ((c p).projection.lift q.1 q.2))
        (univ ×ˢ J) q -
      iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => e.map (d.lift q.1 q.2))
        (univ ×ˢ J) q)
  rw [sub_add_sub_cancel] at htriangle
  exact htriangle.trans (add_le_add (hproj.trans (hb q hq)) (hb₀ q hq))

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

section

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [Nonempty M]

theorem exists_projected_regular_family
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {a b : ℝ} (hab : a < b) {P : Type*} [TopologicalSpace P]
    (c : P → ProductCurve M)
    (hc : @Continuous P (ProductCurve M) inferInstance
      (smoothProductCylinderTopology e (Icc a b)) c)
    (hs : ∀ p, (c p).SmoothOn (I := I) (Icc a b))
    (initial : Width.RegularFamily (I := I) (Q := M) P)
    (hinit : ∀ p z, (c p).projection z a = (initial p).1 z) :
    ∃ projected : C(Icc a b, Width.RegularFamily (I := I) (Q := M) P),
      (∀ t p z, (projected t p).1 z = (c p).projection z t) ∧
      projected ⟨a, le_rfl, hab.le⟩ = initial ∧
      (∀ t, Width.HasContinuousSmoothLoopJets e (projected t)) ∧
      ∀ t, FreeHomotopyClass.mk (Width.contractibleRegularLoopInclusion.comp (projected t)) =
        FreeHomotopyClass.mk (Width.contractibleRegularLoopInclusion.comp initial) := by
  have hproj := continuous_projection_of_smoothProductCylinder e (uniqueDiffOn_Icc hab) hc hs
  obtain ⟨F, hF, hsF, hjF⟩ := exists_regular_family_of_smoothCylinder e hab
    (fun p => (c p).projection) hproj (fun p => (hs p).1)
  let R : C(Icc a b × P, Width.RegularLoop I M) :=
    ⟨fun q => F (q.2, q.1), F.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let _ : PathConnectedSpace (Icc a b) :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc a b).isPathConnected
      ⟨a, le_rfl, hab.le⟩)
  have hat : ∀ p, R (⟨a, le_rfl, hab.le⟩, p) = (initial p).1 := by
    intro p
    apply Width.RegularLoop.toContinuousLoop_injective
    apply ContinuousMap.ext
    intro z
    exact (hF p ⟨a, le_rfl, hab.le⟩ z).trans (hinit p z)
  obtain ⟨projected, hp, hp₀, hclass⟩ :=
    Width.exists_contractible_regular_family_of_pathConnected R ⟨a, le_rfl, hab.le⟩ initial hat
  refine ⟨projected, ?_, hp₀, ?_, hclass⟩
  · intro t p z
    rw [hp]
    exact hF p t z
  · intro t
    constructor
    · intro p
      rw [hp]
      exact hsF p t
    · intro m
      have h := (hjF m).comp
        ((continuous_fst.prodMk (continuous_const (y := t))).prodMk continuous_snd)
      exact h.congr fun q => by rw [hp]; rfl

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProjectedFamilies.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductHeightContinuity.lean ======
section


noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuous_deriv_y_of_smoothProductCylinder
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {a b : ℝ} (hab : a < b) {P : Type*} [TopologicalSpace P]
    (c : P → ProductCurve M)
    (hc : @Continuous P (ProductCurve M) inferInstance
      (smoothProductCylinderTopology e (Icc a b)) c)
    (hs : ∀ p, (c p).SmoothOn (I := I) (Icc a b)) :
    Continuous (fun q : (P × Icc a b) × ℝ =>
      deriv (fun x => (c q.1.1).y x q.1.2) q.2) := by
  let A : QuotientProductAtlas I M := quotientProductAtlas (I := I) (M := M)
  let := A.charts
  let := A.smoothManifold
  let eP := A.smoothLoopEmbedding e
  let L : (EuclideanSpace ℝ (Fin N) × ℂ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (N + 2)) :=
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N))).prodCongr
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv).trans
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := N) (m := 2)).symm
  let π : EuclideanSpace ℝ (Fin (N + 2)) →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) ℂ).comp
      L.symm.toContinuousLinearMap
  have hcoord (p : P) (t x : ℝ) :
      π (eP.map ((c p).map.lift x t)) =
        Complex.exp ((2 * Real.pi * (c p).y x t : ℝ) * Complex.I) := by
    have heq : eP.map ((c p).map.lift x t) =
        L (productEmbeddedCoordinates e (c p) x t) := rfl
    change (L.symm (eP.map ((c p).map.lift x t))).2 = _
    rw [heq, L.symm_apply_apply]
    change ((AddCircle.homeomorphCircle _) ((c p).map (x : Surgery.Topology.Circle) t).2 : ℂ) = _
    rw [← (c p).lift_eq, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk, Circle.coe_exp]
    simp
  have hmap := continuous_map_of_continuous_productCurve A e
    (uniqueDiffOn_Icc hab) c hc
  have hmap_smooth (p : P) := (c p).smoothOn_map A (hs p)
  have hF : Continuous (fun q : (P × Icc a b) × ℝ =>
      eP.map ((c q.1.1).map.lift q.2 q.1.2)) := by
    simpa only [iteratedDeriv_zero] using
      continuous_embedded_spatial_jets_of_smoothCylinder eP hab hmap hmap_smooth 0
  have hDF : Continuous (fun q : (P × Icc a b) × ℝ =>
      deriv (fun x => eP.map ((c q.1.1).map.lift x q.1.2)) q.2) := by
    simpa only [iteratedDeriv_one] using
      continuous_embedded_spatial_jets_of_smoothCylinder eP hab hmap hmap_smooth 1
  have hderiv (p : P) (t : Icc a b) (x : ℝ) :
      deriv (fun z => Complex.exp ((2 * Real.pi * (c p).y z t : ℝ) * Complex.I)) x =
        π (deriv (fun z => eP.map ((c p).map.lift z t)) x) := by
    have hdiff : DifferentiableAt ℝ (fun z => eP.map ((c p).map.lift z t)) x :=
      (eP.smooth.comp ((c p).map.smooth_slice (hmap_smooth p) t.2)).contDiff
        |>.differentiable (by simp) x
    have hd := (π.hasFDerivAt).comp_hasDerivAt x hdiff.hasDerivAt
    have hfun : (π ∘ (fun z => eP.map ((c p).map.lift z t))) =
        fun z => Complex.exp ((2 * Real.pi * (c p).y z t : ℝ) * Complex.I) :=
      funext (hcoord p t)
    rw [hfun] at hd
    exact hd.deriv
  have hne (q : (P × Icc a b) × ℝ) :
      π (eP.map ((c q.1.1).map.lift q.2 q.1.2)) ≠ 0 := by
    rw [hcoord]
    exact Complex.exp_ne_zero _
  have hquot : Continuous (fun q : (P × Icc a b) × ℝ =>
      (π (deriv (fun x => eP.map ((c q.1.1).map.lift x q.1.2)) q.2) /
        π (eP.map ((c q.1.1).map.lift q.2 q.1.2)) ).im) := by
    exact (Complex.continuous_im.comp ((π.continuous.comp hDF).div (π.continuous.comp hF) hne))
  have hcont := hquot.div_const (2 * Real.pi)
  refine hcont.congr ?_
  intro q
  have hy : DifferentiableAt ℝ (fun z => (c q.1.1).y z q.1.2) q.2 := by
    have hslice : ContDiff ℝ ∞ (fun z => (c q.1.1).y z q.1.2) :=
      contDiffOn_univ.mp ((hs q.1.1).2.comp
        (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun z _ => ⟨mem_univ z, q.1.2.2⟩))
    exact hslice.differentiable (by simp) q.2
  rw [DifferentialGeometry.Analysis.deriv_eq_im_div_circleExp hy, hderiv, ← hcoord]


theorem continuousOn_deriv_y_of_smoothProductCylinder
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {a b : ℝ} (hab : a < b) {P : Type*} [TopologicalSpace P]
    (c : P → ProductCurve M)
    (hc : @Continuous P (ProductCurve M) inferInstance
      (smoothProductCylinderTopology e (Icc a b)) c)
    (hs : ∀ p, (c p).SmoothOn (I := I) (Icc a b)) :
    ContinuousOn (fun q : (P × ℝ) × ℝ =>
      deriv (fun x => (c q.1.1).y x q.2) q.1.2)
      ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc a b) := by
  have h := continuous_deriv_y_of_smoothProductCylinder e hab c hc hs
  rw [continuousOn_iff_continuous_domRestrict]
  let reindex : ↥((univ ×ˢ Icc (0 : ℝ) 1 : Set (P × ℝ)) ×ˢ Icc a b) →
      (P × Icc a b) × ℝ := fun q => ((q.1.1.1, ⟨q.1.2, q.2.2⟩), q.1.1.2)
  have hindex : Continuous reindex :=
    (continuous_subtype_val.fst.fst.prodMk
      (continuous_subtype_val.snd.subtype_mk _)).prodMk continuous_subtype_val.fst.snd
  exact h.comp hindex

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductHeightContinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampPersistence.lean ======
section


noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_forall_isRampOn_Icc_of_continuousOn_deriv
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (c : P → ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    {lambda a T : ℝ} (hlambda : 0 < lambda) (haT : a < T)
    (hramp : ∀ p, (c p).IsRampOn g lambda {a})
    (hdy : ContinuousOn
      (fun q : (P × ℝ) × ℝ => deriv (fun z => (c q.1.1).y z q.2) q.1.2)
      ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc a T)) :
    ∃ δ > 0, δ ≤ T - a ∧ ∀ p, (c p).IsRampOn g lambda (Icc a (a + δ)) := by
  have hpos : ∀ p x, 0 < deriv (fun z => (c p).y z a) x := by
    intro p x
    have hangle := (hramp p).2 x a (mem_singleton a)
    rw [(c p).angle_eq g lambda] at hangle
    have hsp := (c p).speed_pos_of_immersedOn g lambda hlambda
      (hramp p).1 x a (mem_singleton a)
    exact (mul_pos_iff_of_pos_left (mul_pos hlambda (inv_pos.mpr hsp))).mp hangle
  have hK : IsCompact ((univ : Set P) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨δ, hδ, hδT, hpositive⟩ :=
    hK.exists_Icc_mapsTo_of_continuousOn haT (isOpen_Ioi (a := (0 : ℝ))) hdy
      (fun q _ => hpos q.1 q.2)
  have hpositive_all : ∀ p x t, t ∈ Icc a (a + δ) →
      0 < deriv (fun z => (c p).y z t) x := by
    intro p x t ht
    have hper : Function.Periodic (deriv (fun z => (c p).y z t)) 1 :=
      (c p).deriv_y_add_period t
    obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ioc (by norm_num : (0 : ℝ) < 1) x 0
    rw [hxy]
    exact hpositive (p, y) ⟨mem_univ p, hy.1.le, by simpa using hy.2⟩ t ht
  have himm : ∀ p, (c p).ImmersedOn (I := I) (Icc a (a + δ)) := by
    intro p x t ht hzero
    have hdyzero : deriv (fun z => (c p).y z t) x = 0 := congrArg Prod.snd hzero
    exact (hpositive_all p x t ht).ne' hdyzero
  refine ⟨δ, hδ, hδT, fun p => ⟨himm p, ?_⟩⟩
  intro x t ht
  rw [(c p).angle_eq g lambda]
  exact mul_pos (mul_pos hlambda
    (inv_pos.mpr ((c p).speed_pos_of_immersedOn g lambda hlambda (himm p) x t ht)))
    (hpositive_all p x t ht)

theorem exists_isRampOn_Icc_of_smoothOn
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    {lambda a T : ℝ} (hlambda : 0 < lambda) (haT : a < T)
    (hc : c.SmoothOn (I := I) (Icc a T)) (hramp : c.IsRampOn g lambda {a}) :
    ∃ δ > 0, a + δ ≤ T ∧ c.IsRampOn g lambda (Icc a (a + δ)) := by
  have hdy : ContinuousOn (fun q : ℝ × ℝ => deriv (fun z => c.y z q.2) q.1)
      (univ ×ˢ Icc a T) :=
    (DifferentialGeometry.Analysis.contDiffOn_deriv_fst isOpen_univ
      (uniqueDiffOn_Icc haT) hc.2).continuousOn
  have hfamily : ContinuousOn
      (fun q : (Unit × ℝ) × ℝ => deriv (fun z => c.y z q.2) q.1.2)
      ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc a T) :=
    hdy.comp (f := fun q : (Unit × ℝ) × ℝ => (q.1.2, q.2)) ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun q hq => ⟨mem_univ q.1.2, hq.2⟩)
  obtain ⟨δ, hδ, hδT, hpositive⟩ := exists_forall_isRampOn_Icc_of_continuousOn_deriv
    (fun _ : Unit => c) g hlambda haT (fun _ => hramp) hfamily
  exact ⟨δ, hδ, by linarith, hpositive ()⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampPersistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/PreparedRampFlow.lean ======
section


section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  {P : Type*} [TopologicalSpace P]

private theorem continuous_initial_product_jets
    {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (γ : P → Surgery.Topology.Circle → Q)
    (hs : ∀ p, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x : ℝ => γ p x))
    (hj : ∀ m : ℕ, Continuous (fun q : P × ℝ =>
      iteratedDeriv m (fun x : ℝ => e.map (γ q.1 x)) q.2)) (a : ℝ) (m : ℕ) :
    Continuous (fun q : P × ℝ =>
      iteratedDeriv m (fun x => productEmbeddedCoordinates e (initialRamp (γ q.1)) x a) q.2) := by
  let cir : ℝ → ℂ := fun x => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
  have hcir : ContDiff ℝ ∞ cir :=
    Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  have heq (p : P) : (fun x => productEmbeddedCoordinates e (initialRamp (γ p)) x a) =
      fun x : ℝ => (e.map (γ p x), cir x) := by
    funext x
    apply Prod.ext
    · rfl
    · simp only [productEmbeddedCoordinates, initialRamp, AddCircle.homeomorphCircle_apply,
        AddCircle.toCircle_apply_mk, Circle.coe_exp, cir]
      congr 1
      push_cast
      ring
  have hjet (p : P) (x : ℝ) :
      iteratedDeriv m (fun x => productEmbeddedCoordinates e (initialRamp (γ p)) x a) x =
        (iteratedDeriv m (fun x : ℝ => e.map (γ p x)) x,
          iteratedDeriv m cir x) := by
    rw [heq]
    have hf := (e.smooth.comp (hs p)).contDiff
    simpa only [iteratedDerivWithin_univ, Function.comp_def] using
      DifferentialGeometry.Analysis.iteratedDerivWithin_prodMk
        (hf.of_le (by exact_mod_cast le_top)).contDiffAt.contDiffWithinAt
        (hcir.of_le (by exact_mod_cast le_top)).contDiffAt.contDiffWithinAt
        uniqueDiffOn_univ (mem_univ x) (n := m)
  exact ((hj m).prodMk
    ((hcir.continuous_iteratedDeriv m (by exact_mod_cast le_top)).comp continuous_snd)).congr
      (fun q => (hjet q.1 q.2).symm)

theorem continuous_initialRamp
    {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (γ : P → Surgery.Topology.Circle → Q)
    (hs : ∀ p, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x : ℝ => γ p x))
    (hj : ∀ m : ℕ, Continuous (fun q : P × ℝ =>
      iteratedDeriv m (fun x : ℝ => e.map (γ q.1 x)) q.2)) (a : ℝ) :
    @Continuous P (ProductCurve Q) inferInstance (smoothProductInitialTopology e a)
      (fun p => initialRamp (γ p)) := by
  let : TopologicalSpace (ProductCurve Q) := smoothProductInitialTopology e a
  apply continuous_iff_continuousAt.mpr
  intro p
  simp only [ContinuousAt, TopologicalSpace.tendsto_nhds_generateFrom_iff]
  rintro U ⟨c, m, ε, hε, rfl⟩ ⟨ρ₀, hρ₀, hb₀⟩
  have hjet := continuous_initial_product_jets e γ hs hj a m
  let J : P → C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d) × ℂ) := fun q =>
    ⟨fun x => iteratedDeriv m (fun y => productEmbeddedCoordinates e (initialRamp (γ q)) y a) x,
      hjet.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hJ : Continuous J := ContinuousMap.continuous_of_continuous_uncurry _
    (hjet.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hgap : 0 < ε - ρ₀ := sub_pos.mpr hρ₀
  have hnear := hJ.continuousAt.eventually (Metric.ball_mem_nhds (J p) hgap)
  filter_upwards [hnear] with q hq
  have hdist : dist (J q) (J p) < ε - ρ₀ := hq
  refine ⟨dist (J q) (J p) + ρ₀, by linarith, fun x hx => ?_⟩
  have hpoint : ‖J q ⟨x, hx⟩ - J p ⟨x, hx⟩‖ ≤ dist (J q) (J p) := by
    simpa only [dist_eq_norm] using ContinuousMap.dist_apply_le_dist (f := J q) (g := J p) ⟨x, hx⟩
  have htriangle := norm_add_le
    (J q ⟨x, hx⟩ - J p ⟨x, hx⟩)
    (J p ⟨x, hx⟩ - iteratedDeriv m (fun y => productEmbeddedCoordinates e c y a) x)
  rw [sub_add_sub_cancel] at htriangle
  exact htriangle.trans (add_le_add hpoint (hb₀ x hx))

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families


namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q] [CompactSpace Q]
  {P : Type*} [TopologicalSpace P] [CompactSpace P]
  {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval} {a b : ℝ}

theorem exists_continuous_prepared_product_family
    (B : SmoothMetricWindow (I := I) (M := Q) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda)
    {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (prepared : RegularFamily (I := I) (Q := Q) P)
    (hsmooth : HasContinuousSmoothLoopJets e prepared) :
    ∃ dtime : ℝ, a < dtime ∧ dtime ≤ b ∧
      ∃ solutions : P → ProductCurve Q,
        @Continuous P (ProductCurve Q) inferInstance
          (smoothProductCylinderTopology e (Icc a dtime)) solutions ∧
        ∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a dtime) ∧
          ∀ z, (solutions p).map z a = ((prepared p).1 z, z) := by
  have hs : ∀ p, (initialRamp ((prepared p).1)).SmoothOn (I := I) {a} := by
    intro p
    have h := initialRamp_smoothOn (I := I) (Q := Q) (hsmooth.1 p)
    exact ⟨h.1.mono (prod_mono Subset.rfl (subset_univ _)),
      h.2.mono (prod_mono Subset.rfl (subset_univ _))⟩
  have hi : ∀ p, (initialRamp ((prepared p).1)).ImmersedOn (I := I) {a} := by
    intro p x t ht
    exact initialRamp_immersedOn ((prepared p).1) x t trivial
  obtain ⟨dtime, had, hdb, solutions, hcont, hsol⟩ :=
    exists_continuous_product_solution_family_of_compact
      B lambda hlambda e (fun p => initialRamp ((prepared p).1)) hs hi
      (fun m => continuous_initial_product_jets e
        (fun p => (prepared p).1.toContinuousLoop) hsmooth.1 hsmooth.2 a m)
  refine ⟨dtime, had, hdb, solutions, hcont, ?_⟩
  intro p
  exact ⟨hsol p |>.1, fun z => by simpa [initialRamp] using (hsol p).2 z⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end
end

section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {P : Type*} [TopologicalSpace P] [CompactSpace P]

theorem exists_uniform_initial_angle_lower_bound
    (g : ℝ → SmoothRiemannianMetric I Q) {lambda : ℝ} (hlambda : 0 < lambda)
    (a : ℝ) (prepared : RegularFamily (I := I) (Q := Q) P)
    (solutions : P → ProductCurve Q)
    (hsmooth : ∀ p, (solutions p).SmoothOn (I := I) {a})
    (hmap : ∀ p z, (solutions p).map z a = ((prepared p).1 z, z)) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ p x, u₀ ≤ (solutions p).angle g lambda x a := by
  obtain ⟨V, hV, hbound⟩ := regularFamily_uniform_speed (g a) prepared
  have hycont (p : P) : Continuous (fun x => (solutions p).y x a) :=
    (contDiffOn_univ.mp ((hsmooth p).2.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => ⟨mem_univ x, mem_singleton a⟩))).continuous
  have hyderiv (p : P) (x : ℝ) : deriv (fun z => (solutions p).y z a) x = 1 := by
    have h := (solutions p).deriv_y_eq_of_snd_map_eq (t := a)
      (initialRamp ((prepared p).1)) (fun z => congrArg Prod.snd (hmap p z)) x
      (hycont p).continuousAt continuousAt_id
    simpa only [initialRamp, deriv_id''] using h
  have hspeed (p : P) (x : ℝ) :
      (solutions p).speed g lambda x a =
        (initialRamp ((prepared p).1)).speed (fun _ => g a) lambda x a := by
    have hM : (fun y : ℝ => ((solutions p).map (y : Surgery.Topology.Circle) a).1) =
        fun y : ℝ => ((initialRamp ((prepared p).1)).map (y : Surgery.Topology.Circle) a).1 := by
      funext y
      exact congrArg Prod.fst (hmap p (y : Surgery.Topology.Circle))
    have hxM : ((solutions p).map (x : Surgery.Topology.Circle) a).1 =
        ((initialRamp ((prepared p).1)).map (x : Surgery.Topology.Circle) a).1 :=
      congrArg Prod.fst (hmap p (x : Surgery.Topology.Circle))
    have hd : deriv (fun z => (solutions p).y z a) x =
        deriv (fun z => (initialRamp ((prepared p).1)).y z a) x := by
      simpa only [initialRamp, deriv_id''] using hyderiv p x
    simp only [ProductCurve.speed, ProductCurve.inner, ProductCurve.X,
      ProductCurve.projection, CurveMap.lift, CurveMap.X]
    rw [hM, hxM, hd]
    rfl
  have hspeed_pos (p : P) (x : ℝ) : 0 < (solutions p).speed g lambda x a := by
    rw [hspeed]
    exact initialRamp_speed_pos (g a) hlambda ((prepared p).1) x a
  have hspeed_bound (p : P) (x : ℝ) : (solutions p).speed g lambda x a ≤ V + lambda := by
    obtain ⟨y, hy, hxy⟩ := ((solutions p).speed_periodic g lambda
      (hsmooth p) a (mem_singleton a)).exists_mem_Ico₀ zero_lt_one x
    rw [hxy, hspeed]
    apply (initialRamp_speed_le (g a) (prepared p).1.toContinuousLoop lambda y a).trans
    rw [abs_of_pos hlambda]
    simpa only [add_comm] using add_le_add_right (hbound p ⟨y, hy.1, hy.2.le⟩) lambda
  refine ⟨lambda * (V + lambda)⁻¹, mul_pos hlambda (inv_pos.mpr (by linarith)), ?_⟩
  intro p x
  rw [ProductCurve.angle_eq, hyderiv, mul_one]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (hspeed_pos p x) (hspeed_bound p x)) hlambda.le

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end
end

section

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [CompactSpace Q] {P : Type*} [TopologicalSpace P] [CompactSpace P]
  {D : RealTimeInterval} {a b : ℝ}

theorem exists_continuous_prepared_ramp_family
    (B : SmoothMetricWindow (I := I) (M := Q) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda)
    {N : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) N)
    (prepared : RegularFamily (I := I) (Q := Q) P)
    (hsmooth : HasContinuousSmoothLoopJets e prepared) :
    ∃ d : ℝ, a < d ∧ d ≤ b ∧ ∃ solutions : P → ProductCurve Q,
      @Continuous P (ProductCurve Q) inferInstance
        (smoothProductCylinderTopology e (Icc a d)) solutions ∧
      ∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a d) ∧
        (solutions p).IsRampOn B.family.metric lambda (Icc a d) ∧
        (solutions p).degree = 1 ∧
        ∀ z, (solutions p).map z a = ((prepared p).1 z, z) := by
  let : T2Space Q := e.isClosedEmbedding.isEmbedding.t2Space
  obtain ⟨T, haT, hTb, solutions, hcont, hsol⟩ :=
    exists_continuous_prepared_product_family B lambda hlambda e prepared hsmooth
  have hycont (p : P) : Continuous (fun x => (solutions p).y x a) :=
    (contDiffOn_univ.mp ((hsol p).1.smooth.2.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => ⟨mem_univ x, le_rfl, haT.le⟩))).continuous
  have hyderiv (p : P) (x : ℝ) : deriv (fun z => (solutions p).y z a) x = 1 := by
    have h := (solutions p).deriv_y_eq_of_snd_map_eq (t := a) (initialRamp ((prepared p).1))
      (fun z => congrArg Prod.snd ((hsol p).2 z)) x (hycont p).continuousAt continuousAt_id
    simpa only [initialRamp, deriv_id''] using h
  have hramp (p : P) : (solutions p).IsRampOn B.family.metric lambda {a} := by
    have hi : (solutions p).ImmersedOn (I := I) {a} := by
      intro x t ht
      rw [mem_singleton_iff.mp ht]
      exact (hsol p).1.immersed x a ⟨le_rfl, haT.le⟩
    refine ⟨hi, ?_⟩
    intro x t ht
    rw [mem_singleton_iff.mp ht, (solutions p).angle_eq, hyderiv]
    exact mul_pos (mul_pos hlambda (inv_pos.mpr
      ((solutions p).speed_pos_of_immersedOn B.family.metric lambda hlambda hi x a
        (mem_singleton a)))) zero_lt_one
  have hdegree (p : P) : (solutions p).degree = 1 := by
    have h := (solutions p).degree_eq_of_snd_map_eq (t := a) (initialRamp ((prepared p).1))
      (hycont p).continuousOn continuousOn_id (fun z => congrArg Prod.snd ((hsol p).2 z))
    exact h
  have hdy := ProductCurve.continuousOn_deriv_y_of_smoothProductCylinder e haT solutions
    hcont (fun p => (hsol p).1.smooth)
  obtain ⟨δ, hδ, hδT, hramps⟩ :=
    ProductCurve.exists_forall_isRampOn_Icc_of_continuousOn_deriv solutions
      B.family.metric hlambda haT hramp hdy
  have had : a < a + δ := lt_add_of_pos_right a hδ
  have hdT : a + δ ≤ T := by linarith
  refine ⟨a + δ, had, hdT.trans hTb, solutions, ?_, ?_⟩
  · exact smoothProductCylinderTopology_continuous_mono e
      (Icc_subset_Icc le_rfl hdT) (uniqueDiffOn_Icc had) (uniqueDiffOn_Icc haT)
      solutions hcont (fun p => (hsol p).1.smooth)
  · intro p
    exact ⟨(hsol p).1.mono_Icc le_rfl hdT had, hramps p, hdegree p, (hsol p).2⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end
end

section

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q] [CompactSpace Q]
  {P : Type*} [TopologicalSpace P] [CompactSpace P]
  {D : RealTimeInterval} {a b : ℝ}

theorem exists_continuous_prepared_ramp_family_angle_lower_bound
    (B : RicciBackground (I := I) (M := Q) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda)
    {N : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) N)
    (prepared : RegularFamily (I := I) (Q := Q) P)
    (hsmooth : HasContinuousSmoothLoopJets e prepared) :
    ∃ d : ℝ, a < d ∧ d ≤ b ∧ ∃ solutions : P → ProductCurve Q,
      @Continuous P (ProductCurve Q) inferInstance
        (smoothProductCylinderTopology e (Icc a d)) solutions ∧
      (∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a d) ∧
        (solutions p).IsRampOn B.family.metric lambda (Icc a d) ∧
        (solutions p).degree = 1 ∧
        ∀ z, (solutions p).map z a = ((prepared p).1 z, z)) ∧
      ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ p x t, t ∈ Icc a d →
        u₀ * Real.exp (-B.B₀ * (t - a)) ≤
          (solutions p).angle B.family.metric lambda x t := by
  obtain ⟨d, had, hdb, solutions, hcont, hsol⟩ :=
    exists_continuous_prepared_ramp_family B.toSmoothMetricWindow lambda hlambda e prepared hsmooth
  have hstart (p : P) : (solutions p).SmoothOn (I := I) {a} := by
    refine ⟨(hsol p).1.smooth.1.mono ?_, (hsol p).1.smooth.2.mono ?_⟩ <;>
      exact Set.prod_mono Subset.rfl (singleton_subset_iff.mpr ⟨le_rfl, had.le⟩)
  obtain ⟨u₀, hu₀, hangle⟩ := exists_uniform_initial_angle_lower_bound
    B.family.metric hlambda a prepared solutions hstart (fun p => (hsol p).2.2.2)
  refine ⟨d, had, hdb, solutions, hcont, hsol, u₀, hu₀, ?_⟩
  intro p x t ht
  exact (solutions p).angle_lower_bound_of_isRampOn B lambda hlambda had
    (Icc_subset_Icc le_rfl hdb) (hsol p).1 (hsol p).2.1 u₀ (hangle p) x t ht

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end
end

section

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q] [CompactSpace Q]
  {P : Type*} [TopologicalSpace P] [CompactSpace P]
  {D : RealTimeInterval} {a b : ℝ}

theorem exists_continuous_prepared_ramp_family_curvature_bound
    (B : RicciBackground (I := I) (M := Q) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda)
    {N : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) N)
    (prepared : RegularFamily (I := I) (Q := Q) P)
    (hsmooth : HasContinuousSmoothLoopJets e prepared) :
    ∃ d : ℝ, a < d ∧ d ≤ b ∧ ∃ solutions : P → ProductCurve Q,
      @Continuous P (ProductCurve Q) inferInstance
        (smoothProductCylinderTopology e (Icc a d)) solutions ∧
      (∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a d) ∧
        (solutions p).IsRampOn B.family.metric lambda (Icc a d) ∧
        (solutions p).degree = 1 ∧
        ∀ z, (solutions p).map z a = ((prepared p).1 z, z)) ∧
      (∃ u₀ : ℝ, 0 < u₀ ∧ ∀ p x t, t ∈ Icc a d →
        u₀ * Real.exp (-B.B₀ * (t - a)) ≤
          (solutions p).angle B.family.metric lambda x t) ∧
      ∀ p x t, t ∈ Icc a d →
        (solutions p).curvature B.family.metric lambda x t ≤
          (solutions p).curvatureEnvelope B.family.metric lambda B.B₀ B.C a b t := by
  obtain ⟨d, had, hdb, solutions, hcont, hsol, hangle⟩ :=
    exists_continuous_prepared_ramp_family_angle_lower_bound B lambda hlambda e prepared hsmooth
  refine ⟨d, had, hdb, solutions, hcont, hsol, hangle, ?_⟩
  intro p x t ht
  exact (solutions p).curvature_le_curvatureEnvelope B lambda hlambda had
    (Icc_subset_Icc le_rfl hdb) (hsol p).1 (hsol p).2.1 x t ht

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/PreparedRampFlow.lean ======
