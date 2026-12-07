import Submission.MorseNormalForm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

open LeanEval.Geometry.MorseInequalities
open scoped ContDiff Manifold Topology

namespace Submission

noncomputable section

set_option maxHeartbeats 100000

namespace MorseHandle

abbrev NegativeSpace (index : ℕ) := EuclideanSpace ℝ (Fin index)
abbrev PositiveSpace (coindex : ℕ) := EuclideanSpace ℝ (Fin coindex)
abbrev HandleSpace (index coindex : ℕ) := NegativeSpace index × PositiveSpace coindex

def standardQuadratic {index coindex : ℕ} (z : HandleSpace index coindex) : ℝ :=
  -‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

end MorseHandle

namespace MorseNormalFormAt

open MorseHandle

noncomputable def standardProductCoordinateEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x) :
    E ≃L[ℝ] HandleSpace (morseIndex I f x)
      (Module.finrank ℝ E - morseIndex I f x) :=
  let scale : (Fin (Module.finrank ℝ E) → ℝ) ≃ₗ[ℝ]
      (Fin (Module.finrank ℝ E) → ℝ) :=
    LinearEquiv.smulOfNeZero ℝ _ (Real.sqrt 2)⁻¹
      (inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num)))
  let coordinateProduct : E ≃ₗ[ℝ]
      ((Fin (morseIndex I f x) → ℝ) ×
        (Fin (Module.finrank ℝ E - morseIndex I f x) → ℝ)) :=
    (normalForm.splitting.isometry.toLinearEquiv.trans scale).trans
      normalForm.splitting.standardProductEquiv
  coordinateProduct.toContinuousLinearEquiv.trans
    ((EuclideanSpace.equiv (Fin (morseIndex I f x)) ℝ).symm.prodCongr
      (EuclideanSpace.equiv
        (Fin (Module.finrank ℝ E - morseIndex I f x)) ℝ).symm)

noncomputable def standardHandleCoordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x) :
    OpenPartialHomeomorph E
      (HandleSpace (morseIndex I f x) (Module.finrank ℝ E - morseIndex I f x)) :=
  normalForm.coordinates.transHomeomorph normalForm.standardProductCoordinateEquiv.toHomeomorph

theorem standardHandleCoordinates_apply_fst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    (y : E) (i : Fin (morseIndex I f x)) :
    (normalForm.standardHandleCoordinates y).1 i =
      (normalForm.standardProductCoordinates y).1 i := by
  rfl

theorem standardHandleCoordinates_apply_snd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    (y : E) (i : Fin (Module.finrank ℝ E - morseIndex I f x)) :
    (normalForm.standardHandleCoordinates y).2 i =
      (normalForm.standardProductCoordinates y).2 i := by
  rfl

theorem normal_form_handleCoordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    {y : E} (hy : y ∈ normalForm.standardHandleCoordinates.source) :
    f ((extChartAt I x).symm y) =
      f x + standardQuadratic (normalForm.standardHandleCoordinates y) := by
  have hnormal := normalForm.normal_form_standard_product hy
  rw [hnormal]
  rw [MorseHandle.standardQuadratic, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp_rw [standardHandleCoordinates_apply_fst, standardHandleCoordinates_apply_snd]
  ring


end MorseNormalFormAt

namespace MorseHandle

def handleBlock (index coindex : ℕ) (radius : ℝ) : Set (HandleSpace index coindex) :=
  Metric.closedBall 0 (2 * radius) ×ˢ Metric.closedBall 0 radius

def attachingRegion (index coindex : ℕ) (radius : ℝ) : Set (HandleSpace index coindex) :=
  Metric.sphere 0 (2 * radius) ×ˢ Metric.closedBall 0 radius

def coreDisk (index coindex : ℕ) (radius : ℝ) : Set (HandleSpace index coindex) :=
  Metric.closedBall 0 (2 * radius) ×ˢ ({0} : Set (PositiveSpace coindex))

def coreBoundary (index coindex : ℕ) (radius : ℝ) : Set (HandleSpace index coindex) :=
  Metric.sphere 0 (2 * radius) ×ˢ ({0} : Set (PositiveSpace coindex))

theorem isCompact_handleBlock (index coindex : ℕ) (radius : ℝ) :
    IsCompact (handleBlock index coindex radius) :=
  (isCompact_closedBall 0 (2 * radius)).prod (isCompact_closedBall 0 radius)

theorem standardQuadratic_le_upper
    {index coindex : ℕ} {radius : ℝ} (hradius : 0 ≤ radius)
    {z : HandleSpace index coindex} (hz : z ∈ handleBlock index coindex radius) :
    standardQuadratic z ≤ radius ^ 2 := by
  have hpositive : ‖z.2‖ ≤ radius := by
    simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.2
  have hpositiveSq : ‖z.2‖ ^ 2 ≤ radius ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hradius).2 hpositive
  dsimp [standardQuadratic]
  nlinarith [sq_nonneg ‖z.1‖]

theorem standardQuadratic_le_lower
    {index coindex : ℕ} {radius : ℝ} (hradius : 0 ≤ radius)
    {z : HandleSpace index coindex} (hz : z ∈ attachingRegion index coindex radius) :
    standardQuadratic z ≤ -(radius ^ 2) := by
  have hnegative : ‖z.1‖ = 2 * radius := by
    simpa [attachingRegion, Metric.mem_sphere, dist_zero_right] using hz.1
  have hpositive : ‖z.2‖ ≤ radius := by
    simpa [attachingRegion, Metric.mem_closedBall, dist_zero_right] using hz.2
  have hpositiveSq : ‖z.2‖ ^ 2 ≤ radius ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hradius).2 hpositive
  dsimp [standardQuadratic]
  rw [hnegative]
  nlinarith

def positiveCollapse {index coindex : ℕ} (t : ℝ) (z : HandleSpace index coindex) :
    HandleSpace index coindex :=
  (z.1, (1 - t) • z.2)

theorem positiveCollapse_mem_handleBlock
    {index coindex : ℕ} {radius : ℝ} {t : Set.Icc (0 : ℝ) 1}
    {z : HandleSpace index coindex} (hz : z ∈ handleBlock index coindex radius) :
    positiveCollapse t z ∈ handleBlock index coindex radius := by
  refine ⟨hz.1, ?_⟩
  have ht : 0 ≤ 1 - (t : ℝ) ∧ 1 - (t : ℝ) ≤ 1 := by
    constructor <;> linarith [t.2.1, t.2.2]
  change (1 - (t : ℝ)) • z.2 ∈ Metric.closedBall 0 radius
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  have hzpositive : ‖z.2‖ ≤ radius := by
    simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.2
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hzpositive

theorem positiveCollapse_mem_attachingRegion
    {index coindex : ℕ} {radius : ℝ} {t : Set.Icc (0 : ℝ) 1}
    {z : HandleSpace index coindex} (hz : z ∈ attachingRegion index coindex radius) :
    positiveCollapse t z ∈ attachingRegion index coindex radius := by
  refine ⟨hz.1, ?_⟩
  have ht : 0 ≤ 1 - (t : ℝ) ∧ 1 - (t : ℝ) ≤ 1 := by
    constructor <;> linarith [t.2.1, t.2.2]
  change (1 - (t : ℝ)) • z.2 ∈ Metric.closedBall 0 radius
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  have hzpositive : ‖z.2‖ ≤ radius := by
    simpa [attachingRegion, Metric.mem_closedBall, dist_zero_right] using hz.2
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hzpositive

abbrev HandleBlockType (index coindex : ℕ) (radius : ℝ) :=
  ↥(handleBlock index coindex radius)

def coreProjection (index coindex : ℕ) (radius : ℝ) :
    C(HandleBlockType index coindex radius, HandleBlockType index coindex radius) where
  toFun z := ⟨(z.1.1, 0), by
    refine ⟨z.2.1, ?_⟩
    have hradius : 0 ≤ radius := by
      have hzpositive : ‖z.1.2‖ ≤ radius := by
        simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using z.2.2
      exact (norm_nonneg _).trans hzpositive
    simpa [Metric.mem_closedBall, dist_zero_right] using hradius⟩
  continuous_toFun := by fun_prop

def positiveCollapseHomotopy (index coindex : ℕ) (radius : ℝ) :
    ContinuousMap.Homotopy (ContinuousMap.id (HandleBlockType index coindex radius))
      (coreProjection index coindex radius) where
  toFun tz := ⟨positiveCollapse tz.1 tz.2.1,
    positiveCollapse_mem_handleBlock tz.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    dsimp [positiveCollapse]
    fun_prop
  map_zero_left z := by
    apply Subtype.ext
    simp [positiveCollapse]
  map_one_left z := by
    apply Subtype.ext
    simp [positiveCollapse, coreProjection]

def coreSubset (index coindex : ℕ) (radius : ℝ) :
    Set (HandleBlockType index coindex radius) :=
  {z | z.1.2 = 0}

def positiveCollapseDeformation (index coindex : ℕ) (radius : ℝ) :
    ContinuousMap.HomotopyRel
      (ContinuousMap.id (HandleBlockType index coindex radius))
      (coreProjection index coindex radius) (coreSubset index coindex radius) where
  toHomotopy := positiveCollapseHomotopy index coindex radius
  prop' := by
    intro t z hz
    change z.1.2 = 0 at hz
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simp [positiveCollapseHomotopy, positiveCollapse, hz]

theorem positiveCollapseDeformation_preserves_attaching
    {index coindex : ℕ} {radius : ℝ}
    (t : Set.Icc (0 : ℝ) 1) (z : HandleBlockType index coindex radius)
    (hz : z.1 ∈ attachingRegion index coindex radius) :
    (positiveCollapseDeformation index coindex radius (t, z)).1 ∈
      attachingRegion index coindex radius := by
  exact positiveCollapse_mem_attachingRegion hz

theorem coreProjection_mem_coreDisk
    {index coindex : ℕ} {radius : ℝ} (z : HandleBlockType index coindex radius) :
    (coreProjection index coindex radius z).1 ∈ coreDisk index coindex radius := by
  exact ⟨z.2.1, Set.mem_singleton 0⟩

theorem coreProjection_attaching_mem_coreBoundary
    {index coindex : ℕ} {radius : ℝ} (z : HandleBlockType index coindex radius)
    (hz : z.1 ∈ attachingRegion index coindex radius) :
    (coreProjection index coindex radius z).1 ∈ coreBoundary index coindex radius := by
  exact ⟨hz.1, Set.mem_singleton 0⟩



def localHandleBlock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x) (radius : ℝ) : Set E :=
  normalForm.standardHandleCoordinates.symm ''
    handleBlock (morseIndex I f x) (Module.finrank ℝ E - morseIndex I f x) radius

def localAttachingRegion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x) (radius : ℝ) : Set E :=
  normalForm.standardHandleCoordinates.symm ''
    attachingRegion (morseIndex I f x) (Module.finrank ℝ E - morseIndex I f x) radius

structure LocalCellAttachmentAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) where
  normalForm : MorseNormalFormAt I f x
  radius : ℝ
  radius_pos : 0 < radius
  block_subset_target :
    handleBlock (morseIndex I f x) (Module.finrank ℝ E - morseIndex I f x) radius ⊆
      normalForm.standardHandleCoordinates.target

namespace LocalCellAttachmentAt

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M}

abbrev cellDimension (_attachment : LocalCellAttachmentAt I f x) : ℕ :=
  morseIndex I f x

theorem localBlock_subset_source (attachment : LocalCellAttachmentAt I f x) :
    localHandleBlock attachment.normalForm attachment.radius ⊆
      attachment.normalForm.standardHandleCoordinates.source := by
  rintro y ⟨z, hz, rfl⟩
  exact attachment.normalForm.standardHandleCoordinates.symm.map_source
    (attachment.block_subset_target hz)

theorem image_localBlock (attachment : LocalCellAttachmentAt I f x) :
    attachment.normalForm.standardHandleCoordinates ''
        localHandleBlock attachment.normalForm attachment.radius =
      handleBlock (morseIndex I f x) (Module.finrank ℝ E - morseIndex I f x)
        attachment.radius := by
  apply Set.Subset.antisymm
  · rintro z ⟨y, ⟨w, hw, rfl⟩, rfl⟩
    rw [attachment.normalForm.standardHandleCoordinates.right_inv
      (attachment.block_subset_target hw)]
    exact hw
  · intro z hz
    refine ⟨attachment.normalForm.standardHandleCoordinates.symm z, ⟨z, hz, rfl⟩, ?_⟩
    exact attachment.normalForm.standardHandleCoordinates.right_inv
      (attachment.block_subset_target hz)

noncomputable def pairHomeomorphism (attachment : LocalCellAttachmentAt I f x) :
    localHandleBlock attachment.normalForm attachment.radius ≃ₜ
      handleBlock (morseIndex I f x) (Module.finrank ℝ E - morseIndex I f x)
        attachment.radius :=
  attachment.normalForm.standardHandleCoordinates.homeomorphOfImageSubsetSource
    attachment.localBlock_subset_source attachment.image_localBlock

@[simp]
theorem pairHomeomorphism_apply (attachment : LocalCellAttachmentAt I f x)
    (y : localHandleBlock attachment.normalForm attachment.radius) :
    attachment.pairHomeomorphism y =
      ⟨attachment.normalForm.standardHandleCoordinates y, by
        rw [← attachment.image_localBlock]
        exact ⟨y, y.2, rfl⟩⟩ := rfl

theorem pairHomeomorphism_maps_attaching (attachment : LocalCellAttachmentAt I f x)
    {y : localHandleBlock attachment.normalForm attachment.radius}
    (hy : y.1 ∈ localAttachingRegion attachment.normalForm attachment.radius) :
    (attachment.pairHomeomorphism y).1 ∈
      attachingRegion (morseIndex I f x)
        (Module.finrank ℝ E - morseIndex I f x) attachment.radius := by
  rcases hy with ⟨z, hz, hy⟩
  have hzTarget : z ∈ attachment.normalForm.standardHandleCoordinates.target := by
    exact attachment.block_subset_target ⟨Metric.sphere_subset_closedBall hz.1, hz.2⟩
  change attachment.normalForm.standardHandleCoordinates y.1 ∈ _
  rw [← hy]
  rw [attachment.normalForm.standardHandleCoordinates.right_inv hzTarget]
  exact hz

theorem normal_form_on_block (attachment : LocalCellAttachmentAt I f x)
    (z : HandleSpace (morseIndex I f x)
      (Module.finrank ℝ E - morseIndex I f x))
    (hz : z ∈ handleBlock (morseIndex I f x)
      (Module.finrank ℝ E - morseIndex I f x) attachment.radius) :
    f ((extChartAt I x).symm
        (attachment.normalForm.standardHandleCoordinates.symm z)) =
      f x + standardQuadratic z := by
  have hzTarget := attachment.block_subset_target hz
  have hySource := attachment.normalForm.standardHandleCoordinates.symm.map_source hzTarget
  have hnormal := attachment.normalForm.normal_form_handleCoordinates hySource
  simpa using hnormal.trans (congrArg (fun q => f x + standardQuadratic q)
    (attachment.normalForm.standardHandleCoordinates.right_inv hzTarget))

theorem upper_sublevel_bound (attachment : LocalCellAttachmentAt I f x)
    (z : HandleSpace (morseIndex I f x)
      (Module.finrank ℝ E - morseIndex I f x))
    (hz : z ∈ handleBlock (morseIndex I f x)
      (Module.finrank ℝ E - morseIndex I f x) attachment.radius) :
    f ((extChartAt I x).symm
        (attachment.normalForm.standardHandleCoordinates.symm z)) ≤
      f x + attachment.radius ^ 2 := by
  rw [attachment.normal_form_on_block z hz]
  gcongr
  exact standardQuadratic_le_upper attachment.radius_pos.le hz

theorem attaching_lower_sublevel_bound (attachment : LocalCellAttachmentAt I f x)
    (z : HandleSpace (morseIndex I f x)
      (Module.finrank ℝ E - morseIndex I f x))
    (hz : z ∈ attachingRegion (morseIndex I f x)
      (Module.finrank ℝ E - morseIndex I f x) attachment.radius) :
    f ((extChartAt I x).symm
        (attachment.normalForm.standardHandleCoordinates.symm z)) ≤
      f x - attachment.radius ^ 2 := by
  have hzBlock : z ∈ handleBlock (morseIndex I f x)
      (Module.finrank ℝ E - morseIndex I f x) attachment.radius :=
    ⟨Metric.sphere_subset_closedBall hz.1, hz.2⟩
  rw [attachment.normal_form_on_block z hzBlock]
  have hq := standardQuadratic_le_lower attachment.radius_pos.le hz
  linarith

end LocalCellAttachmentAt

end MorseHandle

theorem exists_localCellAttachmentAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {x : M}
    (hx : IsCriticalPoint I f x) :
    Nonempty (MorseHandle.LocalCellAttachmentAt I f x) := by
  obtain ⟨normalForm⟩ := exists_morseNormalFormAt hf hx
  let coordinates := normalForm.standardHandleCoordinates
  have hcenterSource : extChartAt I x x ∈ coordinates.source := normalForm.center_mem_source
  have hcenterZero : coordinates (extChartAt I x x) = 0 := by
    change normalForm.standardProductCoordinateEquiv (normalForm.coordinates (extChartAt I x x)) = 0
    rw [normalForm.center_to_zero]
    exact map_zero normalForm.standardProductCoordinateEquiv
  have hzeroTarget : 0 ∈ coordinates.target := by
    rw [← hcenterZero]
    exact coordinates.map_source hcenterSource
  obtain ⟨epsilon, hepsilon, hball⟩ :=
    Metric.isOpen_iff.mp coordinates.open_target 0 hzeroTarget
  let radius := epsilon / 3
  have hradius : 0 < radius := by dsimp [radius]; positivity
  refine ⟨{
    normalForm := normalForm
    radius := radius
    radius_pos := hradius
    block_subset_target := ?_
  }⟩
  intro z hz
  apply hball
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  have hnegative : ‖z.1‖ ≤ 2 * radius := by
    simpa [MorseHandle.handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.1
  have hpositive : ‖z.2‖ ≤ radius := by
    simpa [MorseHandle.handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.2
  have hradius_le : radius ≤ 2 * radius := by linarith
  have hnorm : max ‖z.1‖ ‖z.2‖ ≤ 2 * radius :=
    max_le hnegative (hpositive.trans hradius_le)
  exact hnorm.trans_lt (by dsimp [radius]; linarith)

namespace MorseHandle

def upperSublevel (index coindex : ℕ) (radius : ℝ) : Set (HandleSpace index coindex) :=
  {z | standardQuadratic z ≤ radius ^ 2}

def lowerSublevel (index coindex : ℕ) (radius : ℝ) : Set (HandleSpace index coindex) :=
  {z | standardQuadratic z ≤ -(radius ^ 2)}

theorem handleBlock_subset_upperSublevel
    {index coindex : ℕ} {radius : ℝ} (hradius : 0 ≤ radius) :
    handleBlock index coindex radius ⊆ upperSublevel index coindex radius := by
  intro z hz
  exact standardQuadratic_le_upper hradius hz

theorem attachingRegion_subset_lowerSublevel
    {index coindex : ℕ} {radius : ℝ} (hradius : 0 ≤ radius) :
    attachingRegion index coindex radius ⊆ lowerSublevel index coindex radius := by
  intro z hz
  exact standardQuadratic_le_lower hradius hz

def upperHandlePiece (index coindex : ℕ) (radius : ℝ) : Set (HandleSpace index coindex) :=
  handleBlock index coindex radius ∩ upperSublevel index coindex radius

def lowerHandlePiece (index coindex : ℕ) (radius : ℝ) : Set (HandleSpace index coindex) :=
  handleBlock index coindex radius ∩ lowerSublevel index coindex radius

def cellCoreDisk (index coindex : ℕ) (radius : ℝ) : Set (HandleSpace index coindex) :=
  Metric.closedBall 0 radius ×ˢ ({0} : Set (PositiveSpace coindex))

def cellCoreBoundary (index coindex : ℕ) (radius : ℝ) : Set (HandleSpace index coindex) :=
  Metric.sphere 0 radius ×ˢ ({0} : Set (PositiveSpace coindex))

def radialScale {index : ℕ} (radius t : ℝ) (u : NegativeSpace index) : ℝ :=
  (1 - t) + t * (radius / max radius ‖u‖)

def handlePairCollapse {index coindex : ℕ} (radius t : ℝ)
    (z : HandleSpace index coindex) : HandleSpace index coindex :=
  (radialScale radius t z.1 • z.1, (1 - t) • z.2)

theorem radialScale_nonneg
    {index : ℕ} {radius t : ℝ} (hradius : 0 < radius) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (u : NegativeSpace index) :
    0 ≤ radialScale radius t u := by
  have hdenom : 0 < max radius ‖u‖ := hradius.trans_le (le_max_left _ _)
  have hratio : 0 ≤ radius / max radius ‖u‖ := div_nonneg hradius.le hdenom.le
  exact add_nonneg (sub_nonneg.mpr ht₁) (mul_nonneg ht₀ hratio)

theorem radialScale_le_one
    {index : ℕ} {radius t : ℝ} (hradius : 0 < radius) (ht₀ : 0 ≤ t) (_ht₁ : t ≤ 1)
    (u : NegativeSpace index) :
    radialScale radius t u ≤ 1 := by
  have hdenom : radius ≤ max radius ‖u‖ := le_max_left _ _
  have hratio : radius / max radius ‖u‖ ≤ 1 :=
    (div_le_one (hradius.trans_le hdenom)).2 hdenom
  have hmul : t * (radius / max radius ‖u‖) ≤ t * 1 :=
    mul_le_mul_of_nonneg_left hratio ht₀
  dsimp [radialScale]
  linarith

theorem radialScale_eq_one_of_norm_le
    {index : ℕ} {radius t : ℝ} (hradius : 0 < radius)
    {u : NegativeSpace index} (hu : ‖u‖ ≤ radius) :
    radialScale radius t u = 1 := by
  rw [radialScale, max_eq_left hu, div_self hradius.ne']
  ring

theorem radialScale_mul_norm_of_radius_le_norm
    {index : ℕ} {radius t : ℝ} (hradius : 0 < radius)
    {u : NegativeSpace index} (hu : radius ≤ ‖u‖) :
    radialScale radius t u * ‖u‖ = (1 - t) * ‖u‖ + t * radius := by
  have hnorm : ‖u‖ ≠ 0 := ne_of_gt (hradius.trans_le hu)
  rw [radialScale, max_eq_right hu]
  field_simp

theorem handlePairCollapse_mem_handleBlock
    {index coindex : ℕ} {radius : ℝ} (hradius : 0 < radius)
    {t : Set.Icc (0 : ℝ) 1} {z : HandleSpace index coindex}
    (hz : z ∈ handleBlock index coindex radius) :
    handlePairCollapse radius t z ∈ handleBlock index coindex radius := by
  have hscale₀ := radialScale_nonneg hradius t.2.1 t.2.2 z.1
  have hscale₁ := radialScale_le_one hradius t.2.1 t.2.2 z.1
  have ht : 0 ≤ 1 - (t : ℝ) ∧ 1 - (t : ℝ) ≤ 1 := by
    constructor <;> linarith [t.2.1, t.2.2]
  constructor
  · change radialScale radius t z.1 • z.1 ∈ Metric.closedBall 0 (2 * radius)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hscale₀]
    have hznegative : ‖z.1‖ ≤ 2 * radius := by
      simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.1
    exact (mul_le_of_le_one_left (norm_nonneg _) hscale₁).trans hznegative
  · change (1 - (t : ℝ)) • z.2 ∈ Metric.closedBall 0 radius
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    have hzpositive : ‖z.2‖ ≤ radius := by
      simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.2
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hzpositive

theorem radius_le_norm_negative_of_mem_lowerHandlePiece
    {index coindex : ℕ} {radius : ℝ} (hradius : 0 < radius)
    {z : HandleSpace index coindex} (hz : z ∈ lowerHandlePiece index coindex radius) :
    radius ≤ ‖z.1‖ := by
  have hlower : -‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ -(radius ^ 2) := hz.2
  nlinarith [sq_nonneg ‖z.2‖, norm_nonneg z.1]

theorem handlePairCollapse_mem_lowerHandlePiece
    {index coindex : ℕ} {radius : ℝ} (hradius : 0 < radius)
    {t : Set.Icc (0 : ℝ) 1} {z : HandleSpace index coindex}
    (hz : z ∈ lowerHandlePiece index coindex radius) :
    handlePairCollapse radius t z ∈ lowerHandlePiece index coindex radius := by
  refine ⟨handlePairCollapse_mem_handleBlock hradius hz.1, ?_⟩
  have hu := radius_le_norm_negative_of_mem_lowerHandlePiece hradius hz
  have hscale₀ := radialScale_nonneg hradius t.2.1 t.2.2 z.1
  have ht : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
  have hnormNegative :
      ‖(handlePairCollapse radius t z).1‖ =
        (1 - (t : ℝ)) * ‖z.1‖ + (t : ℝ) * radius := by
    rw [handlePairCollapse, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale₀,
      radialScale_mul_norm_of_radius_le_norm hradius hu]
  have hnormPositive :
      ‖(handlePairCollapse radius t z).2‖ = (1 - (t : ℝ)) * ‖z.2‖ := by
    rw [handlePairCollapse, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  have hbase : radius ^ 2 ≤ ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 := by
    have hlower := hz.2
    change -‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ -(radius ^ 2) at hlower
    have hneg := neg_le_neg hlower
    simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using hneg
  have hscaled :
      (1 - (t : ℝ)) ^ 2 * radius ^ 2 ≤
        (1 - (t : ℝ)) ^ 2 * (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hbase (sq_nonneg (1 - (t : ℝ)))
  have hextra :
      0 ≤ 2 * (1 - (t : ℝ)) * (t : ℝ) * radius * (‖z.1‖ - radius) := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht) t.2.1) hradius.le)
      (sub_nonneg.mpr hu)
  have hfinish :
      radius ^ 2 ≤
        (1 - (t : ℝ)) ^ 2 * radius ^ 2 +
          2 * (1 - (t : ℝ)) * (t : ℝ) * radius * ‖z.1‖ +
          (t : ℝ) ^ 2 * radius ^ 2 := by
    calc
      radius ^ 2 ≤ radius ^ 2 +
          2 * (1 - (t : ℝ)) * (t : ℝ) * radius * (‖z.1‖ - radius) :=
        le_add_of_nonneg_right hextra
      _ = (1 - (t : ℝ)) ^ 2 * radius ^ 2 +
          2 * (1 - (t : ℝ)) * (t : ℝ) * radius * ‖z.1‖ +
          (t : ℝ) ^ 2 * radius ^ 2 := by ring
  dsimp [lowerHandlePiece, lowerSublevel, standardQuadratic]
  rw [hnormNegative, hnormPositive]
  calc
    -(((1 - (t : ℝ)) * ‖z.1‖ + (t : ℝ) * radius) ^ 2) +
        ((1 - (t : ℝ)) * ‖z.2‖) ^ 2 =
        -((1 - (t : ℝ)) ^ 2 * (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) +
          2 * (1 - (t : ℝ)) * (t : ℝ) * radius * ‖z.1‖ +
          (t : ℝ) ^ 2 * radius ^ 2) := by ring
    _ ≤ -((1 - (t : ℝ)) ^ 2 * radius ^ 2 +
          2 * (1 - (t : ℝ)) * (t : ℝ) * radius * ‖z.1‖ +
          (t : ℝ) ^ 2 * radius ^ 2) := by linarith
    _ ≤ -(radius ^ 2) := neg_le_neg hfinish

abbrev UpperHandlePieceType (index coindex : ℕ) (radius : ℝ) :=
  ↥(upperHandlePiece index coindex radius)

theorem continuous_handlePairCollapse
    {index coindex : ℕ} {radius : ℝ} (hradius : 0 < radius) :
    Continuous (fun tz : ℝ × HandleSpace index coindex =>
      handlePairCollapse radius tz.1 tz.2) := by
  have hdenom : Continuous (fun tz : ℝ × HandleSpace index coindex =>
      max radius ‖tz.2.1‖) :=
    continuous_const.max (continuous_norm.comp (continuous_fst.comp continuous_snd))
  have hdiv : Continuous (fun tz : ℝ × HandleSpace index coindex =>
      radius / max radius ‖tz.2.1‖) := by
    apply continuous_const.div hdenom
    intro tz
    exact ne_of_gt (hradius.trans_le (le_max_left _ _))
  have hscale : Continuous (fun tz : ℝ × HandleSpace index coindex =>
      radialScale radius tz.1 tz.2.1) :=
    (continuous_const.sub continuous_fst).add (continuous_fst.mul hdiv)
  exact (hscale.smul (continuous_fst.comp continuous_snd)).prodMk
    ((continuous_const.sub continuous_fst).smul (continuous_snd.comp continuous_snd))

def cellProjection (index coindex : ℕ) (radius : ℝ) (hradius : 0 < radius) :
    C(HandleBlockType index coindex radius, HandleBlockType index coindex radius) where
  toFun z := ⟨handlePairCollapse radius 1 z.1,
    handlePairCollapse_mem_handleBlock (index := index) (coindex := coindex)
      (radius := radius) (t := ⟨1, by simp⟩) hradius z.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h1 : Continuous (fun z : HandleBlockType index coindex radius => ((1 : ℝ), z.1)) :=
      continuous_const.prodMk continuous_subtype_val
    have h2 :=
      (continuous_handlePairCollapse (index := index) (coindex := coindex) hradius).comp h1
    exact h2

def cellCoreSubset (index coindex : ℕ) (radius : ℝ) :
    Set (HandleBlockType index coindex radius) :=
  {z | z.1 ∈ cellCoreDisk index coindex radius}

def handlePairCollapseHomotopy (index coindex : ℕ) (radius : ℝ) (hradius : 0 < radius) :
    ContinuousMap.Homotopy (ContinuousMap.id (HandleBlockType index coindex radius))
      (cellProjection index coindex radius hradius) where
  toFun tz := ⟨handlePairCollapse radius tz.1 tz.2.1,
    handlePairCollapse_mem_handleBlock hradius tz.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h1 : Continuous (fun tz : Set.Icc (0 : ℝ) 1 × HandleBlockType index coindex radius =>
        ((tz.1 : ℝ), tz.2.1)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    have h2 :=
      (continuous_handlePairCollapse (index := index) (coindex := coindex) hradius).comp h1
    exact h2
  map_zero_left z := by
    apply Subtype.ext
    simp [handlePairCollapse, radialScale]
  map_one_left z := rfl

def handlePairCollapseDeformation (index coindex : ℕ) (radius : ℝ) (hradius : 0 < radius) :
    ContinuousMap.HomotopyRel
      (ContinuousMap.id (HandleBlockType index coindex radius))
      (cellProjection index coindex radius hradius) (cellCoreSubset index coindex radius) where
  toHomotopy := handlePairCollapseHomotopy index coindex radius hradius
  prop' := by
    intro t z hz
    have hznegative : ‖z.1.1‖ ≤ radius := by
      simpa [cellCoreSubset, cellCoreDisk, Metric.mem_closedBall, dist_zero_right] using hz.1
    have hzpositive : z.1.2 = 0 := hz.2
    apply Subtype.ext
    apply Prod.ext
    · simp [handlePairCollapseHomotopy, handlePairCollapse,
        radialScale_eq_one_of_norm_le hradius hznegative]
    · simp [handlePairCollapseHomotopy, handlePairCollapse, hzpositive]

structure StandardHandlePairDeformation (index coindex : ℕ) (radius : ℝ) where
  radius_pos : 0 < radius
  homotopy : ContinuousMap.HomotopyRel
    (ContinuousMap.id (HandleBlockType index coindex radius))
    (cellProjection index coindex radius radius_pos) (cellCoreSubset index coindex radius)
  preserves_lower_piece : ∀ (t : Set.Icc (0 : ℝ) 1)
    (z : HandleBlockType index coindex radius),
    z.1 ∈ lowerHandlePiece index coindex radius →
      (homotopy (t, z)).1 ∈ lowerHandlePiece index coindex radius
  endpoint_mem_core : ∀ z : HandleBlockType index coindex radius,
    (cellProjection index coindex radius radius_pos z).1 ∈ cellCoreDisk index coindex radius
  endpoint_lower_mem_boundary : ∀ z : HandleBlockType index coindex radius,
    z.1 ∈ lowerHandlePiece index coindex radius →
      (cellProjection index coindex radius radius_pos z).1 ∈ cellCoreBoundary index coindex radius

def standardHandlePairDeformation (index coindex : ℕ) (radius : ℝ) (hradius : 0 < radius) :
    StandardHandlePairDeformation index coindex radius where
  radius_pos := hradius
  homotopy := handlePairCollapseDeformation index coindex radius hradius
  preserves_lower_piece := fun t z hz => handlePairCollapse_mem_lowerHandlePiece hradius hz
  endpoint_mem_core := by
    intro z
    have hscale₀ := radialScale_nonneg (t := 1) hradius (by norm_num) (by norm_num) z.1.1
    change radialScale radius 1 z.1.1 • z.1.1 ∈ Metric.closedBall 0 radius ∧
      (1 - 1 : ℝ) • z.1.2 ∈ ({0} : Set (PositiveSpace coindex))
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hscale₀]
      by_cases hu : ‖z.1.1‖ ≤ radius
      · rw [radialScale_eq_one_of_norm_le (t := 1) hradius hu]
        simpa using hu
      · have hu' : radius ≤ ‖z.1.1‖ := le_of_lt (lt_of_not_ge hu)
        rw [radialScale_mul_norm_of_radius_le_norm (t := 1) hradius hu']
        simp
    · simp
  endpoint_lower_mem_boundary := by
    intro z hz
    have hu := radius_le_norm_negative_of_mem_lowerHandlePiece hradius hz
    have hscale₀ := radialScale_nonneg (t := 1) hradius (by norm_num) (by norm_num) z.1.1
    change radialScale radius 1 z.1.1 • z.1.1 ∈ Metric.sphere 0 radius ∧
      (1 - 1 : ℝ) • z.1.2 ∈ ({0} : Set (PositiveSpace coindex))
    constructor
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hscale₀,
        radialScale_mul_norm_of_radius_le_norm (t := 1) hradius hu]
      simp
    · simp

def bufferedLowerHandlePiece (index coindex : ℕ) (innerRadius outerRadius : ℝ) :
    Set (HandleSpace index coindex) :=
  handleBlock index coindex outerRadius ∩ lowerSublevel index coindex innerRadius

theorem handlePairCollapse_mem_handleBlock_of_outer
    {index coindex : ℕ} {innerRadius outerRadius : ℝ} (hinner : 0 < innerRadius)
    {t : Set.Icc (0 : ℝ) 1} {z : HandleSpace index coindex}
    (hz : z ∈ handleBlock index coindex outerRadius) :
    handlePairCollapse innerRadius t z ∈ handleBlock index coindex outerRadius := by
  have hscale₀ := radialScale_nonneg hinner t.2.1 t.2.2 z.1
  have hscale₁ := radialScale_le_one hinner t.2.1 t.2.2 z.1
  have ht : 0 ≤ 1 - (t : ℝ) ∧ 1 - (t : ℝ) ≤ 1 := by
    constructor <;> linarith [t.2.1, t.2.2]
  constructor
  · change radialScale innerRadius t z.1 • z.1 ∈ Metric.closedBall 0 (2 * outerRadius)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hscale₀]
    have hznegative : ‖z.1‖ ≤ 2 * outerRadius := by
      simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.1
    exact (mul_le_of_le_one_left (norm_nonneg _) hscale₁).trans hznegative
  · change (1 - (t : ℝ)) • z.2 ∈ Metric.closedBall 0 outerRadius
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    have hzpositive : ‖z.2‖ ≤ outerRadius := by
      simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.2
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hzpositive

theorem innerRadius_le_norm_negative_of_mem_bufferedLowerHandlePiece
    {index coindex : ℕ} {innerRadius outerRadius : ℝ} (hinner : 0 < innerRadius)
    {z : HandleSpace index coindex}
    (hz : z ∈ bufferedLowerHandlePiece index coindex innerRadius outerRadius) :
    innerRadius ≤ ‖z.1‖ := by
  have hlower : -‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ -(innerRadius ^ 2) := hz.2
  nlinarith [sq_nonneg ‖z.2‖, norm_nonneg z.1]

theorem handlePairCollapse_mem_bufferedLowerHandlePiece
    {index coindex : ℕ} {innerRadius outerRadius : ℝ} (hinner : 0 < innerRadius)
    {t : Set.Icc (0 : ℝ) 1} {z : HandleSpace index coindex}
    (hz : z ∈ bufferedLowerHandlePiece index coindex innerRadius outerRadius) :
    handlePairCollapse innerRadius t z ∈
      bufferedLowerHandlePiece index coindex innerRadius outerRadius := by
  refine ⟨handlePairCollapse_mem_handleBlock_of_outer hinner hz.1, ?_⟩
  have hu := innerRadius_le_norm_negative_of_mem_bufferedLowerHandlePiece hinner hz
  have hscale₀ := radialScale_nonneg hinner t.2.1 t.2.2 z.1
  have ht : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
  have hnormNegative :
      ‖(handlePairCollapse innerRadius t z).1‖ =
        (1 - (t : ℝ)) * ‖z.1‖ + (t : ℝ) * innerRadius := by
    rw [handlePairCollapse, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale₀,
      radialScale_mul_norm_of_radius_le_norm hinner hu]
  have hnormPositive :
      ‖(handlePairCollapse innerRadius t z).2‖ = (1 - (t : ℝ)) * ‖z.2‖ := by
    rw [handlePairCollapse, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  have hbase : innerRadius ^ 2 ≤ ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 := by
    have hlower := hz.2
    change -‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ -(innerRadius ^ 2) at hlower
    have hneg := neg_le_neg hlower
    simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using hneg
  have hscaled :
      (1 - (t : ℝ)) ^ 2 * innerRadius ^ 2 ≤
        (1 - (t : ℝ)) ^ 2 * (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hbase (sq_nonneg (1 - (t : ℝ)))
  have hextra : 0 ≤ 2 * (1 - (t : ℝ)) * (t : ℝ) * innerRadius *
      (‖z.1‖ - innerRadius) := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht) t.2.1) hinner.le)
      (sub_nonneg.mpr hu)
  have hfinish :
      innerRadius ^ 2 ≤
        (1 - (t : ℝ)) ^ 2 * innerRadius ^ 2 +
          2 * (1 - (t : ℝ)) * (t : ℝ) * innerRadius * ‖z.1‖ +
          (t : ℝ) ^ 2 * innerRadius ^ 2 := by
    calc
      innerRadius ^ 2 ≤ innerRadius ^ 2 +
          2 * (1 - (t : ℝ)) * (t : ℝ) * innerRadius *
            (‖z.1‖ - innerRadius) := le_add_of_nonneg_right hextra
      _ = (1 - (t : ℝ)) ^ 2 * innerRadius ^ 2 +
          2 * (1 - (t : ℝ)) * (t : ℝ) * innerRadius * ‖z.1‖ +
          (t : ℝ) ^ 2 * innerRadius ^ 2 := by ring
  dsimp [bufferedLowerHandlePiece, lowerSublevel, standardQuadratic]
  rw [hnormNegative, hnormPositive]
  calc
    -(((1 - (t : ℝ)) * ‖z.1‖ + (t : ℝ) * innerRadius) ^ 2) +
        ((1 - (t : ℝ)) * ‖z.2‖) ^ 2 =
        -((1 - (t : ℝ)) ^ 2 * (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) +
          2 * (1 - (t : ℝ)) * (t : ℝ) * innerRadius * ‖z.1‖ +
          (t : ℝ) ^ 2 * innerRadius ^ 2) := by ring
    _ ≤ -((1 - (t : ℝ)) ^ 2 * innerRadius ^ 2 +
          2 * (1 - (t : ℝ)) * (t : ℝ) * innerRadius * ‖z.1‖ +
          (t : ℝ) ^ 2 * innerRadius ^ 2) := by linarith
    _ ≤ -(innerRadius ^ 2) := neg_le_neg hfinish

def bufferedHandlePairCollapse {index coindex : ℕ} (innerRadius : ℝ)
    (cutoff : HandleSpace index coindex → ℝ) (t : ℝ)
    (z : HandleSpace index coindex) : HandleSpace index coindex :=
  handlePairCollapse innerRadius (t * cutoff z) z

theorem continuous_bufferedHandlePairCollapse
    {index coindex : ℕ} {innerRadius : ℝ} (hinner : 0 < innerRadius)
    {cutoff : HandleSpace index coindex → ℝ} (hcutoff : Continuous cutoff) :
    Continuous (fun tz : ℝ × HandleSpace index coindex =>
      bufferedHandlePairCollapse innerRadius cutoff tz.1 tz.2) := by
  exact (continuous_handlePairCollapse (index := index) (coindex := coindex) hinner).comp
    ((continuous_fst.mul (hcutoff.comp continuous_snd)).prodMk continuous_snd)

theorem bufferedHandlePairCollapse_eq_self_of_cutoff_eq_zero
    {index coindex : ℕ} {innerRadius t : ℝ}
    {cutoff : HandleSpace index coindex → ℝ} {z : HandleSpace index coindex}
    (hz : cutoff z = 0) :
    bufferedHandlePairCollapse innerRadius cutoff t z = z := by
  simp [bufferedHandlePairCollapse, hz, handlePairCollapse, radialScale]

theorem bufferedHandlePairCollapse_mem_handleBlock
    {index coindex : ℕ} {innerRadius outerRadius : ℝ} (hinner : 0 < innerRadius)
    {cutoff : HandleSpace index coindex → ℝ}
    (hcutoff₀ : ∀ z, 0 ≤ cutoff z) (hcutoff₁ : ∀ z, cutoff z ≤ 1)
    {t : Set.Icc (0 : ℝ) 1} {z : HandleSpace index coindex}
    (hz : z ∈ handleBlock index coindex outerRadius) :
    bufferedHandlePairCollapse innerRadius cutoff t z ∈
      handleBlock index coindex outerRadius := by
  let effective : Set.Icc (0 : ℝ) 1 :=
    ⟨(t : ℝ) * cutoff z, mul_nonneg t.2.1 (hcutoff₀ z),
      by nlinarith [t.2.1, t.2.2, hcutoff₀ z, hcutoff₁ z]⟩
  exact handlePairCollapse_mem_handleBlock_of_outer hinner (t := effective) hz

theorem bufferedHandlePairCollapse_mem_lower
    {index coindex : ℕ} {innerRadius outerRadius : ℝ} (hinner : 0 < innerRadius)
    {cutoff : HandleSpace index coindex → ℝ}
    (hcutoff₀ : ∀ z, 0 ≤ cutoff z) (hcutoff₁ : ∀ z, cutoff z ≤ 1)
    {t : Set.Icc (0 : ℝ) 1} {z : HandleSpace index coindex}
    (hz : z ∈ bufferedLowerHandlePiece index coindex innerRadius outerRadius) :
    bufferedHandlePairCollapse innerRadius cutoff t z ∈
      bufferedLowerHandlePiece index coindex innerRadius outerRadius := by
  let effective : Set.Icc (0 : ℝ) 1 :=
    ⟨(t : ℝ) * cutoff z, mul_nonneg t.2.1 (hcutoff₀ z),
      by nlinarith [t.2.1, t.2.2, hcutoff₀ z, hcutoff₁ z]⟩
  exact handlePairCollapse_mem_bufferedLowerHandlePiece hinner (t := effective) hz

theorem bufferedHandlePairCollapse_endpoint_mem_coreDisk
    {index coindex : ℕ} {innerRadius : ℝ} (hinner : 0 < innerRadius)
    {cutoff : HandleSpace index coindex → ℝ} {z : HandleSpace index coindex}
    (hz : z ∈ handleBlock index coindex innerRadius) (hcutoff : cutoff z = 1) :
    bufferedHandlePairCollapse innerRadius cutoff 1 z ∈
      coreDisk index coindex innerRadius := by
  let z' : HandleBlockType index coindex innerRadius := ⟨z, hz⟩
  have hcore := (standardHandlePairDeformation index coindex innerRadius hinner).endpoint_mem_core z'
  have hcell : bufferedHandlePairCollapse innerRadius cutoff 1 z ∈
      cellCoreDisk index coindex innerRadius := by
    simpa [bufferedHandlePairCollapse, hcutoff, cellProjection] using hcore
  refine ⟨?_, hcell.2⟩
  have hnegative := hcell.1
  rw [Metric.mem_closedBall, dist_zero_right] at hnegative ⊢
  linarith [hinner]

theorem handlePairCollapse_eq_self_of_mem_cellCoreDisk
    {index coindex : ℕ} {radius : ℝ} (hradius : 0 < radius)
    (t : Set.Icc (0 : ℝ) 1) {z : HandleSpace index coindex}
    (hz : z ∈ cellCoreDisk index coindex radius) :
    handlePairCollapse radius t z = z := by
  have hznegative : ‖z.1‖ ≤ radius := by
    simpa [cellCoreDisk, Metric.mem_closedBall, dist_zero_right] using hz.1
  have hzpositive : z.2 = 0 := by simpa using hz.2
  apply Prod.ext
  · simp [handlePairCollapse, radialScale_eq_one_of_norm_le hradius hznegative]
  · simp [handlePairCollapse, hzpositive]

namespace LocalCellAttachmentAt

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M}

theorem pairHomeomorphism_mem_attaching_iff (attachment : LocalCellAttachmentAt I f x)
    (y : localHandleBlock attachment.normalForm attachment.radius) :
    (attachment.pairHomeomorphism y).1 ∈
        attachingRegion (morseIndex I f x)
          (Module.finrank ℝ E - morseIndex I f x) attachment.radius ↔
      y.1 ∈ localAttachingRegion attachment.normalForm attachment.radius := by
  constructor
  · intro hy
    refine ⟨attachment.normalForm.standardHandleCoordinates y.1, hy, ?_⟩
    exact attachment.normalForm.standardHandleCoordinates.left_inv
      (attachment.localBlock_subset_source y.2)
  · exact attachment.pairHomeomorphism_maps_attaching

def manifoldHandleBlock (attachment : LocalCellAttachmentAt I f x) : Set M :=
  (extChartAt I x).symm '' localHandleBlock attachment.normalForm attachment.radius

theorem localBlock_subset_chartTarget (attachment : LocalCellAttachmentAt I f x) :
    localHandleBlock attachment.normalForm attachment.radius ⊆ (extChartAt I x).target :=
  attachment.localBlock_subset_source.trans attachment.normalForm.source_subset_chart_target

theorem manifoldBlock_subset_chartSource (attachment : LocalCellAttachmentAt I f x) :
    manifoldHandleBlock attachment ⊆ (extChartAt I x).source := by
  rintro y ⟨v, hv, rfl⟩
  exact (extChartAt I x).symm.map_source (attachment.localBlock_subset_chartTarget hv)

noncomputable def manifoldChartHomeomorphism (attachment : LocalCellAttachmentAt I f x) :
    manifoldHandleBlock attachment ≃ₜ
      localHandleBlock attachment.normalForm attachment.radius where
  toFun y := ⟨extChartAt I x y.1, by
    rcases y.2 with ⟨v, hv, hy⟩
    rw [← hy]
    rw [(extChartAt I x).right_inv (attachment.localBlock_subset_chartTarget hv)]
    exact hv⟩
  invFun v := ⟨(extChartAt I x).symm v.1, ⟨v.1, v.2, rfl⟩⟩
  left_inv y := by
    apply Subtype.ext
    exact (extChartAt I x).left_inv (attachment.manifoldBlock_subset_chartSource y.2)
  right_inv v := by
    apply Subtype.ext
    exact (extChartAt I x).right_inv (attachment.localBlock_subset_chartTarget v.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuousOn_extChartAt x).mono attachment.manifoldBlock_subset_chartSource).restrict
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((continuousOn_extChartAt_symm x).mono attachment.localBlock_subset_chartTarget).restrict

noncomputable def manifoldPairHomeomorphism (attachment : LocalCellAttachmentAt I f x) :
    manifoldHandleBlock attachment ≃ₜ
      handleBlock (morseIndex I f x) (Module.finrank ℝ E - morseIndex I f x)
        attachment.radius :=
  attachment.manifoldChartHomeomorphism.trans attachment.pairHomeomorphism

@[simp]
theorem manifoldPairHomeomorphism_apply (attachment : LocalCellAttachmentAt I f x)
    (y : manifoldHandleBlock attachment) :
    (attachment.manifoldPairHomeomorphism y).1 =
      attachment.normalForm.standardHandleCoordinates (extChartAt I x y.1) := rfl

theorem normal_form_on_manifold_block (attachment : LocalCellAttachmentAt I f x)
    (y : manifoldHandleBlock attachment) :
    f y.1 = f x + standardQuadratic (attachment.manifoldPairHomeomorphism y).1 := by
  have hyChartSource := attachment.manifoldBlock_subset_chartSource y.2
  have hyLocal : extChartAt I x y.1 ∈
      localHandleBlock attachment.normalForm attachment.radius :=
    (attachment.manifoldChartHomeomorphism y).2
  have hyCoordinatesSource := attachment.localBlock_subset_source hyLocal
  have hnormal := attachment.normalForm.normal_form_handleCoordinates hyCoordinatesSource
  rw [(extChartAt I x).left_inv hyChartSource] at hnormal
  simpa using hnormal

def manifoldLowerHandlePiece (attachment : LocalCellAttachmentAt I f x) : Set M :=
  manifoldHandleBlock attachment ∩ {y | f y ≤ f x - attachment.radius ^ 2}

theorem manifoldPairHomeomorphism_mem_lower_iff
    (attachment : LocalCellAttachmentAt I f x)
    (y : manifoldHandleBlock attachment) :
    (attachment.manifoldPairHomeomorphism y).1 ∈
        lowerHandlePiece (morseIndex I f x)
          (Module.finrank ℝ E - morseIndex I f x) attachment.radius ↔
      y.1 ∈ manifoldLowerHandlePiece attachment := by
  simp only [lowerHandlePiece, lowerSublevel, manifoldLowerHandlePiece,
    Set.mem_inter_iff, Set.mem_setOf_eq]
  rw [attachment.normal_form_on_manifold_block y]
  simp only [y.2, (attachment.manifoldPairHomeomorphism y).2, true_and]
  constructor <;> intro h <;> linarith

theorem manifoldHandleBlock_upper_sublevel (attachment : LocalCellAttachmentAt I f x) :
    manifoldHandleBlock attachment ⊆ {y | f y ≤ f x + attachment.radius ^ 2} := by
  intro y hy
  let y' : manifoldHandleBlock attachment := ⟨y, hy⟩
  change f y ≤ f x + attachment.radius ^ 2
  rw [show f y = f x + standardQuadratic (attachment.manifoldPairHomeomorphism y').1 from
    attachment.normal_form_on_manifold_block y']
  gcongr
  exact standardQuadratic_le_upper attachment.radius_pos.le
    (attachment.manifoldPairHomeomorphism y').2

end LocalCellAttachmentAt

end MorseHandle

end

end Submission
