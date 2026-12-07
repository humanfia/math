-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LoopSpace/InjectivePathReparam.lean, DifferentialGeometry/Topology/PiecewiseLinear/SingularCrossingPrecomp.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedCellFields.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedCellCrossing.lean, DifferentialGeometry/Topology/PiecewiseLinear/SeamBoundaryHomotopy.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ResolvedCellNormal.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryWitnessDoors.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseReduction.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedCellPredicate.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundarySurgeryCellPredicate.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryWordWitnessOfCell.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseFromSource.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCandidatesOfCut.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseOfCut.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.LoopSpace.Rotation
import Submission.DG.Topology.PiecewiseLinear.SingularNormalForm
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.CutAndPaste
import Submission.DG.Topology.PiecewiseLinear.SingularCrossingLocality
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BoundaryWordWitness
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.CrossSeamTube
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchDeletion
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchInjection
import Mathlib.Topology.Subpath
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.CrossSeamResolvedCell

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LoopSpace/InjectivePathReparam.lean ======
section


noncomputable section

namespace Path.Homotopic

theorem of_injective_of_range_eq {X : Type*} [TopologicalSpace X] [T2Space X] {a b : X}
    {γ₁ γ₂ : Path a b} (hinj : Function.Injective γ₂)
    (hrange : Set.range γ₁ = Set.range γ₂) : γ₁.Homotopic γ₂ := by
  have hemb : Topology.IsEmbedding ⇑γ₂ := (γ₂.continuous.isClosedEmbedding hinj).toIsEmbedding
  have hmem : ∀ t : unitInterval, γ₁ t ∈ Set.range ⇑γ₂ := by
    intro t
    rw [← hrange]
    exact Set.mem_range_self t
  obtain ⟨φ, hcont, hzero, hone, happ⟩ :
      ∃ φ : unitInterval → unitInterval, Continuous φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
        ∀ t, γ₂ (φ t) = γ₁ t := by
    refine ⟨fun t => hemb.toHomeomorph.symm ⟨γ₁ t, hmem t⟩,
      hemb.toHomeomorph.symm.continuous.comp (γ₁.continuous.subtype_mk hmem), ?_, ?_, ?_⟩
    · change hemb.toHomeomorph.symm ⟨γ₁ 0, hmem 0⟩ = 0
      have hval : (⟨γ₁ 0, hmem 0⟩ : Set.range ⇑γ₂) = ⟨γ₂ 0, Set.mem_range_self 0⟩ :=
        Subtype.ext (γ₁.source.trans γ₂.source.symm)
      rw [hval]
      exact hemb.toHomeomorph_symm_apply 0
    · change hemb.toHomeomorph.symm ⟨γ₁ 1, hmem 1⟩ = 1
      have hval : (⟨γ₁ 1, hmem 1⟩ : Set.range ⇑γ₂) = ⟨γ₂ 1, Set.mem_range_self 1⟩ :=
        Subtype.ext (γ₁.target.trans γ₂.target.symm)
      rw [hval]
      exact hemb.toHomeomorph_symm_apply 1
    · intro t
      change γ₂ (hemb.toHomeomorph.symm ⟨γ₁ t, hmem t⟩) = γ₁ t
      obtain ⟨s, hs⟩ := hmem t
      have hval : (⟨γ₁ t, hmem t⟩ : Set.range ⇑γ₂) = ⟨γ₂ s, Set.mem_range_self s⟩ :=
        Subtype.ext hs.symm
      rw [hval, hemb.toHomeomorph_symm_apply s]
      exact hs
  have hre : γ₂.reparam φ hcont hzero hone = γ₁ := by
    ext t
    exact happ t
  have hhom : γ₂.Homotopic (γ₂.reparam φ hcont hzero hone) :=
    ⟨Path.Homotopy.reparam γ₂ φ hcont hzero hone⟩
  rw [hre] at hhom
  exact hhom.symm

theorem symm_of_injective_of_range_eq {X : Type*} [TopologicalSpace X] [T2Space X] {a b : X}
    {γ₁ : Path a b} {γ₂ : Path b a} (hinj : Function.Injective γ₂)
    (hrange : Set.range γ₁ = Set.range γ₂) : γ₁.Homotopic γ₂.symm := by
  have hsymm : Function.Injective γ₂.symm := by
    intro s t hst
    have h : γ₂ (unitInterval.symm s) = γ₂ (unitInterval.symm t) := hst
    exact unitInterval.symm_bijective.injective (hinj h)
  have hr : Set.range γ₁ = Set.range γ₂.symm := by
    rw [γ₂.symm_range]
    exact hrange
  exact of_injective_of_range_eq hsymm hr

theorem map_of_injective_of_range_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] {S : Set X} {a b : S} {γ₁ γ₂ : Path a b} {f : X → Y} (hf : Continuous f)
    (hinj : Function.Injective γ₂) (hrange : Set.range γ₁ = Set.range γ₂) :
    (γ₁.map (hf.comp continuous_subtype_val)).Homotopic
      (γ₂.map (hf.comp continuous_subtype_val)) := by
  exact (of_injective_of_range_eq hinj hrange).map ⟨fun s => f s, hf.comp continuous_subtype_val⟩

end Path.Homotopic

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] {x : X}

theorem pathToCircle_symm_apply (p : Path x x) (θ : loopCircle) :
    pathToCircle p.symm θ = pathToCircle p (-θ) := by
  obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective θ
  have hmem : (1 - (t : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [t.property.2], by linarith [t.property.1]⟩
  have hneg : -((t : ℝ) : loopCircle) = ((1 - (t : ℝ) : ℝ) : loopCircle) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]
  rw [hneg, pathToCircle_coe_eq_extend p hmem, pathToCircle_coe_eq_extend p.symm t.property]
  exact p.extend_symm_apply _

theorem pathToCircle_symm (p : Path x x) :
    pathToCircle p.symm = (pathToCircle p).comp ⟨fun θ => -θ, continuous_neg⟩ :=
  ContinuousMap.ext fun θ => pathToCircle_symm_apply p θ

def unitSegmentPath : Path (0 : ℝ) 1 where
  toFun t := (t : ℝ)
  continuous_toFun := continuous_subtype_val
  source' := rfl
  target' := rfl

def unitSegmentSquarePath : Path (0 : ℝ) 1 where
  toFun t := (t : ℝ) ^ 2
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

theorem unitSegmentPath_homotopic_unitSegmentSquarePath :
    unitSegmentPath.Homotopic unitSegmentSquarePath := by
  have hsq : ∀ t : unitInterval, (t : ℝ) ^ 2 ∈ unitInterval := fun t =>
    ⟨sq_nonneg _, by nlinarith [t.property.1, t.property.2]⟩
  have hcont : Continuous fun t : unitInterval => (⟨(t : ℝ) ^ 2, hsq t⟩ : unitInterval) := by
    fun_prop
  have hzero : (⟨((0 : unitInterval) : ℝ) ^ 2, hsq 0⟩ : unitInterval) = 0 :=
    Subtype.ext (by norm_num)
  have hone : (⟨((1 : unitInterval) : ℝ) ^ 2, hsq 1⟩ : unitInterval) = 1 :=
    Subtype.ext (by norm_num)
  have hrep : unitSegmentSquarePath =
      unitSegmentPath.reparam (fun t => ⟨(t : ℝ) ^ 2, hsq t⟩) hcont hzero hone := by
    ext t
    rfl
  have hrange : Set.range unitSegmentPath = Set.range unitSegmentSquarePath := by
    rw [hrep, Path.range_reparam]
  have hinj : Function.Injective unitSegmentSquarePath := by
    intro s t hst
    have hsquare : (s : ℝ) ^ 2 = (t : ℝ) ^ 2 := hst
    have hfac : ((s : ℝ) - (t : ℝ)) * ((s : ℝ) + (t : ℝ)) = 0 := by
      have h : ((s : ℝ) - (t : ℝ)) * ((s : ℝ) + (t : ℝ)) = (s : ℝ) ^ 2 - (t : ℝ) ^ 2 := by ring
      rw [h, hsquare, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Subtype.ext (by linarith)
    · exact Subtype.ext (by linarith [s.property.1, t.property.1])
  exact Path.Homotopic.of_injective_of_range_eq hinj hrange

theorem unitSegmentPath_ne_unitSegmentSquarePath :
    unitSegmentPath ≠ unitSegmentSquarePath := by
  intro hEq
  have hhalf : ((1 : ℝ) / 2) = ((1 : ℝ) / 2) ^ 2 :=
    congrArg (fun γ : Path (0 : ℝ) 1 => γ ⟨1 / 2, by norm_num, by norm_num⟩) hEq
  norm_num at hhalf

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/InjectivePathReparam.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SingularCrossingPrecomp.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem image_inter_preimage_of_bijOn {G E : Type*} {φ : G → E} {Q : Set G} {P A : Set E}
    (hφ : BijOn φ Q P) (hAP : A ⊆ P) : φ '' (Q ∩ φ ⁻¹' A) = A := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · intro y hy
    obtain ⟨x, hxQ, rfl⟩ := hφ.surjOn (hAP hy)
    exact ⟨x, ⟨hxQ, hy⟩, rfl⟩

variable {G E F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem isPLHomeomorphOn_comp_inter_preimage {φ : G → E} {Q : Set G} {P A : Set E}
    {f : E → F} (hφ : IsPLHomeomorphOn φ Q P) (hAP : A ⊆ P)
    (hfA : IsPLHomeomorphOn f A (f '' A)) :
    IsPLHomeomorphOn (f ∘ φ) (Q ∩ φ ⁻¹' A) (f '' A) := by
  have himg : φ '' (Q ∩ φ ⁻¹' A) = A := image_inter_preimage_of_bijOn hφ.bijOn hAP
  have hbijφ : BijOn φ (Q ∩ φ ⁻¹' A) A :=
    ⟨fun _ hx => hx.2, hφ.bijOn.injOn.mono inter_subset_left, himg.symm.subset⟩
  have hbij : BijOn (f ∘ φ) (Q ∩ φ ⁻¹' A) (f '' A) := hfA.bijOn.comp hbijφ
  refine ⟨hbij, hfA.isPiecewiseAffineOn.comp hφ.isPiecewiseAffineOn, ?_⟩
  have hmapsP : MapsTo (Function.invFunOn f A) (f '' A) P := fun w hw =>
    hAP (hfA.bijOn.surjOn.mapsTo_invFunOn hw)
  have hcomp := hφ.isPiecewiseAffineOn_invFunOn.comp hfA.isPiecewiseAffineOn_invFunOn
  have hset : f '' A ∩ Function.invFunOn f A ⁻¹' P = f '' A := inter_eq_left.mpr hmapsP
  rw [hset] at hcomp
  refine hcomp.congr ?_
  intro w hw
  have hwA : Function.invFunOn f A w ∈ A := hfA.bijOn.surjOn.mapsTo_invFunOn hw
  have hwf : f (Function.invFunOn f A w) = w := hfA.bijOn.invOn_invFunOn.2 hw
  have hmemQ : Function.invFunOn φ Q (Function.invFunOn f A w) ∈ Q :=
    hφ.bijOn.surjOn.mapsTo_invFunOn (hAP hwA)
  have hmemA : φ (Function.invFunOn φ Q (Function.invFunOn f A w)) = Function.invFunOn f A w :=
    hφ.bijOn.invOn_invFunOn.2 (hAP hwA)
  have hmem : Function.invFunOn φ Q (Function.invFunOn f A w) ∈ Q ∩ φ ⁻¹' A :=
    ⟨hmemQ, by rw [mem_preimage, hmemA]; exact hwA⟩
  refine hbij.injOn (hbij.surjOn.mapsTo_invFunOn hw) hmem ?_
  rw [hbij.invOn_invFunOn.2 hw]
  change w = f (φ (Function.invFunOn φ Q (Function.invFunOn f A w)))
  rw [hmemA, hwf]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem mem_nhdsWithin_inter_preimage {φ : G → E} {Q : Set G} {P A : Set E}
    (hφ : IsPLHomeomorphOn φ Q P) {a : E} (haP : a ∈ P) (hA : A ∈ 𝓝[P] a) :
    Q ∩ φ ⁻¹' A ∈ 𝓝[Q] Function.invFunOn φ Q a := by
  have hmem : Function.invFunOn φ Q a ∈ Q := hφ.bijOn.surjOn.mapsTo_invFunOn haP
  have hval : φ (Function.invFunOn φ Q a) = a := hφ.bijOn.invOn_invFunOn.2 haP
  have hcont : ContinuousWithinAt φ Q (Function.invFunOn φ Q a) :=
    hφ.isPiecewiseAffineOn.continuousOn _ hmem
  have htend := hcont.tendsto_nhdsWithin (t := P) hφ.bijOn.mapsTo
  rw [hval] at htend
  exact Filter.inter_mem self_mem_nhdsWithin (htend hA)

theorem HasPLDoubleCrossingAt.precomp_isPLHomeomorphOn {f : E → F} {P : Set E} {y : F}
    {φ : G → E} {Q : Set G} (hD : HasPLDoubleCrossingAt f P y)
    (hφ : IsPLHomeomorphOn φ Q P) : HasPLDoubleCrossingAt (f ∘ φ) Q y := by
  obtain ⟨a, b, A, B, ha, hb, hfa, hfb, hAP, hBP, hdis, hA, hB, hfA, hfB, hcross, hcover⟩ := hD
  refine ⟨Function.invFunOn φ Q a, Function.invFunOn φ Q b, Q ∩ φ ⁻¹' A, Q ∩ φ ⁻¹' B, ?_, ?_,
    ?_, ?_, inter_subset_left, inter_subset_left, ?_,
    mem_nhdsWithin_inter_preimage hφ (hAP ha) hA, mem_nhdsWithin_inter_preimage hφ (hBP hb) hB,
    ?_, ?_, ?_, ?_⟩
  · exact ⟨hφ.bijOn.surjOn.mapsTo_invFunOn (hAP ha),
      by rw [mem_preimage, hφ.bijOn.invOn_invFunOn.2 (hAP ha)]; exact ha⟩
  · exact ⟨hφ.bijOn.surjOn.mapsTo_invFunOn (hBP hb),
      by rw [mem_preimage, hφ.bijOn.invOn_invFunOn.2 (hBP hb)]; exact hb⟩
  · change f (φ (Function.invFunOn φ Q a)) = y
    rw [hφ.bijOn.invOn_invFunOn.2 (hAP ha)]
    exact hfa
  · change f (φ (Function.invFunOn φ Q b)) = y
    rw [hφ.bijOn.invOn_invFunOn.2 (hBP hb)]
    exact hfb
  · exact Disjoint.mono inter_subset_right inter_subset_right
      (hdis.preimage φ)
  · have h := isPLHomeomorphOn_comp_inter_preimage hφ hAP hfA
    rwa [show (f ∘ φ) '' (Q ∩ φ ⁻¹' A) = f '' A from by
      rw [image_comp, image_inter_preimage_of_bijOn hφ.bijOn hAP]]
  · have h := isPLHomeomorphOn_comp_inter_preimage hφ hBP hfB
    rwa [show (f ∘ φ) '' (Q ∩ φ ⁻¹' B) = f '' B from by
      rw [image_comp, image_inter_preimage_of_bijOn hφ.bijOn hBP]]
  · rw [image_comp, image_inter_preimage_of_bijOn hφ.bijOn hAP, image_comp,
      image_inter_preimage_of_bijOn hφ.bijOn hBP]
    exact hcross
  · filter_upwards [hcover] with z hz x hx
    have hxQ : x ∈ Q := hx.1
    have hφx : φ x ∈ P ∩ f ⁻¹' {z} := ⟨hφ.bijOn.mapsTo hxQ, hx.2⟩
    rcases hz hφx with hmem | hmem
    · exact Or.inl ⟨hxQ, hmem⟩
    · exact Or.inr ⟨hxQ, hmem⟩

theorem HasPLBoundaryDoubleCrossingAt.precomp_isPLHomeomorphOn {f : E → F} {P : Set E}
    {Mb : Set F} {y : F} {φ : G → E} {Q : Set G}
    (hD : HasPLBoundaryDoubleCrossingAt f P Mb y) (hφ : IsPLHomeomorphOn φ Q P) :
    HasPLBoundaryDoubleCrossingAt (f ∘ φ) Q Mb y := by
  obtain ⟨a, b, A, B, ha, hb, hfa, hfb, hAP, hBP, hdis, hA, hB, hfA, hfB, hcross, hcover⟩ := hD
  refine ⟨Function.invFunOn φ Q a, Function.invFunOn φ Q b, Q ∩ φ ⁻¹' A, Q ∩ φ ⁻¹' B, ?_, ?_,
    ?_, ?_, inter_subset_left, inter_subset_left, ?_,
    mem_nhdsWithin_inter_preimage hφ (hAP ha) hA, mem_nhdsWithin_inter_preimage hφ (hBP hb) hB,
    ?_, ?_, ?_, ?_⟩
  · exact ⟨hφ.bijOn.surjOn.mapsTo_invFunOn (hAP ha),
      by rw [mem_preimage, hφ.bijOn.invOn_invFunOn.2 (hAP ha)]; exact ha⟩
  · exact ⟨hφ.bijOn.surjOn.mapsTo_invFunOn (hBP hb),
      by rw [mem_preimage, hφ.bijOn.invOn_invFunOn.2 (hBP hb)]; exact hb⟩
  · change f (φ (Function.invFunOn φ Q a)) = y
    rw [hφ.bijOn.invOn_invFunOn.2 (hAP ha)]
    exact hfa
  · change f (φ (Function.invFunOn φ Q b)) = y
    rw [hφ.bijOn.invOn_invFunOn.2 (hBP hb)]
    exact hfb
  · exact Disjoint.mono inter_subset_right inter_subset_right
      (hdis.preimage φ)
  · have h := isPLHomeomorphOn_comp_inter_preimage hφ hAP hfA
    rwa [show (f ∘ φ) '' (Q ∩ φ ⁻¹' A) = f '' A from by
      rw [image_comp, image_inter_preimage_of_bijOn hφ.bijOn hAP]]
  · have h := isPLHomeomorphOn_comp_inter_preimage hφ hBP hfB
    rwa [show (f ∘ φ) '' (Q ∩ φ ⁻¹' B) = f '' B from by
      rw [image_comp, image_inter_preimage_of_bijOn hφ.bijOn hBP]]
  · rw [image_comp, image_inter_preimage_of_bijOn hφ.bijOn hAP, image_comp,
      image_inter_preimage_of_bijOn hφ.bijOn hBP]
    exact hcross
  · filter_upwards [hcover] with z hz x hx
    have hxQ : x ∈ Q := hx.1
    have hφx : φ x ∈ P ∩ f ⁻¹' {z} := ⟨hφ.bijOn.mapsTo hxQ, hx.2⟩
    rcases hz hφx with hmem | hmem
    · exact Or.inl ⟨hxQ, hmem⟩
    · exact Or.inr ⟨hxQ, hmem⟩

theorem HasPLNormalDoubleCrossingAt.precomp_isPLHomeomorphOn {f : E → F} {P : Set E}
    {Bd : Set F} {y : F} {φ : G → E} {Q : Set G}
    (hD : HasPLNormalDoubleCrossingAt f P Bd y) (hφ : IsPLHomeomorphOn φ Q P) :
    HasPLNormalDoubleCrossingAt (f ∘ φ) Q Bd y := by
  rcases hD with ⟨hyB, Mb, hcross⟩ | ⟨hyB, hcross⟩
  · exact Or.inl ⟨hyB, Mb, hcross.precomp_isPLHomeomorphOn hφ⟩
  · exact Or.inr ⟨hyB, hcross.precomp_isPLHomeomorphOn hφ⟩

omit [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem mem_nhdsWithin_inter_preimage_of_bijOn {φ : G → E} {Q : Set G} {P A : Set E}
    (hbij : BijOn φ Q P) (hcont : ContinuousOn φ Q) {a : E} (haP : a ∈ P)
    (hA : A ∈ 𝓝[P] a) : Q ∩ φ ⁻¹' A ∈ 𝓝[Q] Function.invFunOn φ Q a := by
  have hmem : Function.invFunOn φ Q a ∈ Q := hbij.surjOn.mapsTo_invFunOn haP
  have hval : φ (Function.invFunOn φ Q a) = a := hbij.invOn_invFunOn.2 haP
  have htend := (hcont _ hmem).tendsto_nhdsWithin (t := P) hbij.mapsTo
  rw [hval] at htend
  exact Filter.inter_mem self_mem_nhdsWithin (htend hA)

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem inter_preimage_eq_of_mapsTo_back {φ : G → E} {Q QBig : Set G} {P A : Set E}
    (hQ : Q ⊆ QBig) (hAP : A ⊆ P) (hback : ∀ x ∈ QBig, φ x ∈ P → x ∈ Q) :
    QBig ∩ φ ⁻¹' A = Q ∩ φ ⁻¹' A := by
  apply Subset.antisymm
  · rintro x ⟨hxB, hxA⟩
    exact ⟨hback x hxB (hAP hxA), hxA⟩
  · rintro x ⟨hxQ, hxA⟩
    exact ⟨hQ hxQ, hxA⟩

theorem HasPLDoubleCrossingAt.precomp_bijOn_of_isPLHomeomorphOn {f : E → F} {P PBig : Set E}
    {y : F} {φ : G → E} {Q QBig : Set G} (hD : HasPLDoubleCrossingAt f P y)
    (hφ : IsPLHomeomorphOn φ QBig PBig) (hbij : BijOn φ Q P) (hQ : Q ⊆ QBig) (hP : P ⊆ PBig)
    (hback : ∀ x ∈ QBig, φ x ∈ P → x ∈ Q) :
    HasPLDoubleCrossingAt (f ∘ φ) Q y := by
  obtain ⟨a, b, A, B, ha, hb, hfa, hfb, hAP, hBP, hdis, hA, hB, hfA, hfB, hcross, hcover⟩ := hD
  have hcont : ContinuousOn φ Q := hφ.isPiecewiseAffineOn.continuousOn.mono hQ
  have hsetA : QBig ∩ φ ⁻¹' A = Q ∩ φ ⁻¹' A := inter_preimage_eq_of_mapsTo_back hQ hAP hback
  have hsetB : QBig ∩ φ ⁻¹' B = Q ∩ φ ⁻¹' B := inter_preimage_eq_of_mapsTo_back hQ hBP hback
  have himgA : (f ∘ φ) '' (Q ∩ φ ⁻¹' A) = f '' A := by
    rw [image_comp, image_inter_preimage_of_bijOn hbij hAP]
  have himgB : (f ∘ φ) '' (Q ∩ φ ⁻¹' B) = f '' B := by
    rw [image_comp, image_inter_preimage_of_bijOn hbij hBP]
  refine ⟨Function.invFunOn φ Q a, Function.invFunOn φ Q b, Q ∩ φ ⁻¹' A, Q ∩ φ ⁻¹' B, ?_, ?_,
    ?_, ?_, inter_subset_left, inter_subset_left, ?_,
    mem_nhdsWithin_inter_preimage_of_bijOn hbij hcont (hAP ha) hA,
    mem_nhdsWithin_inter_preimage_of_bijOn hbij hcont (hBP hb) hB, ?_, ?_, ?_, ?_⟩
  · exact ⟨hbij.surjOn.mapsTo_invFunOn (hAP ha),
      by rw [mem_preimage, hbij.invOn_invFunOn.2 (hAP ha)]; exact ha⟩
  · exact ⟨hbij.surjOn.mapsTo_invFunOn (hBP hb),
      by rw [mem_preimage, hbij.invOn_invFunOn.2 (hBP hb)]; exact hb⟩
  · change f (φ (Function.invFunOn φ Q a)) = y
    rw [hbij.invOn_invFunOn.2 (hAP ha)]
    exact hfa
  · change f (φ (Function.invFunOn φ Q b)) = y
    rw [hbij.invOn_invFunOn.2 (hBP hb)]
    exact hfb
  · exact Disjoint.mono inter_subset_right inter_subset_right (hdis.preimage φ)
  · rw [himgA, ← hsetA]
    exact isPLHomeomorphOn_comp_inter_preimage hφ (hAP.trans hP) hfA
  · rw [himgB, ← hsetB]
    exact isPLHomeomorphOn_comp_inter_preimage hφ (hBP.trans hP) hfB
  · rw [himgA, himgB]
    exact hcross
  · filter_upwards [hcover] with z hz x hx
    have hxQ : x ∈ Q := hx.1
    have hφx : φ x ∈ P ∩ f ⁻¹' {z} := ⟨hbij.mapsTo hxQ, hx.2⟩
    rcases hz hφx with hmem | hmem
    · exact Or.inl ⟨hxQ, hmem⟩
    · exact Or.inr ⟨hxQ, hmem⟩

theorem HasPLBoundaryDoubleCrossingAt.precomp_bijOn_of_isPLHomeomorphOn {f : E → F}
    {P PBig : Set E} {Mb : Set F} {y : F} {φ : G → E} {Q QBig : Set G}
    (hD : HasPLBoundaryDoubleCrossingAt f P Mb y)
    (hφ : IsPLHomeomorphOn φ QBig PBig) (hbij : BijOn φ Q P) (hQ : Q ⊆ QBig) (hP : P ⊆ PBig)
    (hback : ∀ x ∈ QBig, φ x ∈ P → x ∈ Q) :
    HasPLBoundaryDoubleCrossingAt (f ∘ φ) Q Mb y := by
  obtain ⟨a, b, A, B, ha, hb, hfa, hfb, hAP, hBP, hdis, hA, hB, hfA, hfB, hcross, hcover⟩ := hD
  have hcont : ContinuousOn φ Q := hφ.isPiecewiseAffineOn.continuousOn.mono hQ
  have hsetA : QBig ∩ φ ⁻¹' A = Q ∩ φ ⁻¹' A := inter_preimage_eq_of_mapsTo_back hQ hAP hback
  have hsetB : QBig ∩ φ ⁻¹' B = Q ∩ φ ⁻¹' B := inter_preimage_eq_of_mapsTo_back hQ hBP hback
  have himgA : (f ∘ φ) '' (Q ∩ φ ⁻¹' A) = f '' A := by
    rw [image_comp, image_inter_preimage_of_bijOn hbij hAP]
  have himgB : (f ∘ φ) '' (Q ∩ φ ⁻¹' B) = f '' B := by
    rw [image_comp, image_inter_preimage_of_bijOn hbij hBP]
  refine ⟨Function.invFunOn φ Q a, Function.invFunOn φ Q b, Q ∩ φ ⁻¹' A, Q ∩ φ ⁻¹' B, ?_, ?_,
    ?_, ?_, inter_subset_left, inter_subset_left, ?_,
    mem_nhdsWithin_inter_preimage_of_bijOn hbij hcont (hAP ha) hA,
    mem_nhdsWithin_inter_preimage_of_bijOn hbij hcont (hBP hb) hB, ?_, ?_, ?_, ?_⟩
  · exact ⟨hbij.surjOn.mapsTo_invFunOn (hAP ha),
      by rw [mem_preimage, hbij.invOn_invFunOn.2 (hAP ha)]; exact ha⟩
  · exact ⟨hbij.surjOn.mapsTo_invFunOn (hBP hb),
      by rw [mem_preimage, hbij.invOn_invFunOn.2 (hBP hb)]; exact hb⟩
  · change f (φ (Function.invFunOn φ Q a)) = y
    rw [hbij.invOn_invFunOn.2 (hAP ha)]
    exact hfa
  · change f (φ (Function.invFunOn φ Q b)) = y
    rw [hbij.invOn_invFunOn.2 (hBP hb)]
    exact hfb
  · exact Disjoint.mono inter_subset_right inter_subset_right (hdis.preimage φ)
  · rw [himgA, ← hsetA]
    exact isPLHomeomorphOn_comp_inter_preimage hφ (hAP.trans hP) hfA
  · rw [himgB, ← hsetB]
    exact isPLHomeomorphOn_comp_inter_preimage hφ (hBP.trans hP) hfB
  · rw [himgA, himgB]
    exact hcross
  · filter_upwards [hcover] with z hz x hx
    have hxQ : x ∈ Q := hx.1
    have hφx : φ x ∈ P ∩ f ⁻¹' {z} := ⟨hbij.mapsTo hxQ, hx.2⟩
    rcases hz hφx with hmem | hmem
    · exact Or.inl ⟨hxQ, hmem⟩
    · exact Or.inr ⟨hxQ, hmem⟩

theorem HasPLNormalDoubleCrossingAt.precomp_bijOn_of_isPLHomeomorphOn {f : E → F}
    {P PBig : Set E} {Bd : Set F} {y : F} {φ : G → E} {Q QBig : Set G}
    (hD : HasPLNormalDoubleCrossingAt f P Bd y)
    (hφ : IsPLHomeomorphOn φ QBig PBig) (hbij : BijOn φ Q P) (hQ : Q ⊆ QBig) (hP : P ⊆ PBig)
    (hback : ∀ x ∈ QBig, φ x ∈ P → x ∈ Q) :
    HasPLNormalDoubleCrossingAt (f ∘ φ) Q Bd y := by
  rcases hD with ⟨hyB, Mb, hcross⟩ | ⟨hyB, hcross⟩
  · exact Or.inl ⟨hyB, Mb, hcross.precomp_bijOn_of_isPLHomeomorphOn hφ hbij hQ hP hback⟩
  · exact Or.inr ⟨hyB, hcross.precomp_bijOn_of_isPLHomeomorphOn hφ hbij hQ hP hback⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SingularCrossingPrecomp.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedCellFields.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

open Classical in
noncomputable def crossRegluedPullback (P' P : Set (EuclideanSpace ℝ (Fin 2)))
    (h f₁ f₂ f₃ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x => if x ∈ P' then (if h x ∈ P then f₁ (h x) else f₂ (h x)) else f₃ x

section Values

variable {P P' : Set (EuclideanSpace ℝ (Fin 2))}
  {h f₁ f₂ f₃ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {x : EuclideanSpace ℝ (Fin 2)}

open Classical in
theorem crossRegluedPullback_eq_left (hx : x ∈ P') (hhx : h x ∈ P) :
    crossRegluedPullback P' P h f₁ f₂ f₃ x = f₁ (h x) := by
  change (if x ∈ P' then (if h x ∈ P then f₁ (h x) else f₂ (h x)) else f₃ x) = f₁ (h x)
  rw [ite_eq_left hx, ite_eq_left hhx]

open Classical in
theorem crossRegluedPullback_eq_middle (hx : x ∈ P') (hhx : h x ∉ P) :
    crossRegluedPullback P' P h f₁ f₂ f₃ x = f₂ (h x) := by
  change (if x ∈ P' then (if h x ∈ P then f₁ (h x) else f₂ (h x)) else f₃ x) = f₂ (h x)
  rw [ite_eq_left hx, ite_eq_right hhx]

open Classical in
theorem crossRegluedPullback_eq_right (hx : x ∉ P') :
    crossRegluedPullback P' P h f₁ f₂ f₃ x = f₃ x := by
  change (if x ∈ P' then (if h x ∈ P then f₁ (h x) else f₂ (h x)) else f₃ x) = f₃ x
  rw [ite_eq_right hx]

end Values

theorem injOn_of_forall_exists_partner {X Y : Type*} (φ : X → Y) {R S : Set X} (hSR : S ⊆ R)
    (hfiber : ∀ y, (R ∩ φ ⁻¹' {y}).encard ≤ 2)
    (hpartner : ∀ v ∈ S, ∃ w ∈ R, w ∉ S ∧ φ w = φ v) : InjOn φ S := by
  classical
  intro v₁ h₁ v₂ h₂ hv
  by_contra hne
  obtain ⟨w, hwR, hwS, hwv⟩ := hpartner v₁ h₁
  have hfib := fiber_eq_pair_of_encard_le_two φ R (hSR h₁) (hSR h₂) hne rfl hv.symm
    (hfiber (φ v₁))
  have hwmem : w ∈ R ∩ φ ⁻¹' {φ v₁} := ⟨hwR, hwv⟩
  rw [hfib] at hwmem
  simp only [mem_insert_iff, mem_singleton_iff] at hwmem
  rcases hwmem with rfl | rfl
  · exact hwS h₁
  · exact hwS h₂

section CrossReglued

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D H G : SingularTwoCell M} {BdM B : Set M}
  {A C U₁ U₂ U₃ P Q P' Q' A' : Set (EuclideanSpace ℝ (Fin 2))}
  {g f₁ f₂ h f₃ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

theorem apply_crossReglued_left (hH₁ : EqOn H (D ∘ f₁) P) (hGH : EqOn G (H ∘ h) P')
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ P') (hhx : h x ∈ P) :
    ⇑G x = ⇑D (f₁ (h x)) := by
  have h₁ : ⇑G x = ⇑H (h x) := hGH hx
  have h₂ : ⇑H (h x) = ⇑D (f₁ (h x)) := hH₁ hhx
  rw [h₁, h₂]

theorem apply_crossReglued_middle (hH₂ : EqOn H (D ∘ f₂) Q) (hGH : EqOn G (H ∘ h) P')
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ P') (hhx : h x ∈ Q) :
    ⇑G x = ⇑D (f₂ (h x)) := by
  have h₁ : ⇑G x = ⇑H (h x) := hGH hx
  have h₂ : ⇑H (h x) = ⇑D (f₂ (h x)) := hH₂ hhx
  rw [h₁, h₂]

theorem apply_crossReglued_right (hG₃ : EqOn G (D ∘ f₃) Q')
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Q') : ⇑G x = ⇑D (f₃ x) := hG₃ hx

theorem mapsTo_crossRegluedPullback (hdomains : U₁ ∪ U₂ ∪ U₃ = D.domain)
    (hHdomain : H.domain = P ∪ Q) (hf₁ : IsPLHomeomorphOn f₁ P U₁)
    (hf₂ : IsPLHomeomorphOn f₂ Q U₂) (hGdomain : G.domain = P' ∪ Q')
    (hh : IsPLHomeomorphOn h P' H.domain) (hf₃ : IsPLHomeomorphOn f₃ Q' U₃) :
    MapsTo (crossRegluedPullback P' P h f₁ f₂ f₃) G.domain D.domain := by
  intro x hx
  rw [hGdomain] at hx
  by_cases hxP' : x ∈ P'
  · have hhx : h x ∈ P ∪ Q := by
      rw [← hHdomain]
      exact hh.bijOn.mapsTo hxP'
    by_cases hhxP : h x ∈ P
    · rw [crossRegluedPullback_eq_left hxP' hhxP, ← hdomains]
      exact Or.inl (Or.inl (hf₁.bijOn.mapsTo hhxP))
    · rw [crossRegluedPullback_eq_middle hxP' hhxP, ← hdomains]
      exact Or.inl (Or.inr (hf₂.bijOn.mapsTo (hhx.resolve_left hhxP)))
  · rw [crossRegluedPullback_eq_right hxP', ← hdomains]
    exact Or.inr (hf₃.bijOn.mapsTo (hx.resolve_left hxP'))

theorem map_crossRegluedPullback (hHdomain : H.domain = P ∪ Q) (hH₁ : EqOn H (D ∘ f₁) P)
    (hH₂ : EqOn H (D ∘ f₂) Q) (hGdomain : G.domain = P' ∪ Q')
    (hh : IsPLHomeomorphOn h P' H.domain) (hGH : EqOn G (H ∘ h) P')
    (hG₃ : EqOn G (D ∘ f₃) Q') :
    ∀ x ∈ G.domain, ⇑D (crossRegluedPullback P' P h f₁ f₂ f₃ x) = ⇑G x := by
  intro x hx
  rw [hGdomain] at hx
  by_cases hxP' : x ∈ P'
  · have hhx : h x ∈ P ∪ Q := by
      rw [← hHdomain]
      exact hh.bijOn.mapsTo hxP'
    by_cases hhxP : h x ∈ P
    · rw [crossRegluedPullback_eq_left hxP' hhxP]
      exact (apply_crossReglued_left hH₁ hGH hxP' hhxP).symm
    · rw [crossRegluedPullback_eq_middle hxP' hhxP]
      exact (apply_crossReglued_middle hH₂ hGH hxP' (hhx.resolve_left hhxP)).symm
  · rw [crossRegluedPullback_eq_right hxP']
    exact (apply_crossReglued_right hG₃ (hx.resolve_left hxP')).symm

theorem crossRegluedPullback_notMem_crosscut (hAC : Disjoint A C) (hinter₁₂ : U₁ ∩ U₂ = A)
    (hinter₂₃ : U₂ ∩ U₃ = C) (hHdomain : H.domain = P ∪ Q) (hf₁ : IsPLHomeomorphOn f₁ P U₁)
    (hf₂ : IsPLHomeomorphOn f₂ Q U₂) (hf₂seam : f₂ '' (P ∩ Q) = C)
    (hGdomain : G.domain = P' ∪ Q') (hh : IsPLHomeomorphOn h P' H.domain)
    (hf₃ : IsPLHomeomorphOn f₃ Q' U₃) (hf₃seam : f₃ '' (P' ∩ Q') = C) :
    ∀ x ∈ G.domain, crossRegluedPullback P' P h f₁ f₂ f₃ x ∉ C := by
  intro x hx
  have hCU₂ : C ⊆ U₂ := fun w hw => (hinter₂₃.symm.subset hw).1
  rw [hGdomain] at hx
  by_cases hxP' : x ∈ P'
  · have hhx : h x ∈ P ∪ Q := by
      rw [← hHdomain]
      exact hh.bijOn.mapsTo hxP'
    by_cases hhxP : h x ∈ P
    · rw [crossRegluedPullback_eq_left hxP' hhxP]
      intro hmem
      exact Set.disjoint_left.mp hAC
        (hinter₁₂.subset ⟨hf₁.bijOn.mapsTo hhxP, hCU₂ hmem⟩) hmem
    · rw [crossRegluedPullback_eq_middle hxP' hhxP]
      intro hmem
      have hhxQ : h x ∈ Q := hhx.resolve_left hhxP
      rw [← hf₂seam] at hmem
      exact hhxP ((hf₂.bijOn.injOn.mem_image_iff inter_subset_right hhxQ).mp hmem).1
  · rw [crossRegluedPullback_eq_right hxP']
    intro hmem
    have hxQ' : x ∈ Q' := hx.resolve_left hxP'
    rw [← hf₃seam] at hmem
    exact hxP' ((hf₃.bijOn.injOn.mem_image_iff inter_subset_right hxQ').mp hmem).1

theorem eq_of_crossRegluedPullback_eq_of_mem_iff (hinter₂₃ : U₂ ∩ U₃ = C)
    (hHdomain : H.domain = P ∪ Q) (hf₁ : IsPLHomeomorphOn f₁ P U₁)
    (hf₂ : IsPLHomeomorphOn f₂ Q U₂) (hf₂seam : f₂ '' (P ∩ Q) = C)
    (hGdomain : G.domain = P' ∪ Q') (hh : IsPLHomeomorphOn h P' H.domain)
    (hf₃ : IsPLHomeomorphOn f₃ Q' U₃) {x x' : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ G.domain) (hx' : x' ∈ G.domain)
    (hmode : (x ∈ P' ∧ h x ∈ P) ↔ (x' ∈ P' ∧ h x' ∈ P))
    (hk : crossRegluedPullback P' P h f₁ f₂ f₃ x =
      crossRegluedPullback P' P h f₁ f₂ f₃ x') : x = x' := by
  have hxu : x ∈ P' ∪ Q' := by rw [← hGdomain]; exact hx
  have hx'u : x' ∈ P' ∪ Q' := by rw [← hGdomain]; exact hx'
  have hsheet : ∀ {u : EuclideanSpace ℝ (Fin 2)}, u ∈ P' → h u ∉ P → h u ∈ Q := by
    intro u hu hhu
    have hmem : h u ∈ P ∪ Q := by
      rw [← hHdomain]
      exact hh.bijOn.mapsTo hu
    exact hmem.resolve_left hhu
  have key : ∀ u u' : EuclideanSpace ℝ (Fin 2), u ∈ P' → h u ∉ P → u' ∈ Q' → u' ∉ P' →
      crossRegluedPullback P' P h f₁ f₂ f₃ u ≠ crossRegluedPullback P' P h f₁ f₂ f₃ u' := by
    intro u u' huP' huhP hu'Q' hu'P' hcontra
    rw [crossRegluedPullback_eq_middle huP' huhP, crossRegluedPullback_eq_right hu'P'] at hcontra
    have huhQ : h u ∈ Q := hsheet huP' huhP
    have hmem : f₂ (h u) ∈ C := by
      rw [← hinter₂₃]
      refine ⟨hf₂.bijOn.mapsTo huhQ, ?_⟩
      rw [hcontra]
      exact hf₃.bijOn.mapsTo hu'Q'
    rw [← hf₂seam] at hmem
    exact huhP ((hf₂.bijOn.injOn.mem_image_iff inter_subset_right huhQ).mp hmem).1
  by_cases hxmode : x ∈ P' ∧ h x ∈ P
  · have hx'mode := hmode.mp hxmode
    rw [crossRegluedPullback_eq_left hxmode.1 hxmode.2,
      crossRegluedPullback_eq_left hx'mode.1 hx'mode.2] at hk
    exact hh.bijOn.injOn hxmode.1 hx'mode.1 (hf₁.bijOn.injOn hxmode.2 hx'mode.2 hk)
  · have hx'mode : ¬(x' ∈ P' ∧ h x' ∈ P) := fun hc => hxmode (hmode.mpr hc)
    by_cases hxP' : x ∈ P'
    · have hxhP : h x ∉ P := fun hc => hxmode ⟨hxP', hc⟩
      by_cases hx'P' : x' ∈ P'
      · have hx'hP : h x' ∉ P := fun hc => hx'mode ⟨hx'P', hc⟩
        rw [crossRegluedPullback_eq_middle hxP' hxhP,
          crossRegluedPullback_eq_middle hx'P' hx'hP] at hk
        exact hh.bijOn.injOn hxP' hx'P'
          (hf₂.bijOn.injOn (hsheet hxP' hxhP) (hsheet hx'P' hx'hP) hk)
      · exact absurd hk (key x x' hxP' hxhP (hx'u.resolve_left hx'P') hx'P')
    · by_cases hx'P' : x' ∈ P'
      · have hx'hP : h x' ∉ P := fun hc => hx'mode ⟨hx'P', hc⟩
        exact absurd hk.symm (key x' x hx'P' hx'hP (hxu.resolve_left hxP') hxP')
      · rw [crossRegluedPullback_eq_right hxP', crossRegluedPullback_eq_right hx'P'] at hk
        exact hf₃.bijOn.injOn (hxu.resolve_left hxP') (hx'u.resolve_left hx'P') hk

theorem eq_of_crossRegluedPullback_eq_of_notMem (hinter₁₂ : U₁ ∩ U₂ = A)
    (hinter₂₃ : U₂ ∩ U₃ = C) (hdisjoint₁₃ : Disjoint U₁ U₃) (hHdomain : H.domain = P ∪ Q)
    (hf₁ : IsPLHomeomorphOn f₁ P U₁) (hf₂ : IsPLHomeomorphOn f₂ Q U₂)
    (hf₂seam : f₂ '' (P ∩ Q) = C) (hGdomain : G.domain = P' ∪ Q')
    (hh : IsPLHomeomorphOn h P' H.domain) (hf₃ : IsPLHomeomorphOn f₃ Q' U₃)
    {x x' : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ G.domain) (hx' : x' ∈ G.domain)
    (hk : crossRegluedPullback P' P h f₁ f₂ f₃ x = crossRegluedPullback P' P h f₁ f₂ f₃ x')
    (hnot : crossRegluedPullback P' P h f₁ f₂ f₃ x ∉ A) : x = x' := by
  have hxu : x ∈ P' ∪ Q' := by rw [← hGdomain]; exact hx
  have hx'u : x' ∈ P' ∪ Q' := by rw [← hGdomain]; exact hx'
  have hmem₁ : ∀ {u : EuclideanSpace ℝ (Fin 2)}, u ∈ P' → h u ∈ P →
      crossRegluedPullback P' P h f₁ f₂ f₃ u ∈ U₁ := by
    intro u hu hhu
    rw [crossRegluedPullback_eq_left hu hhu]
    exact hf₁.bijOn.mapsTo hhu
  have hmem₂ : ∀ {u : EuclideanSpace ℝ (Fin 2)}, u ∈ P' ∪ Q' → ¬(u ∈ P' ∧ h u ∈ P) →
      crossRegluedPullback P' P h f₁ f₂ f₃ u ∈ U₂ ∪ U₃ := by
    intro u hu hnu
    by_cases huP' : u ∈ P'
    · have hhu : h u ∉ P := fun hc => hnu ⟨huP', hc⟩
      have hhuQ : h u ∈ Q := by
        have hmem : h u ∈ P ∪ Q := by
          rw [← hHdomain]
          exact hh.bijOn.mapsTo huP'
        exact hmem.resolve_left hhu
      rw [crossRegluedPullback_eq_middle huP' hhu]
      exact Or.inl (hf₂.bijOn.mapsTo hhuQ)
    · rw [crossRegluedPullback_eq_right huP']
      exact Or.inr (hf₃.bijOn.mapsTo (hu.resolve_left huP'))
  have hclash : ∀ {u v : EuclideanSpace ℝ (Fin 2)},
      crossRegluedPullback P' P h f₁ f₂ f₃ u ∈ U₁ →
      crossRegluedPullback P' P h f₁ f₂ f₃ v ∈ U₂ ∪ U₃ →
      crossRegluedPullback P' P h f₁ f₂ f₃ u = crossRegluedPullback P' P h f₁ f₂ f₃ v →
      crossRegluedPullback P' P h f₁ f₂ f₃ u ∈ A := by
    intro u v hu hv huv
    have hv' : crossRegluedPullback P' P h f₁ f₂ f₃ u ∈ U₂ ∪ U₃ := by
      rw [huv]
      exact hv
    rcases hv' with hv₂ | hv₃
    · exact hinter₁₂.subset ⟨hu, hv₂⟩
    · exact absurd hv₃ (Set.disjoint_left.mp hdisjoint₁₃ hu)
  have hmode : (x ∈ P' ∧ h x ∈ P) ↔ (x' ∈ P' ∧ h x' ∈ P) := by
    constructor
    · intro hxm
      by_contra hx'm
      exact hnot (hclash (hmem₁ hxm.1 hxm.2) (hmem₂ hx'u hx'm) hk)
    · intro hx'm
      by_contra hxm
      have hA' : crossRegluedPullback P' P h f₁ f₂ f₃ x' ∈ A :=
        hclash (hmem₁ hx'm.1 hx'm.2) (hmem₂ hxu hxm) hk.symm
      rw [hk] at hnot
      exact hnot hA'
  exact eq_of_crossRegluedPullback_eq_of_mem_iff hinter₂₃ hHdomain hf₁ hf₂ hf₂seam hGdomain
    hh hf₃ hx hx' hmode hk

theorem encard_crossRegluedPullback_fiber_le_two (hinter₂₃ : U₂ ∩ U₃ = C)
    (hHdomain : H.domain = P ∪ Q) (hf₁ : IsPLHomeomorphOn f₁ P U₁)
    (hf₂ : IsPLHomeomorphOn f₂ Q U₂) (hf₂seam : f₂ '' (P ∩ Q) = C)
    (hGdomain : G.domain = P' ∪ Q') (hh : IsPLHomeomorphOn h P' H.domain)
    (hf₃ : IsPLHomeomorphOn f₃ Q' U₃) (v : EuclideanSpace ℝ (Fin 2)) :
    (G.domain ∩ crossRegluedPullback P' P h f₁ f₂ f₃ ⁻¹' {v}).encard ≤ 2 := by
  classical
  have hone : ∀ T : Set (EuclideanSpace ℝ (Fin 2)),
      T ⊆ G.domain ∩ crossRegluedPullback P' P h f₁ f₂ f₃ ⁻¹' {v} →
      (∀ a ∈ T, ∀ b ∈ T, ((a ∈ P' ∧ h a ∈ P) ↔ (b ∈ P' ∧ h b ∈ P))) → T.encard ≤ 1 := by
    intro T hTF hT
    rw [Set.encard_le_one_iff]
    intro a b ha hb
    have hka : crossRegluedPullback P' P h f₁ f₂ f₃ a = v := (hTF ha).2
    have hkb : crossRegluedPullback P' P h f₁ f₂ f₃ b = v := (hTF hb).2
    exact eq_of_crossRegluedPullback_eq_of_mem_iff hinter₂₃ hHdomain hf₁ hf₂ hf₂seam
      hGdomain hh hf₃ (hTF ha).1 (hTF hb).1 (hT a ha b hb) (hka.trans hkb.symm)
  have hsplit : G.domain ∩ crossRegluedPullback P' P h f₁ f₂ f₃ ⁻¹' {v} ⊆
      ((G.domain ∩ crossRegluedPullback P' P h f₁ f₂ f₃ ⁻¹' {v}) ∩
          {u | u ∈ P' ∧ h u ∈ P}) ∪
        ((G.domain ∩ crossRegluedPullback P' P h f₁ f₂ f₃ ⁻¹' {v}) \
          {u | u ∈ P' ∧ h u ∈ P}) := by
    intro w hw
    by_cases hwS : w ∈ {u : EuclideanSpace ℝ (Fin 2) | u ∈ P' ∧ h u ∈ P}
    · exact Or.inl ⟨hw, hwS⟩
    · exact Or.inr ⟨hw, hwS⟩
  have h₁ : ((G.domain ∩ crossRegluedPullback P' P h f₁ f₂ f₃ ⁻¹' {v}) ∩
      {u | u ∈ P' ∧ h u ∈ P}).encard ≤ 1 :=
    hone _ inter_subset_left fun a ha b hb => iff_of_true ha.2 hb.2
  have h₂ : ((G.domain ∩ crossRegluedPullback P' P h f₁ f₂ f₃ ⁻¹' {v}) \
      {u | u ∈ P' ∧ h u ∈ P}).encard ≤ 1 :=
    hone _ Set.sdiff_subset fun a ha b hb => iff_of_false ha.2 hb.2
  calc (G.domain ∩ crossRegluedPullback P' P h f₁ f₂ f₃ ⁻¹' {v}).encard
      ≤ (((G.domain ∩ crossRegluedPullback P' P h f₁ f₂ f₃ ⁻¹' {v}) ∩
            {u | u ∈ P' ∧ h u ∈ P}) ∪
          ((G.domain ∩ crossRegluedPullback P' P h f₁ f₂ f₃ ⁻¹' {v}) \
            {u | u ∈ P' ∧ h u ∈ P})).encard := Set.encard_mono hsplit
    _ ≤ ((G.domain ∩ crossRegluedPullback P' P h f₁ f₂ f₃ ⁻¹' {v}) ∩
          {u | u ∈ P' ∧ h u ∈ P}).encard +
        ((G.domain ∩ crossRegluedPullback P' P h f₁ f₂ f₃ ⁻¹' {v}) \
          {u | u ∈ P' ∧ h u ∈ P}).encard := Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add h₁ h₂
    _ = 2 := by norm_num

theorem exists_mem_crossRegluedPullback_eq (hdomains : U₁ ∪ U₂ ∪ U₃ = D.domain)
    (hHdomain : H.domain = P ∪ Q) (hf₁ : IsPLHomeomorphOn f₁ P U₁)
    (hf₂ : IsPLHomeomorphOn f₂ Q U₂) (hf₂seam : f₂ '' (P ∩ Q) = C)
    (hGdomain : G.domain = P' ∪ Q') (hh : IsPLHomeomorphOn h P' H.domain)
    (hf₃ : IsPLHomeomorphOn f₃ Q' U₃) (hf₃seam : f₃ '' (P' ∩ Q') = C)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ D.domain) (huC : u ∉ C) :
    ∃ x ∈ G.domain, crossRegluedPullback P' P h f₁ f₂ f₃ x = u := by
  rw [← hdomains] at hu
  rcases hu with (hu₁ | hu₂) | hu₃
  · obtain ⟨w, hwP, hwu⟩ := hf₁.bijOn.surjOn hu₁
    have hwH : w ∈ H.domain := by
      rw [hHdomain]
      exact Or.inl hwP
    obtain ⟨x, hxP', hxw⟩ := hh.bijOn.surjOn hwH
    have hhxP : h x ∈ P := by rw [hxw]; exact hwP
    refine ⟨x, by rw [hGdomain]; exact Or.inl hxP', ?_⟩
    rw [crossRegluedPullback_eq_left hxP' hhxP, hxw, hwu]
  · obtain ⟨w, hwQ, hwu⟩ := hf₂.bijOn.surjOn hu₂
    have hwP : w ∉ P := by
      intro hwP
      apply huC
      rw [← hwu, ← hf₂seam]
      exact ⟨w, ⟨hwP, hwQ⟩, rfl⟩
    have hwH : w ∈ H.domain := by
      rw [hHdomain]
      exact Or.inr hwQ
    obtain ⟨x, hxP', hxw⟩ := hh.bijOn.surjOn hwH
    have hhxP : h x ∉ P := by rw [hxw]; exact hwP
    refine ⟨x, by rw [hGdomain]; exact Or.inl hxP', ?_⟩
    rw [crossRegluedPullback_eq_middle hxP' hhxP, hxw, hwu]
  · obtain ⟨x, hxQ', hxu⟩ := hf₃.bijOn.surjOn hu₃
    have hxP' : x ∉ P' := by
      intro hxP'
      apply huC
      rw [← hxu, ← hf₃seam]
      exact ⟨x, ⟨hxP', hxQ'⟩, rfl⟩
    refine ⟨x, by rw [hGdomain]; exact Or.inr hxQ', ?_⟩
    rw [crossRegluedPullback_eq_right hxP', hxu]

theorem NormalSingularCellData.exists_mem_nhdsWithin_injOn_of_eqOn_comp
    (hD : NormalSingularCellData D BdM B)
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hS : S ∈ 𝓝[G.domain] x) (hxS : x ∈ S)
    (hcont : ContinuousWithinAt φ S x) (hmaps : MapsTo φ S D.domain) (hinj : InjOn φ S)
    (heq : EqOn G (D ∘ φ) S) : ∃ V ∈ 𝓝[G.domain] x, InjOn (⇑G) V := by
  obtain ⟨U, hU, hinjU⟩ := hD.locallyInjective (φ x) (hmaps hxS)
  have hpre : φ ⁻¹' U ∈ 𝓝[S] x := hcont.tendsto_nhdsWithin hmaps hU
  refine ⟨S ∩ φ ⁻¹' U, mem_nhdsWithin_of_mem_nhdsWithin_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin hpre) hS, ?_⟩
  intro w hw z hz hwz
  apply hinj hw.1 hz.1
  apply hinjU hw.2 hz.2
  have h₁ : ⇑G w = ⇑D (φ w) := heq hw.1
  have h₂ : ⇑G z = ⇑D (φ z) := heq hz.1
  rw [← h₁, ← h₂, hwz]

theorem NormalSingularCellData.doublePointSet_crossReglued_eq
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    (hAC : Disjoint A C) (hcover : hD.branchPreimage c = A ∪ C)
    (hg : IsPLHomeomorphOn g A C) (hcompat : EqOn D (D ∘ g) A)
    (hdomains : U₁ ∪ U₂ ∪ U₃ = D.domain) (hinter₁₂ : U₁ ∩ U₂ = A)
    (hinter₂₃ : U₂ ∩ U₃ = C) (hdisjoint₁₃ : Disjoint U₁ U₃)
    (hHdomain : H.domain = P ∪ Q) (hf₁ : IsPLHomeomorphOn f₁ P U₁)
    (hf₂ : IsPLHomeomorphOn f₂ Q U₂) (hf₂seam : f₂ '' (P ∩ Q) = C)
    (hH₁ : EqOn H (D ∘ f₁) P) (hH₂ : EqOn H (D ∘ f₂) Q)
    (hGdomain : G.domain = P' ∪ Q') (hh : IsPLHomeomorphOn h P' H.domain)
    (hf₃ : IsPLHomeomorphOn f₃ Q' U₃) (hf₃seam : f₃ '' (P' ∩ Q') = C)
    (hGH : EqOn G (H ∘ h) P') (hG₃ : EqOn G (D ∘ f₃) Q')
    (hbranch : hD.singularSet.branchCarrier c ⊆ doublePointSet G G.domain) :
    doublePointSet G G.domain = doublePointSet D D.domain := by
  classical
  have hCU₂ : C ⊆ U₂ := fun w hw => (hinter₂₃.symm.subset hw).1
  have hU₂D : U₂ ⊆ D.domain := fun w hw => hdomains.subset (Or.inl (Or.inr hw))
  have hCD : C ⊆ D.domain := hCU₂.trans hU₂D
  have hmap := map_crossRegluedPullback hHdomain hH₁ hH₂ hGdomain hh hGH hG₃
  have hmem := mapsTo_crossRegluedPullback hdomains hHdomain hf₁ hf₂ hGdomain hh hf₃
  apply Subset.antisymm
  · rintro y ⟨x, hx, x', hx', hxx', hxy, hx'y⟩
    by_cases hk : crossRegluedPullback P' P h f₁ f₂ f₃ x =
        crossRegluedPullback P' P h f₁ f₂ f₃ x'
    · have hA' : crossRegluedPullback P' P h f₁ f₂ f₃ x ∈ A := by
        by_contra hnA
        exact hxx' (eq_of_crossRegluedPullback_eq_of_notMem hinter₁₂ hinter₂₃ hdisjoint₁₃
          hHdomain hf₁ hf₂ hf₂seam hGdomain hh hf₃ hx hx' hk hnA)
      have hgC : g (crossRegluedPullback P' P h f₁ f₂ f₃ x) ∈ C := hg.bijOn.mapsTo hA'
      have hcompatx : ⇑D (crossRegluedPullback P' P h f₁ f₂ f₃ x) =
          ⇑D (g (crossRegluedPullback P' P h f₁ f₂ f₃ x)) := hcompat hA'
      refine ⟨crossRegluedPullback P' P h f₁ f₂ f₃ x, hmem hx,
        g (crossRegluedPullback P' P h f₁ f₂ f₃ x), hCD hgC, ?_, (hmap x hx).trans hxy, ?_⟩
      · intro hcontra
        apply Set.disjoint_left.mp hAC hA'
        rw [hcontra]
        exact hgC
      · rw [← hcompatx]
        exact (hmap x hx).trans hxy
    · exact ⟨crossRegluedPullback P' P h f₁ f₂ f₃ x, hmem hx,
        crossRegluedPullback P' P h f₁ f₂ f₃ x', hmem hx', hk,
        (hmap x hx).trans hxy, (hmap x' hx').trans hx'y⟩
  · intro y hy
    by_cases hybranch : y ∈ hD.singularSet.branchCarrier c
    · exact hbranch hybranch
    · obtain ⟨u, hu, u', hu', huu', huy, hu'y⟩ := hy
      have hnotC : ∀ {w : EuclideanSpace ℝ (Fin 2)}, ⇑D w = y → w ∉ C := by
        intro w hwy hwC
        apply hybranch
        rw [← hwy]
        have hpre : w ∈ hD.branchPreimage c := by
          rw [hcover]
          exact Or.inr hwC
        exact hpre.2
      obtain ⟨x, hx, hxu⟩ := exists_mem_crossRegluedPullback_eq hdomains hHdomain hf₁ hf₂
        hf₂seam hGdomain hh hf₃ hf₃seam hu (hnotC huy)
      obtain ⟨x', hx', hx'u⟩ := exists_mem_crossRegluedPullback_eq hdomains hHdomain hf₁ hf₂
        hf₂seam hGdomain hh hf₃ hf₃seam hu' (hnotC hu'y)
      refine ⟨x, hx, x', hx', ?_, ?_, ?_⟩
      · intro hcontra
        apply huu'
        rw [← hxu, ← hx'u, hcontra]
      · rw [← hmap x hx, hxu, huy]
      · rw [← hmap x' hx', hx'u, hu'y]

theorem NormalSingularCellData.fiber_le_two_crossReglued
    (hD : NormalSingularCellData D BdM B)
    (hAC : Disjoint A C) (hg : IsPLHomeomorphOn g A C) (hcompat : EqOn D (D ∘ g) A)
    (hdomains : U₁ ∪ U₂ ∪ U₃ = D.domain) (hinter₁₂ : U₁ ∩ U₂ = A)
    (hinter₂₃ : U₂ ∩ U₃ = C) (hdisjoint₁₃ : Disjoint U₁ U₃)
    (hHdomain : H.domain = P ∪ Q) (hf₁ : IsPLHomeomorphOn f₁ P U₁)
    (hf₂ : IsPLHomeomorphOn f₂ Q U₂) (hf₂seam : f₂ '' (P ∩ Q) = C)
    (hH₁ : EqOn H (D ∘ f₁) P) (hH₂ : EqOn H (D ∘ f₂) Q)
    (hGdomain : G.domain = P' ∪ Q') (hh : IsPLHomeomorphOn h P' H.domain)
    (hf₃ : IsPLHomeomorphOn f₃ Q' U₃) (hf₃seam : f₃ '' (P' ∩ Q') = C)
    (hGH : EqOn G (H ∘ h) P') (hG₃ : EqOn G (D ∘ f₃) Q') :
    ∀ y, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2 := by
  classical
  intro y
  have hCU₂ : C ⊆ U₂ := fun w hw => (hinter₂₃.symm.subset hw).1
  have hU₂D : U₂ ⊆ D.domain := fun w hw => hdomains.subset (Or.inl (Or.inr hw))
  have hCD : C ⊆ D.domain := hCU₂.trans hU₂D
  have hmap := map_crossRegluedPullback hHdomain hH₁ hH₂ hGdomain hh hGH hG₃
  have hmem := mapsTo_crossRegluedPullback hdomains hHdomain hf₁ hf₂ hGdomain hh hf₃
  have hnotC := crossRegluedPullback_notMem_crosscut hAC hinter₁₂ hinter₂₃ hHdomain hf₁ hf₂
    hf₂seam hGdomain hh hf₃ hf₃seam
  by_cases hcase : ∃ x ∈ G.domain ∩ ⇑G ⁻¹' {y}, crossRegluedPullback P' P h f₁ f₂ f₃ x ∈ A
  · obtain ⟨x₀, hx₀, hx₀A⟩ := hcase
    have hv : ⇑D (crossRegluedPullback P' P h f₁ f₂ f₃ x₀) = y := (hmap x₀ hx₀.1).trans hx₀.2
    have hgC : g (crossRegluedPullback P' P h f₁ f₂ f₃ x₀) ∈ C := hg.bijOn.mapsTo hx₀A
    have hgne : crossRegluedPullback P' P h f₁ f₂ f₃ x₀ ≠
        g (crossRegluedPullback P' P h f₁ f₂ f₃ x₀) := by
      intro hcontra
      apply Set.disjoint_left.mp hAC hx₀A
      rw [hcontra]
      exact hgC
    have hcompatx : ⇑D (crossRegluedPullback P' P h f₁ f₂ f₃ x₀) =
        ⇑D (g (crossRegluedPullback P' P h f₁ f₂ f₃ x₀)) := hcompat hx₀A
    have hgy : ⇑D (g (crossRegluedPullback P' P h f₁ f₂ f₃ x₀)) = y := by
      rw [← hcompatx]
      exact hv
    have hfib : D.domain ∩ ⇑D ⁻¹' {y} =
        {crossRegluedPullback P' P h f₁ f₂ f₃ x₀,
          g (crossRegluedPullback P' P h f₁ f₂ f₃ x₀)} :=
      fiber_eq_pair_of_encard_le_two (⇑D) D.domain (hmem hx₀.1) (hCD hgC) hgne hv hgy
        (hD.fiber_le_two y)
    have hsub : G.domain ∩ ⇑G ⁻¹' {y} ⊆ G.domain ∩
        crossRegluedPullback P' P h f₁ f₂ f₃ ⁻¹'
          {crossRegluedPullback P' P h f₁ f₂ f₃ x₀} := by
      intro w hw
      refine ⟨hw.1, ?_⟩
      have hwfib : crossRegluedPullback P' P h f₁ f₂ f₃ w ∈ D.domain ∩ ⇑D ⁻¹' {y} :=
        ⟨hmem hw.1, (hmap w hw.1).trans hw.2⟩
      rw [hfib] at hwfib
      simp only [mem_insert_iff, mem_singleton_iff] at hwfib
      rcases hwfib with hcase' | hcase'
      · exact hcase'
      · exfalso
        apply hnotC w hw.1
        rw [hcase']
        exact hgC
    exact le_trans (Set.encard_mono hsub) (encard_crossRegluedPullback_fiber_le_two hinter₂₃
      hHdomain hf₁ hf₂ hf₂seam hGdomain hh hf₃ _)
  · have hnotA : ∀ x ∈ G.domain ∩ ⇑G ⁻¹' {y},
        crossRegluedPullback P' P h f₁ f₂ f₃ x ∉ A := by
      intro w hw hwA
      exact hcase ⟨w, hw, hwA⟩
    have hinj : InjOn (crossRegluedPullback P' P h f₁ f₂ f₃) (G.domain ∩ ⇑G ⁻¹' {y}) := by
      intro a ha b hb hab
      exact eq_of_crossRegluedPullback_eq_of_notMem hinter₁₂ hinter₂₃ hdisjoint₁₃ hHdomain
        hf₁ hf₂ hf₂seam hGdomain hh hf₃ ha.1 hb.1 hab (hnotA a ha)
    calc (G.domain ∩ ⇑G ⁻¹' {y}).encard
        = (crossRegluedPullback P' P h f₁ f₂ f₃ '' (G.domain ∩ ⇑G ⁻¹' {y})).encard :=
          hinj.encard_image.symm
      _ ≤ (D.domain ∩ ⇑D ⁻¹' {y}).encard := Set.encard_le_encard (by
          rintro _ ⟨w, hw, rfl⟩
          exact ⟨hmem hw.1, (hmap w hw.1).trans hw.2⟩)
      _ ≤ 2 := hD.fiber_le_two y

theorem NormalSingularCellData.locallyInjective_crossReglued [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    (hAC : Disjoint A C) (hcover : hD.branchPreimage c = A ∪ C)
    (hg : IsPLHomeomorphOn g A C) (hcompat : EqOn D (D ∘ g) A)
    (hdomains : U₁ ∪ U₂ ∪ U₃ = D.domain) (hinter₁₂ : U₁ ∩ U₂ = A)
    (hinter₂₃ : U₂ ∩ U₃ = C) (hdisjoint₁₃ : Disjoint U₁ U₃)
    (hP : IsPLBall 2 P) (hQ : IsPLBall 2 Q) (hHdomain : H.domain = P ∪ Q)
    (hf₁ : IsPLHomeomorphOn f₁ P U₁) (hf₂ : IsPLHomeomorphOn f₂ Q U₂)
    (hf₁seam : f₁ '' (P ∩ Q) = A) (hf₂seam : f₂ '' (P ∩ Q) = C)
    (hH₁ : EqOn H (D ∘ f₁) P) (hH₂ : EqOn H (D ∘ f₂) Q)
    (hA'def : A' = Function.invFunOn f₂ Q '' A) (hA'seam : Disjoint A' (P ∩ Q))
    (hP' : IsPLBall 2 P') (hQ' : IsPLBall 2 Q') (hGdomain : G.domain = P' ∪ Q')
    (hh : IsPLHomeomorphOn h P' H.domain) (hf₃ : IsPLHomeomorphOn f₃ Q' U₃)
    (hhseam : h '' (P' ∩ Q') = A') (hf₃seam : f₃ '' (P' ∩ Q') = C)
    (hGH : EqOn G (H ∘ h) P') (hG₃ : EqOn G (D ∘ f₃) Q') :
    ∀ x ∈ G.domain, ∃ V ∈ 𝓝[G.domain] x, InjOn (⇑G) V := by
  classical
  have hAU₁ : A ⊆ U₁ := fun w hw => (hinter₁₂.symm.subset hw).1
  have hAU₂ : A ⊆ U₂ := fun w hw => (hinter₁₂.symm.subset hw).2
  have hCU₂ : C ⊆ U₂ := fun w hw => (hinter₂₃.symm.subset hw).1
  have hU₁D : U₁ ⊆ D.domain := fun w hw => hdomains.subset (Or.inl (Or.inl hw))
  have hU₂D : U₂ ⊆ D.domain := fun w hw => hdomains.subset (Or.inl (Or.inr hw))
  have hU₃D : U₃ ⊆ D.domain := fun w hw => hdomains.subset (Or.inr hw)
  have hAD : A ⊆ D.domain := hAU₁.trans hU₁D
  have hCD : C ⊆ D.domain := hCU₂.trans hU₂D
  have hA'Q : A' ⊆ Q := by
    rw [hA'def]
    rintro _ ⟨v, hv, rfl⟩
    exact hf₂.bijOn.surjOn.mapsTo_invFunOn (hAU₂ hv)
  have hf₂A' : f₂ '' A' = A := by
    rw [hA'def, ← image_comp]
    calc (f₂ ∘ Function.invFunOn f₂ Q) '' A = id '' A :=
          Set.image_congr fun v hv => hf₂.bijOn.invOn_invFunOn.2 (hAU₂ hv)
      _ = A := image_id A
  have hAiff : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ P → (f₁ w ∈ A ↔ w ∈ P ∩ Q) := by
    intro w hw
    rw [← hf₁seam]
    exact hf₁.bijOn.injOn.mem_image_iff inter_subset_left hw
  have hCiff : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ Q → (f₂ w ∈ C ↔ w ∈ P ∩ Q) := by
    intro w hw
    rw [← hf₂seam]
    exact hf₂.bijOn.injOn.mem_image_iff inter_subset_right hw
  have hA'iff : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ Q → (f₂ w ∈ A ↔ w ∈ A') := by
    intro w hw
    rw [← hf₂A']
    exact hf₂.bijOn.injOn.mem_image_iff hA'Q hw
  have hC₃iff : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ Q' → (f₃ w ∈ C ↔ w ∈ P' ∩ Q') := by
    intro w hw
    rw [← hf₃seam]
    exact hf₃.bijOn.injOn.mem_image_iff inter_subset_right hw
  have hhiff : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ P' → (h w ∈ A' ↔ w ∈ P' ∩ Q') := by
    intro w hw
    rw [← hhseam]
    exact hh.bijOn.injOn.mem_image_iff inter_subset_left hw
  have hsheet : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ P' → h w ∈ P ∪ Q := by
    intro w hw
    rw [← hHdomain]
    exact hh.bijOn.mapsTo hw
  have hDinjA : InjOn (⇑D) A :=
    injOn_of_forall_exists_partner (⇑D) hAD hD.fiber_le_two fun v hv =>
      ⟨g v, hCD (hg.bijOn.mapsTo hv),
        fun hcon => Set.disjoint_left.mp hAC hcon (hg.bijOn.mapsTo hv), (hcompat hv).symm⟩
  have hDinjC : InjOn (⇑D) C := by
    refine injOn_of_forall_exists_partner (⇑D) hCD hD.fiber_le_two ?_
    intro w hw
    obtain ⟨v, hvA, hvw⟩ := hg.bijOn.surjOn hw
    refine ⟨v, hAD hvA, fun hcon => Set.disjoint_left.mp hAC hvA hcon, ?_⟩
    have hcv : ⇑D v = ⇑D (g v) := hcompat hvA
    rw [hcv, hvw]
  have hGleft : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ P' → h w ∈ P → ⇑G w = ⇑D (f₁ (h w)) :=
    fun hw hhw => apply_crossReglued_left hH₁ hGH hw hhw
  have hGmid : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ P' → h w ∈ Q → ⇑G w = ⇑D (f₂ (h w)) :=
    fun hw hhw => apply_crossReglued_middle hH₂ hGH hw hhw
  have hGright : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ Q' → ⇑G w = ⇑D (f₃ w) :=
    fun hw => apply_crossReglued_right hG₃ hw
  have hbranchOf : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ A →
      ⇑D w ∈ hD.singularSet.branchCarrier c := by
    intro w hw
    have hpre : w ∈ hD.branchPreimage c := by
      rw [hcover]
      exact Or.inl hw
    exact hpre.2
  have hpreA : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ D.domain →
      ⇑D w ∈ hD.singularSet.branchCarrier c → w ∈ A ∪ C := by
    intro w hw hwb
    rw [← hcover]
    exact ⟨hw, hwb⟩
  let _ : Finite hD.singularSet.complex.faces := hD.singularSet.finite_faces.to_subtype
  let _ : Finite hD.singularSet.complex.vertices :=
    (SimplicialComplex.finite_vertices hD.singularSet.complex).to_subtype
  let _ : Finite hD.singularSet.Branch := inferInstance
  let otherBranches : Set M :=
    ⋃ d : {d : hD.singularSet.Branch // d ≠ c}, hD.singularSet.branchCarrier d.1
  have hotherCompact : IsCompact otherBranches :=
    isCompact_iUnion fun d => hD.singularSet.branchCarrier_isCompact d.1
  have hselectedOther : Disjoint (hD.singularSet.branchCarrier c) otherBranches := by
    apply Set.disjoint_left.mpr
    intro z hzc hzo
    obtain ⟨d, hzd⟩ := mem_iUnion.mp hzo
    exact Set.disjoint_left.mp
      (hD.singularSet.pairwise_disjoint_branchCarrier d.2.symm) hzc hzd
  have hselected : ∀ {z : M}, z ∈ doublePointSet D D.domain → z ∉ otherBranches →
      z ∈ hD.singularSet.branchCarrier c := by
    intro z hz hzo
    have hzunion : z ∈ ⋃ d : hD.singularSet.Branch, hD.singularSet.branchCarrier d := by
      rw [hD.singularSet.iUnion_branchCarrier]
      exact hz
    obtain ⟨d, hzd⟩ := mem_iUnion.mp hzunion
    by_cases hdc : d = c
    · simpa only [hdc] using hzd
    · exact (hzo (mem_iUnion.mpr ⟨⟨d, hdc⟩, hzd⟩)).elim
  intro x hx
  have hxu : x ∈ P' ∪ Q' := by
    rw [← hGdomain]
    exact hx
  by_cases hxP' : x ∈ P'
  · by_cases hxQ' : x ∈ Q'
    · have hhxA' : h x ∈ A' := (hhiff hxP').mpr ⟨hxP', hxQ'⟩
      have hhxQ : h x ∈ Q := hA'Q hhxA'
      have hhxP : h x ∉ P := fun hcon =>
        Set.disjoint_left.mp hA'seam hhxA' ⟨hcon, hhxQ⟩
      have hfxA : f₂ (h x) ∈ A := (hA'iff hhxQ).mpr hhxA'
      have hGxb : ⇑G x ∈ hD.singularSet.branchCarrier c := by
        rw [hGmid hxP' hhxQ]
        exact hbranchOf hfxA
      have hGxo : ⇑G x ∉ otherBranches := Set.disjoint_left.mp hselectedOther hGxb
      obtain ⟨UA, hUA, hinjA⟩ := hD.locallyInjective (f₂ (h x)) (hU₂D (hf₂.bijOn.mapsTo hhxQ))
      obtain ⟨UC, hUC, hinjC⟩ := hD.locallyInjective (f₃ x) (hU₃D (hf₃.bijOn.mapsTo hxQ'))
      have hGother : ⇑G ⁻¹' (otherBranchesᶜ) ∈ 𝓝[G.domain] x :=
        (G.continuousOn x hx).preimage_mem_nhdsWithin
          (hotherCompact.isClosed.isOpen_compl.mem_nhds hGxo)
      have hT : P' ∩ h ⁻¹' (Pᶜ : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝[P'] x :=
        Filter.inter_mem self_mem_nhdsWithin
          ((hh.isPiecewiseAffineOn.continuousOn x hxP').preimage_mem_nhdsWithin
            (hP.isPolyhedron.isClosed.isOpen_compl.mem_nhds hhxP))
      have hmapsT : MapsTo (f₂ ∘ h) (P' ∩ h ⁻¹' (Pᶜ : Set (EuclideanSpace ℝ (Fin 2))))
          D.domain := fun w hw => hU₂D (hf₂.bijOn.mapsTo ((hsheet hw.1).resolve_left hw.2))
      have hcontT : ContinuousWithinAt (f₂ ∘ h)
          (P' ∩ h ⁻¹' (Pᶜ : Set (EuclideanSpace ℝ (Fin 2)))) x :=
        (hf₂.isPiecewiseAffineOn.continuousOn.comp
          (hh.isPiecewiseAffineOn.continuousOn.mono inter_subset_left)
          (fun w hw => (hsheet hw.1).resolve_left hw.2)) x ⟨hxP', hhxP⟩
      have hW₁ : (P' ∩ h ⁻¹' (Pᶜ : Set (EuclideanSpace ℝ (Fin 2)))) ∩ (f₂ ∘ h) ⁻¹' UA ∩
          ⇑G ⁻¹' otherBranchesᶜ ∈ 𝓝[P'] x := by
        refine Filter.inter_mem ?_ (nhdsWithin_mono x
          (fun w hw => hGdomain.symm.subset (Or.inl hw)) hGother)
        exact mem_nhdsWithin_of_mem_nhdsWithin_of_mem_nhdsWithin
          (Filter.inter_mem self_mem_nhdsWithin (hcontT.tendsto_nhdsWithin hmapsT hUA)) hT
      have hW₂ : Q' ∩ f₃ ⁻¹' UC ∩ ⇑G ⁻¹' otherBranchesᶜ ∈ 𝓝[Q'] x := by
        refine Filter.inter_mem (Filter.inter_mem self_mem_nhdsWithin ?_)
          (nhdsWithin_mono x (fun w hw => hGdomain.symm.subset (Or.inr hw)) hGother)
        exact (hf₃.isPiecewiseAffineOn.continuousOn x hxQ').tendsto_nhdsWithin
          (fun w hw => hU₃D (hf₃.bijOn.mapsTo hw)) hUC
      have hcross : ∀ u v : EuclideanSpace ℝ (Fin 2), u ∈ P' → h u ∉ P →
          ⇑G u ∉ otherBranches → v ∈ Q' → ⇑G u = ⇑G v → u = v := by
        intro u v huP' huhP huother hvQ' huv
        have huhQ : h u ∈ Q := (hsheet huP').resolve_left huhP
        by_cases hsame : f₂ (h u) = f₃ v
        · exfalso
          have hmemC : f₂ (h u) ∈ C := by
            rw [← hinter₂₃]
            refine ⟨hf₂.bijOn.mapsTo huhQ, ?_⟩
            rw [hsame]
            exact hf₃.bijOn.mapsTo hvQ'
          exact huhP ((hCiff huhQ).mp hmemC).1
        · have hdbl : ⇑G u ∈ doublePointSet D D.domain :=
            ⟨f₂ (h u), hU₂D (hf₂.bijOn.mapsTo huhQ), f₃ v, hU₃D (hf₃.bijOn.mapsTo hvQ'),
              hsame, (hGmid huP' huhQ).symm, (hGright hvQ').symm.trans huv.symm⟩
          have hbr : ⇑G u ∈ hD.singularSet.branchCarrier c := hselected hdbl huother
          have huAC : f₂ (h u) ∈ A ∪ C := by
            refine hpreA (hU₂D (hf₂.bijOn.mapsTo huhQ)) ?_
            rw [← hGmid huP' huhQ]
            exact hbr
          have hvAC : f₃ v ∈ A ∪ C := by
            refine hpreA (hU₃D (hf₃.bijOn.mapsTo hvQ')) ?_
            rw [← hGright hvQ', ← huv]
            exact hbr
          have huA : f₂ (h u) ∈ A := by
            rcases huAC with hl | hr
            · exact hl
            · exact absurd ((hCiff huhQ).mp hr).1 huhP
          have hvC : f₃ v ∈ C := by
            rcases hvAC with hl | hr
            · exact absurd (hf₃.bijOn.mapsTo hvQ')
                (Set.disjoint_left.mp hdisjoint₁₃ (hAU₁ hl))
            · exact hr
          have huseam : u ∈ P' ∩ Q' := (hhiff huP').mp ((hA'iff huhQ).mp huA)
          refine hf₃.bijOn.injOn huseam.2 hvQ'
            (hDinjC ((hC₃iff huseam.2).mpr huseam) hvC ?_)
          exact ((hGright huseam.2).symm.trans huv).trans (hGright hvQ')
      refine ⟨((P' ∩ h ⁻¹' (Pᶜ : Set (EuclideanSpace ℝ (Fin 2)))) ∩ (f₂ ∘ h) ⁻¹' UA ∩
        ⇑G ⁻¹' otherBranchesᶜ) ∪ (Q' ∩ f₃ ⁻¹' UC ∩ ⇑G ⁻¹' otherBranchesᶜ), ?_, ?_⟩
      · rw [hGdomain, nhdsWithin_union]
        exact ⟨Filter.mem_of_superset hW₁ subset_union_left,
          Filter.mem_of_superset hW₂ subset_union_right⟩
      · rintro u (hu | hu) v (hv | hv) huv
        · have huhQ : h u ∈ Q := (hsheet hu.1.1.1).resolve_left hu.1.1.2
          have hvhQ : h v ∈ Q := (hsheet hv.1.1.1).resolve_left hv.1.1.2
          exact hh.bijOn.injOn hu.1.1.1 hv.1.1.1
            (hf₂.bijOn.injOn huhQ hvhQ
              (hinjA hu.1.2 hv.1.2
                (((hGmid hu.1.1.1 huhQ).symm.trans huv).trans (hGmid hv.1.1.1 hvhQ))))
        · exact hcross u v hu.1.1.1 hu.1.1.2 hu.2 hv.1.1 huv
        · exact (hcross v u hv.1.1.1 hv.1.1.2 hv.2 hu.1.1 huv.symm).symm
        · exact hf₃.bijOn.injOn hu.1.1 hv.1.1
            (hinjC hu.1.2 hv.1.2
              (((hGright hu.1.1).symm.trans huv).trans (hGright hv.1.1)))
    · have hempty : (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝[Q'] x := by
        apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        exact ⟨Q'ᶜ, hQ'.isPolyhedron.isClosed.isOpen_compl.mem_nhds hxQ', by simp⟩
      by_cases hhxP : h x ∈ P
      · by_cases hhxQ : h x ∈ Q
        · have hfxA : f₁ (h x) ∈ A := (hAiff hhxP).mpr ⟨hhxP, hhxQ⟩
          have hGxb : ⇑G x ∈ hD.singularSet.branchCarrier c := by
            rw [hGleft hxP' hhxP]
            exact hbranchOf hfxA
          have hGxo : ⇑G x ∉ otherBranches := Set.disjoint_left.mp hselectedOther hGxb
          obtain ⟨UA, hUA, hinjA⟩ :=
            hD.locallyInjective (f₁ (h x)) (hU₁D (hf₁.bijOn.mapsTo hhxP))
          obtain ⟨UC, hUC, hinjC⟩ :=
            hD.locallyInjective (f₂ (h x)) (hU₂D (hf₂.bijOn.mapsTo hhxQ))
          have hGother : ⇑G ⁻¹' (otherBranchesᶜ) ∈ 𝓝[G.domain] x :=
            (G.continuousOn x hx).preimage_mem_nhdsWithin
              (hotherCompact.isClosed.isOpen_compl.mem_nhds hGxo)
          have hQ'nhds : (Q'ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝 x :=
            hQ'.isPolyhedron.isClosed.isOpen_compl.mem_nhds hxQ'
          have hcontP : ContinuousWithinAt (f₁ ∘ h) (P' ∩ h ⁻¹' P) x :=
            (hf₁.isPiecewiseAffineOn.continuousOn.comp
              (hh.isPiecewiseAffineOn.continuousOn.mono inter_subset_left)
              (fun w hw => hw.2)) x ⟨hxP', hhxP⟩
          have hcontQ : ContinuousWithinAt (f₂ ∘ h) (P' ∩ h ⁻¹' Q) x :=
            (hf₂.isPiecewiseAffineOn.continuousOn.comp
              (hh.isPiecewiseAffineOn.continuousOn.mono inter_subset_left)
              (fun w hw => hw.2)) x ⟨hxP', hhxQ⟩
          have hW₁ : (P' ∩ h ⁻¹' P) ∩ (f₁ ∘ h) ⁻¹' UA ∩ ⇑G ⁻¹' otherBranchesᶜ ∩ Q'ᶜ ∈
              𝓝[P' ∩ h ⁻¹' P] x :=
            Filter.inter_mem (Filter.inter_mem (Filter.inter_mem self_mem_nhdsWithin
              (hcontP.tendsto_nhdsWithin
                (fun w hw => hU₁D (hf₁.bijOn.mapsTo hw.2)) hUA))
              (nhdsWithin_mono x (s := P' ∩ h ⁻¹' P) (t := G.domain)
                (fun w hw => hGdomain.symm.subset (Or.inl hw.1)) hGother))
              (mem_nhdsWithin_of_mem_nhds hQ'nhds)
          have hW₂ : (P' ∩ h ⁻¹' Q) ∩ (f₂ ∘ h) ⁻¹' UC ∩ ⇑G ⁻¹' otherBranchesᶜ ∩ Q'ᶜ ∈
              𝓝[P' ∩ h ⁻¹' Q] x :=
            Filter.inter_mem (Filter.inter_mem (Filter.inter_mem self_mem_nhdsWithin
              (hcontQ.tendsto_nhdsWithin
                (fun w hw => hU₂D (hf₂.bijOn.mapsTo hw.2)) hUC))
              (nhdsWithin_mono x (s := P' ∩ h ⁻¹' Q) (t := G.domain)
                (fun w hw => hGdomain.symm.subset (Or.inl hw.1)) hGother))
              (mem_nhdsWithin_of_mem_nhds hQ'nhds)
          have hP'split : P' = (P' ∩ h ⁻¹' P) ∪ (P' ∩ h ⁻¹' Q) := by
            ext w
            constructor
            · intro hw
              rcases hsheet hw with hl | hr
              · exact Or.inl ⟨hw, hl⟩
              · exact Or.inr ⟨hw, hr⟩
            · rintro (⟨hw, -⟩ | ⟨hw, -⟩) <;> exact hw
          have hsplitP : 𝓝[P'] x = 𝓝[P' ∩ h ⁻¹' P] x ⊔ 𝓝[P' ∩ h ⁻¹' Q] x := by
            rw [← nhdsWithin_union, ← hP'split]
          have hcross : ∀ u v : EuclideanSpace ℝ (Fin 2), u ∈ P' → h u ∈ P → u ∉ Q' →
              ⇑G u ∉ otherBranches → v ∈ P' → h v ∈ Q → v ∉ Q' → ⇑G u = ⇑G v → u = v := by
            intro u v huP' huhP huQ' huother hvP' hvhQ hvQ' huv
            by_cases hsame : f₁ (h u) = f₂ (h v)
            · exfalso
              have hmemA : f₂ (h v) ∈ A := by
                rw [← hinter₁₂]
                refine ⟨?_, hf₂.bijOn.mapsTo hvhQ⟩
                rw [← hsame]
                exact hf₁.bijOn.mapsTo huhP
              exact hvQ' ((hhiff hvP').mp ((hA'iff hvhQ).mp hmemA)).2
            · have hdbl : ⇑G u ∈ doublePointSet D D.domain :=
                ⟨f₁ (h u), hU₁D (hf₁.bijOn.mapsTo huhP), f₂ (h v),
                  hU₂D (hf₂.bijOn.mapsTo hvhQ), hsame, (hGleft huP' huhP).symm,
                  (hGmid hvP' hvhQ).symm.trans huv.symm⟩
              have hbr : ⇑G u ∈ hD.singularSet.branchCarrier c := hselected hdbl huother
              have huAC : f₁ (h u) ∈ A ∪ C := by
                refine hpreA (hU₁D (hf₁.bijOn.mapsTo huhP)) ?_
                rw [← hGleft huP' huhP]
                exact hbr
              have hvAC : f₂ (h v) ∈ A ∪ C := by
                refine hpreA (hU₂D (hf₂.bijOn.mapsTo hvhQ)) ?_
                rw [← hGmid hvP' hvhQ, ← huv]
                exact hbr
              have huA : f₁ (h u) ∈ A := by
                rcases huAC with hl | hr
                · exact hl
                · exact absurd hr (Set.disjoint_left.mp hAC
                    (hinter₁₂.subset ⟨hf₁.bijOn.mapsTo huhP, hCU₂ hr⟩))
              have hvC : f₂ (h v) ∈ C := by
                rcases hvAC with hl | hr
                · exact absurd ((hhiff hvP').mp ((hA'iff hvhQ).mp hl)).2 hvQ'
                · exact hr
              have hvhP : h v ∈ P := ((hCiff hvhQ).mp hvC).1
              have hvA : f₁ (h v) ∈ A := (hAiff hvhP).mpr ⟨hvhP, hvhQ⟩
              refine hh.bijOn.injOn huP' hvP' (hf₁.bijOn.injOn huhP hvhP ?_)
              refine hDinjA huA hvA ?_
              exact ((hGleft huP' huhP).symm.trans huv).trans (hGleft hvP' hvhP)
          refine ⟨((P' ∩ h ⁻¹' P) ∩ (f₁ ∘ h) ⁻¹' UA ∩ ⇑G ⁻¹' otherBranchesᶜ ∩ Q'ᶜ) ∪
            ((P' ∩ h ⁻¹' Q) ∩ (f₂ ∘ h) ⁻¹' UC ∩ ⇑G ⁻¹' otherBranchesᶜ ∩ Q'ᶜ), ?_, ?_⟩
          · rw [hGdomain, nhdsWithin_union]
            refine ⟨?_, Filter.mem_of_superset hempty (empty_subset _)⟩
            rw [hsplitP]
            exact ⟨Filter.mem_of_superset hW₁ subset_union_left,
              Filter.mem_of_superset hW₂ subset_union_right⟩
          · rintro u (hu | hu) v (hv | hv) huv
            · exact hh.bijOn.injOn hu.1.1.1.1 hv.1.1.1.1
                (hf₁.bijOn.injOn hu.1.1.1.2 hv.1.1.1.2
                  (hinjA hu.1.1.2 hv.1.1.2
                    (((hGleft hu.1.1.1.1 hu.1.1.1.2).symm.trans huv).trans
                      (hGleft hv.1.1.1.1 hv.1.1.1.2))))
            · exact hcross u v hu.1.1.1.1 hu.1.1.1.2 hu.2 hu.1.2 hv.1.1.1.1 hv.1.1.1.2
                hv.2 huv
            · exact (hcross v u hv.1.1.1.1 hv.1.1.1.2 hv.2 hv.1.2 hu.1.1.1.1 hu.1.1.1.2
                hu.2 huv.symm).symm
            · exact hh.bijOn.injOn hu.1.1.1.1 hv.1.1.1.1
                (hf₂.bijOn.injOn hu.1.1.1.2 hv.1.1.1.2
                  (hinjC hu.1.1.2 hv.1.1.2
                    (((hGmid hu.1.1.1.1 hu.1.1.1.2).symm.trans huv).trans
                      (hGmid hv.1.1.1.1 hv.1.1.1.2))))
        · have hSsub : MapsTo h (P' ∩ h ⁻¹' (Qᶜ : Set (EuclideanSpace ℝ (Fin 2)))) P :=
            fun w hw => (hsheet hw.1).resolve_right hw.2
          have hS : P' ∩ h ⁻¹' (Qᶜ : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝[G.domain] x := by
            rw [hGdomain, nhdsWithin_union]
            refine ⟨Filter.inter_mem self_mem_nhdsWithin ?_,
              Filter.mem_of_superset hempty (empty_subset _)⟩
            exact (hh.isPiecewiseAffineOn.continuousOn x hxP').preimage_mem_nhdsWithin
              (hQ.isPolyhedron.isClosed.isOpen_compl.mem_nhds hhxQ)
          exact hD.exists_mem_nhdsWithin_injOn_of_eqOn_comp hS ⟨hxP', hhxQ⟩
            ((hf₁.isPiecewiseAffineOn.continuousOn.comp
              (hh.isPiecewiseAffineOn.continuousOn.mono inter_subset_left) hSsub) x
                ⟨hxP', hhxQ⟩)
            (fun w hw => hU₁D (hf₁.bijOn.mapsTo (hSsub hw)))
            (fun u hu v hv huv =>
              hh.bijOn.injOn hu.1 hv.1 (hf₁.bijOn.injOn (hSsub hu) (hSsub hv) huv))
            (fun w hw => hGleft hw.1 (hSsub hw))
      · have hSsub : MapsTo h (P' ∩ h ⁻¹' (Pᶜ : Set (EuclideanSpace ℝ (Fin 2)))) Q :=
          fun w hw => (hsheet hw.1).resolve_left hw.2
        have hS : P' ∩ h ⁻¹' (Pᶜ : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝[G.domain] x := by
          rw [hGdomain, nhdsWithin_union]
          refine ⟨Filter.inter_mem self_mem_nhdsWithin ?_,
            Filter.mem_of_superset hempty (empty_subset _)⟩
          exact (hh.isPiecewiseAffineOn.continuousOn x hxP').preimage_mem_nhdsWithin
            (hP.isPolyhedron.isClosed.isOpen_compl.mem_nhds hhxP)
        exact hD.exists_mem_nhdsWithin_injOn_of_eqOn_comp hS ⟨hxP', hhxP⟩
          ((hf₂.isPiecewiseAffineOn.continuousOn.comp
            (hh.isPiecewiseAffineOn.continuousOn.mono inter_subset_left) hSsub) x
              ⟨hxP', hhxP⟩)
          (fun w hw => hU₂D (hf₂.bijOn.mapsTo (hSsub hw)))
          (fun u hu v hv huv =>
            hh.bijOn.injOn hu.1 hv.1 (hf₂.bijOn.injOn (hSsub hu) (hSsub hv) huv))
          (fun w hw => hGmid hw.1 (hSsub hw))
  · have hxQ' : x ∈ Q' := hxu.resolve_left hxP'
    have hempty : (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝[P'] x := by
      apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      exact ⟨P'ᶜ, hP'.isPolyhedron.isClosed.isOpen_compl.mem_nhds hxP', by simp⟩
    have hS : Q' ∩ (P'ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝[G.domain] x := by
      rw [hGdomain, nhdsWithin_union]
      exact ⟨Filter.mem_of_superset hempty (empty_subset _),
        Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (hP'.isPolyhedron.isClosed.isOpen_compl.mem_nhds hxP'))⟩
    exact hD.exists_mem_nhdsWithin_injOn_of_eqOn_comp hS ⟨hxQ', hxP'⟩
      (hf₃.isPiecewiseAffineOn.continuousOn.mono inter_subset_left x ⟨hxQ', hxP'⟩)
      (fun w hw => hU₃D (hf₃.bijOn.mapsTo hw.1))
      (hf₃.bijOn.injOn.mono inter_subset_left)
      (fun w hw => hGright hw.1)

end CrossReglued

theorem NormalSingularCellData.exists_cross_reglued_cell_fields_of_boundaryBranch
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
    {D : SingularTwoCell M} {BdM B : Set M} (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (hc : hD.singularSet.IsBoundaryBranch c) :
    ∃ G : SingularTwoCell M,
      ⇑G '' G.domain ⊆ ⇑D '' D.domain ∧
      hD.singularSet.branchCarrier c ⊆ doublePointSet G G.domain ∧
      doublePointSet G G.domain = doublePointSet D D.domain ∧
      (∀ x ∈ G.domain, ∃ V ∈ 𝓝[G.domain] x, InjOn (⇑G) V) ∧
      (∀ y, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2) ∧
      ∃ (x y : M) (σ : Path x y) (ω : Path y x) (e : loopCircle ≃ₜ frontier G.domain),
        ∀ θ, ⇑G (e θ) = pathToCircle (σ.trans ω) θ := by
  obtain ⟨A, C, U₁, U₂, U₃, P, Q, P', Q', A', _, _, _, _, _, _, _, _, g, f₁, f₂, h, f₃, H, G,
    -, -, hAC, hcover, hg, hcompat, -, -, -, -, -, hdomains, hinter₁₂, hinter₂₃,
    hdisjoint₁₃, hP, hQ, hHdomain, hf₁, hf₂, hf₁seam, hf₂seam, hH₁, hH₂,
    hA'def, -, hA'seam, -, -, hP', hQ', hGdomain, hh, hf₃, hhseam, hf₃seam, hGH, hG₃,
    -, -, -, -, -, -, -, -, -,
    hGimage, hbranch, x, y, σ, ω, e, -, -, hboundaryParam, -⟩ :=
    hD.exists_cross_reglued_cell_of_boundaryBranch hc
  exact ⟨G, hGimage, hbranch,
    hD.doublePointSet_crossReglued_eq hAC hcover hg hcompat hdomains hinter₁₂ hinter₂₃
      hdisjoint₁₃ hHdomain hf₁ hf₂ hf₂seam hH₁ hH₂ hGdomain hh hf₃ hf₃seam hGH hG₃ hbranch,
    hD.locallyInjective_crossReglued hAC hcover hg hcompat hdomains hinter₁₂ hinter₂₃
      hdisjoint₁₃ hP hQ hHdomain hf₁ hf₂ hf₁seam hf₂seam hH₁ hH₂ hA'def hA'seam hP' hQ'
      hGdomain hh hf₃ hhseam hf₃seam hGH hG₃,
    hD.fiber_le_two_crossReglued hAC hg hcompat hdomains hinter₁₂ hinter₂₃ hdisjoint₁₃
      hHdomain hf₁ hf₂ hf₂seam hH₁ hH₂ hGdomain hh hf₃ hf₃seam hGH hG₃,
    x, y, σ, ω, e, hboundaryParam⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedCellFields.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedCellCrossing.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section CrossRegluedCrossing

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D H G : SingularTwoCell M} {BdM B : Set M}
  {A C U₁ U₂ U₃ P Q P' Q' A' : Set (EuclideanSpace ℝ (Fin 2))}
  {g f₁ f₂ h f₃ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

theorem bijOn_crossRegluedPullback_inter_of_isOpen
    (hdomains : U₁ ∪ U₂ ∪ U₃ = D.domain) (hinter₁₂ : U₁ ∩ U₂ = A)
    (hinter₂₃ : U₂ ∩ U₃ = C) (hdisjoint₁₃ : Disjoint U₁ U₃)
    (hHdomain : H.domain = P ∪ Q) (hf₁ : IsPLHomeomorphOn f₁ P U₁)
    (hf₂ : IsPLHomeomorphOn f₂ Q U₂) (hf₂seam : f₂ '' (P ∩ Q) = C)
    (hGdomain : G.domain = P' ∪ Q') (hh : IsPLHomeomorphOn h P' H.domain)
    (hf₃ : IsPLHomeomorphOn f₃ Q' U₃) (hf₃seam : f₃ '' (P' ∩ Q') = C)
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin 2))}
    (hmem : ∀ x ∈ G.domain, (crossRegluedPullback P' P h f₁ f₂ f₃ x ∈ Ω ↔ x ∈ Ω'))
    (hnotA : ∀ u ∈ D.domain ∩ Ω, u ∉ A) (hnotC : ∀ u ∈ D.domain ∩ Ω, u ∉ C) :
    BijOn (crossRegluedPullback P' P h f₁ f₂ f₃) (G.domain ∩ Ω') (D.domain ∩ Ω) := by
  have hmaps := mapsTo_crossRegluedPullback hdomains hHdomain hf₁ hf₂ hGdomain hh hf₃
  have htarget : ∀ x ∈ G.domain ∩ Ω',
      crossRegluedPullback P' P h f₁ f₂ f₃ x ∈ D.domain ∩ Ω :=
    fun x hx => ⟨hmaps hx.1, (hmem x hx.1).mpr hx.2⟩
  refine ⟨htarget, ?_, ?_⟩
  · intro x hx x' hx' hk
    exact eq_of_crossRegluedPullback_eq_of_notMem hinter₁₂ hinter₂₃ hdisjoint₁₃ hHdomain
      hf₁ hf₂ hf₂seam hGdomain hh hf₃ hx.1 hx'.1 hk (hnotA _ (htarget x hx))
  · intro u hu
    obtain ⟨x, hxG, hxu⟩ := exists_mem_crossRegluedPullback_eq hdomains hHdomain hf₁ hf₂
      hf₂seam hGdomain hh hf₃ hf₃seam hu.1 (hnotC u hu)
    exact ⟨x, ⟨hxG, (hmem x hxG).mp (by rw [hxu]; exact hu.2)⟩, hxu⟩

theorem isPiecewiseAffineOn_crossRegluedPullback_inter_of_isOpen
    (hinter₁₂ : U₁ ∩ U₂ = A) (hP : IsPLBall 2 P) (hQ : IsPLBall 2 Q)
    (hHdomain : H.domain = P ∪ Q) (hf₁ : IsPLHomeomorphOn f₁ P U₁)
    (hf₂ : IsPLHomeomorphOn f₂ Q U₂) (hf₁seam : f₁ '' (P ∩ Q) = A)
    (hA'def : A' = Function.invFunOn f₂ Q '' A) (hP' : IsPLBall 2 P')
    (hQ' : IsPLBall 2 Q') (hGdomain : G.domain = P' ∪ Q')
    (hh : IsPLHomeomorphOn h P' H.domain) (hf₃ : IsPLHomeomorphOn f₃ Q' U₃)
    (hhseam : h '' (P' ∩ Q') = A') {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    (hnotA : ∀ x ∈ G.domain ∩ Ω, crossRegluedPullback P' P h f₁ f₂ f₃ x ∉ A) :
    IsPiecewiseAffineOn (crossRegluedPullback P' P h f₁ f₂ f₃) (G.domain ∩ Ω) := by
  have hAU₂ : A ⊆ U₂ := fun w hw => (hinter₁₂.symm.subset hw).2
  have hA'Q : A' ⊆ Q := by
    rw [hA'def]
    rintro _ ⟨v, hv, rfl⟩
    exact hf₂.bijOn.surjOn.mapsTo_invFunOn (hAU₂ hv)
  have hf₂A' : f₂ '' A' = A := by
    rw [hA'def, ← image_comp]
    calc (f₂ ∘ Function.invFunOn f₂ Q) '' A = id '' A :=
          Set.image_congr fun v hv => hf₂.bijOn.invOn_invFunOn.2 (hAU₂ hv)
      _ = A := image_id A
  have hAiff : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ P → (f₁ w ∈ A ↔ w ∈ P ∩ Q) := by
    intro w hw
    rw [← hf₁seam]
    exact hf₁.bijOn.injOn.mem_image_iff inter_subset_left hw
  have hA'iff : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ Q → (f₂ w ∈ A ↔ w ∈ A') := by
    intro w hw
    rw [← hf₂A']
    exact hf₂.bijOn.injOn.mem_image_iff hA'Q hw
  have hhiff : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ P' → (h w ∈ A' ↔ w ∈ P' ∩ Q') := by
    intro w hw
    rw [← hhseam]
    exact hh.bijOn.injOn.mem_image_iff inter_subset_left hw
  have hsheet : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ P' → h w ∈ P ∪ Q := by
    intro w hw
    rw [← hHdomain]
    exact hh.bijOn.mapsTo hw
  have hPopen : IsOpen (Pᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
    hP.isPolyhedron.isClosed.isOpen_compl
  have hQopen : IsOpen (Qᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
    hQ.isPolyhedron.isClosed.isOpen_compl
  have hP'open : IsOpen (P'ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
    hP'.isPolyhedron.isClosed.isOpen_compl
  have hQ'open : IsOpen (Q'ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
    hQ'.isPolyhedron.isClosed.isOpen_compl
  have hconth : ContinuousOn h P' := hh.isPiecewiseAffineOn.continuousOn
  refine isPiecewiseAffineOn_of_locally ?_
  intro x hx
  by_cases hxP' : x ∈ P'
  · by_cases hhxP : h x ∈ P
    · have hhxQ : h x ∉ Q := by
        intro hcon
        have hkx := hnotA x hx
        rw [crossRegluedPullback_eq_left hxP' hhxP] at hkx
        exact hkx ((hAiff hhxP).mpr ⟨hhxP, hcon⟩)
      have hxQ' : x ∉ Q' := fun hcon => hhxQ (hA'Q ((hhiff hxP').mpr ⟨hxP', hcon⟩))
      obtain ⟨W, hWopen, hWeq⟩ := continuousOn_iff'.mp hconth Qᶜ hQopen
      have hOopen : IsOpen (Ω ∩ Q'ᶜ ∩ W) := (hΩ.inter hQ'open).inter hWopen
      refine ⟨Ω ∩ Q'ᶜ ∩ W, hOopen, ⟨⟨hx.2, hxQ'⟩, (hWeq.subset ⟨hhxQ, hxP'⟩).1⟩, ?_⟩
      have hset : G.domain ∩ Ω ∩ (Ω ∩ Q'ᶜ ∩ W) = P' ∩ h ⁻¹' P ∩ (Ω ∩ Q'ᶜ ∩ W) := by
        ext z
        constructor
        · rintro ⟨⟨hzG, -⟩, hzO⟩
          have hzP' : z ∈ P' := (hGdomain.subset hzG).resolve_right hzO.1.2
          exact ⟨⟨hzP', (hsheet hzP').resolve_right (hWeq.superset ⟨hzO.2, hzP'⟩).1⟩, hzO⟩
        · rintro ⟨⟨hzP', -⟩, hzO⟩
          exact ⟨⟨hGdomain.symm.subset (Or.inl hzP'), hzO.1.1⟩, hzO⟩
      rw [hset]
      refine ((hf₁.isPiecewiseAffineOn.comp hh.isPiecewiseAffineOn).inter_of_isOpen
        hOopen).congr ?_
      rintro z ⟨⟨hzP', hzP⟩, -⟩
      exact crossRegluedPullback_eq_left hzP' hzP
    · have hhxQ : h x ∈ Q := (hsheet hxP').resolve_left hhxP
      have hhxA' : h x ∉ A' := by
        intro hcon
        have hkx := hnotA x hx
        rw [crossRegluedPullback_eq_middle hxP' hhxP] at hkx
        exact hkx ((hA'iff hhxQ).mpr hcon)
      have hxQ' : x ∉ Q' := fun hcon => hhxA' ((hhiff hxP').mpr ⟨hxP', hcon⟩)
      obtain ⟨W, hWopen, hWeq⟩ := continuousOn_iff'.mp hconth Pᶜ hPopen
      have hOopen : IsOpen (Ω ∩ Q'ᶜ ∩ W) := (hΩ.inter hQ'open).inter hWopen
      refine ⟨Ω ∩ Q'ᶜ ∩ W, hOopen, ⟨⟨hx.2, hxQ'⟩, (hWeq.subset ⟨hhxP, hxP'⟩).1⟩, ?_⟩
      have hset : G.domain ∩ Ω ∩ (Ω ∩ Q'ᶜ ∩ W) = P' ∩ h ⁻¹' Q ∩ (Ω ∩ Q'ᶜ ∩ W) := by
        ext z
        constructor
        · rintro ⟨⟨hzG, -⟩, hzO⟩
          have hzP' : z ∈ P' := (hGdomain.subset hzG).resolve_right hzO.1.2
          exact ⟨⟨hzP', (hsheet hzP').resolve_left (hWeq.superset ⟨hzO.2, hzP'⟩).1⟩, hzO⟩
        · rintro ⟨⟨hzP', -⟩, hzO⟩
          exact ⟨⟨hGdomain.symm.subset (Or.inl hzP'), hzO.1.1⟩, hzO⟩
      rw [hset]
      refine ((hf₂.isPiecewiseAffineOn.comp hh.isPiecewiseAffineOn).inter_of_isOpen
        hOopen).congr ?_
      rintro z ⟨⟨hzP', -⟩, hzO⟩
      exact crossRegluedPullback_eq_middle hzP' (hWeq.superset ⟨hzO.2, hzP'⟩).1
  · refine ⟨Ω ∩ P'ᶜ, hΩ.inter hP'open, ⟨hx.2, hxP'⟩, ?_⟩
    have hset : G.domain ∩ Ω ∩ (Ω ∩ P'ᶜ) = Q' ∩ (Ω ∩ P'ᶜ) := by
      ext z
      constructor
      · rintro ⟨⟨hzG, -⟩, hzO⟩
        exact ⟨(hGdomain.subset hzG).resolve_left hzO.2, hzO⟩
      · rintro ⟨hzQ', hzO⟩
        exact ⟨⟨hGdomain.symm.subset (Or.inr hzQ'), hzO.1⟩, hzO⟩
    rw [hset]
    refine (hf₃.isPiecewiseAffineOn.inter_of_isOpen (hΩ.inter hP'open)).congr ?_
    rintro z ⟨-, hzO⟩
    exact crossRegluedPullback_eq_right hzO.2

theorem isPiecewiseAffineOn_invFunOn_crossRegluedPullback_inter_of_isOpen
    (hdomains : U₁ ∪ U₂ ∪ U₃ = D.domain) (hinter₁₂ : U₁ ∩ U₂ = A)
    (hinter₂₃ : U₂ ∩ U₃ = C) (hdisjoint₁₃ : Disjoint U₁ U₃)
    (hP : IsPLBall 2 P) (hQ : IsPLBall 2 Q) (hHdomain : H.domain = P ∪ Q)
    (hf₁ : IsPLHomeomorphOn f₁ P U₁) (hf₂ : IsPLHomeomorphOn f₂ Q U₂)
    (hf₂seam : f₂ '' (P ∩ Q) = C) (hGdomain : G.domain = P' ∪ Q')
    (hh : IsPLHomeomorphOn h P' H.domain) (hQ' : IsPLBall 2 Q')
    (hf₃ : IsPLHomeomorphOn f₃ Q' U₃) (hf₃seam : f₃ '' (P' ∩ Q') = C)
    {S Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    (hbij : BijOn (crossRegluedPullback P' P h f₁ f₂ f₃) S (D.domain ∩ Ω))
    (hS : S ⊆ G.domain) (hnotA : ∀ u ∈ D.domain ∩ Ω, u ∉ A)
    (hnotC : ∀ u ∈ D.domain ∩ Ω, u ∉ C) :
    IsPiecewiseAffineOn (Function.invFunOn (crossRegluedPullback P' P h f₁ f₂ f₃) S)
      (D.domain ∩ Ω) := by
  have hU₁closed : IsClosed U₁ := by
    rw [← hf₁.bijOn.image_eq]
    exact (hP.isPolyhedron.isCompact.image_of_continuousOn
      hf₁.isPiecewiseAffineOn.continuousOn).isClosed
  have hU₂closed : IsClosed U₂ := by
    rw [← hf₂.bijOn.image_eq]
    exact (hQ.isPolyhedron.isCompact.image_of_continuousOn
      hf₂.isPiecewiseAffineOn.continuousOn).isClosed
  have hU₃closed : IsClosed U₃ := by
    rw [← hf₃.bijOn.image_eq]
    exact (hQ'.isPolyhedron.isCompact.image_of_continuousOn
      hf₃.isPiecewiseAffineOn.continuousOn).isClosed
  have hPH : P ⊆ H.domain := fun w hw => hHdomain.symm.subset (Or.inl hw)
  have hQH : Q ⊆ H.domain := fun w hw => hHdomain.symm.subset (Or.inr hw)
  have hinv : ∀ u ∈ D.domain ∩ Ω, ∀ x ∈ G.domain,
      crossRegluedPullback P' P h f₁ f₂ f₃ x = u →
      Function.invFunOn (crossRegluedPullback P' P h f₁ f₂ f₃) S u = x := by
    intro u hu x hx hxu
    refine eq_of_crossRegluedPullback_eq_of_notMem hinter₁₂ hinter₂₃ hdisjoint₁₃ hHdomain
      hf₁ hf₂ hf₂seam hGdomain hh hf₃ (hS (hbij.surjOn.mapsTo_invFunOn hu)) hx ?_ ?_
    · rw [hbij.invOn_invFunOn.2 hu, hxu]
    · rw [hbij.invOn_invFunOn.2 hu]
      exact hnotA u hu
  refine isPiecewiseAffineOn_of_locally ?_
  intro u hu
  by_cases hu₁ : u ∈ U₁
  · have hu₂ : u ∉ U₂ := fun hcon => hnotA u hu (hinter₁₂.subset ⟨hu₁, hcon⟩)
    have hu₃ : u ∉ U₃ := Set.disjoint_left.mp hdisjoint₁₃ hu₁
    have hOopen : IsOpen (Ω ∩ (U₂ ∪ U₃)ᶜ) :=
      hΩ.inter (hU₂closed.union hU₃closed).isOpen_compl
    refine ⟨Ω ∩ (U₂ ∪ U₃)ᶜ, hOopen, ⟨hu.2, fun hcon => hcon.elim hu₂ hu₃⟩, ?_⟩
    have hset : D.domain ∩ Ω ∩ (Ω ∩ (U₂ ∪ U₃)ᶜ) = U₁ ∩ (Ω ∩ (U₂ ∪ U₃)ᶜ) := by
      ext z
      constructor
      · rintro ⟨⟨hzD, -⟩, hzO⟩
        rcases hdomains.symm.subset hzD with (hz | hz) | hz
        · exact ⟨hz, hzO⟩
        · exact absurd (Or.inl hz) hzO.2
        · exact absurd (Or.inr hz) hzO.2
      · rintro ⟨hz₁, hzO⟩
        exact ⟨⟨hdomains.subset (Or.inl (Or.inl hz₁)), hzO.1⟩, hzO⟩
    rw [hset]
    have hcomp : IsPiecewiseAffineOn
        (Function.invFunOn h P' ∘ Function.invFunOn f₁ P) U₁ := by
      have hc := hh.isPiecewiseAffineOn_invFunOn.comp hf₁.isPiecewiseAffineOn_invFunOn
      have hsub : U₁ ⊆ Function.invFunOn f₁ P ⁻¹' H.domain :=
        fun w hw => hPH (hf₁.bijOn.surjOn.mapsTo_invFunOn hw)
      rwa [inter_eq_left.mpr hsub] at hc
    refine (hcomp.inter_of_isOpen hOopen).congr ?_
    rintro z ⟨hz₁, hzO⟩
    have hzD : z ∈ D.domain ∩ Ω := ⟨hdomains.subset (Or.inl (Or.inl hz₁)), hzO.1⟩
    have hzP : Function.invFunOn f₁ P z ∈ P := hf₁.bijOn.surjOn.mapsTo_invFunOn hz₁
    have hzf : f₁ (Function.invFunOn f₁ P z) = z := hf₁.bijOn.invOn_invFunOn.2 hz₁
    have hzP' : Function.invFunOn h P' (Function.invFunOn f₁ P z) ∈ P' :=
      hh.bijOn.surjOn.mapsTo_invFunOn (hPH hzP)
    have hzh : h (Function.invFunOn h P' (Function.invFunOn f₁ P z))
        = Function.invFunOn f₁ P z := hh.bijOn.invOn_invFunOn.2 (hPH hzP)
    have hval : crossRegluedPullback P' P h f₁ f₂ f₃
        (Function.invFunOn h P' (Function.invFunOn f₁ P z)) = z := by
      rw [crossRegluedPullback_eq_left hzP' (by rw [hzh]; exact hzP), hzh, hzf]
    exact hinv z hzD (Function.invFunOn h P' (Function.invFunOn f₁ P z))
      (hGdomain.symm.subset (Or.inl hzP')) hval
  · by_cases hu₂ : u ∈ U₂
    · have hu₃ : u ∉ U₃ := fun hcon => hnotC u hu (hinter₂₃.subset ⟨hu₂, hcon⟩)
      have hOopen : IsOpen (Ω ∩ (U₁ ∪ U₃)ᶜ) :=
        hΩ.inter (hU₁closed.union hU₃closed).isOpen_compl
      refine ⟨Ω ∩ (U₁ ∪ U₃)ᶜ, hOopen, ⟨hu.2, fun hcon => hcon.elim hu₁ hu₃⟩, ?_⟩
      have hset : D.domain ∩ Ω ∩ (Ω ∩ (U₁ ∪ U₃)ᶜ) = U₂ ∩ (Ω ∩ (U₁ ∪ U₃)ᶜ) := by
        ext z
        constructor
        · rintro ⟨⟨hzD, -⟩, hzO⟩
          rcases hdomains.symm.subset hzD with (hz | hz) | hz
          · exact absurd (Or.inl hz) hzO.2
          · exact ⟨hz, hzO⟩
          · exact absurd (Or.inr hz) hzO.2
        · rintro ⟨hz₂, hzO⟩
          exact ⟨⟨hdomains.subset (Or.inl (Or.inr hz₂)), hzO.1⟩, hzO⟩
      rw [hset]
      have hcomp : IsPiecewiseAffineOn
          (Function.invFunOn h P' ∘ Function.invFunOn f₂ Q) U₂ := by
        have hc := hh.isPiecewiseAffineOn_invFunOn.comp hf₂.isPiecewiseAffineOn_invFunOn
        have hsub : U₂ ⊆ Function.invFunOn f₂ Q ⁻¹' H.domain :=
          fun w hw => hQH (hf₂.bijOn.surjOn.mapsTo_invFunOn hw)
        rwa [inter_eq_left.mpr hsub] at hc
      refine (hcomp.inter_of_isOpen hOopen).congr ?_
      rintro z ⟨hz₂, hzO⟩
      have hzD : z ∈ D.domain ∩ Ω := ⟨hdomains.subset (Or.inl (Or.inr hz₂)), hzO.1⟩
      have hzQ : Function.invFunOn f₂ Q z ∈ Q := hf₂.bijOn.surjOn.mapsTo_invFunOn hz₂
      have hzf : f₂ (Function.invFunOn f₂ Q z) = z := hf₂.bijOn.invOn_invFunOn.2 hz₂
      have hzPnot : Function.invFunOn f₂ Q z ∉ P := by
        intro hcon
        refine hnotC z hzD ?_
        rw [← hzf, ← hf₂seam]
        exact ⟨Function.invFunOn f₂ Q z, ⟨hcon, hzQ⟩, rfl⟩
      have hzP' : Function.invFunOn h P' (Function.invFunOn f₂ Q z) ∈ P' :=
        hh.bijOn.surjOn.mapsTo_invFunOn (hQH hzQ)
      have hzh : h (Function.invFunOn h P' (Function.invFunOn f₂ Q z))
          = Function.invFunOn f₂ Q z := hh.bijOn.invOn_invFunOn.2 (hQH hzQ)
      have hval : crossRegluedPullback P' P h f₁ f₂ f₃
          (Function.invFunOn h P' (Function.invFunOn f₂ Q z)) = z := by
        rw [crossRegluedPullback_eq_middle hzP' (by rw [hzh]; exact hzPnot), hzh, hzf]
      exact hinv z hzD (Function.invFunOn h P' (Function.invFunOn f₂ Q z))
        (hGdomain.symm.subset (Or.inl hzP')) hval
    · have hOopen : IsOpen (Ω ∩ (U₁ ∪ U₂)ᶜ) :=
        hΩ.inter (hU₁closed.union hU₂closed).isOpen_compl
      refine ⟨Ω ∩ (U₁ ∪ U₂)ᶜ, hOopen, ⟨hu.2, fun hcon => hcon.elim hu₁ hu₂⟩, ?_⟩
      have hset : D.domain ∩ Ω ∩ (Ω ∩ (U₁ ∪ U₂)ᶜ) = U₃ ∩ (Ω ∩ (U₁ ∪ U₂)ᶜ) := by
        ext z
        constructor
        · rintro ⟨⟨hzD, -⟩, hzO⟩
          rcases hdomains.symm.subset hzD with (hz | hz) | hz
          · exact absurd (Or.inl hz) hzO.2
          · exact absurd (Or.inr hz) hzO.2
          · exact ⟨hz, hzO⟩
        · rintro ⟨hz₃, hzO⟩
          exact ⟨⟨hdomains.subset (Or.inr hz₃), hzO.1⟩, hzO⟩
      rw [hset]
      refine (hf₃.isPiecewiseAffineOn_invFunOn.inter_of_isOpen hOopen).congr ?_
      rintro z ⟨hz₃, hzO⟩
      have hzD : z ∈ D.domain ∩ Ω := ⟨hdomains.subset (Or.inr hz₃), hzO.1⟩
      have hzQ' : Function.invFunOn f₃ Q' z ∈ Q' := hf₃.bijOn.surjOn.mapsTo_invFunOn hz₃
      have hzf : f₃ (Function.invFunOn f₃ Q' z) = z := hf₃.bijOn.invOn_invFunOn.2 hz₃
      have hzP'not : Function.invFunOn f₃ Q' z ∉ P' := by
        intro hcon
        refine hnotC z hzD ?_
        rw [← hzf, ← hf₃seam]
        exact ⟨Function.invFunOn f₃ Q' z, ⟨hcon, hzQ'⟩, rfl⟩
      have hval : crossRegluedPullback P' P h f₁ f₂ f₃ (Function.invFunOn f₃ Q' z) = z := by
        rw [crossRegluedPullback_eq_right hzP'not, hzf]
      exact hinv z hzD (Function.invFunOn f₃ Q' z)
        (hGdomain.symm.subset (Or.inr hzQ')) hval

theorem NormalSingularCellData.crossing_crossReglued_of_notMem_branchCarrier [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    (hAC : Disjoint A C) (hcover : hD.branchPreimage c = A ∪ C)
    (hg : IsPLHomeomorphOn g A C) (hcompat : EqOn D (D ∘ g) A)
    (hdomains : U₁ ∪ U₂ ∪ U₃ = D.domain) (hinter₁₂ : U₁ ∩ U₂ = A)
    (hinter₂₃ : U₂ ∩ U₃ = C) (hdisjoint₁₃ : Disjoint U₁ U₃)
    (hP : IsPLBall 2 P) (hQ : IsPLBall 2 Q) (hHdomain : H.domain = P ∪ Q)
    (hf₁ : IsPLHomeomorphOn f₁ P U₁) (hf₂ : IsPLHomeomorphOn f₂ Q U₂)
    (hf₁seam : f₁ '' (P ∩ Q) = A) (hf₂seam : f₂ '' (P ∩ Q) = C)
    (hH₁ : EqOn H (D ∘ f₁) P) (hH₂ : EqOn H (D ∘ f₂) Q)
    (hA'def : A' = Function.invFunOn f₂ Q '' A)
    (hP' : IsPLBall 2 P') (hQ' : IsPLBall 2 Q') (hGdomain : G.domain = P' ∪ Q')
    (hh : IsPLHomeomorphOn h P' H.domain) (hf₃ : IsPLHomeomorphOn f₃ Q' U₃)
    (hhseam : h '' (P' ∩ Q') = A') (hf₃seam : f₃ '' (P' ∩ Q') = C)
    (hGH : EqOn G (H ∘ h) P') (hG₃ : EqOn G (D ∘ f₃) Q')
    (hbranch : hD.singularSet.branchCarrier c ⊆ doublePointSet G G.domain) :
    ∀ y ∈ doublePointSet G G.domain, y ∉ hD.singularSet.branchCarrier c →
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑G) (G.domain ∩ ⇑G ⁻¹' e.source)
          (⇑e '' (e.source ∩ BdM)) (e y) := by
  have hdouble := hD.doublePointSet_crossReglued_eq hAC hcover hg hcompat hdomains hinter₁₂
    hinter₂₃ hdisjoint₁₃ hHdomain hf₁ hf₂ hf₂seam hH₁ hH₂ hGdomain hh hf₃ hf₃seam hGH hG₃
    hbranch
  intro y hy hybranch
  obtain ⟨e, he, hye, hcross⟩ := hD.crossing y (hdouble.subset hy)
  refine ⟨e, he, hye, ?_⟩
  obtain ⟨N, hNopen, hyN, hNsub, hNbranch⟩ :
      ∃ N : Set M, IsOpen N ∧ y ∈ N ∧ N ⊆ e.source ∧
        Disjoint N (hD.singularSet.branchCarrier c) :=
    ⟨e.source \ hD.singularSet.branchCarrier c,
      e.open_source.sdiff (hD.singularSet.branchCarrier_isCompact c).isClosed,
      ⟨hye, hybranch⟩, Set.sdiff_subset, Set.disjoint_left.mpr fun z hz hz' => hz.2 hz'⟩
  have hV : IsOpen (⇑e '' N) := e.isOpen_image_of_subset_source hNopen hNsub
  have hyV : e y ∈ ⇑e '' N := mem_image_of_mem _ hyN
  have hshrink : D.domain ∩ ⇑D ⁻¹' e.source ∩ (⇑e ∘ ⇑D) ⁻¹' (⇑e '' N) =
      D.domain ∩ ⇑D ⁻¹' N := by
    ext w
    constructor
    · rintro ⟨⟨hwD, hwe⟩, hwV⟩
      obtain ⟨m, hm, hme⟩ := hwV
      have hmeq : m = ⇑D w := e.injOn (hNsub hm) hwe hme
      exact ⟨hwD, by rw [mem_preimage, ← hmeq]; exact hm⟩
    · rintro ⟨hwD, hwN⟩
      exact ⟨⟨hwD, hNsub hwN⟩, ⟨⇑D w, hwN, rfl⟩⟩
  have hcross₀ : HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑D) (D.domain ∩ ⇑D ⁻¹' N)
      (⇑e '' (e.source ∩ BdM)) (e y) := by
    have hloc := hcross.inter_preimage_of_isOpen hV hyV
    rwa [hshrink] at hloc
  obtain ⟨Ω, hΩopen, hΩ⟩ := continuousOn_iff'.mp D.continuousOn N hNopen
  obtain ⟨Ω', hΩ'open, hΩ'⟩ := continuousOn_iff'.mp G.continuousOn N hNopen
  have hDΩ : D.domain ∩ Ω = D.domain ∩ ⇑D ⁻¹' N := by
    rw [inter_comm D.domain Ω, ← hΩ, inter_comm (⇑D ⁻¹' N) D.domain]
  have hGΩ : G.domain ∩ Ω' = G.domain ∩ ⇑G ⁻¹' N := by
    rw [inter_comm G.domain Ω', ← hΩ', inter_comm (⇑G ⁻¹' N) G.domain]
  have hmaps := mapsTo_crossRegluedPullback hdomains hHdomain hf₁ hf₂ hGdomain hh hf₃
  have hmapk := map_crossRegluedPullback hHdomain hH₁ hH₂ hGdomain hh hGH hG₃
  have hmem : ∀ x ∈ G.domain, (crossRegluedPullback P' P h f₁ f₂ f₃ x ∈ Ω ↔ x ∈ Ω') := by
    intro x hx
    constructor
    · intro hxΩ
      have hk : crossRegluedPullback P' P h f₁ f₂ f₃ x ∈ D.domain ∩ ⇑D ⁻¹' N := by
        rw [← hDΩ]
        exact ⟨hmaps hx, hxΩ⟩
      have hGx : x ∈ G.domain ∩ ⇑G ⁻¹' N := ⟨hx, by rw [mem_preimage, ← hmapk x hx]; exact hk.2⟩
      rw [← hGΩ] at hGx
      exact hGx.2
    · intro hxΩ'
      have hGx : x ∈ G.domain ∩ ⇑G ⁻¹' N := by
        rw [← hGΩ]
        exact ⟨hx, hxΩ'⟩
      have hk : crossRegluedPullback P' P h f₁ f₂ f₃ x ∈ D.domain ∩ ⇑D ⁻¹' N :=
        ⟨hmaps hx, by rw [mem_preimage, hmapk x hx]; exact hGx.2⟩
      rw [← hDΩ] at hk
      exact hk.2
  have hnotAC : ∀ u ∈ D.domain ∩ Ω, u ∉ A ∪ C := by
    intro u hu hmemAC
    rw [hDΩ] at hu
    have hpre : u ∈ hD.branchPreimage c := by
      rw [hcover]
      exact hmemAC
    exact Set.disjoint_left.mp hNbranch hu.2 hpre.2
  have hnotA : ∀ u ∈ D.domain ∩ Ω, u ∉ A := fun u hu hA => hnotAC u hu (Or.inl hA)
  have hnotC : ∀ u ∈ D.domain ∩ Ω, u ∉ C := fun u hu hC => hnotAC u hu (Or.inr hC)
  have hbij := bijOn_crossRegluedPullback_inter_of_isOpen hdomains hinter₁₂ hinter₂₃
    hdisjoint₁₃ hHdomain hf₁ hf₂ hf₂seam hGdomain hh hf₃ hf₃seam hmem hnotA hnotC
  have hPL : IsPLHomeomorphOn (crossRegluedPullback P' P h f₁ f₂ f₃) (G.domain ∩ Ω')
      (D.domain ∩ Ω) :=
    ⟨hbij, isPiecewiseAffineOn_crossRegluedPullback_inter_of_isOpen hinter₁₂ hP hQ hHdomain
      hf₁ hf₂ hf₁seam hA'def hP' hQ' hGdomain hh hf₃ hhseam hΩ'open
      (fun x hx => hnotA _ (hbij.mapsTo hx)),
      isPiecewiseAffineOn_invFunOn_crossRegluedPullback_inter_of_isOpen hdomains hinter₁₂
        hinter₂₃ hdisjoint₁₃ hP hQ hHdomain hf₁ hf₂ hf₂seam hGdomain hh hQ' hf₃ hf₃seam
        hΩopen hbij inter_subset_left hnotA hnotC⟩
  have hcross₁ : HasPLNormalDoubleCrossingAt
      ((⇑e ∘ ⇑D) ∘ crossRegluedPullback P' P h f₁ f₂ f₃) (G.domain ∩ Ω')
      (⇑e '' (e.source ∩ BdM)) (e y) := by
    rw [← hDΩ] at hcross₀
    exact hcross₀.precomp_isPLHomeomorphOn hPL
  have hcross₂ : HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑G) (G.domain ∩ Ω')
      (⇑e '' (e.source ∩ BdM)) (e y) :=
    hcross₁.congr_source fun z hz => by
      simp only [Function.comp_apply]
      rw [hmapk z hz.1]
  have hsub : G.domain ∩ Ω' ⊆ G.domain ∩ ⇑G ⁻¹' e.source := by
    rw [hGΩ]
    exact fun z hz => ⟨hz.1, hNsub hz.2⟩
  have hstep : G.domain ∩ ⇑G ⁻¹' e.source ∩ (⇑e ∘ ⇑G) ⁻¹' (⇑e '' N) ⊆ G.domain ∩ Ω' := by
    rintro z ⟨⟨hzG, hze⟩, hzV⟩
    obtain ⟨m, hm, hme⟩ := hzV
    have hmeq : m = ⇑G z := e.injOn (hNsub hm) hze hme
    rw [hGΩ]
    exact ⟨hzG, by rw [mem_preimage, ← hmeq]; exact hm⟩
  have hfib := eventually_inter_preimage_singleton_subset (g := ⇑e ∘ ⇑G)
    (G.domain ∩ ⇑G ⁻¹' e.source) hV hyV
  refine hcross₂.mono_of_subset hsub Subset.rfl
    (fun a ha _ => ⟨Ω', hΩ'open.mem_nhds ha.2, fun z hz => ⟨hz.1.1, hz.2⟩⟩) ?_
  filter_upwards [hfib] with z hz
  exact fun w hw => hstep (hz hw)

end CrossRegluedCrossing

theorem NormalSingularCellData.exists_cross_reglued_cell_crossing_of_boundaryBranch
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
    {D : SingularTwoCell M} {BdM B : Set M} (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (hc : hD.singularSet.IsBoundaryBranch c) :
    ∃ G : SingularTwoCell M,
      ⇑G '' G.domain ⊆ ⇑D '' D.domain ∧
      hD.singularSet.branchCarrier c ⊆ doublePointSet G G.domain ∧
      doublePointSet G G.domain = doublePointSet D D.domain ∧
      (∀ x ∈ G.domain, ∃ V ∈ 𝓝[G.domain] x, InjOn (⇑G) V) ∧
      (∀ y, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2) ∧
      (∀ y ∈ doublePointSet G G.domain, y ∉ hD.singularSet.branchCarrier c →
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑G) (G.domain ∩ ⇑G ⁻¹' e.source)
            (⇑e '' (e.source ∩ BdM)) (e y)) ∧
      ∃ (x y : M) (σ : Path x y) (ω : Path y x) (e : loopCircle ≃ₜ frontier G.domain),
        ∀ θ, ⇑G (e θ) = pathToCircle (σ.trans ω) θ := by
  obtain ⟨A, C, U₁, U₂, U₃, P, Q, P', Q', A', _, _, _, _, _, _, _, _, g, f₁, f₂, h, f₃, H, G,
    -, -, hAC, hcover, hg, hcompat, -, -, -, -, -, hdomains, hinter₁₂, hinter₂₃,
    hdisjoint₁₃, hP, hQ, hHdomain, hf₁, hf₂, hf₁seam, hf₂seam, hH₁, hH₂,
    hA'def, -, hA'seam, -, -, hP', hQ', hGdomain, hh, hf₃, hhseam, hf₃seam, hGH, hG₃,
    -, -, -, -, -, -, -, -, -,
    hGimage, hbranch, x, y, σ, ω, e, -, -, hboundaryParam, -⟩ :=
    hD.exists_cross_reglued_cell_of_boundaryBranch hc
  exact ⟨G, hGimage, hbranch,
    hD.doublePointSet_crossReglued_eq hAC hcover hg hcompat hdomains hinter₁₂ hinter₂₃
      hdisjoint₁₃ hHdomain hf₁ hf₂ hf₂seam hH₁ hH₂ hGdomain hh hf₃ hf₃seam hGH hG₃ hbranch,
    hD.locallyInjective_crossReglued hAC hcover hg hcompat hdomains hinter₁₂ hinter₂₃
      hdisjoint₁₃ hP hQ hHdomain hf₁ hf₂ hf₁seam hf₂seam hH₁ hH₂ hA'def hA'seam hP' hQ'
      hGdomain hh hf₃ hhseam hf₃seam hGH hG₃,
    hD.fiber_le_two_crossReglued hAC hg hcompat hdomains hinter₁₂ hinter₂₃ hdisjoint₁₃
      hHdomain hf₁ hf₂ hf₂seam hH₁ hH₂ hGdomain hh hf₃ hf₃seam hGH hG₃,
    hD.crossing_crossReglued_of_notMem_branchCarrier hAC hcover hg hcompat hdomains hinter₁₂
      hinter₂₃ hdisjoint₁₃ hP hQ hHdomain hf₁ hf₂ hf₁seam hf₂seam hH₁ hH₂ hA'def hP' hQ'
      hGdomain hh hf₃ hhseam hf₃seam hGH hG₃ hbranch,
    x, y, σ, ω, e, hboundaryParam⟩

theorem NormalSingularCellData.exists_cross_reglued_cell_crossing_outside_of_boundaryBranch
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
    {D : SingularTwoCell M} {BdM B : Set M} (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (hc : hD.singularSet.IsBoundaryBranch c) {U : Set M}
    (hU : hD.singularSet.branchCarrier c ⊆ U) :
    ∃ G : SingularTwoCell M,
      ⇑G '' G.domain ⊆ ⇑D '' D.domain ∧
      hD.singularSet.branchCarrier c ⊆ doublePointSet G G.domain ∧
      doublePointSet G G.domain = doublePointSet D D.domain ∧
      (∀ x ∈ G.domain, ∃ V ∈ 𝓝[G.domain] x, InjOn (⇑G) V) ∧
      (∀ y, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2) ∧
      (∀ y ∈ doublePointSet G G.domain, y ∉ U →
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑G) (G.domain ∩ ⇑G ⁻¹' e.source)
            (⇑e '' (e.source ∩ BdM)) (e y)) ∧
      ∃ (x y : M) (σ : Path x y) (ω : Path y x) (e : loopCircle ≃ₜ frontier G.domain),
        ∀ θ, ⇑G (e θ) = pathToCircle (σ.trans ω) θ := by
  obtain ⟨G, hGimage, hbranch, hdouble, hinj, hfiber, hcross, hrest⟩ :=
    hD.exists_cross_reglued_cell_crossing_of_boundaryBranch hc
  exact ⟨G, hGimage, hbranch, hdouble, hinj, hfiber,
    fun y hy hyU => hcross y hy fun hmem => hyU (hU hmem), hrest⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedCellCrossing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SeamBoundaryHomotopy.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v w

theorem continuous_crossSeamChordPos : Continuous crossSeamChordPos := by
  unfold crossSeamChordPos
  exact (((continuous_fst.add continuous_snd).add continuous_const).div_const 2).prodMk
    (((continuous_fst.add continuous_snd).sub continuous_const).div_const 2)

theorem continuous_crossSeamChordNeg : Continuous crossSeamChordNeg := by
  unfold crossSeamChordNeg
  exact (((continuous_fst.add continuous_snd).sub continuous_const).div_const 2).prodMk
    (((continuous_fst.add continuous_snd).add continuous_const).div_const 2)

theorem continuous_crossSeamResolvePos : Continuous crossSeamResolvePos := by
  unfold crossSeamResolvePos
  exact continuous_crossSeamChordPos.prodMap continuous_id

theorem continuous_crossSeamResolveNeg : Continuous crossSeamResolveNeg := by
  unfold crossSeamResolveNeg
  exact continuous_crossSeamChordNeg.prodMap continuous_id

theorem continuous_crossSeamResolve : Continuous crossSeamResolve := by
  have hcover : (({true} : Set Bool) ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))) ∪
      (({false} : Set Bool) ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))) = univ := by
    ext ⟨b, x⟩
    cases b <;> simp
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ ((isClosed_discrete _).prod isClosed_univ)
    ((isClosed_discrete _).prod isClosed_univ)
  · refine ContinuousOn.congr
      (f := fun q : Bool × ((ℝ × ℝ) × ℝ) => crossSeamResolvePos q.2) ?_ ?_
    · exact (continuous_crossSeamResolvePos.comp continuous_snd).continuousOn
    · rintro ⟨b, x⟩ ⟨hb, -⟩
      rw [Set.mem_singleton_iff] at hb
      subst hb
      exact crossSeamResolve_true x
  · refine ContinuousOn.congr
      (f := fun q : Bool × ((ℝ × ℝ) × ℝ) => crossSeamResolveNeg q.2) ?_ ?_
    · exact (continuous_crossSeamResolveNeg.comp continuous_snd).continuousOn
    · rintro ⟨b, x⟩ ⟨hb, -⟩
      rw [Set.mem_singleton_iff] at hb
      subst hb
      exact crossSeamResolve_false x

noncomputable def crossSeamResolveHomotopy (s : ℝ) (q : Bool × ((ℝ × ℝ) × ℝ)) : (ℝ × ℝ) × ℝ :=
  ((1 - s) • q.2.1 + s • (crossSeamResolve q).1, q.2.2)

theorem crossSeamResolveHomotopy_snd (s : ℝ) (q : Bool × ((ℝ × ℝ) × ℝ)) :
    (crossSeamResolveHomotopy s q).2 = q.2.2 := rfl

theorem crossSeamResolveHomotopy_zero (q : Bool × ((ℝ × ℝ) × ℝ)) :
    crossSeamResolveHomotopy 0 q = crossSeamInclude q := by
  simp [crossSeamResolveHomotopy, crossSeamInclude]

theorem crossSeamResolveHomotopy_one (q : Bool × ((ℝ × ℝ) × ℝ)) :
    crossSeamResolveHomotopy 1 q = crossSeamResolve q := by
  obtain ⟨b, x⟩ := q
  refine Prod.ext ?_ ?_
  · simp [crossSeamResolveHomotopy]
  · cases b
    · exact (crossSeamResolveNeg_snd x).symm
    · exact (crossSeamResolvePos_snd x).symm

theorem continuous_crossSeamResolveHomotopy :
    Continuous fun z : ℝ × (Bool × ((ℝ × ℝ) × ℝ)) => crossSeamResolveHomotopy z.1 z.2 := by
  unfold crossSeamResolveHomotopy
  refine Continuous.prodMk ?_ continuous_snd.snd.snd
  exact ((continuous_const.sub continuous_fst).smul continuous_snd.snd.fst).add
    (continuous_fst.smul (continuous_crossSeamResolve.comp continuous_snd).fst)

theorem crossSeamResolveHomotopy_mem_endDisk {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {q : Bool × ((ℝ × ℝ) × ℝ)} (hq : q ∈ bentSource) :
    crossSeamResolveHomotopy s q ∈ spliceSquare ×ˢ ({q.2.2} : Set ℝ) := by
  obtain ⟨b, x⟩ := q
  have hs0 : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
  have hsum : (1 - s) + s = 1 := by ring
  rcases mem_bentSource.mp hq with ⟨hb, hx⟩ | ⟨hb, hx⟩ <;> subst hb
  · refine segment_crossSeamResolvePos_subset hx ⟨1 - s, s, hs0, hs.1, hsum, ?_⟩
    refine Prod.ext rfl ?_
    have h2 : (crossSeamResolvePos x).2 = x.2 := crossSeamResolvePos_snd x
    simp only [Prod.snd_add, Prod.smul_snd, h2, smul_eq_mul, crossSeamResolveHomotopy_snd]
    ring
  · refine segment_crossSeamResolveNeg_subset hx ⟨1 - s, s, hs0, hs.1, hsum, ?_⟩
    refine Prod.ext rfl ?_
    have h2 : (crossSeamResolveNeg x).2 = x.2 := crossSeamResolveNeg_snd x
    simp only [Prod.snd_add, Prod.smul_snd, h2, smul_eq_mul, crossSeamResolveHomotopy_snd]
    ring

theorem crossSeamResolveHomotopy_mem_spliceCylinder {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {q : Bool × ((ℝ × ℝ) × ℝ)} (hq : q ∈ bentSource) :
    crossSeamResolveHomotopy s q ∈ spliceCylinder := by
  have hbase : q.2.2 ∈ Icc (0 : ℝ) 1 := by
    rcases mem_bentSource.mp hq with ⟨-, hx⟩ | ⟨-, hx⟩
    · exact hx.2
    · exact hx.2
  exact ⟨(crossSeamResolveHomotopy_mem_endDisk hs hq).1, hbase⟩

theorem crossSeamResolveHomotopy_eq_of_mem_lateral (s : ℝ) {q : Bool × ((ℝ × ℝ) × ℝ)}
    (hq : q ∈ bentSource) (hlat : q.2.1 ∈ spliceSquareBoundary) :
    crossSeamResolveHomotopy s q = q.2 := by
  obtain ⟨b, x⟩ := q
  have hfix : (crossSeamResolve (b, x)).1 = x.1 := by
    rcases mem_bentSource.mp hq with ⟨hb, hx⟩ | ⟨hb, hx⟩ <;> subst hb
    · have hid : crossSeamResolvePos x = x :=
        crossSeamResolvePos_eqOn_lateral
          (⟨hx, hlat, hx.2⟩ : x ∈ bentSheetPos ∩ (spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1))
      rw [crossSeamResolve_true, hid]
    · have hid : crossSeamResolveNeg x = x :=
        crossSeamResolveNeg_eqOn_lateral
          (⟨hx, hlat, hx.2⟩ : x ∈ bentSheetNeg ∩ (spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1))
      rw [crossSeamResolve_false, hid]
  refine Prod.ext ?_ rfl
  change (1 - s) • x.1 + s • (crossSeamResolve (b, x)).1 = x.1
  rw [hfix, ← add_smul, show (1 - s) + s = (1 : ℝ) by ring, one_smul]

theorem exists_lift_homotopic_of_crossSeamBoundary
    {M : Type u} [TopologicalSpace M] {X : Type v} [TopologicalSpace X] {Θ : Type w}
    [TopologicalSpace Θ] {ρ : X → M} (hρ : IsEmbedding ρ)
    {chart : (ℝ × ℝ) × ℝ → M} (hchart : ContinuousOn chart spliceCylinder)
    {Ω₁ Ω₂ : Set Θ} (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂) (hcover : Ω₁ ∪ Ω₂ = univ)
    {co : Θ → Bool × ((ℝ × ℝ) × ℝ)} (hco : ContinuousOn co Ω₁)
    (hsource : MapsTo co Ω₁ bentSource) {g h : C(Θ, M)}
    (hraw : ∀ θ ∈ Ω₁, g θ = chart (crossSeamInclude (co θ)))
    (hres : ∀ θ ∈ Ω₁, h θ = chart (crossSeamResolve (co θ)))
    (hrest : ∀ θ ∈ Ω₂, h θ = g θ)
    (hlateral : ∀ θ ∈ Ω₁ ∩ Ω₂, (co θ).2.1 ∈ spliceSquareBoundary)
    (hends : ∀ θ ∈ Ω₁, (co θ).2.2 = 0 ∨ (co θ).2.2 = 1)
    (hdisk : chart '' spliceEndDisks ⊆ Set.range ρ)
    (γ : C(Θ, X)) (hγ : ∀ θ, ρ (γ θ) = g θ) :
    ∃ (δ : C(Θ, X)) (H : ContinuousMap.Homotopy γ δ), (∀ θ, ρ (δ θ) = h θ) ∧
      (∀ θ ∈ Ω₂, ∀ s : unitInterval, H (s, θ) = γ θ) ∧
      ∀ θ ∈ Ω₁, ∀ s : unitInterval,
        ρ (H (s, θ)) ∈ chart '' (spliceSquare ×ˢ ({(co θ).2.2} : Set ℝ)) := by
  classical
  obtain ⟨F, hFstrip, hFout⟩ :
      ∃ F : unitInterval × Θ → M,
        (∀ z : unitInterval × Θ, z.2 ∈ Ω₁ →
            F z = chart (crossSeamResolveHomotopy (z.1 : ℝ) (co z.2))) ∧
          ∀ z : unitInterval × Θ, z.2 ∉ Ω₁ → F z = g z.2 :=
    ⟨fun z => if z.2 ∈ Ω₁ then chart (crossSeamResolveHomotopy (z.1 : ℝ) (co z.2)) else g z.2,
      fun _ hz => ite_eq_left hz, fun _ hz => ite_eq_right hz⟩
  have hother : ∀ θ : Θ, θ ∉ Ω₁ → θ ∈ Ω₂ := by
    intro θ hθ
    have hmem : θ ∈ Ω₁ ∪ Ω₂ := by rw [hcover]; exact mem_univ θ
    exact hmem.resolve_left hθ
  have hstat : ∀ z : unitInterval × Θ, z.2 ∈ Ω₂ → F z = g z.2 := by
    intro z hz
    by_cases hz₁ : z.2 ∈ Ω₁
    · rw [hFstrip z hz₁,
        crossSeamResolveHomotopy_eq_of_mem_lateral _ (hsource hz₁) (hlateral z.2 ⟨hz₁, hz⟩)]
      exact (hraw z.2 hz₁).symm
    · exact hFout z hz₁
  have hcyl : ∀ z : unitInterval × Θ, z.2 ∈ Ω₁ →
      crossSeamResolveHomotopy (z.1 : ℝ) (co z.2) ∈ spliceCylinder := fun z hz =>
    crossSeamResolveHomotopy_mem_spliceCylinder z.1.2 (hsource hz)
  have hcont : Continuous F := by
    rw [← continuousOn_univ]
    have huniv : (univ : Set (unitInterval × Θ)) = univ ×ˢ Ω₁ ∪ univ ×ˢ Ω₂ := by
      rw [← Set.prod_union, hcover, Set.univ_prod_univ]
    rw [huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hΩ₁)
      (isClosed_univ.prod hΩ₂)
    · have hinner : ContinuousOn (fun z : unitInterval × Θ => ((z.1 : ℝ), co z.2))
          (univ ×ˢ Ω₁) :=
        ((continuous_subtype_val.comp continuous_fst).continuousOn).prodMk
          (hco.comp continuous_snd.continuousOn fun z hz => hz.2)
      have hmodel : ContinuousOn
          (fun z : unitInterval × Θ => crossSeamResolveHomotopy (z.1 : ℝ) (co z.2))
          (univ ×ˢ Ω₁) :=
        continuous_crossSeamResolveHomotopy.comp_continuousOn
          (f := fun z : unitInterval × Θ => ((z.1 : ℝ), co z.2)) hinner
      have hcomp : ContinuousOn
          (fun z : unitInterval × Θ => chart (crossSeamResolveHomotopy (z.1 : ℝ) (co z.2)))
          (univ ×ˢ Ω₁) :=
        ContinuousOn.comp hchart hmodel fun z hz => hcyl z hz.2
      exact ContinuousOn.congr hcomp fun z hz => hFstrip z hz.2
    · exact ContinuousOn.congr ((g.continuous.comp continuous_snd).continuousOn)
        fun z hz => hstat z hz.2
  have hF0 : ∀ θ : Θ, F (0, θ) = g θ := by
    intro θ
    by_cases hθ : θ ∈ Ω₁
    · rw [hFstrip (0, θ) hθ]
      simp only [Set.Icc.coe_zero, crossSeamResolveHomotopy_zero]
      exact (hraw θ hθ).symm
    · exact hFout (0, θ) hθ
  have hF1 : ∀ θ : Θ, F (1, θ) = h θ := by
    intro θ
    by_cases hθ : θ ∈ Ω₁
    · rw [hFstrip (1, θ) hθ]
      simp only [Set.Icc.coe_one, crossSeamResolveHomotopy_one]
      exact (hres θ hθ).symm
    · rw [hFout (1, θ) hθ]
      exact (hrest θ (hother θ hθ)).symm
  have hFrange : ∀ z : unitInterval × Θ, F z ∈ range ρ := by
    intro z
    by_cases hz : z.2 ∈ Ω₁
    · have hmem := crossSeamResolveHomotopy_mem_endDisk z.1.2 (hsource hz)
      have hend : (crossSeamResolveHomotopy (z.1 : ℝ) (co z.2)).2 ∈ ({0, 1} : Set ℝ) := by
        rw [crossSeamResolveHomotopy_snd]
        rcases hends z.2 hz with h | h
        · exact Or.inl h
        · exact Or.inr (Set.mem_singleton_iff.mpr h)
      rw [hFstrip z hz]
      exact hdisk ⟨_, ⟨hmem.1, hend⟩, rfl⟩
    · rw [hFout z hz]
      exact ⟨γ z.2, hγ z.2⟩
  choose L hL using hFrange
  have hLcont : Continuous L := by
    rw [hρ.isInducing.continuous_iff, show ρ ∘ L = F from funext hL]
    exact hcont
  have hL0 : ∀ θ : Θ, L (0, θ) = γ θ := fun θ =>
    hρ.injective ((hL (0, θ)).trans ((hF0 θ).trans (hγ θ).symm))
  refine ⟨⟨fun θ => L (1, θ), hLcont.comp (continuous_const.prodMk continuous_id)⟩,
    { toFun := L, continuous_toFun := hLcont, map_zero_left := hL0,
      map_one_left := fun _ => rfl }, fun θ => ?_, fun θ hθ s => ?_, fun θ hθ s => ?_⟩
  · exact (hL (1, θ)).trans (hF1 θ)
  · exact hρ.injective ((hL (s, θ)).trans ((hstat (s, θ) hθ).trans (hγ θ).symm))
  · change ρ (L (s, θ)) ∈ chart '' (spliceSquare ×ˢ ({(co θ).2.2} : Set ℝ))
    rw [hL (s, θ), hFstrip (s, θ) hθ]
    exact mem_image_of_mem _ (crossSeamResolveHomotopy_mem_endDisk s.2 (hsource hθ))

theorem exists_boundaryWordWitness_of_crossSeamBoundary
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {X : Type v} [TopologicalSpace X] {ρ : X → M} (hρ : IsEmbedding ρ)
    {G cell : SingularTwoCell M} (hdomain : cell.domain = G.domain)
    {chart : (ℝ × ℝ) × ℝ → M} (hchart : ContinuousOn chart spliceCylinder)
    {word : freeLoop X} (W : BoundaryWordWitness G ρ word)
    {Ω₁ Ω₂ : Set loopCircle} (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂) (hcover : Ω₁ ∪ Ω₂ = univ)
    {co : loopCircle → Bool × ((ℝ × ℝ) × ℝ)} (hco : ContinuousOn co Ω₁)
    (hsource : MapsTo co Ω₁ bentSource)
    (hraw : ∀ θ ∈ Ω₁, G (W.param θ) = chart (crossSeamInclude (co θ)))
    (hres : ∀ θ ∈ Ω₁, cell (W.param θ) = chart (crossSeamResolve (co θ)))
    (hrest : ∀ θ ∈ Ω₂, cell (W.param θ) = G (W.param θ))
    (hlateral : ∀ θ ∈ Ω₁ ∩ Ω₂, (co θ).2.1 ∈ spliceSquareBoundary)
    (hends : ∀ θ ∈ Ω₁, (co θ).2.2 = 0 ∨ (co θ).2.2 = 1)
    (hdisk : chart '' spliceEndDisks ⊆ Set.range ρ) :
    Nonempty (BoundaryWordWitness cell ρ word) := by
  let e : loopCircle ≃ₜ frontier cell.domain :=
    W.param.trans (Homeomorph.setCongr (congrArg frontier hdomain)).symm
  obtain ⟨δ, H, hδ, -, -⟩ := exists_lift_homotopic_of_crossSeamBoundary hρ hchart hΩ₁ hΩ₂
    hcover hco hsource (g := G.boundary.comp ⟨⇑W.param, W.param.continuous⟩)
    (h := cell.boundary.comp ⟨⇑e, e.continuous⟩)
    (fun θ hθ => hraw θ hθ) (fun θ hθ => hres θ hθ) (fun θ hθ => hrest θ hθ)
    (fun θ hθ => hlateral θ hθ) hends hdisk W.loop W.realizes
  have hhom : ContinuousMap.Homotopic W.loop δ := ⟨H⟩
  exact ⟨{ param := e
           loop := δ
           realizes := hδ
           homotopic :=
             ContinuousMap.Homotopic.trans (ContinuousMap.Homotopic.symm hhom) W.homotopic }⟩

section NonVacuity

abbrev crossSeamExampleSpace : Type := (spliceCylinder : Set ((ℝ × ℝ) × ℝ))

abbrev crossSeamExampleIncl : crossSeamExampleSpace → (ℝ × ℝ) × ℝ := Subtype.val

theorem crossSeamExampleSpace_ne_univ : range crossSeamExampleIncl ≠ univ := by
  rw [Subtype.range_coe]
  intro hcontra
  have hmem : (((2 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈ spliceCylinder := by rw [hcontra]; trivial
  have h2 : (2 : ℝ) ≤ 1 := hmem.1.1.2
  linarith

noncomputable def crossSeamExampleCoord (t : unitInterval) : Bool × ((ℝ × ℝ) × ℝ) :=
  (true, (((t : ℝ), (0 : ℝ)), (0 : ℝ)))

theorem crossSeamExampleCoord_mem (t : unitInterval) :
    crossSeamExampleCoord t ∈ bentSource := by
  refine mem_bentSource.mpr (Or.inl ⟨rfl, ?_, ?_⟩)
  · exact mem_bentArcPos.mpr (Or.inl ⟨⟨t.2.1, t.2.2⟩, rfl⟩)
  · exact ⟨le_refl 0, zero_le_one⟩

theorem continuous_crossSeamExampleCoord : Continuous crossSeamExampleCoord := by
  unfold crossSeamExampleCoord
  exact continuous_const.prodMk ((continuous_subtype_val.prodMk continuous_const).prodMk
    continuous_const)

noncomputable def crossSeamExampleRaw : C(unitInterval, (ℝ × ℝ) × ℝ) :=
  ⟨fun t => crossSeamInclude (crossSeamExampleCoord t),
    continuous_crossSeamExampleCoord.snd⟩

noncomputable def crossSeamExampleResolved : C(unitInterval, (ℝ × ℝ) × ℝ) :=
  ⟨fun t => crossSeamResolve (crossSeamExampleCoord t),
    continuous_crossSeamResolve.comp continuous_crossSeamExampleCoord⟩

theorem crossSeamExampleRaw_mem (t : unitInterval) :
    crossSeamExampleRaw t ∈ spliceCylinder := by
  have hmem := crossSeamResolveHomotopy_mem_spliceCylinder (s := 0)
    ⟨le_refl 0, zero_le_one⟩ (crossSeamExampleCoord_mem t)
  rwa [crossSeamResolveHomotopy_zero] at hmem

theorem crossSeamExampleRaw_ne_resolved : crossSeamExampleRaw ≠ crossSeamExampleResolved := by
  intro hcontra
  have h := congrArg (fun f : C(unitInterval, (ℝ × ℝ) × ℝ) => (f 0).1.1) hcontra
  simp only [crossSeamExampleRaw, crossSeamExampleResolved, crossSeamExampleCoord,
    ContinuousMap.coe_mk, crossSeamInclude, crossSeamResolve_true, crossSeamResolvePos_fst,
    crossSeamChordPos_fst, Set.Icc.coe_zero] at h
  norm_num at h

noncomputable def crossSeamExampleLoop : C(unitInterval, crossSeamExampleSpace) :=
  ⟨fun t => ⟨crossSeamExampleRaw t, crossSeamExampleRaw_mem t⟩,
    crossSeamExampleRaw.continuous.subtype_mk _⟩

theorem exists_lift_homotopic_crossSeamExample :
    ∃ (δ : C(unitInterval, crossSeamExampleSpace))
      (_ : ContinuousMap.Homotopy crossSeamExampleLoop δ),
      (∀ t, crossSeamExampleIncl (δ t) = crossSeamExampleResolved t) ∧
        δ ≠ crossSeamExampleLoop := by
  have hlat : ∀ t : unitInterval, (t : ℝ) = 1 →
      (crossSeamExampleCoord t).2.1 ∈ spliceSquareBoundary := by
    intro t ht
    have hpt : (crossSeamExampleCoord t).2.1 = ((1 : ℝ), (0 : ℝ)) := Prod.ext ht rfl
    rw [hpt]
    refine mem_spliceSquareBoundary.mpr ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, Or.inr (Or.inl rfl)⟩ <;> norm_num
  have hdisk : (id : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) '' spliceEndDisks ⊆
      Set.range crossSeamExampleIncl := by
    rw [Set.image_id, Subtype.range_coe]
    exact spliceEndDisks_subset_spliceCylinder
  obtain ⟨δ, H, hδ, -, -⟩ := exists_lift_homotopic_of_crossSeamBoundary
    (ρ := crossSeamExampleIncl) (chart := id) (Θ := unitInterval)
    IsEmbedding.subtypeVal continuousOn_id isClosed_univ
    (isClosed_eq continuous_subtype_val continuous_const)
    (Set.univ_union _) continuous_crossSeamExampleCoord.continuousOn
    (fun t _ => crossSeamExampleCoord_mem t)
    (g := crossSeamExampleRaw) (h := crossSeamExampleResolved)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun t ht => by
      have hfix := crossSeamResolveHomotopy_eq_of_mem_lateral 1
        (crossSeamExampleCoord_mem t) (hlat t ht)
      rw [crossSeamResolveHomotopy_one] at hfix
      exact hfix)
    (fun t ht => hlat t ht.2) (fun _ _ => Or.inl rfl) hdisk
    crossSeamExampleLoop (fun _ => rfl)
  refine ⟨δ, H, hδ, ?_⟩
  intro hcontra
  refine crossSeamExampleRaw_ne_resolved (ContinuousMap.ext fun t => ?_)
  have hval := hδ t
  rw [hcontra] at hval
  exact hval

noncomputable def crossSeamExampleCentre : Bool × ((ℝ × ℝ) × ℝ) :=
  (true, (((0 : ℝ), (0 : ℝ)), (0 : ℝ)))

theorem crossSeamExampleCentre_mem : crossSeamExampleCentre ∈ bentSource := by
  refine mem_bentSource.mpr (Or.inl ⟨rfl, ?_, ?_⟩)
  · exact mem_bentArcPos.mpr (Or.inl ⟨⟨le_refl 0, zero_le_one⟩, rfl⟩)
  · exact ⟨le_refl 0, zero_le_one⟩

theorem crossSeamExampleCentre_mem_spliceCylinder :
    crossSeamInclude crossSeamExampleCentre ∈ spliceCylinder := by
  have hmem := crossSeamResolveHomotopy_mem_spliceCylinder (s := 0)
    ⟨le_refl 0, zero_le_one⟩ crossSeamExampleCentre_mem
  rwa [crossSeamResolveHomotopy_zero] at hmem

noncomputable def crossSeamExampleCentreLoop : freeLoop crossSeamExampleSpace :=
  ContinuousMap.const loopCircle
    ⟨crossSeamInclude crossSeamExampleCentre, crossSeamExampleCentre_mem_spliceCylinder⟩

theorem exists_lift_homotopic_crossSeamLoopExample :
    ∃ (δ : freeLoop crossSeamExampleSpace)
      (_ : ContinuousMap.Homotopy crossSeamExampleCentreLoop δ),
      (∀ θ, crossSeamExampleIncl (δ θ) = crossSeamResolve crossSeamExampleCentre) ∧
        δ ≠ crossSeamExampleCentreLoop := by
  have hdisk : (id : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) '' spliceEndDisks ⊆
      Set.range crossSeamExampleIncl := by
    rw [Set.image_id, Subtype.range_coe]
    exact spliceEndDisks_subset_spliceCylinder
  obtain ⟨δ, H, hδ, -, -⟩ := exists_lift_homotopic_of_crossSeamBoundary
    (ρ := crossSeamExampleIncl) (chart := id) (Θ := loopCircle)
    (co := fun _ => crossSeamExampleCentre)
    IsEmbedding.subtypeVal continuousOn_id isClosed_univ isClosed_empty
    (Set.union_empty _) continuousOn_const (fun _ _ => crossSeamExampleCentre_mem)
    (g := ContinuousMap.const loopCircle (crossSeamInclude crossSeamExampleCentre))
    (h := ContinuousMap.const loopCircle (crossSeamResolve crossSeamExampleCentre))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ hθ => hθ.elim) (fun _ hθ => hθ.2.elim)
    (fun _ _ => Or.inl rfl) hdisk crossSeamExampleCentreLoop (fun _ => rfl)
  refine ⟨δ, H, hδ, ?_⟩
  intro hcontra
  have hval := hδ 0
  rw [hcontra] at hval
  have hfst := congrArg (fun y : (ℝ × ℝ) × ℝ => y.1.1) hval
  simp only [crossSeamExampleCentre, crossSeamExampleCentreLoop, crossSeamInclude,
    crossSeamResolve_true, crossSeamResolvePos_fst, crossSeamChordPos_fst,
    ContinuousMap.const_apply] at hfst
  norm_num at hfst

end NonVacuity

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SeamBoundaryHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ResolvedCellNormal.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem SingularTwoCell.range_boundary_eq_image_frontier {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (D : SingularTwoCell M) :
    Set.range ⇑D.boundary = ⇑D '' frontier D.domain := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D G cell : SingularTwoCell M} {BdM B U : Set M} {hD : NormalSingularCellData D BdM B}
  {c : hD.singularSet.Branch}

theorem notMem_tube_of_eqOn_compl (hcompl : EqOn cell G (G.domain \ ⇑G ⁻¹' U))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ G.domain \ ⇑G ⁻¹' U) : ⇑cell x ∉ U := by
  rw [hcompl hx]
  exact hx.2

namespace CrossSeamTubeData

theorem image_resolved_tube (T : CrossSeamTubeData hD c U)
    {coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)}
    (hcoord : BijOn coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) bentSource)
    (hresolved : EqOn cell (T.chart ∘ crossSeamResolve ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder))) :
    ⇑cell '' (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) = T.chart '' spliceFigure := by
  have h : ⇑cell '' (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder))
      = (T.chart ∘ crossSeamResolve ∘ coord) ''
        (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) :=
    Set.image_congr fun x hx => hresolved hx
  rw [h, Set.image_comp, Set.image_comp, hcoord.image_eq, image_crossSeamResolve]

theorem mapsTo_resolved_tube (T : CrossSeamTubeData hD c U)
    {coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)}
    (hcoord : BijOn coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) bentSource)
    (hresolved : EqOn cell (T.chart ∘ crossSeamResolve ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder))) :
    MapsTo cell (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder))
      (T.chart '' spliceCylinder) := by
  intro x hx
  have h : ⇑cell x ∈ ⇑cell '' (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) := ⟨x, hx, rfl⟩
  rw [T.image_resolved_tube hcoord hresolved] at h
  exact Set.image_mono spliceFigure_subset_spliceCylinder h

theorem injOn_resolved_tube (T : CrossSeamTubeData hD c U)
    {coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)}
    (hcoord : BijOn coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) bentSource)
    (hresolved : EqOn cell (T.chart ∘ crossSeamResolve ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder))) :
    InjOn cell (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) := by
  intro x hx z hz hxz
  have hxm : coord x ∈ bentSource := hcoord.mapsTo hx
  have hzm : coord z ∈ bentSource := hcoord.mapsTo hz
  have hxs : crossSeamResolve (coord x) ∈ spliceFigure := by
    rw [← image_crossSeamResolve]
    exact ⟨_, hxm, rfl⟩
  have hzs : crossSeamResolve (coord z) ∈ spliceFigure := by
    rw [← image_crossSeamResolve]
    exact ⟨_, hzm, rfl⟩
  rw [hresolved hx, hresolved hz] at hxz
  simp only [Function.comp_apply] at hxz
  have hmodel : crossSeamResolve (coord x) = crossSeamResolve (coord z) :=
    T.isTube.injOn_chart (spliceFigure_subset_spliceCylinder hxs)
      (spliceFigure_subset_spliceCylinder hzs) hxz
  exact hcoord.injOn hx hz (injOn_crossSeamResolve hxm hzm hmodel)

theorem doublePointSet_resolved_subset (T : CrossSeamTubeData hD c U)
    {coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)}
    (hdomain : cell.domain = G.domain)
    (hcoord : BijOn coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) bentSource)
    (hresolved : EqOn cell (T.chart ∘ crossSeamResolve ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hcompl : EqOn cell G (G.domain \ ⇑G ⁻¹' (T.chart '' spliceCylinder))) :
    doublePointSet cell cell.domain ⊆
      doublePointSet G G.domain \ T.chart '' spliceCylinder := by
  rintro y ⟨x, hx, z, hz, hxz, hyx, hyz⟩
  rw [hdomain] at hx hz
  by_cases hxU : ⇑G x ∈ T.chart '' spliceCylinder
  · by_cases hzU : ⇑G z ∈ T.chart '' spliceCylinder
    · exact absurd (T.injOn_resolved_tube hcoord hresolved ⟨hx, hxU⟩ ⟨hz, hzU⟩
        (hyx.trans hyz.symm)) hxz
    · have h1 : y ∈ T.chart '' spliceCylinder := by
        rw [← hyx]
        exact T.mapsTo_resolved_tube hcoord hresolved ⟨hx, hxU⟩
      have h2 : y ∉ T.chart '' spliceCylinder := by
        rw [← hyz]
        exact notMem_tube_of_eqOn_compl hcompl ⟨hz, hzU⟩
      exact absurd h1 h2
  · by_cases hzU : ⇑G z ∈ T.chart '' spliceCylinder
    · have h1 : y ∈ T.chart '' spliceCylinder := by
        rw [← hyz]
        exact T.mapsTo_resolved_tube hcoord hresolved ⟨hz, hzU⟩
      have h2 : y ∉ T.chart '' spliceCylinder := by
        rw [← hyx]
        exact notMem_tube_of_eqOn_compl hcompl ⟨hx, hxU⟩
      exact absurd h1 h2
    · refine ⟨⟨x, hx, z, hz, hxz, ?_, ?_⟩, ?_⟩
      · rw [← hcompl ⟨hx, hxU⟩]
        exact hyx
      · rw [← hcompl ⟨hz, hzU⟩]
        exact hyz
      · rw [← hyx]
        exact notMem_tube_of_eqOn_compl hcompl ⟨hx, hxU⟩

noncomputable def normalOfResolvedCell [T2Space M] (T : CrossSeamTubeData hD c U)
    {coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)}
    (hdomain : cell.domain = G.domain)
    (hcoord : BijOn coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) bentSource)
    (hresolved : EqOn cell (T.chart ∘ crossSeamResolve ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hcompl : EqOn cell G (G.domain \ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hdouble : doublePointSet cell cell.domain =
      doublePointSet D D.domain \ hD.singularSet.branchCarrier c)
    (hGinj : ∀ x ∈ G.domain, ∃ V ∈ 𝓝[G.domain] x, InjOn G V)
    (hGfiber : ∀ y, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2)
    (hGboundary : Set.range ⇑G.boundary ⊆ B)
    (hGimage : ⇑G '' G.domain ∩ BdM = Set.range ⇑G.boundary)
    (hGcrossing : ∀ y ∈ doublePointSet G G.domain, y ∉ U →
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ G) (G.domain ∩ ⇑G ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y))
    (hendDisks : T.chart '' spliceEndDisks ⊆ B)
    (hends : ∀ x ∈ G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder),
      x ∈ frontier G.domain ↔ (coord x).2.2 = 0 ∨ (coord x).2.2 = 1)
    (htubeBdM : T.chart '' spliceCylinder ∩ BdM ⊆ T.chart '' spliceEndDisks)
    (hBdM : B ⊆ BdM) :
    NormalSingularCellData cell BdM B where
  locallyInjective := by
    intro x hx
    rw [hdomain] at hx ⊢
    obtain ⟨V, hV, hinj⟩ := hGinj x hx
    refine ⟨V ∩ G.domain, Filter.inter_mem hV self_mem_nhdsWithin, ?_⟩
    intro x₁ h₁ x₂ h₂ heq
    by_cases h₁U : ⇑G x₁ ∈ T.chart '' spliceCylinder
    · by_cases h₂U : ⇑G x₂ ∈ T.chart '' spliceCylinder
      · exact T.injOn_resolved_tube hcoord hresolved ⟨h₁.2, h₁U⟩ ⟨h₂.2, h₂U⟩ heq
      · exact absurd (heq ▸ T.mapsTo_resolved_tube hcoord hresolved ⟨h₁.2, h₁U⟩)
          (notMem_tube_of_eqOn_compl hcompl ⟨h₂.2, h₂U⟩)
    · by_cases h₂U : ⇑G x₂ ∈ T.chart '' spliceCylinder
      · exact absurd (heq ▸ notMem_tube_of_eqOn_compl hcompl ⟨h₁.2, h₁U⟩)
          (fun hmem => hmem (T.mapsTo_resolved_tube hcoord hresolved ⟨h₂.2, h₂U⟩))
      · refine hinj h₁.1 h₂.1 ?_
        rw [← hcompl ⟨h₁.2, h₁U⟩, ← hcompl ⟨h₂.2, h₂U⟩]
        exact heq
  fiber_le_two := by
    intro y
    rw [hdomain]
    by_cases hyU : y ∈ T.chart '' spliceCylinder
    · refine le_trans (Set.encard_le_one_iff.mpr ?_) (by norm_num)
      intro a b ha hb
      have hatube : a ∈ G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder) := by
        refine ⟨ha.1, ?_⟩
        by_contra hnot
        exact notMem_tube_of_eqOn_compl hcompl ⟨ha.1, hnot⟩ (ha.2 ▸ hyU)
      have hbtube : b ∈ G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder) := by
        refine ⟨hb.1, ?_⟩
        by_contra hnot
        exact notMem_tube_of_eqOn_compl hcompl ⟨hb.1, hnot⟩ (hb.2 ▸ hyU)
      exact T.injOn_resolved_tube hcoord hresolved hatube hbtube (ha.2.trans hb.2.symm)
    · refine le_trans (Set.encard_le_encard ?_) (hGfiber y)
      rintro a ⟨ha, hay⟩
      have hacompl : a ∈ G.domain \ ⇑G ⁻¹' (T.chart '' spliceCylinder) := by
        refine ⟨ha, fun hmem => hyU ?_⟩
        rw [← hay]
        exact T.mapsTo_resolved_tube hcoord hresolved ⟨ha, hmem⟩
      exact ⟨ha, by rw [mem_preimage, ← hcompl hacompl]; exact hay⟩
  boundary_image_subset := by
    rw [SingularTwoCell.range_boundary_eq_image_frontier, hdomain]
    rintro _ ⟨x, hx, rfl⟩
    have hxdom : x ∈ G.domain := G.frontier_subset_domain hx
    by_cases hxU : ⇑G x ∈ T.chart '' spliceCylinder
    · rw [hresolved ⟨hxdom, hxU⟩]
      exact hendDisks ⟨crossSeamResolve (coord x),
        crossSeamResolve_mem_spliceEndDisks (hcoord.mapsTo ⟨hxdom, hxU⟩)
          ((hends x ⟨hxdom, hxU⟩).mp hx), rfl⟩
    · rw [hcompl ⟨hxdom, hxU⟩]
      exact hGboundary ⟨⟨x, hx⟩, rfl⟩
  image_inter_boundary := by
    rw [SingularTwoCell.range_boundary_eq_image_frontier, hdomain]
    apply Subset.antisymm
    · rintro _ ⟨⟨x, hx, rfl⟩, hbd⟩
      by_cases hxU : ⇑G x ∈ T.chart '' spliceCylinder
      · refine ⟨x, (hends x ⟨hx, hxU⟩).mpr ?_, rfl⟩
        obtain ⟨p, hp, hpx⟩ :=
          htubeBdM ⟨T.mapsTo_resolved_tube hcoord hresolved ⟨hx, hxU⟩, hbd⟩
        have hres : T.chart (crossSeamResolve (coord x)) = T.chart p := by
          rw [hpx, hresolved ⟨hx, hxU⟩]
          rfl
        have hfig : crossSeamResolve (coord x) ∈ spliceFigure := by
          rw [← image_crossSeamResolve]
          exact ⟨coord x, hcoord.mapsTo ⟨hx, hxU⟩, rfl⟩
        have heq : crossSeamResolve (coord x) = p :=
          T.isTube.injOn_chart (spliceFigure_subset_spliceCylinder hfig)
            (spliceEndDisks_subset_spliceCylinder hp) hres
        have hsnd : (coord x).2.2 = p.2 := by rw [← crossSeamResolve_snd, heq]
        rcases hp.2 with h | h
        · exact Or.inl (hsnd.trans h)
        · exact Or.inr (hsnd.trans (Set.mem_singleton_iff.mp h))
      · have hmem : ⇑G x ∈ ⇑G '' G.domain ∩ BdM :=
          ⟨⟨x, hx, rfl⟩, by rw [← hcompl ⟨hx, hxU⟩]; exact hbd⟩
        rw [hGimage, SingularTwoCell.range_boundary_eq_image_frontier] at hmem
        obtain ⟨x', hx', hGx'⟩ := hmem
        have hx'dom : x' ∈ G.domain := G.frontier_subset_domain hx'
        have hx'U : ⇑G x' ∉ T.chart '' spliceCylinder := by
          rw [hGx']
          exact hxU
        exact ⟨x', hx', by rw [hcompl ⟨hx'dom, hx'U⟩, hcompl ⟨hx, hxU⟩]; exact hGx'⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hxdom : x ∈ G.domain := G.frontier_subset_domain hx
      refine ⟨⟨x, hxdom, rfl⟩, ?_⟩
      by_cases hxU : ⇑G x ∈ T.chart '' spliceCylinder
      · rw [hresolved ⟨hxdom, hxU⟩]
        refine hBdM (hendDisks ⟨crossSeamResolve (coord x), ?_, rfl⟩)
        exact crossSeamResolve_mem_spliceEndDisks (hcoord.mapsTo ⟨hxdom, hxU⟩)
          ((hends x ⟨hxdom, hxU⟩).mp hx)
      · have hmem : ⇑G x ∈ Set.range ⇑G.boundary := ⟨⟨x, hx⟩, rfl⟩
        rw [← hGimage] at hmem
        rw [hcompl ⟨hxdom, hxU⟩]
        exact hmem.2
  singularSet := hD.singularSet.deletedBranchTriangulation c hdouble
  crossing := by
    intro y hy
    have hyU : y ∉ U := by
      have hyD := hy
      rw [hdouble, T.doublePointSet_sdiff_branchCarrier] at hyD
      exact hyD.2
    have hyG : y ∈ doublePointSet G G.domain :=
      (T.doublePointSet_resolved_subset hdomain hcoord hresolved hcompl hy).1
    obtain ⟨e, he, hye, hcross⟩ := hGcrossing y hyG hyU
    have hoff : ∀ z ∈ e.source, ⇑e z ∈ ⇑e '' (e.source \ T.chart '' spliceCylinder) →
        z ∉ T.chart '' spliceCylinder := by
      rintro z hz ⟨w, hw, hwz⟩ hmem
      exact hw.2 (by rw [e.injOn hw.1 hz hwz]; exact hmem)
    have hcelloff : ∀ x ∈ G.domain, ⇑cell x ∈ e.source →
        ⇑e (⇑cell x) ∈ ⇑e '' (e.source \ T.chart '' spliceCylinder) →
        ⇑G x ∉ T.chart '' spliceCylinder := by
      intro x hx hsrc hxV hmem
      exact hoff (⇑cell x) hsrc hxV (T.mapsTo_resolved_tube hcoord hresolved ⟨hx, hmem⟩)
    have hVopen : IsOpen (⇑e '' (e.source \ T.chart '' spliceCylinder)) :=
      e.isOpen_image_of_subset_source
        (e.open_source.sdiff T.isCompact_image_spliceCylinder.isClosed) sdiff_subset
    have hyV : ⇑e y ∈ ⇑e '' (e.source \ T.chart '' spliceCylinder) :=
      ⟨y, ⟨hye, fun hmem => hyU (T.isTube.image_subset_tube hmem)⟩, rfl⟩
    have hg : ContinuousOn (⇑e ∘ ⇑cell) (cell.domain ∩ ⇑cell ⁻¹' e.source) :=
      e.continuousOn.comp (cell.continuousOn.mono inter_subset_left) fun _ hx => hx.2
    refine ⟨e, he, hye, hcross.of_eqOn_of_isOpen hg hVopen hyV ?_ ?_⟩
    · ext x
      simp only [mem_inter_iff, mem_preimage, Function.comp_apply, hdomain]
      constructor
      · rintro ⟨⟨hx, hsrc⟩, hxV⟩
        rw [hcompl ⟨hx, hoff (⇑G x) hsrc hxV⟩]
        exact ⟨⟨hx, hsrc⟩, hxV⟩
      · rintro ⟨⟨hx, hsrc⟩, hxV⟩
        have hxc : ⇑cell x = ⇑G x := hcompl ⟨hx, hcelloff x hx hsrc hxV⟩
        rw [hxc] at hsrc hxV
        exact ⟨⟨hx, hsrc⟩, hxV⟩
    · rintro x ⟨⟨hx, hsrc⟩, hxV⟩
      exact congrArg (⇑e) (hcompl ⟨hx, hoff (⇑G x) hsrc hxV⟩).symm

end CrossSeamTubeData

namespace CrossSeamRegluedData

variable {T : CrossSeamTubeData hD c U}

noncomputable def normalOfTube [T2Space M] (R : CrossSeamRegluedData T G)
    (hGD : doublePointSet G G.domain \ T.chart '' spliceCylinder =
      doublePointSet D D.domain \ T.chart '' spliceCylinder)
    (hGinj : ∀ x ∈ G.domain, ∃ V ∈ 𝓝[G.domain] x, InjOn G V)
    (hGfiber : ∀ y, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2)
    (hGboundary : Set.range ⇑G.boundary ⊆ B)
    (hGimage : ⇑G '' G.domain ∩ BdM = Set.range ⇑G.boundary)
    (hGcrossing : ∀ y ∈ doublePointSet G G.domain, y ∉ U →
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ G) (G.domain ∩ ⇑G ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y))
    (hendDisks : T.chart '' spliceEndDisks ⊆ B)
    (hends : ∀ x ∈ G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder),
      x ∈ frontier G.domain ↔ (R.coord x).2.2 = 0 ∨ (R.coord x).2.2 = 1)
    (htubeBdM : T.chart '' spliceCylinder ∩ BdM ⊆ T.chart '' spliceEndDisks)
    (hBdM : B ⊆ BdM) :
    NormalSingularCellData R.cell BdM B :=
  T.normalOfResolvedCell R.domain_eq R.bijOn_coord R.resolved_eq R.eqOn_compl
    (R.doublePointSet_cell_eq hGD) hGinj hGfiber hGboundary hGimage hGcrossing hendDisks
    hends htubeBdM hBdM

end CrossSeamRegluedData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ResolvedCellNormal.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryWitnessDoors.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v w

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem exists_descendingSurgery_not_loopClassMeets_reversing_witness_of_injection
    {U : Set M} {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {Gd : SingularTwoCell M} (hGd : NormalSingularCellData Gd BdM B)
    (origin : hGd.singularSet.Branch → hD.singularSet.Branch)
    (hinj : Function.Injective origin) (hmiss : ∀ b, origin b ≠ c)
    (R : CrossSeamResolutionData hD c U)
    {Q : Type w} [TopologicalSpace Q] {p' q' u' v' : Q}
    (σ₀ : Path p' q') (τ₀ : Path q' u') (υ₀ : Path u' v') (φ₀ : Path v' p')
    (ev : loopCircle → Q)
    (hev : ∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ)
    {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] {f : Q → X} {x a b : X}
    {σ υ : Path a b} {τ φ : Path b a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hτ : ∀ t, τ t = f (τ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t))
    (hφ : ∀ t, φ t = f (φ₀ t)) (γ : freeLoop X) (hγ : ∀ θ, γ θ = f (ev θ))
    {N : Subgroup (FundamentalGroup X x)} [N.Normal] (hγN : ¬loopClassMeets γ x N)
    {ρ : X → M} (Wdirect : BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ.symm)))
    (Wcross : BoundaryWordWitness R.cell ρ (pathToCircle (σ.trans (φ.trans (υ.trans τ))))) :
    ∃ (S : hD.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N := by
  refine exists_descendingSurgery_of_not_loopClassMeets_or_witness
    (S₁ := DescendingSurgery.ofBranchInjection hD hGd origin hinj hmiss)
    (S₂ := R.toDescendingSurgery)
    (w₁ := pathToCircle (σ.trans υ.symm))
    (w₂ := pathToCircle (σ.trans (φ.trans (υ.trans τ))))
    Wdirect Wcross ?_
  exact not_loopClassMeets_or_not_loopClassMeets_of_four_boundary_arcs_reversing σ₀ τ₀ υ₀ φ₀
    ev hev (PathConnectedSpace.somePath x a) (PathConnectedSpace.somePath a b) hσ hτ hυ hφ γ hγ
    N hγN

theorem exists_descendingSurgery_not_loopClassMeets_preserving_witness_of_injection
    {U : Set M} {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {Gd : SingularTwoCell M} (hGd : NormalSingularCellData Gd BdM B)
    (origin : hGd.singularSet.Branch → hD.singularSet.Branch)
    (hinj : Function.Injective origin) (hmiss : ∀ b, origin b ≠ c)
    (R : CrossSeamResolutionData hD c U)
    {Q : Type w} [TopologicalSpace Q] {p' q' u' v' : Q}
    (σ₀ : Path p' q') (τ₀ : Path q' u') (υ₀ : Path u' v') (φ₀ : Path v' p')
    (ev : loopCircle → Q)
    (hev : ∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ)
    {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] {f : Q → X} {x a b : X}
    {σ : Path a b} {τ : Path b b} {υ : Path b a} {φ : Path a a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hτ : ∀ t, τ t = f (τ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t))
    (hφ : ∀ t, φ t = f (φ₀ t)) (γ : freeLoop X) (hγ : ∀ θ, γ θ = f (ev θ))
    {N : Subgroup (FundamentalGroup X x)} [N.Normal] (hγN : ¬loopClassMeets γ x N)
    {ρ : X → M} (Wdirect : BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ)))
    (Wcross :
      BoundaryWordWitness R.cell ρ (pathToCircle (σ.trans (τ.symm.trans (υ.trans φ.symm))))) :
    ∃ (S : hD.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N := by
  refine exists_descendingSurgery_of_not_loopClassMeets_or_witness
    (S₁ := DescendingSurgery.ofBranchInjection hD hGd origin hinj hmiss)
    (S₂ := R.toDescendingSurgery)
    (w₁ := pathToCircle (σ.trans υ))
    (w₂ := pathToCircle (σ.trans (τ.symm.trans (υ.trans φ.symm))))
    Wdirect Wcross ?_
  exact not_loopClassMeets_or_not_loopClassMeets_of_four_boundary_arcs_preserving σ₀ τ₀ υ₀ φ₀
    ev hev (PathConnectedSpace.somePath x a) (PathConnectedSpace.somePath a b) hσ hτ hυ hφ γ hγ
    N hγN

theorem exists_descendingSurgery_not_loopClassMeets_reversing_witness_of_equiv
    {U : Set M} {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {Gd : SingularTwoCell M} (hGd : NormalSingularCellData Gd BdM B)
    (ebranch : hGd.singularSet.Branch ≃ {b : hD.singularSet.Branch // b ≠ c})
    (R : CrossSeamResolutionData hD c U)
    {Q : Type w} [TopologicalSpace Q] {p' q' u' v' : Q}
    (σ₀ : Path p' q') (τ₀ : Path q' u') (υ₀ : Path u' v') (φ₀ : Path v' p')
    (ev : loopCircle → Q)
    (hev : ∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ)
    {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] {f : Q → X} {x a b : X}
    {σ υ : Path a b} {τ φ : Path b a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hτ : ∀ t, τ t = f (τ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t))
    (hφ : ∀ t, φ t = f (φ₀ t)) (γ : freeLoop X) (hγ : ∀ θ, γ θ = f (ev θ))
    {N : Subgroup (FundamentalGroup X x)} [N.Normal] (hγN : ¬loopClassMeets γ x N)
    {ρ : X → M} (Wdirect : BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ.symm)))
    (Wcross : BoundaryWordWitness R.cell ρ (pathToCircle (σ.trans (φ.trans (υ.trans τ))))) :
    ∃ (S : hD.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N :=
  exists_descendingSurgery_not_loopClassMeets_reversing_witness_of_injection hGd
    (fun b => (ebranch b).1) (Subtype.val_injective.comp ebranch.injective)
    (fun b => (ebranch b).2) R σ₀ τ₀ υ₀ φ₀ ev hev hσ hτ hυ hφ γ hγ hγN Wdirect Wcross

theorem exists_descendingSurgery_not_loopClassMeets_preserving_witness_of_equiv
    {U : Set M} {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    {Gd : SingularTwoCell M} (hGd : NormalSingularCellData Gd BdM B)
    (ebranch : hGd.singularSet.Branch ≃ {b : hD.singularSet.Branch // b ≠ c})
    (R : CrossSeamResolutionData hD c U)
    {Q : Type w} [TopologicalSpace Q] {p' q' u' v' : Q}
    (σ₀ : Path p' q') (τ₀ : Path q' u') (υ₀ : Path u' v') (φ₀ : Path v' p')
    (ev : loopCircle → Q)
    (hev : ∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ)
    {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] {f : Q → X} {x a b : X}
    {σ : Path a b} {τ : Path b b} {υ : Path b a} {φ : Path a a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hτ : ∀ t, τ t = f (τ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t))
    (hφ : ∀ t, φ t = f (φ₀ t)) (γ : freeLoop X) (hγ : ∀ θ, γ θ = f (ev θ))
    {N : Subgroup (FundamentalGroup X x)} [N.Normal] (hγN : ¬loopClassMeets γ x N)
    {ρ : X → M} (Wdirect : BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ)))
    (Wcross :
      BoundaryWordWitness R.cell ρ (pathToCircle (σ.trans (τ.symm.trans (υ.trans φ.symm))))) :
    ∃ (S : hD.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N :=
  exists_descendingSurgery_not_loopClassMeets_preserving_witness_of_injection hGd
    (fun b => (ebranch b).1) (Subtype.val_injective.comp ebranch.injective)
    (fun b => (ebranch b).2) R σ₀ τ₀ υ₀ φ₀ ev hev hσ hτ hυ hφ γ hγ hγN Wdirect Wcross

end NormalSingularCellData

namespace BoundaryWordWitness

section Lift

variable {M : Type u} [TopologicalSpace M] {X : Type v} [TopologicalSpace X] {ρ : X → M}

noncomputable def liftFreeLoop (hρ : IsEmbedding ρ) (w : freeLoop M)
    (hw : ∀ θ, w θ ∈ Set.range ρ) : freeLoop X :=
  ⟨fun θ => Classical.choose (Set.mem_range.mp (hw θ)),
    hρ.isInducing.continuous_iff.mpr <| by
      have hspec : (ρ ∘ fun θ => Classical.choose (Set.mem_range.mp (hw θ))) = ⇑w :=
        funext fun θ => Classical.choose_spec (Set.mem_range.mp (hw θ))
      rw [hspec]
      exact w.continuous⟩

theorem liftFreeLoop_apply (hρ : IsEmbedding ρ) (w : freeLoop M)
    (hw : ∀ θ, w θ ∈ Set.range ρ) (θ : loopCircle) :
    ρ (liftFreeLoop hρ w hw θ) = w θ :=
  Classical.choose_spec (Set.mem_range.mp (hw θ))

end Lift

section Manifold

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : Type v} [TopologicalSpace X] {G : SingularTwoCell M} {ρ : X → M}

noncomputable def ofManifoldRealization (hρ : IsEmbedding ρ)
    (e : loopCircle ≃ₜ frontier G.domain) {w : freeLoop M} (h : ∀ θ, G (e θ) = w θ)
    (hw : ∀ θ, w θ ∈ Set.range ρ) : BoundaryWordWitness G ρ (liftFreeLoop hρ w hw) :=
  ofRealization e fun θ => (liftFreeLoop_apply hρ w hw θ).trans (h θ).symm

@[simp]
theorem ofManifoldRealization_param (hρ : IsEmbedding ρ)
    (e : loopCircle ≃ₜ frontier G.domain) {w : freeLoop M} (h : ∀ θ, G (e θ) = w θ)
    (hw : ∀ θ, w θ ∈ Set.range ρ) : (ofManifoldRealization hρ e h hw).param = e :=
  rfl

@[simp]
theorem ofManifoldRealization_loop (hρ : IsEmbedding ρ)
    (e : loopCircle ≃ₜ frontier G.domain) {w : freeLoop M} (h : ∀ θ, G (e θ) = w θ)
    (hw : ∀ θ, w θ ∈ Set.range ρ) :
    (ofManifoldRealization hρ e h hw).loop = liftFreeLoop hρ w hw :=
  rfl

theorem exists_of_twoArcParametrization (hρ : IsEmbedding ρ)
    (hrange : Set.range ⇑G.boundary ⊆ Set.range ρ)
    (e : loopCircle ≃ₜ frontier G.domain) {y z : M} (α : Path y z) (ω : Path z y)
    (hparam : ∀ θ, G (e θ) = pathToCircle (α.trans ω) θ) :
    ∃ w : freeLoop X, Nonempty (BoundaryWordWitness G ρ w) ∧
      ∀ θ, ρ (w θ) = pathToCircle (α.trans ω) θ := by
  have hw : ∀ θ, pathToCircle (α.trans ω) θ ∈ Set.range ρ := fun θ =>
    hrange ⟨e θ, (G.boundary_apply (e θ)).trans (hparam θ)⟩
  exact ⟨liftFreeLoop hρ (pathToCircle (α.trans ω)) hw,
    ⟨ofManifoldRealization (w := pathToCircle (α.trans ω)) hρ e hparam hw⟩,
    fun θ => liftFreeLoop_apply hρ (pathToCircle (α.trans ω)) hw θ⟩

end Manifold

end BoundaryWordWitness

section NonVacuity

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem exists_boundaryWordWitness_image_subtypeVal (G : SingularTwoCell M)
    (param : loopCircle ≃ₜ frontier G.domain) :
    ∃ w : freeLoop ↥(⇑G '' G.domain),
      Nonempty (BoundaryWordWitness G (Subtype.val : ↥(⇑G '' G.domain) → M) w) ∧
        ∀ θ, (w θ : M) = G (param θ) := by
  have hρ : IsEmbedding (Subtype.val : ↥(⇑G '' G.domain) → M) :=
    _root_.Topology.IsEmbedding.subtypeVal
  have hw : ∀ θ, boundaryFreeLoop G param θ ∈
      Set.range (Subtype.val : ↥(⇑G '' G.domain) → M) := fun θ =>
    ⟨⟨G (param θ), (param θ : EuclideanSpace ℝ (Fin 2)),
      G.frontier_subset_domain (param θ).2, rfl⟩, rfl⟩
  exact ⟨BoundaryWordWitness.liftFreeLoop hρ (boundaryFreeLoop G param) hw,
    ⟨BoundaryWordWitness.ofManifoldRealization (w := boundaryFreeLoop G param) hρ param
      (fun _ => rfl) hw⟩,
    fun θ => BoundaryWordWitness.liftFreeLoop_apply hρ (boundaryFreeLoop G param) hw θ⟩

theorem range_subtypeVal_image_ne_univ (G : SingularTwoCell M)
    (h : ⇑G '' G.domain ≠ Set.univ) :
    Set.range (Subtype.val : ↥(⇑G '' G.domain) → M) ≠ Set.univ := by
  rwa [Subtype.range_val]

end NonVacuity

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryWitnessDoors.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseReduction.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v w

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem exists_descendingSurgery_of_crossSeamTube_reversing [T2Space M]
    {U : Set M} {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    (T : CrossSeamTubeData hD c U) {G cell : SingularTwoCell M}
    {coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)}
    (hdomain : cell.domain = G.domain)
    (hcoord : BijOn coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) bentSource)
    (hreglued : EqOn G (T.chart ∘ crossSeamInclude ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hresolved : EqOn cell (T.chart ∘ crossSeamResolve ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hcompl : EqOn cell G (G.domain \ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hGim : ⇑G '' G.domain ⊆ ⇑D '' D.domain)
    (hGD : doublePointSet G G.domain \ T.chart '' spliceCylinder =
      doublePointSet D D.domain \ T.chart '' spliceCylinder)
    (hGinj : ∀ x ∈ G.domain, ∃ V ∈ 𝓝[G.domain] x, InjOn G V)
    (hGfiber : ∀ y, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2)
    (hGboundary : Set.range ⇑G.boundary ⊆ B)
    (hGimage : ⇑G '' G.domain ∩ BdM = Set.range ⇑G.boundary)
    (hGcrossing : ∀ y ∈ doublePointSet G G.domain, y ∉ U →
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ G) (G.domain ∩ ⇑G ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y))
    (hendDisks : T.chart '' spliceEndDisks ⊆ B)
    (hends : ∀ x ∈ G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder),
      x ∈ frontier G.domain ↔ (coord x).2.2 = 0 ∨ (coord x).2.2 = 1)
    (htubeBdM : T.chart '' spliceCylinder ∩ BdM ⊆ T.chart '' spliceEndDisks)
    (hBdM : B ⊆ BdM)
    {Gd : SingularTwoCell M} (hGd : NormalSingularCellData Gd BdM B)
    (origin : hGd.singularSet.Branch → hD.singularSet.Branch)
    (hinj : Function.Injective origin) (hmiss : ∀ b, origin b ≠ c)
    {Q : Type w} [TopologicalSpace Q] {p' q' u' v' : Q}
    (σ₀ : Path p' q') (τ₀ : Path q' u') (υ₀ : Path u' v') (φ₀ : Path v' p')
    (ev : loopCircle → Q)
    (hev : ∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ)
    {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] {f : Q → X} {x a b : X}
    {σ υ : Path a b} {τ φ : Path b a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hτ : ∀ t, τ t = f (τ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t))
    (hφ : ∀ t, φ t = f (φ₀ t)) (γ : freeLoop X) (hγ : ∀ θ, γ θ = f (ev θ))
    {N : Subgroup (FundamentalGroup X x)} [N.Normal] (hγN : ¬loopClassMeets γ x N)
    {ρ : X → M} (hρ : IsEmbedding ρ) (hrange : B ⊆ Set.range ρ)
    (Wdirect : BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ.symm)))
    (Wraw : BoundaryWordWitness G ρ (pathToCircle (σ.trans (φ.trans (υ.trans τ)))))
    {Ω₁ Ω₂ : Set loopCircle} (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂)
    (hcover : Ω₁ ∪ Ω₂ = univ)
    (hcocont : ContinuousOn (fun θ => coord ↑(Wraw.param θ)) Ω₁)
    (hΩ₁tube : ∀ θ ∈ Ω₁, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder)
    (hΩ₁max : ∀ θ, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder → θ ∈ Ω₁)
    (hlateral : ∀ θ ∈ Ω₁ ∩ Ω₂, (coord ↑(Wraw.param θ)).2.1 ∈ spliceSquareBoundary) :
    ∃ (S : hD.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N := by
  classical
  let R : CrossSeamRegluedData T G :=
    { cell := cell, domain_eq := hdomain, coord := coord, bijOn_coord := hcoord,
      reglued_eq := hreglued, resolved_eq := hresolved, eqOn_compl := hcompl }
  have hdouble : doublePointSet cell cell.domain =
      doublePointSet D D.domain \ hD.singularSet.branchCarrier c :=
    R.doublePointSet_cell_eq hGD
  have hcell : NormalSingularCellData cell BdM B :=
    R.normalOfTube hGD hGinj hGfiber hGboundary hGimage hGcrossing hendDisks hends htubeBdM
      hBdM
  have hdom : ∀ θ : loopCircle, (Wraw.param θ : EuclideanSpace ℝ (Fin 2)) ∈ G.domain :=
    fun θ => G.frontier_subset_domain (Wraw.param θ).2
  have hmem₁ : ∀ θ ∈ Ω₁, (Wraw.param θ : EuclideanSpace ℝ (Fin 2)) ∈
      G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder) :=
    fun θ hθ => ⟨hdom θ, hΩ₁tube θ hθ⟩
  have hrest : ∀ θ ∈ Ω₂, ⇑cell ↑(Wraw.param θ) = ⇑G ↑(Wraw.param θ) := by
    intro θ hθ
    by_cases hcyl : ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder
    · have hmem : (Wraw.param θ : EuclideanSpace ℝ (Fin 2)) ∈
          G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder) := ⟨hdom θ, hcyl⟩
      have hq : coord ↑(Wraw.param θ) ∈ bentSource := hcoord.mapsTo hmem
      have hlat := hlateral θ ⟨hΩ₁max θ hcyl, hθ⟩
      have hmodel : crossSeamResolve (coord ↑(Wraw.param θ)) =
          crossSeamInclude (coord ↑(Wraw.param θ)) :=
        ((crossSeamResolveHomotopy_one _).symm.trans
            (crossSeamResolveHomotopy_eq_of_mem_lateral 1 hq hlat)).trans
          ((crossSeamResolveHomotopy_eq_of_mem_lateral 0 hq hlat).symm.trans
            (crossSeamResolveHomotopy_zero _))
      exact (hresolved hmem).trans ((congrArg T.chart hmodel).trans (hreglued hmem).symm)
    · exact hcompl ⟨hdom θ, hcyl⟩
  have hdisk : T.chart '' spliceEndDisks ⊆ Set.range ρ := Subset.trans hendDisks hrange
  obtain ⟨Wcross⟩ := exists_boundaryWordWitness_of_crossSeamBoundary (cell := cell) hρ hdomain
    T.isTube.continuousOn_chart Wraw hΩ₁ hΩ₂ hcover
    (co := fun θ => coord ↑(Wraw.param θ)) hcocont (fun θ hθ => hcoord.mapsTo (hmem₁ θ hθ))
    (fun θ hθ => hreglued (hmem₁ θ hθ)) (fun θ hθ => hresolved (hmem₁ θ hθ)) hrest hlateral
    (fun θ hθ => (hends _ (hmem₁ θ hθ)).mp (Wraw.param θ).2) hdisk
  exact exists_descendingSurgery_not_loopClassMeets_reversing_witness_of_injection hGd origin
    hinj hmiss
    (crossSeamResolutionDataOfTube (T := T) (G := G) R hcell hGim hGD
      (hD.deletedBranchEquiv hcell c hdouble)
      fun b => hD.branchCarrier_deletedBranchEquiv hcell c hdouble b)
    σ₀ τ₀ υ₀ φ₀ ev hev hσ hτ hυ hφ γ hγ hγN Wdirect Wcross

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseReduction.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedCellPredicate.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v w

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

def IsCrossRegluedCell (hD : NormalSingularCellData D BdM B) (c : hD.singularSet.Branch)
    (G : SingularTwoCell M) : Prop :=
  ∃ A C U₁ U₂ U₃ P Q P' Q' A' R T : Set (EuclideanSpace ℝ (Fin 2)),
  ∃ p q r s a b : EuclideanSpace ℝ (Fin 2),
  ∃ g f₁ f₂ h f₃ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
  ∃ H : SingularTwoCell M,
    IsPLBall 1 A ∧ IsPLBall 1 C ∧ Disjoint A C ∧
    hD.branchPreimage c = A ∪ C ∧
    IsPLHomeomorphOn g A C ∧ EqOn D (D ∘ g) A ∧
    p ∈ A ∧ q ∈ A ∧ r ∈ C ∧ s ∈ C ∧
    ((g p = r ∧ g q = s) ∨ (g p = s ∧ g q = r)) ∧
    U₁ ∪ U₂ ∪ U₃ = D.domain ∧ U₁ ∩ U₂ = A ∧ U₂ ∩ U₃ = C ∧
    Disjoint U₁ U₃ ∧
    IsPLBall 2 P ∧ IsPLBall 2 Q ∧ H.domain = P ∪ Q ∧
    IsPLHomeomorphOn f₁ P U₁ ∧ IsPLHomeomorphOn f₂ Q U₂ ∧
    f₁ '' (P ∩ Q) = A ∧ f₂ '' (P ∩ Q) = C ∧
    EqOn H (D ∘ f₁) P ∧ EqOn H (D ∘ f₂) Q ∧
    A' = Function.invFunOn f₂ Q '' A ∧ IsPLBall 1 A' ∧ Disjoint A' (P ∩ Q) ∧
    A' ⊆ frontier H.domain ∧ IsPLHomeomorphOn (g ∘ f₂) A' C ∧
    IsPLBall 2 P' ∧ IsPLBall 2 Q' ∧ G.domain = P' ∪ Q' ∧
    IsPLHomeomorphOn h P' H.domain ∧ IsPLHomeomorphOn f₃ Q' U₃ ∧
    h '' (P' ∩ Q') = A' ∧ f₃ '' (P' ∩ Q') = C ∧
    EqOn G (H ∘ h) P' ∧ EqOn G (D ∘ f₃) Q' ∧
    Schoenflies.IsCutPair (frontier P') a b (P' ∩ Q') R ∧
    Schoenflies.IsCutPair (frontier Q') a b (P' ∩ Q') T ∧
    IsPLBall 1 R ∧ IsPLBall 1 T ∧ frontier G.domain = R ∪ T ∧
    h a = Function.invFunOn f₂ Q p ∧ h b = Function.invFunOn f₂ Q q ∧
    f₃ a = g p ∧ f₃ b = g q ∧
    G '' G.domain ⊆ D '' D.domain ∧
    hD.singularSet.branchCarrier c ⊆ doublePointSet G G.domain ∧
    ∃ (x y : M) (σ : Path x y) (ω : Path y x)
        (e : loopCircle ≃ₜ frontier G.domain),
      Set.range σ = G '' R ∧ Set.range ω = G '' T ∧
        (∀ θ, G (e θ) = pathToCircle (σ.trans ω) θ) ∧
        G '' R = D '' ((U₁ ∪ U₂) ∩ frontier D.domain) ∧
        G '' T = D '' (U₃ ∩ frontier D.domain) ∧
        G '' frontier G.domain = D '' frontier D.domain ∧
        ∃ (a' b' : frontier G.domain) (ρ : Path a' b') (κ : Path b' a'),
          Function.Injective ρ ∧ Function.Injective κ ∧
          Set.range (fun t => ((ρ t : frontier G.domain) :
            EuclideanSpace ℝ (Fin 2))) = R ∧
          Set.range (fun t => ((κ t : frontier G.domain) :
            EuclideanSpace ℝ (Fin 2))) = T ∧
          ∀ θ, e θ = pathToCircle (ρ.trans κ) θ

theorem exists_isCrossRegluedCell_of_boundaryBranch [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    (hc : hD.singularSet.IsBoundaryBranch c) :
    ∃ G : SingularTwoCell M, hD.IsCrossRegluedCell c G := by
  obtain ⟨A, C, U₁, U₂, U₃, P, Q, P', Q', A', R, T, p, q, r, s, a, b, g, f₁, f₂, h, f₃, H, G,
    hrest⟩ := hD.exists_cross_reglued_cell_of_boundaryBranch hc
  exact ⟨G, A, C, U₁, U₂, U₃, P, Q, P', Q', A', R, T, p, q, r, s, a, b, g, f₁, f₂, h, f₃, H,
    hrest⟩

theorem image_subset_of_isCrossRegluedCell (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {G : SingularTwoCell M} (hG : hD.IsCrossRegluedCell c G) :
    ⇑G '' G.domain ⊆ ⇑D '' D.domain := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hGim, -, _, _, _, _, _, -, -, -, -⟩ := hG
  exact hGim

theorem branchCarrier_subset_of_isCrossRegluedCell (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {G : SingularTwoCell M} (hG : hD.IsCrossRegluedCell c G) :
    hD.singularSet.branchCarrier c ⊆ doublePointSet G G.domain := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbranch, _, _, _, _, _, -, -, -, -⟩ := hG
  exact hbranch

theorem doublePointSet_eq_of_isCrossRegluedCell (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {G : SingularTwoCell M} (hG : hD.IsCrossRegluedCell c G) :
    doublePointSet G G.domain = doublePointSet D D.domain := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, hAC,
    hcover, hg, hcompat, -, -, -, -, -, hdomains, hinter₁₂, hinter₂₃, hdisjoint₁₃, -, -,
    hHdomain, hf₁, hf₂, -, hf₂seam, hH₁, hH₂, -, -, -, -, -, -, -, hGdomain, hh, hf₃, -,
    hf₃seam, hGH, hG₃, -, -, -, -, -, -, -, -, -, -, hbranch, _, _, _, _, _, -, -, -,
    -⟩ := hG
  exact hD.doublePointSet_crossReglued_eq hAC hcover hg hcompat hdomains hinter₁₂ hinter₂₃
    hdisjoint₁₃ hHdomain hf₁ hf₂ hf₂seam hH₁ hH₂ hGdomain hh hf₃ hf₃seam hGH hG₃ hbranch

theorem locallyInjective_of_isCrossRegluedCell [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (hG : hD.IsCrossRegluedCell c G) :
    ∀ x ∈ G.domain, ∃ V ∈ 𝓝[G.domain] x, InjOn (⇑G) V := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, hAC,
    hcover, hg, hcompat, -, -, -, -, -, hdomains, hinter₁₂, hinter₂₃, hdisjoint₁₃, hP, hQ,
    hHdomain, hf₁, hf₂, hf₁seam, hf₂seam, hH₁, hH₂, hA'def, -, hA'seam, -, -, hP', hQ',
    hGdomain, hh, hf₃, hhseam, hf₃seam, hGH, hG₃, -, -, -, -, -, -, -, -, -, -, -, _, _, _,
    _, _, -, -, -, -⟩ := hG
  exact hD.locallyInjective_crossReglued hAC hcover hg hcompat hdomains hinter₁₂ hinter₂₃
    hdisjoint₁₃ hP hQ hHdomain hf₁ hf₂ hf₁seam hf₂seam hH₁ hH₂ hA'def hA'seam hP' hQ'
    hGdomain hh hf₃ hhseam hf₃seam hGH hG₃

theorem fiber_le_two_of_isCrossRegluedCell (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {G : SingularTwoCell M} (hG : hD.IsCrossRegluedCell c G) :
    ∀ y, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, hAC,
    -, hg, hcompat, -, -, -, -, -, hdomains, hinter₁₂, hinter₂₃, hdisjoint₁₃, -, -, hHdomain,
    hf₁, hf₂, -, hf₂seam, hH₁, hH₂, -, -, -, -, -, -, -, hGdomain, hh, hf₃, -, hf₃seam, hGH,
    hG₃, -, -, -, -, -, -, -, -, -, -, -, _, _, _, _, _, -, -, -, -⟩ := hG
  exact hD.fiber_le_two_crossReglued hAC hg hcompat hdomains hinter₁₂ hinter₂₃ hdisjoint₁₃
    hHdomain hf₁ hf₂ hf₂seam hH₁ hH₂ hGdomain hh hf₃ hf₃seam hGH hG₃

theorem crossing_of_isCrossRegluedCell [T2Space M] (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {G : SingularTwoCell M} (hG : hD.IsCrossRegluedCell c G) :
    ∀ y ∈ doublePointSet G G.domain, y ∉ hD.singularSet.branchCarrier c →
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑G) (G.domain ∩ ⇑G ⁻¹' e.source)
          (⇑e '' (e.source ∩ BdM)) (e y) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, hAC,
    hcover, hg, hcompat, -, -, -, -, -, hdomains, hinter₁₂, hinter₂₃, hdisjoint₁₃, hP, hQ,
    hHdomain, hf₁, hf₂, hf₁seam, hf₂seam, hH₁, hH₂, hA'def, -, -, -, -, hP', hQ', hGdomain,
    hh, hf₃, hhseam, hf₃seam, hGH, hG₃, -, -, -, -, -, -, -, -, -, -, hbranch, _, _, _, _, _,
    -, -, -, -⟩ := hG
  exact hD.crossing_crossReglued_of_notMem_branchCarrier hAC hcover hg hcompat hdomains
    hinter₁₂ hinter₂₃ hdisjoint₁₃ hP hQ hHdomain hf₁ hf₂ hf₁seam hf₂seam hH₁ hH₂ hA'def hP'
    hQ' hGdomain hh hf₃ hhseam hf₃seam hGH hG₃ hbranch

theorem crossing_outside_of_isCrossRegluedCell [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (hG : hD.IsCrossRegluedCell c G) {U : Set M}
    (hU : hD.singularSet.branchCarrier c ⊆ U) :
    ∀ y ∈ doublePointSet G G.domain, y ∉ U →
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑G) (G.domain ∩ ⇑G ⁻¹' e.source)
          (⇑e '' (e.source ∩ BdM)) (e y) :=
  fun y hy hyU => hD.crossing_of_isCrossRegluedCell hG y hy fun hmem => hyU (hU hmem)

theorem exists_boundaryArcs_of_isCrossRegluedCell (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {G : SingularTwoCell M} (hG : hD.IsCrossRegluedCell c G) :
    ∃ R T : Set (EuclideanSpace ℝ (Fin 2)),
      IsPLBall 1 R ∧ IsPLBall 1 T ∧ frontier G.domain = R ∪ T ∧
      ∃ (x y : M) (σ : Path x y) (ω : Path y x) (e : loopCircle ≃ₜ frontier G.domain),
        Set.range σ = ⇑G '' R ∧ Set.range ω = ⇑G '' T ∧
          ∀ θ, ⇑G (e θ) = pathToCircle (σ.trans ω) θ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, R, T, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hR, hT, hfrontG, -, -, -, -, -, -, x, y, σ, ω, e, hσrange, hωrange,
    hparam, -⟩ := hG
  exact ⟨R, T, hR, hT, hfrontG, x, y, σ, ω, e, hσrange, hωrange, hparam⟩

theorem image_frontier_eq_of_isCrossRegluedCell (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {G : SingularTwoCell M} (hG : hD.IsCrossRegluedCell c G) :
    ⇑G '' frontier G.domain = ⇑D '' frontier D.domain := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, _, _, _, _, _, -, -, -, -, -, hfront, -⟩ := hG
  exact hfront

theorem range_boundary_subset_of_isCrossRegluedCell (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {G : SingularTwoCell M} (hG : hD.IsCrossRegluedCell c G) :
    Set.range ⇑G.boundary ⊆ B := by
  rw [G.range_boundary_eq_image_frontier, hD.image_frontier_eq_of_isCrossRegluedCell hG,
    ← D.range_boundary_eq_image_frontier]
  exact hD.boundary_image_subset

theorem image_inter_boundary_of_isCrossRegluedCell (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {G : SingularTwoCell M} (hG : hD.IsCrossRegluedCell c G) :
    ⇑G '' G.domain ∩ BdM = Set.range ⇑G.boundary := by
  have hfront := hD.image_frontier_eq_of_isCrossRegluedCell hG
  have hGrange : Set.range ⇑G.boundary = ⇑D '' frontier D.domain := by
    rw [G.range_boundary_eq_image_frontier, hfront]
  have hDrange : ⇑D '' frontier D.domain = ⇑D '' D.domain ∩ BdM := by
    rw [← D.range_boundary_eq_image_frontier, hD.image_inter_boundary]
  apply Subset.antisymm
  · intro y hy
    rw [hGrange, hDrange]
    exact ⟨hD.image_subset_of_isCrossRegluedCell hG hy.1, hy.2⟩
  · intro y hy
    have hyD : y ∈ ⇑D '' D.domain ∩ BdM := by
      rw [← hDrange, ← hGrange]
      exact hy
    refine ⟨?_, hyD.2⟩
    rw [G.range_boundary_eq_image_frontier] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, G.frontier_subset_domain hz, rfl⟩

theorem exists_injective_boundaryArcs_of_isCrossRegluedCell
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {G : SingularTwoCell M} (hG : hD.IsCrossRegluedCell c G) :
    ∃ R T : Set (EuclideanSpace ℝ (Fin 2)),
    ∃ (a' b' : frontier G.domain) (ρ : Path a' b') (κ : Path b' a')
        (e : loopCircle ≃ₜ frontier G.domain),
      IsPLBall 1 R ∧ IsPLBall 1 T ∧ frontier G.domain = R ∪ T ∧
      Function.Injective ρ ∧ Function.Injective κ ∧
      Set.range (fun t => ((ρ t : frontier G.domain) : EuclideanSpace ℝ (Fin 2))) = R ∧
      Set.range (fun t => ((κ t : frontier G.domain) : EuclideanSpace ℝ (Fin 2))) = T ∧
      (∀ θ, e θ = pathToCircle (ρ.trans κ) θ) ∧
      ⇑G '' R ∪ ⇑G '' T = ⇑D '' frontier D.domain := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, R, T, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hR, hT, hfrontG, -, -, -, -, -, -, _, _, _, _, e, -, -, -, -, -, hfront,
    a', b', ρ, κ, hρinj, hκinj, hρrange, hκrange, heparam⟩ := hG
  refine ⟨R, T, a', b', ρ, κ, e, hR, hT, hfrontG, hρinj, hκinj, hρrange, hκrange, heparam, ?_⟩
  rw [← image_union, ← hfrontG]
  exact hfront

theorem exists_descendingSurgery_of_crossSeamTube_reversing_of_isCrossRegluedCell [T2Space M]
    {U : Set M} {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    (T : CrossSeamTubeData hD c U) {G cell : SingularTwoCell M}
    {coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)}
    (hdomain : cell.domain = G.domain)
    (hcoord : BijOn coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) bentSource)
    (hreglued : EqOn G (T.chart ∘ crossSeamInclude ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hresolved : EqOn cell (T.chart ∘ crossSeamResolve ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hcompl : EqOn cell G (G.domain \ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hG : hD.IsCrossRegluedCell c G)
    (hendDisks : T.chart '' spliceEndDisks ⊆ B)
    (hends : ∀ x ∈ G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder),
      x ∈ frontier G.domain ↔ (coord x).2.2 = 0 ∨ (coord x).2.2 = 1)
    (htubeBdM : T.chart '' spliceCylinder ∩ BdM ⊆ T.chart '' spliceEndDisks)
    (hBdM : B ⊆ BdM)
    {Gd : SingularTwoCell M} (hGd : NormalSingularCellData Gd BdM B)
    (origin : hGd.singularSet.Branch → hD.singularSet.Branch)
    (hinj : Function.Injective origin) (hmiss : ∀ b, origin b ≠ c)
    {Q : Type w} [TopologicalSpace Q] {p' q' u' v' : Q}
    (σ₀ : Path p' q') (τ₀ : Path q' u') (υ₀ : Path u' v') (φ₀ : Path v' p')
    (ev : loopCircle → Q)
    (hev : ∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ)
    {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] {f : Q → X} {x a b : X}
    {σ υ : Path a b} {τ φ : Path b a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hτ : ∀ t, τ t = f (τ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t))
    (hφ : ∀ t, φ t = f (φ₀ t)) (γ : freeLoop X) (hγ : ∀ θ, γ θ = f (ev θ))
    {N : Subgroup (FundamentalGroup X x)} [N.Normal] (hγN : ¬loopClassMeets γ x N)
    {ρ : X → M} (hρ : IsEmbedding ρ) (hrange : B ⊆ Set.range ρ)
    (Wdirect : BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ.symm)))
    (Wraw : BoundaryWordWitness G ρ (pathToCircle (σ.trans (φ.trans (υ.trans τ)))))
    {Ω₁ Ω₂ : Set loopCircle} (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂)
    (hcover : Ω₁ ∪ Ω₂ = univ)
    (hcocont : ContinuousOn (fun θ => coord ↑(Wraw.param θ)) Ω₁)
    (hΩ₁tube : ∀ θ ∈ Ω₁, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder)
    (hΩ₁max : ∀ θ, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder → θ ∈ Ω₁)
    (hlateral : ∀ θ ∈ Ω₁ ∩ Ω₂, (coord ↑(Wraw.param θ)).2.1 ∈ spliceSquareBoundary) :
    ∃ (S : hD.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N :=
  exists_descendingSurgery_of_crossSeamTube_reversing T hdomain hcoord hreglued hresolved
    hcompl (hD.image_subset_of_isCrossRegluedCell hG)
    (by rw [hD.doublePointSet_eq_of_isCrossRegluedCell hG])
    (hD.locallyInjective_of_isCrossRegluedCell hG)
    (hD.fiber_le_two_of_isCrossRegluedCell hG)
    (hD.range_boundary_subset_of_isCrossRegluedCell hG)
    (hD.image_inter_boundary_of_isCrossRegluedCell hG)
    (hD.crossing_outside_of_isCrossRegluedCell hG T.branchCarrier_subset_tube) hendDisks hends
    htubeBdM hBdM hGd origin hinj hmiss σ₀ τ₀ υ₀ φ₀ ev hev hσ hτ hυ hφ γ hγ hγN hρ hrange
    Wdirect Wraw hΩ₁ hΩ₂ hcover hcocont hΩ₁tube hΩ₁max hlateral

theorem exists_descendingSurgery_of_crossSeamTube_preserving_of_isCrossRegluedCell [T2Space M]
    {U : Set M} {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
    (T : CrossSeamTubeData hD c U) {G cell : SingularTwoCell M}
    {coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)}
    (hdomain : cell.domain = G.domain)
    (hcoord : BijOn coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) bentSource)
    (hreglued : EqOn G (T.chart ∘ crossSeamInclude ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hresolved : EqOn cell (T.chart ∘ crossSeamResolve ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hcompl : EqOn cell G (G.domain \ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hG : hD.IsCrossRegluedCell c G)
    (hendDisks : T.chart '' spliceEndDisks ⊆ B)
    (hends : ∀ x ∈ G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder),
      x ∈ frontier G.domain ↔ (coord x).2.2 = 0 ∨ (coord x).2.2 = 1)
    (htubeBdM : T.chart '' spliceCylinder ∩ BdM ⊆ T.chart '' spliceEndDisks)
    (hBdM : B ⊆ BdM)
    {Gd : SingularTwoCell M} (hGd : NormalSingularCellData Gd BdM B)
    (origin : hGd.singularSet.Branch → hD.singularSet.Branch)
    (hinj : Function.Injective origin) (hmiss : ∀ b, origin b ≠ c)
    {Q : Type w} [TopologicalSpace Q] {p' q' u' v' : Q}
    (σ₀ : Path p' q') (τ₀ : Path q' u') (υ₀ : Path u' v') (φ₀ : Path v' p')
    (ev : loopCircle → Q)
    (hev : ∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ)
    {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] {f : Q → X} {x a b : X}
    {σ : Path a b} {τ : Path b b} {υ : Path b a} {φ : Path a a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hτ : ∀ t, τ t = f (τ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t))
    (hφ : ∀ t, φ t = f (φ₀ t)) (γ : freeLoop X) (hγ : ∀ θ, γ θ = f (ev θ))
    {N : Subgroup (FundamentalGroup X x)} [N.Normal] (hγN : ¬loopClassMeets γ x N)
    {ρ : X → M} (hρ : IsEmbedding ρ) (hrange : B ⊆ Set.range ρ)
    (Wdirect : BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ)))
    (Wraw : BoundaryWordWitness G ρ
      (pathToCircle (σ.trans (τ.symm.trans (υ.trans φ.symm)))))
    {Ω₁ Ω₂ : Set loopCircle} (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂)
    (hcover : Ω₁ ∪ Ω₂ = univ)
    (hcocont : ContinuousOn (fun θ => coord ↑(Wraw.param θ)) Ω₁)
    (hΩ₁tube : ∀ θ ∈ Ω₁, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder)
    (hΩ₁max : ∀ θ, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder → θ ∈ Ω₁)
    (hlateral : ∀ θ ∈ Ω₁ ∩ Ω₂, (coord ↑(Wraw.param θ)).2.1 ∈ spliceSquareBoundary) :
    ∃ (S : hD.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N := by
  classical
  have hGD : doublePointSet G G.domain \ T.chart '' spliceCylinder =
      doublePointSet D D.domain \ T.chart '' spliceCylinder := by
    rw [hD.doublePointSet_eq_of_isCrossRegluedCell hG]
  let Rdata : CrossSeamRegluedData T G :=
    { cell := cell, domain_eq := hdomain, coord := coord, bijOn_coord := hcoord,
      reglued_eq := hreglued, resolved_eq := hresolved, eqOn_compl := hcompl }
  have hdouble : doublePointSet cell cell.domain =
      doublePointSet D D.domain \ hD.singularSet.branchCarrier c :=
    Rdata.doublePointSet_cell_eq hGD
  have hcell : NormalSingularCellData cell BdM B :=
    Rdata.normalOfTube hGD (hD.locallyInjective_of_isCrossRegluedCell hG)
      (hD.fiber_le_two_of_isCrossRegluedCell hG)
      (hD.range_boundary_subset_of_isCrossRegluedCell hG)
      (hD.image_inter_boundary_of_isCrossRegluedCell hG)
      (hD.crossing_outside_of_isCrossRegluedCell hG T.branchCarrier_subset_tube) hendDisks
      hends htubeBdM hBdM
  have hdom : ∀ θ : loopCircle, (Wraw.param θ : EuclideanSpace ℝ (Fin 2)) ∈ G.domain :=
    fun θ => G.frontier_subset_domain (Wraw.param θ).2
  have hmem₁ : ∀ θ ∈ Ω₁, (Wraw.param θ : EuclideanSpace ℝ (Fin 2)) ∈
      G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder) :=
    fun θ hθ => ⟨hdom θ, hΩ₁tube θ hθ⟩
  have hrest : ∀ θ ∈ Ω₂, ⇑cell ↑(Wraw.param θ) = ⇑G ↑(Wraw.param θ) := by
    intro θ hθ
    by_cases hcyl : ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder
    · have hmem : (Wraw.param θ : EuclideanSpace ℝ (Fin 2)) ∈
          G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder) := ⟨hdom θ, hcyl⟩
      have hq : coord ↑(Wraw.param θ) ∈ bentSource := hcoord.mapsTo hmem
      have hlat := hlateral θ ⟨hΩ₁max θ hcyl, hθ⟩
      have hmodel : crossSeamResolve (coord ↑(Wraw.param θ)) =
          crossSeamInclude (coord ↑(Wraw.param θ)) :=
        ((crossSeamResolveHomotopy_one _).symm.trans
            (crossSeamResolveHomotopy_eq_of_mem_lateral 1 hq hlat)).trans
          ((crossSeamResolveHomotopy_eq_of_mem_lateral 0 hq hlat).symm.trans
            (crossSeamResolveHomotopy_zero _))
      exact (hresolved hmem).trans ((congrArg T.chart hmodel).trans (hreglued hmem).symm)
    · exact hcompl ⟨hdom θ, hcyl⟩
  have hdisk : T.chart '' spliceEndDisks ⊆ Set.range ρ := Subset.trans hendDisks hrange
  obtain ⟨Wcross⟩ := exists_boundaryWordWitness_of_crossSeamBoundary (cell := cell) hρ hdomain
    T.isTube.continuousOn_chart Wraw hΩ₁ hΩ₂ hcover
    (co := fun θ => coord ↑(Wraw.param θ)) hcocont (fun θ hθ => hcoord.mapsTo (hmem₁ θ hθ))
    (fun θ hθ => hreglued (hmem₁ θ hθ)) (fun θ hθ => hresolved (hmem₁ θ hθ)) hrest hlateral
    (fun θ hθ => (hends _ (hmem₁ θ hθ)).mp (Wraw.param θ).2) hdisk
  exact exists_descendingSurgery_not_loopClassMeets_preserving_witness_of_injection hGd origin
    hinj hmiss
    (crossSeamResolutionDataOfTube (T := T) (G := G) Rdata hcell
      (hD.image_subset_of_isCrossRegluedCell hG) hGD
      (hD.deletedBranchEquiv hcell c hdouble)
      fun b => hD.branchCarrier_deletedBranchEquiv hcell c hdouble b)
    σ₀ τ₀ υ₀ φ₀ ev hev hσ hτ hυ hφ γ hγ hγN Wdirect Wcross

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CrossRegluedCellPredicate.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundarySurgeryCellPredicate.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v w

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

def IsBoundarySurgeryCell (hD : NormalSingularCellData D BdM B) (c : hD.singularSet.Branch)
    (Gd : SingularTwoCell M) : Prop :=
  ∃ A C U V : Set (EuclideanSpace ℝ (Fin 2)),
  ∃ p q r s : EuclideanSpace ℝ (Fin 2),
  ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
  ∃ pullback : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
    IsPLBall 1 A ∧ IsPLBall 1 C ∧ Disjoint A C ∧
    hD.branchPreimage c = A ∪ C ∧
    IsPLBall 1 U ∧ IsPLBall 1 V ∧ Disjoint U V ∧
    IsPLHomeomorphOn g A C ∧
    p ∈ A ∧ q ∈ A ∧ r ∈ C ∧ s ∈ C ∧
    EqOn D (D ∘ g) A ∧
    ((g p = r ∧ g q = s) ∨ (g p = s ∧ g q = r)) ∧
    MapsTo pullback Gd.domain D.domain ∧
    InjOn pullback Gd.domain ∧
    EqOn (D ∘ pullback) Gd Gd.domain ∧
    Disjoint (pullback '' Gd.domain) C ∧
    Gd '' Gd.domain ⊆ D '' D.domain ∧
    Set.range Gd.boundary = D '' (U ∪ V) ∧
    Gd '' Gd.domain ∩ BdM = Set.range Gd.boundary ∧
    Set.range Gd.boundary ⊆ B ∧ Gd '' Gd.domain ∩ BdM ⊆ B ∧
    (∀ x ∈ Gd.domain, ∃ W ∈ 𝓝[Gd.domain] x, Set.InjOn Gd W) ∧
    (∀ y, (Gd.domain ∩ Gd ⁻¹' {y}).encard ≤ 2) ∧
    doublePointSet Gd Gd.domain ⊆ doublePointSet D D.domain ∧
    Disjoint (doublePointSet Gd Gd.domain) (hD.singularSet.branchCarrier c) ∧
    Nonempty (NormalSingularSetTriangulation Gd BdM) ∧
    Nonempty (NormalSingularCellData Gd BdM B) ∧
    ∃ (x y : M) (σ : Path x y) (ω : Path y x)
        (e : loopCircle ≃ₜ frontier Gd.domain),
      Set.range σ = D '' U ∧ Set.range ω = D '' V ∧
        (∀ θ, Gd (e θ) = pathToCircle (σ.trans ω) θ) ∧
        ∃ R T : Set (EuclideanSpace ℝ (Fin 2)),
        ∃ (a' b' : frontier Gd.domain) (ρ : Path a' b') (κ : Path b' a'),
          frontier Gd.domain = R ∪ T ∧
          Gd '' R = D '' U ∧ Gd '' T = D '' V ∧
          Function.Injective ρ ∧ Function.Injective κ ∧
          Set.range (fun t => ((ρ t : frontier Gd.domain) :
            EuclideanSpace ℝ (Fin 2))) = R ∧
          Set.range (fun t => ((κ t : frontier Gd.domain) :
            EuclideanSpace ℝ (Fin 2))) = T ∧
          (∀ θ, e θ = pathToCircle (ρ.trans κ) θ) ∧
          ∃ U₁ U₂ U₃ : Set (EuclideanSpace ℝ (Fin 2)),
            IsClosed U₁ ∧ IsClosed U₂ ∧ IsClosed U₃ ∧
            U₁ ∪ U₂ ∪ U₃ = D.domain ∧ U₁ ∩ U₂ = A ∧ U₂ ∩ U₃ = C ∧
            D.domain \ U₂ ⊆ pullback '' Gd.domain ∧
            Disjoint (pullback '' Gd.domain) (U₂ \ A)

theorem exists_isBoundarySurgeryCell_of_boundaryBranch [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    (hc : hD.singularSet.IsBoundaryBranch c) :
    ∃ Gd : SingularTwoCell M, hD.IsBoundarySurgeryCell c Gd := by
  obtain ⟨A, C, U, V, p, q, r, s, g, Gd, pullback, hrest⟩ :=
    hD.exists_boundary_surgery_cell_of_boundaryBranch hc
  exact ⟨Gd, A, C, U, V, p, q, r, s, g, pullback, hrest⟩

theorem nonempty_normalSingularCellData_of_isBoundarySurgeryCell
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {Gd : SingularTwoCell M} (hGd : hD.IsBoundarySurgeryCell c Gd) :
    Nonempty (NormalSingularCellData Gd BdM B) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, hN, -⟩ := hGd
  exact hN

theorem image_subset_of_isBoundarySurgeryCell (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {Gd : SingularTwoCell M}
    (hGd : hD.IsBoundarySurgeryCell c Gd) : ⇑Gd '' Gd.domain ⊆ ⇑D '' D.domain := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, him, -⟩ := hGd
  exact him

theorem doublePointSet_subset_of_isBoundarySurgeryCell (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {Gd : SingularTwoCell M}
    (hGd : hD.IsBoundarySurgeryCell c Gd) :
    doublePointSet Gd Gd.domain ⊆ doublePointSet D D.domain := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hsub, -⟩ := hGd
  exact hsub

theorem disjoint_doublePointSet_branchCarrier_of_isBoundarySurgeryCell
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {Gd : SingularTwoCell M} (hGd : hD.IsBoundarySurgeryCell c Gd) :
    Disjoint (doublePointSet Gd Gd.domain) (hD.singularSet.branchCarrier c) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hmissc, -⟩ := hGd
  exact hmissc

theorem not_isBoundarySurgeryCell_self (hD : NormalSingularCellData D BdM B)
    (c : hD.singularSet.Branch) : ¬ hD.IsBoundarySurgeryCell c D := by
  intro hGd
  obtain ⟨z, hz⟩ := (hD.singularSet.branchCarrier_isConnected c).nonempty
  exact Set.disjoint_right.mp
    (hD.disjoint_doublePointSet_branchCarrier_of_isBoundarySurgeryCell hGd) hz
    (hD.singularSet.branchCarrier_subset_doublePointSet c hz)

theorem exists_injective_boundaryArcs_of_isBoundarySurgeryCell
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {Gd : SingularTwoCell M} (hGd : hD.IsBoundarySurgeryCell c Gd) :
    ∃ R T : Set (EuclideanSpace ℝ (Fin 2)),
    ∃ (x y : M) (σ : Path x y) (ω : Path y x) (e : loopCircle ≃ₜ frontier Gd.domain),
    ∃ (a' b' : frontier Gd.domain) (ρ : Path a' b') (κ : Path b' a'),
      frontier Gd.domain = R ∪ T ∧
      Set.range σ = ⇑Gd '' R ∧ Set.range ω = ⇑Gd '' T ∧
      (∀ θ, Gd (e θ) = pathToCircle (σ.trans ω) θ) ∧
      Function.Injective ρ ∧ Function.Injective κ ∧
      Set.range (fun t => ((ρ t : frontier Gd.domain) :
        EuclideanSpace ℝ (Fin 2))) = R ∧
      Set.range (fun t => ((κ t : frontier Gd.domain) :
        EuclideanSpace ℝ (Fin 2))) = T ∧
      (∀ θ, e θ = pathToCircle (ρ.trans κ) θ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -,
    x, y, σ, ω, e, hσ, hω, hparam, R, T, a', b', ρ, κ,
    hfront, hRim, hTim, hρinj, hκinj, hρrange, hκrange, heparam, -⟩ := hGd
  exact ⟨R, T, x, y, σ, ω, e, a', b', ρ, κ, hfront, hσ.trans hRim.symm, hω.trans hTim.symm,
    hparam, hρinj, hκinj, hρrange, hκrange, heparam⟩

theorem exists_branchOrigin_of_isBoundarySurgeryCell [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {Gd : SingularTwoCell M} (hGd : hD.IsBoundarySurgeryCell c Gd)
    (hG : NormalSingularCellData Gd BdM B) :
    ∃ origin : hG.singularSet.Branch → hD.singularSet.Branch,
      Function.Injective origin ∧ ∀ b, origin b ≠ c := by
  obtain ⟨_, _, _, _, _, _, _, _, _, pb,
    -, -, -, hpre, -, -, -, -, -, -,
    -, -, -, -, hmaps, hinjp, heqp, -, -, -,
    -, -, -, -, -, hsub, hmissc, -, -,
    _, _, _, _, _, -, -, -, _, _, _, _, _, _,
    -, -, -, -, -, -, -, -,
    U₁, U₂, U₃, h₁, h₂, h₃, hunion, h₁₂, h₂₃, hout, hin⟩ := hGd
  have hPD : pb '' Gd.domain ⊆ D.domain := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmaps hx
  have hdps : doublePointSet Gd Gd.domain = doublePointSet D (pb '' Gd.domain) :=
    doublePointSet_eq_image_of_pullback hinjp heqp
  have hwhole : ∀ a : hD.singularSet.Branch,
      hD.singularSet.branchCarrier a ⊆ doublePointSet Gd Gd.domain ∨
        Disjoint (hD.singularSet.branchCarrier a) (doublePointSet Gd Gd.domain) := by
    intro a
    by_cases hac : a = c
    · refine Or.inr ?_
      rw [hac]
      exact hmissc.symm
    · rw [hdps]
      exact hD.branchCarrier_subset_or_disjoint_doublePointSet h₁ h₂ h₃ hpre hunion h₁₂ h₂₃
        hPD hout hin hac
  exact ⟨hD.singularSet.branchOrigin hG.singularSet hsub,
    hD.singularSet.injective_branchOrigin_of_subset_or_disjoint hG.singularSet hsub hwhole,
    hD.singularSet.branchOrigin_ne hG.singularSet hsub hmissc⟩

theorem exists_descendingSurgery_of_crossSeamTube_reversing_of_isBoundarySurgeryCell
    [T2Space M] {U : Set M} {hD : NormalSingularCellData D BdM B}
    {c : hD.singularSet.Branch}
    (T : CrossSeamTubeData hD c U) {G cell : SingularTwoCell M}
    {coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)}
    (hdomain : cell.domain = G.domain)
    (hcoord : BijOn coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) bentSource)
    (hreglued : EqOn G (T.chart ∘ crossSeamInclude ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hresolved : EqOn cell (T.chart ∘ crossSeamResolve ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hcompl : EqOn cell G (G.domain \ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hG : hD.IsCrossRegluedCell c G)
    (hendDisks : T.chart '' spliceEndDisks ⊆ B)
    (hends : ∀ x ∈ G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder),
      x ∈ frontier G.domain ↔ (coord x).2.2 = 0 ∨ (coord x).2.2 = 1)
    (htubeBdM : T.chart '' spliceCylinder ∩ BdM ⊆ T.chart '' spliceEndDisks)
    (hBdM : B ⊆ BdM)
    {Gd : SingularTwoCell M} (hGd : hD.IsBoundarySurgeryCell c Gd)
    {Q : Type w} [TopologicalSpace Q] {p' q' u' v' : Q}
    (σ₀ : Path p' q') (τ₀ : Path q' u') (υ₀ : Path u' v') (φ₀ : Path v' p')
    (ev : loopCircle → Q)
    (hev : ∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ)
    {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] {f : Q → X} {x a b : X}
    {σ υ : Path a b} {τ φ : Path b a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hτ : ∀ t, τ t = f (τ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t))
    (hφ : ∀ t, φ t = f (φ₀ t)) (γ : freeLoop X) (hγ : ∀ θ, γ θ = f (ev θ))
    {N : Subgroup (FundamentalGroup X x)} [N.Normal] (hγN : ¬loopClassMeets γ x N)
    {ρ : X → M} (hρ : IsEmbedding ρ) (hrange : B ⊆ Set.range ρ)
    (Wdirect : BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ.symm)))
    (Wraw : BoundaryWordWitness G ρ (pathToCircle (σ.trans (φ.trans (υ.trans τ)))))
    {Ω₁ Ω₂ : Set loopCircle} (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂)
    (hcover : Ω₁ ∪ Ω₂ = univ)
    (hcocont : ContinuousOn (fun θ => coord ↑(Wraw.param θ)) Ω₁)
    (hΩ₁tube : ∀ θ ∈ Ω₁, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder)
    (hΩ₁max : ∀ θ, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder → θ ∈ Ω₁)
    (hlateral : ∀ θ ∈ Ω₁ ∩ Ω₂, (coord ↑(Wraw.param θ)).2.1 ∈ spliceSquareBoundary) :
    ∃ (S : hD.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N := by
  obtain ⟨hnormal⟩ := hD.nonempty_normalSingularCellData_of_isBoundarySurgeryCell hGd
  obtain ⟨origin, hinj, hmiss⟩ := hD.exists_branchOrigin_of_isBoundarySurgeryCell hGd hnormal
  exact exists_descendingSurgery_of_crossSeamTube_reversing_of_isCrossRegluedCell T hdomain
    hcoord hreglued hresolved hcompl hG hendDisks hends htubeBdM hBdM hnormal origin hinj
    hmiss σ₀ τ₀ υ₀ φ₀ ev hev hσ hτ hυ hφ γ hγ hγN hρ hrange Wdirect Wraw hΩ₁ hΩ₂ hcover
    hcocont hΩ₁tube hΩ₁max hlateral

theorem exists_descendingSurgery_of_crossSeamTube_preserving_of_isBoundarySurgeryCell
    [T2Space M] {U : Set M} {hD : NormalSingularCellData D BdM B}
    {c : hD.singularSet.Branch}
    (T : CrossSeamTubeData hD c U) {G cell : SingularTwoCell M}
    {coord : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)}
    (hdomain : cell.domain = G.domain)
    (hcoord : BijOn coord (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)) bentSource)
    (hreglued : EqOn G (T.chart ∘ crossSeamInclude ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hresolved : EqOn cell (T.chart ∘ crossSeamResolve ∘ coord)
      (G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hcompl : EqOn cell G (G.domain \ ⇑G ⁻¹' (T.chart '' spliceCylinder)))
    (hG : hD.IsCrossRegluedCell c G)
    (hendDisks : T.chart '' spliceEndDisks ⊆ B)
    (hends : ∀ x ∈ G.domain ∩ ⇑G ⁻¹' (T.chart '' spliceCylinder),
      x ∈ frontier G.domain ↔ (coord x).2.2 = 0 ∨ (coord x).2.2 = 1)
    (htubeBdM : T.chart '' spliceCylinder ∩ BdM ⊆ T.chart '' spliceEndDisks)
    (hBdM : B ⊆ BdM)
    {Gd : SingularTwoCell M} (hGd : hD.IsBoundarySurgeryCell c Gd)
    {Q : Type w} [TopologicalSpace Q] {p' q' u' v' : Q}
    (σ₀ : Path p' q') (τ₀ : Path q' u') (υ₀ : Path u' v') (φ₀ : Path v' p')
    (ev : loopCircle → Q)
    (hev : ∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ)
    {X : Type v} [TopologicalSpace X] [PathConnectedSpace X] {f : Q → X} {x a b : X}
    {σ : Path a b} {τ : Path b b} {υ : Path b a} {φ : Path a a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hτ : ∀ t, τ t = f (τ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t))
    (hφ : ∀ t, φ t = f (φ₀ t)) (γ : freeLoop X) (hγ : ∀ θ, γ θ = f (ev θ))
    {N : Subgroup (FundamentalGroup X x)} [N.Normal] (hγN : ¬loopClassMeets γ x N)
    {ρ : X → M} (hρ : IsEmbedding ρ) (hrange : B ⊆ Set.range ρ)
    (Wdirect : BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ)))
    (Wraw : BoundaryWordWitness G ρ
      (pathToCircle (σ.trans (τ.symm.trans (υ.trans φ.symm)))))
    {Ω₁ Ω₂ : Set loopCircle} (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂)
    (hcover : Ω₁ ∪ Ω₂ = univ)
    (hcocont : ContinuousOn (fun θ => coord ↑(Wraw.param θ)) Ω₁)
    (hΩ₁tube : ∀ θ ∈ Ω₁, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder)
    (hΩ₁max : ∀ θ, ⇑G ↑(Wraw.param θ) ∈ T.chart '' spliceCylinder → θ ∈ Ω₁)
    (hlateral : ∀ θ ∈ Ω₁ ∩ Ω₂, (coord ↑(Wraw.param θ)).2.1 ∈ spliceSquareBoundary) :
    ∃ (S : hD.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N := by
  obtain ⟨hnormal⟩ := hD.nonempty_normalSingularCellData_of_isBoundarySurgeryCell hGd
  obtain ⟨origin, hinj, hmiss⟩ := hD.exists_branchOrigin_of_isBoundarySurgeryCell hGd hnormal
  exact exists_descendingSurgery_of_crossSeamTube_preserving_of_isCrossRegluedCell T hdomain
    hcoord hreglued hresolved hcompl hG hendDisks hends htubeBdM hBdM hnormal origin hinj
    hmiss σ₀ τ₀ υ₀ φ₀ ev hev hσ hτ hυ hφ γ hγ hγN hρ hrange Wdirect Wraw hΩ₁ hΩ₂ hcover
    hcocont hΩ₁tube hΩ₁max hlateral

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundarySurgeryCellPredicate.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryWordWitnessOfCell.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

namespace BoundaryWordWitness

section Lift

variable {M : Type u} [TopologicalSpace M] {X : Type v} [TopologicalSpace X] {ρ : X → M}

noncomputable def liftPath (hρ : IsEmbedding ρ) {a b : X} (γ : Path (ρ a) (ρ b))
    (hγ : ∀ t, γ t ∈ Set.range ρ) : Path a b where
  toFun t := Classical.choose (Set.mem_range.mp (hγ t))
  continuous_toFun := hρ.isInducing.continuous_iff.mpr <| by
    have hspec : (ρ ∘ fun t => Classical.choose (Set.mem_range.mp (hγ t))) = ⇑γ :=
      funext fun t => Classical.choose_spec (Set.mem_range.mp (hγ t))
    rw [hspec]
    exact γ.continuous
  source' := hρ.injective ((Classical.choose_spec (Set.mem_range.mp (hγ 0))).trans γ.source)
  target' := hρ.injective ((Classical.choose_spec (Set.mem_range.mp (hγ 1))).trans γ.target)

theorem liftPath_apply (hρ : IsEmbedding ρ) {a b : X} (γ : Path (ρ a) (ρ b))
    (hγ : ∀ t, γ t ∈ Set.range ρ) (t : unitInterval) : ρ (liftPath hρ γ hγ t) = γ t :=
  Classical.choose_spec (Set.mem_range.mp (hγ t))

theorem range_liftPath (hρ : IsEmbedding ρ) {a b : X} (γ : Path (ρ a) (ρ b))
    (hγ : ∀ t, γ t ∈ Set.range ρ) {S : Set X} (hS : Set.range ⇑γ = ρ '' S) :
    Set.range ⇑(liftPath hρ γ hγ) = S := by
  refine hρ.injective.image_injective ?_
  rw [← hS, ← Set.range_comp]
  exact congrArg Set.range (funext fun t => liftPath_apply hρ γ hγ t)

end Lift

section Word

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : Type v} [TopologicalSpace X] {G : SingularTwoCell M} {ρ : X → M}

def ofHomotopicWord {w₁ w₂ : freeLoop X} (W : BoundaryWordWitness G ρ w₁)
    (h : w₁.Homotopic w₂) : BoundaryWordWitness G ρ w₂ where
  param := W.param
  loop := W.loop
  realizes := W.realizes
  homotopic := W.homotopic.trans h

end Word

section Match

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : Type v} [TopologicalSpace X] {G : SingularTwoCell M} {ρ : X → M}

theorem exists_of_twoArcMatch [T2Space M] (hρ : IsEmbedding ρ)
    (e : loopCircle ≃ₜ frontier G.domain) {a b : X} {P : Path a b} {Q : Path b a}
    (hP : Function.Injective ⇑P) (hQ : Function.Injective ⇑Q)
    {α : Path (ρ a) (ρ b)} {ω : Path (ρ b) (ρ a)}
    (hparam : ∀ θ, G (e θ) = pathToCircle (α.trans ω) θ)
    (hα : Set.range ⇑α = ρ '' Set.range ⇑P) (hω : Set.range ⇑ω = ρ '' Set.range ⇑Q) :
    Nonempty (BoundaryWordWitness G ρ (pathToCircle (P.trans Q))) := by
  have : T2Space X := hρ.t2Space
  have hαmem : ∀ t, α t ∈ Set.range ρ := by
    intro t
    have ht : α t ∈ Set.range ⇑α := Set.mem_range_self t
    rw [hα] at ht
    obtain ⟨y, -, hy⟩ := ht
    exact ⟨y, hy⟩
  have hωmem : ∀ t, ω t ∈ Set.range ρ := by
    intro t
    have ht : ω t ∈ Set.range ⇑ω := Set.mem_range_self t
    rw [hω] at ht
    obtain ⟨y, -, hy⟩ := ht
    exact ⟨y, hy⟩
  have hPhom : (liftPath hρ α hαmem).Homotopic P :=
    Path.Homotopic.of_injective_of_range_eq hP (range_liftPath hρ α hαmem hα)
  have hQhom : (liftPath hρ ω hωmem).Homotopic Q :=
    Path.Homotopic.of_injective_of_range_eq hQ (range_liftPath hρ ω hωmem hω)
  refine ⟨{ param := e
            loop := pathToCircle ((liftPath hρ α hαmem).trans (liftPath hρ ω hωmem))
            realizes := fun θ => ?_
            homotopic := pathToCircle_homotopic (hPhom.hcomp hQhom) }⟩
  rw [hparam θ]
  exact (pathToCircle_eq_of_forall ((liftPath hρ α hαmem).trans (liftPath hρ ω hωmem))
    (α.trans ω) (trans_apply_eq_map (fun t => (liftPath_apply hρ α hαmem t).symm)
      (fun t => (liftPath_apply hρ ω hωmem t).symm)) θ).symm

theorem exists_of_twoArcMatch_reversing [T2Space M] (hρ : IsEmbedding ρ)
    (e : loopCircle ≃ₜ frontier G.domain) {a b : X} {σ υ : Path a b}
    (hσ : Function.Injective ⇑σ) (hυ : Function.Injective ⇑υ)
    {α : Path (ρ a) (ρ b)} {ω : Path (ρ b) (ρ a)}
    (hparam : ∀ θ, G (e θ) = pathToCircle (α.trans ω) θ)
    (hα : Set.range ⇑α = ρ '' Set.range ⇑σ) (hω : Set.range ⇑ω = ρ '' Set.range ⇑υ) :
    Nonempty (BoundaryWordWitness G ρ (pathToCircle (σ.trans υ.symm))) := by
  refine exists_of_twoArcMatch hρ e hσ ?_ hparam hα ?_
  · intro s t hst
    have h : υ (unitInterval.symm s) = υ (unitInterval.symm t) := hst
    exact unitInterval.symm_bijective.injective (hυ h)
  · rwa [Path.symm_range]

theorem exists_of_twoArcMatch_self [T2Space M] (e : loopCircle ≃ₜ frontier G.domain)
    {y z : M} {α : Path y z} {ω : Path z y} (hα : Function.Injective ⇑α)
    (hω : Function.Injective ⇑ω) (hparam : ∀ θ, G (e θ) = pathToCircle (α.trans ω) θ) :
    Nonempty (BoundaryWordWitness G (id : M → M) (pathToCircle (α.trans ω))) :=
  exists_of_twoArcMatch (X := M) (ρ := id) _root_.Topology.IsEmbedding.id e hα hω hparam
    (Set.image_id _).symm (Set.image_id _).symm

end Match

end BoundaryWordWitness

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryWordWitnessOfCell.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseFromSource.lean ======
section


open Set Topology
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v w

namespace BoundaryWordWitness

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : Type v} [TopologicalSpace X] {G : SingularTwoCell M} {ρ : X → M}

private theorem map_source_homotopy {Q : Type w} [TopologicalSpace Q]
    (f : Q → X) (hf : Continuous f) {p q : Q} {a b : X}
    {P₀ P₁ : Path p q} {P₁X P : Path a b}
    (hP : ∀ t, P t = f (P₀ t)) (hP₁X : ∀ t, P₁X t = f (P₁ t))
    (hsource : P₁.Homotopic P₀) : P₁X.Homotopic P := by
  have ha : a = f p := by simpa using hP 0
  have hb : b = f q := by simpa using hP 1
  subst a
  subst b
  have hPeq : P = P₀.map hf := by
    apply Path.ext
    exact funext hP
  have hP₁Xeq : P₁X = P₁.map hf := by
    apply Path.ext
    exact funext hP₁X
  rw [hPeq, hP₁Xeq]
  exact hsource.map ⟨f, hf⟩

private theorem source_homotopic_of_injective_of_range_subset
    {Q : Type w} [TopologicalSpace Q] [T2Space Q] {p q : Q}
    {P₀ P₁ : Path p q} (hP₀ : Function.Injective ⇑P₀)
    (hP₁ : Set.range ⇑P₁ ⊆ Set.range ⇑P₀) : P₁.Homotopic P₀ := by
  have hemb : Topology.IsEmbedding ⇑P₀ :=
    (P₀.continuous.isClosedEmbedding hP₀).toIsEmbedding
  have hmem : ∀ t : unitInterval, P₁ t ∈ Set.range ⇑P₀ := by
    intro t
    exact hP₁ (Set.mem_range_self t)
  obtain ⟨φ, hcont, hzero, hone, happ⟩ :
      ∃ φ : unitInterval → unitInterval, Continuous φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
        ∀ t, P₀ (φ t) = P₁ t := by
    refine ⟨fun t => hemb.toHomeomorph.symm ⟨P₁ t, hmem t⟩,
      hemb.toHomeomorph.symm.continuous.comp (P₁.continuous.subtype_mk hmem), ?_, ?_, ?_⟩
    · change hemb.toHomeomorph.symm ⟨P₁ 0, hmem 0⟩ = 0
      have hval : (⟨P₁ 0, hmem 0⟩ : Set.range ⇑P₀) = ⟨P₀ 0, Set.mem_range_self 0⟩ :=
        Subtype.ext (P₁.source.trans P₀.source.symm)
      rw [hval]
      exact hemb.toHomeomorph_symm_apply 0
    · change hemb.toHomeomorph.symm ⟨P₁ 1, hmem 1⟩ = 1
      have hval : (⟨P₁ 1, hmem 1⟩ : Set.range ⇑P₀) = ⟨P₀ 1, Set.mem_range_self 1⟩ :=
        Subtype.ext (P₁.target.trans P₀.target.symm)
      rw [hval]
      exact hemb.toHomeomorph_symm_apply 1
    · intro t
      change P₀ (hemb.toHomeomorph.symm ⟨P₁ t, hmem t⟩) = P₁ t
      obtain ⟨s, hs⟩ := hmem t
      have hval : (⟨P₁ t, hmem t⟩ : Set.range ⇑P₀) = ⟨P₀ s, Set.mem_range_self s⟩ :=
        Subtype.ext hs.symm
      rw [hval, hemb.toHomeomorph_symm_apply s]
      exact hs
  have hre : P₀.reparam φ hcont hzero hone = P₁ := by
    ext t
    exact happ t
  have hhom : P₀.Homotopic (P₀.reparam φ hcont hzero hone) :=
    ⟨Path.Homotopy.reparam P₀ φ hcont hzero hone⟩
  rw [hre] at hhom
  exact hhom.symm

theorem push_source_homotopy {Q : Type w} [TopologicalSpace Q] [T2Space Q]
    (f : Q → X) (hf : Continuous f) {p q : Q} {P₀ P₁ : Path p q}
    (hP₀ : Function.Injective ⇑P₀) (hP₁ : Set.range ⇑P₁ ⊆ Set.range ⇑P₀)
    {a b : X} {P₁X P : Path a b}
    (hP : ∀ t, P t = f (P₀ t)) (hP₁X : ∀ t, P₁X t = f (P₁ t)) :
    P₁X.Homotopic P := by
  exact map_source_homotopy f hf hP hP₁X
    (source_homotopic_of_injective_of_range_subset hP₀ hP₁)

theorem push_source_homotopy_reverse {Q : Type w} [TopologicalSpace Q] [T2Space Q]
    (f : Q → X) (hf : Continuous f) {p q : Q} {P₀ : Path p q} {P₁ : Path q p}
    (hP₀ : Function.Injective ⇑P₀) (hP₁ : Set.range ⇑P₁ ⊆ Set.range ⇑P₀)
    {a b : X} {P₁X : Path b a} {P : Path a b}
    (hP : ∀ t, P t = f (P₀ t)) (hP₁X : ∀ t, P₁X t = f (P₁ t)) :
    P₁X.Homotopic P.symm := by
  have hPrev : ∀ t, P.symm t = f (P₀.symm t) := by
    intro t
    change P (unitInterval.symm t) = f (P₀ (unitInterval.symm t))
    exact hP _
  have hP₁symm : Set.range ⇑P₁ ⊆ Set.range ⇑P₀.symm := by
    rw [P₀.symm_range]
    exact hP₁
  have hP₀symm : Function.Injective ⇑P₀.symm := by
    intro s t hst
    exact unitInterval.symm_bijective.injective (hP₀ hst)
  exact map_source_homotopy f hf hPrev hP₁X
    (source_homotopic_of_injective_of_range_subset hP₀symm hP₁symm)

private theorem witness_of_pushed_two_arcs
    {a b : X} {P : Path a b} {Q : Path b a} {P' : Path a b} {Q' : Path b a}
    (hP : P'.Homotopic P) (hQ : Q'.Homotopic Q)
    (e : loopCircle ≃ₜ frontier G.domain)
    {α : Path (ρ a) (ρ b)} {ω : Path (ρ b) (ρ a)}
    (hparam : ∀ θ, G (e θ) = pathToCircle (α.trans ω) θ)
    (hα : ∀ t, α t = ρ (P' t)) (hω : ∀ t, ω t = ρ (Q' t)) :
    ∃ W : BoundaryWordWitness G ρ (pathToCircle (P.trans Q)), W.param = e := by
  let loop₁ := pathToCircle (P'.trans Q')
  have hreal : ∀ θ, ρ (loop₁ θ) = G (e θ) := by
    intro θ
    rw [hparam θ]
    exact (pathToCircle_eq_of_forall (P'.trans Q') (α.trans ω)
      (trans_apply_eq_map (f := ρ) (fun t => by rw [hα t])
        (fun t => by rw [hω t])) θ).symm
  exact ⟨{
    param := e
    loop := loop₁
    realizes := hreal
    homotopic := pathToCircle_homotopic (hP.hcomp hQ) }, rfl⟩

theorem exists_of_sourceDirectMatch_reversing
    {Q : Type w} [TopologicalSpace Q] [T2Space Q]
    (f : Q → X) (hf : Continuous f)
    {p q p' q' : Q} (σ₀ : Path p q) (υ₀ : Path p' q')
    (hσ₀ : Function.Injective ⇑σ₀) (hυ₀ : Function.Injective ⇑υ₀)
    {σ₁ : Path p q} {υ₁ : Path p' q'}
    (hσ₁ : Set.range ⇑σ₁ ⊆ Set.range ⇑σ₀)
    (hυ₁ : Set.range ⇑υ₁ ⊆ Set.range ⇑υ₀)
    {a b : X} {σ υ : Path a b} {σX υX : Path a b}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t))
    (hσX : ∀ t, σX t = f (σ₁ t)) (hυX : ∀ t, υX t = f (υ₁ t))
    (e : loopCircle ≃ₜ frontier G.domain)
    {α : Path (ρ a) (ρ b)} {ω : Path (ρ b) (ρ a)}
    (hparam : ∀ θ, G (e θ) = pathToCircle (α.trans ω) θ)
    (hα : ∀ t, α t = ρ (σX t)) (hω : ∀ t, ω t = ρ (υX.symm t)) :
    ∃ W : BoundaryWordWitness G ρ (pathToCircle (σ.trans υ.symm)), W.param = e := by
  have hσhom := push_source_homotopy f hf hσ₀ hσ₁ hσ hσX
  have hυrange : Set.range ⇑υ₁.symm ⊆ Set.range ⇑υ₀ := by
    rw [Path.symm_range]
    exact hυ₁
  have hυXrev : ∀ t, υX.symm t = f (υ₁.symm t) := by
    intro t
    change υX (unitInterval.symm t) = f (υ₁ (unitInterval.symm t))
    exact hυX _
  have hυhom := push_source_homotopy_reverse f hf hυ₀ hυrange hυ hυXrev
  exact witness_of_pushed_two_arcs (P := σ) (Q := υ.symm) (P' := σX)
    (Q' := υX.symm) hσhom hυhom e hparam hα hω

theorem exists_of_sourceDirectMatch_preserving
    {Q : Type w} [TopologicalSpace Q] [T2Space Q]
    (f : Q → X) (hf : Continuous f)
    {p q p' q' : Q} (σ₀ : Path p q) (υ₀ : Path p' q')
    (hσ₀ : Function.Injective ⇑σ₀) (hυ₀ : Function.Injective ⇑υ₀)
    {σ₁ : Path p q} {υ₁ : Path p' q'}
    (hσ₁ : Set.range ⇑σ₁ ⊆ Set.range ⇑σ₀)
    (hυ₁ : Set.range ⇑υ₁ ⊆ Set.range ⇑υ₀)
    {a b : X} {σ : Path a b} {υ : Path b a} {σX : Path a b} {υX : Path b a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t))
    (hσX : ∀ t, σX t = f (σ₁ t)) (hυX : ∀ t, υX t = f (υ₁ t))
    (e : loopCircle ≃ₜ frontier G.domain)
    {α : Path (ρ a) (ρ b)} {ω : Path (ρ b) (ρ a)}
    (hparam : ∀ θ, G (e θ) = pathToCircle (α.trans ω) θ)
    (hα : ∀ t, α t = ρ (σX t)) (hω : ∀ t, ω t = ρ (υX t)) :
    ∃ W : BoundaryWordWitness G ρ (pathToCircle (σ.trans υ)), W.param = e := by
  have hσhom := push_source_homotopy f hf hσ₀ hσ₁ hσ hσX
  have hυhom := push_source_homotopy f hf hυ₀ hυ₁ hυ hυX
  exact witness_of_pushed_two_arcs (P := σ) (Q := υ) (P' := σX) (Q' := υX)
    hσhom hυhom e hparam hα hω

theorem exists_of_sourceCrossMatch_reversing
    {Q : Type w} [TopologicalSpace Q] [T2Space Q]
    (f : Q → X) (hf : Continuous f)
    {p q u v : Q} (σ₀ : Path p q) (τ₀ : Path q u)
    (υ₀ : Path u v) (φ₀ : Path v p)
    (hσ₀ : Function.Injective ⇑σ₀) (hτ₀ : Function.Injective ⇑τ₀)
    (hυ₀ : Function.Injective ⇑υ₀) (hφ₀ : Function.Injective ⇑φ₀)
    {σ₁ : Path p q} {τ₁ : Path q u} {υ₁ : Path u v} {φ₁ : Path v p}
    (hσ₁ : Set.range ⇑σ₁ ⊆ Set.range ⇑σ₀)
    (hτ₁ : Set.range ⇑τ₁ ⊆ Set.range ⇑τ₀)
    (hυ₁ : Set.range ⇑υ₁ ⊆ Set.range ⇑υ₀)
    (hφ₁ : Set.range ⇑φ₁ ⊆ Set.range ⇑φ₀)
    {a b : X} {σ υ : Path a b} {τ φ : Path b a}
    {τX φX : Path b a} {σX υX : Path a b}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hτ : ∀ t, τ t = f (τ₀ t))
    (hυ : ∀ t, υ t = f (υ₀ t)) (hφ : ∀ t, φ t = f (φ₀ t))
    (hτX : ∀ t, τX t = f (τ₁ t)) (hσX : ∀ t, σX t = f (σ₁ t))
    (hφX : ∀ t, φX t = f (φ₁ t)) (hυX : ∀ t, υX t = f (υ₁ t))
    (e : loopCircle ≃ₜ frontier G.domain)
    {α : Path (ρ b) (ρ a)} {ω : Path (ρ a) (ρ b)}
    (hparam : ∀ θ, G (e θ) = pathToCircle (α.trans ω) θ)
    (hα : ∀ t, α t = ρ ((τX.trans (σX.trans φX)) t))
    (hω : ∀ t, ω t = ρ (υX t)) :
    ∃ W : BoundaryWordWitness G ρ
      (pathToCircle (σ.trans (φ.trans (υ.trans τ)))), W.param = e := by
  have hσhom := push_source_homotopy f hf hσ₀ hσ₁ hσ hσX
  have hτhom := push_source_homotopy f hf hτ₀ hτ₁ hτ hτX
  have hυhom := push_source_homotopy f hf hυ₀ hυ₁ hυ hυX
  have hφhom := push_source_homotopy f hf hφ₀ hφ₁ hφ hφX
  have hlong := hτhom.hcomp (hσhom.hcomp hφhom)
  obtain ⟨W, hW⟩ := witness_of_pushed_two_arcs (P := τ.trans (σ.trans φ)) (Q := υ)
    (P' := τX.trans (σX.trans φX)) (Q' := υX) hlong hυhom e hparam hα hω
  have hrot₂ := pathToCircle_homotopic
    (Path.Homotopic.trans_assoc τ (σ.trans φ) υ)
  have hrot₃ := pathToCircle_trans_homotopic_comm τ ((σ.trans φ).trans υ)
  have hrot₄ := pathToCircle_homotopic
    (Path.Homotopic.trans_assoc (σ.trans φ) υ τ)
  have hrot₅ := pathToCircle_homotopic
    (Path.Homotopic.trans_assoc σ φ (υ.trans τ))
  exact ⟨W.ofHomotopicWord (((hrot₂.trans hrot₃).trans hrot₄).trans hrot₅), hW⟩

theorem exists_of_sourceCrossMatch_preserving
    {Q : Type w} [TopologicalSpace Q] [T2Space Q]
    (f : Q → X) (hf : Continuous f)
    {p q u v : Q} (σ₀ : Path p q) (τ₀ : Path q u)
    (υ₀ : Path u v) (φ₀ : Path v p)
    (hσ₀ : Function.Injective ⇑σ₀) (hτ₀ : Function.Injective ⇑τ₀)
    (hυ₀ : Function.Injective ⇑υ₀) (hφ₀ : Function.Injective ⇑φ₀)
    {σ₁ : Path p q} {τ₁ : Path q u} {υ₁ : Path u v} {φ₁ : Path v p}
    (hσ₁ : Set.range ⇑σ₁ ⊆ Set.range ⇑σ₀)
    (hτ₁ : Set.range ⇑τ₁ ⊆ Set.range ⇑τ₀)
    (hυ₁ : Set.range ⇑υ₁ ⊆ Set.range ⇑υ₀)
    (hφ₁ : Set.range ⇑φ₁ ⊆ Set.range ⇑φ₀)
    {a b : X} {σ : Path a b} {τ : Path b b} {υ : Path b a} {φ : Path a a}
    {σX : Path a b} {τX : Path b b} {υX : Path b a} {φX : Path a a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hτ : ∀ t, τ t = f (τ₀ t))
    (hυ : ∀ t, υ t = f (υ₀ t)) (hφ : ∀ t, φ t = f (φ₀ t))
    (hτX : ∀ t, τX t = f (τ₁ t)) (hσX : ∀ t, σX t = f (σ₁ t))
    (hφX : ∀ t, φX t = f (φ₁ t)) (hυX : ∀ t, υX t = f (υ₁ t))
    (e : loopCircle ≃ₜ frontier G.domain)
    {α : Path (ρ a) (ρ b)} {ω : Path (ρ b) (ρ a)}
    (hparam : ∀ θ, G (e θ) = pathToCircle (α.trans ω) θ)
    (hα : ∀ t, α t = ρ ((φX.symm.trans (σX.trans τX.symm)) t))
    (hω : ∀ t, ω t = ρ (υX t)) :
    ∃ W : BoundaryWordWitness G ρ
      (pathToCircle (σ.trans (τ.symm.trans (υ.trans φ.symm)))), W.param = e := by
  have hσhom := push_source_homotopy f hf hσ₀ hσ₁ hσ hσX
  have hτrange : Set.range ⇑τ₁.symm ⊆ Set.range ⇑τ₀ := by
    rw [Path.symm_range]
    exact hτ₁
  have hτXrev : ∀ t, τX.symm t = f (τ₁.symm t) := by
    intro t
    change τX (unitInterval.symm t) = f (τ₁ (unitInterval.symm t))
    exact hτX _
  have hτhom := push_source_homotopy_reverse f hf hτ₀ hτrange hτ hτXrev
  have hυhom := push_source_homotopy f hf hυ₀ hυ₁ hυ hυX
  have hφrange : Set.range ⇑φ₁.symm ⊆ Set.range ⇑φ₀ := by
    rw [Path.symm_range]
    exact hφ₁
  have hφXrev : ∀ t, φX.symm t = f (φ₁.symm t) := by
    intro t
    change φX (unitInterval.symm t) = f (φ₁ (unitInterval.symm t))
    exact hφX _
  have hφhom := push_source_homotopy_reverse f hf hφ₀ hφrange hφ hφXrev
  have hlong := hφhom.hcomp (hσhom.hcomp hτhom)
  obtain ⟨W, hW⟩ := witness_of_pushed_two_arcs
    (P := φ.symm.trans (σ.trans τ.symm)) (Q := υ)
    (P' := φX.symm.trans (σX.trans τX.symm)) (Q' := υX)
    hlong hυhom e hparam hα hω
  have hrot₂ := pathToCircle_homotopic
    (Path.Homotopic.trans_assoc φ.symm (σ.trans τ.symm) υ)
  have hrot₃ := pathToCircle_trans_homotopic_comm φ.symm ((σ.trans τ.symm).trans υ)
  have hrot₄ := pathToCircle_homotopic
    (Path.Homotopic.trans_assoc (σ.trans τ.symm) υ φ.symm)
  have hrot₅ := pathToCircle_homotopic
    (Path.Homotopic.trans_assoc σ τ.symm (υ.trans φ.symm))
  exact ⟨W.ofHomotopicWord (((hrot₂.trans hrot₃).trans hrot₄).trans hrot₅), hW⟩

end BoundaryWordWitness

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseFromSource.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCandidatesOfCut.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

namespace BoundaryWordWitness

section Reverse

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : Type v} [TopologicalSpace X] {G : SingularTwoCell M} {ρ : X → M}

def ofReversedWord {w : freeLoop X} (W : BoundaryWordWitness G ρ w) :
    BoundaryWordWitness G ρ (w.comp ⟨fun θ => -θ, continuous_neg⟩) where
  param := (Homeomorph.neg loopCircle).trans W.param
  loop := W.loop.comp ⟨fun θ => -θ, continuous_neg⟩
  realizes := fun θ => W.realizes (-θ)
  homotopic := W.homotopic.comp (ContinuousMap.Homotopic.refl _)

theorem comp_neg_comp_neg (w : freeLoop X) :
    (w.comp ⟨fun θ => -θ, continuous_neg⟩).comp
        (⟨fun θ => -θ, continuous_neg⟩ : C(loopCircle, loopCircle)) = w :=
  ContinuousMap.ext fun θ => by
    change w (- -θ) = w θ
    rw [neg_neg]

theorem exists_of_twoArcMatch_of_endpoints [T2Space M] (hρ : IsEmbedding ρ)
    (e : loopCircle ≃ₜ frontier G.domain) {a b : X} {P : Path a b} {Q : Path b a}
    (hP : Function.Injective ⇑P) (hQ : Function.Injective ⇑Q) {x y : M}
    {α : Path x y} {ω : Path y x}
    (hparam : ∀ θ, G (e θ) = pathToCircle (α.trans ω) θ)
    (hα : Set.range ⇑α = ρ '' Set.range ⇑P) (hω : Set.range ⇑ω = ρ '' Set.range ⇑Q)
    (hend : (x = ρ a ∧ y = ρ b) ∨ (x = ρ b ∧ y = ρ a)) :
    Nonempty (BoundaryWordWitness G ρ (pathToCircle (P.trans Q))) := by
  rcases hend with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · subst hx
    subst hy
    exact exists_of_twoArcMatch hρ e hP hQ hparam hα hω
  · subst hx
    subst hy
    have hPsymm : Function.Injective ⇑P.symm := by
      intro s t hst
      have h : P (unitInterval.symm s) = P (unitInterval.symm t) := hst
      exact unitInterval.symm_bijective.injective (hP h)
    have hQsymm : Function.Injective ⇑Q.symm := by
      intro s t hst
      have h : Q (unitInterval.symm s) = Q (unitInterval.symm t) := hst
      exact unitInterval.symm_bijective.injective (hQ h)
    obtain ⟨W⟩ := exists_of_twoArcMatch hρ e hPsymm hQsymm hparam
      (by rwa [Path.symm_range]) (by rwa [Path.symm_range])
    have hword : pathToCircle (P.symm.trans Q.symm) =
        (pathToCircle (Q.trans P)).comp ⟨fun θ => -θ, continuous_neg⟩ := by
      rw [← Path.trans_symm Q P, pathToCircle_symm]
    rw [hword] at W
    have hback := W.ofReversedWord
    rw [comp_neg_comp_neg] at hback
    exact ⟨hback.ofHomotopicWord (pathToCircle_trans_homotopic_comm Q P)⟩

theorem exists_of_twoArcMatch_reversing_of_endpoints [T2Space M] (hρ : IsEmbedding ρ)
    (e : loopCircle ≃ₜ frontier G.domain) {a b : X} {σ υ : Path a b}
    (hσ : Function.Injective ⇑σ) (hυ : Function.Injective ⇑υ) {x y : M}
    {α : Path x y} {ω : Path y x}
    (hparam : ∀ θ, G (e θ) = pathToCircle (α.trans ω) θ)
    (hα : Set.range ⇑α = ρ '' Set.range ⇑σ) (hω : Set.range ⇑ω = ρ '' Set.range ⇑υ)
    (hend : (x = ρ a ∧ y = ρ b) ∨ (x = ρ b ∧ y = ρ a)) :
    Nonempty (BoundaryWordWitness G ρ (pathToCircle (σ.trans υ.symm))) := by
  refine exists_of_twoArcMatch_of_endpoints hρ e hσ ?_ hparam hα ?_ hend
  · intro s t hst
    have h : υ (unitInterval.symm s) = υ (unitInterval.symm t) := hst
    exact unitInterval.symm_bijective.injective (hυ h)
  · rwa [Path.symm_range]

end Reverse

end BoundaryWordWitness

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem exists_boundaryCandidates_of_cut [T2Space M] (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {A C : Set (EuclideanSpace ℝ (Fin 2))}
    {p q r s : EuclideanSpace ℝ (Fin 2)}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {D₁ D₂ D₃ : SingularTwoCell M}
    (hcut : hD.IsBoundaryBranchCut c A C p q r s g D₁ D₂ D₃) :
    ∃ (A₂ A₄ : Set (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2))
        (p' q' u' v' : frontier D.domain) (σ₀ : Path p' q') (τ₀ : Path q' u')
        (υ₀ : Path u' v') (φ₀ : Path v' p') (ev : loopCircle ≃ₜ frontier D.domain)
        (Gd G : SingularTwoCell M) (xd yd : M) (αd : Path xd yd) (ωd : Path yd xd)
        (ed : loopCircle ≃ₜ frontier Gd.domain) (xc yc : M) (αc : Path xc yc)
        (ωc : Path yc xc) (ec : loopCircle ≃ₜ frontier G.domain),
      hD.IsBoundarySurgeryCell c Gd ∧ hD.IsCrossRegluedCell c G ∧
      (p' : EuclideanSpace ℝ (Fin 2)) = p ∧ (q' : EuclideanSpace ℝ (Fin 2)) = q ∧
      (u' : EuclideanSpace ℝ (Fin 2)) = u ∧ (v' : EuclideanSpace ℝ (Fin 2)) = v ∧
      Set.range (fun t => ((σ₀ t : frontier D.domain) : EuclideanSpace ℝ (Fin 2))) =
        D₁.domain ∩ frontier D.domain ∧
      Set.range (fun t => ((τ₀ t : frontier D.domain) : EuclideanSpace ℝ (Fin 2))) = A₂ ∧
      Set.range (fun t => ((υ₀ t : frontier D.domain) : EuclideanSpace ℝ (Fin 2))) =
        D₃.domain ∩ frontier D.domain ∧
      Set.range (fun t => ((φ₀ t : frontier D.domain) : EuclideanSpace ℝ (Fin 2))) = A₄ ∧
      frontier D.domain = (D₁.domain ∩ frontier D.domain) ∪
        (A₂ ∪ ((D₃.domain ∩ frontier D.domain) ∪ A₄)) ∧
      (∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ) ∧
      Function.Injective ⇑σ₀ ∧ Function.Injective ⇑τ₀ ∧
      Function.Injective ⇑υ₀ ∧ Function.Injective ⇑φ₀ ∧
      ((D u = D p ∧ D v = D q) ∨ (D u = D q ∧ D v = D p)) ∧
      Set.range ⇑αd = ⇑D '' (D₁.domain ∩ frontier D.domain) ∧
      Set.range ⇑ωd = ⇑D '' (D₃.domain ∩ frontier D.domain) ∧
      (∀ θ, Gd (ed θ) = pathToCircle (αd.trans ωd) θ) ∧
      ((xd = D p ∧ yd = D q) ∨ (xd = D q ∧ yd = D p)) ∧
      Set.range ⇑αc = ⇑D '' (A₂ ∪ ((D₁.domain ∩ frontier D.domain) ∪ A₄)) ∧
      Set.range ⇑ωc = ⇑D '' (D₃.domain ∩ frontier D.domain) ∧
      (∀ θ, G (ec θ) = pathToCircle (αc.trans ωc) θ) ∧
      ((xc = D p ∧ yc = D q) ∨ (xc = D q ∧ yc = D p)) := by
  obtain ⟨A₂, A₄, u, v, p', q', u', v', σ₀, τ₀, υ₀, φ₀, ev,
    ⟨-, -, -, -, -, -, hp', hq', hu', hv', hr₁, hr₂, hr₃, hr₄, hJ, hev, hpair⟩,
    hσinj, hτinj, hυinj, hφinj, -, -, -, -, hkey⟩ :=
    hD.exists_boundary_four_arc_word_of_cut hcut
  obtain ⟨Gd, pullback, ⟨hA, hC, hAC, hcover, hU, hV, hUV, hg, hpA, hqA, hrC, hsC,
    hcompat, horientation, hmaps, hinj, hfactor, hmissC, hGdimage, hrange,
    himageBoundary, hrangeB, hinterB, hlocal, hfiber, hdouble, hremove,
    htriangulated, hnormal, xd', yd', αd', ωd', ed', hαd', hωd', hparamd',
    R₀, T₀, a₀, b₀, ρ₀, κ₀, hfrontGd, hGdR, hGdT, hρ₀inj, hκ₀inj, hρ₀range, hκ₀range,
    he₀, hclosed₁, hclosed₂, hclosed₃, hdomains, hinter₁₂, hinter₂₃, hkept, hband⟩,
    xd, yd, αd, ωd, ed, hαd, hωd, hparamd, hendd⟩ :=
    hD.exists_boundary_surgery_cell_of_cut hcut
  obtain ⟨P, Q, P', Q', A', R, T, a, b, f₁, f₂, h, f₃, H, G, hcbody,
    xc, yc, αc, ωc, ec, hαc, hωc, hparamc, hendc⟩ :=
    hD.exists_cross_reglued_cell_of_cut hcut
  refine ⟨A₂, A₄, u, v, p', q', u', v', σ₀, τ₀, υ₀, φ₀, ev, Gd, G,
    xd, yd, αd, ωd, ed, xc, yc, αc, ωc, ec, ?_, ?_, hp', hq', hu', hv',
    hr₁, hr₂, hr₃, hr₄, hJ, hev, hσinj, hτinj, hυinj, hφinj, hpair,
    hαd, hωd, hparamd, hendd, ?_, hωc, hparamc, hendc⟩
  · exact ⟨A, C, D₁.domain ∩ frontier D.domain, D₃.domain ∩ frontier D.domain,
      p, q, r, s, g, pullback, hA, hC, hAC, hcover, hU, hV, hUV, hg, hpA, hqA, hrC, hsC,
      hcompat, horientation, hmaps, hinj, hfactor, hmissC, hGdimage, hrange,
      himageBoundary, hrangeB, hinterB, hlocal, hfiber, hdouble, hremove,
      htriangulated, hnormal, xd', yd', αd', ωd', ed', hαd', hωd', hparamd',
      R₀, T₀, a₀, b₀, ρ₀, κ₀, hfrontGd, hGdR, hGdT, hρ₀inj, hκ₀inj, hρ₀range, hκ₀range,
      he₀, D₁.domain, D₂.domain, D₃.domain, hclosed₁, hclosed₂, hclosed₃, hdomains,
      hinter₁₂, hinter₂₃, hkept, hband⟩
  · exact ⟨A, C, D₁.domain, D₂.domain, D₃.domain, P, Q, P', Q', A', R, T,
      p, q, r, s, a, b, g, f₁, f₂, h, f₃, H, hcbody⟩
  · rw [hαc, hkey]

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCandidatesOfCut.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseOfCut.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

namespace BoundaryWordWitness

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : Type v} [TopologicalSpace X] {G : SingularTwoCell M} {ρ : X → M}

theorem exists_param_of_twoArcMatch [T2Space M] (hρ : IsEmbedding ρ)
    (e : loopCircle ≃ₜ frontier G.domain) {a b : X} {P : Path a b} {Q : Path b a}
    (hP : Function.Injective ⇑P) (hQ : Function.Injective ⇑Q)
    {α : Path (ρ a) (ρ b)} {ω : Path (ρ b) (ρ a)}
    (hparam : ∀ θ, G (e θ) = pathToCircle (α.trans ω) θ)
    (hα : Set.range ⇑α = ρ '' Set.range ⇑P)
    (hω : Set.range ⇑ω = ρ '' Set.range ⇑Q) :
    ∃ W : BoundaryWordWitness G ρ (pathToCircle (P.trans Q)), W.param = e := by
  have : T2Space X := hρ.t2Space
  have hαmem : ∀ t, α t ∈ Set.range ρ := by
    intro t
    have ht : α t ∈ Set.range ⇑α := Set.mem_range_self t
    rw [hα] at ht
    obtain ⟨y, -, hy⟩ := ht
    exact ⟨y, hy⟩
  have hωmem : ∀ t, ω t ∈ Set.range ρ := by
    intro t
    have ht : ω t ∈ Set.range ⇑ω := Set.mem_range_self t
    rw [hω] at ht
    obtain ⟨y, -, hy⟩ := ht
    exact ⟨y, hy⟩
  have hPhom : (liftPath hρ α hαmem).Homotopic P :=
    Path.Homotopic.of_injective_of_range_eq hP (range_liftPath hρ α hαmem hα)
  have hQhom : (liftPath hρ ω hωmem).Homotopic Q :=
    Path.Homotopic.of_injective_of_range_eq hQ (range_liftPath hρ ω hωmem hω)
  refine ⟨{ param := e
            loop := pathToCircle ((liftPath hρ α hαmem).trans (liftPath hρ ω hωmem))
            realizes := fun θ => ?_
            homotopic := pathToCircle_homotopic (hPhom.hcomp hQhom) }, rfl⟩
  rw [hparam θ]
  exact (pathToCircle_eq_of_forall ((liftPath hρ α hαmem).trans (liftPath hρ ω hωmem))
    (α.trans ω) (trans_apply_eq_map (fun t => (liftPath_apply hρ α hαmem t).symm)
      (fun t => (liftPath_apply hρ ω hωmem t).symm)) θ).symm

theorem exists_param_of_twoArcMatch_of_endpoints [T2Space M] (hρ : IsEmbedding ρ)
    (e : loopCircle ≃ₜ frontier G.domain) {a b : X} {P : Path a b} {Q : Path b a}
    (hP : Function.Injective ⇑P) (hQ : Function.Injective ⇑Q) {x y : M}
    {α : Path x y} {ω : Path y x}
    (hparam : ∀ θ, G (e θ) = pathToCircle (α.trans ω) θ)
    (hα : Set.range ⇑α = ρ '' Set.range ⇑P)
    (hω : Set.range ⇑ω = ρ '' Set.range ⇑Q)
    (hend : (x = ρ a ∧ y = ρ b) ∨ (x = ρ b ∧ y = ρ a)) :
    ∃ W : BoundaryWordWitness G ρ (pathToCircle (P.trans Q)),
      W.param = e ∨ W.param = (Homeomorph.neg loopCircle).trans e := by
  rcases hend with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · subst hx
    subst hy
    obtain ⟨W, hW⟩ := exists_param_of_twoArcMatch hρ e hP hQ hparam hα hω
    exact ⟨W, Or.inl hW⟩
  · subst hx
    subst hy
    have hPsymm : Function.Injective ⇑P.symm := by
      intro s t hst
      have h : P (unitInterval.symm s) = P (unitInterval.symm t) := hst
      exact unitInterval.symm_bijective.injective (hP h)
    have hQsymm : Function.Injective ⇑Q.symm := by
      intro s t hst
      have h : Q (unitInterval.symm s) = Q (unitInterval.symm t) := hst
      exact unitInterval.symm_bijective.injective (hQ h)
    obtain ⟨W, hW⟩ := exists_param_of_twoArcMatch hρ e hPsymm hQsymm hparam
      (by rwa [Path.symm_range]) (by rwa [Path.symm_range])
    have hword : pathToCircle (P.symm.trans Q.symm) =
        (pathToCircle (Q.trans P)).comp ⟨fun θ => -θ, continuous_neg⟩ := by
      rw [← Path.trans_symm Q P, pathToCircle_symm]
    have hfirst : (pathToCircle (P.symm.trans Q.symm)).Homotopic
        ((pathToCircle (Q.trans P)).comp ⟨fun θ => -θ, continuous_neg⟩) :=
      hword ▸ ContinuousMap.Homotopic.refl _
    have hsecond : (((pathToCircle (Q.trans P)).comp
        (⟨fun θ => -θ, continuous_neg⟩ : C(loopCircle, loopCircle))).comp
        (⟨fun θ => -θ, continuous_neg⟩ : C(loopCircle, loopCircle))).Homotopic
        (pathToCircle (P.trans Q)) := by
      rw [comp_neg_comp_neg]
      exact pathToCircle_trans_homotopic_comm Q P
    refine ⟨((W.ofHomotopicWord hfirst).ofReversedWord).ofHomotopicWord hsecond, Or.inr ?_⟩
    exact congrArg (fun p : loopCircle ≃ₜ frontier G.domain =>
      (Homeomorph.neg loopCircle).trans p) hW

end BoundaryWordWitness

section Cover

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem boundaryCover_of_neg {G : SingularTwoCell M} {K : Set M}
    {co : EuclideanSpace ℝ (Fin 2) → Bool × ((ℝ × ℝ) × ℝ)} {S : Set (ℝ × ℝ)}
    {e e' : loopCircle ≃ₜ frontier G.domain} (he : ∀ θ, e' θ = e (-θ))
    {Ω₁ Ω₂ : Set loopCircle} (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂)
    (hcover : Ω₁ ∪ Ω₂ = univ)
    (hcocont : ContinuousOn (fun θ => co ↑(e θ)) Ω₁)
    (hΩ₁tube : ∀ θ ∈ Ω₁, ⇑G ↑(e θ) ∈ K)
    (hΩ₁max : ∀ θ, ⇑G ↑(e θ) ∈ K → θ ∈ Ω₁)
    (hlateral : ∀ θ ∈ Ω₁ ∩ Ω₂, (co ↑(e θ)).2.1 ∈ S) :
    IsClosed ((fun t : loopCircle => -t) ⁻¹' Ω₁) ∧
      IsClosed ((fun t : loopCircle => -t) ⁻¹' Ω₂) ∧
      (fun t : loopCircle => -t) ⁻¹' Ω₁ ∪ (fun t : loopCircle => -t) ⁻¹' Ω₂ = univ ∧
      ContinuousOn (fun θ => co ↑(e' θ)) ((fun t : loopCircle => -t) ⁻¹' Ω₁) ∧
      (∀ θ ∈ (fun t : loopCircle => -t) ⁻¹' Ω₁, ⇑G ↑(e' θ) ∈ K) ∧
      (∀ θ, ⇑G ↑(e' θ) ∈ K → θ ∈ (fun t : loopCircle => -t) ⁻¹' Ω₁) ∧
      (∀ θ ∈ (fun t : loopCircle => -t) ⁻¹' Ω₁ ∩ (fun t : loopCircle => -t) ⁻¹' Ω₂,
        (co ↑(e' θ)).2.1 ∈ S) := by
  refine ⟨hΩ₁.preimage continuous_neg, hΩ₂.preimage continuous_neg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Set.preimage_union, hcover, Set.preimage_univ]
  · have hfun : (fun θ => co ↑(e' θ)) =
        (fun θ => co ↑(e θ)) ∘ (fun t : loopCircle => -t) :=
      funext fun θ => congrArg (fun z : frontier G.domain => co ↑z) (he θ)
    rw [hfun]
    exact hcocont.comp continuous_neg.continuousOn (Set.mapsTo_preimage _ _)
  · intro θ hθ
    rw [he θ]
    exact hΩ₁tube (-θ) hθ
  · intro θ hθ
    rw [he θ] at hθ
    exact hΩ₁max (-θ) hθ
  · intro θ hθ
    rw [he θ]
    exact hlateral (-θ) ⟨hθ.1, hθ.2⟩

end Cover

private theorem connected_image_in_left {Y : Type*} [TopologicalSpace Y]
    {S U V : Set Y} (hS : IsPreconnected S) (hU : IsClosed U) (hV : IsClosed V)
    (hcover : S ⊆ U ∪ V) (hd : Disjoint U V) (hSU : (S ∩ U).Nonempty) : S ⊆ U := by
  intro y hy
  by_contra hyU
  have hyV : y ∈ V := (hcover hy).resolve_left hyU
  obtain ⟨z, hzS, hzU, hzV⟩ := isPreconnected_closed_iff.mp hS U V hU hV hcover
    hSU ⟨y, hy, hyV⟩
  exact Set.disjoint_left.mp hd hzU hzV

private theorem homotopic_three_subpaths {Y : Type*} [TopologicalSpace Y]
    {a b c d : Y} (γ : Path a b) (t₁ t₂ : unitInterval)
    (hc : γ t₁ = c) (hd : γ t₂ = d) :
    γ.Homotopic (((γ.subpath 0 t₁).cast γ.source.symm hc.symm).trans
      (((γ.subpath t₁ t₂).cast hc.symm hd.symm).trans
        ((γ.subpath t₂ 1).cast hd.symm γ.target.symm))) := by
  have h₂ : ((γ.subpath t₁ t₂).trans (γ.subpath t₂ 1)).Homotopic
      (γ.subpath t₁ 1) := ⟨Path.Homotopy.subpathTransSubpath γ t₁ t₂ 1⟩
  have h₁ : ((γ.subpath 0 t₁).trans (γ.subpath t₁ 1)).Homotopic
      (γ.subpath 0 1) := ⟨Path.Homotopy.subpathTransSubpath γ 0 t₁ 1⟩
  have h := ((Path.Homotopic.refl (γ.subpath 0 t₁)).hcomp h₂).trans h₁
  have h' := h.pathCast γ.source.symm γ.target.symm
  rw [Path.subpath_zero_one] at h'
  exact h'.symm

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem exists_boundary_case_data_of_cut [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {A C : Set (EuclideanSpace ℝ (Fin 2))} {p q r s : EuclideanSpace ℝ (Fin 2)}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {D₁ D₂ D₃ : SingularTwoCell M}
    (hcut : hD.IsBoundaryBranchCut c A C p q r s g D₁ D₂ D₃) :
    (∃ (A₂ A₄ : Set (EuclideanSpace ℝ (Fin 2)))
        (u v : EuclideanSpace ℝ (Fin 2))
        (p' q' u' v' : frontier D.domain)
        (σ₀ : Path p' q') (τ₀ : Path q' u')
        (υ₀ : Path u' v') (φ₀ : Path v' p')
        (ev : loopCircle ≃ₜ frontier D.domain),
      Function.Injective σ₀ ∧ Function.Injective τ₀ ∧
      Function.Injective υ₀ ∧ Function.Injective φ₀ ∧
      Set.range (fun t => ((σ₀ t : frontier D.domain) :
        EuclideanSpace ℝ (Fin 2))) = D₁.domain ∩ frontier D.domain ∧
      Set.range (fun t => ((τ₀ t : frontier D.domain) :
        EuclideanSpace ℝ (Fin 2))) = A₂ ∧
      Set.range (fun t => ((υ₀ t : frontier D.domain) :
        EuclideanSpace ℝ (Fin 2))) = D₃.domain ∩ frontier D.domain ∧
      Set.range (fun t => ((φ₀ t : frontier D.domain) :
        EuclideanSpace ℝ (Fin 2))) = A₄ ∧
      (∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ) ∧
      ((u = r ∧ v = s) ∨ (u = s ∧ v = r))) ∧
    (∃ (A₂ A₄ : Set (EuclideanSpace ℝ (Fin 2)))
        (H G : SingularTwoCell M)
        (P Q P' Q' R T : Set (EuclideanSpace ℝ (Fin 2)))
        (f₁ f₂ h f₃ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (a b : EuclideanSpace ℝ (Fin 2))
        (ρ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₁ t₂ : ℝ)
        (x y : M) (σ : Path x y) (ω : Path y x)
        (e : loopCircle ≃ₜ frontier G.domain)
        (a' b' : frontier G.domain) (ρG : Path a' b') (κG : Path b' a'),
      IsPLBall 2 P ∧ IsPLBall 2 Q ∧ H.domain = P ∪ Q ∧
      IsPLHomeomorphOn f₁ P D₁.domain ∧ IsPLHomeomorphOn f₂ Q D₂.domain ∧
      IsPLBall 2 P' ∧ IsPLBall 2 Q' ∧ G.domain = P' ∪ Q' ∧
      IsPLHomeomorphOn h P' H.domain ∧ IsPLHomeomorphOn f₃ Q' D₃.domain ∧
      EqOn G (H.toFun ∘ h) P' ∧ EqOn G (D.toFun ∘ f₃) Q' ∧
      Schoenflies.IsCutPair (frontier P') a b (P' ∩ Q') R ∧
      Schoenflies.IsCutPair (frontier Q') a b (P' ∩ Q') T ∧
      IsPLBall 1 R ∧ IsPLBall 1 T ∧ frontier G.domain = R ∪ T ∧
      ContinuousOn ρ (Set.Icc 0 1) ∧ Set.InjOn ρ (Set.Icc 0 1) ∧
      ρ '' Set.Icc 0 1 = R ∧
      ((ρ 0 = a ∧ ρ 1 = b) ∨ (ρ 0 = b ∧ ρ 1 = a)) ∧
      t₁ ∈ Set.Icc 0 1 ∧ t₂ ∈ Set.Icc 0 1 ∧ t₁ < t₂ ∧
      (∀ t ∈ Set.Icc 0 t₁, G (ρ t) = D (f₂ (h (ρ t)))) ∧
      (∀ t ∈ Set.Icc t₁ t₂, G (ρ t) = D (f₁ (h (ρ t)))) ∧
      (∀ t ∈ Set.Icc t₂ 1, G (ρ t) = D (f₂ (h (ρ t)))) ∧
      (∀ z ∈ T, G z = D (f₃ z)) ∧
      (∀ t ∈ Set.Icc 0 t₁,
        f₂ (h (ρ t)) ∈ D₂.domain ∩ frontier D.domain) ∧
      (∀ t ∈ Set.Icc t₁ t₂,
        f₁ (h (ρ t)) ∈ D₁.domain ∩ frontier D.domain) ∧
      (∀ t ∈ Set.Icc t₂ 1,
        f₂ (h (ρ t)) ∈ D₂.domain ∩ frontier D.domain) ∧
      (∀ t ∈ Set.Icc 0 t₁,
        f₂ (h (ρ t)) ∈ A₂ ∪ A₄) ∧
      (∀ t ∈ Set.Icc t₂ 1,
        f₂ (h (ρ t)) ∈ A₂ ∪ A₄) ∧
      f₂ (h (ρ t₁)) = g (f₁ (h (ρ t₁))) ∧
      f₂ (h (ρ t₂)) = g (f₁ (h (ρ t₂))) ∧
      Set.range σ = G '' R ∧ Set.range ω = G '' T ∧
      (∀ θ, G (e θ) = pathToCircle (σ.trans ω) θ) ∧
      Function.Injective ρG ∧ Function.Injective κG ∧
      Set.range (fun t => ((ρG t : frontier G.domain) :
        EuclideanSpace ℝ (Fin 2))) = R ∧
      Set.range (fun t => ((κG t : frontier G.domain) :
        EuclideanSpace ℝ (Fin 2))) = T ∧
      (∀ θ, e θ = pathToCircle (ρG.trans κG) θ)) ∧
    (∃ (Gd : SingularTwoCell M) (xd yd : M)
        (αd : Path xd yd) (ωd : Path yd xd)
        (ed : loopCircle ≃ₜ frontier Gd.domain),
      Set.range αd = D '' (D₁.domain ∩ frontier D.domain) ∧
      Set.range ωd = D '' (D₃.domain ∩ frontier D.domain) ∧
      (∀ θ, Gd (ed θ) = pathToCircle (αd.trans ωd) θ) ∧
      ((xd = D p ∧ yd = D q) ∨ (xd = D q ∧ yd = D p))) := by
  have hcutCopy := hcut
  obtain ⟨-, -, -, -, -, -, -, -, hdomainsCut, hinter₁₂Cut, -, -, -, -, -, -, -, -, -, -, -,
    hcut₁Cut, -⟩ := hcut
  obtain ⟨A₂, A₄, u, v, p', q', u', v', σ₀, τ₀, υ₀, φ₀, ev,
    ⟨-, -, -, -, -, -, hp', hq', hu', hv', hrσ, hrτ, hrυ, hrφ, -, hev, -⟩,
    hσinj, hτinj, hυinj, hφinj, hueq, -, -, -, hkey⟩ :=
    hD.exists_boundary_four_arc_word_of_cut hcutCopy
  obtain ⟨H, G, P, Q, P', Q', R, T, f₁, f₂, h, f₃, a, b, ρ, t₁, t₂,
    hP, hQ, hHdomain, hf₁, hf₂, hH₁, hH₂, hP', hQ', hGdomain, hh, hf₃,
    hGH, hG₃, hcutP', hcutQ', hR', hT', hfrontG, hha, hhb, hf₃a, hf₃b,
    hρc, hρi, hρimage, hρends, ht₁, ht₂, htlt, hρleft, hρmid, hρright, hT,
    hsourceLeft, hsourceMid, hsourceRight, hseam₁, hseam₂,
    x, y, σ, ω, e, hσrange, hωrange, hboundaryParam,
    a', b', ρG, κG, hρGinj, hκGinj, hρGrange, hκGrange, heparam⟩ :=
    exists_cross_reglued_source_segments_of_cut_with_source_data hD hcutCopy
  obtain ⟨Gd, pullback, ⟨hA, hC, hAC, hcover, hU, hV, hUV, hg, hpA, hqA, hrC, hsC,
    hcompat, horientation, hmaps, hinj, hfactor, hmissC, hGdimage, hrange,
    himageBoundary, hrangeB, hinterB, hlocal, hfiber, hdouble, hremove,
    htriangulated, hnormal, xd', yd', αd', ωd', ed', hαd', hωd', hparamd',
    R₀, T₀, a₀, b₀, ρ₀, κ₀, hfrontGd, hGdR, hGdT, hρ₀inj, hκ₀inj, hρ₀range, hκ₀range,
    he₀, hclosed₁, hclosed₂, hclosed₃, hdomains, hinter₁₂, hinter₂₃, hkept, hband⟩,
    xd, yd, αd, ωd, ed, hαd, hωd, hparamd, hendd⟩ :=
    hD.exists_boundary_surgery_cell_of_cut hcutCopy
  have houter : ∀ z ∈ D₂.domain ∩ frontier D.domain, z ∈ A₂ ∪ A₄ := by
    intro z hz
    have hz' : z ∈ A₂ ∪ ((D₁.domain ∩ frontier D.domain) ∪ A₄) := by
      rw [← hkey]
      exact ⟨Or.inr hz.1, hz.2⟩
    rcases hz' with hzA₂ | hzD₁ | hzA₄
    · exact Or.inl hzA₂
    · have hzA : z ∈ A := by
        rw [← hinter₁₂Cut]
        exact ⟨hzD₁.1, hz.1⟩
      have hzpq := hcut₁Cut.inter_eq.subset ⟨hzA, hzD₁⟩
      rcases hzpq with rfl | rfl
      · exact Or.inr (by
          rw [← hrφ]
          refine ⟨1, ?_⟩
          simp [hp', φ₀.target])
      · exact Or.inl (by
          rw [← hrτ]
          refine ⟨0, ?_⟩
          simp [hq', τ₀.source])
    · exact Or.inr hzA₄
  exact ⟨
    ⟨A₂, A₄, u, v, p', q', u', v', σ₀, τ₀, υ₀, φ₀, ev,
      hσinj, hτinj, hυinj, hφinj, hrσ, hrτ, hrυ, hrφ, hev, hueq⟩,
    ⟨A₂, A₄, H, G, P, Q, P', Q', R, T, f₁, f₂, h, f₃, a, b, ρ, t₁, t₂,
      x, y, σ, ω, e, a', b', ρG, κG,
      hP, hQ, hHdomain, hf₁, hf₂, hP', hQ', hGdomain, hh, hf₃,
      hGH, hG₃, hcutP', hcutQ', hR', hT', hfrontG,
      hρc, hρi, hρimage, hρends, ht₁, ht₂, htlt, hρleft, hρmid, hρright, hT,
      hsourceLeft, hsourceMid, hsourceRight,
      (fun t ht => houter _ (hsourceLeft t ht)),
      (fun t ht => houter _ (hsourceRight t ht)),
      hseam₁, hseam₂,
      hσrange, hωrange, hboundaryParam,
      hρGinj, hκGinj, hρGrange, hκGrange, heparam⟩,
    ⟨Gd, xd, yd, αd, ωd, ed, hαd, hωd, hparamd, hendd⟩⟩

theorem exists_boundaryWordWitness_direct_of_cut [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {A C : Set (EuclideanSpace ℝ (Fin 2))} {p q r s : EuclideanSpace ℝ (Fin 2)}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {D₁ D₂ D₃ : SingularTwoCell M}
    (hcut : hD.IsBoundaryBranchCut c A C p q r s g D₁ D₂ D₃)
    {X : Type v} [TopologicalSpace X] {ρ : X → M}
    (f : frontier D.domain → X) (hf : Continuous f)
    (hfρ : ∀ z : frontier D.domain, ρ (f z) = D z)
    {p' q' u' v' : frontier D.domain}
    (σ₀ : Path p' q') (υ₀ : Path u' v')
    (hp' : (p' : EuclideanSpace ℝ (Fin 2)) = p)
    (hq' : (q' : EuclideanSpace ℝ (Fin 2)) = q)
    (hu' : (u' : EuclideanSpace ℝ (Fin 2)) = g q)
    (hv' : (v' : EuclideanSpace ℝ (Fin 2)) = g p)
    (hσ₀ : Function.Injective σ₀) (hυ₀ : Function.Injective υ₀)
    (hrσ : Set.range (fun t => ((σ₀ t : frontier D.domain) :
      EuclideanSpace ℝ (Fin 2))) = D₁.domain ∩ frontier D.domain)
    (hrυ : Set.range (fun t => ((υ₀ t : frontier D.domain) :
      EuclideanSpace ℝ (Fin 2))) = D₃.domain ∩ frontier D.domain)
    {a b : X} {σ : Path a b} {υ : Path b a}
    (hσ : ∀ t, σ t = f (σ₀ t)) (hυ : ∀ t, υ t = f (υ₀ t)) :
    ∃ Gd : SingularTwoCell M, hD.IsBoundarySurgeryCell c Gd ∧
      Nonempty (BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ))) := by
  obtain ⟨Gd, pullback, hbody, x, y, α, ω, e, -, -, hparam, -,
    a₁, b₁, ρ₁, κ₁, p₁, q₁, u₁, v₁, σ₁, υ₁,
    hp₁, hq₁, hu₁, hv₁, hrσ₁, hrυ₁, -, -, hα, hω, -, -, -⟩ :=
    hD.exists_boundary_surgery_cell_of_cut_with_source_paths hcut
  have hGd : hD.IsBoundarySurgeryCell c Gd := by
    obtain ⟨hA, hC, hAC, hcover, hU, hV, hUV, hg, hpA, hqA, hrC, hsC,
      hcompat, horientation, hmaps, hinj, hfactor, hmissC, hGdimage, hrange,
      himageBoundary, hrangeB, hinterB, hlocal, hfiber, hdouble, hremove,
      htriangulated, hnormal, xd', yd', αd', ωd', ed', hαd', hωd', hparamd',
      R₀, T₀, a₀, b₀, ρ₀, κ₀, hfrontGd, hGdR, hGdT, hρ₀inj, hκ₀inj,
      hρ₀range, hκ₀range, he₀, hclosed₁, hclosed₂, hclosed₃,
      hdomains, hinter₁₂, hinter₂₃, hkept, hband⟩ := hbody
    exact ⟨A, C, D₁.domain ∩ frontier D.domain, D₃.domain ∩ frontier D.domain,
      p, q, r, s, g, pullback, hA, hC, hAC, hcover, hU, hV, hUV, hg,
      hpA, hqA, hrC, hsC, hcompat, horientation, hmaps, hinj, hfactor, hmissC,
      hGdimage, hrange, himageBoundary, hrangeB, hinterB, hlocal, hfiber,
      hdouble, hremove, htriangulated, hnormal, xd', yd', αd', ωd', ed',
      hαd', hωd', hparamd', R₀, T₀, a₀, b₀, ρ₀, κ₀, hfrontGd, hGdR, hGdT,
      hρ₀inj, hκ₀inj, hρ₀range, hκ₀range, he₀, D₁.domain, D₂.domain, D₃.domain,
      hclosed₁, hclosed₂, hclosed₃, hdomains, hinter₁₂, hinter₂₃, hkept, hband⟩
  have hpp : p₁ = p' := Subtype.ext (hp₁.trans hp'.symm)
  have hqq : q₁ = q' := Subtype.ext (hq₁.trans hq'.symm)
  have huu : u₁ = u' := Subtype.ext (hu₁.trans hu'.symm)
  have hvv : v₁ = v' := Subtype.ext (hv₁.trans hv'.symm)
  subst p₁ q₁ u₁ v₁
  have ha : a = f p' := by simpa using hσ 0
  have hb : b = f q' := by simpa using hσ 1
  have hu : b = f u' := by simpa using hυ 0
  have hv : a = f v' := by simpa using hυ 1
  have hx : x = ρ a := by
    have hx' : x = D p' := by simpa using hα 0
    exact hx'.trans ((hfρ p').symm.trans (congrArg ρ ha.symm))
  have hy : y = ρ b := by
    have hy' : y = D q' := by simpa using hα 1
    exact hy'.trans ((hfρ q').symm.trans (congrArg ρ hb.symm))
  subst x y
  have hσ₁ : Set.range σ₁ ⊆ Set.range σ₀ := by
    rintro z ⟨t, rfl⟩
    have hz : (σ₁ t : EuclideanSpace ℝ (Fin 2)) ∈
        Set.range (fun t => ((σ₀ t : frontier D.domain) : EuclideanSpace ℝ (Fin 2))) := by
      rw [hrσ, ← hrσ₁]
      exact ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hz
    exact ⟨s, Subtype.ext hs⟩
  have hυ₁ : Set.range υ₁ ⊆ Set.range υ₀ := by
    rintro z ⟨t, rfl⟩
    have hz : (υ₁ t : EuclideanSpace ℝ (Fin 2)) ∈
        Set.range (fun t => ((υ₀ t : frontier D.domain) : EuclideanSpace ℝ (Fin 2))) := by
      rw [hrυ, ← hrυ₁]
      exact ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hz
    exact ⟨s, Subtype.ext hs⟩
  obtain ⟨W, -⟩ := BoundaryWordWitness.exists_of_sourceDirectMatch_preserving f hf σ₀ υ₀
    hσ₀ hυ₀ hσ₁ hυ₁ hσ hυ
    (σX := (σ₁.map hf).cast ha hb) (υX := (υ₁.map hf).cast hu hv)
    (fun _ => rfl) (fun _ => rfl) e hparam
    (fun t => (hα t).trans (hfρ (σ₁ t)).symm)
    (fun t => (hω t).trans (hfρ (υ₁ t)).symm)
  exact ⟨Gd, hGd, ⟨W⟩⟩

private theorem push_ambient_source_path
    {X : Type v} [TopologicalSpace X] {ρ : X → M} (hρ : Function.Injective ρ)
    (f : frontier D.domain → X) (hf : Continuous f)
    (hfρ : ∀ z : frontier D.domain, ρ (f z) = D z)
    {p q : frontier D.domain} (P : Path p q) (hP : Function.Injective P)
    (ξ : unitInterval → EuclideanSpace ℝ (Fin 2)) (hξ : Continuous ξ)
    (hξ0 : ξ 0 = p) (hξ1 : ξ 1 = q)
    (hr : Set.range ξ ⊆ Set.range (fun t => (P t : EuclideanSpace ℝ (Fin 2))))
    {a b : X} {P' Q : Path a b} (hP' : ∀ t, P' t = f (P t))
    (hQ : ∀ t, ρ (Q t) = D (ξ t)) : Q.Homotopic P' := by
  have hmem (t : unitInterval) : ξ t ∈ frontier D.domain := by
    obtain ⟨s, hs⟩ := hr ⟨t, rfl⟩
    exact hs ▸ (P s).property
  let ξ₀ : Path p q := {
    toFun := fun t => ⟨ξ t, hmem t⟩
    continuous_toFun := hξ.subtype_mk hmem
    source' := Subtype.ext hξ0
    target' := Subtype.ext hξ1 }
  apply BoundaryWordWitness.push_source_homotopy f hf hP (P₁ := ξ₀) _ hP'
  · intro t
    exact hρ ((hQ t).trans (hfρ (ξ₀ t)).symm)
  · rintro z ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hr ⟨t, rfl⟩
    exact ⟨s, Subtype.ext hs⟩

private theorem push_ambient_source_subpath
    {X : Type v} [TopologicalSpace X] {ρ : X → M} (hρ : Function.Injective ρ)
    (f : frontier D.domain → X) (hf : Continuous f)
    (hfρ : ∀ z : frontier D.domain, ρ (f z) = D z)
    {p q : frontier D.domain} (P : Path p q) (hP : Function.Injective P)
    (ξ : ℝ → EuclideanSpace ℝ (Fin 2)) (l r : unitInterval) (hlr : l ≤ r)
    (hξ : ContinuousOn ξ (Set.Icc (l : ℝ) (r : ℝ)))
    (hξ0 : ξ l = p) (hξ1 : ξ r = q)
    (hr : ∀ t ∈ Set.Icc (l : ℝ) (r : ℝ), ξ t ∈
      Set.range (fun t => (P t : EuclideanSpace ℝ (Fin 2))))
    {a b c d : X} (β : Path a b) (P' : Path c d)
    (hc : c = β l) (hd : d = β r) (hP' : ∀ t, P' t = f (P t))
    (hβ : ∀ t : unitInterval, (t : ℝ) ∈ Set.Icc (l : ℝ) (r : ℝ) →
      ρ (β t) = D (ξ t)) : ((β.subpath l r).cast hc hd).Homotopic P' := by
  have hmem (t : unitInterval) : (Set.Icc.convexComb l r t : ℝ) ∈
      Set.Icc (l : ℝ) (r : ℝ) :=
    ⟨Set.Icc.le_convexComb hlr t, Set.Icc.convexComb_le hlr t⟩
  exact push_ambient_source_path hρ f hf hfρ P hP
    (fun t => ξ (Set.Icc.convexComb l r t))
    (hξ.comp_continuous
      (continuous_subtype_val.comp (Set.Icc.continuous_convexComb l r)) hmem)
    (by simpa only [Set.Icc.convexComb_zero] using hξ0)
    (by simpa only [Set.Icc.convexComb_one] using hξ1)
    (by rintro z ⟨t, rfl⟩; exact hr _ (hmem t)) hP'
    (fun t => hβ _ (hmem t))

private theorem range_ambient_symm {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : S} (P : Path p q) :
    Set.range (fun t => (P.symm t : EuclideanSpace ℝ (Fin 2))) =
      Set.range (fun t => (P t : EuclideanSpace ℝ (Fin 2))) := by
  change Set.range (Subtype.val ∘ ⇑P.symm) = Set.range (Subtype.val ∘ ⇑P)
  rw [Set.range_comp, Path.symm_range, Set.range_comp]

theorem exists_boundaryWordWitnesses_of_cut [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {A Cc : Set (EuclideanSpace ℝ (Fin 2))} {p q r s : EuclideanSpace ℝ (Fin 2)}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {D₁ D₂ D₃ : SingularTwoCell M}
    (hcut : hD.IsBoundaryBranchCut c A Cc p q r s g D₁ D₂ D₃)
    {X : Type v} [TopologicalSpace X]
    {ρ : X → M} (hρ : IsEmbedding ρ) (hrange : B ⊆ Set.range ρ)
    (f : frontier D.domain → X) (hf : Continuous f)
    (hfρ : ∀ z : frontier D.domain, ρ (f z) = ⇑D z) :
    ∃ (p' q' u' v' : frontier D.domain) (σ₀ : Path p' q') (τ₀ : Path q' u')
        (υ₀ : Path u' v') (φ₀ : Path v' p') (ev : loopCircle ≃ₜ frontier D.domain)
        (Gd G : SingularTwoCell M),
      hD.IsBoundarySurgeryCell c Gd ∧ hD.IsCrossRegluedCell c G ∧
      (∀ θ, ev θ = pathToCircle (σ₀.trans (τ₀.trans (υ₀.trans φ₀))) θ) ∧
      ((∃ (a b : X) (σ υ : Path a b) (τ φ : Path b a),
          (∀ t, σ t = f (σ₀ t)) ∧ (∀ t, τ t = f (τ₀ t)) ∧
          (∀ t, υ t = f (υ₀ t)) ∧ (∀ t, φ t = f (φ₀ t)) ∧
          Nonempty (BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ.symm))) ∧
          Nonempty (BoundaryWordWitness G ρ
            (pathToCircle (σ.trans (φ.trans (υ.trans τ)))))) ∨
        (∃ (a b : X) (σ : Path a b) (τ : Path b b) (υ : Path b a) (φ : Path a a),
          (∀ t, σ t = f (σ₀ t)) ∧ (∀ t, τ t = f (τ₀ t)) ∧
          (∀ t, υ t = f (υ₀ t)) ∧ (∀ t, φ t = f (φ₀ t)) ∧
          Nonempty (BoundaryWordWitness Gd ρ (pathToCircle (σ.trans υ))) ∧
          Nonempty (BoundaryWordWitness G ρ
            (pathToCircle (σ.trans (τ.symm.trans (υ.trans φ.symm))))))) := by
  classical
  have hcutCopy := hcut
  obtain ⟨A₂, A₄, u, v, p', q', u', v', σ₀, τ₀, υ₀, φ₀, ev,
    ⟨hA₀, hC₀, hAC₀, hcover₀, hArcA, hArcC, hp', hq', hu', hv',
      hrσ, hrτ, hrυ, hrφ, hfrontD, hev, hpairD⟩,
    hσinj, hτinj, hυinj, hφinj, huvrs, hm₃₄, hm₂, hm₁, hkey⟩ :=
    hD.exists_boundary_four_arc_word_of_cut hcut
  obtain ⟨P, Q, P', Q', A', R, T, a, b, f₁, f₂, h, f₃, H, G, hbody,
    x, y, α, ω, e, hαrange, hωrange, hparam, hxy,
    R₀, T₀, SH, pH, qH, hcutP, hcutQ, hcutH, hR₀SH, hSHsplit,
    hRimage, hR₀image, hSHT₀image, hTimage, hf₁pH, hf₁qH, hf₂pH, hf₂qH,
    hseam, aG, bG, πG, κG, haG, hbG, hπinj, hκinj, hπrange, hκrange, he⟩ :=
    hD.exists_cross_reglued_cell_of_cut_with_source_arcs hcut
  have hG : hD.IsCrossRegluedCell c G :=
    ⟨A, Cc, D₁.domain, D₂.domain, D₃.domain, P, Q, P', Q', A', R, T,
      p, q, r, s, a, b, g, f₁, f₂, h, f₃, H, hbody⟩
  obtain ⟨hA, hC, hAC, hcover, hg, hcompat, hpA, hqA, hrC, hsC, horientation,
    hdomains, hinter₁₂, hinter₂₃, hdisjoint₁₃, hP, hQ, hHdomain, hf₁, hf₂,
    hf₁seam, hf₂seam, hH₁, hH₂, hA'def, hA', hA'seam, hA'front, hk,
    hP', hQ', hGdomain, hh, hf₃, hhseam, hf₃seam, hGH, hG₃,
    hcutP', hcutQ', hR, hT, hfrontG, hha, hhb, hf₃a, hf₃b, hGimage,
    hbranchPersists, -⟩ := hbody
  have hRsub : R ⊆ P' := hcutP'.snd_subset.trans hP'.isPolyhedron.isClosed.frontier_subset
  have hTsub : T ⊆ Q' := hcutQ'.snd_subset.trans hQ'.isPolyhedron.isClosed.frontier_subset
  have hR₀P : R₀ ⊆ P := hcutP.snd_subset.trans hP.isPolyhedron.isClosed.frontier_subset
  have hT₀Q : T₀ ⊆ Q := hcutQ.snd_subset.trans hQ.isPolyhedron.isClosed.frontier_subset
  have hπmem (t : unitInterval) : (πG t : EuclideanSpace ℝ (Fin 2)) ∈ R := by
    rw [← hπrange]
    exact ⟨t, rfl⟩
  have hκmem (t : unitInterval) : (κG t : EuclideanSpace ℝ (Fin 2)) ∈ T := by
    rw [← hκrange]
    exact ⟨t, rfl⟩
  have hπext (t : ℝ) : (πG.extend t : EuclideanSpace ℝ (Fin 2)) ∈ R := by
    have ht : πG.extend t ∈ Set.range πG := by
      rw [← Path.extend_range]
      exact ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := ht
    rw [← hu]
    exact hπmem u
  let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => h (πG.extend t)
  have hηc : Continuous η :=
    hh.isPiecewiseAffineOn.continuousOn.comp_continuous
      (continuous_subtype_val.comp πG.continuous_extend) (fun t => hRsub (hπext t))
  have hηi : Set.InjOn η (Set.Icc 0 1) := by
    intro t ht u hu htu
    have hπeq := hh.bijOn.injOn (hRsub (hπext t)) (hRsub (hπext u)) htu
    have hπeq' : πG ⟨t, ht⟩ = πG ⟨u, hu⟩ := by
      apply Subtype.ext
      simpa only [Path.extend_apply πG ht, Path.extend_apply πG hu] using hπeq
    exact congrArg Subtype.val (hπinj hπeq')
  have hηimage : η '' Set.Icc 0 1 = SH := by
    have hπimage : (fun t : ℝ => (πG.extend t : EuclideanSpace ℝ (Fin 2))) ''
        Set.Icc 0 1 = R := by
      apply Subset.antisymm
      · rintro z ⟨t, -, rfl⟩
        exact hπext t
      · intro z hz
        obtain ⟨t, ht⟩ := hπrange.symm.subset hz
        exact ⟨t, t.property, by simpa only [Path.extend_extends'] using ht⟩
    change (h ∘ fun t => (πG.extend t : EuclideanSpace ℝ (Fin 2))) '' _ = _
    rw [Set.image_comp, hπimage, hRimage]
  have hηSH {t : ℝ} (ht : t ∈ Set.Icc 0 1) : η t ∈ SH := by
    rw [← hηimage]
    exact ⟨t, ht, rfl⟩
  have hη0 : η 0 = Function.invFunOn f₂ Q p := by
    simpa [η, haG] using hha
  have hη1 : η 1 = Function.invFunOn f₂ Q q := by
    simpa [η, hbG] using hhb
  obtain ⟨t₁, t₂, hηt₁, hηt₂, ht₁, ht₂, hne, hparts⟩ :=
    exists_three_segment_parameters_of_injective_param η hηc.continuousOn hηi hηimage
      hcutP.snd hR₀SH hSHsplit hcutQ.snd.left_mem hcutQ.snd.right_mem
  have hclosed₂ : IsClosed A₂ := by
    rw [← hrτ]
    exact (isCompact_range (continuous_subtype_val.comp τ₀.continuous)).isClosed
  have hclosed₄ : IsClosed A₄ := by
    rw [← hrφ]
    exact (isCompact_range (continuous_subtype_val.comp φ₀.continuous)).isClosed
  have huv : u ≠ v := by
    intro huv
    have huv' : u' = v' := Subtype.ext (hu'.trans (huv.trans hv'.symm))
    exact zero_ne_one (hυinj (υ₀.source.trans (huv'.trans υ₀.target.symm)))
  have hdisjoint₂₄ : Disjoint A₂ A₄ := by
    apply Set.disjoint_left.mpr
    intro z hz₂ hz₄
    have hzu : z = u := hm₂ z hz₂ (Or.inr hz₄)
    have huD : u ∈ D₃.domain ∩ frontier D.domain := by
      rw [← hrυ]
      exact ⟨0, by simpa only [Path.source] using hu'⟩
    have huv' : u = v := hm₃₄ u huD (hzu ▸ hz₄)
    exact huv huv'
  have hp₄ : p ∈ A₄ := by
    rw [← hrφ]
    exact ⟨1, by simpa only [Path.target] using hp'⟩
  have hq₂ : q ∈ A₂ := by
    rw [← hrτ]
    exact ⟨0, by simpa only [Path.source] using hq'⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hcut₁, -⟩ := hcutCopy
  have hmiddle : D₂.domain ∩ frontier D.domain ⊆ A₂ ∪ A₄ := by
    intro z hz
    have hz' : z ∈ A₂ ∪ ((D₁.domain ∩ frontier D.domain) ∪ A₄) := by
      rw [← hkey]
      exact ⟨Or.inr hz.1, hz.2⟩
    rcases hz' with hz₂ | hz₁ | hz₄
    · exact Or.inl hz₂
    · have hzA : z ∈ A := hinter₁₂ ▸ ⟨hz₁.1, hz.1⟩
      rcases hcut₁.inter_eq.subset ⟨hzA, hz₁⟩ with rfl | rfl
      · exact Or.inr hp₄
      · exact Or.inl hq₂
    · exact Or.inr hz₄
  have hpD₂ : p ∈ D₂.domain := (hinter₁₂.symm ▸ hpA).2
  have hqD₂ : q ∈ D₂.domain := (hinter₁₂.symm ▸ hqA).2
  have hf₂η0 : f₂ (η 0) = p := by
    rw [hη0]
    exact hf₂.bijOn.invOn_invFunOn.2 hpD₂
  have hf₂η1 : f₂ (η 1) = q := by
    rw [hη1]
    exact hf₂.bijOn.invOn_invFunOn.2 hqD₂
  have hgp : g p ∈ D₃.domain ∩ frontier D.domain := by
    rw [← hTimage, ← hf₃a]
    exact ⟨a, hcutQ'.snd.left_mem, rfl⟩
  have hgq : g q ∈ D₃.domain ∩ frontier D.domain := by
    rw [← hTimage, ← hf₃b]
    exact ⟨b, hcutQ'.snd.right_mem, rfl⟩
  have houter (l r : unitInterval)
      (hleft : ∀ t ∈ Set.Icc 0 (l : ℝ), η t ∈ T₀)
      (hright : ∀ t ∈ Set.Icc (r : ℝ) 1, η t ∈ T₀) :
      (∀ t ∈ Set.Icc 0 (l : ℝ), f₂ (η t) ∈ A₄) ∧
        (∀ t ∈ Set.Icc (r : ℝ) 1, f₂ (η t) ∈ A₂) := by
    have hleft01 : Set.Icc 0 (l : ℝ) ⊆ Set.Icc 0 1 :=
      Set.Icc_subset_Icc le_rfl l.property.2
    have hright01 : Set.Icc (r : ℝ) 1 ⊆ Set.Icc 0 1 :=
      Set.Icc_subset_Icc r.property.1 le_rfl
    have hcontL : ContinuousOn (f₂ ∘ η) (Set.Icc 0 (l : ℝ)) :=
      hf₂.isPiecewiseAffineOn.continuousOn.comp hηc.continuousOn
        (fun t ht => hT₀Q (hleft t ht))
    have hcontR : ContinuousOn (f₂ ∘ η) (Set.Icc (r : ℝ) 1) :=
      hf₂.isPiecewiseAffineOn.continuousOn.comp hηc.continuousOn
        (fun t ht => hT₀Q (hright t ht))
    have hcovL : (f₂ ∘ η) '' Set.Icc 0 (l : ℝ) ⊆ A₄ ∪ A₂ := by
      rintro z ⟨t, ht, rfl⟩
      rw [Set.union_comm]
      apply hmiddle
      rw [← hSHT₀image]
      exact ⟨η t, ⟨hηSH (hleft01 ht), hleft t ht⟩, rfl⟩
    have hcovR : (f₂ ∘ η) '' Set.Icc (r : ℝ) 1 ⊆ A₂ ∪ A₄ := by
      rintro z ⟨t, ht, rfl⟩
      apply hmiddle
      rw [← hSHT₀image]
      exact ⟨η t, ⟨hηSH (hright01 ht), hright t ht⟩, rfl⟩
    have hL := connected_image_in_left (isPreconnected_Icc.image _ hcontL)
      hclosed₄ hclosed₂ hcovL hdisjoint₂₄.symm
      ⟨p, ⟨0, ⟨le_rfl, l.property.1⟩, hf₂η0⟩, hp₄⟩
    have hR' := connected_image_in_left (isPreconnected_Icc.image _ hcontR)
      hclosed₂ hclosed₄ hcovR hdisjoint₂₄
      ⟨q, ⟨1, ⟨r.property.2, le_rfl⟩, hf₂η1⟩, hq₂⟩
    exact ⟨fun t ht => hL ⟨t, ht, rfl⟩, fun t ht => hR' ⟨t, ht, rfl⟩⟩
  have hGb : ∀ z : frontier G.domain, G z ∈ Set.range ρ := by
    intro z
    exact hrange (hD.range_boundary_subset_of_isCrossRegluedCell hG ⟨z, rfl⟩)
  choose F hFρ using hGb
  have hFc : Continuous F := hρ.isInducing.continuous_iff.mpr (by
    have heq : ρ ∘ F = G.boundary := funext hFρ
    rw [heq]
    exact G.boundary.continuous)
  have hηext (t : unitInterval) : η t = h (πG t) := by
    simp only [η, Path.extend_extends']
  have hFa : F aG = f p' := by
    apply hρ.injective
    rw [hFρ, hfρ, hp']
    rw [hGH (hRsub (haG ▸ hcutP'.snd.left_mem))]
    change H (h aG) = D p
    rw [haG, hha, hH₂ (hf₂.bijOn.surjOn.mapsTo_invFunOn hpD₂)]
    exact congrArg D (hf₂.bijOn.invOn_invFunOn.2 hpD₂)
  have hFb : F bG = f q' := by
    apply hρ.injective
    rw [hFρ, hfρ, hq']
    rw [hGH (hRsub (hbG ▸ hcutP'.snd.right_mem))]
    change H (h bG) = D q
    rw [hbG, hhb, hH₂ (hf₂.bijOn.surjOn.mapsTo_invFunOn hqD₂)]
    exact congrArg D (hf₂.bijOn.invOn_invFunOn.2 hqD₂)
  let β : Path (f p') (f q') := (πG.map hFc).cast hFa.symm hFb.symm
  let κ : Path (f q') (f p') := (κG.map hFc).cast hFb.symm hFa.symm
  have hβ₁ (t : unitInterval) (ht : η t ∈ R₀) :
      ρ (β t) = D (f₁ (η t)) := by
    change ρ (F (πG t)) = _
    rw [hFρ, hGH (hRsub (hπmem t))]
    change H (h (πG t)) = _
    rw [← hηext t]
    exact hH₁ (hR₀P ht)
  have hβ₂ (t : unitInterval) (ht : η t ∈ T₀) :
      ρ (β t) = D (f₂ (η t)) := by
    change ρ (F (πG t)) = _
    rw [hFρ, hGH (hRsub (hπmem t))]
    change H (h (πG t)) = _
    rw [← hηext t]
    exact hH₂ (hT₀Q ht)
  have hκ (t : unitInterval) : ρ (κ t) = D (f₃ (κG t)) :=
    (hFρ _).trans (hG₃ (hTsub (hκmem t)))
  have hβt₁ : β ⟨t₁, ht₁⟩ = f p' := by
    apply hρ.injective
    rw [hβ₁ _ (hηt₁.symm ▸ hcutP.snd.left_mem), hηt₁, hf₁pH, hfρ, hp']
  have hβt₂ : β ⟨t₂, ht₂⟩ = f q' := by
    apply hρ.injective
    rw [hβ₁ _ (hηt₂.symm ▸ hcutP.snd.right_mem), hηt₂, hf₁qH, hfρ, hq']
  have hreal : ∀ θ, ρ (pathToCircle (β.trans κ) θ) = G (e θ) := by
    intro θ
    rw [he θ]
    rw [pathToCircle_eq_of_forall (πG.trans κG) (β.trans κ)
      (trans_apply_eq_map (f := F) (fun _ => rfl) (fun _ => rfl)) θ, hFρ]
  let Wback : BoundaryWordWitness G ρ (pathToCircle (β.trans κ).symm) := {
    param := (Homeomorph.neg loopCircle).trans e
    loop := pathToCircle (β.trans κ).symm
    realizes := fun θ => by
      rw [pathToCircle_symm]
      exact hreal (-θ)
    homotopic := ContinuousMap.Homotopic.refl _ }
  have hcont₁ (l r : unitInterval)
      (hseg : ∀ t ∈ Set.Icc (l : ℝ) (r : ℝ), η t ∈ R₀) :
      ContinuousOn (f₁ ∘ η) (Set.Icc (l : ℝ) (r : ℝ)) :=
    hf₁.isPiecewiseAffineOn.continuousOn.comp hηc.continuousOn
      (fun t ht => hR₀P (hseg t ht))
  have hcont₂ (l r : unitInterval)
      (hseg : ∀ t ∈ Set.Icc (l : ℝ) (r : ℝ), η t ∈ T₀) :
      ContinuousOn (f₂ ∘ η) (Set.Icc (l : ℝ) (r : ℝ)) :=
    hf₂.isPiecewiseAffineOn.continuousOn.comp hηc.continuousOn
      (fun t ht => hT₀Q (hseg t ht))
  have hcont₃ : Continuous (fun t => f₃ (κG t)) :=
    hf₃.isPiecewiseAffineOn.continuousOn.comp_continuous
      (continuous_subtype_val.comp κG.continuous) (fun t => hTsub (hκmem t))
  have hκrange' : Set.range (fun t => f₃ (κG t)) ⊆ D₃.domain ∩ frontier D.domain := by
    rintro z ⟨t, rfl⟩
    rw [← hTimage]
    exact ⟨κG t, hκmem t, rfl⟩
  rcases hparts with ⟨hlt, hleft, hmid, hright⟩ | ⟨hlt, hleft, hmid, hright⟩
  · obtain ⟨hleft₄, hright₂⟩ := houter ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hleft hright
    have hgpv : g p = v := hm₃₄ _ hgp (by
      simpa only [hηt₁, hf₂pH] using hleft₄ t₁ ⟨ht₁.1, le_rfl⟩)
    have hgqu : g q = u := hm₂ _ (by
      simpa only [hηt₂, hf₂qH] using hright₂ t₂ ⟨le_rfl, ht₂.2⟩) (Or.inl hgq)
    have huX : f u' = f q' := by
      apply hρ.injective
      rw [hfρ, hfρ, hu', hq', ← hgqu]
      exact (hcompat hqA).symm
    have hvX : f v' = f p' := by
      apply hρ.injective
      rw [hfρ, hfρ, hv', hp', ← hgpv]
      exact (hcompat hpA).symm
    let σ := σ₀.map hf
    let τ : Path (f q') (f q') := (τ₀.map hf).cast rfl huX.symm
    let υ : Path (f q') (f p') := (υ₀.map hf).cast huX.symm hvX.symm
    let φ : Path (f p') (f p') := (φ₀.map hf).cast hvX.symm rfl
    have hL := push_ambient_source_subpath hρ.injective f hf hfρ φ₀.symm
      (hφinj.comp unitInterval.symm_bijective.injective) (f₂ ∘ η) 0 ⟨t₁, ht₁⟩
      ht₁.1 (hcont₂ _ _ hleft)
      (hf₂η0.trans hp'.symm)
      ((congrArg f₂ hηt₁).trans (hf₂pH.trans (hgpv.trans hv'.symm)))
      (fun t ht => by rw [range_ambient_symm, hrφ]; exact hleft₄ t ht)
      β φ.symm β.source.symm hβt₁.symm (fun _ => rfl)
      (fun t ht => hβ₂ t (hleft t ht))
    have hM := push_ambient_source_subpath hρ.injective f hf hfρ σ₀ hσinj
      (f₁ ∘ η) ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hlt.le (hcont₁ _ _ hmid)
      ((congrArg f₁ hηt₁).trans (hf₁pH.trans hp'.symm))
      ((congrArg f₁ hηt₂).trans (hf₁qH.trans hq'.symm))
      (fun t ht => by rw [hrσ, ← hR₀image]; exact ⟨η t, hmid t ht, rfl⟩)
      β σ hβt₁.symm hβt₂.symm (fun _ => rfl)
      (fun t ht => hβ₁ t (hmid t ht))
    have hR' := push_ambient_source_subpath hρ.injective f hf hfρ τ₀.symm
      (hτinj.comp unitInterval.symm_bijective.injective) (f₂ ∘ η) ⟨t₂, ht₂⟩ 1
      ht₂.2 (hcont₂ _ _ hright)
      ((congrArg f₂ hηt₂).trans (hf₂qH.trans (hgqu.trans hu'.symm)))
      (hf₂η1.trans hq'.symm)
      (fun t ht => by rw [range_ambient_symm, hrτ]; exact hright₂ t ht)
      β τ.symm hβt₂.symm β.target.symm (fun _ => rfl)
      (fun t ht => hβ₂ t (hright t ht))
    have hK := push_ambient_source_path hρ.injective f hf hfρ υ₀ hυinj
      (fun t => f₃ (κG t)) hcont₃
      (by simpa only [Path.source, hbG] using hf₃b.trans (hgqu.trans hu'.symm))
      (by simpa only [Path.target, haG] using hf₃a.trans (hgpv.trans hv'.symm))
      (by rw [hrυ]; exact hκrange') (P' := υ) (Q := κ) (fun _ => rfl) hκ
    have hlong := (homotopic_three_subpaths β ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hβt₁ hβt₂).trans
      (hL.hcomp (hM.hcomp hR'))
    have Wwalk := Wback.ofHomotopicWord (pathToCircle_homotopic (hlong.hcomp hK).symm₂)
    have Wfront := Wwalk.ofReversedWord
    rw [pathToCircle_symm, BoundaryWordWitness.comp_neg_comp_neg] at Wfront
    have hrot₂ := pathToCircle_homotopic
      (Path.Homotopic.trans_assoc φ.symm (σ.trans τ.symm) υ)
    have hrot₃ := pathToCircle_trans_homotopic_comm φ.symm ((σ.trans τ.symm).trans υ)
    have hrot₄ := pathToCircle_homotopic
      (Path.Homotopic.trans_assoc (σ.trans τ.symm) υ φ.symm)
    have hrot₅ := pathToCircle_homotopic
      (Path.Homotopic.trans_assoc σ τ.symm (υ.trans φ.symm))
    have Wcross := Wfront.ofHomotopicWord (((hrot₂.trans hrot₃).trans hrot₄).trans hrot₅)
    obtain ⟨Gd, hGd, Wdirect⟩ := hD.exists_boundaryWordWitness_direct_of_cut hcut f hf hfρ
      σ₀ υ₀ hp' hq' (hu'.trans hgqu.symm) (hv'.trans hgpv.symm)
      hσinj hυinj hrσ hrυ (σ := σ) (υ := υ) (fun _ => rfl) (fun _ => rfl)
    exact ⟨p', q', u', v', σ₀, τ₀, υ₀, φ₀, ev, Gd, G, hGd, hG, hev,
      Or.inr ⟨f p', f q', σ, τ, υ, φ, (fun _ => rfl), (fun _ => rfl),
        (fun _ => rfl), (fun _ => rfl), Wdirect, ⟨Wcross⟩⟩⟩
  · obtain ⟨hleft₄, hright₂⟩ := houter ⟨t₂, ht₂⟩ ⟨t₁, ht₁⟩ hleft hright
    have hgqv : g q = v := hm₃₄ _ hgq (by
      simpa only [hηt₂, hf₂qH] using hleft₄ t₂ ⟨ht₂.1, le_rfl⟩)
    have hgpu : g p = u := hm₂ _ (by
      simpa only [hηt₁, hf₂pH] using hright₂ t₁ ⟨le_rfl, ht₁.2⟩) (Or.inl hgp)
    have huX : f u' = f p' := by
      apply hρ.injective
      rw [hfρ, hfρ, hu', hp', ← hgpu]
      exact (hcompat hpA).symm
    have hvX : f v' = f q' := by
      apply hρ.injective
      rw [hfρ, hfρ, hv', hq', ← hgqv]
      exact (hcompat hqA).symm
    let σ := σ₀.map hf
    let τ : Path (f q') (f p') := (τ₀.map hf).cast rfl huX.symm
    let υ : Path (f p') (f q') := (υ₀.map hf).cast huX.symm hvX.symm
    let φ : Path (f q') (f p') := (φ₀.map hf).cast hvX.symm rfl
    have hL := push_ambient_source_subpath hρ.injective f hf hfρ φ₀.symm
      (hφinj.comp unitInterval.symm_bijective.injective) (f₂ ∘ η) 0 ⟨t₂, ht₂⟩
      ht₂.1 (hcont₂ _ _ hleft)
      (hf₂η0.trans hp'.symm)
      ((congrArg f₂ hηt₂).trans (hf₂qH.trans (hgqv.trans hv'.symm)))
      (fun t ht => by rw [range_ambient_symm, hrφ]; exact hleft₄ t ht)
      β φ.symm β.source.symm hβt₂.symm (fun _ => rfl)
      (fun t ht => hβ₂ t (hleft t ht))
    have hM := push_ambient_source_subpath hρ.injective f hf hfρ σ₀.symm
      (hσinj.comp unitInterval.symm_bijective.injective)
      (f₁ ∘ η) ⟨t₂, ht₂⟩ ⟨t₁, ht₁⟩ hlt.le (hcont₁ _ _ hmid)
      ((congrArg f₁ hηt₂).trans (hf₁qH.trans hq'.symm))
      ((congrArg f₁ hηt₁).trans (hf₁pH.trans hp'.symm))
      (fun t ht => by
        rw [range_ambient_symm, hrσ, ← hR₀image]
        exact ⟨η t, hmid t ht, rfl⟩)
      β σ.symm hβt₂.symm hβt₁.symm (fun _ => rfl)
      (fun t ht => hβ₁ t (hmid t ht))
    have hR' := push_ambient_source_subpath hρ.injective f hf hfρ τ₀.symm
      (hτinj.comp unitInterval.symm_bijective.injective) (f₂ ∘ η) ⟨t₁, ht₁⟩ 1
      ht₁.2 (hcont₂ _ _ hright)
      ((congrArg f₂ hηt₁).trans (hf₂pH.trans (hgpu.trans hu'.symm)))
      (hf₂η1.trans hq'.symm)
      (fun t ht => by rw [range_ambient_symm, hrτ]; exact hright₂ t ht)
      β τ.symm hβt₁.symm β.target.symm (fun _ => rfl)
      (fun t ht => hβ₂ t (hright t ht))
    have hK := push_ambient_source_path hρ.injective f hf hfρ υ₀.symm
      (hυinj.comp unitInterval.symm_bijective.injective)
      (fun t => f₃ (κG t)) hcont₃
      (by simpa only [Path.source, hbG] using hf₃b.trans (hgqv.trans hv'.symm))
      (by simpa only [Path.target, haG] using hf₃a.trans (hgpu.trans hu'.symm))
      (by rw [range_ambient_symm, hrυ]; exact hκrange')
      (P' := υ.symm) (Q := κ) (fun _ => rfl) hκ
    have hlong := (homotopic_three_subpaths β ⟨t₂, ht₂⟩ ⟨t₁, ht₁⟩ hβt₂ hβt₁).trans
      (hL.hcomp (hM.hcomp hR'))
    have Wwalk := Wback.ofHomotopicWord (pathToCircle_homotopic (hlong.hcomp hK).symm₂)
    simp only [Path.trans_symm, Path.symm_symm] at Wwalk
    have hrot₁ := pathToCircle_trans_homotopic_comm υ ((τ.trans σ).trans φ)
    have hrot₂ := pathToCircle_homotopic (Path.Homotopic.trans_assoc (τ.trans σ) φ υ)
    have hrot₃ := pathToCircle_homotopic (Path.Homotopic.trans_assoc τ σ (φ.trans υ))
    have hrot₄ := pathToCircle_trans_homotopic_comm τ (σ.trans (φ.trans υ))
    have hrot₅ := pathToCircle_homotopic (Path.Homotopic.trans_assoc σ (φ.trans υ) τ)
    have hrot₆ := pathToCircle_homotopic
      ((Path.Homotopic.refl σ).hcomp (Path.Homotopic.trans_assoc φ υ τ))
    have Wcross := Wwalk.ofHomotopicWord
      (((((hrot₁.trans hrot₂).trans hrot₃).trans hrot₄).trans hrot₅).trans hrot₆)
    obtain ⟨Gd, hGd, Wdirect⟩ := hD.exists_boundaryWordWitness_direct_of_cut hcut f hf hfρ
      σ₀ υ₀.symm hp' hq' (hv'.trans hgqv.symm) (hu'.trans hgpu.symm)
      hσinj (hυinj.comp unitInterval.symm_bijective.injective) hrσ
      (by rw [range_ambient_symm, hrυ]) (σ := σ) (υ := υ.symm)
      (fun _ => rfl) (fun _ => rfl)
    exact ⟨p', q', u', v', σ₀, τ₀, υ₀, φ₀, ev, Gd, G, hGd, hG, hev,
      Or.inl ⟨f p', f q', σ, υ, τ, φ, (fun _ => rfl), (fun _ => rfl),
        (fun _ => rfl), (fun _ => rfl), Wdirect, ⟨Wcross⟩⟩⟩

end NormalSingularCellData

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem image_range_of_frontierRealization {D : SingularTwoCell M} {X : Type v}
    [TopologicalSpace X] {ρ : X → M} {f : frontier D.domain → X}
    (hf : ∀ z : frontier D.domain, ρ (f z) = D ↑z) {a b : frontier D.domain} {y z : X}
    {p₀ : Path a b} {p : Path y z} (hp : ∀ t, p t = f (p₀ t)) :
    ρ '' Set.range ⇑p =
      ⇑D '' Set.range (fun t => ((p₀ t : frontier D.domain) : EuclideanSpace ℝ (Fin 2))) := by
  have h₁ : Set.range ⇑p = Set.range fun t => f (p₀ t) := congrArg Set.range (funext hp)
  have h₂ : (ρ ∘ fun t => f (p₀ t)) =
      ⇑D ∘ fun t => ((p₀ t : frontier D.domain) : EuclideanSpace ℝ (Fin 2)) :=
    funext fun t => hf (p₀ t)
  rw [h₁, ← Set.range_comp, h₂, Set.range_comp]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryCaseOfCut.lean ======
