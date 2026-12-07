-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/MonotoneStratification.lean, DifferentialGeometry/Topology/ConnectedCompactNeighborhood.lean, DifferentialGeometry/Geometry/Boundary/Normal/Derivative.lean, DifferentialGeometry/Geometry/Boundary/Normal/InwardCurve.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Hopf/ManifoldBoundary.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/InitialData.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Reaction.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/KyFanBarrier.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/RankSpreading.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Separation.Basic
import Submission.DG.Geometry.Boundary.Orientation
import Submission.DG.Geometry.Operator.Laplacian.Minimum
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Scalar.Strong
import Mathlib.Topology.MetricSpace.Lipschitz
import Submission.DG.Analysis.Spectral.LowerKyFan
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.EndomorphismScalarization
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.FirstContact
import Submission.DG.Geometry.Connection.NormalSection
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Submission.DG.Geometry.Metric.Family.Regularity.DifferentialOperator
import Submission.DG.Analysis.FiniteDimensional.Rank

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/MonotoneStratification.lean ======
section


set_option autoImplicit false

open Set

noncomputable section

variable {α : Type*} [LinearOrder α]

theorem level_set_eq_interval_of_monotoneOn_left_constant
    {f : ℝ → α} {a b : ℝ} {q : α}
    (hmono : MonotoneOn f (Icc a b))
    (hleft : ∀ t ∈ Ioc a b, ∃ ε > 0,
      ∀ s ∈ Icc a b, t - ε < s → s ≤ t → f s = f t)
    (hne : {t | t ∈ Icc a b ∧ f t = q}.Nonempty) :
    ∃ l u : ℝ, a ≤ l ∧ l ≤ u ∧ u ≤ b ∧
      ({t | t ∈ Icc a b ∧ f t = q} = Icc a u ∧ f a = q ∨
        {t | t ∈ Icc a b ∧ f t = q} = Ioc l u ∧ f a ≠ q) := by
  let C := {t | t ∈ Icc a b ∧ f t = q}
  have hCne : C.Nonempty := hne
  have hCbelow : BddBelow C := ⟨a, fun t ht => ht.1.1⟩
  have hCabove : BddAbove C := ⟨b, fun t ht => ht.1.2⟩
  let l := sInf C
  let u := sSup C
  have hal : a ≤ l := le_csInf hCne (fun t ht => ht.1.1)
  have hub : u ≤ b := csSup_le hCne (fun t ht => ht.1.2)
  obtain ⟨z, hz⟩ := hCne
  have hCne : C.Nonempty := ⟨z, hz⟩
  have hlz : l ≤ z := csInf_le hCbelow hz
  have hzu : z ≤ u := le_csSup hCabove hz
  have hlu : l ≤ u := hlz.trans hzu
  have hau : a ≤ u := hal.trans hlu
  have hu : u ∈ C := by
    by_cases hua : u = a
    · have hza : z = a := le_antisymm (hzu.trans_eq hua) hz.1.1
      simpa only [hua, hza] using hz
    · have hau' : a < u := lt_of_le_of_ne hau (Ne.symm hua)
      obtain ⟨ε, hε, hconst⟩ := hleft u ⟨hau', hub⟩
      obtain ⟨w, hw, huw⟩ := exists_lt_of_lt_csSup hCne
        (show u - ε < sSup C by dsimp [u]; linarith)
      have hwu : w ≤ u := le_csSup hCabove hw
      exact ⟨⟨hau, hub⟩, (hconst w hw.1 huw hwu).symm.trans hw.2⟩
  refine ⟨l, u, hal, hlu, hub, ?_⟩
  by_cases hqa : f a = q
  · left
    refine ⟨?_, hqa⟩
    ext t
    constructor
    · intro ht
      exact ⟨ht.1.1, le_csSup hCabove ht⟩
    · intro ht
      have htab : t ∈ Icc a b := ⟨ht.1, ht.2.trans hub⟩
      have hat : f a ≤ f t := hmono ⟨le_rfl, hau.trans hub⟩ htab ht.1
      have htu : f t ≤ f u := hmono htab hu.1 ht.2
      exact ⟨htab, le_antisymm (htu.trans_eq hu.2) (hqa.symm.trans_le hat)⟩
  · right
    have hlnot : l ∉ C := by
      intro hl
      have hla : l ≠ a := by
        intro heq
        exact hqa (heq ▸ hl.2)
      have hal' : a < l := lt_of_le_of_ne hal (Ne.symm hla)
      obtain ⟨ε, hε, hconst⟩ := hleft l ⟨hal', hlu.trans hub⟩
      obtain ⟨w, hw, hwl⟩ := exists_between
        (max_lt hal' (show l - ε < l by linarith))
      have hwab : w ∈ Icc a b :=
        ⟨(le_max_left a (l - ε)).trans hw.le, hwl.le.trans (hlu.trans hub)⟩
      have hwC : w ∈ C :=
        ⟨hwab, (hconst w hwab ((le_max_right a (l - ε)).trans_lt hw) hwl.le).trans hl.2⟩
      exact (not_lt_of_ge (csInf_le hCbelow hwC)) hwl
    refine ⟨?_, hqa⟩
    ext t
    constructor
    · intro ht
      exact ⟨lt_of_le_of_ne (csInf_le hCbelow ht)
        (fun heq => hlnot (heq ▸ ht)), le_csSup hCabove ht⟩
    · intro ht
      obtain ⟨w, hw, hwt⟩ := exists_lt_of_csInf_lt hCne
        (show sInf C < t from ht.1)
      have htab : t ∈ Icc a b := ⟨hal.trans ht.1.le, ht.2.trans hub⟩
      have hwt' : f w ≤ f t := hmono hw.1 htab hwt.le
      have htu : f t ≤ f u := hmono htab hu.1 ht.2
      exact ⟨htab, le_antisymm (htu.trans_eq hu.2) (hw.2.symm.trans_le hwt')⟩


theorem exists_finite_level_set_partition_of_monotoneOn_left_constant
    {f : ℝ → α} {a b : ℝ}
    (hfinite : (f '' Icc a b).Finite)
    (hmono : MonotoneOn f (Icc a b))
    (hleft : ∀ t ∈ Ioc a b, ∃ ε > 0,
      ∀ s ∈ Icc a b, t - ε < s → s ≤ t → f s = f t) :
    ∃ Q : Finset α,
      Icc a b = ⋃ q ∈ Q, {t | t ∈ Icc a b ∧ f t = q} ∧
      (Q : Set α).PairwiseDisjoint (fun q => {t | t ∈ Icc a b ∧ f t = q}) ∧
      ∀ q ∈ Q, {t | t ∈ Icc a b ∧ f t = q}.Nonempty ∧
        ∃ l u : ℝ, a ≤ l ∧ l ≤ u ∧ u ≤ b ∧
          ({t | t ∈ Icc a b ∧ f t = q} = Icc a u ∧ f a = q ∨
            {t | t ∈ Icc a b ∧ f t = q} = Ioc l u ∧ f a ≠ q) := by
  classical
  refine ⟨hfinite.toFinset, ?_, ?_, ?_⟩
  · ext t
    constructor
    · intro ht
      exact mem_iUnion.mpr ⟨f t, mem_iUnion.mpr
        ⟨hfinite.mem_toFinset.mpr ⟨t, ht, rfl⟩, ht, rfl⟩⟩
    · intro ht
      obtain ⟨q, hq⟩ := mem_iUnion.mp ht
      obtain ⟨_, hqt⟩ := mem_iUnion.mp hq
      exact hqt.1
  · intro q hq r hr hqr
    apply Set.disjoint_left.mpr
    intro t htq htr
    exact hqr (htq.2.symm.trans htr.2)
  · intro q hq
    obtain ⟨t, ht, htq⟩ := hfinite.mem_toFinset.mp hq
    have hne : {t | t ∈ Icc a b ∧ f t = q}.Nonempty := ⟨t, ht, htq⟩
    exact ⟨hne, level_set_eq_interval_of_monotoneOn_left_constant hmono hleft hne⟩

theorem exists_finite_level_set_partition_of_monotoneOn_left_constant_nat
    {f : ℝ → ℕ} {a b : ℝ}
    (hmono : MonotoneOn f (Icc a b))
    (hleft : ∀ t ∈ Ioc a b, ∃ ε > 0,
      ∀ s ∈ Icc a b, t - ε < s → s ≤ t → f s = f t) :
    ∃ Q : Finset ℕ,
      Icc a b = ⋃ q ∈ Q, {t | t ∈ Icc a b ∧ f t = q} ∧
      (Q : Set ℕ).PairwiseDisjoint (fun q => {t | t ∈ Icc a b ∧ f t = q}) ∧
      ∀ q ∈ Q, {t | t ∈ Icc a b ∧ f t = q}.Nonempty ∧
        ∃ l u : ℝ, a ≤ l ∧ l ≤ u ∧ u ≤ b ∧
          ({t | t ∈ Icc a b ∧ f t = q} = Icc a u ∧ f a = q ∨
            {t | t ∈ Icc a b ∧ f t = q} = Ioc l u ∧ f a ≠ q) := by
  have hfinite : (f '' Icc a b).Finite := (finite_Iic (f b)).subset (by
    rintro q ⟨t, ht, rfl⟩
    exact hmono ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2)
  exact exists_finite_level_set_partition_of_monotoneOn_left_constant hfinite hmono hleft
end
end
-- ====== end DifferentialGeometry/Topology/MonotoneStratification.lean ======

-- ====== begin DifferentialGeometry/Topology/ConnectedCompactNeighborhood.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter Set

theorem IsPreconnected.forall_of_locally_imp
    {X : Type*} [TopologicalSpace X] {Omega : Set X} (hOmega : IsPreconnected Omega)
    {P : X → Prop}
    (hlocal : ∀ a ∈ Omega, ∃ U : Set X, IsOpen U ∧ a ∈ U ∧ U ⊆ Omega ∧
      ∀ x ∈ U, P x → ∀ y ∈ U, P y)
    {x : X} (hx : x ∈ Omega) (hPx : P x) : ∀ y ∈ Omega, P y := by
  let S : Set X := Omega ∩ {z | P z}
  have hSopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨U, hUopen, haU, hUOmega, hUprop⟩ := hlocal a ha.1
    exact mem_of_superset (hUopen.mem_nhds haU)
      (fun y hy => ⟨hUOmega hy, hUprop a haU ha.2 y hy⟩)
  have hSclosure : closure S ∩ Omega ⊆ S := by
    intro a ha
    obtain ⟨U, hUopen, haU, -, hUprop⟩ := hlocal a ha.2
    obtain ⟨c, hcU, hcS⟩ := mem_closure_iff.mp ha.1 U hUopen haU
    exact ⟨ha.2, hUprop c hcU hcS.2 a haU⟩
  have hsubset : Omega ⊆ S := hOmega.subset_of_closure_inter_subset
    hSopen ⟨x, hx, hx, hPx⟩ hSclosure
  exact fun y hy => (hsubset hy).2

namespace DifferentialGeometry

theorem exists_isOpen_isConnected_isCompact_closure
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [LocallyPathConnectedSpace X] [ConnectedSpace X]
    (x y : X) :
    ∃ U : Set X,
      IsOpen U ∧ IsConnected U ∧ x ∈ U ∧ y ∈ U ∧ IsCompact (closure U) := by
  let gamma : Path x y := Nonempty.some
    (PathConnectedSpace.of_locallyPathConnectedSpace.joined x y)
  obtain ⟨V, hVOpen, hgammaV, hVCompact⟩ :=
    exists_isOpen_superset_and_isCompact_closure
      (isCompact_range gamma.continuous)
  let U : Set X := connectedComponentIn V x
  have hxV : x ∈ V := hgammaV gamma.source_mem_range
  have hgammaU : range gamma ⊆ U :=
    (isPreconnected_range gamma.continuous).subset_connectedComponentIn
      gamma.source_mem_range hgammaV
  refine ⟨U, hVOpen.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr hxV,
    mem_connectedComponentIn hxV, hgammaU gamma.target_mem_range, ?_⟩
  exact hVCompact.of_isClosed_subset isClosed_closure
    (closure_mono (connectedComponentIn_subset V x))

end DifferentialGeometry

theorem IsPreconnected.iff_of_eventually_iff {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) (Q : X → Prop)
    (hQ : ∀ x ∈ S, ∀ᶠ y in nhdsWithin x S, Q y ↔ Q x)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : Q x ↔ Q y := by
  apply hS.induction₂ (fun a b => Q a ↔ Q b) ?_ ?_ ?_ hx hy
  · intro a ha
    exact (hQ a ha).mono fun _ h => h.symm
  · exact fun _ _ _ _ _ _ hab hbc => hab.trans hbc
  · exact fun _ _ _ _ hab => hab.symm
end
end
-- ====== end DifferentialGeometry/Topology/ConnectedCompactNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Geometry/Boundary/Normal/Derivative.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Function Topology Bundle Manifold MeasureTheory
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

variable {E : Type*} [NormedAddCommGroup E]
variable {H : Type*} [TopologicalSpace H]

section OutwardNormalDerivative

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [hI : HasSmoothBoundary E H I] [IsManifold I ∞ M]

def outwardNormalDerivative
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (f : M → ℝ)
    (x : BoundaryManifold I M) : ℝ :=
  g.inner (x : M) (gradientFun (I := I) g f (x : M))
    (outwardNormal (E := E) (H := H) (I := I) (M := M) g x)

@[simp] theorem outwardNormalDerivative_apply
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (f : M → ℝ)
    (x : BoundaryManifold I M) :
    outwardNormalDerivative (M := M) g f x =
      g.inner (x : M) (gradientFun (I := I) g f (x : M))
        (outwardNormal (E := E) (H := H) (I := I) (M := M) g x) := rfl

theorem outwardNormalDerivative_eq_mfderiv
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (f : M → ℝ)
    (x : BoundaryManifold I M) :
    outwardNormalDerivative (M := M) g f x =
      mfderiv I (modelWithCornersSelf ℝ ℝ) f (x : M)
        (outwardNormal (E := E) (H := H) (I := I) (M := M) g x) := by
  exact inner_gradientFun (I := I) g f (x : M)
    (outwardNormal (E := E) (H := H) (I := I) (M := M) g x)

end OutwardNormalDerivative

section BoundaryTangentDerivative

variable [NormedSpace ℝ E]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [hI : HasSmoothBoundary E H I] [IsManifold I ∞ M]

theorem mfderiv_boundary_tangent_eq_zero_at_local_min
    {f : M → ℝ} {x : BoundaryManifold I M}
    (hmin : IsLocalMin (fun y : BoundaryManifold I M ↦ f (y : M)) x)
    (hf : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) f (x : M))
    (w : hI.boundaryE) :
    mfderiv I (modelWithCornersSelf ℝ ℝ) f (x : M)
        (boundaryInclusionMfderiv (M := M) x w) = 0 := by
  have hinclusion : MDifferentiableAt hI.boundaryI I
      (boundaryInclusion I M) x :=
    (boundaryInclusion_contMDiff (I := I) (M := M)).mdifferentiableAt
      (by simp)
  have hcomp : MDifferentiableAt hI.boundaryI
      (modelWithCornersSelf ℝ ℝ)
      (f ∘ boundaryInclusion I M) x := by
    exact hf.comp x hinclusion
  have hmin' : IsLocalMin (f ∘ boundaryInclusion I M) x := by
    simpa [Function.comp_def] using hmin
  have hzero : mfderiv hI.boundaryI (modelWithCornersSelf ℝ ℝ)
      (f ∘ boundaryInclusion I M) x = 0 :=
    mfderiv_eq_zero_at_spatial_min (I := hI.boundaryI) hmin' hcomp
  have hchain := mfderiv_comp x hf hinclusion
  have happ := congrArg (fun L => L w) hchain
  change mfderiv hI.boundaryI (modelWithCornersSelf ℝ ℝ)
      (f ∘ boundaryInclusion I M) x w =
        mfderiv I (modelWithCornersSelf ℝ ℝ) f (x : M)
          (boundaryInclusionMfderiv (M := M) x w) at happ
  rw [hzero] at happ
  calc
    _ = (0 : TangentSpace hI.boundaryI x →L[Real]
          TangentSpace (modelWithCornersSelf ℝ ℝ) (f (x : M))) w := happ.symm
    _ = 0 := rfl

end BoundaryTangentDerivative

section GradientBoundaryTangent

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [hI : HasSmoothBoundary E H I] [IsManifold I ∞ M]

theorem inner_gradient_boundary_tangent_eq_zero_at_local_min
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {f : M → ℝ} {x : BoundaryManifold I M}
    (hmin : IsLocalMin (fun y : BoundaryManifold I M ↦ f (y : M)) x)
    (hf : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) f (x : M))
    (w : hI.boundaryE) :
    g.inner (x : M) (gradientFun (I := I) g f (x : M))
        (boundaryInclusionMfderiv (M := M) x w) = 0 := by
  rw [inner_gradientFun]
  exact mfderiv_boundary_tangent_eq_zero_at_local_min
    (M := M) hmin hf w

end GradientBoundaryTangent

section OutwardNormalSign

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [hI : HasSmoothBoundary E H I] [IsManifold I ∞ M]

theorem outwardNormalDerivative_neg_of_inner_gradient_inwardCoord_pos_at_local_min
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {f : M → ℝ} {x : BoundaryManifold I M}
    (hmin : IsLocalMin (fun y : BoundaryManifold I M ↦ f (y : M)) x)
    (hf : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) f (x : M))
    (hinward : 0 < g.inner (x : M) (gradientFun (I := I) g f (x : M))
      (inwardCoord (M := M) x)) :
    outwardNormalDerivative (M := M) g f x < 0 := by
  have htangent : g.inner (x : M) (gradientFun (I := I) g f (x : M))
      (inwardTangentialPart (M := M) g x) = 0 := by
    rw [inwardTangentialPart_def]
    exact inner_gradient_boundary_tangent_eq_zero_at_local_min
      (M := M) g hmin hf (boundaryComponentOfInward (M := M) g x)
  have houtwardDir : g.inner (x : M) (gradientFun (I := I) g f (x : M))
      (outwardDir (M := M) g x) =
        -g.inner (x : M) (gradientFun (I := I) g f (x : M))
          (inwardCoord (M := M) x) := by
    rw [outwardDir_def, map_sub, htangent, zero_sub]
  rw [outwardNormalDerivative_apply, outwardNormal_eq, map_smul,
    houtwardDir]
  change (Real.sqrt
      (g.inner (x : M) (outwardDir (M := M) g x)
        (outwardDir (M := M) g x)))⁻¹ *
      (-g.inner (x : M) (gradientFun (I := I) g f (x : M))
        (inwardCoord (M := M) x)) < 0
  have hscale : 0 < (Real.sqrt
      (g.inner (x : M) (outwardDir (M := M) g x)
        (outwardDir (M := M) g x)))⁻¹ := by
    exact inv_pos.mpr (Real.sqrt_pos.mpr (g_inner_outwardDir_pos (M := M) g x))
  exact mul_neg_of_pos_of_neg hscale (neg_neg_of_pos hinward)

end OutwardNormalSign

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/Normal/Derivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Boundary/Normal/InwardCurve.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Function Topology Bundle Manifold Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [hI : HasSmoothBoundary E H I] [IsManifold I ∞ M]

theorem exists_inward_curve (p : BoundaryManifold I M) :
    ∃ gamma : ℝ → M,
      gamma 0 = (p : M) ∧
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) I gamma (Set.Ici 0) 0 ∧
      mfderivWithin 𝓘(ℝ, ℝ) I gamma (Set.Ici 0) 0
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
        inwardCoord (M := M) p ∧
      ∃ a : ℝ, 0 < a ∧
        Set.MapsTo gamma (Set.Ioc 0 a) (I.interior M) := by
  let z : E := extChartAt I (p : M) (p : M)
  have hzfrontier : z ∈ frontier (Set.range I) := by
    exact p.property
  obtain ⟨epsilon, hepsilon, henters⟩ :=
    hI.inwardCoordE_enters z hzfrontier
  let q : ℝ → E := fun t => z + t • hI.inwardCoordE
  have hq0 : q 0 = z := by
    simp [q]
  have hq_deriv : HasDerivAt q hI.inwardCoordE 0 := by
    simpa [q] using
      ((hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const hI.inwardCoordE).const_add z
  have hq_range : q ⁻¹' Set.range I ∈ 𝓝[Set.Ici 0] 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hepsilon),
      self_mem_nhdsWithin] with t htupper htnonneg
    change q t ∈ Set.range I
    by_cases htzero : t = 0
    · rw [htzero, hq0]
      exact extChartAt_target_subset_range (I := I) (p : M)
        (mem_extChartAt_target (I := I) (p : M))
    · exact interior_subset (henters t
        ⟨lt_of_le_of_ne htnonneg (Ne.symm htzero), htupper.le⟩)
  let gamma : ℝ → M := (extChartAt I (p : M)).symm ∘ q
  refine ⟨gamma, ?_, ?_, ?_, ?_⟩
  · change (extChartAt I (p : M)).symm (q 0) = (p : M)
    rw [hq0]
    exact extChartAt_to_inv (I := I) (p : M)
  · have hsymm := mdifferentiableWithinAt_extChartAt_symm
      (I := I) (x := (p : M)) (mem_extChartAt_target (I := I) (p : M))
    have hq_mdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        q (Set.Ici 0) 0 :=
      hq_deriv.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    exact hsymm.comp_of_preimage_mem_nhdsWithin_of_eq 0 hq_mdiff hq_range hq0
  · have hsymm := mdifferentiableWithinAt_extChartAt_symm
      (I := I) (x := (p : M)) (mem_extChartAt_target (I := I) (p : M))
    have hq_mdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        q (Set.Ici 0) 0 :=
      hq_deriv.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ)
        (Set.Ici (0 : ℝ)) (0 : ℝ) :=
      (uniqueDiffWithinAt_Ici (0 : ℝ)).uniqueMDiffWithinAt
    have hchain := mfderivWithin_comp_of_preimage_mem_nhdsWithin
      (x := (0 : ℝ)) (by simpa only [hq0, z] using hsymm) hq_mdiff hq_range huniq
    have hzinv : (extChartAt I (p : M)).symm z = (p : M) := by
      dsimp [z]
      exact extChartAt_to_inv (I := I) (p : M)
    rw [hq0, hzinv] at hchain
    have happ := congrArg (fun L => L
      ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) hchain
    change (mfderivWithin 𝓘(ℝ, ℝ) I
        (((chartAt H (p : M)).symm ∘ I.symm) ∘ q) (Set.Ici 0) 0)
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
      ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I (p : M)).symm
          (Set.range I) z).comp
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) q (Set.Ici 0) 0))
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) at happ
    have hq_deriv_eq :
        mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) q (Set.Ici 0) 0
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
          hI.inwardCoordE := by
      rw [mfderivWithin_eq_fderivWithin]
      have heq := hq_deriv.hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffWithinAt_Ici 0)
      rw [heq]
      change ContinuousLinearMap.toSpanSingleton ℝ hI.inwardCoordE 1 = _
      exact ContinuousLinearMap.toSpanSingleton_apply_one
        (R₁ := ℝ) hI.inwardCoordE
    have hlin := TangentBundle.symmL_trivializationAt
      (𝕜 := ℝ) (I := I) (x₀ := (p : M)) (x := (p : M)) (mem_chart_source H (p : M))
    have hlin_apply := congrArg (fun L => L hI.inwardCoordE) hlin
    have hinward : inwardCoord (M := M) p =
        ((trivializationAt E (TangentSpace I) (p : M)).symmL ℝ (p : M))
          hI.inwardCoordE := by
      unfold inwardCoord
      exact (Bundle.Trivialization.symmL_apply (R := ℝ)
        (e := trivializationAt E (TangentSpace I) (p : M))
        (mem_baseSet_trivializationAt E (TangentSpace I) (p : M)) hI.inwardCoordE).symm
    have hcomp :
        ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I (p : M)).symm
            (Set.range I) z).comp
          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) q (Set.Ici 0) 0))
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
          ((trivializationAt E (TangentSpace I) (p : M)).symmL ℝ (p : M))
            hI.inwardCoordE := by
      have hcomp_apply := ContinuousLinearMap.comp_apply
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I (p : M)).symm (Set.range I) z)
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) q (Set.Ici 0) 0)
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
      have hq_applied := congrArg
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I (p : M)).symm (Set.range I) z)
        hq_deriv_eq
      exact hcomp_apply.trans (hq_applied.trans hlin_apply.symm)
    exact happ.trans (hcomp.trans hinward.symm)
  · have hq_tendsto : Tendsto q (𝓝[Set.Ici 0] 0)
        (𝓝[Set.range I] z) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hq_range⟩
      have hcont : Tendsto q (𝓝[Set.Ici 0] 0) (𝓝 (q 0)) :=
        hq_deriv.continuousAt.continuousWithinAt
      simpa [hq0] using hcont
    have hq_target : q ⁻¹' (extChartAt I (p : M)).target ∈
        𝓝[Set.Ici 0] 0 :=
      hq_tendsto (extChartAt_target_mem_nhdsWithin (I := I) (p : M))
    obtain ⟨U, hU, hUtarget⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hq_target
    obtain ⟨l, u, h0lu, hluU⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp hU
    let a : ℝ := min (epsilon / 2) (u / 2)
    have ha : 0 < a := by
      exact lt_min (half_pos hepsilon) (half_pos h0lu.2)
    refine ⟨a, ha, ?_⟩
    intro t ht
    have hta_epsilon : t < epsilon :=
      lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (half_lt_self hepsilon)
    have hta_u : t < u :=
      lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (half_lt_self h0lu.2)
    have htU : t ∈ U := hluU ⟨h0lu.1.trans ht.1, hta_u⟩
    have hqt_target : q t ∈ (extChartAt I (p : M)).target :=
      hUtarget ⟨htU, ht.1.le⟩
    have hqt_interior_range : q t ∈ interior (Set.range I) :=
      henters t ⟨ht.1, hta_epsilon.le⟩
    have hqt_interior_target : q t ∈
        interior (extChartAt I (p : M)).target :=
      (extChartAt_target_eventuallyEqSet_of_mem hqt_target).symm.mem_interior
        hqt_interior_range
    have hsource : gamma t ∈ (chartAt H (p : M)).source := by
      change (extChartAt I (p : M)).symm (q t) ∈
        (chartAt H (p : M)).source
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I (p : M)).map_target hqt_target
    apply (I.isInteriorPoint_iff_of_mem_atlas (M := M) (n := ∞) (by simp)
      (chart_mem_atlas H (p : M)) hsource).2
    change extChartAt I (p : M) (gamma t) ∈
      interior (extChartAt I (p : M)).target
    change extChartAt I (p : M)
      ((extChartAt I (p : M)).symm (q t)) ∈ _
    rw [(extChartAt I (p : M)).right_inv hqt_target]
    exact hqt_interior_target

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/Normal/InwardCurve.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Hopf/ManifoldBoundary.lean ======
section


set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology

variable {E : Type*}
variable {H : Type*} [TopologicalSpace H]

section Barrier

variable [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [hI : HasSmoothBoundary E H I] [IsManifold I ∞ M]

omit [FiniteDimensional Real E] [IsManifold I ∞ M] hI in
private theorem boundaryHopf_hasDerivWithinAt_comp_mfderivWithin
    (f : M → Real) (gamma : Real → M) (s : Set Real) (t : Real)
    (hf : MDifferentiableAt I (modelWithCornersSelf Real Real) f (gamma t))
    (hgamma : MDifferentiableWithinAt
      (modelWithCornersSelf Real Real) I gamma s t) :
    HasDerivWithinAt (fun r => f (gamma r))
      (NormedSpace.fromTangentSpace (f (gamma t))
        (mfderiv I (modelWithCornersSelf Real Real) f (gamma t)
          (mfderivWithin (modelWithCornersSelf Real Real) I gamma s t 1))) s t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hcomp := hf.hasMFDerivAt.comp_hasMFDerivWithinAt t
    hgamma.hasMFDerivWithinAt
  have hcomp' := hcomp.hasFDerivWithinAt
  refine hcomp'.congr_fderiv ?_
  ext
  let z : Real :=
    mfderiv I (modelWithCornersSelf Real Real) f (gamma t)
      (mfderivWithin (modelWithCornersSelf Real Real) I gamma s t 1)
  change z = (ContinuousLinearMap.toSpanSingleton Real z) 1
  change z = 1 * z
  rw [one_mul]

private theorem boundaryHopf_derivWithin_nonpos_at_Icc_min_of_pos
    {phi : Real → Real} {T t : Real}
    (hmin : IsLocalMinOn phi (Set.Icc 0 T) t)
    (ht : t ∈ Set.Icc 0 T) (htpos : 0 < t)
    (_hphi : DifferentiableWithinAt Real phi (Set.Icc 0 T) t) :
    derivWithin phi (Set.Icc 0 T) t ≤ 0 := by
  have hdir : (0 : Real) - t ∈ posTangentConeAt (Set.Icc 0 T) t := by
    have hseg : segment Real t 0 ⊆ Set.Icc 0 T := by
      rw [segment_symm, segment_eq_Icc ht.1]
      intro y hy
      exact ⟨hy.1, hy.2.trans ht.2⟩
    exact sub_mem_posTangentConeAt_of_segment_subset hseg
  have hnonneg : 0 ≤
      (fderivWithin Real phi (Set.Icc 0 T) t : Real →L[Real] Real) (0 - t) :=
    hmin.fderivWithin_nonneg hdir
  have hlin :
      (fderivWithin Real phi (Set.Icc 0 T) t : Real →L[Real] Real) (0 - t) =
        (0 - t) * derivWithin phi (Set.Icc 0 T) t := by
    rw [← fderivWithin_derivWithin (f := phi) (s := Set.Icc 0 T) (x := t)]
    simpa [smul_eq_mul] using
      ((fderivWithin Real phi (Set.Icc 0 T) t : Real →L[Real] Real).map_smul
        (0 - t) (1 : Real))
  rw [hlin] at hnonneg
  exact nonpos_of_mul_nonneg_right hnonneg (sub_neg.mpr htpos)

omit [TopologicalSpace M] [FiniteDimensional Real E] [IsManifold I ∞ M] hI in
private theorem boundaryHopf_derivWithin_add_eps_mul_time
    {w : Real → M → Real} {T t epsilon : Real} {x : M}
    (huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t)
    (hw : DifferentiableWithinAt Real (fun s => w s x) (Set.Icc 0 T) t) :
    derivWithin (fun s => w s x + epsilon * s) (Set.Icc 0 T) t =
      derivWithin (fun s => w s x) (Set.Icc 0 T) t + epsilon := by
  have hlinear : DifferentiableWithinAt Real (fun s => epsilon * s)
      (Set.Icc 0 T) t := by
    simpa using
      (differentiableWithinAt_fun_id (s := Set.Icc 0 T) (x := t)).const_mul epsilon
  have hderiv_linear : derivWithin (fun s => epsilon * s)
      (Set.Icc 0 T) t = epsilon := by
    rw [derivWithin_const_mul epsilon (d := fun s : Real => s)
      (s := Set.Icc 0 T) (x := t) differentiableWithinAt_id]
    rw [derivWithin_id' (s := Set.Icc 0 T) (x := t) huniq]
    ring
  rw [derivWithin_fun_add hw hlinear, hderiv_linear]

omit hI in
theorem strict_barrier_on_compact_manifold_with_boundary
    [CompactSpace M]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real)
    (X : Real → (x : M) → TangentSpace I x)
    (w : Real → M → Real)
    (hw_cont : ContinuousOn (fun p : Real × M => w p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hw0 : ∀ x : M, 0 ≤ w 0 x)
    (hw_boundary : ∀ t ∈ Set.Icc 0 T, ∀ p : BoundaryManifold I M,
      0 ≤ w t (p : M))
    (hw_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      DifferentiableWithinAt Real (fun s => w s x) (Set.Icc 0 T) t)
    (hw_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDifferentiableAt I 𝓘(Real, Real) (w t) x)
    (hw_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (w t) y) x)
    (hnegative : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      w t x < 0 →
        0 ≤ parabolicOperatorWithDrift (I := I) G T X w t x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ w t x := by
  apply strict_barrier_on_compact_manifold_interior_region
    (I := I) G T X w (I.interior M)
    (I.isOpen_interior (M := M) (n := ∞) (by simp)) Set.Subset.rfl
    hw_cont hw0
  · intro t ht x hx
    rcases I.isInteriorPoint_or_isBoundaryPoint x with hxint | hxbdy
    · exact (hx hxint).elim
    · exact hw_boundary t ht ⟨x, hxbdy⟩
  · exact hw_time
  · exact hw_mdiff
  · exact hw_grad
  · exact hnegative

end Barrier

private theorem boundaryHopf_deriv_nonneg_at_right_endpoint
    {f : Real → Real} {a d : Real} (ha : 0 < a)
    (hmin : IsMinOn f (Set.Icc 0 a) 0)
    (hderiv : HasDerivWithinAt f d (Set.Ici 0) 0) :
    0 ≤ d := by
  have hdir : a - 0 ∈ posTangentConeAt (Set.Icc 0 a) 0 := by
    have hseg : segment Real 0 a ⊆ Set.Icc 0 a := by
      rw [segment_eq_Icc ha.le]
    exact sub_mem_posTangentConeAt_of_segment_subset hseg
  have hnonneg : 0 ≤
      (fderivWithin Real f (Set.Icc 0 a) 0 : Real →L[Real] Real) (a - 0) :=
    hmin.isLocalMinOn.fderivWithin_nonneg hdir
  have huniq : UniqueDiffWithinAt Real (Set.Icc 0 a) 0 :=
    (uniqueDiffOn_Icc ha).uniqueDiffWithinAt (left_mem_Icc.mpr ha.le)
  have hderivWithin : derivWithin f (Set.Icc 0 a) 0 = d := by
    exact (hderiv.mono (s := Set.Icc 0 a) fun _ hx => hx.1).derivWithin huniq
  have hlin :
      (fderivWithin Real f (Set.Icc 0 a) 0 : Real →L[Real] Real) (a - 0) =
        (a - 0) * derivWithin f (Set.Icc 0 a) 0 := by
    rw [← fderivWithin_derivWithin (f := f) (s := Set.Icc 0 a) (x := 0)]
    simpa [smul_eq_mul] using
      ((fderivWithin Real f (Set.Icc 0 a) 0 : Real →L[Real] Real).map_smul
        (a - 0) (1 : Real))
  rw [hlin, hderivWithin] at hnonneg
  exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hnonneg) ha

section BoundaryPoint

variable [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [hI : HasSmoothBoundary E H I] [IsManifold I ∞ M]

theorem scalar_hopf_boundary_point_of_barrier_with_boundary
    [CompactSpace M]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (hT : 0 ≤ T)
    (X : Real → (x : M) → TangentSpace I x)
    (u v : Real → M → Real)
    (hcont : ContinuousOn (fun q : Real × M => u q.1 q.2 - v q.1 q.2)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hinit : ∀ x : M, 0 ≤ u 0 x - v 0 x)
    (hboundary : ∀ t ∈ Set.Icc 0 T, ∀ q : BoundaryManifold I M,
      0 ≤ u t (q : M) - v t (q : M))
    (htime : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      DifferentiableWithinAt Real (fun s => u s x - v s x) (Set.Icc 0 T) t)
    (hmdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDifferentiableAt I 𝓘(Real, Real) (fun y => u t y - v t y) x)
    (hgrad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t)
        (fun z => u t z - v t z) y) x)
    (hoperator : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      u t x - v t x < 0 → 0 ≤
        parabolicOperatorWithDrift (I := I) G T X
          (fun s y => u s y - v s y) t x)
    {p : BoundaryManifold I M}
    (heq : u T (p : M) = v T (p : M))
    (hu_mdiff : MDifferentiableAt I 𝓘(Real, Real) (u T) (p : M))
    (hv_mdiff : MDifferentiableAt I 𝓘(Real, Real) (v T) (p : M))
    (hv_inward : 0 < (G.metric T).inner (p : M)
      (gradientFun (I := I) (G.metric T) (v T) (p : M))
      (inwardCoord (M := M) p))
    (hmin : IsLocalMin
      (fun q : BoundaryManifold I M => u T (q : M)) p) :
    outwardNormalDerivative (E := E) (H := H) (I := I) (M := M)
      (G.metric T) (u T) p < 0 := by
  obtain ⟨gamma, hgamma0, hgamma_mdiff, hgamma_velocity, a, ha, _⟩ :=
    exists_inward_curve (I := I) (M := M) p
  have hu_deriv : HasDerivWithinAt (fun s => u T (gamma s))
      ((G.metric T).inner (p : M)
        (gradientFun (I := I) (G.metric T) (u T) (p : M))
        (inwardCoord (M := M) p)) (Set.Ici 0) 0 := by
    have hcurve := boundaryHopf_hasDerivWithinAt_comp_mfderivWithin
      (I := I) (u T) gamma (Set.Ici 0) 0
      (by simpa [hgamma0] using hu_mdiff) hgamma_mdiff
    rw [hgamma0] at hcurve
    convert hcurve using 1
    change (G.metric T).inner (p : M)
        (gradientFun (I := I) (G.metric T) (u T) (p : M))
        (inwardCoord (M := M) p) =
      mfderiv I 𝓘(Real, Real) (u T) (p : M)
        (mfderivWithin 𝓘(Real, Real) I gamma (Set.Ici 0) 0 1)
    rw [inner_gradientFun]
    exact congrArg (mfderiv I 𝓘(Real, Real) (u T) (p : M))
      hgamma_velocity.symm
  have hv_deriv : HasDerivWithinAt (fun s => v T (gamma s))
      ((G.metric T).inner (p : M)
        (gradientFun (I := I) (G.metric T) (v T) (p : M))
        (inwardCoord (M := M) p)) (Set.Ici 0) 0 := by
    have hcurve := boundaryHopf_hasDerivWithinAt_comp_mfderivWithin
      (I := I) (v T) gamma (Set.Ici 0) 0
      (by simpa [hgamma0] using hv_mdiff) hgamma_mdiff
    rw [hgamma0] at hcurve
    convert hcurve using 1
    change (G.metric T).inner (p : M)
        (gradientFun (I := I) (G.metric T) (v T) (p : M))
        (inwardCoord (M := M) p) =
      mfderiv I 𝓘(Real, Real) (v T) (p : M)
        (mfderivWithin 𝓘(Real, Real) I gamma (Set.Ici 0) 0 1)
    rw [inner_gradientFun]
    exact congrArg (mfderiv I 𝓘(Real, Real) (v T) (p : M))
      hgamma_velocity.symm
  let w : Real → M → Real := fun t x => u t x - v t x
  have hw_nonneg := strict_barrier_on_compact_manifold_with_boundary
    (I := I) G T X w hcont hinit hboundary htime hmdiff hgrad hoperator
  let f : Real → Real := fun s => u T (gamma s) - v T (gamma s)
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [hgamma0, heq, sub_self]
  have hf_nonneg : ∀ s ∈ Set.Icc 0 a, 0 ≤ f s := by
    intro s hs
    exact hw_nonneg T ⟨hT, le_rfl⟩ (gamma s)
  have hfmin : IsMinOn f (Set.Icc 0 a) 0 := by
    intro s hs
    rw [hf0]
    exact hf_nonneg s hs
  have hfderiv : HasDerivWithinAt f
      ((G.metric T).inner (p : M)
        (gradientFun (I := I) (G.metric T) (u T) (p : M))
        (inwardCoord (M := M) p) -
      (G.metric T).inner (p : M)
        (gradientFun (I := I) (G.metric T) (v T) (p : M))
        (inwardCoord (M := M) p)) (Set.Ici 0) 0 :=
    hu_deriv.sub hv_deriv
  have hdiff := boundaryHopf_deriv_nonneg_at_right_endpoint ha hfmin hfderiv
  have hinward : 0 < (G.metric T).inner (p : M)
      (gradientFun (I := I) (G.metric T) (u T) (p : M))
      (inwardCoord (M := M) p) := by
    linarith [hv_inward]
  exact
    outwardNormalDerivative_neg_of_inner_gradient_inwardCoord_pos_at_local_min
      (E := E) (H := H) (I := I) (M := M)
      (G.metric T) hmin hu_mdiff hinward

end BoundaryPoint

end

end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Hopf/ManifoldBoundary.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/InitialData.lean ======
section


set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem scalar_heat_positive_of_initial_point
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {T : Real} (hT : 0 < T)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_space : ∀ t ∈ Set.Icc 0 T, 0 < t →
      ContMDiff I 𝓘(Real, Real) ∞ (u t))
    (hu_super : ∀ (t : Real) (ht : t ∈ Set.Icc 0 T) (htpos : 0 < t)
      (x : M),
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x)
    {c : M} (hc : 0 < u 0 c) :
    ∀ y : M, 0 < u T y := by
  let τ : Real := T / 2
  have hτ : 0 < τ := by
    dsimp [τ]
    linarith
  have hτT : τ ≤ T := by
    dsimp [τ]
    linarith
  have hτmem : τ ∈ Set.Icc (0 : Real) T := ⟨hτ.le, hτT⟩
  have hu_contτ : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) τ) := by
    apply hu_cont.mono
    intro p hp
    rw [spacetimeSlab] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hτT⟩, hp.2⟩
  have hu_nonnegτ : ∀ t ∈ Set.Icc 0 τ, ∀ x : M, 0 ≤ u t x := by
    intro t ht x
    exact hu_nonneg t ⟨ht.1, ht.2.trans hτT⟩ x
  have hu_timeτ : ∀ t ∈ Set.Icc 0 τ, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 τ) t := by
    intro t ht htpos x
    exact (hu_time t ⟨ht.1, ht.2.trans hτT⟩ htpos x).mono
      (Set.Icc_subset_Icc_right hτT)
  have hu_spaceτ : ∀ t ∈ Set.Icc 0 τ, 0 < t →
      ContMDiff I 𝓘(Real, Real) ∞ (u t) := by
    intro t ht htpos
    exact hu_space t ⟨ht.1, ht.2.trans hτT⟩ htpos
  have hu_superτ : ∀ (t : Real) (ht : t ∈ Set.Icc 0 τ) (htpos : 0 < t)
      (x : M),
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 τ) t -
        ΔG (I := I) g ⟨u t, hu_spaceτ t ht htpos⟩ x := by
    intro t ht htpos x
    have htT : t ∈ Set.Icc (0 : Real) T := ⟨ht.1, ht.2.trans hτT⟩
    have hderiv : derivWithin (fun s => u s x) (Set.Icc 0 τ) t =
        derivWithin (fun s => u s x) (Set.Icc 0 T) t := by
      exact derivWithin_subset (Set.Icc_subset_Icc le_rfl hτT)
        ((uniqueDiffOn_Icc hτ).uniqueDiffWithinAt ht)
        (hu_time t htT htpos x)
    rw [hderiv]
    simpa using hu_super t htT htpos x
  have hτzero : ∃ x : M, 0 < u τ x := by
    by_contra hnot
    have hzero : ∀ x : M, u τ x = 0 := by
      intro x
      have hle : u τ x ≤ 0 := le_of_not_gt (fun hx => hnot ⟨x, hx⟩)
      exact le_antisymm hle (hu_nonnegτ τ ⟨hτ.le, le_rfl⟩ x)
    have hpast := scalar_strong_maximum_principle_fixed_metric (I := I)
      g hτ u hu_contτ hu_nonnegτ hu_timeτ hu_spaceτ hu_superτ
      (y := c) (hzero c)
    have hczero : u 0 c = 0 := hpast 0 ⟨le_rfl, hτ.le⟩ c
    linarith
  obtain ⟨xτ, hxτ⟩ := hτzero
  intro y
  exact scalar_strong_maximum_principle_fixed_metric_positive (I := I)
    g hT u hu_cont hu_nonneg hu_time hu_space hu_super hτmem hxτ y

section Dirichlet

theorem scalar_dirichlet_solution_nonnegative
    [CompactSpace M]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real)
    (X : Real → (x : M) → TangentSpace I x)
    (a : Real) (ha : 0 ≤ a)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_initial : ∀ x : M, 0 ≤ u 0 x)
    (hu_boundary : ∀ t ∈ Set.Icc 0 T, ∀ p : BoundaryManifold I M,
      u t (p : M) = 0)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_equation : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      parabolicOperatorWithDrift (I := I) G T X u t x = -a * u t x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x := by
  apply strict_barrier_on_compact_manifold_with_boundary
    (I := I) G T X u hu_cont hu_initial
  · intro t ht p
    rw [hu_boundary t ht p]
  · exact hu_time
  · exact hu_mdiff
  · exact hu_grad
  · intro t ht htpos x hx hneg
    rw [hu_equation t ht htpos x hx]
    simpa only [mul_neg, neg_mul] using
      mul_nonneg ha (neg_nonneg.mpr hneg.le)

theorem scalar_dirichlet_solution_lower_bound_of_spatial_barrier
    [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (a : Real) (ha : 0 ≤ a)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_boundary : ∀ t ∈ Set.Icc 0 T, ∀ p : BoundaryManifold I M,
      u t (p : M) = 0)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_equation : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      parabolicOperatorWithDrift (I := I) G T X u t x = -a * u t x)
    (b : M → Real) (hb : ContMDiff I 𝓘(Real, Real) ∞ b)
    (hb_initial : ∀ x : M, b x ≤ u 0 x)
    (hb_boundary : ∀ p : BoundaryManifold I M, b (p : M) ≤ 0)
    (C : Real)
    (hb_heat : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ I.interior M, 0 < b x →
      -C * b x ≤ heatOperatorWithDrift (I := I) G t (X t) b x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      Real.exp (-(a + C) * t) * b x ≤ u t x := by
  let v : Real → M → Real := fun t x => Real.exp (-(a + C) * t) * b x
  let w : Real → M → Real := fun t x => u t x - v t x
  have hv_cont : ContinuousOn (fun p : Real × M => v p.1 p.2)
      (spacetimeSlab (M := M) T) := by
    have hexp : Continuous (fun p : Real × M => Real.exp (-(a + C) * p.1)) := by
      fun_prop
    have hbcomp : Continuous (fun p : Real × M => b p.2) :=
      hb.continuous.comp continuous_snd
    change ContinuousOn
      ((fun p : Real × M => Real.exp (-(a + C) * p.1)) * fun p => b p.2)
        (spacetimeSlab (M := M) T)
    exact (hexp.mul hbcomp).continuousOn
  have hw_cont : ContinuousOn (fun p : Real × M => w p.1 p.2)
      (spacetimeSlab (M := M) T) := hu_cont.sub hv_cont
  have hw0 : ∀ x : M, 0 ≤ w 0 x := by
    intro x
    simpa [w, v] using sub_nonneg.mpr (hb_initial x)
  have hw_boundary : ∀ t ∈ Set.Icc 0 T, ∀ p : BoundaryManifold I M,
      0 ≤ w t (p : M) := by
    intro t ht p
    change 0 ≤ u t (p : M) - Real.exp (-(a + C) * t) * b (p : M)
    rw [hu_boundary t ht p, zero_sub]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos _).le (hb_boundary p))
  have hv_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => v s x) (Set.Icc 0 T) t := by
    intro t ht htpos x
    exact (by fun_prop : DifferentiableAt Real (fun s => v s x) t).differentiableWithinAt
  have hv_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (v t) x := by
    intro t ht htpos x
    exact (contMDiff_const.mul hb).mdifferentiable (by simp) x
  have hv_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (v t) y) x := by
    intro t ht htpos x
    exact gradientFun_mdiffAt (I := I) (G.metric t) (contMDiff_const.mul hb) x
  have hv_operator : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      0 < b x →
        parabolicOperatorWithDrift (I := I) G T X v t x ≤ -a * v t x := by
    intro t ht htpos x hx hbx
    let btime : Real → M → Real := fun _ y => b y
    have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t :=
      (uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht
    have hbtime_time : DifferentiableWithinAt Real
        (fun s => btime s x) (Set.Icc 0 T) t := differentiableWithinAt_const _
    have hbtime_space : ∀ y : M,
        MDifferentiableAt I 𝓘(Real, Real) (btime t) y := by
      intro y
      exact hb.mdifferentiable (by simp) y
    have hbtime_grad : MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (btime t) y) x :=
      gradientFun_mdiffAt (I := I) (G.metric t) hb x
    have hscale : DifferentiableWithinAt Real
        (fun s => Real.exp (-(a + C) * s)) (Set.Icc 0 T) t := by
      fun_prop
    have hbase : parabolicOperatorWithDrift (I := I) G T X btime t x =
        -heatOperatorWithDrift (I := I) G t (X t) b x := by
      unfold parabolicOperatorWithDrift
      have hderiv : derivWithin (fun _s : Real => b x) (Set.Icc 0 T) t = 0 :=
        (hasDerivWithinAt_const (x := t) (s := Set.Icc 0 T) (c := b x)).derivWithin huniq
      rw [hderiv, zero_sub]
    have hrescale := parabolic_exp_rescale_identity (I := I)
      G T (a + C) X btime t huniq hbtime_space x hbtime_grad hbtime_time hscale
    change parabolicOperatorWithDrift (I := I) G T X v t x ≤ -a * v t x
    change parabolicOperatorWithDrift (I := I) G T X
        (fun s y => Real.exp (-(a + C) * s) * btime s y) t x ≤
      -a * (Real.exp (-(a + C) * t) * b x)
    rw [hrescale, hbase]
    have hheat := hb_heat t ht x hx hbx
    nlinarith [Real.exp_pos (-(a + C) * t)]
  have hw_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      DifferentiableWithinAt Real (fun s => w s x) (Set.Icc 0 T) t := by
    intro t ht htpos x hx
    exact (hu_time t ht htpos x hx).sub (hv_time t ht htpos x)
  have hw_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDifferentiableAt I 𝓘(Real, Real) (w t) x := by
    intro t ht htpos x hx
    exact (hu_mdiff t ht htpos x hx).sub (hv_mdiff t ht htpos x)
  have hw_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (w t) y) x := by
    intro t ht htpos x hx
    have hgrad_eq :
        (fun y : M => gradientFun (I := I) (G.metric t) (w t) y) =ᶠ[nhds x]
          fun y : M => gradientFun (I := I) (G.metric t) (u t) y -
            gradientFun (I := I) (G.metric t) (v t) y := by
      filter_upwards [
        (I.isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds hx] with y hy
      exact gradientFun_sub (I := I) (G.metric t)
        (hu_mdiff t ht htpos y hy) (hv_mdiff t ht htpos y)
    have hgrad_total :
        (T% fun y : M => gradientFun (I := I) (G.metric t) (w t) y) =ᶠ[nhds x]
          (T% fun y : M => gradientFun (I := I) (G.metric t) (u t) y -
            gradientFun (I := I) (G.metric t) (v t) y) := by
      filter_upwards [hgrad_eq] with y hy
      rw [hy]
    exact (mdifferentiableAt_sub_section
      (hu_grad t ht htpos x hx) (hv_grad t ht htpos x)).congr_of_eventuallyEq hgrad_total
  have hnegative : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      w t x < 0 → 0 ≤ parabolicOperatorWithDrift (I := I) G T X w t x := by
    intro t ht htpos x hx hwneg
    have hu_space : ∀ᶠ y in nhds x,
        MDifferentiableAt I 𝓘(Real, Real) (u t) y := by
      filter_upwards [
        (I.isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds hx] with y hy
      exact hu_mdiff t ht htpos y hy
    have hv_space : ∀ᶠ y in nhds x,
        MDifferentiableAt I 𝓘(Real, Real) (v t) y :=
      Filter.Eventually.of_forall (hv_mdiff t ht htpos)
    have hsub := parabolic_sub_nhds (I := I) (G := G) T X u v t x
      (hu_time t ht htpos x hx) (hv_time t ht htpos x)
      hu_space hv_space (hu_grad t ht htpos x hx) (hv_grad t ht htpos x)
    change parabolicOperatorWithDrift (I := I) G T X w t x = _ at hsub
    rw [hsub, hu_equation t ht htpos x hx]
    have hbx : 0 < b x := by
      have hu0 := hu_nonneg t ht x
      change u t x - Real.exp (-(a + C) * t) * b x < 0 at hwneg
      by_contra hnot
      have hb0 : b x ≤ 0 := le_of_not_gt hnot
      have hscaled : Real.exp (-(a + C) * t) * b x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hb0
      linarith
    have hvP := hv_operator t ht htpos x hx hbx
    have hnonneg : 0 ≤ -a * w t x :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha) hwneg.le
    change 0 ≤ -a * (u t x - v t x) at hnonneg
    linarith
  have hw_nonneg := strict_barrier_on_compact_manifold_with_boundary
    (I := I) G T X w hw_cont hw0 hw_boundary hw_time hw_mdiff hw_grad hnegative
  intro t ht x
  have h := hw_nonneg t ht x
  change 0 ≤ u t x - Real.exp (-(a + C) * t) * b x at h
  exact sub_nonneg.mp h

private theorem parabolic_exp_rescale_identity_at
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T L : Real) (X : Real → (x : M) → TangentSpace I x)
    (v : Real → M → Real) (t : Real) {x : M}
    (huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t)
    (hv_space : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) (v t) y)
    (hv_grad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) (v t) y) x)
    (hv_time : DifferentiableWithinAt Real (fun s => v s x)
      (Set.Icc 0 T) t)
    (hscale : DifferentiableWithinAt Real
      (fun s : Real => Real.exp (-L * s)) (Set.Icc 0 T) t) :
    parabolicOperatorWithDrift (I := I) G T X
        (fun s y => Real.exp (-L * s) * v s y) t x =
      Real.exp (-L * t) *
        (parabolicOperatorWithDrift (I := I) G T X v t x - L * v t x) := by
  have hlinear_diff : DifferentiableWithinAt Real
      (fun s : Real => -L * s) (Set.Icc 0 T) t := by
    simpa using
      (differentiableWithinAt_fun_id (𝕜 := Real)
        (s := Set.Icc 0 T) (x := t)).const_mul (-L)
  have hlinear_deriv :
      derivWithin (fun s : Real => -L * s) (Set.Icc 0 T) t = -L := by
    have hid : derivWithin (fun s : Real => s) (Set.Icc 0 T) t = 1 :=
      derivWithin_id' (𝕜 := Real) (s := Set.Icc 0 T) (x := t) huniq
    rw [derivWithin_const_mul (-L)
      (d := fun s : Real => s) (s := Set.Icc 0 T) (x := t)
      differentiableWithinAt_id, hid]
    ring
  have hscale_deriv :
      derivWithin (fun s : Real => Real.exp (-L * s)) (Set.Icc 0 T) t =
        -L * Real.exp (-L * t) := by
    rw [derivWithin_exp hlinear_diff huniq, hlinear_deriv]
    ring
  have htime :
      derivWithin (fun s : Real => Real.exp (-L * s) * v s x)
          (Set.Icc 0 T) t =
        (-L * Real.exp (-L * t)) * v t x +
          Real.exp (-L * t) *
            derivWithin (fun s : Real => v s x) (Set.Icc 0 T) t := by
    rw [derivWithin_fun_mul hscale hv_time, hscale_deriv]
  have hheat :
      heatOperatorWithDrift (I := I) G t (X t)
          (fun y : M => Real.exp (-L * t) * v t y) x =
        Real.exp (-L * t) *
          heatOperatorWithDrift (I := I) G t (X t) (v t) x := by
    have hlap := laplacian_smul_at (I := I) (G.connection t) (G.metric t)
      (Real.exp (-L * t)) hv_space hv_grad
    change laplacian (I := I) (G.connection t) (G.metric t)
        (fun y : M => Real.exp (-L * t) * v t y) x =
      Real.exp (-L * t) *
        laplacian (I := I) (G.connection t) (G.metric t) (v t) x at hlap
    have hdrift := driftTerm_const_smul (I := I) G t (X t)
      (Real.exp (-L * t)) hv_space.self_of_nhds
    change driftTerm (I := I) G t (X t)
        (fun y : M => Real.exp (-L * t) * v t y) x =
      Real.exp (-L * t) * driftTerm (I := I) G t (X t) (v t) x at hdrift
    unfold heatOperatorWithDrift laplacianAt
    rw [hlap, hdrift]
    ring
  unfold parabolicOperatorWithDrift
  rw [htime, hheat]
  ring

private theorem scalar_dirichlet_solution_positive_at_terminal_time_of_positive_point
    [T2Space M] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) T))
    (hheat_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (spacetimeSlab (M := M) T))
    (a : Real) (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_equation : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      parabolicOperatorWithDrift (I := I) G T X u t x = -a * u t x)
    (hinterior_conn : IsPreconnected (I.interior M))
    {c : M} (hcint : c ∈ I.interior M) (hc : 0 < u T c)
    (y : M) (hyint : y ∈ I.interior M) :
    0 < u T y := by
  let z : Real → M → Real := fun t x => Real.exp (-(-a) * t) * u t x
  have hz_cont : ContinuousOn (fun p : Real × M => z p.1 p.2)
      (spacetimeSlab (M := M) T) := by
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst)).continuousOn.mul hu_cont
  have hz_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ z t x := by
    intro t ht x
    exact mul_nonneg (Real.exp_pos _).le (hu_nonneg t ht x)
  have hz_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      DifferentiableWithinAt Real (fun s => z s x) (Set.Icc 0 T) t := by
    intro t ht htpos x hx
    have hscale : DifferentiableWithinAt Real
        (fun s : Real => Real.exp (-(-a) * s)) (Set.Icc 0 T) t :=
      (((differentiableAt_const (-(-a))).mul differentiableAt_id).exp
        (x := t)).differentiableWithinAt
    exact hscale.mul (hu_time t ht htpos x hx)
  have hz_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDifferentiableAt I 𝓘(Real, Real) (z t) x := by
    intro t ht htpos x hx
    exact (hu_mdiff t ht htpos x hx).const_smul (Real.exp (-(-a) * t))
  have hz_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (z t) y) x := by
    intro t ht htpos x hx
    have hu_space : ∀ᶠ y in nhds x,
        MDifferentiableAt I 𝓘(Real, Real) (u t) y := by
      filter_upwards [
        (I.isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds hx] with y hy
      exact hu_mdiff t ht htpos y hy
    have hgrad_eq :
        (T% fun y : M => gradientFun (I := I) (G.metric t) (z t) y) =ᶠ[nhds x]
          (T% fun y : M => Real.exp (-(-a) * t) •
            gradientFun (I := I) (G.metric t) (u t) y) := by
      filter_upwards [hu_space] with y hy
      apply congrArg (fun q =>
        (⟨y, q⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      change gradientFun (I := I) (G.metric t)
        (Real.exp (-(-a) * t) • u t) y = _
      exact gradientFun_const_smul (I := I) (G.metric t)
        (Real.exp (-(-a) * t)) hy
    exact (mdifferentiableAt_const.smul_section
      (hu_grad t ht htpos x hx)).congr_of_eventuallyEq hgrad_eq
  have hz_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X z t x := by
    intro t ht htpos x hx
    have hu_space : ∀ᶠ y in nhds x,
        MDifferentiableAt I 𝓘(Real, Real) (u t) y := by
      filter_upwards [
        (I.isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds hx] with y hy
      exact hu_mdiff t ht htpos y hy
    have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t :=
      (uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht
    have hscale : DifferentiableWithinAt Real
        (fun s : Real => Real.exp (-(-a) * s)) (Set.Icc 0 T) t :=
      (((differentiableAt_const (-(-a))).mul differentiableAt_id).exp
        (x := t)).differentiableWithinAt
    have hrescale :
        parabolicOperatorWithDrift (I := I) G T X z t x =
          Real.exp (-(-a) * t) *
            (parabolicOperatorWithDrift (I := I) G T X u t x - (-a) * u t x) := by
      simpa only [z] using parabolic_exp_rescale_identity_at (I := I)
        G T (-a) X u t huniq hu_space (hu_grad t ht htpos x hx)
          (hu_time t ht htpos x hx) hscale
    rw [hrescale, hu_equation t ht htpos x hx]
    ring_nf
    exact le_rfl
  have hzc : 0 < z T c := mul_pos (Real.exp_pos _) hc
  have hzy :=
    scalar_strong_maximum_principle_time_dependent_metric_with_drift_spatial_interior_region
      (I := I) G hT X hgrad_cont hheat_cont z (I.interior M)
      (I.isOpen_interior (M := M) (n := ∞) (by simp)) (fun _ h => h)
      hinterior_conn hz_cont hz_nonneg hz_time hz_mdiff hz_grad hz_super
      hcint hzc y hyint
  change 0 < Real.exp (-(-a) * T) * u T y at hzy
  rcases mul_pos_iff.mp hzy with h | h
  · exact h.2
  · exact (not_lt_of_ge (Real.exp_pos _).le h.1).elim

private theorem scalar_dirichlet_solution_positive_at_terminal_time_of_initial_point
    [T2Space M] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) T))
    (hheat_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (spacetimeSlab (M := M) T))
    (a : Real) (ha : 0 ≤ a)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_initial : ∀ x : M, 0 ≤ u 0 x)
    (hu_boundary : ∀ t ∈ Set.Icc 0 T, ∀ p : BoundaryManifold I M,
      u t (p : M) = 0)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_equation : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      parabolicOperatorWithDrift (I := I) G T X u t x = -a * u t x)
    (hinterior_conn : IsPreconnected (I.interior M))
    {c : M} (hcint : c ∈ I.interior M) (hc : 0 < u 0 c)
    (y : M) (hyint : y ∈ I.interior M) :
    0 < u T y := by
  have hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x :=
    scalar_dirichlet_solution_nonnegative (I := I) G T X a ha u hu_cont
      hu_initial hu_boundary hu_time hu_mdiff hu_grad hu_equation
  have hu0_cont : Continuous (u 0) := by
    rw [← continuousOn_univ]
    have hmap : Set.MapsTo (fun x : M => (0, x)) Set.univ
        (spacetimeSlab (M := M) T) := by
      intro x hx
      exact ⟨⟨le_rfl, hT.le⟩, Set.mem_univ x⟩
    change ContinuousOn
      ((fun p : Real × M => u p.1 p.2) ∘ fun x : M => (0, x)) Set.univ
    exact hu_cont.comp (by fun_prop) hmap
  let epsilon : Real := u 0 c / 2
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    linarith
  let V : Set M := {x : M | epsilon < u 0 x} ∩ I.interior M
  have hVopen : IsOpen V :=
    (isOpen_lt continuous_const hu0_cont).inter
      (I.isOpen_interior (M := M) (n := ∞) (by simp))
  have hV : V ∈ nhds c := by
    apply hVopen.mem_nhds
    exact ⟨by dsimp [epsilon]; linarith, hcint⟩
  obtain ⟨b, C, hb, hbc, hb_lt, hb_pos_mem, -, hb_heat⟩ :=
    exists_spatial_barrier_positive_at (I := I) G hT X hgrad_cont hheat_cont
      hV hepsilon
  have hb_initial : ∀ x : M, b x ≤ u 0 x := by
    intro x
    by_cases hbx : 0 < b x
    · have hxV := hb_pos_mem x hbx
      have hblt := hb_lt x
      exact hblt.le.trans hxV.1.le
    · exact (le_of_not_gt hbx).trans (hu_initial x)
  have hb_boundary : ∀ p : BoundaryManifold I M, b (p : M) ≤ 0 := by
    intro p
    by_contra hnot
    have hbp : 0 < b (p : M) := lt_of_not_ge hnot
    have hpV := hb_pos_mem (p : M) hbp
    exact (Set.disjoint_left.1 I.disjoint_interior_boundary) hpV.2 p.2
  have hlower := scalar_dirichlet_solution_lower_bound_of_spatial_barrier
    (I := I) G hT X a ha u hu_cont hu_nonneg hu_boundary hu_time hu_mdiff
      hu_grad hu_equation b hb hb_initial hb_boundary C
      (fun t ht x hx hbx => hb_heat t ht x hbx)
  have hcT : 0 < u T c := by
    exact (mul_pos (Real.exp_pos _) hbc).trans_le
      (hlower T ⟨hT.le, le_rfl⟩ c)
  exact scalar_dirichlet_solution_positive_at_terminal_time_of_positive_point
    (I := I) G hT X hgrad_cont hheat_cont a u hu_cont hu_nonneg hu_time
      hu_mdiff hu_grad hu_equation hinterior_conn hcint hcT y hyint

theorem scalar_dirichlet_solution_positive_of_initial_point
    [T2Space M] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real)
    (X : Real → (x : M) → TangentSpace I x)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) T))
    (hheat_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (spacetimeSlab (M := M) T))
    (a : Real) (ha : 0 ≤ a)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_initial : ∀ x : M, 0 ≤ u 0 x)
    (hu_boundary : ∀ t ∈ Set.Icc 0 T, ∀ p : BoundaryManifold I M,
      u t (p : M) = 0)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_equation : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      parabolicOperatorWithDrift (I := I) G T X u t x = -a * u t x)
    (hinterior_conn : IsPreconnected (I.interior M))
    {c : M} (hcint : c ∈ I.interior M) (hc : 0 < u 0 c) :
    ∀ t ∈ Set.Ioc 0 T, ∀ y ∈ I.interior M, 0 < u t y := by
  intro t ht y hyint
  have hsub : Set.Icc (0 : Real) t ⊆ Set.Icc 0 T :=
    Set.Icc_subset_Icc_right ht.2
  have hgrad_cont_t : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) t) := by
    intro rho hrho
    exact (hgrad_cont rho hrho).mono fun p hp =>
      ⟨hsub hp.1, hp.2⟩
  have hheat_cont_t : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (spacetimeSlab (M := M) t) := by
    intro rho hrho
    exact (hheat_cont rho hrho).mono fun p hp =>
      ⟨hsub hp.1, hp.2⟩
  have hu_cont_t : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) t) :=
    hu_cont.mono fun p hp => ⟨hsub hp.1, hp.2⟩
  have hu_boundary_t : ∀ s ∈ Set.Icc 0 t, ∀ p : BoundaryManifold I M,
      u s (p : M) = 0 := by
    intro s hs p
    exact hu_boundary s (hsub hs) p
  have hu_time_t : ∀ s ∈ Set.Icc 0 t, 0 < s → ∀ x ∈ I.interior M,
      DifferentiableWithinAt Real (fun r => u r x) (Set.Icc 0 t) s := by
    intro s hs hspos x hx
    exact (hu_time s (hsub hs) hspos x hx).mono hsub
  have hu_mdiff_t : ∀ s ∈ Set.Icc 0 t, 0 < s → ∀ x ∈ I.interior M,
      MDifferentiableAt I 𝓘(Real, Real) (u s) x := by
    intro s hs hspos x hx
    exact hu_mdiff s (hsub hs) hspos x hx
  have hu_grad_t : ∀ s ∈ Set.Icc 0 t, 0 < s → ∀ x ∈ I.interior M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric s) (u s) y) x := by
    intro s hs hspos x hx
    exact hu_grad s (hsub hs) hspos x hx
  have hu_equation_t : ∀ s ∈ Set.Icc 0 t, 0 < s → ∀ x ∈ I.interior M,
      parabolicOperatorWithDrift (I := I) G t X u s x = -a * u s x := by
    intro s hs hspos x hx
    have hderiv : derivWithin (fun r => u r x) (Set.Icc 0 t) s =
        derivWithin (fun r => u r x) (Set.Icc 0 T) s :=
      derivWithin_subset hsub
        ((uniqueDiffOn_Icc ht.1).uniqueDiffWithinAt hs)
        (hu_time s (hsub hs) hspos x hx)
    unfold parabolicOperatorWithDrift
    rw [hderiv]
    exact hu_equation s (hsub hs) hspos x hx
  exact scalar_dirichlet_solution_positive_at_terminal_time_of_initial_point
    (I := I) G ht.1 X hgrad_cont_t hheat_cont_t a ha u hu_cont_t
      hu_initial hu_boundary_t hu_time_t hu_mdiff_t hu_grad_t hu_equation_t
      hinterior_conn hcint hc y hyint

def IsLocalScalarDirichletSolution
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (X : Real → (x : M) → TangentSpace I x)
    (s t c : Real) (Kset : Set M) (f₀ : M → Real) (f : Real → M → Real) : Prop :=
  ContinuousOn (fun p : Real × M ↦ f p.1 p.2) (Set.Icc s t ×ˢ Kset) ∧
    (∀ z ∈ Kset, f s z = f₀ z) ∧
    (∀ q ∈ Set.Icc s t, ∀ z ∈ frontier Kset, f q z = 0) ∧
    (∀ q ∈ Set.Ioc s t, ∀ z ∈ interior Kset, 0 < f q z) ∧
    (∀ q ∈ Set.Ioc s t, ∀ z ∈ interior Kset,
      DifferentiableAt Real (fun r ↦ f r z) q) ∧
    (∀ q ∈ Set.Ioc s t, ∀ z ∈ interior Kset,
      MDifferentiableAt I 𝓘(Real, Real) (f q) z) ∧
    (∀ q ∈ Set.Ioc s t, ∀ z ∈ interior Kset,
      MDiffAt (T% fun w : M ↦ gradientFun (I := I) (G.metric q) (f q) w) z) ∧
    ∀ q ∈ Set.Ioc s t, ∀ z ∈ interior Kset,
      parabolicOperatorWithDrift (I := I) G T X f q z = -c * f q z

theorem IsLocalScalarDirichletSolution.nonnegative
    {G : MetricConnectionFamily (I := I) (M := M) Real}
    {T s t c : Real} {X : Real → (x : M) → TangentSpace I x}
    {Kset : Set M} {f₀ : M → Real} {f : Real → M → Real}
    (h : IsLocalScalarDirichletSolution (I := I) G T X s t c Kset f₀ f)
    (hf₀ : ∀ x ∈ Kset, 0 ≤ f₀ x) :
    ∀ q ∈ Set.Icc s t, ∀ x ∈ Kset, 0 ≤ f q x := by
  intro q hq x hx
  by_cases hqs : q = s
  · subst q
    rw [h.2.1 x hx]
    exact hf₀ x hx
  · by_cases hxi : x ∈ interior Kset
    · exact (h.2.2.2.1 q ⟨lt_of_le_of_ne hq.1 (Ne.symm hqs), hq.2⟩ x hxi).le
    · have hxf : x ∈ frontier Kset := ⟨subset_closure hx, hxi⟩
      rw [h.2.2.1 q hq x hxf]

theorem IsLocalScalarDirichletSolution.nonnegative_of_closure_interior
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T s t c : Real}
    (X : Real → (x : M) → TangentSpace I x)
    (Kset : Set M) (f₀ : M → Real) (f : Real → M → Real)
    (h : IsLocalScalarDirichletSolution (I := I) G T X s t c Kset f₀ f)
    (hK : Kset ⊆ closure (interior Kset)) :
    ∀ q ∈ Set.Ioc s t, ∀ x ∈ Kset, 0 ≤ f q x := by
  intro q hq x hx
  have hqIcc : q ∈ Set.Icc s t := ⟨le_of_lt hq.1, hq.2⟩
  have hcont_sp : ContinuousWithinAt
      (fun p : Real × M => f p.1 p.2)
      (Set.Icc s t ×ˢ Kset) (q, x) :=
    h.1.continuousWithinAt ⟨hqIcc, hx⟩
  have hphi : ContinuousAt (fun y : M => (q, y)) x :=
    continuousAt_const.prodMk continuousAt_id
  have hmap : Set.MapsTo (fun y : M => (q, y)) (interior Kset)
      (Set.Icc s t ×ˢ Kset) := by
    intro y hy
    exact ⟨hqIcc, interior_subset hy⟩
  have hcont_q : ContinuousWithinAt (fun y : M => f q y)
      (interior Kset) x := by
    have hc := hcont_sp.comp hphi.continuousWithinAt hmap
    change ContinuousWithinAt (fun y : M => f q y) (interior Kset) x at hc
    exact hc
  have hle := ContinuousWithinAt.closure_le (x := x) (hK hx)
    (continuousWithinAt_const : ContinuousWithinAt (fun _ : M => (0 : Real))
      (interior Kset) x) hcont_q
    (fun y hy => (h.2.2.2.1 q hq y hy).le)
  simpa using hle

theorem IsLocalScalarDirichletSolution.time_restrict
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T s t c : Real}
    (X : Real → (x : M) → TangentSpace I x)
    (Kset : Set M) (f₀ : M → Real) (f : Real → M → Real)
    (h : IsLocalScalarDirichletSolution (I := I) G T X s t c Kset f₀ f)
    {u : Real} (hu : u ∈ Set.Icc s t) :
    IsLocalScalarDirichletSolution (I := I) G T X s u c Kset f₀ f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply h.1.mono
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans hu.2⟩, hp.2⟩
  · intro z hz
    exact h.2.1 z hz
  · intro q hq z hz
    exact h.2.2.1 q ⟨hq.1, hq.2.trans hu.2⟩ z hz
  · intro q hq z hz
    exact h.2.2.2.1 q ⟨hq.1, hq.2.trans hu.2⟩ z hz
  · intro q hq z hz
    exact h.2.2.2.2.1 q ⟨hq.1, hq.2.trans hu.2⟩ z hz
  · intro q hq z hz
    exact h.2.2.2.2.2.1 q ⟨hq.1, hq.2.trans hu.2⟩ z hz
  · intro q hq z hz
    exact h.2.2.2.2.2.2.1 q ⟨hq.1, hq.2.trans hu.2⟩ z hz
  · intro q hq z hz
    exact h.2.2.2.2.2.2.2 q ⟨hq.1, hq.2.trans hu.2⟩ z hz

structure IsGlobalScalarDirichletSolution
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (X : Real → (x : M) → TangentSpace I x)
    (a : Real) (u : Real → M → Real) : Prop where
  continuous : ContinuousOn (fun p : Real × M ↦ u p.1 p.2)
    (Set.Icc 0 T ×ˢ Set.univ)
  boundary : ∀ q ∈ Set.Icc 0 T, ∀ p : BoundaryManifold I M,
    u q (p : M) = 0
  time : ∀ q ∈ Set.Icc 0 T, 0 < q → ∀ x : M,
    DifferentiableWithinAt Real (fun r ↦ u r x) (Set.Icc 0 T) q
  space : ∀ q ∈ Set.Icc 0 T, 0 < q → ∀ x : M,
    MDifferentiableAt I 𝓘(Real, Real) (u q) x
  gradient : ∀ q ∈ Set.Icc 0 T, 0 < q → ∀ x : M,
    MDiffAt (T% fun y : M ↦ gradientFun (I := I) (G.metric q) (u q) y) x
  equation : ∀ q ∈ Set.Icc 0 T, 0 < q → ∀ x : M,
    parabolicOperatorWithDrift (I := I) G T X u q x = -a * u q x

theorem global_scalar_dirichlet_solution_unique
    [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real}
    (X : Real → (x : M) → TangentSpace I x)
    {a : Real} (ha : 0 ≤ a)
    {u v : Real → M → Real}
    (hu : IsGlobalScalarDirichletSolution (I := I) G T X a u)
    (hv : IsGlobalScalarDirichletSolution (I := I) G T X a v)
    (hinit : ∀ x : M, u 0 x = v 0 x) :
    ∀ q ∈ Set.Icc 0 T, ∀ x : M, u q x = v q x := by
  let w : Real → M → Real := fun q x => u q x - v q x
  have hw_cont : ContinuousOn (fun p : Real × M => w p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
    exact hu.continuous.sub hv.continuous
  have hw0 : ∀ x : M, 0 ≤ w 0 x := by
    intro x
    simp [w, hinit x]
  have hw_boundary : ∀ q ∈ Set.Icc 0 T, ∀ p : BoundaryManifold I M,
      0 ≤ w q (p : M) := by
    intro q hq p
    change 0 ≤ u q (p : M) - v q (p : M)
    rw [hu.boundary q hq p, hv.boundary q hq p]
    norm_num
  have hw_time : ∀ q ∈ Set.Icc 0 T, 0 < q → ∀ x ∈ I.interior M,
      DifferentiableWithinAt Real (fun r => w r x) (Set.Icc 0 T) q := by
    intro q hq hqpos x _
    exact (hu.time q hq hqpos x).sub (hv.time q hq hqpos x)
  have hw_mdiff : ∀ q ∈ Set.Icc 0 T, 0 < q → ∀ x ∈ I.interior M,
      MDifferentiableAt I 𝓘(Real, Real) (w q) x := by
    intro q hq hqpos x _
    exact (hu.space q hq hqpos x).sub (hv.space q hq hqpos x)
  have hw_grad : ∀ q ∈ Set.Icc 0 T, 0 < q → ∀ x ∈ I.interior M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric q) (w q) y) x := by
    intro q hq hqpos x _
    have hgrad_eq : (fun y : M => gradientFun (I := I) (G.metric q) (w q) y) =
        (fun y : M => gradientFun (I := I) (G.metric q) (u q) y -
          gradientFun (I := I) (G.metric q) (v q) y) := by
      funext y
      exact gradientFun_sub (I := I) (G.metric q)
        (hu.space q hq hqpos y) (hv.space q hq hqpos y)
    have hgrad_total :
        (T% fun y : M => gradientFun (I := I) (G.metric q) (w q) y) =
          (T% fun y : M => gradientFun (I := I) (G.metric q) (u q) y -
            gradientFun (I := I) (G.metric q) (v q) y) := by
      funext y
      exact congrArg (fun z => (⟨y, z⟩ : TotalSpace E (TangentSpace I : M → Type _)))
        (congrFun hgrad_eq y)
    rw [hgrad_total]
    exact mdifferentiableAt_sub_section
      (hu.gradient q hq hqpos x) (hv.gradient q hq hqpos x)
  have hnegative : ∀ q ∈ Set.Icc 0 T, 0 < q → ∀ x ∈ I.interior M,
      w q x < 0 →
        0 ≤ parabolicOperatorWithDrift (I := I) G T X w q x := by
    intro q hq hqpos x hx hneg
    have hsub := parabolic_sub (I := I) G T X u v q x
      (hu.time q hq hqpos x) (hv.time q hq hqpos x)
      (fun y => hu.space q hq hqpos y) (fun y => hv.space q hq hqpos y)
      (hu.gradient q hq hqpos x)
      (hv.gradient q hq hqpos x)
    rw [hsub, hu.equation q hq hqpos x, hv.equation q hq hqpos x]
    have hnonneg : 0 ≤ (-a) * (u q x - v q x) :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha) hneg.le
    dsimp [w] at hneg ⊢
    nlinarith
  have hw_nonneg := strict_barrier_on_compact_manifold_with_boundary
    (I := I) G T X w hw_cont hw0 hw_boundary hw_time hw_mdiff hw_grad hnegative
  let w' : Real → M → Real := fun q x => v q x - u q x
  have hw'_cont : ContinuousOn (fun p : Real × M => w' p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
    exact hv.continuous.sub hu.continuous
  have hw'0 : ∀ x : M, 0 ≤ w' 0 x := by
    intro x
    simp [w', hinit x]
  have hw'_boundary : ∀ q ∈ Set.Icc 0 T, ∀ p : BoundaryManifold I M,
      0 ≤ w' q (p : M) := by
    intro q hq p
    change 0 ≤ v q (p : M) - u q (p : M)
    rw [hv.boundary q hq p, hu.boundary q hq p]
    norm_num
  have hw'_time : ∀ q ∈ Set.Icc 0 T, 0 < q → ∀ x ∈ I.interior M,
      DifferentiableWithinAt Real (fun r => w' r x) (Set.Icc 0 T) q := by
    intro q hq hqpos x _
    exact (hv.time q hq hqpos x).sub (hu.time q hq hqpos x)
  have hw'_mdiff : ∀ q ∈ Set.Icc 0 T, 0 < q → ∀ x ∈ I.interior M,
      MDifferentiableAt I 𝓘(Real, Real) (w' q) x := by
    intro q hq hqpos x _
    exact (hv.space q hq hqpos x).sub (hu.space q hq hqpos x)
  have hw'_grad : ∀ q ∈ Set.Icc 0 T, 0 < q → ∀ x ∈ I.interior M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric q) (w' q) y) x := by
    intro q hq hqpos x _
    have hgrad_eq : (fun y : M => gradientFun (I := I) (G.metric q) (w' q) y) =
        (fun y : M => gradientFun (I := I) (G.metric q) (v q) y -
          gradientFun (I := I) (G.metric q) (u q) y) := by
      funext y
      exact gradientFun_sub (I := I) (G.metric q)
        (hv.space q hq hqpos y) (hu.space q hq hqpos y)
    have hgrad_total :
        (T% fun y : M => gradientFun (I := I) (G.metric q) (w' q) y) =
          (T% fun y : M => gradientFun (I := I) (G.metric q) (v q) y -
            gradientFun (I := I) (G.metric q) (u q) y) := by
      funext y
      exact congrArg (fun z => (⟨y, z⟩ : TotalSpace E (TangentSpace I : M → Type _)))
        (congrFun hgrad_eq y)
    rw [hgrad_total]
    exact mdifferentiableAt_sub_section
      (hv.gradient q hq hqpos x) (hu.gradient q hq hqpos x)
  have h'negative : ∀ q ∈ Set.Icc 0 T, 0 < q → ∀ x ∈ I.interior M,
      w' q x < 0 →
        0 ≤ parabolicOperatorWithDrift (I := I) G T X w' q x := by
    intro q hq hqpos x hx hneg
    have hsub := parabolic_sub (I := I) G T X v u q x
      (hv.time q hq hqpos x) (hu.time q hq hqpos x)
      (fun y => hv.space q hq hqpos y) (fun y => hu.space q hq hqpos y)
      (hv.gradient q hq hqpos x)
      (hu.gradient q hq hqpos x)
    rw [hsub, hv.equation q hq hqpos x, hu.equation q hq hqpos x]
    have hnonneg : 0 ≤ (-a) * (v q x - u q x) :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha) hneg.le
    dsimp [w'] at hneg ⊢
    nlinarith
  have hw'_nonneg := strict_barrier_on_compact_manifold_with_boundary
    (I := I) G T X w' hw'_cont hw'0 hw'_boundary hw'_time hw'_mdiff hw'_grad
      h'negative
  intro q hq x
  have hleft := hw_nonneg q hq x
  have hright := hw'_nonneg q hq x
  dsimp [w, w'] at hleft hright
  linarith

def HasLocalScalarDirichletSolution
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (X : Real → (x : M) → TangentSpace I x)
    (s t : Real) (Kset : Set M) : Prop :=
  IsCompact Kset ∧ (interior Kset).Nonempty ∧ IsPreconnected (interior Kset) ∧
    ∀ (c : Real), 0 ≤ c → ∀ f₀ : M → Real,
      ContMDiff I 𝓘(Real, Real) ∞ f₀ →
      (∀ z, 0 ≤ f₀ z) → HasCompactSupport f₀ →
      tsupport f₀ ⊆ interior Kset →
      (∃ z ∈ interior Kset, 0 < f₀ z) →
      ∃ f : Real → M → Real, IsLocalScalarDirichletSolution
        (I := I) G T X s t c Kset f₀ f

theorem HasLocalScalarDirichletSolution.exists_solution
    {G : MetricConnectionFamily (I := I) (M := M) Real}
    {T : Real} {X : Real → (x : M) → TangentSpace I x}
    {s t : Real} {Kset : Set M}
    (h : HasLocalScalarDirichletSolution (I := I) G T X s t Kset)
    {c : Real} (hc : 0 ≤ c) {f₀ : M → Real}
    (hf₀ : ContMDiff I 𝓘(Real, Real) ∞ f₀)
    (hf₀_nonneg : ∀ z, 0 ≤ f₀ z) (hf₀_compact : HasCompactSupport f₀)
    (hf₀_support : tsupport f₀ ⊆ interior Kset)
    (hf₀_pos : ∃ z ∈ interior Kset, 0 < f₀ z) :
    ∃ f : Real → M → Real, IsLocalScalarDirichletSolution
      (I := I) G T X s t c Kset f₀ f :=
  h.2.2.2 c hc f₀ hf₀ hf₀_nonneg hf₀_compact hf₀_support hf₀_pos

theorem scalar_dirichlet_solution_nonnegative_and_positive_of_initial_point
    [T2Space M] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real)
    (X : Real → (x : M) → TangentSpace I x)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) T))
    (hheat_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (spacetimeSlab (M := M) T))
    (a : Real) (ha : 0 ≤ a)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_initial : ∀ x : M, 0 ≤ u 0 x)
    (hu_boundary : ∀ t ∈ Set.Icc 0 T, ∀ p : BoundaryManifold I M,
      u t (p : M) = 0)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_equation : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ I.interior M,
      parabolicOperatorWithDrift (I := I) G T X u t x = -a * u t x)
    (hinterior_conn : IsPreconnected (I.interior M))
    {c : M} (hcint : c ∈ I.interior M) (hc : 0 < u 0 c) :
    (∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ y ∈ I.interior M, 0 < u t y) := by
  refine ⟨?_, ?_⟩
  · exact scalar_dirichlet_solution_nonnegative (I := I) G T X a ha u
      hu_cont hu_initial hu_boundary hu_time hu_mdiff hu_grad hu_equation
  · exact scalar_dirichlet_solution_positive_of_initial_point (I := I) G T X
      hgrad_cont hheat_cont a ha u hu_cont hu_initial hu_boundary hu_time
      hu_mdiff hu_grad hu_equation hinterior_conn hcint hc

end Dirichlet

end

end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/InitialData.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Reaction.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace NNReal

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

namespace PositiveSystem

def satisfiesNullEigenvectorCondition
    (reaction : (E →L[ℝ] E) → E →L[ℝ] E) : Prop :=
  ∀ A, A.IsPositive → ∀ v, A v = 0 → 0 ≤ ⟪reaction A v, v⟫_ℝ

omit [FiniteDimensional ℝ E] in
theorem kernel_derivatives_mem_and_reaction_inner_eq_zero
    {A B : E →L[ℝ] E} (hA : A.IsPositive)
    {i : Type*} [Fintype i] (D : i → E) (w : E)
    (hB : 0 ≤ ⟪B w, w⟫_ℝ)
    (hidentity :
      2 * ∑ j, ⟪A (D j), D j⟫_ℝ + ⟪B w, w⟫_ℝ = 0) :
    (∀ j, D j ∈ A.ker) ∧ ⟪B w, w⟫_ℝ = 0 := by
  have hterm (j : i) : 0 ≤ ⟪A (D j), D j⟫_ℝ :=
    hA.inner_nonneg_left (D j)
  have hsum_nonneg : 0 ≤ ∑ j, ⟪A (D j), D j⟫_ℝ :=
    Finset.sum_nonneg fun j _ ↦ hterm j
  have hsum_nonpos : ∑ j, ⟪A (D j), D j⟫_ℝ ≤ 0 := by
    nlinarith
  have hsum : ∑ j, ⟪A (D j), D j⟫_ℝ = 0 :=
    le_antisymm hsum_nonpos hsum_nonneg
  constructor
  · intro j
    have hall : (fun j ↦ ⟪A (D j), D j⟫_ℝ) = 0 :=
      (Fintype.sum_eq_zero_iff_of_nonneg hterm).mp hsum
    have hj : ⟪A (D j), D j⟫_ℝ = 0 :=
      congrFun hall j
    exact LinearMap.mem_ker.mpr
      ((hA.toLinearMap.inner_apply_self_eq_zero_iff (D j)).mp hj)
  · nlinarith

theorem sum_inner_reaction_ge_neg_mul_lowerKyFanSum
    {reaction : (E →L[ℝ] E) → E →L[ℝ] E}
    (hreactionNull : satisfiesNullEigenvectorCondition reaction)
    {A : E →L[ℝ] E} (hA : A.IsPositive)
    {R : ℝ} (hR : ‖A‖ ≤ R) {K : ℝ≥0}
    (hreactionLip : LipschitzOnWith K reaction
      {B : E →L[ℝ] E | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    {k : ℕ} {e : Fin k → E} {eigenvalue : Fin k → ℝ}
    (he : Orthonormal ℝ e)
    (heigen : ∀ i, A (e i) = eigenvalue i • e i)
    (hsum : ∑ i, eigenvalue i =
      hA.toLinearMap.isSymmetric.lowerKyFanSum k) :
    -(K : ℝ) * hA.toLinearMap.isSymmetric.lowerKyFanSum k ≤
      ∑ i, ⟪reaction A (e i), e i⟫_ℝ := by
  have hpoint (i : Fin k) :
      -(K : ℝ) * eigenvalue i ≤ ⟪reaction A (e i), e i⟫_ℝ := by
    let P : E →L[ℝ] E := InnerProductSpace.rankOne ℝ (e i) (e i)
    let Ai : E →L[ℝ] E := A - eigenvalue i • P
    have heigenvalueNonneg : 0 ≤ eigenvalue i := by
      have h := hA.inner_nonneg_left (e i)
      rw [heigen i, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, he.norm_eq_one] at h
      simpa using h
    have heigenvalueLe : eigenvalue i ≤ R := by
      have h := A.le_opNorm (e i)
      rw [heigen i, norm_smul, he.norm_eq_one, mul_one] at h
      rw [Real.norm_eq_abs, abs_of_nonneg heigenvalueNonneg] at h
      simp only [mul_one] at h
      exact h.trans hR
    have hAi : Ai.IsPositive := by
      apply (ContinuousLinearMap.isPositive_toLinearMap_iff Ai).mp
      exact hA.toLinearMap.sub_smul_rankOne_of_eigenvector
        (he.norm_eq_one i) (heigen i)
    have hAiNorm : ‖Ai‖ ≤ 2 * R := by
      calc
        ‖Ai‖ ≤ ‖A‖ + ‖eigenvalue i • P‖ :=
          norm_sub_le A (eigenvalue i • P)
        _ = ‖A‖ + eigenvalue i := by
          rw [norm_smul, InnerProductSpace.norm_rankOne]
          simp [he.norm_eq_one i, Real.norm_eq_abs,
            abs_of_nonneg heigenvalueNonneg]
        _ ≤ 2 * R := by linarith
    have hANorm : ‖A‖ ≤ 2 * R := by
      have hnorm : 0 ≤ ‖A‖ := norm_nonneg A
      linarith
    have hAiZero : Ai (e i) = 0 := by
      simp [Ai, P, heigen i, he.norm_eq_one i]
    have hlip := hreactionLip.dist_le_mul A ⟨hA, hANorm⟩ Ai ⟨hAi, hAiNorm⟩
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hAAi : ‖A - Ai‖ = eigenvalue i := by
      rw [show A - Ai = eigenvalue i • P by simp [Ai]]
      rw [norm_smul, InnerProductSpace.norm_rankOne]
      simp [he.norm_eq_one i, Real.norm_eq_abs,
        abs_of_nonneg heigenvalueNonneg]
    rw [hAAi] at hlip
    have hinner :
        |⟪(reaction A - reaction Ai) (e i), e i⟫_ℝ| ≤
          ‖reaction A - reaction Ai‖ := by
      calc
        |⟪(reaction A - reaction Ai) (e i), e i⟫_ℝ| ≤
            ‖(reaction A - reaction Ai) (e i)‖ * ‖e i‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ (‖reaction A - reaction Ai‖ * ‖e i‖) * ‖e i‖ := by
          gcongr
          exact (reaction A - reaction Ai).le_opNorm (e i)
        _ = ‖reaction A - reaction Ai‖ := by
          rw [he.norm_eq_one, mul_one, mul_one]
    have hdiff :
        ⟪(reaction A - reaction Ai) (e i), e i⟫_ℝ =
          ⟪reaction A (e i), e i⟫_ℝ - ⟪reaction Ai (e i), e i⟫_ℝ := by
      simp [inner_sub_left]
    have hnull := hreactionNull Ai hAi (e i) hAiZero
    have hlower := neg_le_of_abs_le hinner
    rw [hdiff] at hlower
    nlinarith
  calc
    -(K : ℝ) * hA.toLinearMap.isSymmetric.lowerKyFanSum k =
        ∑ i, -(K : ℝ) * eigenvalue i := by
      rw [← hsum, Finset.mul_sum]
    _ ≤ ∑ i, ⟪reaction A (e i), e i⟫_ℝ :=
      Finset.sum_le_sum fun i _ ↦ hpoint i

theorem sum_inner_reaction_add_mul_pos_of_lowerKyFanSum_eq
    {reaction : (E →L[ℝ] E) → E →L[ℝ] E}
    (hreactionNull : satisfiesNullEigenvectorCondition reaction)
    {A : E →L[ℝ] E} (hA : A.IsPositive)
    {R : ℝ} (hR : ‖A‖ ≤ R) {K : ℝ≥0}
    (hreactionLip : LipschitzOnWith K reaction
      {B : E →L[ℝ] E | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    {k : ℕ} {e : Fin k → E} {eigenvalue : Fin k → ℝ}
    (he : Orthonormal ℝ e)
    (heigen : ∀ i, A (e i) = eigenvalue i • e i)
    (hsum : ∑ i, eigenvalue i =
      hA.toLinearMap.isSymmetric.lowerKyFanSum k)
    {c f q : ℝ} (hk : 0 < k) (hc : (K : ℝ) < c)
    (hf : 0 < f) (hq : 0 < q)
    (hphi : hA.toLinearMap.isSymmetric.lowerKyFanSum k =
      (k : ℝ) * (f - q)) :
    0 < ∑ i, ⟪reaction A (e i), e i⟫_ℝ + (k : ℝ) * c * (q + f) := by
  have htrace := sum_inner_reaction_ge_neg_mul_lowerKyFanSum
    hreactionNull hA hR hreactionLip he heigen hsum
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hcpos : 0 < c := hK.trans_lt hc
  have hmain :
      0 < (k : ℝ) * (((c - (K : ℝ)) * f) + ((c + (K : ℝ)) * q)) := by
    apply mul_pos hkReal
    exact add_pos
      (mul_pos (sub_pos.mpr hc) hf)
      (mul_pos (add_pos_of_pos_of_nonneg hcpos hK) hq)
  rw [hphi] at htrace
  apply hmain.trans_le
  calc
    (k : ℝ) * (((c - (K : ℝ)) * f) + ((c + (K : ℝ)) * q)) =
        -(K : ℝ) * ((k : ℝ) * (f - q)) + (k : ℝ) * c * (q + f) := by
      ring
    _ ≤ ∑ i, ⟪reaction A (e i), e i⟫_ℝ + (k : ℝ) * c * (q + f) :=
      by simpa [add_comm] using add_le_add_right htrace ((k : ℝ) * c * (q + f))

theorem sum_inner_reaction_add_mul_pos_of_lowerKyFanSum_lt_mul
    {reaction : (E →L[ℝ] E) → E →L[ℝ] E}
    (hreactionNull : satisfiesNullEigenvectorCondition reaction)
    {A : E →L[ℝ] E} (hA : A.IsPositive)
    {R : ℝ} (hR : ‖A‖ ≤ R) {K : ℝ≥0}
    (hreactionLip : LipschitzOnWith K reaction
      {B : E →L[ℝ] E | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    {k : ℕ} {e : Fin k → E} {eigenvalue : Fin k → ℝ}
    (he : Orthonormal ℝ e)
    (heigen : ∀ i, A (e i) = eigenvalue i • e i)
    (hsum : ∑ i, eigenvalue i =
      hA.toLinearMap.isSymmetric.lowerKyFanSum k)
    {c f : ℝ} (hk : 0 < k) (hc : (K : ℝ) < c) (hf : 0 < f)
    (hphi : hA.toLinearMap.isSymmetric.lowerKyFanSum k < (k : ℝ) * f) :
    0 < ∑ i, ⟪reaction A (e i), e i⟫_ℝ + (k : ℝ) * c * f := by
  have htrace := sum_inner_reaction_ge_neg_mul_lowerKyFanSum
    hreactionNull hA hR hreactionLip he heigen hsum
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
  have hmain :
      0 < -(K : ℝ) * hA.toLinearMap.isSymmetric.lowerKyFanSum k +
        (k : ℝ) * c * f := by
    have hphiLe :
        hA.toLinearMap.isSymmetric.lowerKyFanSum k ≤ (k : ℝ) * f := hphi.le
    have hscaled :
        -(K : ℝ) * ((k : ℝ) * f) ≤
          -(K : ℝ) * hA.toLinearMap.isSymmetric.lowerKyFanSum k := by
      exact mul_le_mul_of_nonpos_left hphiLe (neg_nonpos.mpr K.coe_nonneg)
    have hpositive :
        0 < -(K : ℝ) * ((k : ℝ) * f) + (k : ℝ) * c * f := by
      rw [show -(K : ℝ) * ((k : ℝ) * f) + (k : ℝ) * c * f =
        ((k : ℝ) * f) * (c - (K : ℝ)) by ring]
      exact mul_pos (mul_pos hkReal hf) (sub_pos.mpr hc)
    exact hpositive.trans_le (by
      simpa [add_comm] using add_le_add_right hscaled ((k : ℝ) * c * f))
  exact hmain.trans_le (by
    simpa [add_comm] using add_le_add_right htrace ((k : ℝ) * c * f))

theorem exists_frame_lowerKyFanSum_eq_and_reaction_trace_lower_bound
    {reaction : (E →L[ℝ] E) → E →L[ℝ] E}
    (hreactionNull : satisfiesNullEigenvectorCondition reaction)
    {A : E →L[ℝ] E} (hA : A.IsPositive)
    {R : ℝ} (hR : ‖A‖ ≤ R) {K : ℝ≥0}
    (hreactionLip : LipschitzOnWith K reaction
      {B : E →L[ℝ] E | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    ∃ e : Fin k → E,
      Orthonormal ℝ e ∧
      ∑ i, ⟪A (e i), e i⟫_ℝ =
        hA.toLinearMap.isSymmetric.lowerKyFanSum k ∧
      -(K : ℝ) * hA.toLinearMap.isSymmetric.lowerKyFanSum k ≤
        ∑ i, ⟪reaction A (e i), e i⟫_ℝ := by
  obtain ⟨e, eigenvalue, he, heigen, hsum⟩ :=
    hA.toLinearMap.isSymmetric.exists_eigenframe_lowerKyFanSum_eq hk
  refine ⟨e, he, ?_,
    sum_inner_reaction_ge_neg_mul_lowerKyFanSum
      hreactionNull hA hR hreactionLip he heigen hsum⟩
  calc
    ∑ i, ⟪A (e i), e i⟫_ℝ = ∑ i, eigenvalue i := by
      apply Finset.sum_congr rfl
      intro i hi
      change ⟪A.toLinearMap (e i), e i⟫_ℝ = eigenvalue i
      rw [heigen i, inner_smul_left]
      simp [he.norm_eq_one]
    _ = hA.toLinearMap.isSymmetric.lowerKyFanSum k := hsum

end PositiveSystem
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Reaction.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/KyFanBarrier.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative Filter Set
open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators NNReal

namespace PositiveSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace Real (V x)]
  [FiberBundle F V] [VectorBundle Real F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

private theorem positive_on_compact_slab_of_first_contact_impossible
    {theta : Real → M → Real} {s t : Real}
    {K : Set M} (hK : IsCompact K)
    (htheta : ContinuousOn (fun p : Real × M ↦ theta p.1 p.2)
      (Icc s t ×ˢ K))
    (hinitial : ∀ x ∈ K, 0 < theta s x)
    (hboundary : ∀ q ∈ Icc s t, ∀ x ∈ frontier K, 0 < theta q x)
    (hfirst : ∀ {q : Real} {x : M}, q ∈ Ioc s t → x ∈ interior K →
      (∀ᶠ p in 𝓝[Icc s q ×ˢ (Set.univ : Set M)] (q, x),
        0 ≤ theta p.1 p.2) → theta q x = 0 → False) :
    ∀ q ∈ Icc s t, ∀ x ∈ K, 0 < theta q x := by
  have exists_zero {q : Real} (hq : q ∈ Icc s t) {x : M} (hx : x ∈ K)
      (hqnonpos : theta q x ≤ 0) :
      ∃ r ∈ Icc s q, theta r x = 0 := by
    have hsq : s ≤ q := hq.1
    have htime : ContinuousOn (fun r : Real ↦ -theta r x) (Icc s q) := by
      exact htheta.neg.comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr ↦ ⟨⟨hr.1, hr.2.trans hq.2⟩, hx⟩)
    have hzero : (0 : Real) ∈ Icc (-theta s x) (-theta q x) := by
      constructor
      · linarith [hinitial x hx]
      · linarith
    obtain ⟨r, hr, hrzero⟩ := intermediate_value_Icc hsq htime hzero
    exact ⟨r, hr, neg_eq_zero.mp hrzero⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨q, hq, x, hx, hqx⟩ := hnot
  obtain ⟨r, hr, hrzero⟩ := exists_zero hq hx hqx
  let slab : Set (Real × M) := Icc s t ×ˢ K
  let zeroSet : Set (Real × M) :=
    slab ∩ (fun p : Real × M ↦ theta p.1 p.2) ⁻¹' {0}
  have hslabCompact : IsCompact slab := isCompact_Icc.prod hK
  have hzeroClosed : IsClosed zeroSet := by
    exact htheta.preimage_isClosed_of_isClosed hslabCompact.isClosed
      isClosed_singleton
  have hzeroCompact : IsCompact zeroSet :=
    hslabCompact.of_isClosed_subset hzeroClosed (by
      intro p hp
      exact hp.1)
  have hzeroNonempty : zeroSet.Nonempty := by
    refine ⟨(r, x), ?_⟩
    exact ⟨⟨⟨hr.1, hr.2.trans hq.2⟩, hx⟩, by simpa using hrzero⟩
  obtain ⟨p, hp, hpmin⟩ :=
    hzeroCompact.exists_isMinOn hzeroNonempty continuous_fst.continuousOn
  rcases p with ⟨tau, z⟩
  have hpSlab : (tau, z) ∈ slab := hp.1
  have htau : tau ∈ Icc s t := hpSlab.1
  have hzK : z ∈ K := hpSlab.2
  have hcontact : theta tau z = 0 := by
    simpa using hp.2
  have hstau : s < tau := by
    apply lt_of_le_of_ne htau.1
    intro heq
    subst tau
    exact (ne_of_gt (hinitial z hzK)) hcontact
  have hzNotFrontier : z ∉ frontier K := by
    intro hz
    exact (ne_of_gt (hboundary tau htau z hz)) hcontact
  have hzInterior : z ∈ interior K :=
    (mem_interior_iff_notMem_frontier hzK).2 hzNotFrontier
  have hnonneg : ∀ q ∈ Icc s tau, ∀ y ∈ K, 0 ≤ theta q y := by
    intro q hq y hy
    by_contra hneg
    have hqneg : theta q y < 0 := lt_of_not_ge hneg
    have hqt : q ∈ Icc s t := ⟨hq.1, hq.2.trans htau.2⟩
    obtain ⟨r, hr, hrzero⟩ := exists_zero hqt hy hqneg.le
    have hrlt : r < q := by
      apply lt_of_le_of_ne hr.2
      intro heq
      subst r
      linarith
    have hrzeroSet : (r, y) ∈ zeroSet := by
      exact ⟨⟨⟨hr.1, hr.2.trans hqt.2⟩, hy⟩, by simpa using hrzero⟩
    have htaur : tau ≤ r := hpmin hrzeroSet
    exact (not_lt_of_ge hq.2) (htaur.trans_lt hrlt)
  have hKnhds : K ∈ 𝓝 z :=
    mem_of_superset (isOpen_interior.mem_nhds hzInterior) interior_subset
  have hspace : ∀ᶠ p in 𝓝 (tau, z), p.2 ∈ K :=
    continuousAt_snd.eventually hKnhds
  have hspaceWithin :
      ∀ᶠ p in 𝓝[Icc s tau ×ˢ (Set.univ : Set M)] (tau, z), p.2 ∈ K :=
    hspace.filter_mono inf_le_left
  have hthetaNonneg :
      ∀ᶠ p in 𝓝[Icc s tau ×ˢ (Set.univ : Set M)] (tau, z),
        0 ≤ theta p.1 p.2 := by
    filter_upwards [self_mem_nhdsWithin, hspaceWithin] with p hpDomain hpK
    exact hnonneg p.1 hpDomain.1 p.2 hpK
  exact hfirst ⟨hstau, htau.2⟩ hzInterior hthetaNonneg hcontact

theorem lowerKyFanSum_first_contact_impossible
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ y, FiniteDimensional Real (V y)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    {T : Real} (hT : 0 < T) {s t : Real}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M ↦ V x →L[Real] V x)⟯)
    (hAsymm : ∀ q y,
      ((A q y : V y →L[Real] V y) : V y →ₗ[Real] V y).IsSymmetric)
    (x : M)
    (hx : I.IsInteriorPoint x)
    (X : Real → (y : M) → TangentSpace I y)
    (reaction : (V x →L[Real] V x) → V x →L[Real] V x)
    (hreactionNull : satisfiesNullEigenvectorCondition reaction)
    (hApos : (A t x).IsPositive)
    {R : Real} (hR : ‖A t x‖ ≤ R) {K : NNReal}
    (hreactionLip : LipschitzOnWith K reaction
      {B : V x →L[Real] V x | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    {k : Nat} (hkpos : 0 < k) (hk : k ≤ Module.finrank Real F)
    (a : Real → M → Real)
    (ha_time : DifferentiableAt Real (fun q ↦ a q x) t)
    (ha_space : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(Real, Real) (a t) y)
    (ha_grad : MDiffAt (T% fun y : M ↦
      gradientFun (I := I) (G.metric t) (a t) y) x)
    {c f : Real} (hc : (K : Real) < c) (hf : 0 < f)
    (ha_lt : -a t x < f)
    (hscalar : c * f ≤
      parabolicOperatorWithDrift (I := I) G T X a t x)
    (hGconn : G.connection t = LeviCivita (I := I) (G.metric t))
    (hAt : DifferentiableAt Real (fun q ↦ A q x) t)
    (hevolution :
      deriv (fun q ↦ A q x) t =
        rawBundleEndomorphismConnLap (I := I) (G.metric t) cov
            (fun y ↦ A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V cov cov (fun y ↦ A t y) x (X t x) +
          reaction (A t x))
    (htheta_nonneg :
      ∀ᶠ p in 𝓝[Icc s t ×ˢ (Set.univ : Set M)] (t, x),
        0 ≤ (hAsymm p.1 p.2).lowerKyFanSum k + (k : Real) * a p.1 p.2)
    (hcontact :
      (hAsymm t x).lowerKyFanSum k + (k : Real) * a t x = 0) :
    False := by
  let _ := fiberFinite
  have htmem : t ∈ Icc (0 : Real) T := ⟨hs.trans hst.le, ht⟩
  let fiberEquiv := (trivializationAt F V x).linearEquivAt Real x
    (mem_baseSet_trivializationAt F V x)
  have hkx : k ≤ Module.finrank Real (V x) := by
    rw [fiberEquiv.finrank_eq]
    exact hk
  obtain ⟨v₀, eigenvalue, hv₀, heigen, hsum⟩ :=
    hApos.toLinearMap.isSymmetric.exists_eigenframe_lowerKyFanSum_eq hkx
  obtain ⟨U, hU, hxU, v, hvOrth, hvx, hvNormal⟩ :=
    exists_orthonormal_normal_sections cov hcov x v₀ hv₀
  let trace : Real → M → Real := fun q y ↦
    ∑ i, inner Real (A q y (v i y)) (v i y)
  let psi : Real → M → Real := fun q y ↦ trace q y + (k : Real) * a q y
  let theta : Real → M → Real := fun q y ↦
    (hAsymm q y).lowerKyFanSum k + (k : Real) * a q y
  have hunit (i : Fin k) :
      ∀ᶠ y in 𝓝 x, inner Real (v i y) (v i y) = 1 := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    simpa [orthonormal_iff_ite] using
      (orthonormal_iff_ite.mp (hvOrth y hy) i i)
  have hsupport₀ : ∀ᶠ p in 𝓝 (t, x), theta p.1 p.2 ≤ psi p.1 p.2 := by
    filter_upwards [continuousAt_snd.eventually (hU.mem_nhds hxU)] with p hp
    dsimp only [theta, psi, trace]
    simpa [add_comm] using
      add_le_add_right
        ((hAsymm p.1 p.2).lowerKyFanSum_le_frame
          (by
            let e := (trivializationAt F V p.2).linearEquivAt Real p.2
              (mem_baseSet_trivializationAt F V p.2)
            rw [e.finrank_eq]
            exact hk)
          (hvOrth p.2 hp))
        ((k : Real) * a p.1 p.2)
  have hsupport :
      ∀ᶠ p in 𝓝[Icc s t ×ˢ (Set.univ : Set M)] (t, x),
        theta p.1 p.2 ≤ psi p.1 p.2 :=
    hsupport₀.filter_mono inf_le_left
  have htrace_contact : trace t x = (hAsymm t x).lowerKyFanSum k := by
    dsimp only [trace]
    calc
      ∑ i, inner Real (A t x (v i x)) (v i x) =
          ∑ i, eigenvalue i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hvx i]
        change inner Real ((A t x).toLinearMap (v₀ i)) (v₀ i) = _
        rw [heigen i, inner_smul_left]
        simp [hv₀.norm_eq_one]
      _ = (hAsymm t x).lowerKyFanSum k := hsum
  have hpsi_eq : psi t x = theta t x := by
    dsimp only [psi, theta]
    rw [htrace_contact]
  have htheta_zero : theta t x = 0 := hcontact
  have htrace_smooth : ContMDiff I 𝓘(Real, Real) ∞ (trace t) := by
    dsimp only [trace]
    exact ContMDiff.sum (fun i _ ↦
      (ContMDiff.clm_bundle_apply (b := id) (A t).contMDiff
        (v i).contMDiff).inner_bundle (v i).contMDiff)
  have htrace_space_at (y : M) :
      MDifferentiableAt I 𝓘(Real, Real) (trace t) y :=
    htrace_smooth.mdifferentiableAt (by simp)
  have hpsi_space_near : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(Real, Real) (psi t) y := by
    filter_upwards [ha_space] with y hy
    exact (htrace_space_at y).add (hy.const_smul (k : Real))
  have htrace_grad : MDiffAt
      (T% fun y : M ↦ gradientFun (I := I) (G.metric t) (trace t) y) x :=
    (gradientFun_smooth (I := I) (G.metric t) htrace_smooth).mdifferentiableAt
      (by simp)
  have hpsi_grad : MDiffAt
      (T% fun y : M ↦ gradientFun (I := I) (G.metric t) (psi t) y) x := by
    have hgrad_eq :
        (T% fun y : M ↦ gradientFun (I := I) (G.metric t) (psi t) y) =ᶠ[𝓝 x]
          (T% fun y : M ↦
            gradientFun (I := I) (G.metric t) (trace t) y +
              (k : Real) • gradientFun (I := I) (G.metric t) (a t) y) := by
      filter_upwards [ha_space] with y hy
      apply congrArg (fun z ↦
        (⟨y, z⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      dsimp only [psi]
      change gradientFun (I := I) (G.metric t)
          (fun z ↦ trace t z + ((k : Real) • a t) z) y = _
      rw [gradientFun_add (I := I) (G.metric t)
          (htrace_space_at y) (hy.const_smul (k : Real)),
        gradientFun_const_smul (I := I) (G.metric t) (k : Real) hy]
    exact (mdifferentiableAt_add_section htrace_grad
      (ha_grad.smul_const_section (a := (k : Real)))).congr_of_eventuallyEq hgrad_eq
  have hcontact_local :=
    derivWithin_sub_heatOperatorWithDrift_nonpos_of_lower_support
      (I := I) G X hst htheta_nonneg hsupport hpsi_eq htheta_zero
      hx
      hpsi_space_near.self_of_nhds hpsi_space_near hpsi_grad
  have htrace_time : DifferentiableAt Real (fun q ↦ trace q x) t := by
    dsimp only [trace]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (hAt.clm_apply (differentiableAt_const (c := v i x))).inner Real
        (differentiableAt_const (c := v i x))
  have hpsi_time : DifferentiableAt Real (fun q ↦ psi q x) t := by
    dsimp only [psi]
    exact htrace_time.add (ha_time.const_mul (k : Real))
  have hlocal_deriv :
      derivWithin (fun q ↦ psi q x) (Icc s t) t =
        deriv (fun q ↦ psi q x) t :=
    hpsi_time.derivWithin
      ((uniqueDiffOn_Icc hst).uniqueDiffWithinAt ⟨hst.le, le_rfl⟩)
  have hglobal_deriv :
      derivWithin (fun q ↦ psi q x) (Icc 0 T) t =
        deriv (fun q ↦ psi q x) t :=
    hpsi_time.derivWithin
      ((uniqueDiffOn_Icc hT).uniqueDiffWithinAt htmem)
  have hcontact_global :
      parabolicOperatorWithDrift (I := I) G T X psi t x ≤ 0 := by
    unfold parabolicOperatorWithDrift
    rw [hglobal_deriv, ← hlocal_deriv]
    exact hcontact_local
  let negScaled : Real → M → Real := fun q y ↦ -(k : Real) * a q y
  have hnegScaled_space : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(Real, Real) (negScaled t) y := by
    filter_upwards [ha_space] with y hy
    exact hy.const_smul (-(k : Real))
  have hnegScaled_grad : MDiffAt
      (T% fun y : M ↦
        gradientFun (I := I) (G.metric t) (negScaled t) y) x := by
    have hgrad_eq :
        (T% fun y : M ↦
          gradientFun (I := I) (G.metric t) (negScaled t) y) =ᶠ[𝓝 x]
          (T% fun y : M ↦ -(k : Real) •
            gradientFun (I := I) (G.metric t) (a t) y) := by
      filter_upwards [ha_space] with y hy
      apply congrArg (fun z ↦
        (⟨y, z⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      exact gradientFun_const_smul (I := I) (G.metric t) (-(k : Real)) hy
    exact (ha_grad.smul_const_section (a := -(k : Real))).congr_of_eventuallyEq
      hgrad_eq
  have hscale := parabolic_smul_nhds (I := I) (G := G) T X (-(k : Real)) a t x
    ha_space ha_grad
  change parabolicOperatorWithDrift (I := I) G T X negScaled t x =
    -(k : Real) * parabolicOperatorWithDrift (I := I) G T X a t x at hscale
  have hadd := parabolic_sub_nhds (I := I) (G := G) T X trace negScaled t x
    htrace_time.differentiableWithinAt
    (ha_time.const_mul (-(k : Real))).differentiableWithinAt
    (Filter.Eventually.of_forall htrace_space_at) hnegScaled_space
    htrace_grad hnegScaled_grad
  have hpsi_fun : (fun q y ↦ trace q y - negScaled q y) = psi := by
    funext q y
    dsimp only [psi, negScaled]
    ring
  rw [hpsi_fun] at hadd
  have hpsi_operator :
      parabolicOperatorWithDrift (I := I) G T X psi t x =
        parabolicOperatorWithDrift (I := I) G T X trace t x +
          (k : Real) * parabolicOperatorWithDrift (I := I) G T X a t x := by
    rw [hadd, hscale]
    ring
  have htrace_operator :=
    parabolicOperatorWithDrift_sum_inner_endomorphism_apply_of_normal_eigenframe
      (I := I) G cov hcov hT htmem A v x hx X eigenvalue hGconn hAt
        (hAsymm t x) (fun i ↦ by
          rw [hvx i]
          change (A t x).toLinearMap (v₀ i) = _
          exact heigen i)
        hvNormal hunit
  have hresidual :
      deriv (fun q ↦ A q x) t -
            rawBundleEndomorphismConnLap (I := I) (G.metric t) cov
              (fun y ↦ A t y) x -
            HomConnectionGen.homBundleCovariantDerivativeGen
              I M F V F V cov cov (fun y ↦ A t y) x (X t x) =
        reaction (A t x) := by
    rw [hevolution]
    abel
  have htrace_reaction :
      parabolicOperatorWithDrift (I := I) G T X trace t x =
        ∑ i, inner Real (reaction (A t x) (v i x)) (v i x) := by
    rw [htrace_operator, hresidual]
  have henergy :
      ∑ i, eigenvalue i = hApos.toLinearMap.isSymmetric.lowerKyFanSum k := hsum
  have hphi_eq :
      hApos.toLinearMap.isSymmetric.lowerKyFanSum k =
        (k : Real) * (-a t x) := by
    have hsame : hApos.toLinearMap.isSymmetric = hAsymm t x := rfl
    rw [hsame]
    linarith [hcontact]
  have hkreal : 0 < (k : Real) := by exact_mod_cast hkpos
  have hphi :
      hApos.toLinearMap.isSymmetric.lowerKyFanSum k < (k : Real) * f := by
    rw [hphi_eq]
    exact mul_lt_mul_of_pos_left ha_lt hkreal
  have hreaction_pos :=
    sum_inner_reaction_add_mul_pos_of_lowerKyFanSum_lt_mul
      hreactionNull hApos hR hreactionLip hv₀ heigen henergy
        hkpos hc hf hphi
  have hreaction_pos' :
      0 < ∑ i, inner Real (reaction (A t x) (v i x)) (v i x) +
        (k : Real) * c * f := by
    simpa only [hvx] using hreaction_pos
  have hscalar_scaled :
      (k : Real) * c * f ≤
        (k : Real) * parabolicOperatorWithDrift (I := I) G T X a t x := by
    nlinarith
  have hpositive :
      0 < parabolicOperatorWithDrift (I := I) G T X psi t x := by
    rw [hpsi_operator, htrace_reaction]
    exact hreaction_pos'.trans_le (by
      simpa [add_comm] using
        add_le_add_left hscalar_scaled
          (∑ i, inner Real (reaction (A t x) (v i x)) (v i x)))
  exact (not_lt_of_ge hcontact_global) hpositive

private theorem lowerKyFanSum_barrier_pos_on_compact_set_of_subsolution
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ y, FiniteDimensional Real (V y)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (cov : Real → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : Real} (hT : 0 < T) {s t : Real}
    (hs : 0 ≤ s) (ht : t ≤ T)
    {k : Nat} (hkpos : 0 < k) (hk : k ≤ Module.finrank Real F)
    {Kset : Set M} (hKset : IsCompact Kset)
    (hKsetInterior : interior Kset ⊆ I.interior M)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M ↦ V x →L[Real] V x)⟯)
    (hAsymm : ∀ q y,
      ((A q y : V y →L[Real] V y) : V y →ₗ[Real] V y).IsSymmetric)
    (hApos : ∀ q ∈ Icc s t, ∀ y ∈ Kset, (A q y).IsPositive)
    (hphiCont : ContinuousOn (fun p : Real × M ↦
      (hAsymm p.1 p.2).lowerKyFanSum k) (Icc s t ×ˢ Kset))
    {R : Real} (hR : ∀ q ∈ Icc s t, ∀ y ∈ Kset, ‖A q y‖ ≤ R)
    (X : Real → (y : M) → TangentSpace I y)
    (reaction : Real → (y : M) →
      (V y →L[Real] V y) → V y →L[Real] V y)
    (hreactionNull : ∀ q y,
      satisfiesNullEigenvectorCondition (reaction q y))
    {Klip : NNReal}
    (hreactionLip : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      LipschitzOnWith Klip (reaction q y)
        {B : V y →L[Real] V y | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (f : Real → M → Real)
    (hfCont : ContinuousOn (fun p : Real × M ↦ f p.1 p.2)
      (Icc s t ×ˢ Kset))
    (hfInitial : ∀ y ∈ Kset,
      (k : Real) * f s y ≤ (hAsymm s y).lowerKyFanSum k)
    (hfBoundary : ∀ q ∈ Icc s t, ∀ y ∈ frontier Kset,
      (k : Real) * f q y ≤ (hAsymm q y).lowerKyFanSum k)
    (hfTime : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      DifferentiableAt Real (fun r ↦ f r y) q)
    (hfSpace : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      MDifferentiableAt I 𝓘(Real, Real) (f q) y)
    (hfGrad : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      MDiffAt (T% fun z : M ↦
        gradientFun (I := I) (G.metric q) (f q) z) y)
    {c epsilon : Real} (hc : (Klip : Real) < c) (hepsilon : 0 < epsilon)
    (hfSubsolution : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset, 0 < f q y →
      parabolicOperatorWithDrift (I := I) G T X f q y ≤ -c * f q y)
    (hGconn : ∀ q ∈ Ioc s t,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      DifferentiableAt Real (fun r ↦ A r y) q)
    (hevolution : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      deriv (fun r ↦ A r y) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun z ↦ A q z) y +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun z ↦ A q z) y (X q y) +
          reaction q y (A q y)) :
    ∀ q ∈ Icc s t, ∀ y ∈ Kset,
      0 < (hAsymm q y).lowerKyFanSum k +
        (k : Real) * (epsilon * Real.exp (c * (q - s)) - f q y) := by
  let a : Real → M → Real := fun q y ↦
    epsilon * Real.exp (c * (q - s)) - f q y
  let theta : Real → M → Real := fun q y ↦
    (hAsymm q y).lowerKyFanSum k + (k : Real) * a q y
  have hthetaCont : ContinuousOn (fun p : Real × M ↦ theta p.1 p.2)
      (Icc s t ×ˢ Kset) := by
    have heCont : Continuous (fun p : Real × M ↦
        epsilon * Real.exp (c * (p.1 - s))) := by fun_prop
    have haCont : ContinuousOn (fun p : Real × M ↦ a p.1 p.2)
        (Icc s t ×ˢ Kset) := by
      dsimp only [a]
      exact heCont.continuousOn.sub hfCont
    dsimp only [theta]
    exact hphiCont.add (continuousOn_const.mul haCont)
  have hkReal : 0 < (k : Real) := by exact_mod_cast hkpos
  have hinitial : ∀ y ∈ Kset, 0 < theta s y := by
    intro y hy
    have hdom := hfInitial y hy
    dsimp only [theta, a]
    rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    nlinarith [mul_pos hkReal hepsilon]
  have hboundary : ∀ q ∈ Icc s t, ∀ y ∈ frontier Kset,
      0 < theta q y := by
    intro q hq y hy
    have hdom := hfBoundary q hq y hy
    have hexp : 0 < epsilon * Real.exp (c * (q - s)) :=
      mul_pos hepsilon (Real.exp_pos _)
    dsimp only [theta, a]
    nlinarith
  apply positive_on_compact_slab_of_first_contact_impossible
    hKset hthetaCont hinitial hboundary
  intro q y hq hy hthetaNonneg hcontact
  have hqIcc : q ∈ Icc s t := ⟨hq.1.le, hq.2⟩
  have hyK : y ∈ Kset := interior_subset hy
  have hqT : q ≤ T := hq.2.trans ht
  have hfPos : 0 < f q y := by
    have hphiNonneg := LinearMap.IsSymmetric.lowerKyFanSum_nonneg
      ((ContinuousLinearMap.isPositive_toLinearMap_iff (A q y)).mpr
        (hApos q hqIcc y hyK)) k
    dsimp only [theta, a] at hcontact
    nlinarith [mul_pos hepsilon (Real.exp_pos (c * (q - s)))]
  have haTime : DifferentiableAt Real (fun r ↦ a r y) q := by
    dsimp only [a]
    fun_prop
  have hfSpaceNear : ∀ᶠ z in 𝓝 y,
      MDifferentiableAt I 𝓘(Real, Real) (f q) z := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    exact hfSpace q hq z hz
  have hfGradAt := hfGrad q hq y hy
  have haLt : -a q y < f q y := by
    dsimp only [a]
    nlinarith [mul_pos hepsilon (Real.exp_pos (c * (q - s)))]
  let e : Real → M → Real := fun r _ ↦
    epsilon * Real.exp (c * (r - s))
  have huniq : UniqueDiffWithinAt Real (Icc 0 T) q :=
    (uniqueDiffOn_Icc hT).uniqueDiffWithinAt ⟨hs.trans hq.1.le, hqT⟩
  have heTime : DifferentiableWithinAt Real (fun r ↦ e r y) (Icc 0 T) q := by
    fun_prop
  have heSpace : ∀ z : M,
      MDifferentiableAt I 𝓘(Real, Real) (e q) z := by
    intro z
    exact mdifferentiableAt_const
  have heGrad : MDiffAt (T% fun z : M ↦
      gradientFun (I := I) (G.metric q) (e q) z) y := by
    have heq : (T% fun z : M ↦
        gradientFun (I := I) (G.metric q) (e q) z) =
        (T% fun z : M ↦ (0 : TangentSpace I z)) := by
      funext z
      apply congrArg (fun v ↦
        (⟨z, v⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      exact gradientFun_const (I := I) (G.metric q)
        (epsilon * Real.exp (c * (q - s))) z
    rw [heq]
    exact mdifferentiableAt_zeroSection
      (𝕜 := Real) (F := E) (E := (TangentSpace I : M → Type _))
      (IB := I) (x := y)
  have haSpace : ∀ᶠ z in 𝓝 y,
      MDifferentiableAt I 𝓘(Real, Real) (a q) z := by
    filter_upwards [hfSpaceNear] with z hz
    exact mdifferentiableAt_const.sub hz
  have haGrad : MDiffAt (T% fun z : M ↦
      gradientFun (I := I) (G.metric q) (a q) z) y := by
    have hgrad_eq :
        (T% fun z : M ↦ gradientFun (I := I) (G.metric q) (a q) z) =ᶠ[𝓝 y]
          (T% fun z : M ↦
            gradientFun (I := I) (G.metric q) (e q) z -
              gradientFun (I := I) (G.metric q) (f q) z) := by
      filter_upwards [hfSpaceNear] with z hz
      apply congrArg (fun v ↦
        (⟨z, v⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      exact gradientFun_sub (I := I) (G.metric q) (heSpace z) hz
    exact (mdifferentiableAt_sub_section heGrad hfGradAt).congr_of_eventuallyEq
      hgrad_eq
  have heDerivAt : HasDerivAt (fun r ↦ e r y) (c * e q y) q := by
    have hlinear : HasDerivAt (fun r : Real ↦ c * (r - s)) c q := by
      simpa using ((hasDerivAt_id q).sub_const s).const_mul c
    have hexp : HasDerivAt (fun r : Real ↦ Real.exp (c * (r - s)))
        (Real.exp (c * (q - s)) * c) q := hlinear.exp
    dsimp only [e]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hexp.const_mul epsilon
  have heOperator :
      parabolicOperatorWithDrift (I := I) G T X e q y = c * e q y := by
    unfold parabolicOperatorWithDrift heatOperatorWithDrift laplacianAt driftTerm gradientAt
    rw [heDerivAt.hasDerivWithinAt.derivWithin huniq,
      laplacian_const (I := I) (G.connection q) (G.metric q)
        (epsilon * Real.exp (c * (q - s))) y,
      gradientFun_const]
    simp
  have haOperator :
      c * (epsilon * Real.exp (c * (q - s)) + f q y) ≤
        parabolicOperatorWithDrift (I := I) G T X a q y := by
    have hsub := parabolic_sub_nhds (I := I) (G := G) T X e f q y
      heTime (hfTime q hq y hy).differentiableWithinAt
      (Filter.Eventually.of_forall heSpace) hfSpaceNear heGrad hfGradAt
    change parabolicOperatorWithDrift (I := I) G T X a q y = _ at hsub
    rw [hsub, heOperator]
    have hfBound := hfSubsolution q hq y hy hfPos
    dsimp only [e]
    linarith
  apply lowerKyFanSum_first_contact_impossible
    (I := I) G (cov q) (hcov q) hT hs hq.1 hqT A hAsymm y
      (hKsetInterior hy) X (reaction q y) (hreactionNull q y)
      (hApos q hqIcc y hyK) (hR q hqIcc y hyK)
      (hreactionLip q hq y hy) hkpos hk a haTime haSpace haGrad hc
      hfPos haLt
      (by
        have hcPos : 0 < c := lt_of_le_of_lt Klip.coe_nonneg hc
        nlinarith [mul_pos hepsilon (Real.exp_pos (c * (q - s)))])
      (hGconn q hq) (hAt q hq y hy) (hevolution q hq y hy)
  · simpa only [theta] using hthetaNonneg
  · simpa only [theta] using hcontact

theorem mul_le_lowerKyFanSum_on_compact_set_of_subsolution
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ y, FiniteDimensional Real (V y)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (cov : Real → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : Real} (hT : 0 < T) {s t : Real}
    (hs : 0 ≤ s) (ht : t ≤ T)
    {k : Nat} (hkpos : 0 < k) (hk : k ≤ Module.finrank Real F)
    {Kset : Set M} (hKset : IsCompact Kset)
    (hKsetInterior : interior Kset ⊆ I.interior M)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M ↦ V x →L[Real] V x)⟯)
    (hAsymm : ∀ q y,
      ((A q y : V y →L[Real] V y) : V y →ₗ[Real] V y).IsSymmetric)
    (hApos : ∀ q ∈ Icc s t, ∀ y ∈ Kset, (A q y).IsPositive)
    (hphiCont : ContinuousOn (fun p : Real × M ↦
      (hAsymm p.1 p.2).lowerKyFanSum k) (Icc s t ×ˢ Kset))
    {R : Real} (hR : ∀ q ∈ Icc s t, ∀ y ∈ Kset, ‖A q y‖ ≤ R)
    (X : Real → (y : M) → TangentSpace I y)
    (reaction : Real → (y : M) →
      (V y →L[Real] V y) → V y →L[Real] V y)
    (hreactionNull : ∀ q y,
      satisfiesNullEigenvectorCondition (reaction q y))
    {Klip : NNReal}
    (hreactionLip : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      LipschitzOnWith Klip (reaction q y)
        {B : V y →L[Real] V y | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (f : Real → M → Real)
    (hfCont : ContinuousOn (fun p : Real × M ↦ f p.1 p.2)
      (Icc s t ×ˢ Kset))
    (hfInitial : ∀ y ∈ Kset,
      (k : Real) * f s y ≤ (hAsymm s y).lowerKyFanSum k)
    (hfBoundary : ∀ q ∈ Icc s t, ∀ y ∈ frontier Kset,
      (k : Real) * f q y ≤ (hAsymm q y).lowerKyFanSum k)
    (hfTime : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      DifferentiableAt Real (fun r ↦ f r y) q)
    (hfSpace : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      MDifferentiableAt I 𝓘(Real, Real) (f q) y)
    (hfGrad : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      MDiffAt (T% fun z : M ↦
        gradientFun (I := I) (G.metric q) (f q) z) y)
    {c : Real} (hc : (Klip : Real) < c)
    (hfSubsolution : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset, 0 < f q y →
      parabolicOperatorWithDrift (I := I) G T X f q y ≤ -c * f q y)
    (hGconn : ∀ q ∈ Ioc s t,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      DifferentiableAt Real (fun r ↦ A r y) q)
    (hevolution : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      deriv (fun r ↦ A r y) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun z ↦ A q z) y +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun z ↦ A q z) y (X q y) +
          reaction q y (A q y)) :
    ∀ q ∈ Icc s t, ∀ y ∈ Kset,
      (k : Real) * f q y ≤ (hAsymm q y).lowerKyFanSum k := by
  intro q hq y hy
  have hkReal : 0 < (k : Real) := by exact_mod_cast hkpos
  have hexp : 0 < Real.exp (c * (q - s)) := Real.exp_pos _
  have hlimit : (k : Real) * f q y ≤
      (hAsymm q y).lowerKyFanSum k := by
    apply le_of_forall_pos_le_add
    intro delta hdelta
    let epsilon : Real := delta / ((k : Real) * Real.exp (c * (q - s)))
    have hepsilon : 0 < epsilon :=
      div_pos hdelta (mul_pos hkReal hexp)
    have hbarrier := lowerKyFanSum_barrier_pos_on_compact_set_of_subsolution
      (I := I) G cov hcov hT hs ht hkpos hk hKset hKsetInterior
        A hAsymm hApos hphiCont hR X reaction hreactionNull hreactionLip
        f hfCont hfInitial hfBoundary hfTime hfSpace hfGrad hc hepsilon
        hfSubsolution hGconn hAt hevolution q hq y hy
    have hepsilonEq :
        (k : Real) * (epsilon * Real.exp (c * (q - s))) = delta := by
      dsimp only [epsilon]
      field_simp
    nlinarith
  exact hlimit

theorem mul_le_lowerKyFanSum_on_compact_set_of_subsolution_on_Ioo
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ y, FiniteDimensional Real (V y)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (cov : Real → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : Real} (hT : 0 < T) {s t : Real}
    (hs : 0 ≤ s) (ht : t ≤ T)
    {k : Nat} (hkpos : 0 < k) (hk : k ≤ Module.finrank Real F)
    {Kset : Set M} (hKset : IsCompact Kset)
    (hKsetInterior : interior Kset ⊆ I.interior M)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M ↦ V x →L[Real] V x)⟯)
    (hAsymm : ∀ q y,
      ((A q y : V y →L[Real] V y) : V y →ₗ[Real] V y).IsSymmetric)
    (hApos : ∀ q ∈ Icc s t, ∀ y ∈ Kset, (A q y).IsPositive)
    (hphiCont : ContinuousOn (fun p : Real × M ↦
      (hAsymm p.1 p.2).lowerKyFanSum k) (Icc s t ×ˢ Kset))
    {R : Real} (hR : ∀ q ∈ Icc s t, ∀ y ∈ Kset, ‖A q y‖ ≤ R)
    (X : Real → (y : M) → TangentSpace I y)
    (reaction : Real → (y : M) →
      (V y →L[Real] V y) → V y →L[Real] V y)
    (hreactionNull : ∀ q y,
      satisfiesNullEigenvectorCondition (reaction q y))
    {Klip : NNReal}
    (hreactionLip : ∀ q ∈ Ioo s t, ∀ y ∈ interior Kset,
      LipschitzOnWith Klip (reaction q y)
        {B : V y →L[Real] V y | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (f : Real → M → Real)
    (hfCont : ContinuousOn (fun p : Real × M ↦ f p.1 p.2)
      (Icc s t ×ˢ Kset))
    (hfInitial : ∀ y ∈ Kset,
      (k : Real) * f s y ≤ (hAsymm s y).lowerKyFanSum k)
    (hfBoundary : ∀ q ∈ Icc s t, ∀ y ∈ frontier Kset,
      (k : Real) * f q y ≤ (hAsymm q y).lowerKyFanSum k)
    (hfTime : ∀ q ∈ Ioo s t, ∀ y ∈ interior Kset,
      DifferentiableAt Real (fun r ↦ f r y) q)
    (hfSpace : ∀ q ∈ Ioo s t, ∀ y ∈ interior Kset,
      MDifferentiableAt I 𝓘(Real, Real) (f q) y)
    (hfGrad : ∀ q ∈ Ioo s t, ∀ y ∈ interior Kset,
      MDiffAt (T% fun z : M ↦
        gradientFun (I := I) (G.metric q) (f q) z) y)
    {c : Real} (hc : (Klip : Real) < c)
    (hfSubsolution : ∀ q ∈ Ioo s t, ∀ y ∈ interior Kset, 0 < f q y →
      parabolicOperatorWithDrift (I := I) G T X f q y ≤ -c * f q y)
    (hGconn : ∀ q ∈ Ioo s t,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioo s t, ∀ y ∈ interior Kset,
      DifferentiableAt Real (fun r ↦ A r y) q)
    (hevolution : ∀ q ∈ Ioo s t, ∀ y ∈ interior Kset,
      deriv (fun r ↦ A r y) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun z ↦ A q z) y +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun z ↦ A q z) y (X q y) +
          reaction q y (A q y)) :
    ∀ q ∈ Icc s t, ∀ y ∈ Kset,
      (k : Real) * f q y ≤ (hAsymm q y).lowerKyFanSum k := by
  intro q hq y hy
  by_cases hst : s < t
  · have hinner : ∀ r ∈ Ico s t,
        (k : Real) * f r y ≤ (hAsymm r y).lowerKyFanSum k := by
      intro r hr
      have hsub : Icc s r ⊆ Icc s t :=
        fun a ha => ⟨ha.1, ha.2.trans hr.2.le⟩
      have hsubInterior : Ioc s r ⊆ Ioo s t :=
        fun a ha => ⟨ha.1, ha.2.trans_lt hr.2⟩
      exact mul_le_lowerKyFanSum_on_compact_set_of_subsolution
        (I := I) G cov hcov hT hs (hr.2.le.trans ht) hkpos hk hKset hKsetInterior
        A hAsymm (fun a ha => hApos a (hsub ha))
        (hphiCont.mono fun p hp => ⟨hsub hp.1, hp.2⟩)
        (fun a ha => hR a (hsub ha)) X reaction hreactionNull
        (fun a ha => hreactionLip a (hsubInterior ha)) f
        (hfCont.mono fun p hp => ⟨hsub hp.1, hp.2⟩) hfInitial
        (fun a ha => hfBoundary a (hsub ha))
        (fun a ha => hfTime a (hsubInterior ha))
        (fun a ha => hfSpace a (hsubInterior ha))
        (fun a ha => hfGrad a (hsubInterior ha)) hc
        (fun a ha => hfSubsolution a (hsubInterior ha))
        (fun a ha => hGconn a (hsubInterior ha))
        (fun a ha => hAt a (hsubInterior ha))
        (fun a ha => hevolution a (hsubInterior ha)) r ⟨hr.1, le_rfl⟩ y hy
    have hfTimeCont : ContinuousOn (fun r => (k : Real) * f r y) (Icc s t) :=
      continuousOn_const.mul (hfCont.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ⟨hr, hy⟩))
    have hmap : MapsTo (fun r : Real => (r, y)) (Icc s t)
        (Icc s t ×ˢ Kset) := fun r hr => ⟨hr, hy⟩
    have hpair : Continuous (fun r : Real => (r, y)) :=
      continuous_id.prodMk continuous_const
    have hphiTimeCont : ContinuousOn
        (fun r => (hAsymm r y).lowerKyFanSum k) (Icc s t) := by
      simpa only [Function.comp_apply] using
        hphiCont.comp' hpair.continuousOn hmap
    exact le_on_closure hinner
      (by simpa only [closure_Ico hst.ne] using hfTimeCont)
      (by simpa only [closure_Ico hst.ne] using hphiTimeCont)
      (by simpa only [closure_Ico hst.ne] using hq)
  · have hqs : q = s := by linarith [hq.1, hq.2]
    simpa only [hqs] using hfInitial y hy

theorem lowerKyFanSum_dirichlet_barrier_pos_on_compact_set
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ y, FiniteDimensional Real (V y)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (cov : Real → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : Real} (hT : 0 < T) {s t : Real}
    (hs : 0 ≤ s) (ht : t ≤ T)
    {k : Nat} (hkpos : 0 < k) (hk : k ≤ Module.finrank Real F)
    {Kset : Set M} (hKset : IsCompact Kset)
    (hKsetInterior : interior Kset ⊆ I.interior M)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M ↦ V x →L[Real] V x)⟯)
    (hAsymm : ∀ q y,
      ((A q y : V y →L[Real] V y) : V y →ₗ[Real] V y).IsSymmetric)
    (hApos : ∀ q ∈ Icc s t, ∀ y ∈ Kset, (A q y).IsPositive)
    (hphiCont : ContinuousOn (fun p : Real × M ↦
      (hAsymm p.1 p.2).lowerKyFanSum k) (Icc s t ×ˢ Kset))
    {R : Real} (hR : ∀ q ∈ Icc s t, ∀ y ∈ Kset, ‖A q y‖ ≤ R)
    (X : Real → (y : M) → TangentSpace I y)
    (reaction : Real → (y : M) →
      (V y →L[Real] V y) → V y →L[Real] V y)
    (hreactionNull : ∀ q y,
      satisfiesNullEigenvectorCondition (reaction q y))
    {Klip : NNReal}
    (hreactionLip : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      LipschitzOnWith Klip (reaction q y)
        {B : V y →L[Real] V y | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (f : Real → M → Real)
    (hfCont : ContinuousOn (fun p : Real × M ↦ f p.1 p.2)
      (Icc s t ×ˢ Kset))
    (hfInitial : ∀ y ∈ Kset,
      (k : Real) * f s y ≤ (hAsymm s y).lowerKyFanSum k)
    (hfBoundary : ∀ q ∈ Icc s t, ∀ y ∈ frontier Kset, f q y = 0)
    (hfTime : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      DifferentiableAt Real (fun r ↦ f r y) q)
    (hfSpace : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      MDifferentiableAt I 𝓘(Real, Real) (f q) y)
    (hfGrad : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      MDiffAt (T% fun z : M ↦
        gradientFun (I := I) (G.metric q) (f q) z) y)
    {c epsilon : Real} (hc : (Klip : Real) < c) (hepsilon : 0 < epsilon)
    (hfEquation : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      parabolicOperatorWithDrift (I := I) G T X f q y = -c * f q y)
    (hGconn : ∀ q ∈ Ioc s t,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      DifferentiableAt Real (fun r ↦ A r y) q)
    (hevolution : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      deriv (fun r ↦ A r y) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun z ↦ A q z) y +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun z ↦ A q z) y (X q y) +
          reaction q y (A q y)) :
    ∀ q ∈ Icc s t, ∀ y ∈ Kset,
      0 < (hAsymm q y).lowerKyFanSum k +
        (k : Real) * (epsilon * Real.exp (c * (q - s)) - f q y) := by
  apply lowerKyFanSum_barrier_pos_on_compact_set_of_subsolution
    (I := I) G cov hcov hT hs ht hkpos hk hKset hKsetInterior
      A hAsymm hApos hphiCont hR X reaction hreactionNull hreactionLip
      f hfCont hfInitial ?_
      hfTime hfSpace hfGrad hc hepsilon ?_ hGconn hAt hevolution
  · intro q hq y hy
    have hyK : y ∈ Kset := hKset.isClosed.closure_eq ▸ frontier_subset_closure hy
    rw [hfBoundary q hq y hy, mul_zero]
    exact LinearMap.IsSymmetric.lowerKyFanSum_nonneg
      ((ContinuousLinearMap.isPositive_toLinearMap_iff (A q y)).mpr
        (hApos q hq y hyK)) k
  · intro q hq y hy _
    exact (hfEquation q hq y hy).le

theorem lowerKyFanSum_pos_on_compact_set_of_dirichlet_solution
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ y, FiniteDimensional Real (V y)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (cov : Real → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : Real} (hT : 0 < T) {s t : Real}
    (hs : 0 ≤ s) (ht : t ≤ T)
    {k : Nat} (hkpos : 0 < k) (hk : k ≤ Module.finrank Real F)
    {Kset : Set M} (hKset : IsCompact Kset)
    (hKsetInterior : interior Kset ⊆ I.interior M)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M ↦ V x →L[Real] V x)⟯)
    (hAsymm : ∀ q y,
      ((A q y : V y →L[Real] V y) : V y →ₗ[Real] V y).IsSymmetric)
    (hApos : ∀ q ∈ Icc s t, ∀ y ∈ Kset, (A q y).IsPositive)
    (hphiCont : ContinuousOn (fun p : Real × M ↦
      (hAsymm p.1 p.2).lowerKyFanSum k) (Icc s t ×ˢ Kset))
    {R : Real} (hR : ∀ q ∈ Icc s t, ∀ y ∈ Kset, ‖A q y‖ ≤ R)
    (X : Real → (y : M) → TangentSpace I y)
    (reaction : Real → (y : M) →
      (V y →L[Real] V y) → V y →L[Real] V y)
    (hreactionNull : ∀ q y,
      satisfiesNullEigenvectorCondition (reaction q y))
    {Klip : NNReal}
    (hreactionLip : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      LipschitzOnWith Klip (reaction q y)
        {B : V y →L[Real] V y | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (f : Real → M → Real)
    (hfCont : ContinuousOn (fun p : Real × M ↦ f p.1 p.2)
      (Icc s t ×ˢ Kset))
    (hfInitial : ∀ y ∈ Kset,
      (k : Real) * f s y ≤ (hAsymm s y).lowerKyFanSum k)
    (hfBoundary : ∀ q ∈ Icc s t, ∀ y ∈ frontier Kset, f q y = 0)
    (hfPos : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset, 0 < f q y)
    (hfTime : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      DifferentiableAt Real (fun r ↦ f r y) q)
    (hfSpace : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      MDifferentiableAt I 𝓘(Real, Real) (f q) y)
    (hfGrad : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      MDiffAt (T% fun z : M ↦
        gradientFun (I := I) (G.metric q) (f q) z) y)
    {c : Real} (hc : (Klip : Real) < c)
    (hfEquation : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      parabolicOperatorWithDrift (I := I) G T X f q y = -c * f q y)
    (hGconn : ∀ q ∈ Ioc s t,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      DifferentiableAt Real (fun r ↦ A r y) q)
    (hevolution : ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      deriv (fun r ↦ A r y) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun z ↦ A q z) y +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun z ↦ A q z) y (X q y) +
          reaction q y (A q y)) :
    ∀ q ∈ Ioc s t, ∀ y ∈ interior Kset,
      0 < (hAsymm q y).lowerKyFanSum k := by
  intro q hq y hy
  have hkReal : 0 < (k : Real) := by exact_mod_cast hkpos
  apply (mul_pos hkReal (hfPos q hq y hy)).trans_le
  apply mul_le_lowerKyFanSum_on_compact_set_of_subsolution
    (I := I) G cov hcov hT hs ht hkpos hk hKset hKsetInterior
      A hAsymm hApos hphiCont hR X reaction hreactionNull hreactionLip
      f hfCont hfInitial ?_
      hfTime hfSpace hfGrad hc
      (fun r hr z hz _ ↦ (hfEquation r hr z hz).le)
      hGconn hAt hevolution q ⟨hq.1.le, hq.2⟩ y (interior_subset hy)
  intro r hr z hz
  have hzK : z ∈ Kset := hKset.isClosed.closure_eq ▸ frontier_subset_closure hz
  rw [hfBoundary r hr z hz, mul_zero]
  exact LinearMap.IsSymmetric.lowerKyFanSum_nonneg
    ((ContinuousLinearMap.isPositive_toLinearMap_iff (A r z)).mpr
      (hApos r hr z hzK)) k

end PositiveSystem
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/KyFanBarrier.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/RankSpreading.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff Manifold Topology

universe u

variable {X : Type u}

theorem rank_eq_at_positive_time_of_spreading
    {rank : Real → X → Nat} {T : Real}
    (hlower : ∀ t ∈ Ioc 0 T, ∀ x,
      ∀ᶠ s in 𝓝[Icc 0 T] t, rank t x ≤ rank s x)
    (hspread : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ x y, rank s x ≤ rank t y)
    {t : Real} (ht : t ∈ Ioc 0 T) (x y : X) :
    rank t x = rank t y := by
  have hsubset : Ioo 0 t ⊆ Icc 0 T := by
    intro s hs
    exact ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hxy : rank t x ≤ rank t y := by
    have hev : ∀ᶠ s in 𝓝[Ioo 0 t] t, rank t x ≤ rank s x :=
      (hlower t ht x).filter_mono (nhdsWithin_mono t hsubset)
    have hmem : ∀ᶠ s in 𝓝[Ioo 0 t] t, s ∈ Ioo 0 t := self_mem_nhdsWithin
    let _ : (𝓝[Ioo 0 t] t).NeBot := right_nhdsWithin_Ioo_neBot ht.1
    obtain ⟨s, hs_mem, hs_rank⟩ := (hmem.and hev).exists
    exact hs_rank.trans (hspread hs_mem.1.le hs_mem.2 ht.2 x y)
  have hyx : rank t y ≤ rank t x := by
    have hev : ∀ᶠ s in 𝓝[Ioo 0 t] t, rank t y ≤ rank s y :=
      (hlower t ht y).filter_mono (nhdsWithin_mono t hsubset)
    have hmem : ∀ᶠ s in 𝓝[Ioo 0 t] t, s ∈ Ioo 0 t := self_mem_nhdsWithin
    let _ : (𝓝[Ioo 0 t] t).NeBot := right_nhdsWithin_Ioo_neBot ht.1
    obtain ⟨s, hs_mem, hs_rank⟩ := (hmem.and hev).exists
    exact hs_rank.trans (hspread hs_mem.1.le hs_mem.2 ht.2 y x)
  exact le_antisymm hxy hyx

theorem rank_monotoneOn_of_spreading
    {rank : Real → X → Nat} {T : Real}
    (hspread : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ x y, rank s x ≤ rank t y)
    (x : X) : MonotoneOn (fun t => rank t x) (Ioc 0 T) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact hspread hs.1.le hlt ht.2 x x

theorem rank_eq_on_left_interval_of_spreading
    {rank : Real → X → Nat} {T : Real}
    (hlower : ∀ t ∈ Ioc 0 T, ∀ x,
      ∀ᶠ s in 𝓝[Icc 0 T] t, rank t x ≤ rank s x)
    (hspread : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ x y, rank s x ≤ rank t y)
    {t : Real} (ht : t ∈ Ioc 0 T) (x : X) :
    ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t, rank s x = rank t x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hlower t ht x)
  let ε := min δ t
  have hεpos : 0 < ε := lt_min hδ ht.1
  have hεt : ε ≤ t := min_le_right δ t
  have hεδ : ε ≤ δ := min_le_left δ t
  refine ⟨ε, ⟨hεpos, hεt⟩, ?_⟩
  intro s hs
  have hs0 : 0 < s := by linarith [hs.1, hεt]
  have hsT : s ≤ T := hs.2.trans ht.2
  have hdist : dist s t < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
    linarith [hs.1, hεδ]
  have hlowerst : rank t x ≤ rank s x :=
    hball ⟨Metric.mem_ball.mpr hdist, ⟨hs0.le, hsT⟩⟩
  have hupperst : rank s x ≤ rank t x := by
    rcases hs.2.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact hspread hs0.le hlt ht.2 x x
  exact le_antisymm hupperst hlowerst

theorem exists_rank_eq_on_initial_interval_of_spreading
    [Nonempty X] {rank : Real → X → Nat} {T : Real}
    (hT : 0 < T)
    (hspread : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ x y, rank s x ≤ rank t y) :
    ∃ δ ∈ Ioc 0 T, ∃ q : Nat, ∀ t ∈ Ioc 0 δ, ∀ x, rank t x = q := by
  let values : Set Nat := {q | ∃ t ∈ Ioc 0 T, ∃ x, rank t x = q}
  have hvalues : values.Nonempty := by
    exact ⟨rank T (Classical.choice inferInstance), T, ⟨hT, le_rfl⟩,
      Classical.choice inferInstance, rfl⟩
  let q := sInf values
  have hqmem : q ∈ values := Nat.sInf_mem hvalues
  obtain ⟨tstar, htstar, xstar, hxstar⟩ := hqmem
  refine ⟨tstar / 2,
    ⟨half_pos htstar.1, (half_le_self htstar.1.le).trans htstar.2⟩, q, ?_⟩
  intro t ht x
  have htT : t ∈ Ioc 0 T :=
    ⟨ht.1, ht.2.trans ((half_le_self htstar.1.le).trans htstar.2)⟩
  have hqle : q ≤ rank t x := Nat.sInf_le ⟨t, htT, x, rfl⟩
  have httstar : t < tstar := by linarith [ht.2, htstar.1]
  have hle : rank t x ≤ q := by
    rw [← hxstar]
    exact hspread ht.1.le httstar htstar.2 x xstar
  exact le_antisymm hle hqle

theorem rank_spatially_constant_and_locally_constant_from_left_of_spreading
    [Nonempty X] {rank : Real → X → Nat} {T : Real}
    (hT : 0 < T)
    (hlower : ∀ t ∈ Ioc 0 T, ∀ x,
      ∀ᶠ s in 𝓝[Icc 0 T] t, rank t x ≤ rank s x)
    (hspread : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ x y, rank s x ≤ rank t y) :
    (∀ t ∈ Ioc 0 T, ∀ x y, rank t x = rank t y) ∧
      (∀ x, MonotoneOn (fun t => rank t x) (Ioc 0 T)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x,
        ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t, rank s x = rank t x) ∧
      ∃ δ ∈ Ioc 0 T, ∃ q : Nat,
        ∀ t ∈ Ioc 0 δ, ∀ x, rank t x = q := by
  refine ⟨?_, ?_, ?_, exists_rank_eq_on_initial_interval_of_spreading hT hspread⟩
  · intro t ht x y
    exact rank_eq_at_positive_time_of_spreading hlower hspread ht x y
  · intro x
    exact rank_monotoneOn_of_spreading hspread x
  · intro t ht x
    exact rank_eq_on_left_interval_of_spreading hlower hspread ht x

theorem exists_positive_time_rank_function_of_spreading
    [Nonempty X] {rank : ℝ → X → ℕ} {T : ℝ} (hT : 0 < T)
    (hlower : ∀ t ∈ Ioc 0 T, ∀ x,
      ∀ᶠ s in 𝓝[Icc 0 T] t, rank t x ≤ rank s x)
    (hspread : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ x y, rank s x ≤ rank t y) :
    ∃ ρ : ℝ → ℕ,
      (∀ t ∈ Ioc 0 T, ∀ x, rank t x = ρ t) ∧
      MonotoneOn ρ (Ioc 0 T) ∧
      (∀ t ∈ Ioc 0 T, ∃ ε ∈ Ioc 0 t,
        ∀ s ∈ Ioc (t - ε) t, ρ s = ρ t) ∧
      (∃ δ ∈ Ioc 0 T, ∀ t ∈ Ioc 0 δ, ρ t = ρ δ) ∧
      (ρ '' Ioc 0 T).Finite := by
  classical
  let x : X := Classical.choice inferInstance
  let ρ : ℝ → ℕ := fun t => rank t x
  obtain ⟨hspace, hmono, hleft, δ, hδ, q, hinit⟩ :=
    rank_spatially_constant_and_locally_constant_from_left_of_spreading hT hlower hspread
  refine ⟨ρ, (fun t ht y => hspace t ht y x), hmono x,
    (fun t ht => hleft t ht x), ?_, ?_⟩
  · exact ⟨δ, hδ, fun t ht => (hinit t ht x).trans (hinit δ ⟨hδ.1, le_rfl⟩ x).symm⟩
  · apply (finite_Iic (ρ T)).subset
    rintro _ ⟨t, ht, rfl⟩
    exact hmono x ht ⟨hT, le_rfl⟩ ht.2

theorem rank_finite_interval_partition_of_spreading
    [Nonempty X] {rank : ℝ → X → ℕ} {T : ℝ} (hT : 0 < T)
    (hlower : ∀ t ∈ Ioc 0 T, ∀ x,
      ∀ᶠ s in 𝓝[Icc 0 T] t, rank t x ≤ rank s x)
    (hspread : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ x y, rank s x ≤ rank t y)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) :
    ∃ Q : Finset ℕ,
      Icc a b = ⋃ q ∈ Q, {t | t ∈ Icc a b ∧ ∀ x, rank t x = q} ∧
      (Q : Set ℕ).PairwiseDisjoint
        (fun q => {t | t ∈ Icc a b ∧ ∀ x, rank t x = q}) ∧
      ∀ q ∈ Q, {t | t ∈ Icc a b ∧ ∀ x, rank t x = q}.Nonempty ∧
        ∃ l u : ℝ, a ≤ l ∧ l ≤ u ∧ u ≤ b ∧
          ({t | t ∈ Icc a b ∧ ∀ x, rank t x = q} = Icc a u ∧
              (∀ x, rank a x = q) ∨
            {t | t ∈ Icc a b ∧ ∀ x, rank t x = q} = Ioc l u ∧
              ¬ ∀ x, rank a x = q) := by
  obtain ⟨ρ, hspace, hmono, hleft, -, hfinite⟩ :=
    exists_positive_time_rank_function_of_spreading hT hlower hspread
  have hsub : Icc a b ⊆ Ioc 0 T := by
    intro t ht
    exact ⟨ha.trans_le ht.1, ht.2.trans hb⟩
  have hfiber (q : ℕ) :
      {t | t ∈ Icc a b ∧ ∀ x, rank t x = q} =
        {t | t ∈ Icc a b ∧ ρ t = q} := by
    ext t
    constructor
    · intro ht
      exact ⟨ht.1, (hspace t (hsub ht.1) (Classical.choice inferInstance)).symm.trans
        (ht.2 (Classical.choice inferInstance))⟩
    · intro ht
      exact ⟨ht.1, fun x => (hspace t (hsub ht.1) x).trans ht.2⟩
  have hqa (q : ℕ) : (∀ x, rank a x = q) ↔ ρ a = q := by
    constructor
    · intro hq
      exact (hspace a (hsub ⟨le_rfl, hab⟩) (Classical.choice inferInstance)).symm.trans
        (hq (Classical.choice inferInstance))
    · intro hq x
      exact (hspace a (hsub ⟨le_rfl, hab⟩) x).trans hq
  have hparts := exists_finite_level_set_partition_of_monotoneOn_left_constant
    (hfinite.subset (image_mono hsub)) (hmono.mono hsub) (by
      intro t ht
      obtain ⟨ε, hε, hconst⟩ := hleft t (hsub ⟨ht.1.le, ht.2⟩)
      exact ⟨ε, hε.1, fun s _ hs hst => hconst s ⟨hs, hst⟩⟩)
  simpa only [hfiber, hqa] using hparts

universe v

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

theorem finrank_range_eq_at_positive_time_of_spreading
    {A : ℝ → X → {B : E →L[ℝ] E // B.IsPositive}} {T : ℝ}
    (hcontinuous : ∀ x, ContinuousOn (fun t => A t x) (Icc 0 T))
    (hspread : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T → ∀ x y,
      Module.finrank ℝ (A s x).1.range ≤
        Module.finrank ℝ (A t y).1.range)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x y : X) :
    Module.finrank ℝ (A t x).1.range =
      Module.finrank ℝ (A t y).1.range := by
  apply rank_eq_at_positive_time_of_spreading
    (rank := fun s z => Module.finrank ℝ (A s z).1.range)
    (T := T) (t := t)
  · intro s hs z
    exact ContinuousLinearMap.IsPositive.eventually_finrank_range_ge_of_tendsto
      (hcontinuous z s ⟨hs.1.le, hs.2⟩)
  · exact hspread
  · exact ht

theorem finrank_range_le_of_lowerKyFanSum_pos_spreading
    {A : ℝ → X → {B : E →L[ℝ] E // B.IsPositive}} {T : ℝ}
    (hkyfan : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T → ∀ x y,
      ∀ k : ℕ, 1 ≤ k → k ≤ Module.finrank ℝ E →
        0 < ((A s x).2.toLinearMap.isSymmetric.lowerKyFanSum k) →
        0 < ((A t y).2.toLinearMap.isSymmetric.lowerKyFanSum k))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (x y : X) :
    Module.finrank ℝ (A s x).1.range ≤
      Module.finrank ℝ (A t y).1.range := by
  exact LinearMap.IsPositive.finrank_range_le_of_lowerKyFanSum_pos
    (A s x).2.toLinearMap (A t y).2.toLinearMap
    (fun k hk₁ hkE hkpos => hkyfan hs hst ht x y k hk₁ hkE hkpos)

theorem finrank_range_le_of_lowerKyFanSum_pos_spreading_of_finrank_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {A : E →L[ℝ] E} {B : F →L[ℝ] F}
    (hA : A.IsPositive) (hB : B.IsPositive)
    (hfinrank : Module.finrank ℝ E = Module.finrank ℝ F)
    (hkyfan : ∀ k : ℕ, 1 ≤ k → k ≤ Module.finrank ℝ E →
      0 < hA.toLinearMap.isSymmetric.lowerKyFanSum k →
      0 < hB.toLinearMap.isSymmetric.lowerKyFanSum k) :
    Module.finrank ℝ A.range ≤ Module.finrank ℝ B.range :=
  LinearMap.IsPositive.finrank_range_le_of_lowerKyFanSum_pos_of_finrank_eq
    hA.toLinearMap hB.toLinearMap hfinrank hkyfan

theorem finrank_range_spatially_constant_and_locally_constant_from_lowerKyFanSum_pos
    [Nonempty X]
    {A : ℝ → X → {B : E →L[ℝ] E // B.IsPositive}} {T : ℝ}
    (hT : 0 < T)
    (hcontinuous : ∀ x, ContinuousOn (fun t => A t x) (Icc 0 T))
    (hkyfan : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T → ∀ x y,
      ∀ k : ℕ, 1 ≤ k → k ≤ Module.finrank ℝ E →
        0 < ((A s x).2.toLinearMap.isSymmetric.lowerKyFanSum k) →
        0 < ((A t y).2.toLinearMap.isSymmetric.lowerKyFanSum k)) :
    (∀ t ∈ Ioc 0 T, ∀ x y,
      Module.finrank ℝ (A t x).1.range =
        Module.finrank ℝ (A t y).1.range) ∧
      (∀ x, MonotoneOn
        (fun t => Module.finrank ℝ (A t x).1.range) (Ioc 0 T)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x,
        ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
          Module.finrank ℝ (A s x).1.range =
            Module.finrank ℝ (A t x).1.range) ∧
      ∃ δ ∈ Ioc 0 T, ∃ q : Nat, ∀ t ∈ Ioc 0 δ, ∀ x,
        Module.finrank ℝ (A t x).1.range = q := by
  refine rank_spatially_constant_and_locally_constant_from_left_of_spreading
    hT ?_ ?_
  · intro t ht x
    exact ContinuousLinearMap.IsPositive.eventually_finrank_range_ge_of_tendsto
      (hcontinuous x t ⟨ht.1.le, ht.2⟩)
  · intro s t hs hst ht x y
    exact finrank_range_le_of_lowerKyFanSum_pos_spreading
      hkyfan hs hst ht x y

theorem finrank_range_spatially_constant_and_locally_constant_from_left_of_spreading
    [Nonempty X]
    {A : ℝ → X → {B : E →L[ℝ] E // B.IsPositive}} {T : ℝ}
    (hT : 0 < T)
    (hcontinuous : ∀ x, ContinuousOn (fun t => A t x) (Icc 0 T))
    (hspread : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T → ∀ x y,
      Module.finrank ℝ (A s x).1.range ≤
        Module.finrank ℝ (A t y).1.range) :
    (∀ t ∈ Ioc 0 T, ∀ x y,
      Module.finrank ℝ (A t x).1.range =
        Module.finrank ℝ (A t y).1.range) ∧
      (∀ x, MonotoneOn
        (fun t => Module.finrank ℝ (A t x).1.range) (Ioc 0 T)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x,
        ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
          Module.finrank ℝ (A s x).1.range =
            Module.finrank ℝ (A t x).1.range) ∧
      ∃ δ ∈ Ioc 0 T, ∃ q : Nat, ∀ t ∈ Ioc 0 δ, ∀ x,
        Module.finrank ℝ (A t x).1.range = q := by
  apply rank_spatially_constant_and_locally_constant_from_left_of_spreading
    hT _ hspread
  intro t ht x
  exact ContinuousLinearMap.IsPositive.eventually_finrank_range_ge_of_tendsto
    (hcontinuous x t ⟨ht.1.le, ht.2⟩)

private theorem exists_uniform_lower_bound_near_terminal_time
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {K : Set M} (hK : IsCompact K) {s t : Real} (hst : s ≤ t)
    (phi : Real → M → Real)
    (hphi : ContinuousOn (fun p : Real × M => phi p.1 p.2) (Icc s t ×ˢ K))
    (hpos : ∀ x ∈ K, 0 < phi t x) :
    ∃ delta eta : Real, 0 < delta ∧ 0 < eta ∧
      ∀ q ∈ Icc s t, t - delta < q → ∀ x ∈ K, eta ≤ phi q x := by
  have hslice : ContinuousOn (phi t) K := hphi.comp
    (continuous_const.prodMk continuous_id).continuousOn
    (fun x hx => ⟨⟨hst, le_rfl⟩, hx⟩)
  obtain ⟨m, hm, hmin⟩ := hK.exists_forall_le' hslice hpos
  let slab : Set (Real × M) := Icc s t ×ˢ K
  let bad : Set (Real × M) :=
    slab ∩ (fun p : Real × M => phi p.1 p.2) ⁻¹' Iic (m / 2)
  have hslab : IsCompact slab := isCompact_Icc.prod hK
  have hbadClosed : IsClosed bad :=
    hphi.preimage_isClosed_of_isClosed hslab.isClosed isClosed_Iic
  have hbad : IsCompact bad := hslab.of_isClosed_subset hbadClosed (fun _ hp => hp.1)
  by_cases hbadNe : bad.Nonempty
  · obtain ⟨p, hp, hpmax⟩ := hbad.exists_isMaxOn hbadNe continuous_fst.continuousOn
    have hpt : p.1 < t := by
      apply lt_of_le_of_ne hp.1.1.2
      intro heq
      have hvalue : phi p.1 p.2 ≤ m / 2 := hp.2
      have hlower := hmin p.2 hp.1.2
      rw [heq] at hvalue
      linarith only [hm, hvalue, hlower]
    refine ⟨t - p.1, m / 2, sub_pos.mpr hpt, half_pos hm, ?_⟩
    intro q hq hlate x hx
    by_contra hfail
    have hqx : (q, x) ∈ bad := ⟨⟨hq, hx⟩, (lt_of_not_ge hfail).le⟩
    have hmax : q ≤ p.1 := hpmax hqx
    linarith only [hlate, hmax]
  · refine ⟨1, m / 2, by norm_num, half_pos hm, ?_⟩
    intro q hq hlate x hx
    by_contra hfail
    exact hbadNe ⟨(q, x), ⟨⟨hq, hx⟩, (lt_of_not_ge hfail).le⟩⟩

variable {EModel : Type*} [NormedAddCommGroup EModel] [NormedSpace ℝ EModel]
  [FiniteDimensional ℝ EModel]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EModel H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private theorem exists_smooth_bump_mul_le_of_pos_on
    {phi : M → ℝ} {K : Set M} {x : M} (hphi : ContinuousAt phi x)
    (hphiNonneg : ∀ y ∈ K, 0 ≤ phi y)
    (hx : 0 < phi x) {U : Set M} (hU : U ∈ 𝓝 x)
    {k : ℕ} (hk : 0 < k) :
    ∃ f : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ y, 0 ≤ f y) ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ 0 < f x ∧
      ∀ y ∈ K, (k : ℝ) * f y ≤ phi y := by
  let U' : Set M := U ∩ phi ⁻¹' Ioi (phi x / 2)
  have hU' : U' ∈ 𝓝 x := by
    refine inter_mem hU (hphi.preimage_mem_nhds ?_)
    exact isOpen_Ioi.mem_nhds (half_lt_self hx)
  obtain ⟨chi, -, hchi⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp hU'
  let a : ℝ := phi x / (2 * (k : ℝ))
  let f : M → ℝ := fun y ↦ a * chi y
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
  have ha : 0 < a := div_pos hx (mul_pos zero_lt_two hkReal)
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contMDiff_const.mul chi.contMDiff
  · intro y
    exact mul_nonneg ha.le chi.nonneg
  · exact chi.hasCompactSupport.mul_left
  · exact tsupport_mul_subset_right.trans (hchi.trans inter_subset_left)
  · rw [show f x = a * chi x by rfl, chi.eq_one, mul_one]
    exact ha
  · intro y hyK
    by_cases hy : chi y = 0
    · simp only [f, hy, mul_zero, mul_zero]
      exact hphiNonneg y hyK
    · have hyU' : y ∈ U' := hchi (subset_tsupport _ hy)
      have hyphi : phi x / 2 < phi y := hyU'.2
      have hchile : chi y ≤ 1 := chi.le_one
      dsimp only [f, a]
      calc
        (k : ℝ) * (phi x / (2 * (k : ℝ)) * chi y) =
            phi x / 2 * chi y := by field_simp
        _ ≤ phi x / 2 := by
          exact mul_le_of_le_one_right (half_pos hx).le hchile
        _ ≤ phi y := hyphi.le

namespace PositiveSystem

open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem lowerKyFanSum_pos_on_annulus
    [VectorBundle Real EModel (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ y, FiniteDimensional Real (V y)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (cov : Real → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T s t : Real} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    {k : Nat} (hkpos : 0 < k) (hk : k ≤ Module.finrank Real F)
    (rho : M → Real) (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    {r R : Real} (hrR : r < R)
    (hK : IsCompact {y : M | r ≤ rho y ∧ rho y ≤ R})
    (hKInterior : interior {y : M | r ≤ rho y ∧ rho y ≤ R} ⊆ I.interior M)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M ↦ V x →L[Real] V x)⟯)
    (hAsymm : ∀ q y,
      ((A q y : V y →L[Real] V y) : V y →ₗ[Real] V y).IsSymmetric)
    (hApos : ∀ q ∈ Icc s t, ∀ y ∈ {y : M | r ≤ rho y ∧ rho y ≤ R},
      (A q y).IsPositive)
    (hphiCont : ContinuousOn (fun p : Real × M ↦
      (hAsymm p.1 p.2).lowerKyFanSum k)
      (Icc s t ×ˢ {y : M | r ≤ rho y ∧ rho y ≤ R}))
    {B : Real} (hB : ∀ q ∈ Icc s t,
      ∀ y ∈ {y : M | r ≤ rho y ∧ rho y ≤ R}, ‖A q y‖ ≤ B)
    (X : Real → (y : M) → TangentSpace I y)
    (reaction : Real → (y : M) →
      (V y →L[Real] V y) → V y →L[Real] V y)
    (hreactionNull : ∀ q y, satisfiesNullEigenvectorCondition (reaction q y))
    {Klip : NNReal}
    (hreactionLip : ∀ q ∈ Ioc s t,
      ∀ y ∈ interior {y : M | r ≤ rho y ∧ rho y ≤ R},
      LipschitzOnWith Klip (reaction q y)
        {D : V y →L[Real] V y | D.IsPositive ∧ ‖D‖ ≤ 2 * B})
    (hgrad : ContinuousOn (fun p : Real × M =>
      (G.metric p.1).inner p.2
        (gradientFun (I := I) (G.metric p.1) rho p.2)
        (gradientFun (I := I) (G.metric p.1) rho p.2))
      (Icc s t ×ˢ {x : M | r ≤ rho x ∧ rho x ≤ R}))
    (hgrad_ne : ∀ q ∈ Icc s t, ∀ x ∈ {x : M | r ≤ rho x ∧ rho x ≤ R},
      gradientFun (I := I) (G.metric q) rho x ≠ 0)
    (hheat : ContinuousOn (fun p : Real × M =>
      heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
      (Icc s t ×ˢ {x : M | r ≤ rho x ∧ rho x ≤ R}))
    (hinner : ∀ y, rho y = r → 0 < (hAsymm t y).lowerKyFanSum k)
    (hGconn : ∀ q ∈ Ioc s t,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc s t, ∀ y ∈ interior {y : M | r ≤ rho y ∧ rho y ≤ R},
      DifferentiableAt Real (fun a ↦ A a y) q)
    (hevolution : ∀ q ∈ Ioc s t,
      ∀ y ∈ interior {y : M | r ≤ rho y ∧ rho y ≤ R},
      deriv (fun a ↦ A a y) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun z ↦ A q z) y +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun z ↦ A q z) y (X q y) +
          reaction q y (A q y)) :
    ∀ y ∈ {y : M | r ≤ rho y ∧ rho y < R},
      0 < (hAsymm t y).lowerKyFanSum k := by
  intro z hz
  have hzK : z ∈ {y : M | r ≤ rho y ∧ rho y ≤ R} := ⟨hz.1, hz.2.le⟩
  let _ : NeZero (Module.finrank Real EModel) := ⟨by
    intro hzero
    let _ : Subsingleton EModel := (Module.finrank_zero_iff (R := Real) (M := EModel)).mp hzero
    let _ : Subsingleton (TangentSpace I z) := by unfold TangentSpace; infer_instance
    exact hgrad_ne t ⟨hst.le, le_rfl⟩ z hzK (Subsingleton.elim _ _)⟩
  let K : Set M := {y : M | r ≤ rho y ∧ rho y ≤ R}
  let L : Set M := {y : M | rho y = r}
  have hLK : L ⊆ K := by
    intro y hy
    change rho y = r at hy
    exact ⟨hy.ge, hy.le.trans hrR.le⟩
  have hL : IsCompact L := hK.of_isClosed_subset
    (isClosed_eq hrho.continuous continuous_const) hLK
  have hphiL : ContinuousOn (fun p : Real × M =>
      (hAsymm p.1 p.2).lowerKyFanSum k) (Icc s t ×ˢ L) :=
    hphiCont.mono (fun _ hp => ⟨hp.1, hLK hp.2⟩)
  obtain ⟨delta, eta, hdelta, heta, hsource⟩ :=
    exists_uniform_lower_bound_near_terminal_time hL hst.le
      (fun q y => (hAsymm q y).lowerKyFanSum k) hphiL hinner
  have hkReal : 0 < (k : Real) := by exact_mod_cast hkpos
  let c : Real := (Klip : Real) + 1
  have hc : (Klip : Real) < c := by dsimp only [c]; linarith
  obtain ⟨f, hfSmooth, hfInitial, hfBound, hfOuter, hfEarly, hfFinal, hfP⟩ :=
    exists_annular_parabolic_subsolution G hs hst ht X rho hrho hrR hK
      hgrad hgrad_ne hheat (c := c) hdelta (div_pos heta hkReal)
  have hphiNonneg (q : Real) (hq : q ∈ Icc s t) (y : M) (hy : y ∈ K) :
      0 ≤ (hAsymm q y).lowerKyFanSum k :=
    LinearMap.IsSymmetric.lowerKyFanSum_nonneg
      ((ContinuousLinearMap.isPositive_toLinearMap_iff (A q y)).mpr (hApos q hq y hy)) k
  have hfSlice (q : Real) : ContMDiff I 𝓘(Real, Real) ∞ (f q) :=
    hfSmooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hfBoundary (q : Real) (hq : q ∈ Icc s t) (y : M) (hy : y ∈ frontier K) :
      (k : Real) * f q y ≤ (hAsymm q y).lowerKyFanSum k := by
    have hyK : y ∈ K := by
      have hycl : y ∈ closure K := frontier_subset_closure hy
      rwa [(show IsClosed K from hK.isClosed).closure_eq] at hycl
    have hnonpos (hf : f q y ≤ 0) :
        (k : Real) * f q y ≤ (hAsymm q y).lowerKyFanSum k :=
      (mul_nonpos_of_nonneg_of_nonpos hkReal.le hf).trans (hphiNonneg q hq y hyK)
    rcases DifferentialGeometry.Geometry.Boundary.frontier_levelSet_annulus_subset
        hrho.continuous hy with hyr | hyR
    · by_cases hqEarly : q ≤ t - delta
      · exact hnonpos (hfEarly q hq hqEarly y hyK)
      · have hsourceBound := hsource q hq (lt_of_not_ge hqEarly) y hyr
        apply le_trans ?_ hsourceBound
        have hmul := mul_le_mul_of_nonneg_left (hfBound q hq y hyK).le hkReal.le
        simpa only [mul_div_cancel₀ eta hkReal.ne'] using hmul
    · exact hnonpos (hfOuter q hq y hyK hyR)
  have hT : 0 < T := (hs.trans_lt hst).trans_le ht
  have hcomparison := mul_le_lowerKyFanSum_on_compact_set_of_subsolution
    G cov hcov hT hs ht hkpos hk hK hKInterior A hAsymm hApos hphiCont hB
      X reaction hreactionNull hreactionLip f hfSmooth.continuous.continuousOn
      (fun y hy => (mul_nonpos_of_nonneg_of_nonpos hkReal.le (hfInitial y hy)).trans
        (hphiNonneg s ⟨le_rfl, hst.le⟩ y hy)) hfBoundary
      (fun q _ y _ =>
        ((contMDiff_iff_contDiff.mp
          (hfSmooth.comp (contMDiff_id.prodMk contMDiff_const))).differentiable
          (by norm_num)) q)
      (fun q _ y _ => (hfSlice q).mdifferentiable (by simp) y)
      (fun q _ y _ => gradientFun_mdiffAt (I := I) (G.metric q) (hfSlice q) y)
      hc (fun q hq y hy _ => hfP q ⟨hq.1.le, hq.2⟩ y (interior_subset hy))
      hGconn hAt hevolution
  exact (mul_pos hkReal (hfFinal z hzK hz.2)).trans_le
    (hcomparison t ⟨hst.le, le_rfl⟩ z hzK)

theorem exists_lowerKyFanSum_positive_propagation_neighborhood
    [VectorBundle Real EModel (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ y, FiniteDimensional Real (V y)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (cov : Real → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T s t : Real} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    {Omega : Set M} (hOmega : IsOpen Omega) (hOmegaInterior : Omega ⊆ I.interior M)
    (a : M) (ha : a ∈ Omega)
    {k : Nat} (hkpos : 0 < k) (hk : k ≤ Module.finrank Real F)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M ↦ V x →L[Real] V x)⟯)
    (hAsymm : ∀ q y,
      ((A q y : V y →L[Real] V y) : V y →ₗ[Real] V y).IsSymmetric)
    (hApos : ∀ q ∈ Icc s t, ∀ y ∈ Omega, (A q y).IsPositive)
    (hphiCont : ContinuousOn (fun p : Real × M =>
      (hAsymm p.1 p.2).lowerKyFanSum k) (Icc s t ×ˢ Omega))
    (hA_bound : ∀ {K : Set M}, IsCompact K → K ⊆ Omega →
      ∃ B : Real, ∀ q ∈ Icc s t, ∀ y ∈ K, ‖A q y‖ ≤ B)
    (X : Real → (y : M) → TangentSpace I y)
    (reaction : Real → (y : M) →
      (V y →L[Real] V y) → V y →L[Real] V y)
    (hreactionNull : ∀ q y, satisfiesNullEigenvectorCondition (reaction q y))
    (hreactionLip : ∀ {K : Set M}, IsCompact K → K ⊆ Omega → ∀ B : Real,
      ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ y ∈ K,
        LipschitzOnWith Klip (reaction q y)
          {D : V y →L[Real] V y | D.IsPositive ∧ ‖D‖ ≤ 2 * B})
    (hgrad : ∀ (rho : M → Real), ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2)) (Icc s t ×ˢ Omega))
    (hheat : ∀ (rho : M → Real), ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2) (Icc s t ×ˢ Omega))
    (hGconn : ∀ q ∈ Ioc s t,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc s t, ∀ y ∈ Omega, DifferentiableAt Real (fun r ↦ A r y) q)
    (hevolution : ∀ q ∈ Ioc s t, ∀ y ∈ Omega,
      deriv (fun r ↦ A r y) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun z ↦ A q z) y +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun z ↦ A q z) y (X q y) +
          reaction q y (A q y)) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ Omega ∧
      ∀ x ∈ U, 0 < (hAsymm t x).lowerKyFanSum k →
        ∀ y ∈ U, 0 < (hAsymm t y).lowerKyFanSum k := by
  obtain ⟨U, hUopen, haU, hUcompact, hUOmega, hUprop⟩ :=
    SmoothBumpFunction.exists_annulus_neighborhood (I := I) a (hOmega.mem_nhds ha)
  refine ⟨U, hUopen, haU, hUcompact, hUOmega, ?_⟩
  intro x hx hxpos y hy
  by_cases hxy : x = y
  · subst y
    exact hxpos
  have hxOmega : x ∈ Omega := hUOmega (subset_closure hx)
  have htIcc : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
  have hphiWithin : ContinuousWithinAt (fun z => (hAsymm t z).lowerKyFanSum k) Omega x :=
    (hphiCont (t, x) ⟨htIcc, hxOmega⟩).comp
      (continuousAt_const.prodMk continuousAt_id).continuousWithinAt
      (fun z hz => ⟨htIcc, hz⟩)
  have hphiAt : ContinuousAt (fun z => (hAsymm t z).lowerKyFanSum k) x :=
    hphiWithin.continuousAt (hOmega.mem_nhds hxOmega)
  have hV : {z | 0 < (hAsymm t z).lowerKyFanSum k} ∈ nhds x :=
    hphiAt.preimage_mem_nhds (Ioi_mem_nhds hxpos)
  obtain ⟨rho, r, R, hrho, -, -, hrR, hK, hKOmega, hry, hyR, hinner, hgrad_ne⟩ :=
    hUprop x hx y hy hxy _ hV
  obtain ⟨B, hB⟩ := hA_bound hK hKOmega
  obtain ⟨Klip, hLip⟩ := hreactionLip hK hKOmega B
  exact lowerKyFanSum_pos_on_annulus G cov hcov hs hst ht hkpos hk rho hrho hrR hK
    (interior_subset.trans (hKOmega.trans hOmegaInterior)) A hAsymm
    (fun q hq z hz => hApos q hq z (hKOmega hz))
    (hphiCont.mono (fun p hp => ⟨hp.1, hKOmega hp.2⟩)) hB X reaction hreactionNull
    (fun q hq z hz => hLip q hq z (interior_subset hz))
    ((hgrad rho hrho).mono (fun p hp => ⟨hp.1, hKOmega hp.2⟩))
    (fun q _ z hz => hgrad_ne (G.metric q) z hz)
    ((hheat rho hrho).mono (fun p hp => ⟨hp.1, hKOmega hp.2⟩))
    hinner hGconn (fun q hq z hz => hAt q hq z (hKOmega (interior_subset hz)))
    (fun q hq z hz => hevolution q hq z (hKOmega (interior_subset hz))) y ⟨hry, hyR⟩

theorem lowerKyFanSum_pos_on_preconnected_open_set
    [VectorBundle Real EModel (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ y, FiniteDimensional Real (V y)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (cov : Real → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T s t : Real} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    {Omega : Set M} (hOmega : IsOpen Omega) (hOmegaInterior : Omega ⊆ I.interior M)
    (hOmegaConnected : IsPreconnected Omega)
    {k : Nat} (hkpos : 0 < k) (hk : k ≤ Module.finrank Real F)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M ↦ V x →L[Real] V x)⟯)
    (hAsymm : ∀ q y,
      ((A q y : V y →L[Real] V y) : V y →ₗ[Real] V y).IsSymmetric)
    (hApos : ∀ q ∈ Icc s t, ∀ y ∈ Omega, (A q y).IsPositive)
    (hphiCont : ContinuousOn (fun p : Real × M =>
      (hAsymm p.1 p.2).lowerKyFanSum k) (Icc s t ×ˢ Omega))
    (hA_bound : ∀ {K : Set M}, IsCompact K → K ⊆ Omega →
      ∃ B : Real, ∀ q ∈ Icc s t, ∀ y ∈ K, ‖A q y‖ ≤ B)
    (X : Real → (y : M) → TangentSpace I y)
    (reaction : Real → (y : M) →
      (V y →L[Real] V y) → V y →L[Real] V y)
    (hreactionNull : ∀ q y, satisfiesNullEigenvectorCondition (reaction q y))
    (hreactionLip : ∀ {K : Set M}, IsCompact K → K ⊆ Omega → ∀ B : Real,
      ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ y ∈ K,
        LipschitzOnWith Klip (reaction q y)
          {D : V y →L[Real] V y | D.IsPositive ∧ ‖D‖ ≤ 2 * B})
    (hgrad : ∀ (rho : M → Real), ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2)) (Icc s t ×ˢ Omega))
    (hheat : ∀ (rho : M → Real), ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2) (Icc s t ×ˢ Omega))
    (hGconn : ∀ q ∈ Ioc s t,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc s t, ∀ y ∈ Omega, DifferentiableAt Real (fun r ↦ A r y) q)
    (hevolution : ∀ q ∈ Ioc s t, ∀ y ∈ Omega,
      deriv (fun r ↦ A r y) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun z ↦ A q z) y +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun z ↦ A q z) y (X q y) +
          reaction q y (A q y))
    {x : M} (hx : x ∈ Omega) (hxpos : 0 < (hAsymm t x).lowerKyFanSum k) :
    ∀ y ∈ Omega, 0 < (hAsymm t y).lowerKyFanSum k := by
  refine IsPreconnected.forall_of_locally_imp
    (P := fun z => 0 < (hAsymm t z).lowerKyFanSum k) hOmegaConnected ?_ hx hxpos
  intro a ha
  obtain ⟨U, hUopen, haU, -, hUOmega, hUprop⟩ :=
      exists_lowerKyFanSum_positive_propagation_neighborhood G cov hcov hs hst ht
        hOmega hOmegaInterior a ha hkpos hk A hAsymm hApos hphiCont hA_bound
        X reaction hreactionNull hreactionLip hgrad hheat hGconn hAt hevolution
  exact ⟨U, hUopen, haU, subset_closure.trans hUOmega, hUprop⟩


theorem lowerKyFanSum_pos_at_of_local_dirichlet_solution_exists
    [VectorBundle ℝ EModel (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ z, FiniteDimensional ℝ (V z)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    {k : ℕ} (hkpos : 0 < k) (hk : k ≤ Module.finrank ℝ F)
    {Kset : Set M} (hKset : IsCompact Kset)
    (hKsetInterior : interior Kset ⊆ I.interior M)
    {x y : M} (hxKset : x ∈ interior Kset) (hyKset : y ∈ interior Kset)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAsymm : ∀ q z,
      ((A q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric)
    (hApos : ∀ q ∈ Icc s t, ∀ z ∈ Kset, (A q z).IsPositive)
    (hphiCont : ContinuousOn (fun p : ℝ × M ↦
      (hAsymm p.1 p.2).lowerKyFanSum k) (Icc s t ×ˢ Kset))
    (hsource : 0 < (hAsymm s x).lowerKyFanSum k)
    {R : ℝ} (hR : ∀ q ∈ Icc s t, ∀ z ∈ Kset, ‖A q z‖ ≤ R)
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) →
      (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q z,
      satisfiesNullEigenvectorCondition (reaction q z))
    {Klip : NNReal}
    (hreactionLip : ∀ q ∈ Ioc s t, ∀ z ∈ interior Kset,
      LipschitzOnWith Klip (reaction q z)
        {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (hdirichlet : HasLocalScalarDirichletSolution
      (I := I) G T X s t Kset)
    (hGconn : ∀ q ∈ Ioc s t,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc s t, ∀ z ∈ interior Kset,
      DifferentiableAt ℝ (fun r ↦ A r z) q)
    (hevolution : ∀ q ∈ Ioc s t, ∀ z ∈ interior Kset,
      deriv (fun r ↦ A r z) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z)) :
    0 < (hAsymm t y).lowerKyFanSum k := by
  let phi : M → ℝ := fun z ↦ (hAsymm s z).lowerKyFanSum k
  have hsIcc : s ∈ Icc s t := ⟨le_rfl, hst.le⟩
  have hphiWithin : ContinuousWithinAt phi Kset x := by
    exact (hphiCont (s, x) ⟨hsIcc, interior_subset hxKset⟩).comp
      (continuousAt_const.prodMk continuousAt_id).continuousWithinAt
      (fun z hz ↦ ⟨hsIcc, hz⟩)
  have hKsetNhd : Kset ∈ 𝓝 x :=
    mem_of_superset (isOpen_interior.mem_nhds hxKset) interior_subset
  have hphiAt : ContinuousAt phi x := hphiWithin.continuousAt hKsetNhd
  have hphiNonneg : ∀ z ∈ Kset, 0 ≤ phi z := by
    intro z hz
    exact LinearMap.IsSymmetric.lowerKyFanSum_nonneg
      ((ContinuousLinearMap.isPositive_toLinearMap_iff (A s z)).mpr
        (hApos s hsIcc z hz)) k
  obtain ⟨f₀, hf₀Smooth, hf₀Nonneg, hf₀Compact, hf₀Support,
      hf₀x, hf₀Le⟩ :=
    exists_smooth_bump_mul_le_of_pos_on (I := I) (K := Kset)
      hphiAt hphiNonneg hsource
      (isOpen_interior.mem_nhds hxKset) hkpos
  let c : ℝ := (Klip : ℝ) + 1
  have hcNonneg : 0 ≤ c := by
    dsimp only [c]
    positivity
  obtain ⟨f, hfCont, hfInitialEq, hfBoundary, hfPos, hfTime,
      hfSpace, hfGrad, hfEquation⟩ :=
    HasLocalScalarDirichletSolution.exists_solution hdirichlet hcNonneg
      hf₀Smooth hf₀Nonneg hf₀Compact hf₀Support ⟨x, hxKset, hf₀x⟩
  have hc : (Klip : ℝ) < c := by
    dsimp only [c]
    linarith
  have hfInitial : ∀ z ∈ Kset,
      (k : ℝ) * f s z ≤ (hAsymm s z).lowerKyFanSum k := by
    intro z hz
    rw [hfInitialEq z hz]
    exact hf₀Le z hz
  exact lowerKyFanSum_pos_on_compact_set_of_dirichlet_solution
    (I := I) G cov hcov hT hs ht hkpos hk hKset hKsetInterior
      A hAsymm hApos hphiCont hR X reaction hreactionNull hreactionLip
      f hfCont hfInitial hfBoundary hfPos hfTime hfSpace hfGrad hc
      hfEquation hGconn hAt hevolution t ⟨hst, le_rfl⟩ y hyKset

theorem finrank_range_le_at_of_local_dirichlet_solution_exists
    [VectorBundle ℝ EModel (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ z, FiniteDimensional ℝ (V z)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    {Kset : Set M} (hKset : IsCompact Kset)
    (hKsetInterior : interior Kset ⊆ I.interior M)
    {x y : M} (hxKset : x ∈ interior Kset) (hyKset : y ∈ interior Kset)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAsymm : ∀ q z,
      ((A q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric)
    (hApos : ∀ q ∈ Icc s t, ∀ z ∈ Kset, (A q z).IsPositive)
    (hphiCont : ∀ k, k ≤ Module.finrank ℝ F →
      ContinuousOn (fun p : ℝ × M ↦
        (hAsymm p.1 p.2).lowerKyFanSum k) (Icc s t ×ˢ Kset))
    {R : ℝ} (hR : ∀ q ∈ Icc s t, ∀ z ∈ Kset, ‖A q z‖ ≤ R)
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) →
      (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q z,
      satisfiesNullEigenvectorCondition (reaction q z))
    {Klip : NNReal}
    (hreactionLip : ∀ q ∈ Ioc s t, ∀ z ∈ interior Kset,
      LipschitzOnWith Klip (reaction q z)
        {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (hdirichlet : HasLocalScalarDirichletSolution
      (I := I) G T X s t Kset)
    (hGconn : ∀ q ∈ Ioc s t,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc s t, ∀ z ∈ interior Kset,
      DifferentiableAt ℝ (fun r ↦ A r z) q)
    (hevolution : ∀ q ∈ Ioc s t, ∀ z ∈ interior Kset,
      deriv (fun r ↦ A r z) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z)) :
    Module.finrank ℝ (A s x).range ≤ Module.finrank ℝ (A t y).range := by
  have hsIcc : s ∈ Icc s t := ⟨le_rfl, hst.le⟩
  have htIcc : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
  let ex := (trivializationAt F V x).linearEquivAt ℝ x
    (mem_baseSet_trivializationAt F V x)
  let ey := (trivializationAt F V y).linearEquivAt ℝ y
    (mem_baseSet_trivializationAt F V y)
  have hfinrank : Module.finrank ℝ (V x) = Module.finrank ℝ (V y) :=
    ex.finrank_eq.trans ey.finrank_eq.symm
  apply finrank_range_le_of_lowerKyFanSum_pos_spreading_of_finrank_eq
    (hApos s hsIcc x (interior_subset hxKset))
    (hApos t htIcc y (interior_subset hyKset)) hfinrank
  intro k hkpos hkx hsource
  have hkF : k ≤ Module.finrank ℝ F := by
    rw [← ex.finrank_eq]
    exact hkx
  exact lowerKyFanSum_pos_at_of_local_dirichlet_solution_exists
    (I := I) G cov hcov hT hs hst ht hkpos hkF hKset hKsetInterior
      hxKset hyKset A hAsymm hApos (hphiCont k hkF) hsource hR X
      reaction hreactionNull hreactionLip hdirichlet hGconn hAt hevolution

theorem finrank_range_le_of_local_dirichlet_solution_exists
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ EModel (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ z, FiniteDimensional ℝ (V z)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAsymm : ∀ q z,
      ((A q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric)
    (hApos : ∀ q ∈ Icc 0 T, ∀ z, (A q z).IsPositive)
    (hphiCont : ∀ k, k ≤ Module.finrank ℝ F →
      ContinuousOn (fun p : ℝ × M ↦
        (hAsymm p.1 p.2).lowerKyFanSum k)
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hA_bound : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ Kset, ‖A q z‖ ≤ R)
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) →
      (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
        ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ interior Kset,
          LipschitzOnWith Klip (reaction q z)
            {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (hdirichlet : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        IsConnected (interior Kset) →
        HasLocalScalarDirichletSolution (I := I) G T X s t Kset)
    (hGconn : ∀ q ∈ Ioc 0 T,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc 0 T, ∀ z,
      DifferentiableAt ℝ (fun r ↦ A r z) q)
    (hevolution : ∀ q ∈ Ioc 0 T, ∀ z,
      deriv (fun r ↦ A r z) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (x y : M) :
    Module.finrank ℝ (A s x).range ≤ Module.finrank ℝ (A t y).range := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace H M
  obtain ⟨U, hU, hUconn, hxU, hyU, hcompact⟩ :=
    DifferentialGeometry.exists_isOpen_isConnected_isCompact_closure x y
  let Kset := closure U
  have hKsetConn : IsPreconnected (interior Kset) :=
    hUconn.isPreconnected.subset_closure hU.subset_interior_closure interior_subset
  have hxKset : x ∈ interior Kset :=
    (interior_maximal subset_closure hU) hxU
  have hyKset : y ∈ interior Kset :=
    (interior_maximal subset_closure hU) hyU
  have hKsetInterior : interior Kset ⊆ I.interior M := by
    rw [I.interior_eq_univ]
    exact subset_univ _
  obtain ⟨R, hR⟩ := hA_bound hs hst ht hcompact
  obtain ⟨Klip, hKlip⟩ := hreactionLip hs hst ht hcompact R
  have hApos' : ∀ q ∈ Icc s t, ∀ z ∈ Kset, (A q z).IsPositive := by
    intro q hq z hz
    exact hApos q ⟨hs.trans hq.1, hq.2.trans ht⟩ z
  have hphiCont' : ∀ k, k ≤ Module.finrank ℝ F →
      ContinuousOn (fun p : ℝ × M ↦
        (hAsymm p.1 p.2).lowerKyFanSum k) (Icc s t ×ˢ Kset) := by
    intro k hk
    exact (hphiCont k hk).mono fun p hp ↦
      ⟨⟨hs.trans hp.1.1, hp.1.2.trans ht⟩, Set.mem_univ p.2⟩
  have hGconn' : ∀ q ∈ Ioc s t,
      G.connection q = LeviCivita (I := I) (G.metric q) := by
    intro q hq
    exact hGconn q ⟨hs.trans_lt hq.1, hq.2.trans ht⟩
  have hAt' : ∀ q ∈ Ioc s t, ∀ z ∈ interior Kset,
      DifferentiableAt ℝ (fun r ↦ A r z) q := by
    intro q hq z hz
    exact hAt q ⟨hs.trans_lt hq.1, hq.2.trans ht⟩ z
  have hevolution' : ∀ q ∈ Ioc s t, ∀ z ∈ interior Kset,
      deriv (fun r ↦ A r z) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z) := by
    intro q hq z hz
    exact hevolution q ⟨hs.trans_lt hq.1, hq.2.trans ht⟩ z
  exact finrank_range_le_at_of_local_dirichlet_solution_exists
    (I := I) (G := G) (cov := cov) (T := T) (s := s) (t := t)
    (Kset := Kset) (x := x) (y := y) (A := A) (R := R)
    (X := X) (reaction := reaction) (Klip := Klip)
    hcov hT hs hst ht hcompact hKsetInterior hxKset hyKset
    hAsymm hApos' hphiCont' hR hreactionNull hKlip
    (hdirichlet hs hst ht hcompact ⟨⟨x, hxKset⟩, hKsetConn⟩) hGconn' hAt' hevolution'

theorem finrank_range_spatially_constant_and_locally_constant_of_local_dirichlet_solution_exists
    [I.Boundaryless] [ConnectedSpace M] [Nonempty M]
    [VectorBundle ℝ EModel (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ z, FiniteDimensional ℝ (V z)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAsymm : ∀ q z,
      ((A q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric)
    (hApos : ∀ q ∈ Icc 0 T, ∀ z, (A q z).IsPositive)
    (hphiCont : ∀ k, k ≤ Module.finrank ℝ F →
      ContinuousOn (fun p : ℝ × M ↦
        (hAsymm p.1 p.2).lowerKyFanSum k)
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hA_bound : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ Kset, ‖A q z‖ ≤ R)
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) →
      (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
        ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ interior Kset,
          LipschitzOnWith Klip (reaction q z)
            {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (hdirichlet : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        IsConnected (interior Kset) →
        HasLocalScalarDirichletSolution (I := I) G T X s t Kset)
    (hGconn : ∀ q ∈ Ioc 0 T,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc 0 T, ∀ z,
      DifferentiableAt ℝ (fun r ↦ A r z) q)
    (hevolution : ∀ q ∈ Ioc 0 T, ∀ z,
      deriv (fun r ↦ A r z) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z)) :
    (∀ t ∈ Ioc 0 T, ∀ x y,
      Module.finrank ℝ (A t x).range =
        Module.finrank ℝ (A t y).range) ∧
      (∀ x, MonotoneOn
        (fun t ↦ Module.finrank ℝ (A t x).range) (Ioc 0 T)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x,
        ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
          Module.finrank ℝ (A s x).range =
            Module.finrank ℝ (A t x).range) ∧
      ∃ δ ∈ Ioc 0 T, ∃ q : Nat, ∀ t ∈ Ioc 0 δ, ∀ x,
        Module.finrank ℝ (A t x).range = q := by
  have hspread : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T → ∀ x y,
      Module.finrank ℝ (A s x).range ≤
        Module.finrank ℝ (A t y).range := by
    intro s t hs hst ht x y
    exact finrank_range_le_of_local_dirichlet_solution_exists
      (I := I) G cov hcov hT A hAsymm hApos hphiCont hA_bound
      X reaction hreactionNull hreactionLip hdirichlet hGconn hAt
      hevolution hs hst ht x y
  apply rank_spatially_constant_and_locally_constant_from_left_of_spreading
    (rank := fun t x ↦ Module.finrank ℝ (A t x).range) hT
  · intro t ht x
    exact (ContinuousAt.eventually_finrank_range_ge
      (hAt t ht x).continuousAt).filter_mono inf_le_left
  · intro s t hs hst ht x y
    exact hspread hs hst ht x y

theorem exists_pos_le_lowerKyFanSum_on_time_interval
    [I.Boundaryless]
    [VectorBundle ℝ EModel (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ z, FiniteDimensional ℝ (V z)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    {k : ℕ} (hkpos : 0 < k) (hk : k ≤ Module.finrank ℝ F)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAsymm : ∀ q z,
      ((A q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric)
    (hApos : ∀ q ∈ Icc 0 T, ∀ z, (A q z).IsPositive)
    (hphiCont : ContinuousOn (fun p : ℝ × M ↦
        (hAsymm p.1 p.2).lowerKyFanSum k)
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hA_bound : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ Kset, ‖A q z‖ ≤ R)
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) →
      (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
        ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ Kset,
          LipschitzOnWith Klip (reaction q z)
            {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (hgrad : ∀ (rho : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ rho →
      ContinuousOn (fun p : ℝ × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hheat : ∀ (rho : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ rho →
      ContinuousOn (fun p : ℝ × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ q ∈ Ioo 0 T,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioo 0 T, ∀ z,
      DifferentiableAt ℝ (fun r ↦ A r z) q)
    (hevolution : ∀ q ∈ Ioo 0 T, ∀ z,
      deriv (fun r ↦ A r z) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (x : M) (hsource : 0 < (hAsymm s x).lowerKyFanSum k) :
    ∃ η : ℝ, 0 < η ∧ ∀ q ∈ Icc s t, η ≤ (hAsymm q x).lowerKyFanSum k := by
  let phi : ℝ → M → ℝ := fun q z => (hAsymm q z).lowerKyFanSum k
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  have hphiAt : ContinuousAt (phi s) x := by
    have hcont := hphiCont.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun z (_ : z ∈ (Set.univ : Set M)) => ⟨hsT, Set.mem_univ z⟩)
    exact (continuousOn_univ.mp hcont).continuousAt
  obtain ⟨U, hUopen, hxU, hUcompact, -, -⟩ :=
    SmoothBumpFunction.exists_annulus_neighborhood (I := I) x
      (show (Set.univ : Set M) ∈ 𝓝 x from univ_mem)
  let Kset : Set M := closure U
  have hxKset : x ∈ interior Kset := hUopen.subset_interior_closure hxU
  let W : Set M := U ∩ (phi s) ⁻¹' Ioi (phi s x / 2)
  have hW : W ∈ 𝓝 x :=
    inter_mem (hUopen.mem_nhds hxU)
      (hphiAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (half_lt_self hsource)))
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast hkpos
  let epsilon : ℝ := phi s x / (2 * (k : ℝ))
  have hepsilon : 0 < epsilon := div_pos hsource (mul_pos (by norm_num) hkReal)
  have hkepsilon : (k : ℝ) * epsilon = phi s x / 2 := by
    dsimp only [epsilon]
    field_simp
  obtain ⟨b, C, hb, hbx, hbeps, hbW, hC, hbheat⟩ :=
    exists_spatial_barrier_positive_at (I := I) G hT X hgrad hheat hW hepsilon
  obtain ⟨R, hR⟩ := hA_bound hs hst ht hUcompact
  obtain ⟨Klip, hKlip⟩ := hreactionLip hs hst ht hUcompact R
  let c : ℝ := (Klip : ℝ) + 1
  have hc : (Klip : ℝ) < c := by dsimp only [c]; linarith
  let f : ℝ → M → ℝ := fun q z => Real.exp (-(c + C) * (q - s)) * b z
  have hfSmooth : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) := by
    exact ((Real.contDiff_exp.contMDiff.comp
      (contMDiff_const.mul (contMDiff_fst.sub contMDiff_const))).mul
      (hb.comp contMDiff_snd))
  have hApos' : ∀ q ∈ Icc s t, ∀ z ∈ Kset, (A q z).IsPositive := by
    intro q hq z _
    exact hApos q ⟨hs.trans hq.1, hq.2.trans ht⟩ z
  have hphiNonneg : ∀ q ∈ Icc s t, ∀ z ∈ Kset, 0 ≤ phi q z := by
    intro q hq z hz
    exact LinearMap.IsSymmetric.lowerKyFanSum_nonneg
      ((ContinuousLinearMap.isPositive_toLinearMap_iff (A q z)).mpr
        (hApos' q hq z hz)) k
  have hfInitial : ∀ z ∈ Kset, (k : ℝ) * f s z ≤ phi s z := by
    intro z hz
    simp only [f, sub_self, mul_zero, Real.exp_zero, one_mul]
    by_cases hbz : 0 < b z
    · have hzW := hbW z hbz
      have hkb : (k : ℝ) * b z < phi s x / 2 := by
        rw [← hkepsilon]
        exact mul_lt_mul_of_pos_left (hbeps z) hkReal
      exact (hkb.trans hzW.2).le
    · exact (mul_nonpos_of_nonneg_of_nonpos hkReal.le (le_of_not_gt hbz)).trans
        (hphiNonneg s ⟨le_rfl, hst.le⟩ z hz)
  have hfBoundary : ∀ q ∈ Icc s t, ∀ z ∈ frontier Kset,
      (k : ℝ) * f q z ≤ phi q z := by
    intro q hq z hz
    have hzKset : z ∈ Kset := by
      simpa only [Kset, closure_closure] using frontier_subset_closure hz
    have hbz : b z ≤ 0 := by
      by_contra hneg
      have hzU := (hbW z (lt_of_not_ge hneg)).1
      exact hz.2 (hUopen.subset_interior_closure hzU)
    exact (mul_nonpos_of_nonneg_of_nonpos hkReal.le
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hbz)).trans
      (hphiNonneg q hq z hzKset)
  have hfSlice (q : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f q) :=
    contMDiff_const.mul hb
  have hfSubsolution : ∀ q ∈ Ioo s t, ∀ z ∈ interior Kset, 0 < f q z →
      parabolicOperatorWithDrift (I := I) G T X f q z ≤ -c * f q z := by
    intro q hq z _ hfqz
    have hqT : q ∈ Icc 0 T := ⟨(hs.trans_lt hq.1).le, hq.2.le.trans ht⟩
    have huniq := (uniqueDiffOn_Icc hT).uniqueDiffWithinAt hqT
    have hbz : 0 < b z := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hfqz
    have hderiv : HasDerivAt (fun r => f r z) (-(c + C) * f q z) q := by
      have hd : HasDerivAt (fun r : ℝ => Real.exp (-(c + C) * (r - s)) * b z)
          (Real.exp (-(c + C) * (q - s)) * (-(c + C)) * b z) q := by
        simpa only [id_eq, mul_one] using
          ((((hasDerivAt_id q).sub_const s).const_mul (-(c + C))).exp.mul_const (b z))
      exact hd.congr_deriv (by dsimp only [f]; ring)
    have hheatEq : heatOperatorWithDrift (I := I) G q (X q) (f q) z =
        Real.exp (-(c + C) * (q - s)) *
          heatOperatorWithDrift (I := I) G q (X q) b z :=
      heatOperatorWithDrift_const_smul (I := I) G q (X q) _
        (fun w => hb.mdifferentiable (by simp) w)
        (gradientFun_mdiffAt (I := I) (G.metric q) hb z)
    unfold parabolicOperatorWithDrift
    rw [hderiv.hasDerivWithinAt.derivWithin huniq, hheatEq]
    have hbound := mul_le_mul_of_nonneg_left (hbheat q hqT z hbz)
      (Real.exp_pos (-(c + C) * (q - s))).le
    dsimp only [f] at hbound ⊢
    nlinarith
  have hKsetInterior : interior Kset ⊆ I.interior M := by
    rw [I.interior_eq_univ]
    exact subset_univ _
  have hcompare := mul_le_lowerKyFanSum_on_compact_set_of_subsolution_on_Ioo
    (I := I) G cov hcov hT hs ht hkpos hk hUcompact hKsetInterior
    A hAsymm hApos'
    (hphiCont.mono fun p hp =>
      ⟨⟨hs.trans hp.1.1, hp.1.2.trans ht⟩, Set.mem_univ p.2⟩)
    hR X reaction hreactionNull
    (fun q hq z hz => hKlip q ⟨hq.1, hq.2.le⟩ z (interior_subset hz))
    f hfSmooth.continuous.continuousOn hfInitial hfBoundary
    (fun q _ z _ => by dsimp only [f]; fun_prop)
    (fun q _ z _ => (hfSlice q).mdifferentiable (by simp) z)
    (fun q _ z _ => gradientFun_mdiffAt (I := I) (G.metric q) (hfSlice q) z)
    hc hfSubsolution
    (fun q hq => hGconn q ⟨hs.trans_lt hq.1, hq.2.trans_le ht⟩)
    (fun q hq z _ => hAt q ⟨hs.trans_lt hq.1, hq.2.trans_le ht⟩ z)
    (fun q hq z _ => hevolution q ⟨hs.trans_lt hq.1, hq.2.trans_le ht⟩ z)
  let η : ℝ := (k : ℝ) * (Real.exp (-(c + C) * (t - s)) * b x)
  refine ⟨η, mul_pos hkReal (mul_pos (Real.exp_pos _) hbx), ?_⟩
  intro q hq
  have hcc : 0 ≤ c + C := by dsimp only [c]; positivity
  have hexp : Real.exp (-(c + C) * (t - s)) ≤
      Real.exp (-(c + C) * (q - s)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hq.2]
  have hle : η ≤ (k : ℝ) * f q x := by
    dsimp only [η, f]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hexp hbx.le) hkReal.le
  exact hle.trans (hcompare q hq x (interior_subset hxKset))

theorem lowerKyFanSum_pos_at_later_time_of_interior_evolution
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ EModel (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ z, FiniteDimensional ℝ (V z)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    {k : ℕ} (hkpos : 0 < k) (hk : k ≤ Module.finrank ℝ F)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAsymm : ∀ q z,
      ((A q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric)
    (hApos : ∀ q ∈ Icc 0 T, ∀ z, (A q z).IsPositive)
    (hphiCont : ContinuousOn (fun p : ℝ × M ↦
        (hAsymm p.1 p.2).lowerKyFanSum k)
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hA_bound : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ Kset, ‖A q z‖ ≤ R)
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) →
      (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
        ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ Kset,
          LipschitzOnWith Klip (reaction q z)
            {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (hgrad : ∀ (rho : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ rho →
      ContinuousOn (fun p : ℝ × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hheat : ∀ (rho : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ rho →
      ContinuousOn (fun p : ℝ × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ q ∈ Ioo 0 T,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioo 0 T, ∀ z,
      DifferentiableAt ℝ (fun r ↦ A r z) q)
    (hevolution : ∀ q ∈ Ioo 0 T, ∀ z,
      deriv (fun r ↦ A r z) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (x y : M) (hsource : 0 < (hAsymm s x).lowerKyFanSum k) :
    0 < (hAsymm t y).lowerKyFanSum k := by
  let u : ℝ := (s + t) / 2
  have hsu : s < u := by dsimp [u]; linarith
  have hut : u < t := by dsimp [u]; linarith
  have huT : u < T := hut.trans_le ht
  obtain ⟨η, hη, hηbound⟩ := exists_pos_le_lowerKyFanSum_on_time_interval
    G cov hcov hT hkpos hk A hAsymm hApos hphiCont hA_bound X reaction hreactionNull
    hreactionLip hgrad hheat hGconn hAt hevolution hs hsu huT.le x hsource
  have hxu : 0 < (hAsymm u x).lowerKyFanSum k :=
    hη.trans_le (hηbound u ⟨hsu.le, le_rfl⟩)
  have hyu : 0 < (hAsymm u y).lowerKyFanSum k := by
    exact lowerKyFanSum_pos_on_preconnected_open_set (I := I) G cov hcov hs hsu huT.le
      isOpen_univ (by rw [I.interior_eq_univ]) isPreconnected_univ hkpos hk A hAsymm
      (fun q hq z _ => hApos q ⟨hs.trans hq.1, hq.2.trans huT.le⟩ z)
      (hphiCont.mono fun p hp => ⟨⟨hs.trans hp.1.1, hp.1.2.trans huT.le⟩, hp.2⟩)
      (fun hK _ => hA_bound hs hsu huT.le hK) X reaction hreactionNull
      (fun hK _ B => hreactionLip hs hsu huT.le hK B)
      (fun rho hrho => (hgrad rho hrho).mono fun p hp =>
        ⟨⟨hs.trans hp.1.1, hp.1.2.trans huT.le⟩, hp.2⟩)
      (fun rho hrho => (hheat rho hrho).mono fun p hp =>
        ⟨⟨hs.trans hp.1.1, hp.1.2.trans huT.le⟩, hp.2⟩)
      (fun q hq => hGconn q ⟨hs.trans_lt hq.1, hq.2.trans_lt huT⟩)
      (fun q hq z _ => hAt q ⟨hs.trans_lt hq.1, hq.2.trans_lt huT⟩ z)
      (fun q hq z _ => hevolution q ⟨hs.trans_lt hq.1, hq.2.trans_lt huT⟩ z)
      (Set.mem_univ x) hxu y (Set.mem_univ y)
  obtain ⟨δ, hδ, hδbound⟩ := exists_pos_le_lowerKyFanSum_on_time_interval
    G cov hcov hT hkpos hk A hAsymm hApos hphiCont hA_bound X reaction hreactionNull
    hreactionLip hgrad hheat hGconn hAt hevolution (hs.trans hsu.le) hut ht y hyu
  exact hδ.trans_le (hδbound t ⟨hut.le, le_rfl⟩)

theorem finrank_range_le_at_later_time_of_interior_evolution
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ EModel (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ z, FiniteDimensional ℝ (V z)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAsymm : ∀ q z,
      ((A q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric)
    (hApos : ∀ q ∈ Icc 0 T, ∀ z, (A q z).IsPositive)
    (hphiCont : ∀ k, k ≤ Module.finrank ℝ F →
      ContinuousOn (fun p : ℝ × M ↦
        (hAsymm p.1 p.2).lowerKyFanSum k)
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hA_bound : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ Kset, ‖A q z‖ ≤ R)
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) →
      (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
        ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ Kset,
          LipschitzOnWith Klip (reaction q z)
            {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (hgrad : ∀ (rho : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ rho →
      ContinuousOn (fun p : ℝ × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hheat : ∀ (rho : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ rho →
      ContinuousOn (fun p : ℝ × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconn : ∀ q ∈ Ioo 0 T,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioo 0 T, ∀ z,
      DifferentiableAt ℝ (fun r ↦ A r z) q)
    (hevolution : ∀ q ∈ Ioo 0 T, ∀ z,
      deriv (fun r ↦ A r z) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (x y : M) :
    Module.finrank ℝ (A s x).range ≤ Module.finrank ℝ (A t y).range := by
  let ex := (trivializationAt F V x).linearEquivAt ℝ x
    (mem_baseSet_trivializationAt F V x)
  let ey := (trivializationAt F V y).linearEquivAt ℝ y
    (mem_baseSet_trivializationAt F V y)
  have hfinrank : Module.finrank ℝ (V x) = Module.finrank ℝ (V y) :=
    ex.finrank_eq.trans ey.finrank_eq.symm
  apply finrank_range_le_of_lowerKyFanSum_pos_spreading_of_finrank_eq
    (hApos s ⟨hs, hst.le.trans ht⟩ x)
    (hApos t ⟨hs.trans hst.le, ht⟩ y) hfinrank
  intro k hkpos hkx hsource
  have hkF : k ≤ Module.finrank ℝ F := by
    rw [← ex.finrank_eq]
    exact hkx
  exact lowerKyFanSum_pos_at_later_time_of_interior_evolution
    (I := I) G cov hcov hT hkpos hkF A hAsymm hApos (hphiCont k hkF)
    hA_bound X reaction hreactionNull hreactionLip hgrad hheat hGconn hAt
    hevolution hs hst ht x y hsource


theorem lowerKyFanSum_pos_at_later_time_of_metricFamilySmoothOn
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ EModel (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ z, FiniteDimensional ℝ (V z)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    {k : ℕ} (hkpos : 0 < k) (hk : k ≤ Module.finrank ℝ F)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAsymm : ∀ q z,
      ((A q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric)
    (hApos : ∀ q ∈ Icc 0 T, ∀ z, (A q z).IsPositive)
    (hphiCont : ContinuousOn (fun p : ℝ × M ↦
        (hAsymm p.1 p.2).lowerKyFanSum k)
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hA_bound : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ Kset, ‖A q z‖ ≤ R)
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) →
      (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
        ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ Kset,
          LipschitzOnWith Klip (reaction q z)
            {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' EModel p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconnClosed : ∀ q ∈ Icc 0 T,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc 0 T, ∀ z,
      DifferentiableAt ℝ (fun r ↦ A r z) q)
    (hevolution : ∀ q ∈ Ioc 0 T, ∀ z,
      deriv (fun r ↦ A r z) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (x y : M) (hsource : 0 < (hAsymm s x).lowerKyFanSum k) :
    0 < (hAsymm t y).lowerKyFanSum k := by
  exact lowerKyFanSum_pos_at_later_time_of_interior_evolution
    G cov hcov hT hkpos hk A hAsymm hApos hphiCont hA_bound X reaction
    hreactionNull hreactionLip
    (fun rho hrho => G.gradient_norm_sq_continuousOn hG hreg hrho)
    (fun rho hrho => G.heatOperatorWithDrift_continuousOn hG hreg
      (uniqueDiffOn_Icc hT) hGconnClosed X hrho
      (G.driftTerm_continuousOn hG hreg X hX hrho))
    (fun q hq => hGconnClosed q ⟨hq.1.le, hq.2.le⟩)
    (fun q hq => hAt q ⟨hq.1, hq.2.le⟩)
    (fun q hq => hevolution q ⟨hq.1, hq.2.le⟩) hs hst ht x y hsource

theorem finrank_range_le_at_later_time_of_metricFamilySmoothOn
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ EModel (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ z, FiniteDimensional ℝ (V z)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAsymm : ∀ q z,
      ((A q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric)
    (hApos : ∀ q ∈ Icc 0 T, ∀ z, (A q z).IsPositive)
    (hphiCont : ∀ k, k ≤ Module.finrank ℝ F →
      ContinuousOn (fun p : ℝ × M ↦
        (hAsymm p.1 p.2).lowerKyFanSum k)
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hA_bound : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ Kset, ‖A q z‖ ≤ R)
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) →
      (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
        ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ Kset,
          LipschitzOnWith Klip (reaction q z)
            {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' EModel p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconnClosed : ∀ q ∈ Icc 0 T,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc 0 T, ∀ z,
      DifferentiableAt ℝ (fun r ↦ A r z) q)
    (hevolution : ∀ q ∈ Ioc 0 T, ∀ z,
      deriv (fun r ↦ A r z) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (x y : M) :
    Module.finrank ℝ (A s x).range ≤ Module.finrank ℝ (A t y).range := by
  let ex := (trivializationAt F V x).linearEquivAt ℝ x
    (mem_baseSet_trivializationAt F V x)
  let ey := (trivializationAt F V y).linearEquivAt ℝ y
    (mem_baseSet_trivializationAt F V y)
  have hfinrank : Module.finrank ℝ (V x) = Module.finrank ℝ (V y) :=
    ex.finrank_eq.trans ey.finrank_eq.symm
  apply finrank_range_le_of_lowerKyFanSum_pos_spreading_of_finrank_eq
    (hApos s ⟨hs, hst.le.trans ht⟩ x)
    (hApos t ⟨hs.trans hst.le, ht⟩ y) hfinrank
  intro k hkpos hkx hsource
  have hkF : k ≤ Module.finrank ℝ F := by
    rw [← ex.finrank_eq]
    exact hkx
  exact lowerKyFanSum_pos_at_later_time_of_metricFamilySmoothOn
    (I := I) G cov hcov hT hkpos hkF A hAsymm hApos (hphiCont k hkF)
    hA_bound X reaction hreactionNull hreactionLip hG hreg hX hGconnClosed hAt
    hevolution hs hst ht x y hsource

theorem finrank_range_spatially_constant_and_locally_constant_of_metricFamilySmoothOn
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ EModel (TangentSpace I : M → Type _)]
    [fiberFinite : ∀ z, FiniteDimensional ℝ (V z)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAsymm : ∀ q z,
      ((A q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric)
    (hApos : ∀ q ∈ Icc 0 T, ∀ z, (A q z).IsPositive)
    (hphiCont : ∀ k, k ≤ Module.finrank ℝ F →
      ContinuousOn (fun p : ℝ × M ↦
        (hAsymm p.1 p.2).lowerKyFanSum k)
        (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hA_bound : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ Kset, ‖A q z‖ ≤ R)
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) →
      (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
        ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ Kset,
          LipschitzOnWith Klip (reaction q z)
            {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' EModel p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconnClosed : ∀ q ∈ Icc 0 T,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ q ∈ Ioc 0 T, ∀ z,
      DifferentiableAt ℝ (fun r ↦ A r z) q)
    (hevolution : ∀ q ∈ Ioc 0 T, ∀ z,
      deriv (fun r ↦ A r z) q =
        rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z)) :
    (∀ t ∈ Ioc 0 T, ∀ x y,
      Module.finrank ℝ (A t x).range =
        Module.finrank ℝ (A t y).range) ∧
      (∀ x, MonotoneOn
        (fun t ↦ Module.finrank ℝ (A t x).range) (Ioc 0 T)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x,
        ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
          Module.finrank ℝ (A s x).range =
            Module.finrank ℝ (A t x).range) ∧
      ∃ δ ∈ Ioc 0 T, ∃ q : Nat, ∀ t ∈ Ioc 0 δ, ∀ x,
        Module.finrank ℝ (A t x).range = q := by
  have hspread : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T → ∀ x y,
      Module.finrank ℝ (A s x).range ≤
        Module.finrank ℝ (A t y).range := by
    intro s t hs hst ht x y
    exact finrank_range_le_at_later_time_of_metricFamilySmoothOn
      (I := I) G cov hcov hT A hAsymm hApos hphiCont hA_bound
      X reaction hreactionNull hreactionLip hG hreg hX hGconnClosed hAt
      hevolution hs hst ht x y
  apply rank_spatially_constant_and_locally_constant_from_left_of_spreading
    (rank := fun t x ↦ Module.finrank ℝ (A t x).range) hT
  · intro t ht x
    exact (ContinuousAt.eventually_finrank_range_ge
      (hAt t ht x).continuousAt).filter_mono inf_le_left
  · intro s t hs hst ht x y
    exact hspread hs hst ht x y

end PositiveSystem
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/RankSpreading.lean ======
