import ChallengeDeps
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Submission.HopfRinowExt.GeodesicFlowEstimates

open scoped Bundle ContDiff Manifold Topology
open Bundle Set VectorField CovariantDerivative

namespace Submission.SphereTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]

omit [CompleteSpace E] in
theorem exists_smooth_vectorField_extension [T2Space M] [SigmaCompactSpace M]
    (x : M) (v : TangentSpace I x) :
    ∃ X : (y : M) → TangentSpace I y, CMDiff ∞ (T% X) ∧ X x = v := by
  classical
  let target : (y : M) → Set (TangentSpace I y) := fun y =>
    if y = x then {v} else Set.univ
  have hconvex : ∀ y, Convex ℝ (target y) := by
    intro y
    by_cases hy : y = x
    · simp only [target, hy, if_pos]
      exact convex_singleton _
    · simp only [target, hy]
      exact convex_univ
  have hlocal : ∀ y₀ : M, ∃ U ∈ 𝓝 y₀,
      ∃ localField : (y : M) → TangentSpace I y,
        CMDiff[U] ∞ (T% localField) ∧ ∀ y ∈ U, localField y ∈ target y := by
    intro y₀
    by_cases hy₀ : y₀ = x
    · subst y₀
      let trivialization := trivializationAt E (TangentSpace I) x
      have hx : x ∈ trivialization.baseSet :=
        mem_baseSet_trivializationAt E (TangentSpace I) x
      let coordinate : E := (trivialization ⟨x, v⟩).2
      let localField : (y : M) → TangentSpace I y := fun y =>
        trivialization.symm y coordinate
      refine ⟨trivialization.baseSet, trivialization.open_baseSet.mem_nhds hx,
        localField, ?_, ?_⟩
      · rw [trivialization.contMDiffOn_section_baseSet_iff]
        apply (contMDiffOn_const (c := coordinate)).congr
        intro y hy
        have hpair := trivialization.apply_mk_symm hy coordinate
        have hsnd := congrArg (fun pair : M × E => pair.2) hpair
        simpa only [localField, coordinate] using hsnd
      · intro y hy
        by_cases hyx : y = x
        · subst y
          simp only [target, if_pos, mem_singleton_iff]
          change (trivialization.linearEquivAt ℝ x hx).symm
            (trivialization.linearEquivAt ℝ x hx v) = v
          exact (trivialization.linearEquivAt ℝ x hx).symm_apply_apply v
        · simp [target, hyx]
    · let U : Set M := {x}ᶜ
      refine ⟨U, isOpen_compl_singleton.mem_nhds hy₀, fun _ => 0, ?_, ?_⟩
      · have hs : CMDiff ∞ (T% (fun y : M => (0 : TangentSpace I y))) := by
          exact Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)
        exact hs.contMDiffOn
      · intro y hy
        have hyx : y ≠ x := by
          simpa only [U, mem_compl_iff, mem_singleton_iff] using hy
        simp [target, hyx]
  obtain ⟨globalField, hglobalField⟩ :=
    exists_contMDiffSection_forall_mem_convex_of_local I
      (TangentSpace I) target hconvex hlocal
  refine ⟨globalField, globalField.contMDiff, ?_⟩
  have hx := hglobalField x
  simpa only [target, if_pos, mem_singleton_iff] using hx

omit [CompleteSpace E] in
theorem exists_smooth_vectorFields_extension [T2Space M] [SigmaCompactSpace M]
    (x : M) (v w : TangentSpace I x) :
    ∃ X Y : (y : M) → TangentSpace I y,
      CMDiff ∞ (T% X) ∧ CMDiff ∞ (T% Y) ∧ X x = v ∧ Y x = w := by
  obtain ⟨X, hX, hXx⟩ := exists_smooth_vectorField_extension x v
  obtain ⟨Y, hY, hYx⟩ := exists_smooth_vectorField_extension x w
  exact ⟨X, Y, hX, hY, hXx, hYx⟩

omit [CompleteSpace E] in
theorem exists_smooth_vectorField_eventuallyEq
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (x : M) {localField : (y : M) → TangentSpace I y}
    {smoothSet : Set M} (hsmoothOpen : IsOpen smoothSet) (hx : x ∈ smoothSet)
    (hsmooth : CMDiff[smoothSet] ∞ (T% localField)) :
    ∃ X : (y : M) → TangentSpace I y,
      CMDiff ∞ (T% X) ∧ X =ᶠ[𝓝 x] localField := by
  classical
  have hsmoothNhdSet : smoothSet ∈ 𝓝ˢ ({x} : Set M) := by
    simpa only [nhdsSet_singleton] using hsmoothOpen.mem_nhds hx
  obtain ⟨neighborhood, hneighborhoodOpen, hxNeighborhood, hclosure⟩ :=
    isCompact_singleton.exists_isOpen_closure_subset hsmoothNhdSet
  let core : Set M := closure neighborhood
  have hcoreClosed : IsClosed core := isClosed_closure
  have hcoreNhd : core ∈ 𝓝 x :=
    Filter.mem_of_superset (hneighborhoodOpen.mem_nhds (hxNeighborhood (mem_singleton x))) subset_closure
  let target : (y : M) → Set (TangentSpace I y) := fun y =>
    if y ∈ core then {localField y} else Set.univ
  have hconvex : ∀ y, Convex ℝ (target y) := by
    intro y
    by_cases hy : y ∈ core
    · simp only [target, hy, if_pos]
      exact convex_singleton _
    · simp only [target, hy]
      exact convex_univ
  have hlocal : ∀ y₀ : M, ∃ U ∈ 𝓝 y₀,
      ∃ localSection : (y : M) → TangentSpace I y,
        CMDiff[U] ∞ (T% localSection) ∧ ∀ y ∈ U, localSection y ∈ target y := by
    intro y₀
    by_cases hy₀ : y₀ ∈ core
    · have hy₀Smooth : y₀ ∈ smoothSet := hclosure hy₀
      refine ⟨smoothSet, hsmoothOpen.mem_nhds hy₀Smooth, localField, hsmooth, ?_⟩
      intro y hy
      by_cases hyCore : y ∈ core
      · simp only [target, hyCore, if_pos, mem_singleton_iff]
      · simp [target, hyCore]
    · refine ⟨coreᶜ, hcoreClosed.isOpen_compl.mem_nhds hy₀,
        fun _ => 0, ?_, ?_⟩
      · have hs : CMDiff ∞ (T% (fun y : M => (0 : TangentSpace I y))) := by
          exact Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)
        exact hs.contMDiffOn
      · intro y hy
        have hyCore : y ∉ core := hy
        simp [target, hyCore]
  obtain ⟨globalField, hglobalField⟩ :=
    exists_contMDiffSection_forall_mem_convex_of_local I
      (TangentSpace I) target hconvex hlocal
  refine ⟨globalField, globalField.contMDiff, ?_⟩
  filter_upwards [hcoreNhd] with y hy
  have hmem := hglobalField y
  have heq : globalField y = localField y := by
    exact Set.mem_singleton_iff.mp (by simpa only [target, hy, if_pos] using hmem)
  simpa only [TangentSpace] using heq

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem modelToTangent_contMDiffOn
    (p : M) (v : E) :
    CMDiff[(trivializationAt E (TangentSpace I) p).baseSet] ∞
      (T% fun y : M => Submission.GeodesicODE.modelToTangent I p y v) := by
  let trivialization := trivializationAt E (TangentSpace I) p
  rw [trivialization.contMDiffOn_section_baseSet_iff]
  apply (contMDiffOn_const (c := v)).congr
  intro y hy
  have hpair := trivialization.apply_mk_symm hy v
  have hsnd := congrArg (fun pair : M × E => pair.2) hpair
  simpa only [Submission.GeodesicODE.modelToTangent, trivialization] using hsnd

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem modelToTangent_total_continuousAt
    (p x : M) (value : E)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    ContinuousAt
      (fun input : M × E =>
        (⟨input.1,
          Submission.GeodesicODE.modelToTangent I p input.1 input.2⟩ :
            TangentBundle I M))
      (x, value) := by
  let trivialization := trivializationAt E (TangentSpace I) p
  have htarget :
      (x, value) ∈ trivialization.baseSet ×ˢ (Set.univ : Set E) :=
    ⟨hx, Set.mem_univ value⟩
  have htargetNhd :
      trivialization.baseSet ×ˢ (Set.univ : Set E) ∈ 𝓝 (x, value) :=
    (trivialization.open_baseSet.prod isOpen_univ).mem_nhds htarget
  simpa only [Submission.GeodesicODE.modelToTangent, trivialization] using
    (trivialization.continuousOn_symm (x, value) htarget).continuousAt
      htargetNhd

omit [CompleteSpace E] in
theorem exists_smooth_modelToTangent_extension
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (p q : M) (hq : q ∈ (trivializationAt E (TangentSpace I) p).baseSet) (v : E) :
    ∃ X : (y : M) → TangentSpace I y,
      CMDiff ∞ (T% X) ∧
        X =ᶠ[𝓝 q] (fun y => Submission.GeodesicODE.modelToTangent I p y v) := by
  exact exists_smooth_vectorField_eventuallyEq q
    (trivializationAt E (TangentSpace I) p).open_baseSet hq
    (modelToTangent_contMDiffOn p v)

noncomputable def smoothCoordinateField
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (q : M) (v : E) : (y : M) → TangentSpace I y :=
  Classical.choose (exists_smooth_modelToTangent_extension q q
    (mem_baseSet_trivializationAt E (TangentSpace I) q) v)

omit [CompleteSpace E] in
theorem smoothCoordinateField_contMDiff
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (q : M) (v : E) :
    CMDiff ∞ (T% (smoothCoordinateField (I := I) (M := M) q v)) :=
  (Classical.choose_spec (exists_smooth_modelToTangent_extension q q
    (mem_baseSet_trivializationAt E (TangentSpace I) q) v)).1

omit [CompleteSpace E] in
theorem smoothCoordinateField_eventuallyEq
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (q : M) (v : E) :
    smoothCoordinateField (I := I) (M := M) q v =ᶠ[𝓝 q]
      (fun y => Submission.GeodesicODE.modelToTangent I q y v) :=
  (Classical.choose_spec (exists_smooth_modelToTangent_extension q q
    (mem_baseSet_trivializationAt E (TangentSpace I) q) v)).2

omit [CompleteSpace E] in
theorem smoothCoordinateField_self
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (q : M) (v : E) :
    smoothCoordinateField (I := I) (M := M) q v q =
      Submission.GeodesicODE.modelToTangent I q q v :=
  (smoothCoordinateField_eventuallyEq (I := I) (M := M) q v).self_of_nhds

noncomputable def covariantChristoffel
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (q : M) (v w : E) : E :=
  ((trivializationAt E (TangentSpace I) q)
    ⟨q, cov (smoothCoordinateField (I := I) (M := M) q w) q
      (smoothCoordinateField (I := I) (M := M) q v q)⟩).2

theorem koszul_identity
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (htor : cov.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {X Y Z : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (x : M) :
    2 * inner ℝ (cov Y x (X x)) (Z x) =
      mvfderiv I (fun y : M => inner ℝ (Y y) (Z y)) x (X x)
      + mvfderiv I (fun y : M => inner ℝ (Z y) (X y)) x (Y x)
      - mvfderiv I (fun y : M => inner ℝ (X y) (Y y)) x (Z x)
      - inner ℝ (X x) (mlieBracket I Y Z x)
      + inner ℝ (Y x) (mlieBracket I Z X x)
      + inner ℝ (Z x) (mlieBracket I X Y x) := by
  have hXx : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYx : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hZx : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
  have hXY := (cov.torsion_eq_zero_iff.mp htor) hXx hYx
  have hYZ := (cov.torsion_eq_zero_iff.mp htor) hYx hZx
  have hZX := (cov.torsion_eq_zero_iff.mp htor) hZx hXx
  rw [hmet Y Z hY hZ x (X x), hmet Z X hZ hX x (Y x),
    hmet X Y hX hY x (Z x), ← hXY, ← hYZ, ← hZX]
  simp only [inner_sub_right, real_inner_comm]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem modelToTangent_self_coordinate (q : M) (v : TangentSpace I q) :
    Submission.GeodesicODE.modelToTangent I q q
      (((trivializationAt E (TangentSpace I) q) ⟨q, v⟩).2) = v := by
  let trivialization := trivializationAt E (TangentSpace I) q
  have hq : q ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) q
  change (trivialization.linearEquivAt ℝ q hq).symm
    (trivialization.linearEquivAt ℝ q hq v) = v
  exact (trivialization.linearEquivAt ℝ q hq).symm_apply_apply v

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem inner_modelToTangent_eq_coordMetric_center
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (q : M) (v w : E) :
    inner ℝ (Submission.GeodesicODE.modelToTangent I q q v)
      (Submission.GeodesicODE.modelToTangent I q q w) =
      Submission.GeodesicODE.coordMetric I M q (extChartAt I q q) v w := by
  rw [Submission.GeodesicODE.inner_eq_metricCoefficients]
  rw [Submission.GeodesicODE.coordMetric_apply I M q (mem_extChartAt_target q)]
  rw [(extChartAt I q).left_inv (mem_extChartAt_source q)]

omit [CompleteSpace E] in
theorem coordMetric_covariantChristoffel
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (q : M) (v w z : E) :
    Submission.GeodesicODE.coordMetric I M q (extChartAt I q q)
      (covariantChristoffel (I := I) cov q v w) z =
      inner ℝ
        (cov (smoothCoordinateField (I := I) (M := M) q w) q
          (smoothCoordinateField (I := I) (M := M) q v q))
        (smoothCoordinateField (I := I) (M := M) q z q) := by
  simp only [covariantChristoffel]
  rw [smoothCoordinateField_self (I := I) (M := M) q v,
    smoothCoordinateField_self (I := I) (M := M) q z]
  rw [← inner_modelToTangent_eq_coordMetric_center (M := M) q]
  congr 1
  simpa only using
    modelToTangent_self_coordinate (I := I) (M := M) q
      (cov (smoothCoordinateField (I := I) (M := M) q w) q
        (Submission.GeodesicODE.modelToTangent I q q v))

section CoordinateIdentities

variable
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [CompleteSpace E]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem mfderiv_extChartAt_apply_modelToTangent_self (q : M) (v : E) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I q) q
      (Submission.GeodesicODE.modelToTangent I q q v) = v := by
  have hq : q ∈ (chartAt H q).source := mem_chart_source H q
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hq]
  rw [Submission.GeodesicODE.modelToTangent,
    ← (trivializationAt E (TangentSpace I) q).symmL_apply (R := ℝ) hq]
  exact (trivializationAt E (TangentSpace I) q).continuousLinearMapAt_symmL hq v

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem mvfderiv_coordMetric_center [I.Boundaryless]
    (q : M) (a v w : E) :
    mvfderiv I
        (fun y : M => Submission.GeodesicODE.coordMetric I M q
          (extChartAt I q y) v w)
        q (Submission.GeodesicODE.modelToTangent I q q a) =
      fderiv ℝ
        (fun u => Submission.GeodesicODE.coordMetric I M q u v w)
        (extChartAt I q q) a := by
  let g : E → ℝ := fun u => Submission.GeodesicODE.coordMetric I M q u v w
  have hg : DifferentiableAt ℝ g (extChartAt I q q) :=
    (((Submission.GeodesicODE.coordMetric_contDiffAt I M q).clm_apply
      (contDiffAt_const (x := extChartAt I q q) (c := v))).clm_apply
        (contDiffAt_const (x := extChartAt I q q) (c := w))).differentiableAt
        (by norm_num)
  have hgM : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (extChartAt I q q) :=
    hg.mdifferentiableAt
  have hchart : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I q) q :=
    mdifferentiableAt_extChartAt (mem_chart_source H q)
  change mvfderiv I (g ∘ extChartAt I q) q
      (Submission.GeodesicODE.modelToTangent I q q a) = fderiv ℝ g _ a
  have hcomp := mfderiv_comp_apply q hgM hchart
    (Submission.GeodesicODE.modelToTangent I q q a)
  rw [mfderiv_extChartAt_apply_modelToTangent_self (I := I) (M := M) q,
    mfderiv_eq_fderiv] at hcomp
  have h := congrArg
    (NormedSpace.fromTangentSpace ((g ∘ extChartAt I q) q)) hcomp
  rw [show mvfderiv I (g ∘ extChartAt I q) q
      (Submission.GeodesicODE.modelToTangent I q q a) =
      NormedSpace.fromTangentSpace ((g ∘ extChartAt I q) q)
        ((mfderiv I 𝓘(ℝ, ℝ) (g ∘ extChartAt I q) q)
          (Submission.GeodesicODE.modelToTangent I q q a)) by rfl]
  exact h

omit [CompleteSpace E] in
theorem inner_smoothCoordinateField_eventuallyEq
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (q : M) (v w : E) :
    (fun y : M => inner ℝ
      (smoothCoordinateField (I := I) (M := M) q v y)
      (smoothCoordinateField (I := I) (M := M) q w y)) =ᶠ[𝓝 q]
    (fun y : M => Submission.GeodesicODE.coordMetric I M q
      (extChartAt I q y) v w) := by
  filter_upwards
    [smoothCoordinateField_eventuallyEq (I := I) (M := M) q v,
      smoothCoordinateField_eventuallyEq (I := I) (M := M) q w,
      (chartAt H q).open_source.mem_nhds (mem_chart_source H q)]
      with y hv hw hy
  have hy' : y ∈ (extChartAt I q).source := by
    simpa only [extChartAt_source] using hy
  rw [hv, hw, Submission.GeodesicODE.coordMetric_apply I M q
    ((extChartAt I q).map_source hy'),
    (extChartAt I q).left_inv hy',
    ← Submission.GeodesicODE.inner_eq_metricCoefficients]

omit [CompleteSpace E] in
theorem mvfderiv_inner_smoothCoordinateField [I.Boundaryless]
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (q : M) (a v w : E) :
    mvfderiv I
        (fun y : M => inner ℝ
          (smoothCoordinateField (I := I) (M := M) q v y)
          (smoothCoordinateField (I := I) (M := M) q w y))
        q (smoothCoordinateField (I := I) (M := M) q a q) =
      fderiv ℝ
        (fun u => Submission.GeodesicODE.coordMetric I M q u v w)
        (extChartAt I q q) a := by
  rw [smoothCoordinateField_self (I := I) (M := M) q a]
  let f : M → ℝ := fun y => inner ℝ
    (smoothCoordinateField (I := I) (M := M) q v y)
    (smoothCoordinateField (I := I) (M := M) q w y)
  let g : M → ℝ := fun y => Submission.GeodesicODE.coordMetric I M q
    (extChartAt I q y) v w
  have hfg : f =ᶠ[𝓝 q] g := inner_smoothCoordinateField_eventuallyEq q v w
  have hvalue : f q = g q := hfg.self_of_nhds
  change mvfderiv I f q _ = _
  rw [show mvfderiv I f q = mvfderiv I g q by
    simp only [mvfderiv]
    rw [hvalue, hfg.mfderiv_eq]
    first | rfl | (ext; rfl)]
  exact mvfderiv_coordMetric_center q a v w


omit [FiniteDimensional ℝ E] [CompleteSpace E]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem coordinateFieldPullback_eq_of_mem_target (q : M) (v : E)
    {u : E} (hu : u ∈ (extChartAt I q).target) :
    mpullbackWithin 𝓘(ℝ, E) I (extChartAt I q).symm
      (fun y => Submission.GeodesicODE.modelToTangent I q y v)
      (range I) u = v := by
  have hx : (extChartAt I q).symm u ∈ (chartAt H q).source := by
    simpa only [extChartAt_source] using (extChartAt I q).map_target hu
  rw [mpullbackWithin_apply]
  apply (isInvertible_mfderivWithin_extChartAt_symm hu).inverse_apply_eq.mpr
  rw [Submission.GeodesicODE.modelToTangent,
    ← (trivializationAt E (TangentSpace I) q).symmL_apply (R := ℝ) hx,
    TangentBundle.symmL_trivializationAt hx]
  rw [(extChartAt I q).right_inv hu]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem coordinateFieldPullback_eventuallyEq (q : M) (v : E) :
    mpullbackWithin 𝓘(ℝ, E) I (extChartAt I q).symm
      (fun y => Submission.GeodesicODE.modelToTangent I q y v)
      (range I) =ᶠ[𝓝[range I] (extChartAt I q q)] fun _ => v := by
  filter_upwards [extChartAt_target_mem_nhdsWithin q] with u hu
  exact coordinateFieldPullback_eq_of_mem_target q v hu


omit [FiniteDimensional ℝ E] [CompleteSpace E]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem mlieBracket_modelToTangent_self (q : M) (v w : E) :
    mlieBracket I
      (fun y => Submission.GeodesicODE.modelToTangent I q y v)
      (fun y => Submission.GeodesicODE.modelToTangent I q y w) q = 0 := by
  rw [← mlieBracketWithin_univ]
  rw [mlieBracketWithin_apply]
  simp only [preimage_univ, univ_inter]
  have hv := coordinateFieldPullback_eventuallyEq (I := I) (M := M) q v
  have hw := coordinateFieldPullback_eventuallyEq (I := I) (M := M) q w
  have hlie : lieBracketWithin ℝ
      (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I q).symm
        (fun y => Submission.GeodesicODE.modelToTangent I q y v) (range I))
      (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I q).symm
        (fun y => Submission.GeodesicODE.modelToTangent I q y w) (range I))
      (range I) (extChartAt I q q) = 0 := by
    rw [hv.lieBracketWithin_vectorField_eq_of_mem hw (mem_range_self _)]
    simp [lieBracketWithin]
  rw [hlie]
  exact ContinuousLinearMap.map_zero _

omit [CompleteSpace E]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem mlieBracket_smoothCoordinateField_self
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (q : M) (v w : E) :
    mlieBracket I
      (smoothCoordinateField (I := I) (M := M) q v)
      (smoothCoordinateField (I := I) (M := M) q w) q = 0 := by
  rw [(smoothCoordinateField_eventuallyEq (I := I) (M := M) q v).mlieBracket_vectorField_eq
    (smoothCoordinateField_eventuallyEq (I := I) (M := M) q w)]
  exact mlieBracket_modelToTangent_self q v w


omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem fderiv_coordMetric_symm_center [I.Boundaryless]
    (q : M) (a v w : E) :
    fderiv ℝ (Submission.GeodesicODE.coordMetric I M q)
        (extChartAt I q q) a v w =
      fderiv ℝ (Submission.GeodesicODE.coordMetric I M q)
        (extChartAt I q q) a w v := by
  let g := Submission.GeodesicODE.coordMetric I M q
  have hg : DifferentiableAt ℝ g (extChartAt I q q) :=
    (Submission.GeodesicODE.coordMetric_contDiffAt I M q).differentiableAt (by norm_num)
  have heq : (fun u => g u v w) =ᶠ[𝓝 (extChartAt I q q)] fun u => g u w v := by
    filter_upwards [extChartAt_target_mem_nhds q] with u hu
    exact Submission.GeodesicODE.coordMetric_symm I M q hu v w
  rw [← Submission.GeodesicODE.fderiv_metric_apply_const g _ a v w hg,
    ← Submission.GeodesicODE.fderiv_metric_apply_const g _ a w v hg]
  exact congrArg (fun L : E →L[ℝ] ℝ => L a) (heq.fderiv_eq (𝕜 := ℝ))

theorem covariantChristoffel_eq_christoffel [I.Boundaryless]
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (q : M) (v w : E) :
    covariantChristoffel (I := I) cov q v w =
      Submission.GeodesicODE.christoffel I M q (extChartAt I q q) v w := by
  let X := smoothCoordinateField (I := I) (M := M) q v
  let Y := smoothCoordinateField (I := I) (M := M) q w
  have hu : extChartAt I q q ∈ (extChartAt I q).target := mem_extChartAt_target q
  apply (Submission.GeodesicODE.coordMetricEquiv I M q _ hu).injective
  ext z
  rw [Submission.GeodesicODE.coordMetricEquiv_apply,
    Submission.GeodesicODE.coordMetricEquiv_apply]
  rw [coordMetric_covariantChristoffel (I := I) cov q v w z,
    Submission.GeodesicODE.coordMetric_christoffel I M q _ hu]
  rw [Submission.GeodesicODE.koszulOperator_apply]
  have hK := koszul_identity (I := I) cov htor hmet
    (smoothCoordinateField_contMDiff (I := I) (M := M) q v)
    (smoothCoordinateField_contMDiff (I := I) (M := M) q w)
    (smoothCoordinateField_contMDiff (I := I) (M := M) q z) q
  rw [mvfderiv_inner_smoothCoordinateField (I := I) (M := M) q v w z,
    mvfderiv_inner_smoothCoordinateField (I := I) (M := M) q w z v,
    mvfderiv_inner_smoothCoordinateField (I := I) (M := M) q z v w,
    mlieBracket_smoothCoordinateField_self (I := I) (M := M) q w z,
    mlieBracket_smoothCoordinateField_self (I := I) (M := M) q z v,
    mlieBracket_smoothCoordinateField_self (I := I) (M := M) q v w,
    inner_zero_right] at hK
  have hg : DifferentiableAt ℝ (Submission.GeodesicODE.coordMetric I M q)
      (extChartAt I q q) :=
    (Submission.GeodesicODE.coordMetric_contDiffAt I M q).differentiableAt (by norm_num)
  rw [Submission.GeodesicODE.fderiv_metric_apply_const _ _ v w z hg,
    Submission.GeodesicODE.fderiv_metric_apply_const _ _ w z v hg,
    Submission.GeodesicODE.fderiv_metric_apply_const _ _ z v w hg,
    fderiv_coordMetric_symm_center (I := I) (M := M) q w z v] at hK
  simp only [inner_zero_right, sub_zero, add_zero] at hK
  calc
    _ = (2 : ℝ)⁻¹ * (2 * inner ℝ
        (cov (smoothCoordinateField (I := I) (M := M) q w) q
          (smoothCoordinateField (I := I) (M := M) q v q))
        (smoothCoordinateField (I := I) (M := M) q z q)) := by ring
    _ = _ := by rw [hK]

noncomputable def covariantStateAcceleration
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (q : M) (state stateDerivative : E × E) : E :=
  stateDerivative.2 + covariantChristoffel (I := I) cov q state.2 state.2

theorem covariantStateAcceleration_eq_christoffel [I.Boundaryless]
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (q : M) (state stateDerivative : E × E)
    (hstate : state.1 = extChartAt I q q) :
    covariantStateAcceleration (I := I) cov q state stateDerivative =
      stateDerivative.2 + Submission.GeodesicODE.christoffel I M q state.1
        state.2 state.2 := by
  rw [covariantStateAcceleration,
    covariantChristoffel_eq_christoffel (I := I) cov htor hmet q]
  rw [hstate]

theorem coordinateField_eq_iff_zero_covariantStateAcceleration [I.Boundaryless]
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (q : M) (state stateDerivative : E × E)
    (hstate : state.1 = extChartAt I q q) :
    stateDerivative = Submission.GeodesicODE.coordinateField I M q state ↔
      stateDerivative.1 = state.2 ∧
        covariantStateAcceleration (I := I) cov q state stateDerivative = 0 := by
  rw [covariantStateAcceleration_eq_christoffel (I := I) cov htor hmet q
    state stateDerivative hstate]
  simp only [Submission.GeodesicODE.coordinateField]
  constructor
  · intro h
    have hfirst := congrArg Prod.fst h
    have hsecond := congrArg Prod.snd h
    refine ⟨hfirst, ?_⟩
    rw [hsecond]
    exact neg_add_cancel _
  · rintro ⟨hfirst, hacc⟩
    apply Prod.ext hfirst
    exact eq_neg_of_add_eq_zero_left hacc

end CoordinateIdentities

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem mfderiv_extChartAt_apply_modelToTangent
    (p x : M) (hx : x ∈ (extChartAt I p).source) (v : E) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I p) x
      (Submission.GeodesicODE.modelToTangent I p x v) = v := by
  have hx' : x ∈ (chartAt H p).source := by
    simpa [extChartAt_source] using hx
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hx']
  rw [Submission.GeodesicODE.modelToTangent,
    ← (trivializationAt E (TangentSpace I) p).symmL_apply (R := ℝ) hx']
  exact (trivializationAt E (TangentSpace I) p).continuousLinearMapAt_symmL hx' v

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
set_option backward.isDefEq.respectTransparency false in
theorem mpullback_extChartAt_const_eventuallyEq_modelToTangent
    (p x : M) (hx : x ∈ (extChartAt I p).source) (v : E) :
    mpullback I 𝓘(ℝ, E) (extChartAt I p) (fun _ : E => v) =ᶠ[𝓝 x]
      (fun y => Submission.GeodesicODE.modelToTangent I p y v) := by
  filter_upwards [(isOpen_extChartAt_source p).mem_nhds hx] with y hy
  rw [mpullback_apply]
  apply (isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mpr
  exact mfderiv_extChartAt_apply_modelToTangent p y hy v |>.symm

omit [FiniteDimensional ℝ E] in
theorem mlieBracket_modelToTangent
    (p x : M) (hx : x ∈ (extChartAt I p).source) (v w : E) :
    mlieBracket I
      (fun y => Submission.GeodesicODE.modelToTangent I p y v)
      (fun y => Submission.GeodesicODE.modelToTangent I p y w) x = 0 := by
  let V : (u : E) → TangentSpace 𝓘(ℝ, E) u := fun _ => v
  let W : (u : E) → TangentSpace 𝓘(ℝ, E) u := fun _ => w
  have hvDiff : MDiffAt (T% V) (extChartAt I p x) := by
    exact ((contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (E := E)
      (V := V) (x := extChartAt I p x) (n := 1)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
  have hwDiff : MDiffAt (T% W) (extChartAt I p x) := by
    exact ((contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (E := E)
      (V := W) (x := extChartAt I p x) (n := 1)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
  have hchart : CMDiffAt 2 (extChartAt I p) x :=
    contMDiffAt_extChartAt' (by simpa [extChartAt_source] using hx)
  letI : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (m := minSmoothness ℝ 2) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  have hnatural := mpullback_mlieBracket (I := I) (I' := 𝓘(ℝ, E))
    (n := (2 : ℕ∞ω))
    (V := V) (W := W) hvDiff hwDiff hchart
      (by simp : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω))
  have hv := mpullback_extChartAt_const_eventuallyEq_modelToTangent p x hx v
  have hw := mpullback_extChartAt_const_eventuallyEq_modelToTangent p x hx w
  rw [← hv.mlieBracket_vectorField_eq hw]
  rw [← hnatural]
  have hzero : mlieBracket 𝓘(ℝ, E) V W = 0 := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    ext u
    simp [lieBracketWithin, V, W]
    rfl
  rw [hzero]
  rw [mpullback_apply]
  exact ContinuousLinearMap.map_zero _


noncomputable def smoothChartCoordinateField
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v : E) : (y : M) → TangentSpace I y :=
  Classical.choose (exists_smooth_modelToTangent_extension p x hx v)

omit [CompleteSpace E] in
theorem smoothChartCoordinateField_contMDiff
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v : E) :
    CMDiff ∞ (T% (smoothChartCoordinateField (I := I) p x hx v)) :=
  (Classical.choose_spec (exists_smooth_modelToTangent_extension p x hx v)).1

omit [CompleteSpace E] in
theorem smoothChartCoordinateField_eventuallyEq
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v : E) :
    smoothChartCoordinateField (I := I) p x hx v =ᶠ[𝓝 x]
      (fun y => Submission.GeodesicODE.modelToTangent I p y v) :=
  (Classical.choose_spec (exists_smooth_modelToTangent_extension p x hx v)).2

omit [CompleteSpace E] in
theorem smoothChartCoordinateField_self
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v : E) :
    smoothChartCoordinateField (I := I) p x hx v x =
      Submission.GeodesicODE.modelToTangent I p x v :=
  (smoothChartCoordinateField_eventuallyEq p x hx v).self_of_nhds

noncomputable def covariantChristoffelAt
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v w : E) : E :=
  ((trivializationAt E (TangentSpace I) p)
    ⟨x, cov (smoothChartCoordinateField (I := I) p x hx w) x
      (smoothChartCoordinateField (I := I) p x hx v x)⟩).2

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem modelToTangent_coordinate
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v : TangentSpace I x) :
    Submission.GeodesicODE.modelToTangent I p x
      (((trivializationAt E (TangentSpace I) p) ⟨x, v⟩).2) = v := by
  let trivialization := trivializationAt E (TangentSpace I) p
  change (trivialization.linearEquivAt ℝ x hx).symm
    (trivialization.linearEquivAt ℝ x hx v) = v
  exact (trivialization.linearEquivAt ℝ x hx).symm_apply_apply v

omit [CompleteSpace E] in
theorem coordMetric_covariantChristoffelAt
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M => TangentSpace I y)]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v w z : E) :
    Submission.GeodesicODE.coordMetric I M p (extChartAt I p x)
      (covariantChristoffelAt (I := I) cov p x hx v w) z =
      inner ℝ
        (cov (smoothChartCoordinateField (I := I) p x hx w) x
          (smoothChartCoordinateField (I := I) p x hx v x))
        (smoothChartCoordinateField (I := I) p x hx z x) := by
  simp only [covariantChristoffelAt]
  rw [smoothChartCoordinateField_self (I := I) p x hx v,
    smoothChartCoordinateField_self (I := I) p x hx z]
  rw [Submission.GeodesicODE.coordMetric_apply I M p
    ((extChartAt I p).map_source (by simpa [extChartAt_source] using hx)),
    (extChartAt I p).left_inv (by simpa [extChartAt_source] using hx),
    ← Submission.GeodesicODE.inner_eq_metricCoefficients]
  congr 1
  exact modelToTangent_coordinate p x hx _

omit [CompleteSpace E] in
theorem inner_smoothChartCoordinateField_eventuallyEq
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M => TangentSpace I y)]
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v w : E) :
    (fun y : M => inner ℝ
      (smoothChartCoordinateField (I := I) p x hx v y)
      (smoothChartCoordinateField (I := I) p x hx w y)) =ᶠ[𝓝 x]
    (fun y : M => Submission.GeodesicODE.coordMetric I M p
      (extChartAt I p y) v w) := by
  have hxSource : x ∈ (extChartAt I p).source := by
    simpa [extChartAt_source] using hx
  filter_upwards
    [smoothChartCoordinateField_eventuallyEq (I := I) p x hx v,
      smoothChartCoordinateField_eventuallyEq (I := I) p x hx w,
      (isOpen_extChartAt_source p).mem_nhds hxSource]
      with y hv hw hy
  rw [hv, hw, Submission.GeodesicODE.coordMetric_apply I M p
    ((extChartAt I p).map_source hy),
    (extChartAt I p).left_inv hy,
    ← Submission.GeodesicODE.inner_eq_metricCoefficients]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem mvfderiv_coordMetric
    [I.Boundaryless]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M => TangentSpace I y)]
    (p x : M) (hx : x ∈ (extChartAt I p).source) (a v w : E) :
    mvfderiv I
        (fun y : M => Submission.GeodesicODE.coordMetric I M p
          (extChartAt I p y) v w)
        x (Submission.GeodesicODE.modelToTangent I p x a) =
      fderiv ℝ
        (fun u => Submission.GeodesicODE.coordMetric I M p u v w)
        (extChartAt I p x) a := by
  let g : E → ℝ := fun u => Submission.GeodesicODE.coordMetric I M p u v w
  have hu : extChartAt I p x ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hx
  have hg : DifferentiableAt ℝ g (extChartAt I p x) :=
    (((((Submission.GeodesicODE.coordMetric_contDiffOn I M p) _ hu).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hu)).clm_apply
        (contDiffAt_const (x := extChartAt I p x) (c := v))).clm_apply
          (contDiffAt_const (x := extChartAt I p x) (c := w))).differentiableAt (by norm_num)
  have hgM : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (extChartAt I p x) :=
    hg.mdifferentiableAt
  have hchart : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) x :=
    mdifferentiableAt_extChartAt (by simpa [extChartAt_source] using hx)
  change mvfderiv I (g ∘ extChartAt I p) x
      (Submission.GeodesicODE.modelToTangent I p x a) = fderiv ℝ g _ a
  have hcomp := mfderiv_comp_apply x hgM hchart
    (Submission.GeodesicODE.modelToTangent I p x a)
  rw [mfderiv_extChartAt_apply_modelToTangent p x hx a,
    mfderiv_eq_fderiv] at hcomp
  have h := congrArg
    (NormedSpace.fromTangentSpace ((g ∘ extChartAt I p) x)) hcomp
  rw [show mvfderiv I (g ∘ extChartAt I p) x
      (Submission.GeodesicODE.modelToTangent I p x a) =
      NormedSpace.fromTangentSpace ((g ∘ extChartAt I p) x)
        ((mfderiv I 𝓘(ℝ, ℝ) (g ∘ extChartAt I p) x)
          (Submission.GeodesicODE.modelToTangent I p x a)) by rfl]
  exact h

omit [CompleteSpace E] in
theorem mvfderiv_inner_smoothChartCoordinateField
    [I.Boundaryless] [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M => TangentSpace I y)]
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (a v w : E) :
    mvfderiv I
        (fun y : M => inner ℝ
          (smoothChartCoordinateField (I := I) p x hx v y)
          (smoothChartCoordinateField (I := I) p x hx w y))
        x (smoothChartCoordinateField (I := I) p x hx a x) =
      fderiv ℝ
        (fun u => Submission.GeodesicODE.coordMetric I M p u v w)
        (extChartAt I p x) a := by
  rw [smoothChartCoordinateField_self (I := I) p x hx a]
  let f : M → ℝ := fun y => inner ℝ
    (smoothChartCoordinateField (I := I) p x hx v y)
    (smoothChartCoordinateField (I := I) p x hx w y)
  let g : M → ℝ := fun y => Submission.GeodesicODE.coordMetric I M p
    (extChartAt I p y) v w
  have hfg : f =ᶠ[𝓝 x] g := inner_smoothChartCoordinateField_eventuallyEq p x hx v w
  have hvalue : f x = g x := hfg.self_of_nhds
  change mvfderiv I f x _ = _
  rw [show mvfderiv I f x = mvfderiv I g x by
    simp only [mvfderiv]
    rw [hvalue, hfg.mfderiv_eq]
    first | rfl | (ext; rfl)]
  exact mvfderiv_coordMetric p x (by simpa [extChartAt_source] using hx) a v w

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem fderiv_coordMetric_symm
    [I.Boundaryless]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M => TangentSpace I y)]
    (p : M) (u : E) (hu : u ∈ (extChartAt I p).target) (a v w : E) :
    fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) u a v w =
      fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) u a w v := by
  let g := Submission.GeodesicODE.coordMetric I M p
  have hg : DifferentiableAt ℝ g u :=
    ((((Submission.GeodesicODE.coordMetric_contDiffOn I M p) u hu).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hu))).differentiableAt (by norm_num)
  have heq : (fun y => g y v w) =ᶠ[𝓝 u] fun y => g y w v := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hu] with y hy
    exact Submission.GeodesicODE.coordMetric_symm I M p hy v w
  rw [← Submission.GeodesicODE.fderiv_metric_apply_const g _ a v w hg,
    ← Submission.GeodesicODE.fderiv_metric_apply_const g _ a w v hg]
  exact congrArg (fun L : E →L[ℝ] ℝ => L a) (heq.fderiv_eq (𝕜 := ℝ))

theorem mlieBracket_smoothChartCoordinateField
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v w : E) :
    mlieBracket I
      (smoothChartCoordinateField (I := I) p x hx v)
      (smoothChartCoordinateField (I := I) p x hx w) x = 0 := by
  rw [(smoothChartCoordinateField_eventuallyEq (I := I) p x hx v).mlieBracket_vectorField_eq
    (smoothChartCoordinateField_eventuallyEq (I := I) p x hx w)]
  exact mlieBracket_modelToTangent p x (by simpa [extChartAt_source] using hx) v w



theorem covariantChristoffelAt_eq_christoffel
    [I.Boundaryless] [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M => TangentSpace I y)]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (v w : E) :
    covariantChristoffelAt (I := I) cov p x hx v w =
      Submission.GeodesicODE.christoffel I M p (extChartAt I p x) v w := by
  have hxSource : x ∈ (extChartAt I p).source := by
    simpa [extChartAt_source] using hx
  have hu : extChartAt I p x ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hxSource
  apply (Submission.GeodesicODE.coordMetricEquiv I M p _ hu).injective
  ext z
  rw [Submission.GeodesicODE.coordMetricEquiv_apply,
    Submission.GeodesicODE.coordMetricEquiv_apply]
  rw [coordMetric_covariantChristoffelAt (I := I) cov p x hx v w z,
    Submission.GeodesicODE.coordMetric_christoffel I M p _ hu]
  rw [Submission.GeodesicODE.koszulOperator_apply]
  have hK := koszul_identity (I := I) cov htor hmet
    (smoothChartCoordinateField_contMDiff (I := I) p x hx v)
    (smoothChartCoordinateField_contMDiff (I := I) p x hx w)
    (smoothChartCoordinateField_contMDiff (I := I) p x hx z) x
  rw [mvfderiv_inner_smoothChartCoordinateField (I := I) (M := M) p x hx v w z,
    mvfderiv_inner_smoothChartCoordinateField (I := I) (M := M) p x hx w z v,
    mvfderiv_inner_smoothChartCoordinateField (I := I) (M := M) p x hx z v w,
    mlieBracket_smoothChartCoordinateField (I := I) p x hx w z,
    mlieBracket_smoothChartCoordinateField (I := I) p x hx z v,
    mlieBracket_smoothChartCoordinateField (I := I) p x hx v w,
    inner_zero_right] at hK
  have hg : DifferentiableAt ℝ (Submission.GeodesicODE.coordMetric I M p)
      (extChartAt I p x) :=
    ((((Submission.GeodesicODE.coordMetric_contDiffOn I M p) _ hu).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hu))).differentiableAt (by norm_num)
  rw [Submission.GeodesicODE.fderiv_metric_apply_const _ _ v w z hg,
    Submission.GeodesicODE.fderiv_metric_apply_const _ _ w z v hg,
    Submission.GeodesicODE.fderiv_metric_apply_const _ _ z v w hg,
    fderiv_coordMetric_symm (I := I) (M := M) p _ hu w z v] at hK
  simp only [inner_zero_right, sub_zero, add_zero] at hK
  calc
    _ = (2 : ℝ)⁻¹ * (2 * inner ℝ
        (cov (smoothChartCoordinateField (I := I) p x hx w) x
          (smoothChartCoordinateField (I := I) p x hx v x))
        (smoothChartCoordinateField (I := I) p x hx z x)) := by ring
    _ = _ := by rw [hK]

noncomputable def covariantCoordinateAcceleration
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (velocity acceleration : E) : E :=
  acceleration + covariantChristoffelAt (I := I) cov p x hx velocity velocity

theorem covariantCoordinateAcceleration_eq_christoffel
    [I.Boundaryless] [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M => TangentSpace I y)]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (velocity acceleration : E) :
    covariantCoordinateAcceleration (I := I) cov p x hx velocity acceleration =
      acceleration + Submission.GeodesicODE.christoffel I M p
        (extChartAt I p x) velocity velocity := by
  rw [covariantCoordinateAcceleration,
    covariantChristoffelAt_eq_christoffel (I := I) cov htor hmet p x hx]

theorem covariantCoordinateAcceleration_coordinateChange
    [I.Boundaryless] [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M => TangentSpace I y)]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (p q x : M)
    (hxp : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hxq : x ∈ (trivializationAt E (TangentSpace I) q).baseSet)
    (velocity acceleration : E) :
    let u := extChartAt I p x
    let A := fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q) u
    let H₂ := fderiv ℝ (fderiv ℝ (Submission.GeodesicODE.coordinateChange I p q)) u
    A (covariantCoordinateAcceleration (I := I) cov p x hxp velocity acceleration) =
      covariantCoordinateAcceleration (I := I) cov q x hxq
        (A velocity) (A acceleration + H₂ velocity velocity) := by
  dsimp only
  rw [covariantCoordinateAcceleration_eq_christoffel (I := I) cov htor hmet p x hxp,
    covariantCoordinateAcceleration_eq_christoffel (I := I) cov htor hmet q x hxq,
    map_add]
  have hu : extChartAt I p x ∈ Submission.GeodesicODE.coordinateChangeSource I p q := by
    exact Submission.GeodesicODE.extChartAt_mem_coordinateChangeSource I p q
      (by simpa [extChartAt_source] using hxp)
      (by simpa [extChartAt_source] using hxq)
  have hchange := Submission.GeodesicODE.christoffel_coordinateChange I M p q hu
    velocity velocity
  have hcoord : Submission.GeodesicODE.coordinateChange I p q (extChartAt I p x) =
      extChartAt I q x := by
    change extChartAt I q ((extChartAt I p).symm (extChartAt I p x)) = _
    rw [(extChartAt I p).left_inv (by simpa [extChartAt_source] using hxp)]
  rw [hcoord] at hchange
  rw [hchange]
  abel

noncomputable def covariantCoordinateStateAcceleration
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (state stateDerivative : E × E) : E :=
  covariantCoordinateAcceleration (I := I) cov p x hx state.2 stateDerivative.2

theorem coordinateField_eq_iff_zero_covariantCoordinateStateAcceleration
    [I.Boundaryless] [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M => TangentSpace I y)]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (state stateDerivative : E × E)
    (hstate : state.1 = extChartAt I p x) :
    stateDerivative = Submission.GeodesicODE.coordinateField I M p state ↔
      stateDerivative.1 = state.2 ∧
        covariantCoordinateStateAcceleration (I := I) cov p x hx state stateDerivative = 0 := by
  rw [covariantCoordinateStateAcceleration, covariantCoordinateAcceleration_eq_christoffel
    (I := I) cov htor hmet p x hx]
  rw [← hstate]
  simp only [Submission.GeodesicODE.coordinateField]
  constructor
  · intro h
    have hfirst := congrArg Prod.fst h
    have hsecond := congrArg Prod.snd h
    refine ⟨hfirst, ?_⟩
    rw [hsecond]
    exact neg_add_cancel _
  · rintro ⟨hfirst, hacc⟩
    apply Prod.ext hfirst
    exact eq_neg_of_add_eq_zero_left hacc

section CurveAcceleration

variable
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

omit [CompleteSpace E] in
theorem IsMIntegralCurveOn.geodesicSpray_hasDerivWithinAt_coordinates
    {s : Set ℝ} {orbit : ℝ → TangentBundle I M} {t₀ t : ℝ}
    (state₀ : TangentBundle I M)
    (horbit : IsMIntegralCurveOn orbit
      (Submission.GeodesicODE.geodesicSpray I M) s)
    (hinitial : orbit t₀ = state₀) (ht : t ∈ s)
    (hbase : (orbit t).1 ∈ (extChartAt I state₀.1).source) :
    HasDerivWithinAt (extChartAt I.tangent state₀ ∘ orbit)
      (Submission.GeodesicODE.coordinateField I M state₀.1
        (extChartAt I.tangent state₀ (orbit t))) s t := by
  have hchartSource : orbit t ∈ (chartAt (ModelProd H E) state₀).source := by
    apply (TangentBundle.mem_chart_source_iff (orbit t) state₀).mpr
    rw [← extChartAt_source I state₀.1]
    exact hbase
  have htangentSource : orbit t ∈ (extChartAt I.tangent state₀).source := by
    simpa only [extChartAt_source] using hchartSource
  have hraw := horbit.hasDerivWithinAt (t₀ := t₀) ht
    (show orbit t ∈ (extChartAt I.tangent (orbit t₀)).source by simpa only [hinitial] using htangentSource)
  rw [hinitial] at hraw
  apply hraw.congr_deriv
  have htrivialization := Submission.GeodesicODE.geodesicSpray_inCoordinates
    I M state₀ (orbit t) hbase
  have htrivializationApply :
      (trivializationAt (E × E) (TangentSpace I.tangent) state₀).continuousLinearMapAt
          ℝ (orbit t) (Submission.GeodesicODE.geodesicSpray I M (orbit t)) =
        Submission.GeodesicODE.coordinateField I M state₀.1
          (extChartAt I.tangent state₀ (orbit t)) := by
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt (E × E) (TangentSpace I.tangent) state₀) hchartSource]
    exact htrivialization
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hchartSource]
    at htrivializationApply
  rw [← mfderiv_chartAt_eq_tangentCoordChange hchartSource,
    ← (hasMFDerivAt_extChartAt hchartSource).mfderiv]
  exact htrivializationApply


set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] in
theorem isMIntegralCurveOn_geodesicSpray_of_hasDerivWithinAt_coordinates
    {s : Set ℝ} {orbit : ℝ → TangentBundle I M}
    (state₀ : TangentBundle I M)
    (hsource : ∀ t ∈ s, orbit t ∈ (extChartAt I.tangent state₀).source)
    (hcoordinate : ∀ t ∈ s,
      HasDerivWithinAt (extChartAt I.tangent state₀ ∘ orbit)
        (Submission.GeodesicODE.coordinateField I M state₀.1
          (extChartAt I.tangent state₀ (orbit t))) s t) :
    IsMIntegralCurveOn orbit (Submission.GeodesicODE.geodesicSpray I M) s := by
  intro time htime
  let coordinateCurve : ℝ → E × E := fun t => extChartAt I.tangent state₀ (orbit t)
  have horbitSource := hsource time htime
  have horbitChartSource : orbit time ∈ (chartAt (ModelProd H E) state₀).source := by
    rwa [← extChartAt_source I.tangent state₀]
  have horbitBaseChartSource : (orbit time).1 ∈ (chartAt H state₀.1).source :=
    (TangentBundle.mem_chart_source_iff (orbit time) state₀).mp horbitChartSource
  have horbitBaseSource : (orbit time).1 ∈ (extChartAt I state₀.1).source := by
    rwa [extChartAt_source I state₀.1]
  have hcoordinateTarget : coordinateCurve time ∈ (extChartAt I.tangent state₀).target :=
    (extChartAt I.tangent state₀).map_source horbitSource
  have hfieldCoordinates :
      mfderiv I.tangent 𝓘(ℝ, E × E) (extChartAt I.tangent state₀) (orbit time)
          (Submission.GeodesicODE.geodesicSpray I M (orbit time)) =
        Submission.GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time) := by
    have htrivialization := Submission.GeodesicODE.geodesicSpray_inCoordinates
      I M state₀ (orbit time) horbitBaseSource
    have htrivializationApply :
        (trivializationAt (E × E) (TangentSpace I.tangent) state₀).continuousLinearMapAt
            ℝ (orbit time) (Submission.GeodesicODE.geodesicSpray I M (orbit time)) =
          Submission.GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt (E × E) (TangentSpace I.tangent) state₀)
        horbitChartSource]
      exact htrivialization
    rw [TangentBundle.continuousLinearMapAt_trivializationAt horbitChartSource]
      at htrivializationApply
    exact htrivializationApply
  have hinverseDerivative :=
    (mdifferentiableWithinAt_extChartAt_symm hcoordinateTarget).hasMFDerivWithinAt
  have hcoordinateMapsTo : MapsTo coordinateCurve s (Set.range I.tangent) := by
    intro t ht
    apply extChartAt_target_subset_range state₀
    exact (extChartAt I.tangent state₀).map_source (hsource t ht)
  have hcomposed := HasMFDerivWithinAt.comp time hinverseDerivative
    (hcoordinate time htime).hasFDerivWithinAt.hasMFDerivWithinAt hcoordinateMapsTo
  have hinverseCoordinate :
      (extChartAt I.tangent state₀).symm (coordinateCurve time) = orbit time :=
    (extChartAt I.tangent state₀).left_inv horbitSource
  have hcomposedOrbit := hcomposed.congr_of_eventuallyEq (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change orbit t = (extChartAt I.tangent state₀).symm (coordinateCurve t)
    exact ((extChartAt I.tangent state₀).left_inv (hsource t ht)).symm)
    hinverseCoordinate.symm
  apply hcomposedOrbit.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro scalar
  change ℝ at scalar
  apply (isInvertible_mfderiv_extChartAt horbitSource).injective
  have hcancel := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
    hcoordinateTarget
  rw [hinverseCoordinate] at hcancel
  rw [ContinuousLinearMap.comp_apply]
  calc
    mfderiv I.tangent 𝓘(ℝ, E × E) (extChartAt I.tangent state₀) (orbit time)
        (mfderivWithin 𝓘(ℝ, E × E) I.tangent
          (extChartAt I.tangent state₀).symm (Set.range I.tangent)
          (coordinateCurve time)
          (ContinuousLinearMap.toSpanSingleton ℝ
            (Submission.GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time)) scalar)) =
      ContinuousLinearMap.toSpanSingleton ℝ
        (Submission.GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time)) scalar := by
      have hcancelApplied := congrArg
        (fun linearMap => linearMap (ContinuousLinearMap.toSpanSingleton ℝ
          (Submission.GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time)) scalar)) hcancel
      simp only [coordinateCurve, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] at hcancelApplied
      convert hcancelApplied using 1 <;> rfl
    _ = scalar • Submission.GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time) := by
      rw [ContinuousLinearMap.toSpanSingleton_apply]
    _ = mfderiv I.tangent 𝓘(ℝ, E × E) (extChartAt I.tangent state₀) (orbit time)
          (scalar • Submission.GeodesicODE.geodesicSpray I M (orbit time)) := by
      rw [map_smul, hfieldCoordinates]
    _ = mfderiv I.tangent 𝓘(ℝ, E × E) (extChartAt I.tangent state₀) (orbit time)
          ((ContinuousLinearMap.smulRight 1
            (Submission.GeodesicODE.geodesicSpray I M (orbit time))) scalar) := by
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self]


noncomputable def covariantCoordinateStateAccelerationOfSource
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (p x : M) (hx : x ∈ (extChartAt I p).source)
    (state stateDerivative : E × E) : E :=
  covariantCoordinateStateAcceleration (I := I) cov p x
    (by simpa [extChartAt_source] using hx) state stateDerivative

noncomputable def IsZeroCovariantAccelerationOn
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (state₀ : TangentBundle I M) (orbit : ℝ → TangentBundle I M) (s : Set ℝ)
    (hsource : ∀ t ∈ s, orbit t ∈ (extChartAt I.tangent state₀).source) : Prop :=
  ∀ t (ht : t ∈ s),
    let state := extChartAt I.tangent state₀ (orbit t)
    let baseSource : (orbit t).1 ∈ (extChartAt I state₀.1).source := by
      have hchart : orbit t ∈ (chartAt (ModelProd H E) state₀).source := by
        simpa only [extChartAt_source] using hsource t ht
      have hbase := (TangentBundle.mem_chart_source_iff (orbit t) state₀).mp hchart
      simpa only [extChartAt_source] using hbase
    ∃ stateDerivative : E × E,
      HasDerivWithinAt (extChartAt I.tangent state₀ ∘ orbit) stateDerivative s t ∧
      stateDerivative.1 = state.2 ∧
      covariantCoordinateStateAccelerationOfSource (I := I) cov state₀.1
        (orbit t).1 baseSource state stateDerivative = 0

theorem isMIntegralCurveOn_geodesicSpray_iff_zero_covariantAcceleration
    [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {s : Set ℝ} {orbit : ℝ → TangentBundle I M} {t₀ : ℝ}
    (state₀ : TangentBundle I M) (hinitial : orbit t₀ = state₀)
    (hsource : ∀ t ∈ s, orbit t ∈ (extChartAt I.tangent state₀).source) :
    IsMIntegralCurveOn orbit (Submission.GeodesicODE.geodesicSpray I M) s ↔
      IsZeroCovariantAccelerationOn (I := I) cov state₀ orbit s hsource := by
  constructor
  · intro horbit t ht
    let state := extChartAt I.tangent state₀ (orbit t)
    have hchart : orbit t ∈ (chartAt (ModelProd H E) state₀).source := by
      simpa only [extChartAt_source] using hsource t ht
    have hbaseChart := (TangentBundle.mem_chart_source_iff (orbit t) state₀).mp hchart
    have hbase : (orbit t).1 ∈ (extChartAt I state₀.1).source := by
      simpa only [extChartAt_source] using hbaseChart
    let hx : (orbit t).1 ∈
        (trivializationAt E (TangentSpace I) state₀.1).baseSet := by
      simpa using hbaseChart
    let stateDerivative := Submission.GeodesicODE.coordinateField I M state₀.1 state
    refine ⟨stateDerivative,
      IsMIntegralCurveOn.geodesicSpray_hasDerivWithinAt_coordinates
        state₀ horbit hinitial ht hbase, ?_⟩
    have hstate : state.1 = extChartAt I state₀.1 (orbit t).1 := by
      simp only [state, Submission.GeodesicODE.extChartAt_tangent_apply]
    have hconditions :=
      (coordinateField_eq_iff_zero_covariantCoordinateStateAcceleration
        (I := I) cov htor hmet state₀.1 (orbit t).1 hx state stateDerivative hstate).mp rfl
    simpa only [covariantCoordinateStateAccelerationOfSource,
      show (by simpa [extChartAt_source] using hbase :
        (orbit t).1 ∈ (trivializationAt E (TangentSpace I) state₀.1).baseSet) = hx from
          Subsingleton.elim _ _] using hconditions
  · intro hzero
    apply isMIntegralCurveOn_geodesicSpray_of_hasDerivWithinAt_coordinates state₀ hsource
    intro t ht
    obtain ⟨stateDerivative, hderivative, htangent, hacceleration⟩ := hzero t ht
    let state := extChartAt I.tangent state₀ (orbit t)
    have hchart : orbit t ∈ (chartAt (ModelProd H E) state₀).source := by
      simpa only [extChartAt_source] using hsource t ht
    have hbaseChart := (TangentBundle.mem_chart_source_iff (orbit t) state₀).mp hchart
    have hbase : (orbit t).1 ∈ (extChartAt I state₀.1).source := by
      simpa only [extChartAt_source] using hbaseChart
    let hx : (orbit t).1 ∈
        (trivializationAt E (TangentSpace I) state₀.1).baseSet := by
      simpa using hbaseChart
    have hstate : state.1 = extChartAt I state₀.1 (orbit t).1 := by
      simp only [state, Submission.GeodesicODE.extChartAt_tangent_apply]
    have hfield :=
      (coordinateField_eq_iff_zero_covariantCoordinateStateAcceleration
        (I := I) cov htor hmet state₀.1 (orbit t).1 hx state stateDerivative hstate).mpr
        ⟨htangent, by
          simpa only [covariantCoordinateStateAccelerationOfSource,
            show (by simpa [extChartAt_source] using hbase :
              (orbit t).1 ∈ (trivializationAt E (TangentSpace I) state₀.1).baseSet) = hx from
                Subsingleton.elim _ _] using hacceleration⟩
    rw [← hfield]
    exact hderivative

end CurveAcceleration

end Submission.SphereTheorem
