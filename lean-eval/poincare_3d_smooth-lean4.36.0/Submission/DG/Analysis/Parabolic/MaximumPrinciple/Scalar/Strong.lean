-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Boundary/SmoothAnnulus.lean, DifferentialGeometry/Geometry/Boundary/DefiningFunction/Basic.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Barrier.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Strong.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Tactic.Linarith
import Submission.DG.Geometry.Operator.Scalar.Calculus
import Submission.DG.Geometry.Operator.Gradient.NormSquared
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Mathlib.Analysis.InnerProductSpace.Calculus
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak
import Submission.DG.Analysis.Calculus.Derivative.Curve
import Submission.DG.Geometry.Curvature.Riemann.Basic.Field
import Submission.DG.Geometry.Operator.Laplacian.LeviCivitaIdentification
import Mathlib.Topology.Connected.Clopen
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Boundary/SmoothAnnulus.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace SmoothBumpFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private abbrev ChartEuclidean := EuclideanSpace Real (Fin (Module.finrank Real E))

def chartRadiusSq (a c x : M) : Real :=
  ‖(toEuclidean (E := E)) (extChartAt I a x - extChartAt I a c)‖ ^ 2

private theorem chartRadiusSq_contMDiffOn
    (a c : M) :
    ContMDiffOn I 𝓘(Real, Real) ∞ (chartRadiusSq (I := I) a c)
      (chartAt H a).source := by
  unfold chartRadiusSq
  intro x hx
  have hq : ContDiff Real ∞
      (fun z : E => ‖(toEuclidean (E := E)) (z - extChartAt I a c)‖ ^ 2) := by
    exact ((toEuclidean (E := E)).contDiff.comp
      (contDiff_id.sub contDiff_const)).norm_sq Real
  rw [show (fun x : M =>
      ‖(toEuclidean (E := E)) (extChartAt I a x - extChartAt I a c)‖ ^ 2) =
        (fun z : E => ‖(toEuclidean (E := E)) (z - extChartAt I a c)‖ ^ 2) ∘
          extChartAt I a by
    funext y
    rfl]
  exact (hq.contMDiff.contMDiffAt.comp x
    (((contMDiffOn_extChartAt (I := I) (x := a)) x hx).contMDiffAt
      ((chartAt H a).open_source.mem_nhds hx))).contMDiffWithinAt

def cutoffChartRadiusSq
    {a : M} (b : SmoothBumpFunction I a) (c : M) (Q : Real) (x : M) : Real :=
  b x * chartRadiusSq (I := I) a c x + Q * (1 - b x)

theorem cutoffChartRadiusSq_contMDiff [T2Space M]
    {a c : M} (b : SmoothBumpFunction I a)
    (Q : Real) :
    ContMDiff I 𝓘(Real, Real) ∞ (cutoffChartRadiusSq (I := I) b c Q) := by
  unfold cutoffChartRadiusSq
  have hfirst : ContMDiff I 𝓘(Real, Real) ∞
      (fun x => b x * chartRadiusSq (I := I) a c x) := by
    simpa only [smul_eq_mul] using
      b.contMDiff_smul (chartRadiusSq_contMDiffOn (I := I) a c)
  exact hfirst.add (contMDiff_const.mul (contMDiff_const.sub b.contMDiff))

omit [IsManifold I ∞ M] in
theorem cutoffChartRadiusSq_nonneg
    {a c : M} (b : SmoothBumpFunction I a) {Q : Real} (hQ : 0 ≤ Q) (x : M) :
    0 ≤ cutoffChartRadiusSq (I := I) b c Q x := by
  exact add_nonneg
    (mul_nonneg b.nonneg (sq_nonneg _))
    (mul_nonneg hQ (sub_nonneg.mpr b.le_one))

omit [IsManifold I ∞ M] in
theorem cutoffChartRadiusSq_pos_of_ne
    {a c : M} (b : SmoothBumpFunction I a)
    (hc : c ∈ (chartAt H a).source) {Q : Real} (hQ : 0 < Q)
    {x : M} (hxc : x ≠ c) :
    0 < cutoffChartRadiusSq (I := I) b c Q x := by
  by_cases hb : b x = 0
  · simp [cutoffChartRadiusSq, hb, hQ]
  · have hbx : 0 < b x := lt_of_le_of_ne b.nonneg (Ne.symm hb)
    have hx : x ∈ (chartAt H a).source := by
      apply b.support_subset_source
      simpa [Function.mem_support] using hb
    have hchart : extChartAt I a x ≠ extChartAt I a c := by
      intro heq
      apply hxc
      have := congrArg (extChartAt I a).symm heq
      rw [(extChartAt I a).left_inv
          (show x ∈ (extChartAt I a).source by simpa [extChartAt_source] using hx),
        (extChartAt I a).left_inv
          (show c ∈ (extChartAt I a).source by simpa [extChartAt_source] using hc)] at this
      exact this
    have hq : 0 < chartRadiusSq (I := I) a c x := by
      unfold chartRadiusSq
      have hsub : extChartAt I a x - extChartAt I a c ≠ 0 :=
        sub_ne_zero.mpr hchart
      have heucl : (toEuclidean (E := E))
          (extChartAt I a x - extChartAt I a c) ≠ 0 := by
        simpa using (toEuclidean (E := E)).injective.ne hsub
      positivity
    unfold cutoffChartRadiusSq
    exact add_pos_of_pos_of_nonneg (mul_pos hbx hq)
      (mul_nonneg hQ.le (sub_nonneg.mpr b.le_one))

omit [IsManifold I ∞ M] in
theorem pos_and_chartRadiusSq_lt_of_cutoffChartRadiusSq_lt
    {a c x : M} (b : SmoothBumpFunction I a) {Q R : Real}
    (hRQ : R < Q) (h : cutoffChartRadiusSq (I := I) b c Q x < R) :
    0 < b x ∧ chartRadiusSq (I := I) a c x < Q := by
  have hb0 := b.nonneg (x := x)
  unfold cutoffChartRadiusSq at h
  have hfactor : b x * (chartRadiusSq (I := I) a c x - Q) < 0 := by
    nlinarith
  have hbne : b x ≠ 0 := by
    intro hb
    rw [hb, zero_mul] at hfactor
    exact (lt_irrefl 0) hfactor
  have hbpos : 0 < b x := lt_of_le_of_ne hb0 (Ne.symm hbne)
  rcases (mul_neg_iff.mp hfactor) with hcase | hcase
  · exact ⟨hbpos, by linarith [hcase.2]⟩
  · exact (not_lt_of_ge hb0 hcase.1).elim

omit [IsManifold I ∞ M] in
private theorem cutoffChartRadiusSq_eventuallyEq
    {a c x : M} (b : SmoothBumpFunction I a)
    (hx : x ∈ (chartAt H a).source)
    (hd : dist (extChartAt I a x) (extChartAt I a a) < b.rIn)
    (Q : Real) :
    EventuallyEq (nhds x) (cutoffChartRadiusSq (I := I) b c Q)
      (chartRadiusSq (I := I) a c) := by
  filter_upwards [b.eventuallyEq_one_of_dist_lt hx hd] with y hy
  simp [cutoffChartRadiusSq, hy]

private theorem fderiv_chartRadiusSq_apply_self (z z0 : E) :
    fderiv Real
        (fun w : E => ‖(toEuclidean (E := E)) (w - z0)‖ ^ 2) z (z - z0) =
      2 * ‖(toEuclidean (E := E)) (z - z0)‖ ^ 2 := by
  have h := (((toEuclidean (E := E)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const z0))).norm_sq
  change fderiv Real
      (fun x => ‖((toEuclidean (E := E) : E → ChartEuclidean) ∘
        fun y => id y - z0) x‖ ^ 2) z (z - z0) = _
  rw [h.fderiv]
  simp only [id_eq, Function.comp_apply, map_sub, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.sub_comp, FunLike.coe_smul,
    FunLike.coe_sub, ContinuousLinearMap.coe_comp, coe_innerSL_apply,
    ContinuousLinearEquiv.coe_coe, Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm ((toEuclidean (E := E)) z0) ((toEuclidean (E := E)) z)]
  rw [norm_sub_sq_real]
  rw [real_inner_comm ((toEuclidean (E := E)) z0) ((toEuclidean (E := E)) z)]
  ring

private theorem chartRadiusSq_mfderiv_ne_zero
    {a c x : M} (hc : c ∈ (chartAt H a).source)
    (hx : x ∈ (chartAt H a).source) (hxc : x ≠ c) :
    mfderiv I 𝓘(Real, Real) (chartRadiusSq (I := I) a c) x ≠ 0 := by
  let z : E := extChartAt I a x
  let z0 : E := extChartAt I a c
  let q : E → Real := fun w => ‖(toEuclidean (E := E)) (w - z0)‖ ^ 2
  have hq : MDifferentiableAt 𝓘(Real, E) 𝓘(Real, Real) q z := by
    have hqcd : ContMDiff 𝓘(Real, E) 𝓘(Real, Real) ∞ q :=
      (((toEuclidean (E := E)).contDiff.comp
        (contDiff_id.sub contDiff_const)).norm_sq Real).contMDiff
    exact hqcd.mdifferentiable (by simp) z
  have hchart : MDifferentiableAt I 𝓘(Real, E) (extChartAt I a) x :=
    mdifferentiableAt_extChartAt (I := I) hx
  have hfun : chartRadiusSq (I := I) a c = q ∘ extChartAt I a := by
    funext y
    rfl
  have hcomp :
      mvfderiv I (chartRadiusSq (I := I) a c) x =
        (mvfderiv 𝓘(Real, E) q z).comp
          (mfderiv I 𝓘(Real, E) (extChartAt I a) x) := by
    rw [hfun]
    exact mvfderiv_comp x hq hchart
  intro hzero
  have hmvzero : mvfderiv I (chartRadiusSq (I := I) a c) x = 0 := by
    simp [mvfderiv, hzero]
  let v : TangentSpace 𝓘(Real, E) z :=
    (NormedSpace.fromTangentSpace (𝕜 := Real) (E := E) z).symm (z - z0)
  have hinv := isInvertible_mfderiv_extChartAt (I := I)
    (show x ∈ (extChartAt I a).source by simpa [extChartAt_source] using hx)
  obtain ⟨w, hw⟩ := hinv.surjective v
  have happzero := congrArg
    (fun L : TangentSpace I x →L[Real] Real => L w) hmvzero
  rw [hcomp] at happzero
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at happzero
  rw [hw] at happzero
  have hz_ne : z ≠ z0 := by
    intro hz
    apply hxc
    have hs := congrArg (extChartAt I a).symm hz
    rw [(extChartAt I a).left_inv
      (show x ∈ (extChartAt I a).source by simpa [extChartAt_source] using hx),
      (extChartAt I a).left_inv
        (show c ∈ (extChartAt I a).source by simpa [extChartAt_source] using hc)] at hs
    exact hs
  have hL_ne : (toEuclidean (E := E)) (z - z0) ≠ 0 := by
    intro hL
    have hsub := (toEuclidean (E := E)).injective
      (show (toEuclidean (E := E)) (z - z0) =
        (toEuclidean (E := E)) 0 by simpa using hL)
    exact (sub_ne_zero.mpr hz_ne) hsub
  have happ := fderiv_chartRadiusSq_apply_self (E := E) z z0
  have happmv : mvfderiv 𝓘(Real, E) q z v =
      2 * ‖(toEuclidean (E := E)) (z - z0)‖ ^ 2 := by
    dsimp [v]
    simp only [mvfderiv, mfderiv_eq_fderiv]
    change fderiv Real q z (z - z0) =
      2 * ‖(toEuclidean (E := E)) (z - z0)‖ ^ 2
    simpa [q] using happ
  rw [happmv] at happzero
  have hpos : 0 < 2 * ‖(toEuclidean (E := E)) (z - z0)‖ ^ 2 := by
    positivity
  exact hpos.ne' happzero

private theorem cutoffChartRadiusSq_mfderiv_ne_zero
    {a c x : M} (b : SmoothBumpFunction I a) (hc : c ∈ (chartAt H a).source)
    (hx : x ∈ (chartAt H a).source)
    (hd : dist (extChartAt I a x) (extChartAt I a a) < b.rIn)
    (hxc : x ≠ c) (Q : Real) :
    mfderiv I 𝓘(Real, Real) (cutoffChartRadiusSq (I := I) b c Q) x ≠ 0 := by
  have hev := cutoffChartRadiusSq_eventuallyEq (I := I) (c := c) b hx hd Q
  rw [hev.mfderiv_eq]
  exact chartRadiusSq_mfderiv_ne_zero (I := I) hc hx hxc

theorem cutoffChartRadiusSq_gradient_ne_zero
    (g : SmoothRiemannianMetric I M) {a c x : M}
    (b : SmoothBumpFunction I a) (hc : c ∈ (chartAt H a).source)
    (hx : x ∈ (chartAt H a).source)
    (hd : dist (extChartAt I a x) (extChartAt I a a) < b.rIn)
    (hxc : x ≠ c) (Q : Real) :
    gradientFun (I := I) g (cutoffChartRadiusSq (I := I) b c Q) x ≠ 0 := by
  intro hgrad
  apply cutoffChartRadiusSq_mfderiv_ne_zero b hc hx hd hxc Q
  apply ContinuousLinearMap.ext
  intro v
  have hinner := inner_gradientFun (I := I) g
    (cutoffChartRadiusSq (I := I) b c Q) x v
  rw [hgrad] at hinner
  apply (NormedSpace.fromTangentSpace
    (cutoffChartRadiusSq (I := I) b c Q x)).injective
  simpa [mvfderiv] using hinner.symm

omit [IsManifold I ∞ M] in
theorem dist_lt_rIn_of_chartRadiusSq_lt
    {a c x : M} (b : SmoothBumpFunction I a)
    (hc_dist : dist (extChartAt I a c) (extChartAt I a a) < b.rIn)
    (hq : chartRadiusSq (I := I) a c x <
      ((b.rIn - dist (extChartAt I a c) (extChartAt I a a)) /
        (2 * (‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1))) ^ 2) :
    dist (extChartAt I a x) (extChartAt I a a) < b.rIn := by
  let C : Real := ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1
  let s : Real :=
    (b.rIn - dist (extChartAt I a c) (extChartAt I a a)) / (2 * C)
  have hC : 0 < C := by
    dsimp [C]
    linarith [norm_nonneg
      (toEuclidean (E := E)).symm.toContinuousLinearMap]
  have hgap : 0 < b.rIn - dist (extChartAt I a c) (extChartAt I a a) :=
    sub_pos.mpr hc_dist
  have hs : 0 < s := by
    dsimp only [s]
    positivity
  have hxc_eucl : ‖(toEuclidean (E := E))
      (extChartAt I a x - extChartAt I a c)‖ < s := by
    apply (sq_lt_sq₀ (norm_nonneg _) hs.le).mp
    simpa only [chartRadiusSq, s, C] using hq
  have hxc : dist (extChartAt I a x) (extChartAt I a c) < C * s := by
    have hop := (toEuclidean (E := E)).symm.toContinuousLinearMap.le_opNorm
      ((toEuclidean (E := E)) (extChartAt I a x - extChartAt I a c))
    rw [dist_eq_norm]
    calc
      ‖extChartAt I a x - extChartAt I a c‖ ≤
          ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ *
            ‖(toEuclidean (E := E))
              (extChartAt I a x - extChartAt I a c)‖ := by
        simpa using hop
      _ < C * s := by
        apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        · dsimp [C]
          linarith [norm_nonneg
            (toEuclidean (E := E)).symm.toContinuousLinearMap]
        · exact hxc_eucl
        · exact (norm_nonneg _)
        · exact hC
  calc
    dist (extChartAt I a x) (extChartAt I a a) ≤
        dist (extChartAt I a x) (extChartAt I a c) +
          dist (extChartAt I a c) (extChartAt I a a) := dist_triangle _ _ _
    _ < C * s + dist (extChartAt I a c) (extChartAt I a a) :=
      by simpa [add_comm] using
        add_lt_add_right hxc (dist (extChartAt I a c) (extChartAt I a a))
    _ < b.rIn := by
      have hCs : C * s =
          (b.rIn - dist (extChartAt I a c) (extChartAt I a a)) / 2 := by
        dsimp [s]
        field_simp
      rw [hCs]
      nlinarith

theorem isCompact_sublevel_cutoffChartRadiusSq [T2Space M]
    {a c : M} (b : SmoothBumpFunction I a) {Q R : Real} (hRQ : R < Q) :
    IsCompact {x : M | cutoffChartRadiusSq (I := I) b c Q x ≤ R} := by
  apply b.hasCompactSupport.of_isClosed_subset
    (isClosed_le (cutoffChartRadiusSq_contMDiff (I := I) b Q).continuous continuous_const)
  intro x hx
  change cutoffChartRadiusSq (I := I) b c Q x ≤ R at hx
  apply subset_tsupport
  intro hb
  have heq : cutoffChartRadiusSq (I := I) b c Q x = Q := by
    simp [cutoffChartRadiusSq, hb]
  rw [heq] at hx
  exact (not_le_of_gt hRQ) hx

theorem exists_cutoffChartRadiusSq_sublevel_subset [T2Space M]
    {a c : M} (b : SmoothBumpFunction I a)
    (hc : c ∈ (chartAt H a).source) {Q : Real} (hQ : 0 < Q)
    {V : Set M} (hV : V ∈ nhds c) :
    ∃ r : Real, 0 < r ∧
      {x | cutoffChartRadiusSq (I := I) b c Q x < r} ⊆ V := by
  obtain ⟨U, hUV, hUopen, hcU⟩ := mem_nhds_iff.mp hV
  let rho := cutoffChartRadiusSq (I := I) b c Q
  let K : Set M := {x | rho x ≤ Q / 2} ∩ Uᶜ
  have hK : IsCompact K :=
    (isCompact_sublevel_cutoffChartRadiusSq b (half_lt_self hQ)).inter_right hUopen.isClosed_compl
  by_cases hKne : K.Nonempty
  · obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hKne
      (cutoffChartRadiusSq_contMDiff (I := I) b Q).continuous.continuousOn
    have hx0c : x0 ≠ c := by
      intro heq
      exact hx0.2 (heq ▸ hcU)
    have hpos : 0 < rho x0 := cutoffChartRadiusSq_pos_of_ne b hc hQ hx0c
    refine ⟨min (Q / 2) (rho x0 / 2), lt_min (half_pos hQ) (half_pos hpos), ?_⟩
    intro x hx
    change rho x < min (Q / 2) (rho x0 / 2) at hx
    apply hUV
    by_contra hxU
    have hxK : x ∈ K := ⟨hx.le.trans (min_le_left _ _), hxU⟩
    have hvalue := hmin hxK
    have hhalf := hx.trans_le (min_le_right (Q / 2) (rho x0 / 2))
    change rho x0 ≤ rho x at hvalue
    linarith only [hpos, hvalue, hhalf]
  · refine ⟨Q / 2, half_pos hQ, ?_⟩
    intro x hx
    change rho x < Q / 2 at hx
    apply hUV
    by_contra hxU
    exact hKne ⟨x, hx.le, hxU⟩

theorem exists_annulus_neighborhood [T2Space M]
    (a : M) {Omega : Set M} (hOmega : Omega ∈ nhds a) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ Omega ∧
      ∀ c ∈ U, ∀ y ∈ U, c ≠ y → ∀ V : Set M, V ∈ nhds c →
        ∃ (rho : M → Real) (r R : Real),
          ContMDiff I 𝓘(Real, Real) ∞ rho ∧ rho c = 0 ∧ 0 < r ∧ r < R ∧
          IsCompact {z : M | r ≤ rho z ∧ rho z ≤ R} ∧
          {z : M | r ≤ rho z ∧ rho z ≤ R} ⊆ Omega ∧
          r ≤ rho y ∧ rho y < R ∧
          (∀ z, rho z = r → z ∈ V) ∧
          ∀ (g : SmoothRiemannianMetric I M),
            ∀ z ∈ {z : M | r ≤ rho z ∧ rho z ≤ R},
              gradientFun (I := I) g rho z ≠ 0 := by
  obtain ⟨b, -, hbOmega⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) a).mem_iff.mp hOmega
  let C : Real := ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1
  have hC : 0 < C := by
    dsimp only [C]
    linarith [norm_nonneg (toEuclidean (E := E)).symm.toContinuousLinearMap]
  let S : Set E := Metric.ball (extChartAt I a a) (b.rIn / 2) ∩
    {z | ‖(toEuclidean (E := E)) (z - extChartAt I a a)‖ < b.rIn / (8 * C)}
  have hSopen : IsOpen S :=
    Metric.isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)
  let U : Set M := (chartAt H a).source ∩ extChartAt I a ⁻¹' S
  have hUopen : IsOpen U := isOpen_extChartAt_preimage a hSopen
  have haU : a ∈ U := by
    refine ⟨mem_chart_source H a, ?_, ?_⟩
    · change dist (extChartAt I a a) (extChartAt I a a) < b.rIn / 2
      simpa only [dist_self] using half_pos b.rIn_pos
    · change ‖(toEuclidean (E := E))
        (extChartAt I a a - extChartAt I a a)‖ < b.rIn / (8 * C)
      simp only [sub_self, map_zero, norm_zero]
      exact div_pos b.rIn_pos (mul_pos (by norm_num) hC)
  have hcore {x : M} (hx : x ∈ U) :
      dist (extChartAt I a x) (extChartAt I a a) < b.rIn := by
    have hhalf : dist (extChartAt I a x) (extChartAt I a a) < b.rIn / 2 := hx.2.1
    linarith only [hhalf, b.rIn_pos]
  have hbone {x : M} (hx : x ∈ U) : b x = 1 := b.one_of_dist_le hx.1 (hcore hx).le
  have hUsupport : U ⊆ tsupport b := by
    intro x hx
    apply subset_tsupport
    change b x ≠ 0
    rw [hbone hx]
    exact one_ne_zero
  have hclosureSupport : closure U ⊆ tsupport b :=
    closure_minimal hUsupport (isClosed_tsupport _)
  refine ⟨U, hUopen, haU,
    b.hasCompactSupport.of_isClosed_subset isClosed_closure hclosureSupport,
    hclosureSupport.trans hbOmega, ?_⟩
  intro c hc y hy hcy V hV
  have hc_dist : dist (extChartAt I a c) (extChartAt I a a) < b.rIn := hcore hc
  let scale : Real :=
    (b.rIn - dist (extChartAt I a c) (extChartAt I a a)) / (2 * C)
  have hscale : 0 < scale := div_pos (sub_pos.mpr hc_dist) (by positivity)
  have hsmall : b.rIn / (4 * C) < scale := by
    have hden : 0 < 4 * C := by positivity
    have hcHalf : dist (extChartAt I a c) (extChartAt I a a) < b.rIn / 2 := hc.2.1
    calc
      b.rIn / (4 * C) <
          (2 * (b.rIn - dist (extChartAt I a c) (extChartAt I a a))) / (4 * C) := by
        apply (div_lt_div_iff₀ hden hden).mpr
        nlinarith only [hcHalf, hden]
      _ = scale := by dsimp only [scale]; field_simp; ring
  have hySmall : ‖(toEuclidean (E := E))
      (extChartAt I a y - extChartAt I a a)‖ < b.rIn / (8 * C) := hy.2.2
  have hcSmall : ‖(toEuclidean (E := E))
      (extChartAt I a a - extChartAt I a c)‖ < b.rIn / (8 * C) := by
    have hcSmall' : ‖(toEuclidean (E := E))
        (extChartAt I a c - extChartAt I a a)‖ < b.rIn / (8 * C) := hc.2.2
    simpa only [map_sub, norm_sub_rev] using hcSmall'
  have hcySmall : ‖(toEuclidean (E := E))
      (extChartAt I a y - extChartAt I a c)‖ < b.rIn / (4 * C) := by
    have heq : (toEuclidean (E := E)) (extChartAt I a y - extChartAt I a c) =
        (toEuclidean (E := E)) (extChartAt I a y - extChartAt I a a) +
          (toEuclidean (E := E)) (extChartAt I a a - extChartAt I a c) := by
      rw [← map_add]
      congr 1
      abel
    rw [heq]
    apply (norm_add_le _ _).trans_lt
    have hsum := add_lt_add hySmall hcSmall
    have heqDiv : b.rIn / (8 * C) + b.rIn / (8 * C) = b.rIn / (4 * C) := by
      field_simp
      ring
    rwa [heqDiv] at hsum
  let Q : Real := scale ^ 2
  have hQ : 0 < Q := sq_pos_of_pos hscale
  let rho : M → Real := cutoffChartRadiusSq (I := I) b c Q
  have hrho : ContMDiff I 𝓘(Real, Real) ∞ rho := cutoffChartRadiusSq_contMDiff b Q
  have hrhoc : rho c = 0 := by
    simp [rho, cutoffChartRadiusSq, chartRadiusSq, hbone hc]
  have hrhoy : 0 < rho y := cutoffChartRadiusSq_pos_of_ne b hc.1 hQ (Ne.symm hcy)
  have hyQ : rho y < Q := by
    rw [show rho y = chartRadiusSq (I := I) a c y by
      simp [rho, cutoffChartRadiusSq, hbone hy]]
    exact (sq_lt_sq₀ (norm_nonneg _) hscale.le).mpr (hcySmall.trans hsmall)
  obtain ⟨r0, hr0, hr0V⟩ := exists_cutoffChartRadiusSq_sublevel_subset b hc.1 hQ hV
  let r : Real := min (r0 / 2) (rho y / 2)
  have hr : 0 < r := lt_min (half_pos hr0) (half_pos hrhoy)
  have hrr0 : r < r0 := (min_le_left _ _).trans_lt (half_lt_self hr0)
  have hry : r < rho y := (min_le_right _ _).trans_lt (half_lt_self hrhoy)
  let R : Real := (rho y + Q) / 2
  have hyR : rho y < R := by dsimp only [R]; linarith only [hyQ]
  have hRQ : R < Q := by dsimp only [R]; linarith only [hyQ]
  have hbandCompact : IsCompact {z : M | r ≤ rho z ∧ rho z ≤ R} :=
    (isCompact_sublevel_cutoffChartRadiusSq b hRQ).inter_left
      (isClosed_le continuous_const hrho.continuous)
  have hrad {z : M} (hz : rho z ≤ R) :
      0 < b z ∧ chartRadiusSq (I := I) a c z < Q := by
    have hmidR : R < (R + Q) / 2 := by linarith only [hRQ]
    have hmidQ : (R + Q) / 2 < Q := by linarith only [hRQ]
    exact pos_and_chartRadiusSq_lt_of_cutoffChartRadiusSq_lt b hmidQ (hz.trans_lt hmidR)
  refine ⟨rho, r, R, hrho, hrhoc, hr, hry.trans hyR, hbandCompact, ?_,
    hry.le, hyR, ?_, ?_⟩
  · intro z hz
    exact hbOmega (subset_tsupport _ (hrad hz.2).1.ne')
  · intro z hz
    apply hr0V
    change rho z < r0
    rw [hz]
    exact hrr0
  · intro g z hz
    have hradz := hrad hz.2
    have hzsource : z ∈ (chartAt H a).source := b.support_subset_source hradz.1.ne'
    have hzcore : dist (extChartAt I a z) (extChartAt I a a) < b.rIn := by
      apply dist_lt_rIn_of_chartRadiusSq_lt b hc_dist
      simpa only [Q, scale, C] using hradz.2
    have hzc : z ≠ c := by
      intro heq
      subst z
      have hrc := hz.1
      rw [hrhoc] at hrc
      exact (not_le_of_gt hr) hrc
    exact cutoffChartRadiusSq_gradient_ne_zero g b hc.1 hzsource hzcore hzc Q

omit [IsManifold I ∞ M] in
private theorem isConnected_sublevel_cutoffChartRadiusSq [I.Boundaryless]
    {a : M} (b : SmoothBumpFunction I a)
    {Q R : Real} (hR : 0 < R) (hRQ : R < Q)
    (hQ : Q ≤ (b.rIn / (2 * (‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1))) ^ 2) :
    IsConnected {x | cutoffChartRadiusSq (I := I) b a Q x < R} := by
  let L := toEuclidean (E := E)
  let C : Real := ‖L.symm.toContinuousLinearMap‖ + 1
  let s : Real := b.rIn / (2 * C)
  let p : EuclideanSpace Real (Fin (Module.finrank Real E)) → E :=
    fun w => extChartAt I a a + L.symm w
  have hC : 0 < C := by
    dsimp [C]
    linarith [norm_nonneg L.symm.toContinuousLinearMap]
  have hs : 0 < s := div_pos b.rIn_pos (by positivity)
  have hRs : Real.sqrt R < s := by
    apply (Real.sqrt_lt hR.le hs.le).mpr
    exact hRQ.trans_le hQ
  have hpdist {w : EuclideanSpace Real (Fin (Module.finrank Real E))}
      (hw : w ∈ Metric.ball 0 (Real.sqrt R)) :
      dist (p w) (extChartAt I a a) < b.rIn := by
    have hwnorm : ‖w‖ < s := by
      have hw0 : ‖w‖ < Real.sqrt R := by simpa using hw
      exact hw0.trans hRs
    have hop := L.symm.toContinuousLinearMap.le_opNorm w
    have hn : ‖L.symm w‖ < C * s := calc
      ‖L.symm w‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖w‖ := hop
      _ < C * s := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        (by dsimp [C]; linarith) hwnorm (norm_nonneg _) hC
    have hCs : C * s = b.rIn / 2 := by
      dsimp [s]
      field_simp
    rw [hCs] at hn
    have heq : dist (p w) (extChartAt I a a) = ‖L.symm w‖ := by
      simp [p, dist_eq_norm]
    rw [heq]
    exact hn.trans (half_lt_self b.rIn_pos)
  have hptarget {w : EuclideanSpace Real (Fin (Module.finrank Real E))}
      (hw : w ∈ Metric.ball 0 (Real.sqrt R)) : p w ∈ (extChartAt I a).target := by
    apply b.ball_subset
    refine ⟨(hpdist hw).trans b.rIn_lt_rOut, ?_⟩
    rw [I.range_eq_univ]
    trivial
  have heq : {x | cutoffChartRadiusSq (I := I) b a Q x < R} =
      ((extChartAt I a).symm ∘ p) '' Metric.ball 0 (Real.sqrt R) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hbx, hqx⟩ := pos_and_chartRadiusSq_lt_of_cutoffChartRadiusSq_lt b hRQ hx
      have hxsource : x ∈ (chartAt H a).source :=
        b.support_subset_source (by simpa [Function.mem_support] using hbx.ne')
      have hdist : dist (extChartAt I a x) (extChartAt I a a) < b.rIn := by
        apply dist_lt_rIn_of_chartRadiusSq_lt b (c := a)
        · simpa using b.rIn_pos
        · simpa only [dist_self, sub_zero] using hqx.trans_le hQ
      have hbone : b x = 1 := b.one_of_dist_le hxsource hdist.le
      have hqR : chartRadiusSq (I := I) a a x < R := by
        simpa [cutoffChartRadiusSq, hbone] using hx
      let w := L (extChartAt I a x - extChartAt I a a)
      refine ⟨w, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        apply (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt hR.le]
        exact hqR
      · have hpw : p w = extChartAt I a x := by simp [p, w]
        change (extChartAt I a).symm (p w) = x
        rw [hpw]
        exact (extChartAt I a).left_inv (by simpa only [extChartAt_source] using hxsource)
    · rintro ⟨w, hw, rfl⟩
      have hy := (extChartAt I a).map_target (hptarget hw)
      have hychart := (extChartAt I a).right_inv (hptarget hw)
      have hbone : b ((extChartAt I a).symm (p w)) = 1 := by
        apply b.one_of_dist_le (by simpa only [extChartAt_source] using hy)
        rw [hychart]
        exact (hpdist hw).le
      change cutoffChartRadiusSq (I := I) b a Q ((extChartAt I a).symm (p w)) < R
      rw [cutoffChartRadiusSq, hbone]
      simp only [one_mul, sub_self, mul_zero, add_zero]
      have hw' : ‖w‖ < Real.sqrt R := by simpa using hw
      have hw2 := (sq_lt_sq₀ (norm_nonneg w) (Real.sqrt_nonneg R)).mpr hw'
      rw [Real.sq_sqrt hR.le] at hw2
      unfold chartRadiusSq
      rw [hychart]
      simpa only [p, L, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply] using hw2
  rw [heq]
  apply ((convex_ball (0 : EuclideanSpace Real (Fin (Module.finrank Real E))))
    (Real.sqrt R)).isConnected (Metric.nonempty_ball.mpr (Real.sqrt_pos.mpr hR)) |>.image
  apply (continuousOn_extChartAt_symm (I := I) a).comp
  · exact (continuous_const.add L.symm.continuous).continuousOn
  · exact fun w hw => hptarget hw

theorem exists_regular_sublevel_subset [I.Boundaryless] [T2Space M]
    (a : M) {V : Set M} (hV : V ∈ nhds a) :
    ∃ (rho : M → Real) (R : Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho ∧ rho a = 0 ∧
      (∀ x : M, 0 ≤ rho x) ∧ (∀ x : M, x ≠ a → 0 < rho x) ∧ 0 < R ∧
      IsConnected {x : M | rho x < R} ∧
      IsCompact {x : M | rho x ≤ R} ∧ {x : M | rho x ≤ R} ⊆ V ∧
      ∀ x : M, 0 < rho x → rho x ≤ R →
        mfderiv I 𝓘(Real, Real) rho x ≠ 0 := by
  obtain ⟨b, -, hbV⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) a).mem_iff.mp hV
  let C : Real := ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1
  have hC : 0 < C := by
    dsimp only [C]
    linarith [norm_nonneg (toEuclidean (E := E)).symm.toContinuousLinearMap]
  let scale : Real := b.rIn / (2 * C)
  have hscale : 0 < scale := div_pos b.rIn_pos (by positivity)
  let Q : Real := scale ^ 2
  have hQ : 0 < Q := sq_pos_of_pos hscale
  let rho : M → Real := cutoffChartRadiusSq (I := I) b a Q
  let R : Real := Q / 2
  have hrho : ContMDiff I 𝓘(Real, Real) ∞ rho := cutoffChartRadiusSq_contMDiff b Q
  have hrhoa : rho a = 0 := by
    simp [rho, cutoffChartRadiusSq, chartRadiusSq]
  have hR : 0 < R := half_pos hQ
  have hRQ : R < Q := half_lt_self hQ
  have hrad {x : M} (hx : rho x ≤ R) :
      0 < b x ∧ chartRadiusSq (I := I) a a x < Q := by
    have hmidR : R < (R + Q) / 2 := by linarith only [hRQ]
    have hmidQ : (R + Q) / 2 < Q := by linarith only [hRQ]
    exact pos_and_chartRadiusSq_lt_of_cutoffChartRadiusSq_lt b hmidQ
      (hx.trans_lt hmidR)
  refine ⟨rho, R, hrho, hrhoa,
    cutoffChartRadiusSq_nonneg b hQ.le,
    fun x hx => cutoffChartRadiusSq_pos_of_ne b (mem_chart_source H a) hQ hx, hR,
    isConnected_sublevel_cutoffChartRadiusSq b hR hRQ (le_refl Q),
    isCompact_sublevel_cutoffChartRadiusSq b hRQ, ?_, ?_⟩
  · intro x hx
    exact hbV (subset_tsupport b (hrad hx).1.ne')
  · intro x hxpos hxR
    have hradx := hrad hxR
    have hxsource : x ∈ (chartAt H a).source := b.support_subset_source hradx.1.ne'
    have hxcore : dist (extChartAt I a x) (extChartAt I a a) < b.rIn := by
      apply dist_lt_rIn_of_chartRadiusSq_lt (c := a) (x := x) b
        (by simpa only [dist_self] using b.rIn_pos)
      simpa only [Q, scale, C, dist_self, sub_zero] using hradx.2
    have hxa : x ≠ a := by
      intro heq
      subst x
      rw [hrhoa] at hxpos
      exact (lt_irrefl 0) hxpos
    exact cutoffChartRadiusSq_mfderiv_ne_zero b
      (mem_chart_source H a) hxsource hxcore hxa Q

end SmoothBumpFunction
end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/SmoothAnnulus.lean ======

-- ====== begin DifferentialGeometry/Geometry/Boundary/DefiningFunction/Basic.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Boundary

theorem frontier_levelSet_annulus_subset
    {X : Type*} [TopologicalSpace X]
    {rho : X → Real} (hrho : Continuous rho) {r R : Real} :
    frontier {x | r ≤ rho x ∧ rho x ≤ R} ⊆
      {x | rho x = r ∨ rho x = R} := by
  intro x hx
  let K : Set X := {y | r ≤ rho y ∧ rho y ≤ R}
  have hKclosed : IsClosed K :=
    (isClosed_le continuous_const hrho).inter
      (isClosed_le hrho continuous_const)
  have hxK : x ∈ K := by
    have hxcl : x ∈ closure K := frontier_subset_closure hx
    rwa [hKclosed.closure_eq] at hxcl
  by_contra hboundary
  change ¬ (rho x = r ∨ rho x = R) at hboundary
  rw [not_or] at hboundary
  have hrx : r < rho x :=
    lt_of_le_of_ne hxK.1 (Ne.symm hboundary.1)
  have hxR : rho x < R :=
    lt_of_le_of_ne hxK.2 hboundary.2
  let U : Set X := {y | r < rho y} ∩ {y | rho y < R}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const hrho).inter
      (isOpen_lt hrho continuous_const)
  have hUK : U ⊆ K := by
    intro y hy
    exact ⟨hy.1.le, hy.2.le⟩
  have hxU : x ∈ U := ⟨hrx, hxR⟩
  have hxint : x ∈ interior K := interior_maximal hUK hUopen hxU
  exact (mem_frontier_iff_notMem_interior hxK).mp hx hxint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

def levelSetOutwardNormal
    (g : SmoothRiemannianMetric I M) (rho : M → Real) (x : M) :
    TangentSpace I x :=
  if 0 < g.inner x (gradientFun (I := I) g rho x)
      (gradientFun (I := I) g rho x) then
    (Real.sqrt (g.inner x (gradientFun (I := I) g rho x)
      (gradientFun (I := I) g rho x)))⁻¹ •
        gradientFun (I := I) g rho x
  else
    0

theorem levelSetOutwardNormal_eq
    (g : SmoothRiemannianMetric I M) (rho : M → Real) (x : M)
    (hgrad : 0 < g.inner x (gradientFun (I := I) g rho x)
      (gradientFun (I := I) g rho x)) :
    levelSetOutwardNormal (I := I) g rho x =
      (Real.sqrt (g.inner x (gradientFun (I := I) g rho x)
        (gradientFun (I := I) g rho x)))⁻¹ •
          gradientFun (I := I) g rho x := by
  unfold levelSetOutwardNormal
  rw [ite_eq_left hgrad]

theorem levelSetOutwardNormal_unit
    (g : SmoothRiemannianMetric I M) (rho : M → Real) (x : M)
    (hgrad : 0 < g.inner x (gradientFun (I := I) g rho x)
      (gradientFun (I := I) g rho x)) :
    g.inner x (levelSetOutwardNormal (I := I) g rho x)
      (levelSetOutwardNormal (I := I) g rho x) = 1 := by
  let q := g.inner x (gradientFun (I := I) g rho x)
    (gradientFun (I := I) g rho x)
  have hq : 0 < q := hgrad
  have hsqrt : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hsqrt_ne : Real.sqrt q ≠ 0 := ne_of_gt hsqrt
  have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  rw [levelSetOutwardNormal_eq (I := I) g rho x hgrad]
  change g.inner x ((Real.sqrt q)⁻¹ • gradientFun (I := I) g rho x)
      ((Real.sqrt q)⁻¹ • gradientFun (I := I) g rho x) = 1
  rw [map_smul, ContinuousLinearMap.map_smul]
  change (Real.sqrt q)⁻¹ * ((Real.sqrt q)⁻¹ * q) = 1
  rw [show (Real.sqrt q)⁻¹ * ((Real.sqrt q)⁻¹ * q) =
    q / (Real.sqrt q * Real.sqrt q) by field_simp]
  rw [hsq]
  exact div_self (ne_of_gt hq)

theorem inner_levelSetOutwardNormal_neg
    (g : SmoothRiemannianMetric I M) (rho f : M → Real) (x : M)
    (hgrad : 0 < g.inner x (gradientFun (I := I) g rho x)
      (gradientFun (I := I) g rho x))
    (hneg : g.inner x (gradientFun (I := I) g f x)
      (gradientFun (I := I) g rho x) < 0) :
    g.inner x (gradientFun (I := I) g f x)
      (levelSetOutwardNormal (I := I) g rho x) < 0 := by
  rw [levelSetOutwardNormal_eq (I := I) g rho x hgrad,
    ContinuousLinearMap.map_smul]
  change (Real.sqrt (g.inner x (gradientFun (I := I) g rho x)
    (gradientFun (I := I) g rho x)))⁻¹ *
      g.inner x (gradientFun (I := I) g f x)
        (gradientFun (I := I) g rho x) < 0
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr hgrad)) hneg

theorem levelSetOutwardNormal_inner
    (g : SmoothRiemannianMetric I M) (f : M → Real) (x : M)
    (v : TangentSpace I x) :
    g.inner x (levelSetOutwardNormal (I := I) g f x) v =
      (Real.sqrt (normGradSqFun (I := I) g f x))⁻¹ * mvfderiv (I := I) f x v := by
  by_cases hpos : 0 < normGradSqFun (I := I) g f x
  · rw [levelSetOutwardNormal_eq (I := I) g f x hpos, map_smul, smul_apply, smul_eq_mul]
    change (Real.sqrt (normGradSqFun (I := I) g f x))⁻¹ *
      g.inner x (gradientFun (I := I) g f x) v = _
    rw [inner_gradientFun]
  · have hzero : normGradSqFun (I := I) g f x = 0 :=
      le_antisymm (le_of_not_gt hpos) (normGradSqFun_nonneg g f x)
    have hnormal : levelSetOutwardNormal (I := I) g f x = 0 := by
      unfold levelSetOutwardNormal
      exact ite_eq_right hpos
    simp only [hnormal, hzero, Real.sqrt_zero, inv_zero, zero_mul, map_zero,
      _root_.zero_apply]

theorem inner_gradientFun_levelSetOutwardNormal
    (g : SmoothRiemannianMetric I M) (f : M → Real) (x : M) :
    g.inner x (gradientFun (I := I) g f x) (levelSetOutwardNormal (I := I) g f x) =
      Real.sqrt (normGradSqFun (I := I) g f x) := by
  rw [g.symm, levelSetOutwardNormal_inner]
  have hgrad : mvfderiv (I := I) f x (gradientFun (I := I) g f x) =
      normGradSqFun (I := I) g f x := by
    rw [← inner_gradientFun]
    rfl
  rw [hgrad]
  by_cases hz : normGradSqFun (I := I) g f x = 0
  · simp only [hz, mul_zero, Real.sqrt_zero]
  · have hpos := lt_of_le_of_ne (normGradSqFun_nonneg g f x) (Ne.symm hz)
    rw [inv_mul_eq_div]
    exact (div_eq_iff (Real.sqrt_pos.mpr hpos).ne').mpr
      (Real.mul_self_sqrt (normGradSqFun_nonneg g f x)).symm

theorem mvfderiv_levelSetOutwardNormal
    (g : SmoothRiemannianMetric I M) (f : M → Real) (x : M) :
    mvfderiv (I := I) f x (levelSetOutwardNormal (I := I) g f x) =
      Real.sqrt (normGradSqFun (I := I) g f x) := by
  rw [← inner_gradientFun, inner_gradientFun_levelSetOutwardNormal]

theorem levelSetOutwardNormal_inner_eq_zero_of_mem_ker
    (g : SmoothRiemannianMetric I M) (f : M → Real) (x : M)
    (v : TangentSpace I x) (hv : v ∈ (mvfderiv (I := I) f x).ker) :
    g.inner x (levelSetOutwardNormal (I := I) g f x) v = 0 := by
  change mvfderiv (I := I) f x v = 0 at hv
  rw [levelSetOutwardNormal_inner, hv, mul_zero]

theorem levelSetOutwardNormal_contMDiffAt
    (g : SmoothRiemannianMetric I M) {f : M → Real} {x : M}
    (hf : ContMDiffAt I 𝓘(Real, Real) ∞ f x)
    (hreg : mfderiv I 𝓘(Real, Real) f x ≠ 0) :
    ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
      (fun y : M => TotalSpace.mk' E y (levelSetOutwardNormal (I := I) g f y)) x := by
  have hgrad := gradientFun_contMDiffAt g hf
  have htotal := ContMDiffAt.clm_bundle_apply₂
    (E₁ := fun y : M => TangentSpace I y)
    (E₂ := fun y : M => TangentSpace I y)
    (E₃ := fun _ : M => Real) (g.contMDiff x) hgrad hgrad
  have hnorm : ContMDiffAt I 𝓘(Real, Real) ∞ (normGradSqFun (I := I) g f) x := by
    rw [Bundle.contMDiffAt_totalSpace] at htotal
    exact htotal.2
  have hpos : 0 < normGradSqFun (I := I) g f x :=
    lt_of_le_of_ne (normGradSqFun_nonneg g f x)
      (Ne.symm (mt normGradSqFun_eq_zero_iff.mp hreg))
  have hsqrt : ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y => Real.sqrt (normGradSqFun (I := I) g f y)) x :=
    (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x hnorm
  have hcoeff := hsqrt.inv₀ (Real.sqrt_pos.mpr hpos).ne'
  have hscaled := hcoeff.smul_section hgrad
  apply hscaled.congr_of_eventuallyEq
  filter_upwards [hnorm.continuousAt.eventually (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hpos))] with y hy
  congr 1
  exact levelSetOutwardNormal_eq (I := I) g f y hy

theorem levelSetOutwardNormal_contMDiffOn
    (g : SmoothRiemannianMetric I M) {f : M → Real} {s : Set M}
    (hf : ContMDiffOn I 𝓘(Real, Real) ∞ f s) (hs : IsOpen s)
    (hreg : ∀ x ∈ s, mfderiv I 𝓘(Real, Real) f x ≠ 0) :
    ContMDiffOn I (I.prod 𝓘(Real, E)) ∞
      (fun y : M => TotalSpace.mk' E y (levelSetOutwardNormal (I := I) g f y)) s := by
  intro x hx
  exact (levelSetOutwardNormal_contMDiffAt g
    (hf.contMDiffAt (hs.mem_nhds hx)) (hreg x hx)).contMDiffWithinAt

end DifferentialGeometry.Geometry.Boundary
end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/DefiningFunction/Basic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Barrier.lean ======
section



set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def strongBarrierPhase
    (rho : M → Real) (kappa tau : Real) (t : Real) (x : M) : Real :=
  rho x + kappa * (t - tau) ^ 2

omit [TopologicalSpace M] [IsManifold I ∞ M] in
private theorem strongBarrierPhase_time_differentiable
    (rho : M → Real) (kappa tau : Real) (x : M) :
    Differentiable Real (fun t => strongBarrierPhase rho kappa tau t x) := by
  unfold strongBarrierPhase
  exact (differentiable_const (rho x)).add
    ((differentiable_const kappa).mul ((differentiable_id.sub_const tau).pow 2))

private def strongBarrier
    (rho : M → Real) (epsilon alpha R kappa tau : Real)
    (t : Real) (x : M) : Real :=
  epsilon * (Real.exp (-alpha * strongBarrierPhase rho kappa tau t x) -
    Real.exp (-alpha * R))

private def strongStaticMetricFamily
    (g : SmoothRiemannianMetric I M) :
    MetricConnectionFamily (I := I) (M := M) Real where
  metric := fun _ => g
  connection := fun _ => LeviCivita (I := I) g
  metricCompatible := by
    intro _
    rw [LeviCivita_eq_leviCivitaConnectionOfMetric (I := I) g]
    exact leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g

@[simp] private theorem strongStaticMetricFamily_metric
    (g : SmoothRiemannianMetric I M) (t : Real) :
    (strongStaticMetricFamily (I := I) g).metric t = g := by
  rfl

private theorem strongBarrier_joint_continuous
    {rho : M → Real} (hrho : Continuous rho)
    (epsilon alpha R kappa tau : Real) :
    Continuous (fun p : Real × M =>
      strongBarrier rho epsilon alpha R kappa tau p.1 p.2) := by
  unfold strongBarrier strongBarrierPhase
  fun_prop

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
private theorem strongBarrier_slice_contMDiff
    {rho : M → Real} (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (epsilon alpha R kappa tau t : Real) :
    ContMDiff I 𝓘(Real, Real) ∞
      (strongBarrier rho epsilon alpha R kappa tau t) := by
  have harg : ContMDiff I 𝓘(Real, Real) ∞
      (fun x => -alpha * (rho x + kappa * (t - tau) ^ 2)) :=
    contMDiff_const.mul (hrho.add contMDiff_const)
  exact contMDiff_const.mul
    ((Real.contDiff_exp.contMDiff.comp harg).sub contMDiff_const)

omit [TopologicalSpace M] [IsManifold I ∞ M] in
private theorem strongBarrier_time_differentiable
    (rho : M → Real) (epsilon alpha R kappa tau : Real) (x : M) :
    Differentiable Real
      (fun t => strongBarrier rho epsilon alpha R kappa tau t x) := by
  unfold strongBarrier strongBarrierPhase
  fun_prop

omit [TopologicalSpace M] [IsManifold I ∞ M] in
private theorem strongBarrierPhase_time_derivWithin
    (rho : M → Real) {T kappa tau t : Real}
    (hT : 0 < T) (ht : t ∈ Set.Icc 0 T) (x : M) :
    derivWithin (fun s => strongBarrierPhase rho kappa tau s x)
        (Set.Icc 0 T) t = 2 * kappa * (t - tau) := by
  have hderiv : HasDerivAt
      (fun s => strongBarrierPhase rho kappa tau s x)
      (2 * kappa * (t - tau)) t := by
    unfold strongBarrierPhase
    have h := (hasDerivAt_const t (rho x)).add
      (((hasDerivAt_id t).sub_const tau).pow 2 |>.const_mul kappa)
    exact (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by
        simp only [id_eq]
        ring)
  exact hderiv.hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht)

private theorem strongBarrierPhase_gradient
    (g : SmoothRiemannianMetric I M) {rho : M → Real}
    {x : M}
    (hrho : MDifferentiableAt I 𝓘(Real, Real) rho x)
    (kappa tau t : Real) :
    gradientFun (I := I) g (strongBarrierPhase rho kappa tau t) x =
      gradientFun (I := I) g rho x := by
  rw [show strongBarrierPhase rho kappa tau t =
      fun y => rho y + kappa * (t - tau) ^ 2 from rfl]
  rw [gradientFun_add (I := I) g hrho mdifferentiableAt_const]
  rw [gradientFun_const, add_zero]

private theorem strongBarrierPhase_parabolicOperator
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    {rho : M → Real} (hrho : ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) rho x)
    {kappa tau t : Real} (ht : t ∈ Set.Icc 0 T) (x : M) :
    parabolicOperatorWithDrift (I := I) G T X
        (strongBarrierPhase rho kappa tau) t x =
      2 * kappa * (t - tau) -
        heatOperatorWithDrift (I := I) G t (X t) rho x := by
  unfold parabolicOperatorWithDrift
  rw [strongBarrierPhase_time_derivWithin rho hT ht x]
  have hheat : heatOperatorWithDrift (I := I) G t (X t)
      (strongBarrierPhase rho kappa tau t) x =
      heatOperatorWithDrift (I := I) G t (X t) rho x := by
    have hsub := heatOperatorWithDrift_sub_const (I := I)
      G t (X t) (-(kappa * (t - tau) ^ 2)) hrho x
    have heq : strongBarrierPhase rho kappa tau t =
        fun y => rho y - (-(kappa * (t - tau) ^ 2)) := by
      funext y
      unfold strongBarrierPhase
      ring
    rw [heq]
    exact hsub
  rw [hheat]

private def expNegMulStrong (alpha : Real) : Real → Real :=
  Real.exp ∘ ((-alpha) * ·)

private theorem expNegMulStrong_hasDerivAt (alpha s : Real) :
    HasDerivAt (expNegMulStrong alpha)
      (-alpha * Real.exp (-alpha * s)) s := by
  have hlinear : HasDerivAt (fun y : Real => -alpha * y) (-alpha) s := by
    have h := (hasDerivAt_id s).const_mul (-alpha)
    exact (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (mul_one _)
  have hraw := (Real.hasDerivAt_exp (-alpha * s)).scomp s hlinear
  have hev : expNegMulStrong alpha =ᶠ[nhds s]
      Real.exp ∘ HMul.hMul (-alpha) :=
    Filter.Eventually.of_forall fun y => by simp [expNegMulStrong]
  have h : HasDerivAt (expNegMulStrong alpha)
      ((-alpha) • Real.exp (-alpha * s)) s :=
    hraw.congr_of_eventuallyEq hev
  exact h.congr_deriv (by simp [mul_comm])

private theorem expNegMulStrong_deriv (alpha s : Real) :
    deriv (expNegMulStrong alpha) s = -alpha * Real.exp (-alpha * s) :=
  (expNegMulStrong_hasDerivAt alpha s).deriv

private theorem expNegMulStrong_secondDeriv (alpha s : Real) :
    deriv (deriv (expNegMulStrong alpha)) s =
      alpha ^ 2 * Real.exp (-alpha * s) := by
  have hderiv : deriv (expNegMulStrong alpha) =
      fun z => -alpha * Real.exp (-alpha * z) := by
    funext z
    exact expNegMulStrong_deriv alpha z
  have harg := (hasDerivAt_id s).const_mul (-alpha)
  have hexp := (Real.hasDerivAt_exp (-alpha * s)).comp s harg
  have hs := hexp.const_mul (-alpha)
  rw [hderiv]
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hs.deriv

private theorem exp_strongBarrierPhase_parabolicOperator
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (alpha : Real) {kappa tau t : Real}
    (ht : t ∈ Set.Icc 0 T) (x : M) :
    parabolicOperatorWithDrift (I := I) G T X
        (fun s y => Real.exp
          (-alpha * strongBarrierPhase rho kappa tau s y)) t x =
      Real.exp (-alpha * strongBarrierPhase rho kappa tau t x) *
        (-alpha * (2 * kappa * (t - tau) -
          heatOperatorWithDrift (I := I) G t (X t) rho x) -
          alpha ^ 2 * (G.metric t).inner x
            (gradientFun (I := I) (G.metric t) rho x)
            (gradientFun (I := I) (G.metric t) rho x)) := by
  let phi := expNegMulStrong alpha
  have hphi : Differentiable Real phi := by
    intro s
    exact (expNegMulStrong_hasDerivAt alpha s).differentiableAt
  have hphi' : DifferentiableAt Real (deriv phi)
      (strongBarrierPhase rho kappa tau t x) := by
    have hd : deriv phi = fun s => -alpha * Real.exp (-alpha * s) := by
      funext s
      exact expNegMulStrong_deriv alpha s
    rw [hd]
    exact (((Real.hasDerivAt_exp (-alpha * _)).comp _
      ((hasDerivAt_id _).const_mul (-alpha))).const_mul (-alpha)).differentiableAt
  have htime : DifferentiableWithinAt Real
      (fun s => strongBarrierPhase rho kappa tau s x)
      (Set.Icc 0 T) t := by
    exact (strongBarrierPhase_time_differentiable rho kappa tau x t).differentiableWithinAt
  have hphase_grad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t)
        (strongBarrierPhase rho kappa tau t) y) x := by
    exact gradientFun_mdiffAt (I := I) (G.metric t)
      (hrho.add contMDiff_const) x
  have hchain := parabolic_comp (I := I) G T X
    (strongBarrierPhase rho kappa tau) t x hphi hphi' htime
    (fun y => (hrho.add contMDiff_const).mdifferentiable (by simp) y)
    hphase_grad
  rw [strongBarrierPhase_parabolicOperator (I := I) G T hT X
    (fun y => hrho.mdifferentiable (by simp) y) ht x] at hchain
  rw [expNegMulStrong_deriv, expNegMulStrong_secondDeriv] at hchain
  unfold gradientAt at hchain
  rw [strongBarrierPhase_gradient (I := I) (G.metric t)
    (hrho.mdifferentiable (by simp) x) kappa tau t] at hchain
  have hchain' :
      parabolicOperatorWithDrift (I := I) G T X
          (fun s y => Real.exp
            (-alpha * strongBarrierPhase rho kappa tau s y)) t x =
        -alpha * Real.exp (-alpha * strongBarrierPhase rho kappa tau t x) *
            (2 * kappa * (t - tau) -
              heatOperatorWithDrift (I := I) G t (X t) rho x) -
          alpha ^ 2 * Real.exp
              (-alpha * strongBarrierPhase rho kappa tau t x) *
            (G.metric t).inner x
              (gradientFun (I := I) (G.metric t) rho x)
              (gradientFun (I := I) (G.metric t) rho x) := by
    simpa [phi, expNegMulStrong, gradientAt_eq] using hchain
  rw [hchain']
  ring

private theorem strongBarrier_parabolicOperator
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (epsilon alpha R : Real) {kappa tau t : Real}
    (ht : t ∈ Set.Icc 0 T) (x : M) :
    parabolicOperatorWithDrift (I := I) G T X
        (strongBarrier rho epsilon alpha R kappa tau) t x =
      epsilon * Real.exp
          (-alpha * strongBarrierPhase rho kappa tau t x) *
        (-alpha * (2 * kappa * (t - tau) -
          heatOperatorWithDrift (I := I) G t (X t) rho x) -
          alpha ^ 2 * (G.metric t).inner x
            (gradientFun (I := I) (G.metric t) rho x)
            (gradientFun (I := I) (G.metric t) rho x)) := by
  let e : Real → M → Real := fun s y => Real.exp
    (-alpha * strongBarrierPhase rho kappa tau s y)
  let q : Real → M → Real := fun s y => e s y - Real.exp (-alpha * R)
  have he_smooth : ContMDiff I 𝓘(Real, Real) ∞ (e t) := by
    exact Real.contDiff_exp.contMDiff.comp
      (contMDiff_const.mul (hrho.add contMDiff_const))
  have he_space : ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real) (e t) y := by
    intro y
    exact he_smooth.mdifferentiable (by simp) y
  have he_time : DifferentiableWithinAt Real (fun s => e s x)
      (Set.Icc 0 T) t := by
    change DifferentiableWithinAt Real
      (fun s => Real.exp (-alpha * strongBarrierPhase rho kappa tau s x))
      (Set.Icc 0 T) t
    exact (Real.differentiable_exp.comp
      ((differentiable_const (-alpha)).mul
        (strongBarrierPhase_time_differentiable rho kappa tau x))
      t).differentiableWithinAt
  have hc_time : DifferentiableWithinAt Real
      (fun _ : Real => Real.exp (-alpha * R)) (Set.Icc 0 T) t :=
    differentiableWithinAt_const _
  have hsub := parabolic_sub_time_curve_identity (I := I)
    G T X e (fun _ => Real.exp (-alpha * R)) t
    he_space x he_time hc_time
  have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t :=
    (uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht
  have hc_deriv : derivWithin (fun _ : Real => Real.exp (-alpha * R))
      (Set.Icc 0 T) t = 0 :=
    (hasDerivWithinAt_const (x := t) (s := Set.Icc 0 T)
      (c := Real.exp (-alpha * R))).derivWithin huniq
  rw [hc_deriv, sub_zero] at hsub
  have hq_time : DifferentiableWithinAt Real (fun s => q s x)
      (Set.Icc 0 T) t := he_time.sub hc_time
  have hq_smooth : ContMDiff I 𝓘(Real, Real) ∞ (q t) :=
    he_smooth.sub contMDiff_const
  have hq_space : ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real) (q t) y := by
    intro y
    exact hq_smooth.mdifferentiable (by simp) y
  have hq_grad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) (q t) y) x :=
    gradientFun_mdiffAt (I := I) (G.metric t) hq_smooth x
  have hscale := parabolic_smul (I := I) G T X epsilon q t x
    hq_time hq_space hq_grad
  have hexp := exp_strongBarrierPhase_parabolicOperator (I := I)
    G T hT X hrho alpha (kappa := kappa) (tau := tau) ht x
  change parabolicOperatorWithDrift (I := I) G T X q t x =
    parabolicOperatorWithDrift (I := I) G T X e t x at hsub
  change parabolicOperatorWithDrift (I := I) G T X
      (strongBarrier rho epsilon alpha R kappa tau) t x =
    epsilon * parabolicOperatorWithDrift (I := I) G T X q t x at hscale
  rw [hsub, hexp] at hscale
  calc
    parabolicOperatorWithDrift (I := I) G T X
        (strongBarrier rho epsilon alpha R kappa tau) t x =
      epsilon * (Real.exp
          (-alpha * strongBarrierPhase rho kappa tau t x) *
        (-alpha * (2 * kappa * (t - tau) -
          heatOperatorWithDrift (I := I) G t (X t) rho x) -
          alpha ^ 2 * (G.metric t).inner x
            (gradientFun (I := I) (G.metric t) rho x)
            (gradientFun (I := I) (G.metric t) rho x))) := hscale
    _ = _ := by ring

theorem exists_annular_parabolic_subsolution
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T s t : Real} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (X : Real → (x : M) → TangentSpace I x)
    (rho : M → Real) (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    {r R : Real} (hrR : r < R)
    (hK : IsCompact {x : M | r ≤ rho x ∧ rho x ≤ R})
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
    {c delta eta : Real} (hdelta : 0 < delta) (heta : 0 < eta) :
    ∃ f : Real → M → Real,
      ContMDiff (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => f p.1 p.2) ∧
      (∀ x ∈ {x : M | r ≤ rho x ∧ rho x ≤ R}, f s x ≤ 0) ∧
      (∀ q ∈ Icc s t, ∀ x ∈ {x : M | r ≤ rho x ∧ rho x ≤ R}, f q x < eta) ∧
      (∀ q ∈ Icc s t, ∀ x ∈ {x : M | r ≤ rho x ∧ rho x ≤ R},
        rho x = R → f q x ≤ 0) ∧
      (∀ q ∈ Icc s t, q ≤ t - delta →
        ∀ x ∈ {x : M | r ≤ rho x ∧ rho x ≤ R}, f q x ≤ 0) ∧
      (∀ x ∈ {x : M | r ≤ rho x ∧ rho x ≤ R}, rho x < R → 0 < f t x) ∧
      (∀ q ∈ Icc s t, ∀ x ∈ {x : M | r ≤ rho x ∧ rho x ≤ R},
        parabolicOperatorWithDrift (I := I) G T X f q x ≤ -c * f q x) := by
  let K : Set M := {x : M | r ≤ rho x ∧ rho x ≤ R}
  let S : Set (Real × M) := Icc s t ×ˢ K
  let gradSq : Real × M → Real := fun p =>
    (G.metric p.1).inner p.2
      (gradientFun (I := I) (G.metric p.1) rho p.2)
      (gradientFun (I := I) (G.metric p.1) rho p.2)
  let heatAbs : Real × M → Real := fun p =>
    |heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2|
  have hS : IsCompact S := isCompact_Icc.prod hK
  obtain ⟨m, B, hm, hB, hgrad_lower, hheat_upper⟩ :
      ∃ m B : Real, 0 < m ∧ 0 ≤ B ∧
        (∀ p ∈ S, m ≤ gradSq p) ∧
        (∀ p ∈ S, heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2 ≤ B) := by
    by_cases hSne : S.Nonempty
    · obtain ⟨pm, hpm, hmin⟩ := hS.exists_isMinOn hSne hgrad
      obtain ⟨pB, hpB, hmax⟩ := hS.exists_isMaxOn hSne hheat.abs
      refine ⟨gradSq pm, heatAbs pB, ?_, abs_nonneg _, hmin, ?_⟩
      · exact (G.metric pm.1).pos pm.2 _ (hgrad_ne pm.1 hpm.1 pm.2 hpm.2)
      · intro p hp
        exact (le_abs_self _).trans (hmax hp)
    · refine ⟨1, 0, by norm_num, le_rfl, ?_, ?_⟩
      · intro p hp
        exact (hSne ⟨p, hp⟩).elim
      · intro p hp
        exact (hSne ⟨p, hp⟩).elim
  let gap : Real := t - s
  have hgap : 0 < gap := sub_pos.mpr hst
  have hwidth : 0 < R - r := sub_pos.mpr hrR
  let kappa : Real := max ((R - r) / gap ^ 2) ((R - r) / delta ^ 2) + 1
  have hkappa : 0 < kappa := by
    dsimp only [kappa]
    linarith [le_max_left ((R - r) / gap ^ 2) ((R - r) / delta ^ 2),
      div_pos hwidth (sq_pos_of_pos hgap)]
  have hinit : R - r ≤ kappa * gap ^ 2 := by
    apply le_of_lt ((div_lt_iff₀ (sq_pos_of_pos hgap)).mp ?_)
    dsimp only [kappa]
    linarith [le_max_left ((R - r) / gap ^ 2) ((R - r) / delta ^ 2)]
  have htime : R - r ≤ kappa * delta ^ 2 := by
    apply le_of_lt ((div_lt_iff₀ (sq_pos_of_pos hdelta)).mp ?_)
    dsimp only [kappa]
    linarith [le_max_right ((R - r) / gap ^ 2) ((R - r) / delta ^ 2)]
  let alpha : Real := (2 * kappa * gap + B) / m + 1
  have halpha : 0 < alpha := by
    dsimp only [alpha]
    have : 0 ≤ (2 * kappa * gap + B) / m := by positivity
    linarith
  have hdom : 2 * kappa * gap + B ≤ alpha * m := by
    apply le_of_lt ((div_lt_iff₀ hm).mp ?_)
    dsimp only [alpha]
    linarith
  let epsilon : Real := Real.exp (min (c * s) (c * t) + alpha * r) * (eta / 2)
  have hepsilon : 0 < epsilon := mul_pos (Real.exp_pos _) (half_pos heta)
  let v : Real → M → Real := strongBarrier rho epsilon alpha R kappa t
  let f : Real → M → Real := fun q x => Real.exp (-c * q) * v q x
  have hvSmooth : ContMDiff (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M => v p.1 p.2) := by
    have hphase : ContMDiff (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => rho p.2 + kappa * (p.1 - t) ^ 2) :=
      (hrho.comp contMDiff_snd).add
        (contMDiff_const.mul ((contMDiff_fst.sub contMDiff_const).pow 2))
    exact contMDiff_const.mul
      ((Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hphase)).sub contMDiff_const)
  have hfSmooth : ContMDiff (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M => f p.1 p.2) := by
    exact (Real.contDiff_exp.contMDiff.comp
      (contMDiff_const.mul contMDiff_fst)).mul hvSmooth
  have hcoeffPos (q : Real) : 0 < Real.exp (-c * q) * epsilon :=
    mul_pos (Real.exp_pos _) hepsilon
  have hcoeffLe {q : Real} (hq : q ∈ Icc s t) :
      Real.exp (-c * q) * epsilon * Real.exp (-alpha * r) ≤ eta / 2 := by
    have hmin : min (c * s) (c * t) ≤ c * q := by
      rcases le_total 0 c with hc | hc
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hq.1 hc)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hq.2 hc)
    have harg : -c * q + min (c * s) (c * t) ≤ 0 := by linarith only [hmin]
    have hexp : Real.exp (-c * q + min (c * s) (c * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr harg
    have hexpEq : Real.exp (-c * q) * Real.exp (min (c * s) (c * t) + alpha * r) *
        Real.exp (-alpha * r) = Real.exp (-c * q + min (c * s) (c * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    dsimp only [epsilon]
    calc
      _ = (Real.exp (-c * q) * Real.exp (min (c * s) (c * t) + alpha * r) *
          Real.exp (-alpha * r)) * (eta / 2) := by ring
      _ = Real.exp (-c * q + min (c * s) (c * t)) * (eta / 2) := by rw [hexpEq]
      _ ≤ eta / 2 := mul_le_of_le_one_left (half_pos heta).le hexp
  have hfExpr (q : Real) (x : M) :
      f q x = (Real.exp (-c * q) * epsilon) *
        (Real.exp (-alpha * (rho x + kappa * (q - t) ^ 2)) - Real.exp (-alpha * R)) := by
    dsimp only [f, v, strongBarrier, strongBarrierPhase]
    ring
  have hfNonpos {q : Real} {x : M} (hphase : R ≤ rho x + kappa * (q - t) ^ 2) :
      f q x ≤ 0 := by
    rw [hfExpr]
    apply mul_nonpos_of_nonneg_of_nonpos (hcoeffPos q).le
    apply sub_nonpos.mpr (Real.exp_le_exp.mpr ?_)
    nlinarith
  refine ⟨f, hfSmooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply hfNonpos
    have heq : (s - t) ^ 2 = gap ^ 2 := by dsimp [gap]; ring
    rw [heq]
    linarith [hx.1]
  · intro q hq x hx
    have hphaseLower : r ≤ rho x + kappa * (q - t) ^ 2 :=
      hx.1.trans (le_add_of_nonneg_right (mul_nonneg hkappa.le (sq_nonneg _)))
    have hExpLe : Real.exp (-alpha * (rho x + kappa * (q - t) ^ 2)) ≤
        Real.exp (-alpha * r) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hphaseLower (neg_nonpos.mpr halpha.le))
    have hdiff : Real.exp (-alpha * (rho x + kappa * (q - t) ^ 2)) -
        Real.exp (-alpha * R) < Real.exp (-alpha * r) := by
      linarith only [hExpLe, Real.exp_pos (-alpha * R)]
    rw [hfExpr]
    calc
      _ < Real.exp (-c * q) * epsilon * Real.exp (-alpha * r) :=
        mul_lt_mul_of_pos_left hdiff (hcoeffPos q)
      _ ≤ eta / 2 := hcoeffLe hq
      _ < eta := half_lt_self heta
  · intro q hq x hx hxR
    apply hfNonpos
    rw [hxR]
    exact le_add_of_nonneg_right (mul_nonneg hkappa.le (sq_nonneg _))
  · intro q hq hqEarly x hx
    apply hfNonpos
    have hsq : delta ^ 2 ≤ (q - t) ^ 2 := by
      nlinarith [sq_nonneg (q - t + delta)]
    have hmul := mul_le_mul_of_nonneg_left hsq hkappa.le
    linarith [hx.1]
  · intro x hx hxR
    rw [hfExpr, sub_self, zero_pow (by norm_num : (2 : Nat) ≠ 0), mul_zero, add_zero]
    apply mul_pos (hcoeffPos t) (sub_pos.mpr (Real.exp_lt_exp.mpr ?_))
    nlinarith
  · intro q hq x hx
    have hxK : x ∈ K := hx
    have hT : 0 < T := (hs.trans_lt hst).trans_le ht
    have hqT : q ∈ Icc (0 : Real) T := ⟨hs.trans hq.1, hq.2.trans ht⟩
    have hformula := strongBarrier_parabolicOperator (I := I) G T hT X hrho
      epsilon alpha R (kappa := kappa) (tau := t) hqT x
    have hheatBound := hheat_upper (q, x) ⟨hq, hxK⟩
    have hgradBound := hgrad_lower (q, x) ⟨hq, hxK⟩
    have hlin : -(2 * kappa * (q - t) -
        heatOperatorWithDrift (I := I) G q (X q) rho x) ≤ 2 * kappa * gap + B := by
      have hqmul := mul_le_mul_of_nonneg_left hq.1 (by positivity : 0 ≤ 2 * kappa)
      dsimp only [Prod.fst, Prod.snd] at hheatBound
      dsimp only [gap]
      linarith only [hqmul, hheatBound]
    have hgradScale := mul_le_mul_of_nonneg_left hgradBound halpha.le
    have hlinGrad : -(2 * kappa * (q - t) -
        heatOperatorWithDrift (I := I) G q (X q) rho x) ≤ alpha * gradSq (q, x) :=
      hlin.trans (hdom.trans hgradScale)
    have hbracket : -alpha * (2 * kappa * (q - t) -
        heatOperatorWithDrift (I := I) G q (X q) rho x) - alpha ^ 2 * gradSq (q, x) ≤ 0 := by
      nlinarith only [mul_le_mul_of_nonneg_left hlinGrad halpha.le]
    have hvP : parabolicOperatorWithDrift (I := I) G T X v q x ≤ 0 := by
      change parabolicOperatorWithDrift (I := I) G T X
        (strongBarrier rho epsilon alpha R kappa t) q x ≤ 0
      rw [hformula]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hepsilon.le (Real.exp_pos _).le) hbracket
    have hvSlice : ContMDiff I 𝓘(Real, Real) ∞ (v q) :=
      hvSmooth.comp (f := fun x : M => (q, x)) (contMDiff_const.prodMk contMDiff_id)
    have hvTime : DifferentiableWithinAt Real (fun a => v a x) (Icc 0 T) q := by
      have htime : ContDiff Real ∞ (fun a => v a x) :=
        contMDiff_iff_contDiff.mp (hvSmooth.comp (f := fun a : Real => (a, x)) (contMDiff_id.prodMk contMDiff_const))
      exact (htime.differentiable (by norm_num) q).differentiableWithinAt
    have hscale : DifferentiableWithinAt Real (fun a : Real => Real.exp (-c * a))
        (Icc 0 T) q := by fun_prop
    have hid := parabolic_exp_rescale_identity (I := I) G T c X v q
      ((uniqueDiffOn_Icc hT).uniqueDiffWithinAt hqT)
      (hvSlice.mdifferentiable (by simp)) x
      (gradientFun_mdiffAt (I := I) (G.metric q) hvSlice x) hvTime hscale
    change parabolicOperatorWithDrift (I := I) G T X f q x = _ at hid
    rw [hid]
    dsimp only [f]
    have hscaled := mul_le_mul_of_nonneg_left hvP (Real.exp_pos (-c * q)).le
    nlinarith only [hscaled]

private theorem strong_derivWithin_nonpos_at_Icc_min_of_pos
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

omit [TopologicalSpace M] in
private theorem strong_derivWithin_add_eps_mul_time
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

theorem strict_barrier_on_compact_set_of_isInteriorPoint
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (hT : 0 ≤ T)
    (X : Real → (x : M) → TangentSpace I x)
    {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKinterior : interior K ⊆ I.interior M)
    (w : Real → M → Real)
    (hw_cont : ContinuousOn (fun p : Real × M => w p.1 p.2)
      (Set.Icc 0 T ×ˢ K))
    (hw0 : ∀ x ∈ K, 0 ≤ w 0 x)
    (hw_boundary : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier K, 0 ≤ w t x)
    (hw_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      DifferentiableWithinAt Real (fun s => w s x) (Set.Icc 0 T) t)
    (hw_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDifferentiableAt I 𝓘(Real, Real) (w t) x)
    (hw_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (w t) y) x)
    (hnegative : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      w t x < 0 →
        0 ≤ parabolicOperatorWithDrift (I := I) G T X w t x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K, 0 ≤ w t x := by
  have hbarrier : ∀ epsilon : Real, 0 < epsilon →
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K, 0 ≤ w t x + epsilon * t := by
    intro epsilon hepsilon
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨tb, htb, xb, hxbK, hbneg⟩
    let Phi : Real × M → Real := fun p => w p.1 p.2 + epsilon * p.1
    have hPhi_cont : ContinuousOn Phi (Set.Icc 0 T ×ˢ K) := by
      exact hw_cont.add (continuous_const.mul continuous_fst).continuousOn
    have hslab_compact : IsCompact (Set.Icc 0 T ×ˢ K) :=
      isCompact_Icc.prod hK
    have hslab_nonempty : (Set.Icc 0 T ×ˢ K).Nonempty := by
      rcases hKne with ⟨x, hx⟩
      exact ⟨(0, x), ⟨⟨le_rfl, hT⟩, hx⟩⟩
    obtain ⟨p0, hp0, hp0min⟩ :=
      hslab_compact.exists_isMinOn hslab_nonempty hPhi_cont
    rcases p0 with ⟨t0, x0⟩
    have ht0 : t0 ∈ Set.Icc 0 T := hp0.1
    have hx0K : x0 ∈ K := hp0.2
    have hPhi_bad : Phi (t0, x0) ≤ Phi (tb, xb) :=
      hp0min ⟨htb, hxbK⟩
    have hPhi_neg : Phi (t0, x0) < 0 := lt_of_le_of_lt hPhi_bad hbneg
    have ht0_ne : t0 ≠ 0 := by
      intro ht0zero
      have hnonneg : 0 ≤ Phi (t0, x0) := by
        simp [Phi, ht0zero, hw0 x0 hx0K]
      exact not_lt_of_ge hnonneg hPhi_neg
    have ht0pos : 0 < t0 := lt_of_le_of_ne ht0.1 (Ne.symm ht0_ne)
    have hTpos : 0 < T := lt_of_lt_of_le ht0pos ht0.2
    have hx0_not_boundary : x0 ∉ frontier K := by
      intro hxfrontier
      have hw_nonneg := hw_boundary t0 ht0 x0 hxfrontier
      have heps_nonneg : 0 ≤ epsilon * t0 :=
        mul_nonneg hepsilon.le ht0.1
      dsimp [Phi] at hPhi_neg
      linarith
    have hx0int : x0 ∈ interior K :=
      (mem_interior_iff_notMem_frontier hx0K).mpr hx0_not_boundary
    have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t0 :=
      (uniqueDiffOn_Icc hTpos).uniqueDiffWithinAt ht0
    have htime_min : IsMinOn (fun s => w s x0 + epsilon * s)
        (Set.Icc 0 T) t0 := by
      intro s hs
      exact hp0min (show (s, x0) ∈ Set.Icc 0 T ×ˢ K from ⟨hs, hx0K⟩)
    have htime_diff : DifferentiableWithinAt Real
        (fun s => w s x0 + epsilon * s) (Set.Icc 0 T) t0 :=
      (hw_time t0 ht0 ht0pos x0 hx0int).add
        ((differentiableWithinAt_fun_id (s := Set.Icc 0 T) (x := t0)).const_mul epsilon)
    have hderiv_nonpos : derivWithin
        (fun s => w s x0 + epsilon * s) (Set.Icc 0 T) t0 ≤ 0 :=
      strong_derivWithin_nonpos_at_Icc_min_of_pos
        htime_min.isLocalMinOn ht0 ht0pos htime_diff
    have hderiv_eq : derivWithin
        (fun s => w s x0 + epsilon * s) (Set.Icc 0 T) t0 =
        derivWithin (fun s => w s x0) (Set.Icc 0 T) t0 + epsilon :=
      strong_derivWithin_add_eps_mul_time (M := M) huniq
        (hw_time t0 ht0 ht0pos x0 hx0int)
    have hw_deriv_le : derivWithin (fun s => w s x0)
        (Set.Icc 0 T) t0 ≤ -epsilon := by
      linarith
    have hwneg : w t0 x0 < 0 := by
      have heps_nonneg : 0 ≤ epsilon * t0 :=
        mul_nonneg hepsilon.le ht0.1
      dsimp [Phi] at hPhi_neg
      linarith
    have hspatial_min : IsLocalMin (w t0) x0 := by
      unfold IsLocalMin IsMinFilter
      have hKnhds : K ∈ nhds x0 :=
        mem_of_superset (isOpen_interior.mem_nhds hx0int) interior_subset
      filter_upwards [hKnhds] with y hy
      have hymin := hp0min (show (t0, y) ∈ Set.Icc 0 T ×ˢ K from ⟨ht0, hy⟩)
      dsimp [Phi] at hymin
      linarith
    have hheat_nonneg : 0 ≤
        heatOperatorWithDrift (I := I) G t0 (X t0) (w t0) x0 :=
      heatOperatorWithDrift_at_spatial_min_nonneg_of_isInteriorPoint
        (I := I) G t0 (X t0) hspatial_min (hKinterior hx0int)
        (hw_mdiff t0 ht0 ht0pos x0 hx0int)
        (by
          filter_upwards [isOpen_interior.mem_nhds hx0int] with y hy
          exact hw_mdiff t0 ht0 ht0pos y hy)
        (hw_grad t0 ht0 ht0pos x0 hx0int)
    have hPneg : parabolicOperatorWithDrift (I := I) G T X w t0 x0 < 0 := by
      unfold parabolicOperatorWithDrift
      linarith
    exact not_lt_of_ge
      (hnegative t0 ht0 ht0pos x0 hx0int hwneg) hPneg
  intro t ht x hxK
  by_contra hnot
  have hwneg : w t x < 0 := lt_of_not_ge hnot
  by_cases htzero : t = 0
  · exact not_lt_of_ge (by simpa [htzero] using hw0 x hxK) hwneg
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htzero)
    let epsilon : Real := -(w t x) / (2 * t)
    have hepsilon : 0 < epsilon :=
      div_pos (neg_pos.mpr hwneg) (mul_pos two_pos htpos)
    have hnonneg := hbarrier epsilon hepsilon t ht x hxK
    have hepsilon_mul : epsilon * t = -(w t x) / 2 := by
      dsimp [epsilon]
      field_simp [htzero]
    rw [hepsilon_mul] at hnonneg
    linarith

theorem strict_barrier_on_compact_manifold_interior_region
    [CompactSpace M]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real)
    (X : Real → (x : M) → TangentSpace I x)
    (w : Real → M → Real)
    (U : Set M)
    (hUopen : IsOpen U)
    (hUint : U ⊆ I.interior M)
    (hw_cont : ContinuousOn (fun p : Real × M => w p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hw0 : ∀ x : M, 0 ≤ w 0 x)
    (hw_outside : ∀ t ∈ Set.Icc 0 T, ∀ x : M, x ∉ U → 0 ≤ w t x)
    (hw_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      DifferentiableWithinAt Real (fun s => w s x) (Set.Icc 0 T) t)
    (hw_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      MDifferentiableAt I 𝓘(Real, Real) (w t) x)
    (hw_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (w t) y) x)
    (hnegative : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      w t x < 0 →
        0 ≤ parabolicOperatorWithDrift (I := I) G T X w t x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ w t x := by
  have hbarrier : ∀ epsilon : Real, 0 < epsilon →
      ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ w t x + epsilon * t := by
    intro epsilon hepsilon
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨tb, htb, xb, hbneg⟩
    let Phi : Real × M → Real := fun p => w p.1 p.2 + epsilon * p.1
    have hPhi_cont : ContinuousOn Phi (Set.Icc 0 T ×ˢ Set.univ) :=
      hw_cont.add (continuous_const.mul continuous_fst).continuousOn
    have hslab_compact : IsCompact (Set.Icc 0 T ×ˢ (Set.univ : Set M)) :=
      isCompact_Icc.prod isCompact_univ
    have hslab_nonempty : (Set.Icc 0 T ×ˢ (Set.univ : Set M)).Nonempty :=
      ⟨(tb, xb), htb, Set.mem_univ xb⟩
    obtain ⟨p0, hp0, hp0min⟩ :=
      hslab_compact.exists_isMinOn hslab_nonempty hPhi_cont
    rcases p0 with ⟨t0, x0⟩
    have ht0 : t0 ∈ Set.Icc 0 T := hp0.1
    have hPhi_bad : Phi (t0, x0) ≤ Phi (tb, xb) :=
      hp0min ⟨htb, Set.mem_univ xb⟩
    have hPhi_neg : Phi (t0, x0) < 0 := lt_of_le_of_lt hPhi_bad hbneg
    have ht0_ne : t0 ≠ 0 := by
      intro ht0zero
      have hnonneg : 0 ≤ Phi (t0, x0) := by
        simp [Phi, ht0zero, hw0 x0]
      exact not_lt_of_ge hnonneg hPhi_neg
    have ht0pos : 0 < t0 := lt_of_le_of_ne ht0.1 (Ne.symm ht0_ne)
    have hTpos : 0 < T := lt_of_lt_of_le ht0pos ht0.2
    have hx0U : x0 ∈ U := by
      by_contra hx0
      have hw_nonneg := hw_outside t0 ht0 x0 hx0
      have heps_nonneg : 0 ≤ epsilon * t0 :=
        mul_nonneg hepsilon.le ht0.1
      dsimp [Phi] at hPhi_neg
      linarith
    have hx0int : x0 ∈ I.interior M := hUint hx0U
    have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t0 :=
      (uniqueDiffOn_Icc hTpos).uniqueDiffWithinAt ht0
    have htime_min : IsMinOn (fun s => w s x0 + epsilon * s)
        (Set.Icc 0 T) t0 := by
      intro s hs
      exact hp0min
        (show (s, x0) ∈ Set.Icc 0 T ×ˢ (Set.univ : Set M) from
          ⟨hs, Set.mem_univ x0⟩)
    have htime_diff : DifferentiableWithinAt Real
        (fun s => w s x0 + epsilon * s) (Set.Icc 0 T) t0 :=
      (hw_time t0 ht0 ht0pos x0 hx0U).add
        ((differentiableWithinAt_fun_id (s := Set.Icc 0 T) (x := t0)).const_mul epsilon)
    have hderiv_nonpos : derivWithin
        (fun s => w s x0 + epsilon * s) (Set.Icc 0 T) t0 ≤ 0 :=
      strong_derivWithin_nonpos_at_Icc_min_of_pos
        htime_min.isLocalMinOn ht0 ht0pos htime_diff
    have hderiv_eq : derivWithin
        (fun s => w s x0 + epsilon * s) (Set.Icc 0 T) t0 =
        derivWithin (fun s => w s x0) (Set.Icc 0 T) t0 + epsilon :=
      strong_derivWithin_add_eps_mul_time (M := M) huniq
        (hw_time t0 ht0 ht0pos x0 hx0U)
    have hw_deriv_le : derivWithin (fun s => w s x0)
        (Set.Icc 0 T) t0 ≤ -epsilon := by
      linarith
    have hwneg : w t0 x0 < 0 := by
      have heps_nonneg : 0 ≤ epsilon * t0 :=
        mul_nonneg hepsilon.le ht0.1
      dsimp [Phi] at hPhi_neg
      linarith
    have hspatial_min : IsLocalMin (w t0) x0 := by
      have hglobal : IsMinOn (w t0) Set.univ x0 := by
        intro y hy
        have hymin := hp0min
          (show (t0, y) ∈ Set.Icc 0 T ×ˢ (Set.univ : Set M) from ⟨ht0, hy⟩)
        dsimp [Phi] at hymin
        exact (add_le_add_iff_right (epsilon * t0)).mp hymin
      exact isLocalMinOn_univ_iff.mp hglobal.isLocalMinOn
    have hheat_nonneg : 0 ≤
        heatOperatorWithDrift (I := I) G t0 (X t0) (w t0) x0 :=
      heatOperatorWithDrift_at_spatial_min_nonneg_of_isInteriorPoint
        (I := I) G t0 (X t0) hspatial_min hx0int
        (hw_mdiff t0 ht0 ht0pos x0 hx0U)
        (by
          filter_upwards [hUopen.mem_nhds hx0U] with y hy
          exact hw_mdiff t0 ht0 ht0pos y hy)
        (hw_grad t0 ht0 ht0pos x0 hx0U)
    have hPneg : parabolicOperatorWithDrift (I := I) G T X w t0 x0 < 0 := by
      unfold parabolicOperatorWithDrift
      linarith
    exact not_lt_of_ge
      (hnegative t0 ht0 ht0pos x0 hx0U hwneg) hPneg
  intro t ht x
  by_contra hnot
  have hwneg : w t x < 0 := lt_of_not_ge hnot
  by_cases htzero : t = 0
  · exact not_lt_of_ge (by simpa [htzero] using hw0 x) hwneg
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htzero)
    let epsilon : Real := -(w t x) / (2 * t)
    have hepsilon : 0 < epsilon :=
      div_pos (neg_pos.mpr hwneg) (mul_pos two_pos htpos)
    have hnonneg := hbarrier epsilon hepsilon t ht x
    have hepsilon_mul : epsilon * t = -(w t x) / 2 := by
      dsimp [epsilon]
      field_simp [htzero]
    rw [hepsilon_mul] at hnonneg
    linarith

theorem strict_barrier_on_compact_set
    [I.Boundaryless]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (hT : 0 ≤ T)
    (X : Real → (x : M) → TangentSpace I x)
    {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    (w : Real → M → Real)
    (hw_cont : ContinuousOn (fun p : Real × M => w p.1 p.2)
      (Set.Icc 0 T ×ˢ K))
    (hw0 : ∀ x ∈ K, 0 ≤ w 0 x)
    (hw_boundary : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier K, 0 ≤ w t x)
    (hw_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      DifferentiableWithinAt Real (fun s => w s x) (Set.Icc 0 T) t)
    (hw_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDifferentiableAt I 𝓘(Real, Real) (w t) x)
    (hw_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (w t) y) x)
    (hnegative : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      w t x < 0 →
        0 ≤ parabolicOperatorWithDrift (I := I) G T X w t x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K, 0 ≤ w t x :=
  strict_barrier_on_compact_set_of_isInteriorPoint
    (I := I) G T hT X hK hKne
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
      w hw_cont hw0 hw_boundary hw_time hw_mdiff hw_grad hnegative

private theorem deriv_nonneg_at_right_endpoint
    {f : Real → Real} {a d : Real} (ha : 0 < a)
    (hmin : IsMinOn f (Set.Icc 0 a) 0)
    (hderiv : HasDerivAt f d 0) :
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
    exact hderiv.hasDerivWithinAt.derivWithin huniq
  have hlin :
      (fderivWithin Real f (Set.Icc 0 a) 0 : Real →L[Real] Real) (a - 0) =
        (a - 0) * derivWithin f (Set.Icc 0 a) 0 := by
    rw [← fderivWithin_derivWithin (f := f) (s := Set.Icc 0 a) (x := 0)]
    simpa [smul_eq_mul] using
      ((fderivWithin Real f (Set.Icc 0 a) 0 : Real →L[Real] Real).map_smul
        (a - 0) (1 : Real))
  rw [hlin, hderivWithin] at hnonneg
  exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hnonneg) ha

theorem scalar_hopf_boundary_point_of_barrier_of_isInteriorPoint
    [T2Space M]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (hT : 0 ≤ T)
    (X : Real → (x : M) → TangentSpace I x)
    {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKinterior : interior K ⊆ I.interior M)
    (u v : Real → M → Real)
    (hcont : ContinuousOn (fun p : Real × M => u p.1 p.2 - v p.1 p.2)
      (Set.Icc 0 T ×ˢ K))
    (hinit : ∀ x ∈ K, 0 ≤ u 0 x - v 0 x)
    (hboundary : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier K,
      0 ≤ u t x - v t x)
    (htime : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      DifferentiableWithinAt Real (fun s => u s x - v s x) (Set.Icc 0 T) t)
    (hmdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDifferentiableAt I 𝓘(Real, Real) (fun y => u t y - v t y) x)
    (hgrad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t)
        (fun z => u t z - v t z) y) x)
    (hoperator : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      u t x - v t x < 0 → 0 ≤
        parabolicOperatorWithDrift (I := I) G T X
          (fun s y => u s y - v s y) t x)
    {p : M} (hp : p ∈ frontier K)
    (gamma : Real → M) {a du dv : Real} (ha : 0 < a)
    (hgamma0 : gamma 0 = p)
    (hgamma : Set.MapsTo gamma (Set.Icc 0 a) K)
    (heq : u T p = v T p)
    (hu_deriv : HasDerivAt (fun s => u T (gamma s)) du 0)
    (hv_deriv : HasDerivAt (fun s => v T (gamma s)) dv 0)
    (hdv : 0 < dv) :
    0 < du := by
  let w : Real → M → Real := fun t x => u t x - v t x
  have hw_nonneg := strict_barrier_on_compact_set_of_isInteriorPoint (I := I)
    G T hT X hK hKne hKinterior w hcont hinit hboundary
      htime hmdiff hgrad hoperator
  have hpK : p ∈ K := by
    have hpcl : p ∈ closure K := frontier_subset_closure hp
    simpa [hK.isClosed.closure_eq] using hpcl
  let f : Real → Real := fun s => u T (gamma s) - v T (gamma s)
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [hgamma0, heq, sub_self]
  have hf_nonneg : ∀ s ∈ Set.Icc 0 a, 0 ≤ f s := by
    intro s hs
    by_cases hs0 : s = 0
    · subst s
      dsimp [f]
      rw [hgamma0]
      exact hw_nonneg T ⟨hT, le_rfl⟩ p hpK
    · exact hw_nonneg T ⟨hT, le_rfl⟩ (gamma s) (hgamma hs)
  have hfmin : IsMinOn f (Set.Icc 0 a) 0 := by
    intro s hs
    rw [hf0]
    exact hf_nonneg s hs
  have hfderiv : HasDerivAt f (du - dv) 0 := by
    exact hu_deriv.sub hv_deriv
  have hdiff : 0 ≤ du - dv :=
    deriv_nonneg_at_right_endpoint ha hfmin hfderiv
  linarith

theorem scalar_hopf_boundary_point_of_barrier
    [I.Boundaryless]
    [T2Space M]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (hT : 0 ≤ T)
    (X : Real → (x : M) → TangentSpace I x)
    {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    (u v : Real → M → Real)
    (hcont : ContinuousOn (fun p : Real × M => u p.1 p.2 - v p.1 p.2)
      (Set.Icc 0 T ×ˢ K))
    (hinit : ∀ x ∈ K, 0 ≤ u 0 x - v 0 x)
    (hboundary : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier K,
      0 ≤ u t x - v t x)
    (htime : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      DifferentiableWithinAt Real (fun s => u s x - v s x) (Set.Icc 0 T) t)
    (hmdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDifferentiableAt I 𝓘(Real, Real) (fun y => u t y - v t y) x)
    (hgrad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t)
        (fun z => u t z - v t z) y) x)
    (hoperator : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      u t x - v t x < 0 → 0 ≤
        parabolicOperatorWithDrift (I := I) G T X
          (fun s y => u s y - v s y) t x)
    {p : M} (hp : p ∈ frontier K)
    (gamma : Real → M) {a du dv : Real} (ha : 0 < a)
    (hgamma0 : gamma 0 = p)
    (hgamma : Set.MapsTo gamma (Set.Icc 0 a) K)
    (heq : u T p = v T p)
    (hu_deriv : HasDerivAt (fun s => u T (gamma s)) du 0)
    (hv_deriv : HasDerivAt (fun s => v T (gamma s)) dv 0)
    (hdv : 0 < dv) :
    0 < du :=
  scalar_hopf_boundary_point_of_barrier_of_isInteriorPoint
    (I := I) G T hT X hK hKne
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
      u v hcont hinit hboundary htime hmdiff hgrad hoperator hp
      gamma ha hgamma0 hgamma heq hu_deriv hv_deriv hdv

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
private theorem hasDerivAt_comp_mfderiv
    (f : M → Real) (gamma : Real → M) (t : Real)
    (hf : MDifferentiableAt I (modelWithCornersSelf Real Real) f (gamma t))
    (hgamma : MDifferentiableAt (modelWithCornersSelf Real Real) I gamma t) :
    HasDerivAt (fun s => f (gamma s))
      (NormedSpace.fromTangentSpace (f (gamma t))
        (mfderiv I (modelWithCornersSelf Real Real) f (gamma t)
          (mfderiv (modelWithCornersSelf Real Real) I gamma t
            (DifferentialGeometry.Analysis.Calculus.realTangentOne t)))) t :=
  DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along
    I f gamma t hf hgamma

private theorem hasDerivAt_comp_neg_gradient
    (g : SmoothRiemannianMetric I M)
    (f rho : M → Real) (p : M) (gamma : Real → M)
    (hgamma0 : gamma 0 = p)
    (hf : MDifferentiableAt I (modelWithCornersSelf Real Real) f p)
    (hgamma : MDifferentiableAt (modelWithCornersSelf Real Real) I gamma 0)
    (hvelocity : mfderiv (modelWithCornersSelf Real Real) I gamma 0 1 =
      -gradientFun (I := I) g rho p) :
    HasDerivAt (fun s => f (gamma s))
      (-g.inner p (gradientFun (I := I) g f p)
        (gradientFun (I := I) g rho p)) 0 := by
  have hcurve := hasDerivAt_comp_mfderiv (I := I) f gamma 0
    (by simpa [hgamma0] using hf) hgamma
  rw [hgamma0] at hcurve
  convert hcurve using 1
  change -g.inner p (gradientFun (I := I) g f p)
      (gradientFun (I := I) g rho p) =
    mfderiv I (modelWithCornersSelf Real Real) f p
      (mfderiv (modelWithCornersSelf Real Real) I gamma 0 1)
  rw [hvelocity, map_neg]
  rw [inner_gradientFun]
  rfl

theorem scalar_hopf_boundary_point_of_defining_function
    [I.Boundaryless]
    [T2Space M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    (rho : M → Real)
    (hrho : ContMDiff I (modelWithCornersSelf Real Real) ∞ rho)
    {r R eta m B kappa alpha : Real}
    (hr : 0 ≤ r) (heta : 0 < eta)
    (hrange : ∀ x ∈ K, r ≤ rho x ∧ rho x ≤ R)
    (hfrontier : ∀ x ∈ frontier K, rho x = r ∨ rho x = R)
    (hkappa : 0 < kappa) (hinit : R ≤ r + kappa * T ^ 2)
    (halpha : 0 < alpha) (hdom : 2 * kappa * T + B ≤ alpha * m)
    (hgrad_lower : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      m ≤ (G.metric t).inner x
        (gradientFun (I := I) (G.metric t) rho x)
        (gradientFun (I := I) (G.metric t) rho x))
    (hheat_upper : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      heatOperatorWithDrift (I := I) G t (X t) rho x ≤ B)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (Set.Icc 0 T ×ˢ K))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K, 0 ≤ u t x)
    (hu_inner : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier K,
      rho x = r → eta ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I (modelWithCornersSelf Real Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    {p : M} (hp : p ∈ frontier K) (hp_outer : rho p = R)
    (hgrad_boundary : 0 < (G.metric T).inner p
      (gradientFun (I := I) (G.metric T) rho p)
      (gradientFun (I := I) (G.metric T) rho p))
    (gamma : Real → M) {a : Real} (ha : 0 < a)
    (hgamma0 : gamma 0 = p)
    (hgamma : Set.MapsTo gamma (Set.Icc 0 a) K)
    (hgamma_mdiff : MDifferentiableAt (modelWithCornersSelf Real Real) I gamma 0)
    (hgamma_velocity :
      mfderiv (modelWithCornersSelf Real Real) I gamma 0 1 =
        -gradientFun (I := I) (G.metric T) rho p)
    (hu_zero : u T p = 0) :
    (G.metric T).inner p
      (gradientFun (I := I) (G.metric T) (u T) p)
      (levelSetOutwardNormal (I := I) (G.metric T) rho p) < 0 := by
  let epsilon : Real := eta / 2
  let v : Real → M → Real :=
    strongBarrier rho epsilon alpha R kappa T
  let w : Real → M → Real := fun t x => u t x - v t x
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    linarith
  have hkappa_nonneg : 0 ≤ kappa := hkappa.le
  have hfrontier_mem : ∀ x ∈ frontier K, x ∈ K := by
    intro x hx
    have hxcl : x ∈ closure K := frontier_subset_closure hx
    simpa [hK.isClosed.closure_eq] using hxcl
  have hphase_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K,
      0 ≤ strongBarrierPhase rho kappa T t x := by
    intro t ht x hx
    exact add_nonneg (hr.trans (hrange x hx).1)
      (mul_nonneg hkappa_nonneg (sq_nonneg _))
  have hv_lt_epsilon : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K,
      v t x < epsilon := by
    intro t ht x hx
    have hexp_le : Real.exp
        (-alpha * strongBarrierPhase rho kappa T t x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr halpha.le)
        (hphase_nonneg t ht x hx)
    have hexpR : 0 < Real.exp (-alpha * R) := Real.exp_pos _
    have hdiff : Real.exp (-alpha * strongBarrierPhase rho kappa T t x) -
        Real.exp (-alpha * R) < 1 := by
      linarith
    change epsilon *
      (Real.exp (-alpha * strongBarrierPhase rho kappa T t x) -
        Real.exp (-alpha * R)) < epsilon
    simpa only [mul_comm] using (mul_lt_iff_lt_one_left hepsilon).mpr hdiff
  have hv_cont : ContinuousOn (fun p : Real × M => v p.1 p.2)
      (Set.Icc 0 T ×ˢ K) :=
    (strongBarrier_joint_continuous hrho.continuous
      epsilon alpha R kappa T).continuousOn
  have hw_cont : ContinuousOn (fun p : Real × M => w p.1 p.2)
      (Set.Icc 0 T ×ˢ K) := hu_cont.sub hv_cont
  have hw0 : ∀ x ∈ K, 0 ≤ w 0 x := by
    intro x hx
    have hphase0 : R ≤ strongBarrierPhase rho kappa T 0 x := by
      unfold strongBarrierPhase
      have hrho_lower := (hrange x hx).1
      nlinarith
    have hexp_le : Real.exp
        (-alpha * strongBarrierPhase rho kappa T 0 x) ≤
        Real.exp (-alpha * R) := Real.exp_le_exp.mpr (by nlinarith)
    have hv0 : v 0 x ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos hepsilon.le
        (sub_nonpos.mpr hexp_le)
    dsimp [w]
    linarith [hu_nonneg 0 ⟨le_rfl, hT.le⟩ x hx]
  have hw_boundary : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier K,
      0 ≤ w t x := by
    intro t ht x hx
    have hxK := hfrontier_mem x hx
    rcases hfrontier x hx with hinner | houter
    · have hv_lt := hv_lt_epsilon t ht x hxK
      have hu_eta := hu_inner t ht x hx hinner
      dsimp [w, epsilon] at hv_lt ⊢
      linarith
    · have hphase : R ≤ strongBarrierPhase rho kappa T t x := by
        unfold strongBarrierPhase
        rw [houter]
        exact le_add_of_nonneg_right
          (mul_nonneg hkappa_nonneg (sq_nonneg _))
      have hexp_le : Real.exp
          (-alpha * strongBarrierPhase rho kappa T t x) ≤
          Real.exp (-alpha * R) := Real.exp_le_exp.mpr (by nlinarith)
      have hv_nonpos : v t x ≤ 0 := by
        exact mul_nonpos_of_nonneg_of_nonpos hepsilon.le
          (sub_nonpos.mpr hexp_le)
      dsimp [w]
      linarith [hu_nonneg t ht x hxK]
  have hv_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => v s x) (Set.Icc 0 T) t := by
    intro t ht htpos x
    exact (strongBarrier_time_differentiable
      rho epsilon alpha R kappa T x t).differentiableWithinAt
  have hv_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I (modelWithCornersSelf Real Real) (v t) x := by
    intro t ht htpos x
    exact (strongBarrier_slice_contMDiff hrho
      epsilon alpha R kappa T t).mdifferentiable (by simp) x
  have hv_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (v t) y) x := by
    intro t ht htpos x
    exact gradientFun_mdiffAt (I := I) (G.metric t)
      (strongBarrier_slice_contMDiff hrho epsilon alpha R kappa T t) x
  have hw_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      DifferentiableWithinAt Real (fun s => w s x) (Set.Icc 0 T) t := by
    intro t ht htpos x hx
    exact (hu_time t ht htpos x).sub (hv_time t ht htpos x)
  have hw_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDifferentiableAt I (modelWithCornersSelf Real Real) (w t) x := by
    intro t ht htpos x hx
    exact (hu_mdiff t ht htpos x).sub (hv_mdiff t ht htpos x)
  have hw_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (w t) y) x := by
    intro t ht htpos x hx
    have heq :
        (T% fun y : M => gradientFun (I := I) (G.metric t) (w t) y) =
          (T% fun y : M =>
            gradientFun (I := I) (G.metric t) (u t) y -
              gradientFun (I := I) (G.metric t) (v t) y) := by
      funext z
      apply congrArg (fun q =>
        (⟨z, q⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      exact gradientFun_sub (I := I) (G.metric t)
        (hu_mdiff t ht htpos z) (hv_mdiff t ht htpos z)
    rw [heq]
    exact mdifferentiableAt_sub_section
      (hu_grad t ht htpos x) (hv_grad t ht htpos x)
  have hnegative : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      w t x < 0 → 0 ≤
        parabolicOperatorWithDrift (I := I) G T X w t x := by
    intro t ht htpos x hx _hwneg
    have hheat := hheat_upper t ht htpos x hx
    have hgrad := hgrad_lower t ht htpos x hx
    have hformula := strongBarrier_parabolicOperator (I := I)
      G T hT X hrho epsilon alpha R (kappa := kappa) (tau := T) ht x
    have hkt : 0 ≤ kappa * t := mul_nonneg hkappa_nonneg ht.1
    have hlin :
        -(2 * kappa * (t - T) -
          heatOperatorWithDrift (I := I) G t (X t) rho x) ≤
          2 * kappa * T + B := by
      nlinarith
    have hqmul : alpha * m ≤ alpha * (G.metric t).inner x
        (gradientFun (I := I) (G.metric t) rho x)
        (gradientFun (I := I) (G.metric t) rho x) :=
      mul_le_mul_of_nonneg_left hgrad halpha.le
    have hlinq :
        -(2 * kappa * (t - T) -
          heatOperatorWithDrift (I := I) G t (X t) rho x) ≤
          alpha * (G.metric t).inner x
            (gradientFun (I := I) (G.metric t) rho x)
            (gradientFun (I := I) (G.metric t) rho x) :=
      hlin.trans (hdom.trans hqmul)
    have hmul := mul_le_mul_of_nonneg_left hlinq halpha.le
    have hbracket :
        -alpha * (2 * kappa * (t - T) -
          heatOperatorWithDrift (I := I) G t (X t) rho x) -
          alpha ^ 2 * (G.metric t).inner x
            (gradientFun (I := I) (G.metric t) rho x)
            (gradientFun (I := I) (G.metric t) rho x) ≤ 0 := by
      calc
        -alpha * (2 * kappa * (t - T) -
            heatOperatorWithDrift (I := I) G t (X t) rho x) -
            alpha ^ 2 * (G.metric t).inner x
              (gradientFun (I := I) (G.metric t) rho x)
              (gradientFun (I := I) (G.metric t) rho x) =
          alpha * (-(2 * kappa * (t - T) -
            heatOperatorWithDrift (I := I) G t (X t) rho x)) -
            alpha * (alpha * (G.metric t).inner x
              (gradientFun (I := I) (G.metric t) rho x)
              (gradientFun (I := I) (G.metric t) rho x)) := by ring
        _ ≤ 0 := sub_nonpos.mpr hmul
    have hPv_nonpos :
        parabolicOperatorWithDrift (I := I) G T X v t x ≤ 0 := by
      change parabolicOperatorWithDrift (I := I) G T X
        (strongBarrier rho epsilon alpha R kappa T) t x ≤ 0
      rw [hformula]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hepsilon.le (Real.exp_pos _).le) hbracket
    have hsub := parabolic_sub (I := I) G T X u v t x
      (hu_time t ht htpos x) (hv_time t ht htpos x)
      (hu_mdiff t ht htpos) (hv_mdiff t ht htpos)
      (hu_grad t ht htpos x) (hv_grad t ht htpos x)
    change parabolicOperatorWithDrift (I := I) G T X w t x = _ at hsub
    rw [hsub]
    linarith [hu_super t ht htpos x hx]
  have heq : u T p = v T p := by
    rw [hu_zero]
    simp [v, strongBarrier, strongBarrierPhase, hp_outer]
  let du : Real := -(G.metric T).inner p
    (gradientFun (I := I) (G.metric T) (u T) p)
    (gradientFun (I := I) (G.metric T) rho p)
  let drho : Real := -(G.metric T).inner p
    (gradientFun (I := I) (G.metric T) rho p)
    (gradientFun (I := I) (G.metric T) rho p)
  have hu_deriv : HasDerivAt (fun s => u T (gamma s)) du 0 := by
    simpa [du] using hasDerivAt_comp_neg_gradient (I := I)
      (G.metric T) (u T) rho p gamma hgamma0
      (hu_mdiff T ⟨hT.le, le_rfl⟩ hT p) hgamma_mdiff hgamma_velocity
  have hrho_deriv : HasDerivAt (fun s => rho (gamma s)) drho 0 := by
    simpa [drho] using hasDerivAt_comp_neg_gradient (I := I)
      (G.metric T) rho rho p gamma hgamma0
      (hrho.mdifferentiable (by simp) p) hgamma_mdiff hgamma_velocity
  have hdrho : drho < 0 := by
    dsimp [drho]
    linarith
  let dv : Real := epsilon *
    (Real.exp (-alpha * R) * (-alpha * drho))
  have harg : HasDerivAt (fun s => -alpha * rho (gamma s))
      (-alpha * drho) 0 := hrho_deriv.const_mul (-alpha)
  have harg0 : -alpha * rho (gamma 0) = -alpha * R := by
    rw [hgamma0, hp_outer]
  have hexp : HasDerivAt (fun s => Real.exp (-alpha * rho (gamma s)))
      (Real.exp (-alpha * R) * (-alpha * drho)) 0 := by
    have hraw := (Real.hasDerivAt_exp
      (-alpha * rho (gamma 0))).comp (h := fun s => -alpha * rho (gamma s)) 0 harg
    rw [harg0] at hraw
    exact hraw
  have hv_deriv : HasDerivAt (fun s => v T (gamma s)) dv 0 := by
    simpa [v, dv, strongBarrier, strongBarrierPhase] using
      (hexp.sub_const (Real.exp (-alpha * R))).const_mul epsilon
  have hdv : 0 < dv := by
    dsimp [dv]
    have hneg : 0 < -alpha * drho := mul_pos_of_neg_of_neg (neg_neg_of_pos halpha) hdrho
    exact mul_pos hepsilon (mul_pos (Real.exp_pos _) hneg)
  have hdu := scalar_hopf_boundary_point_of_barrier (I := I)
    G T hT.le X hK hKne u v hw_cont hw0 hw_boundary hw_time hw_mdiff
      hw_grad hnegative hp gamma ha hgamma0 hgamma heq hu_deriv hv_deriv hdv
  have hgradient :
      (G.metric T).inner p
        (gradientFun (I := I) (G.metric T) (u T) p)
        (gradientFun (I := I) (G.metric T) rho p) < 0 := by
    dsimp [du] at hdu
    linarith
  exact inner_levelSetOutwardNormal_neg
    (I := I) (G.metric T) rho (u T) p hgrad_boundary hgradient

theorem scalar_strong_maximum_principle_of_compact_sublevel_barrier
    [I.Boundaryless]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta m B kappa alpha : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
      rho x < r → eta ≤ u t x)
    (hcompact : IsCompact {x : M | rho x ≤ R})
    (hgrad_lower : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      m ≤ (G.metric t).inner x
        (gradientFun (I := I) (G.metric t) rho x)
        (gradientFun (I := I) (G.metric t) rho x))
    (hheat_upper : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      heatOperatorWithDrift (I := I) G t (X t) rho x ≤ B)
    (hkappa : 0 < kappa) (hinit : R ≤ kappa * T ^ 2)
    (htime : R ≤ kappa * delta ^ 2)
    (halpha : 0 < alpha) (hdom : 2 * kappa * T + B ≤ alpha * m)
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  let epsilon : Real := eta / 2
  let v : Real → M → Real :=
    strongBarrier rho epsilon alpha R kappa T
  let w : Real → M → Real := fun t x => u t x - v t x
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    linarith
  have hkappa_nonneg : 0 ≤ kappa := hkappa.le
  have hR_nonneg : 0 ≤ R := hR.le
  have hphase_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      0 ≤ strongBarrierPhase rho kappa T t x := by
    intro t ht x
    exact add_nonneg (hrho_nonneg x)
      (mul_nonneg hkappa_nonneg (sq_nonneg _))
  have hv_lt_epsilon : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      v t x < epsilon := by
    intro t ht x
    have hexp_le : Real.exp
        (-alpha * strongBarrierPhase rho kappa T t x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr halpha.le)
        (hphase_nonneg t ht x)
    have hexpR : 0 < Real.exp (-alpha * R) := Real.exp_pos _
    have hdiff : Real.exp (-alpha * strongBarrierPhase rho kappa T t x) -
        Real.exp (-alpha * R) < 1 := by
      linarith
    change epsilon *
      (Real.exp (-alpha * strongBarrierPhase rho kappa T t x) -
        Real.exp (-alpha * R)) < epsilon
    simpa only [mul_comm] using (mul_lt_iff_lt_one_left hepsilon).mpr hdiff
  have hv_pos_imp_phase_lt : ∀ t x, 0 < v t x →
      strongBarrierPhase rho kappa T t x < R := by
    intro t x hv
    have hmul : 0 < epsilon *
        (Real.exp (-alpha * strongBarrierPhase rho kappa T t x) -
          Real.exp (-alpha * R)) := hv
    have hdiff : 0 <
        Real.exp (-alpha * strongBarrierPhase rho kappa T t x) -
          Real.exp (-alpha * R) := ((mul_pos_iff.mp hmul).resolve_right
      (fun h => (not_lt_of_ge hepsilon.le h.1).elim)).2
    have harg := Real.exp_lt_exp.mp (sub_pos.mp hdiff)
    nlinarith
  have hv_cont : ContinuousOn (fun p : Real × M => v p.1 p.2)
      (spacetimeSlab (M := M) T) :=
    (strongBarrier_joint_continuous hrho.continuous
      epsilon alpha R kappa T).continuousOn
  have hw_cont : ContinuousOn (fun p : Real × M => w p.1 p.2)
      (spacetimeSlab (M := M) T) := hu_cont.sub hv_cont
  have hw0 : ∀ x : M, 0 ≤ w 0 x := by
    intro x
    have hphase0 : R ≤ strongBarrierPhase rho kappa T 0 x := by
      unfold strongBarrierPhase
      nlinarith [hrho_nonneg x]
    have hexp_le : Real.exp
        (-alpha * strongBarrierPhase rho kappa T 0 x) ≤
        Real.exp (-alpha * R) := Real.exp_le_exp.mpr (by nlinarith)
    have hv0 : v 0 x ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos hepsilon.le
        (sub_nonpos.mpr hexp_le)
    dsimp [w]
    linarith [hu_nonneg 0 ⟨le_rfl, hT.le⟩ x]
  have hv_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => v s x) (Set.Icc 0 T) t := by
    intro t ht htpos x
    exact (strongBarrier_time_differentiable
      rho epsilon alpha R kappa T x t).differentiableWithinAt
  have hv_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (v t) x := by
    intro t ht htpos x
    exact (strongBarrier_slice_contMDiff hrho
      epsilon alpha R kappa T t).mdifferentiable (by simp) x
  have hv_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (v t) y) x := by
    intro t ht htpos x
    exact gradientFun_mdiffAt (I := I) (G.metric t)
      (strongBarrier_slice_contMDiff hrho epsilon alpha R kappa T t) x
  have hw_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => w s x) (Set.Icc 0 T) t := by
    intro t ht htpos x
    exact (hu_time t ht htpos x).sub (hv_time t ht htpos x)
  have hw_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (w t) x := by
    intro t ht htpos x
    exact (hu_mdiff t ht htpos x).sub (hv_mdiff t ht htpos x)
  have hw_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (w t) y) x := by
    intro t ht htpos x
    have heq :
        (T% fun y : M => gradientFun (I := I) (G.metric t) (w t) y) =
          (T% fun y : M =>
            gradientFun (I := I) (G.metric t) (u t) y -
              gradientFun (I := I) (G.metric t) (v t) y) := by
      funext z
      apply congrArg (fun q =>
        (⟨z, q⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      exact gradientFun_sub (I := I) (G.metric t)
        (hu_mdiff t ht htpos z) (hv_mdiff t ht htpos z)
    rw [heq]
    exact mdifferentiableAt_sub_section
      (hu_grad t ht htpos x) (hv_grad t ht htpos x)
  have hnegative : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      w t x < 0 → 0 ≤
        parabolicOperatorWithDrift (I := I) G T X w t x := by
    intro t ht htpos x hwneg
    have hvpos : 0 < v t x := by
      dsimp [w] at hwneg
      linarith [hu_nonneg t ht x]
    have hphase_lt := hv_pos_imp_phase_lt t x hvpos
    have hrho_lt : rho x < R := by
      have htime_nonneg : 0 ≤ kappa * (t - T) ^ 2 :=
        mul_nonneg hkappa_nonneg (sq_nonneg _)
      unfold strongBarrierPhase at hphase_lt
      linarith
    have htime_sq : kappa * (t - T) ^ 2 < R := by
      unfold strongBarrierPhase at hphase_lt
      linarith [hrho_nonneg x]
    have htime_close : T - delta < t := by
      have hsq : (t - T) ^ 2 < delta ^ 2 := by
        nlinarith
      nlinarith [sq_nonneg (t - T + delta)]
    have hrho_lower : r ≤ rho x := by
      by_contra hnot
      have hu_eta := hlocal t ht htime_close x (lt_of_not_ge hnot)
      have hv_eps := hv_lt_epsilon t ht x
      dsimp [w] at hwneg
      dsimp [epsilon] at hv_eps
      linarith
    have hheat := hheat_upper t ht htpos x hrho_lower hrho_lt.le
    have hgrad := hgrad_lower t ht htpos x hrho_lower hrho_lt.le
    have hformula := strongBarrier_parabolicOperator (I := I)
      G T hT X hrho epsilon alpha R (kappa := kappa) (tau := T) ht x
    have hkt : 0 ≤ kappa * t := mul_nonneg hkappa_nonneg ht.1
    have hlin :
        -(2 * kappa * (t - T) -
          heatOperatorWithDrift (I := I) G t (X t) rho x) ≤
          2 * kappa * T + B := by
      nlinarith
    have hqmul : alpha * m ≤ alpha * (G.metric t).inner x
        (gradientFun (I := I) (G.metric t) rho x)
        (gradientFun (I := I) (G.metric t) rho x) :=
      mul_le_mul_of_nonneg_left hgrad halpha.le
    have hlinq :
        -(2 * kappa * (t - T) -
          heatOperatorWithDrift (I := I) G t (X t) rho x) ≤
          alpha * (G.metric t).inner x
            (gradientFun (I := I) (G.metric t) rho x)
            (gradientFun (I := I) (G.metric t) rho x) :=
      hlin.trans (hdom.trans hqmul)
    have hmul := mul_le_mul_of_nonneg_left hlinq halpha.le
    have hbracket :
        -alpha * (2 * kappa * (t - T) -
          heatOperatorWithDrift (I := I) G t (X t) rho x) -
          alpha ^ 2 * (G.metric t).inner x
            (gradientFun (I := I) (G.metric t) rho x)
            (gradientFun (I := I) (G.metric t) rho x) ≤ 0 := by
      calc
        -alpha * (2 * kappa * (t - T) -
            heatOperatorWithDrift (I := I) G t (X t) rho x) -
            alpha ^ 2 * (G.metric t).inner x
              (gradientFun (I := I) (G.metric t) rho x)
              (gradientFun (I := I) (G.metric t) rho x) =
          alpha * (-(2 * kappa * (t - T) -
            heatOperatorWithDrift (I := I) G t (X t) rho x)) -
            alpha * (alpha * (G.metric t).inner x
              (gradientFun (I := I) (G.metric t) rho x)
              (gradientFun (I := I) (G.metric t) rho x)) := by ring
        _ ≤ 0 := sub_nonpos.mpr hmul
    have hPv_nonpos : parabolicOperatorWithDrift (I := I) G T X v t x ≤ 0 := by
      change parabolicOperatorWithDrift (I := I) G T X
        (strongBarrier rho epsilon alpha R kappa T) t x ≤ 0
      rw [hformula]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hepsilon.le (Real.exp_pos _).le) hbracket
    have hsub := parabolic_sub (I := I) G T X u v t x
      (hu_time t ht htpos x) (hv_time t ht htpos x)
      (hu_mdiff t ht htpos) (hv_mdiff t ht htpos)
      (hu_grad t ht htpos x) (hv_grad t ht htpos x)
    change parabolicOperatorWithDrift (I := I) G T X w t x = _ at hsub
    rw [hsub]
    linarith [hu_super t ht htpos x]
  let K : Set M := {x : M | rho x ≤ R}
  have hK : IsCompact K := by
    simpa only [K] using hcompact
  have hKclosed : IsClosed K := by
    exact isClosed_le hrho.continuous continuous_const
  have hKne : K.Nonempty := ⟨y, hy.le⟩
  have hw_boundary : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier K, 0 ≤ w t x := by
    intro t ht x hx
    have hxK : x ∈ K := by
      have hxcl : x ∈ closure K := frontier_subset_closure hx
      rwa [hKclosed.closure_eq] at hxcl
    have hrho_eq : rho x = R := by
      apply le_antisymm hxK
      by_contra hnot
      have hrho_lt : rho x < R := lt_of_not_ge hnot
      have hnhds : K ∈ nhds x := by
        apply Filter.mem_of_superset
          ((isOpen_lt hrho.continuous continuous_const).mem_nhds hrho_lt)
        intro z hz
        change rho z < R at hz
        change rho z ≤ R
        exact hz.le
      have hxint : x ∈ interior K := mem_interior_iff_mem_nhds.mpr hnhds
      exact (mem_frontier_iff_notMem_interior hxK).mp hx hxint
    have hphase : R ≤ strongBarrierPhase rho kappa T t x := by
      unfold strongBarrierPhase
      rw [hrho_eq]
      exact le_add_of_nonneg_right
        (mul_nonneg hkappa_nonneg (sq_nonneg _))
    have hexp_le : Real.exp
        (-alpha * strongBarrierPhase rho kappa T t x) ≤
        Real.exp (-alpha * R) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hv_nonpos : v t x ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos hepsilon.le
        (sub_nonpos.mpr hexp_le)
    dsimp only [w]
    linarith [hu_nonneg t ht x]
  have hw_nonneg := strict_barrier_on_compact_set (I := I)
    G T hT.le X hK hKne w
    (hw_cont.mono (fun p hp => ⟨hp.1, Set.mem_univ p.2⟩))
    (fun x _ => hw0 x) hw_boundary
    (fun t ht htpos x _ => hw_time t ht htpos x)
    (fun t ht htpos x _ => hw_mdiff t ht htpos x)
    (fun t ht htpos x _ => hw_grad t ht htpos x)
    (fun t ht htpos x _ hxneg => hnegative t ht htpos x hxneg)
    T ⟨hT.le, le_rfl⟩ y hy.le
  have hphaseT : strongBarrierPhase rho kappa T T y = rho y := by
    simp [strongBarrierPhase]
  have hexp_lt : Real.exp (-alpha * R) < Real.exp (-alpha * rho y) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hvT_pos : 0 < v T y := by
    change 0 < epsilon *
      (Real.exp (-alpha * strongBarrierPhase rho kappa T T y) -
        Real.exp (-alpha * R))
    rw [hphaseT]
    exact mul_pos hepsilon (sub_pos.mpr hexp_lt)
  dsimp [w] at hw_nonneg
  linarith

theorem scalar_strong_maximum_principle_of_barrier_interior_region
    [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (u : Real → M → Real)
    (U : Set M)
    (hUopen : IsOpen U)
    (hUint : U ⊆ I.interior M)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta m B kappa alpha : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hsublevel : ∀ x : M, rho x < R → x ∈ U)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x ∈ U,
      rho x < r → eta ≤ u t x)
    (hgrad_lower : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      r ≤ rho x → rho x ≤ R →
      m ≤ (G.metric t).inner x
        (gradientFun (I := I) (G.metric t) rho x)
        (gradientFun (I := I) (G.metric t) rho x))
    (hheat_upper : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      r ≤ rho x → rho x ≤ R →
      heatOperatorWithDrift (I := I) G t (X t) rho x ≤ B)
    (hkappa : 0 < kappa) (hinit : R ≤ kappa * T ^ 2)
    (htime : R ≤ kappa * delta ^ 2)
    (halpha : 0 < alpha) (hdom : 2 * kappa * T + B ≤ alpha * m)
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  let epsilon : Real := eta / 2
  let v : Real → M → Real :=
    strongBarrier rho epsilon alpha R kappa T
  let w : Real → M → Real := fun t x => u t x - v t x
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    linarith
  have hkappa_nonneg : 0 ≤ kappa := hkappa.le
  have hR_nonneg : 0 ≤ R := hR.le
  have hphase_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      0 ≤ strongBarrierPhase rho kappa T t x := by
    intro t ht x
    exact add_nonneg (hrho_nonneg x)
      (mul_nonneg hkappa_nonneg (sq_nonneg _))
  have hv_lt_epsilon : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      v t x < epsilon := by
    intro t ht x
    have hexp_le : Real.exp
        (-alpha * strongBarrierPhase rho kappa T t x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr halpha.le)
        (hphase_nonneg t ht x)
    have hexpR : 0 < Real.exp (-alpha * R) := Real.exp_pos _
    have hdiff : Real.exp (-alpha * strongBarrierPhase rho kappa T t x) -
        Real.exp (-alpha * R) < 1 := by
      linarith
    change epsilon *
      (Real.exp (-alpha * strongBarrierPhase rho kappa T t x) -
        Real.exp (-alpha * R)) < epsilon
    simpa only [mul_comm] using (mul_lt_iff_lt_one_left hepsilon).mpr hdiff
  have hv_pos_imp_phase_lt : ∀ t x, 0 < v t x →
      strongBarrierPhase rho kappa T t x < R := by
    intro t x hv
    have hmul : 0 < epsilon *
        (Real.exp (-alpha * strongBarrierPhase rho kappa T t x) -
          Real.exp (-alpha * R)) := hv
    have hdiff : 0 <
        Real.exp (-alpha * strongBarrierPhase rho kappa T t x) -
          Real.exp (-alpha * R) := ((mul_pos_iff.mp hmul).resolve_right
      (fun h => (not_lt_of_ge hepsilon.le h.1).elim)).2
    have harg := Real.exp_lt_exp.mp (sub_pos.mp hdiff)
    nlinarith
  have hv_cont : ContinuousOn (fun p : Real × M => v p.1 p.2)
      (spacetimeSlab (M := M) T) :=
    (strongBarrier_joint_continuous hrho.continuous
      epsilon alpha R kappa T).continuousOn
  have hw_cont : ContinuousOn (fun p : Real × M => w p.1 p.2)
      (spacetimeSlab (M := M) T) := hu_cont.sub hv_cont
  have hw0 : ∀ x : M, 0 ≤ w 0 x := by
    intro x
    have hphase0 : R ≤ strongBarrierPhase rho kappa T 0 x := by
      unfold strongBarrierPhase
      nlinarith [hrho_nonneg x]
    have hexp_le : Real.exp
        (-alpha * strongBarrierPhase rho kappa T 0 x) ≤
        Real.exp (-alpha * R) := Real.exp_le_exp.mpr (by nlinarith)
    have hv0 : v 0 x ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos hepsilon.le
        (sub_nonpos.mpr hexp_le)
    dsimp [w]
    linarith [hu_nonneg 0 ⟨le_rfl, hT.le⟩ x]
  have hv_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      DifferentiableWithinAt Real (fun s => v s x) (Set.Icc 0 T) t := by
    intro t ht htpos x hx
    exact (strongBarrier_time_differentiable
      rho epsilon alpha R kappa T x t).differentiableWithinAt
  have hv_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (v t) x := by
    intro t ht htpos x
    exact (strongBarrier_slice_contMDiff hrho
      epsilon alpha R kappa T t).mdifferentiable (by simp) x
  have hv_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (v t) y) x := by
    intro t ht htpos x hx
    exact gradientFun_mdiffAt (I := I) (G.metric t)
      (strongBarrier_slice_contMDiff hrho epsilon alpha R kappa T t) x
  have hw_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      DifferentiableWithinAt Real (fun s => w s x) (Set.Icc 0 T) t := by
    intro t ht htpos x hx
    exact (hu_time t ht htpos x hx).sub (hv_time t ht htpos x hx)
  have hw_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      MDifferentiableAt I 𝓘(Real, Real) (w t) x := by
    intro t ht htpos x hx
    exact (hu_mdiff t ht htpos x hx).sub (hv_mdiff t ht htpos x)
  have hw_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (w t) y) x := by
    intro t ht htpos x hx
    have heq :
        (T% fun y : M => gradientFun (I := I) (G.metric t) (w t) y) =ᶠ[nhds x]
          (T% fun y : M =>
            gradientFun (I := I) (G.metric t) (u t) y -
              gradientFun (I := I) (G.metric t) (v t) y) := by
      filter_upwards [hUopen.mem_nhds hx] with z hz
      apply congrArg (fun q =>
        (⟨z, q⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      exact gradientFun_sub (I := I) (G.metric t)
        (hu_mdiff t ht htpos z hz) (hv_mdiff t ht htpos z)
    exact (mdifferentiableAt_sub_section
      (hu_grad t ht htpos x hx) (hv_grad t ht htpos x hx)).congr_of_eventuallyEq heq
  have hnegative : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      w t x < 0 → 0 ≤
        parabolicOperatorWithDrift (I := I) G T X w t x := by
    intro t ht htpos x hx hwneg
    have hvpos : 0 < v t x := by
      dsimp [w] at hwneg
      linarith [hu_nonneg t ht x]
    have hphase_lt := hv_pos_imp_phase_lt t x hvpos
    have hrho_lt : rho x < R := by
      have htime_nonneg : 0 ≤ kappa * (t - T) ^ 2 :=
        mul_nonneg hkappa_nonneg (sq_nonneg _)
      unfold strongBarrierPhase at hphase_lt
      linarith
    have htime_sq : kappa * (t - T) ^ 2 < R := by
      unfold strongBarrierPhase at hphase_lt
      linarith [hrho_nonneg x]
    have htime_close : T - delta < t := by
      have hsq : (t - T) ^ 2 < delta ^ 2 := by
        nlinarith
      nlinarith [sq_nonneg (t - T + delta)]
    have hrho_lower : r ≤ rho x := by
      by_contra hnot
      have hu_eta := hlocal t ht htime_close x hx (lt_of_not_ge hnot)
      have hv_eps := hv_lt_epsilon t ht x
      dsimp [w] at hwneg
      dsimp [epsilon] at hv_eps
      linarith
    have hheat := hheat_upper t ht htpos x hx hrho_lower hrho_lt.le
    have hgrad := hgrad_lower t ht htpos x hx hrho_lower hrho_lt.le
    have hformula := strongBarrier_parabolicOperator (I := I)
      G T hT X hrho epsilon alpha R (kappa := kappa) (tau := T) ht x
    have hkt : 0 ≤ kappa * t := mul_nonneg hkappa_nonneg ht.1
    have hlin :
        -(2 * kappa * (t - T) -
          heatOperatorWithDrift (I := I) G t (X t) rho x) ≤
          2 * kappa * T + B := by
      nlinarith
    have hqmul : alpha * m ≤ alpha * (G.metric t).inner x
        (gradientFun (I := I) (G.metric t) rho x)
        (gradientFun (I := I) (G.metric t) rho x) :=
      mul_le_mul_of_nonneg_left hgrad halpha.le
    have hlinq :
        -(2 * kappa * (t - T) -
          heatOperatorWithDrift (I := I) G t (X t) rho x) ≤
          alpha * (G.metric t).inner x
            (gradientFun (I := I) (G.metric t) rho x)
            (gradientFun (I := I) (G.metric t) rho x) :=
      hlin.trans (hdom.trans hqmul)
    have hmul := mul_le_mul_of_nonneg_left hlinq halpha.le
    have hbracket :
        -alpha * (2 * kappa * (t - T) -
          heatOperatorWithDrift (I := I) G t (X t) rho x) -
          alpha ^ 2 * (G.metric t).inner x
            (gradientFun (I := I) (G.metric t) rho x)
            (gradientFun (I := I) (G.metric t) rho x) ≤ 0 := by
      calc
        -alpha * (2 * kappa * (t - T) -
            heatOperatorWithDrift (I := I) G t (X t) rho x) -
            alpha ^ 2 * (G.metric t).inner x
              (gradientFun (I := I) (G.metric t) rho x)
              (gradientFun (I := I) (G.metric t) rho x) =
          alpha * (-(2 * kappa * (t - T) -
            heatOperatorWithDrift (I := I) G t (X t) rho x)) -
            alpha * (alpha * (G.metric t).inner x
              (gradientFun (I := I) (G.metric t) rho x)
              (gradientFun (I := I) (G.metric t) rho x)) := by ring
        _ ≤ 0 := sub_nonpos.mpr hmul
    have hPv_nonpos : parabolicOperatorWithDrift (I := I) G T X v t x ≤ 0 := by
      change parabolicOperatorWithDrift (I := I) G T X
        (strongBarrier rho epsilon alpha R kappa T) t x ≤ 0
      rw [hformula]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hepsilon.le (Real.exp_pos _).le) hbracket
    have hu_near : ∀ᶠ y in nhds x,
        MDifferentiableAt I 𝓘(Real, Real) (u t) y := by
      filter_upwards [hUopen.mem_nhds hx] with y hy
      exact hu_mdiff t ht htpos y hy
    have hsub := parabolic_sub_nhds (I := I) (G := G) T X u v t x
      (hu_time t ht htpos x hx) (hv_time t ht htpos x hx)
      hu_near (Filter.Eventually.of_forall (hv_mdiff t ht htpos))
      (hu_grad t ht htpos x hx) (hv_grad t ht htpos x hx)
    change parabolicOperatorWithDrift (I := I) G T X w t x = _ at hsub
    rw [hsub]
    linarith [hu_super t ht htpos x hx]
  have hw_outside : ∀ t ∈ Set.Icc 0 T, ∀ x : M, x ∉ U → 0 ≤ w t x := by
    intro t ht x hx
    have hv_nonpos : v t x ≤ 0 := by
      by_contra hvnot
      have hphase_lt := hv_pos_imp_phase_lt t x (lt_of_not_ge hvnot)
      have hrho_lt : rho x < R := by
        have htime_nonneg : 0 ≤ kappa * (t - T) ^ 2 :=
          mul_nonneg hkappa_nonneg (sq_nonneg _)
        unfold strongBarrierPhase at hphase_lt
        linarith
      exact hx (hsublevel x hrho_lt)
    dsimp [w]
    linarith [hu_nonneg t ht x]
  have hw_nonneg := strict_barrier_on_compact_manifold_interior_region (I := I)
    G T X w U hUopen hUint hw_cont hw0 hw_outside
    hw_time hw_mdiff hw_grad hnegative
    T ⟨hT.le, le_rfl⟩ y
  have hphaseT : strongBarrierPhase rho kappa T T y = rho y := by
    simp [strongBarrierPhase]
  have hexp_lt : Real.exp (-alpha * R) < Real.exp (-alpha * rho y) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hvT_pos : 0 < v T y := by
    change 0 < epsilon *
      (Real.exp (-alpha * strongBarrierPhase rho kappa T T y) -
        Real.exp (-alpha * R))
    rw [hphaseT]
    exact mul_pos hepsilon (sub_pos.mpr hexp_lt)
  dsimp [w] at hw_nonneg
  linarith

theorem scalar_strong_maximum_principle_of_barrier
    [I.Boundaryless]
    [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta m B kappa alpha : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
      rho x < r → eta ≤ u t x)
    (hgrad_lower : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      m ≤ (G.metric t).inner x
        (gradientFun (I := I) (G.metric t) rho x)
        (gradientFun (I := I) (G.metric t) rho x))
    (hheat_upper : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      heatOperatorWithDrift (I := I) G t (X t) rho x ≤ B)
    (hkappa : 0 < kappa) (hinit : R ≤ kappa * T ^ 2)
    (htime : R ≤ kappa * delta ^ 2)
    (halpha : 0 < alpha) (hdom : 2 * kappa * T + B ≤ alpha * m)
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  apply scalar_strong_maximum_principle_of_compact_sublevel_barrier (I := I)
    G hT X u hu_cont hu_nonneg hu_time hu_mdiff hu_grad hu_super
    hrho hrho_nonneg hR hdelta heta hlocal
  · exact (isClosed_le hrho.continuous continuous_const).isCompact
  · exact hgrad_lower
  · exact hheat_upper
  · exact hkappa
  · exact hinit
  · exact htime
  · exact halpha
  · exact hdom
  · exact hy

theorem scalar_strong_maximum_principle_time_dependent_metric_of_barrier
    [I.Boundaryless]
    [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        laplacianAt (I := I) G t (u t) x)
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta m B kappa alpha : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
      rho x < r → eta ≤ u t x)
    (hgrad_lower : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      m ≤ (G.metric t).inner x
        (gradientFun (I := I) (G.metric t) rho x)
        (gradientFun (I := I) (G.metric t) rho x))
    (hlaplacian_upper : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      r ≤ rho x → rho x ≤ R → laplacianAt (I := I) G t rho x ≤ B)
    (hkappa : 0 < kappa) (hinit : R ≤ kappa * T ^ 2)
    (htime : R ≤ kappa * delta ^ 2)
    (halpha : 0 < alpha) (hdom : 2 * kappa * T + B ≤ alpha * m)
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  let X : Real → (x : M) → TangentSpace I x := fun _ x => 0
  have hu_super' : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x := by
    intro t ht htpos x
    simpa [parabolicOperatorWithDrift, heatOperatorWithDrift, driftTerm, X]
      using hu_super t ht htpos x
  have hheat_upper : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      heatOperatorWithDrift (I := I) G t (X t) rho x ≤ B := by
    intro t ht htpos x hxr hxR
    simpa [heatOperatorWithDrift, driftTerm, X]
      using hlaplacian_upper t ht htpos x hxr hxR
  exact scalar_strong_maximum_principle_of_barrier (I := I)
    G hT X u hu_cont hu_nonneg hu_time hu_mdiff hu_grad hu_super'
    hrho hrho_nonneg hR hdelta heta hlocal hgrad_lower hheat_upper
    hkappa hinit htime halpha hdom hy

theorem scalar_strong_maximum_principle_fixed_metric_of_compact_sublevel_barrier
    [I.Boundaryless]
    [T2Space M]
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
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
      rho x < r → eta ≤ u t x)
    (hcompact : IsCompact {x : M | rho x ≤ R})
    (hgrad_ne : ∀ x : M, r ≤ rho x → rho x ≤ R →
      gradientFun (I := I) g rho x ≠ 0)
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  let K : Set M := {x : M | r ≤ rho x ∧ rho x ≤ R}
  let q : M → Real := fun x => g.inner x
    (gradientFun (I := I) g rho x) (gradientFun (I := I) g rho x)
  let ell : M → Real := fun x => |ΔG (I := I) g ⟨rho, hrho⟩ x|
  have hKcompact : IsCompact K := by
    apply hcompact.of_isClosed_subset
      ((isClosed_le continuous_const hrho.continuous).inter
        (isClosed_le hrho.continuous continuous_const))
    intro x hx
    exact hx.2
  have hq_cont : Continuous q := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hgrad : ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
        (T% fun y : M => gradientFun (I := I) g rho y) x :=
      (gradientFun_smooth (I := I) g hrho).contMDiffAt
    exact (CovariantDerivative.metric_inner_contMDiffAt
      (I := I) g hgrad hgrad le_rfl).continuousAt
  have hell_cont : Continuous ell := by
    exact continuous_abs.comp (Δ_g_contMDiff (I := I) g ⟨rho, hrho⟩).continuous
  have hbounds : ∃ m B : Real, 0 < m ∧ 0 ≤ B ∧
      (∀ x ∈ K, m ≤ q x) ∧ (∀ x ∈ K, ell x ≤ B) := by
    by_cases hKne : K.Nonempty
    · obtain ⟨xm, hxm, hxmin⟩ := hKcompact.exists_isMinOn
        (by simpa [K] using hKne) hq_cont.continuousOn
      obtain ⟨xB, hxB, hxBmax⟩ := hKcompact.exists_isMaxOn
        (by simpa [K] using hKne) hell_cont.continuousOn
      have hqm_pos : 0 < q xm := by
        exact g.pos xm _ (hgrad_ne xm hxm.1 hxm.2)
      refine ⟨q xm, ell xB, hqm_pos, abs_nonneg _, ?_, ?_⟩
      · intro x hx
        exact hxmin (by simpa [K] using hx)
      · intro x hx
        exact hxBmax (by simpa [K] using hx)
    · refine ⟨1, 0, zero_lt_one, le_rfl, ?_, ?_⟩
      · intro x hx
        exact (hKne ⟨x, hx⟩).elim
      · intro x hx
        exact (hKne ⟨x, hx⟩).elim
  obtain ⟨m, B, hm, hB, hgrad_bound, hlap_bound⟩ := hbounds
  let kappa : Real := max (R / T ^ 2) (R / delta ^ 2) + 1
  have hT_sq : 0 < T ^ 2 := sq_pos_of_pos hT
  have hdelta_sq : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  have hkappa : 0 < kappa := by
    have hratio : 0 < R / T ^ 2 := div_pos hR hT_sq
    dsimp [kappa]
    linarith [le_max_left (R / T ^ 2) (R / delta ^ 2)]
  have hinit : R ≤ kappa * T ^ 2 := by
    have hratio : R / T ^ 2 < kappa := by
      dsimp [kappa]
      linarith [le_max_left (R / T ^ 2) (R / delta ^ 2)]
    exact (le_of_lt ((div_lt_iff₀ hT_sq).mp hratio))
  have htime : R ≤ kappa * delta ^ 2 := by
    have hratio : R / delta ^ 2 < kappa := by
      dsimp [kappa]
      linarith [le_max_right (R / T ^ 2) (R / delta ^ 2)]
    exact (le_of_lt ((div_lt_iff₀ hdelta_sq).mp hratio))
  let alpha : Real := (2 * kappa * T + B) / m + 1
  have hnum_nonneg : 0 ≤ 2 * kappa * T + B := by
    positivity
  have halpha : 0 < alpha := by
    dsimp [alpha]
    have hquot : 0 ≤ (2 * kappa * T + B) / m :=
      div_nonneg hnum_nonneg hm.le
    linarith
  have hdom : 2 * kappa * T + B ≤ alpha * m := by
    have hlt : (2 * kappa * T + B) / m < alpha := by
      dsimp [alpha]
      linarith
    exact le_of_lt ((div_lt_iff₀ hm).mp hlt)
  let G := strongStaticMetricFamily (I := I) g
  have hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x := by
    intro t ht htpos x
    exact (hu_space t ht htpos).mdifferentiable (by simp) x
  have hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (u t) y) x := by
    intro t ht htpos x
    exact gradientFun_mdiffAt (I := I) g (hu_space t ht htpos) x
  have hu_super' : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T (fun _ _ => 0) u t x := by
    intro t ht htpos x
    have hlap := laplacianAt_eq_delta (I := I) G t
      (hu_space t ht htpos) rfl x
    unfold parabolicOperatorWithDrift heatOperatorWithDrift driftTerm
    rw [hlap]
    rw [show G.metric t = g from rfl]
    have hzero : g.inner x ((fun _ _ => 0) t x) (gradientAt G t (u t) x) = 0 := by
      simp only [map_zero, zero_apply]
    rw [hzero, add_zero]
    exact hu_super t ht htpos x
  apply scalar_strong_maximum_principle_of_compact_sublevel_barrier (I := I)
    G hT (fun _ _ => 0) u hu_cont hu_nonneg hu_time hu_mdiff hu_grad
    hu_super' hrho hrho_nonneg hR hdelta heta hlocal hcompact
    (m := m) (B := B) (kappa := kappa) (alpha := alpha)
  · intro t ht htpos x hxr hxR
    exact hgrad_bound x (by exact ⟨hxr, hxR⟩)
  · intro t ht htpos x hxr hxR
    have hlap := laplacianAt_eq_delta (I := I) G t hrho rfl x
    have habs := hlap_bound x (by exact ⟨hxr, hxR⟩)
    unfold heatOperatorWithDrift driftTerm
    rw [hlap]
    rw [show G.metric t = g from rfl]
    have hzero : g.inner x ((fun _ => 0) x) (gradientAt G t rho x) = 0 := by
      simp only [map_zero, zero_apply]
    rw [hzero, add_zero]
    exact le_trans (le_abs_self _) habs
  · exact hkappa
  · exact hinit
  · exact htime
  · exact halpha
  · exact hdom
  · exact hy

theorem scalar_strong_maximum_principle_fixed_metric_of_barrier
    [I.Boundaryless]
    [T2Space M] [CompactSpace M]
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
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
      rho x < r → eta ≤ u t x)
    (hgrad_ne : ∀ x : M, r ≤ rho x → rho x ≤ R →
      gradientFun (I := I) g rho x ≠ 0)
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  apply scalar_strong_maximum_principle_fixed_metric_of_compact_sublevel_barrier
    (I := I) g hT u hu_cont hu_nonneg hu_time hu_space hu_super
    hrho hrho_nonneg hR hdelta heta hlocal
  · exact (isClosed_le hrho.continuous continuous_const).isCompact
  · exact hgrad_ne
  · exact hy

theorem scalar_strong_maximum_principle_fixed_metric_with_drift_of_compact_sublevel_barrier
    [I.Boundaryless]
    [T2Space M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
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
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (u t) x)))
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta m B kappa alpha : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
      rho x < r → eta ≤ u t x)
    (hcompact : IsCompact {x : M | rho x ≤ R})
    (hgrad_lower : ∀ x : M, r ≤ rho x → rho x ≤ R →
      m ≤ g.inner x (gradientFun (I := I) g rho x)
        (gradientFun (I := I) g rho x))
    (hheat_upper : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      ΔG (I := I) g ⟨rho, hrho⟩ x +
        g.inner x (X t x) (gradientFun (I := I) g rho x) ≤ B)
    (hkappa : 0 < kappa) (hinit : R ≤ kappa * T ^ 2)
    (htime : R ≤ kappa * delta ^ 2)
    (halpha : 0 < alpha) (hdom : 2 * kappa * T + B ≤ alpha * m)
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  let G := strongStaticMetricFamily (I := I) g
  have hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x := by
    intro t ht htpos x
    exact (hu_space t ht htpos).mdifferentiable (by simp) x
  have hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x := by
    intro t ht htpos x
    exact gradientFun_mdiffAt (I := I) g (hu_space t ht htpos) x
  have hu_super' : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x := by
    intro t ht htpos x
    have hlap := laplacianAt_eq_delta (I := I) G t
      (hu_space t ht htpos) rfl x
    unfold parabolicOperatorWithDrift heatOperatorWithDrift driftTerm gradientAt
    rw [hlap]
    rw [show G.metric t = g from rfl]
    exact hu_super t ht htpos x
  apply scalar_strong_maximum_principle_of_compact_sublevel_barrier (I := I)
    G hT X u hu_cont hu_nonneg hu_time hu_mdiff hu_grad hu_super'
    hrho hrho_nonneg hR hdelta heta hlocal hcompact
    (m := m) (B := B) (kappa := kappa) (alpha := alpha)
  · intro t ht htpos x hxr hxR
    exact hgrad_lower x hxr hxR
  · intro t ht htpos x hxr hxR
    have hlap := laplacianAt_eq_delta (I := I) G t hrho rfl x
    unfold heatOperatorWithDrift driftTerm gradientAt
    rw [hlap]
    exact hheat_upper t ht htpos x hxr hxR
  · exact hkappa
  · exact hinit
  · exact htime
  · exact halpha
  · exact hdom
  · exact hy

theorem scalar_strong_maximum_principle_fixed_metric_with_drift_of_barrier
    [I.Boundaryless]
    [T2Space M] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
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
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (u t) x)))
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta m B kappa alpha : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
      rho x < r → eta ≤ u t x)
    (hgrad_lower : ∀ x : M, r ≤ rho x → rho x ≤ R →
      m ≤ g.inner x (gradientFun (I := I) g rho x)
        (gradientFun (I := I) g rho x))
    (hheat_upper : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      ΔG (I := I) g ⟨rho, hrho⟩ x +
        g.inner x (X t x) (gradientFun (I := I) g rho x) ≤ B)
    (hkappa : 0 < kappa) (hinit : R ≤ kappa * T ^ 2)
    (htime : R ≤ kappa * delta ^ 2)
    (halpha : 0 < alpha) (hdom : 2 * kappa * T + B ≤ alpha * m)
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  apply scalar_strong_maximum_principle_fixed_metric_with_drift_of_compact_sublevel_barrier
    (I := I) g hT X u hu_cont hu_nonneg hu_time hu_space hu_super
    hrho hrho_nonneg hR hdelta heta hlocal
  · exact (isClosed_le hrho.continuous continuous_const).isCompact
  · exact hgrad_lower
  · exact hheat_upper
  · exact hkappa
  · exact hinit
  · exact htime
  · exact halpha
  · exact hdom
  · exact hy

theorem scalar_strong_maximum_principle_with_potential_of_barrier
    [I.Boundaryless]
    [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (V : Real → M → Real) (L : Real)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x -
        V t x * u t x)
    (hV_lower : ∀ t ∈ Set.Icc 0 T, ∀ x : M, L ≤ V t x)
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta m B kappa alpha : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
      rho x < r → eta ≤ u t x)
    (hgrad_lower : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      m ≤ (G.metric t).inner x
        (gradientFun (I := I) (G.metric t) rho x)
        (gradientFun (I := I) (G.metric t) rho x))
    (hheat_upper : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      heatOperatorWithDrift (I := I) G t (X t) rho x ≤ B)
    (hkappa : 0 < kappa) (hinit : R ≤ kappa * T ^ 2)
    (htime : R ≤ kappa * delta ^ 2)
    (halpha : 0 < alpha) (hdom : 2 * kappa * T + B ≤ alpha * m)
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  let z : Real → M → Real := fun t x => Real.exp (-L * t) * u t x
  have hz_cont : ContinuousOn (fun p : Real × M => z p.1 p.2)
      (spacetimeSlab (M := M) T) := by
    have hscale : Continuous (fun p : Real × M => Real.exp (-L * p.1)) := by
      exact Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    exact hscale.continuousOn.mul hu_cont
  have hz_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ z t x := by
    intro t ht x
    exact mul_nonneg (Real.exp_pos _).le (hu_nonneg t ht x)
  have hscale_time : ∀ t : Real,
      DifferentiableWithinAt Real (fun s => Real.exp (-L * s))
        (Set.Icc 0 T) t := by
    intro t
    exact ((Real.hasDerivAt_exp (-L * t)).comp t
      ((hasDerivAt_id t).const_mul (-L))).differentiableAt.differentiableWithinAt
  have hz_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => z s x) (Set.Icc 0 T) t := by
    intro t ht htpos x
    exact (hscale_time t).mul (hu_time t ht htpos x)
  have hz_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (z t) x := by
    intro t ht htpos x
    exact (hu_mdiff t ht htpos x).const_smul (Real.exp (-L * t))
  have hz_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (z t) y) x := by
    intro t ht htpos x
    have heq :
        (T% fun y : M => gradientFun (I := I) (G.metric t) (z t) y) =
          (T% fun y : M => Real.exp (-L * t) •
            gradientFun (I := I) (G.metric t) (u t) y) := by
      funext y
      apply congrArg (fun q =>
        (⟨y, q⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      change gradientFun (I := I) (G.metric t)
        (Real.exp (-L * t) • u t) y = _
      exact gradientFun_const_smul (I := I) (G.metric t)
        (Real.exp (-L * t)) (hu_mdiff t ht htpos y)
    rw [heq]
    exact mdifferentiableAt_const.smul_section (hu_grad t ht htpos x)
  have hz_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X z t x := by
    intro t ht htpos x
    have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t :=
      (uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht
    have hident := parabolic_exp_rescale_identity (I := I)
      G T L X u t huniq (hu_mdiff t ht htpos) x
      (hu_grad t ht htpos x) (hu_time t ht htpos x) (hscale_time t)
    have hVu : 0 ≤ (V t x - L) * u t x :=
      mul_nonneg (sub_nonneg.mpr (hV_lower t ht x)) (hu_nonneg t ht x)
    have hbase : 0 ≤
        parabolicOperatorWithDrift (I := I) G T X u t x - L * u t x := by
      linarith [hu_super t ht htpos x]
    change 0 ≤ parabolicOperatorWithDrift (I := I) G T X
      (fun s y => Real.exp (-L * s) * u s y) t x
    rw [hident]
    exact mul_nonneg (Real.exp_pos _).le hbase
  let eta' : Real := Real.exp (-|L| * T) * eta
  have heta' : 0 < eta' := mul_pos (Real.exp_pos _) heta
  have hlocal' : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
      rho x < r → eta' ≤ z t x := by
    intro t ht htnear x hxr
    have hLt : L * t ≤ |L| * T := by
      calc
        L * t ≤ |L| * t :=
          mul_le_mul_of_nonneg_right (le_abs_self L) ht.1
        _ ≤ |L| * T :=
          mul_le_mul_of_nonneg_left ht.2 (abs_nonneg L)
    have hscale : Real.exp (-|L| * T) ≤ Real.exp (-L * t) :=
      Real.exp_le_exp.mpr (by linarith)
    have hu_eta := hlocal t ht htnear x hxr
    exact mul_le_mul hscale hu_eta heta.le (Real.exp_pos _).le
  have hz_pos := scalar_strong_maximum_principle_of_barrier (I := I)
    G hT X z hz_cont hz_nonneg hz_time hz_mdiff hz_grad hz_super
    hrho hrho_nonneg hR hdelta heta' hlocal'
    hgrad_lower hheat_upper hkappa hinit htime halpha hdom hy
  have hscale_pos : 0 < Real.exp (-L * T) := Real.exp_pos _
  change 0 < Real.exp (-L * T) * u T y at hz_pos
  exact ((mul_pos_iff.mp hz_pos).resolve_right
    (fun h => (not_lt_of_ge hscale_pos.le h.1).elim)).2

end

end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Barrier.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Strong.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric (metric_inner_cauchy_schwarz_sq)


set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private abbrev StrongEuclidean := EuclideanSpace Real (Fin (Module.finrank Real E))

private def strongChartRadiusSq (a c x : M) : Real :=
  ‖(toEuclidean (E := E)) (extChartAt I a x - extChartAt I a c)‖ ^ 2

private theorem strongChartRadiusSq_contMDiffOn
    (a c : M) :
    ContMDiffOn I 𝓘(Real, Real) ∞ (strongChartRadiusSq (I := I) a c)
      (chartAt H a).source := by
  unfold strongChartRadiusSq
  intro x hx
  have hq : ContDiff Real ∞
      (fun z : E => ‖(toEuclidean (E := E)) (z - extChartAt I a c)‖ ^ 2) := by
    exact ((toEuclidean (E := E)).contDiff.comp
      (contDiff_id.sub contDiff_const)).norm_sq Real
  rw [show (fun x : M =>
      ‖(toEuclidean (E := E)) (extChartAt I a x - extChartAt I a c)‖ ^ 2) =
        (fun z : E => ‖(toEuclidean (E := E)) (z - extChartAt I a c)‖ ^ 2) ∘
          extChartAt I a by
    funext y
    rfl]
  exact (hq.contMDiff.contMDiffAt.comp x
    (((contMDiffOn_extChartAt (I := I) (x := a)) x hx).contMDiffAt
      ((chartAt H a).open_source.mem_nhds hx))).contMDiffWithinAt

private def strongPropagationRadius
    {a : M} (b : SmoothBumpFunction I a) (c : M) (Q : Real) (x : M) : Real :=
  b x * strongChartRadiusSq (I := I) a c x + Q * (1 - b x)

private def globalStrongStaticMetricFamily
    (g : SmoothRiemannianMetric I M) :
    MetricConnectionFamily (I := I) (M := M) Real where
  metric := fun _ => g
  connection := fun _ => LeviCivita (I := I) g
  metricCompatible := by
    intro t
    simpa [LeviCivita] using
      (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g)

private def shiftedStrongMetricFamily
    (G : MetricConnectionFamily (I := I) (M := M) Real) (a : Real) :
    MetricConnectionFamily (I := I) (M := M) Real where
  metric := fun s => G.metric (a + s)
  connection := fun s => G.connection (a + s)
  metricCompatible := fun s => G.metricCompatible (a + s)

omit [FiniteDimensional Real E] in
@[simp] private theorem shiftedStrongMetricFamily_metric
    (G : MetricConnectionFamily (I := I) (M := M) Real) (a s : Real) :
    (shiftedStrongMetricFamily G a).metric s = G.metric (a + s) := by
  rfl

omit [FiniteDimensional Real E] in
@[simp] private theorem shiftedStrongMetricFamily_connection
    (G : MetricConnectionFamily (I := I) (M := M) Real) (a s : Real) :
    (shiftedStrongMetricFamily G a).connection s = G.connection (a + s) := by
  rfl

@[simp] private theorem globalStrongStaticMetricFamily_metric
    (g : SmoothRiemannianMetric I M) (t : Real) :
    (globalStrongStaticMetricFamily (I := I) g).metric t = g := by
  rfl

private theorem globalStrongStaticMetricFamily_parabolicOperator
    [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) (T : Real)
    (X : Real → (x : M) → TangentSpace I x)
    (f : Real → M → Real) {t : Real}
    (hf : ContMDiff I 𝓘(Real, Real) ∞ (f t)) (x : M) :
    parabolicOperatorWithDrift (I := I) (globalStrongStaticMetricFamily (I := I) g)
        T X f t x =
      derivWithin (fun s => f s x) (Set.Icc 0 T) t -
        (ΔG (I := I) g ⟨f t, hf⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (f t) x)) := by
  have hlapAt := laplacianAt_eq_delta (I := I)
    (globalStrongStaticMetricFamily (I := I) g) t hf rfl x
  unfold parabolicOperatorWithDrift heatOperatorWithDrift driftTerm gradientAt
  rw [hlapAt]
  rfl

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
private theorem vadd_Icc_eq_Icc (a T : Real) :
    a +ᵥ Set.Icc (0 : Real) (T - a) = Set.Icc a T := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    constructor <;> dsimp <;> linarith [hs.1, hs.2]
  · intro ht
    refine ⟨t - a, ?_, by simp⟩
    constructor <;> linarith [ht.1, ht.2]

private theorem strongPropagationRadius_contMDiff [T2Space M]
    {a c : M} (b : SmoothBumpFunction I a)
    (Q : Real) :
    ContMDiff I 𝓘(Real, Real) ∞ (strongPropagationRadius (I := I) b c Q) := by
  unfold strongPropagationRadius
  have hfirst : ContMDiff I 𝓘(Real, Real) ∞
      (fun x => b x * strongChartRadiusSq (I := I) a c x) := by
    simpa only [smul_eq_mul] using
      b.contMDiff_smul (strongChartRadiusSq_contMDiffOn (I := I) a c)
  exact hfirst.add (contMDiff_const.mul (contMDiff_const.sub b.contMDiff))

omit [IsManifold I ∞ M] in
private theorem strongPropagationRadius_nonneg
    {a c : M} (b : SmoothBumpFunction I a) {Q : Real} (hQ : 0 ≤ Q) (x : M) :
    0 ≤ strongPropagationRadius (I := I) b c Q x := by
  exact add_nonneg
    (mul_nonneg b.nonneg (sq_nonneg _))
    (mul_nonneg hQ (sub_nonneg.mpr b.le_one))

omit [IsManifold I ∞ M] in
private theorem strongPropagationRadius_pos_of_ne
    {a c : M} (b : SmoothBumpFunction I a)
    (hc : c ∈ (chartAt H a).source) {Q : Real} (hQ : 0 < Q)
    {x : M} (hxc : x ≠ c) :
    0 < strongPropagationRadius (I := I) b c Q x := by
  by_cases hb : b x = 0
  · simp [strongPropagationRadius, hb, hQ]
  · have hbx : 0 < b x := lt_of_le_of_ne b.nonneg (Ne.symm hb)
    have hx : x ∈ (chartAt H a).source := by
      apply b.support_subset_source
      simpa [Function.mem_support] using hb
    have hchart : extChartAt I a x ≠ extChartAt I a c := by
      intro heq
      apply hxc
      have := congrArg (extChartAt I a).symm heq
      rw [(extChartAt I a).left_inv
          (show x ∈ (extChartAt I a).source by simpa [extChartAt_source] using hx),
        (extChartAt I a).left_inv
          (show c ∈ (extChartAt I a).source by simpa [extChartAt_source] using hc)] at this
      exact this
    have hq : 0 < strongChartRadiusSq (I := I) a c x := by
      unfold strongChartRadiusSq
      have hsub : extChartAt I a x - extChartAt I a c ≠ 0 :=
        sub_ne_zero.mpr hchart
      have heucl : (toEuclidean (E := E))
          (extChartAt I a x - extChartAt I a c) ≠ 0 := by
        simpa using (toEuclidean (E := E)).injective.ne hsub
      positivity
    unfold strongPropagationRadius
    exact add_pos_of_pos_of_nonneg (mul_pos hbx hq)
      (mul_nonneg hQ.le (sub_nonneg.mpr b.le_one))

private theorem exists_strongPropagationRadius_sublevel_subset
    [T2Space M]
    {a c : M} (b : SmoothBumpFunction I a)
    (hc : c ∈ (chartAt H a).source) {Q : Real} (hQ : 0 < Q)
    {V : Set M} (hV : V ∈ nhds c) :
    ∃ r : Real, 0 < r ∧
      {x | strongPropagationRadius (I := I) b c Q x < r} ⊆ V := by
  rcases mem_nhds_iff.mp hV with ⟨U, hUV, hUopen, hcU⟩
  let K : Set M := Uᶜ ∩ tsupport b
  have hKcompact : IsCompact K := by
    apply b.hasCompactSupport.of_isClosed_subset
      (hUopen.isClosed_compl.inter isClosed_closure)
    exact inter_subset_right
  by_cases hK : K.Nonempty
  · obtain ⟨x0, hx0, hx0min⟩ := hKcompact.exists_isMinOn hK
      (strongPropagationRadius_contMDiff (I := I) (c := c) b Q).continuous.continuousOn
    have hx0c : x0 ≠ c := by
      intro heq
      subst x0
      exact hx0.1 hcU
    have hx0pos : 0 < strongPropagationRadius (I := I) b c Q x0 :=
      strongPropagationRadius_pos_of_ne (I := I) b hc hQ hx0c
    refine ⟨min (strongPropagationRadius (I := I) b c Q x0) Q / 2,
      div_pos (lt_min hx0pos hQ) two_pos, ?_⟩
    intro x hx
    change strongPropagationRadius (I := I) b c Q x <
      min (strongPropagationRadius (I := I) b c Q x0) Q / 2 at hx
    apply hUV
    by_contra hxU
    by_cases hb : x ∈ tsupport b
    · have hmin := hx0min (show x ∈ K from ⟨by simpa using hxU, hb⟩)
      change strongPropagationRadius (I := I) b c Q x0 ≤
        strongPropagationRadius (I := I) b c Q x at hmin
      linarith [min_le_left (strongPropagationRadius (I := I) b c Q x0) Q]
    · have hbx : b x = 0 := by
        by_contra hbx
        apply hb
        apply subset_closure
        simpa only [Function.mem_support] using hbx
      have hrho : strongPropagationRadius (I := I) b c Q x = Q := by
        simp [strongPropagationRadius, hbx]
      rw [hrho] at hx
      linarith [min_le_right (strongPropagationRadius (I := I) b c Q x0) Q]
  · refine ⟨Q / 2, half_pos hQ, ?_⟩
    intro x hx
    change strongPropagationRadius (I := I) b c Q x < Q / 2 at hx
    apply hUV
    by_contra hxU
    have hb : x ∉ tsupport b := by
      intro hb
      exact hK ⟨x, ⟨by simpa using hxU, hb⟩⟩
    have hbx : b x = 0 := by
      by_contra hbx
      apply hb
      apply subset_closure
      simpa only [Function.mem_support] using hbx
    have hrho : strongPropagationRadius (I := I) b c Q x = Q := by
      simp [strongPropagationRadius, hbx]
    rw [hrho] at hx
    linarith

omit [IsManifold I ∞ M] in
private theorem strongPropagationRadius_lt_imp
    {a c x : M} (b : SmoothBumpFunction I a) {Q R : Real}
    (hRQ : R < Q) (h : strongPropagationRadius (I := I) b c Q x < R) :
    0 < b x ∧ strongChartRadiusSq (I := I) a c x < Q := by
  have hb0 := b.nonneg (x := x)
  unfold strongPropagationRadius at h
  have hfactor : b x * (strongChartRadiusSq (I := I) a c x - Q) < 0 := by
    nlinarith
  have hbne : b x ≠ 0 := by
    intro hb
    rw [hb, zero_mul] at hfactor
    exact (lt_irrefl 0) hfactor
  have hbpos : 0 < b x := lt_of_le_of_ne hb0 (Ne.symm hbne)
  rcases (mul_neg_iff.mp hfactor) with hcase | hcase
  · exact ⟨hbpos, by linarith [hcase.2]⟩
  · exact (not_lt_of_ge hb0 hcase.1).elim

omit [IsManifold I ∞ M] in
private theorem strongPropagationRadius_eventuallyEq
    {a c x : M} (b : SmoothBumpFunction I a)
    (hx : x ∈ (chartAt H a).source)
    (hd : dist (extChartAt I a x) (extChartAt I a a) < b.rIn)
    (Q : Real) :
    EventuallyEq (nhds x) (strongPropagationRadius (I := I) b c Q)
      (strongChartRadiusSq (I := I) a c) := by
  filter_upwards [b.eventuallyEq_one_of_dist_lt hx hd] with y hy
  simp [strongPropagationRadius, hy]

private theorem fderiv_chartRadiusSq_apply_self (z z0 : E) :
    fderiv Real
        (fun w : E => ‖(toEuclidean (E := E)) (w - z0)‖ ^ 2) z (z - z0) =
      2 * ‖(toEuclidean (E := E)) (z - z0)‖ ^ 2 := by
  have h := (((toEuclidean (E := E)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const z0))).norm_sq
  change fderiv Real
      (fun x => ‖((toEuclidean (E := E) : E → StrongEuclidean) ∘
        fun y => id y - z0) x‖ ^ 2) z (z - z0) = _
  rw [h.fderiv]
  simp only [id_eq, Function.comp_apply, map_sub, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.sub_comp, FunLike.coe_smul,
    FunLike.coe_sub, ContinuousLinearMap.coe_comp, coe_innerSL_apply,
    ContinuousLinearEquiv.coe_coe, Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm ((toEuclidean (E := E)) z0) ((toEuclidean (E := E)) z)]
  rw [norm_sub_sq_real]
  rw [real_inner_comm ((toEuclidean (E := E)) z0) ((toEuclidean (E := E)) z)]
  ring

private theorem strongChartRadiusSq_mfderiv_ne_zero
    {a c x : M} (hc : c ∈ (chartAt H a).source)
    (hx : x ∈ (chartAt H a).source) (hxc : x ≠ c) :
    mfderiv I 𝓘(Real, Real) (strongChartRadiusSq (I := I) a c) x ≠ 0 := by
  let z : E := extChartAt I a x
  let z0 : E := extChartAt I a c
  let q : E → Real := fun w => ‖(toEuclidean (E := E)) (w - z0)‖ ^ 2
  have hq : MDifferentiableAt 𝓘(Real, E) 𝓘(Real, Real) q z := by
    have hqcd : ContMDiff 𝓘(Real, E) 𝓘(Real, Real) ∞ q :=
      (((toEuclidean (E := E)).contDiff.comp
        (contDiff_id.sub contDiff_const)).norm_sq Real).contMDiff
    exact hqcd.mdifferentiable (by simp) z
  have hchart : MDifferentiableAt I 𝓘(Real, E) (extChartAt I a) x :=
    mdifferentiableAt_extChartAt (I := I) hx
  have hfun : strongChartRadiusSq (I := I) a c = q ∘ extChartAt I a := by
    funext y
    rfl
  have hcomp :
      mvfderiv I (strongChartRadiusSq (I := I) a c) x =
        (mvfderiv 𝓘(Real, E) q z).comp
          (mfderiv I 𝓘(Real, E) (extChartAt I a) x) := by
    rw [hfun]
    exact mvfderiv_comp x hq hchart
  intro hzero
  have hmvzero : mvfderiv I (strongChartRadiusSq (I := I) a c) x = 0 := by
    simp [mvfderiv, hzero]
  let v : TangentSpace 𝓘(Real, E) z :=
    (NormedSpace.fromTangentSpace (𝕜 := Real) (E := E) z).symm (z - z0)
  have hinv := isInvertible_mfderiv_extChartAt (I := I)
    (show x ∈ (extChartAt I a).source by simpa [extChartAt_source] using hx)
  obtain ⟨w, hw⟩ := hinv.surjective v
  have happzero := congrArg
    (fun L : TangentSpace I x →L[Real] Real => L w) hmvzero
  rw [hcomp] at happzero
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at happzero
  rw [hw] at happzero
  have hz_ne : z ≠ z0 := by
    intro hz
    apply hxc
    have hs := congrArg (extChartAt I a).symm hz
    rw [(extChartAt I a).left_inv
      (show x ∈ (extChartAt I a).source by simpa [extChartAt_source] using hx),
      (extChartAt I a).left_inv
        (show c ∈ (extChartAt I a).source by simpa [extChartAt_source] using hc)] at hs
    exact hs
  have hL_ne : (toEuclidean (E := E)) (z - z0) ≠ 0 := by
    intro hL
    have hsub := (toEuclidean (E := E)).injective
      (show (toEuclidean (E := E)) (z - z0) =
        (toEuclidean (E := E)) 0 by simpa using hL)
    exact (sub_ne_zero.mpr hz_ne) hsub
  have happ := fderiv_chartRadiusSq_apply_self (E := E) z z0
  have happmv : mvfderiv 𝓘(Real, E) q z v =
      2 * ‖(toEuclidean (E := E)) (z - z0)‖ ^ 2 := by
    dsimp [v]
    simp only [mvfderiv, mfderiv_eq_fderiv]
    change fderiv Real q z (z - z0) =
      2 * ‖(toEuclidean (E := E)) (z - z0)‖ ^ 2
    simpa [q] using happ
  rw [happmv] at happzero
  have hpos : 0 < 2 * ‖(toEuclidean (E := E)) (z - z0)‖ ^ 2 := by
    positivity
  exact hpos.ne' happzero

private theorem strongPropagationRadius_gradient_ne_zero
    (g : SmoothRiemannianMetric I M) {a c x : M}
    (b : SmoothBumpFunction I a) (hc : c ∈ (chartAt H a).source)
    (hx : x ∈ (chartAt H a).source)
    (hd : dist (extChartAt I a x) (extChartAt I a a) < b.rIn)
    (hxc : x ≠ c) (Q : Real) :
    gradientFun (I := I) g (strongPropagationRadius (I := I) b c Q) x ≠ 0 := by
  have hev := strongPropagationRadius_eventuallyEq (I := I) (c := c) b hx hd Q
  have hmf : mfderiv I 𝓘(Real, Real)
      (strongPropagationRadius (I := I) b c Q) x ≠ 0 := by
    rw [hev.mfderiv_eq]
    exact strongChartRadiusSq_mfderiv_ne_zero (I := I) hc hx hxc
  intro hgrad
  apply hmf
  apply ContinuousLinearMap.ext
  intro v
  have hinner := inner_gradientFun (I := I) g
    (strongPropagationRadius (I := I) b c Q) x v
  rw [hgrad] at hinner
  apply (NormedSpace.fromTangentSpace
    (strongPropagationRadius (I := I) b c Q x)).injective
  simpa [mvfderiv] using hinner.symm

omit [IsManifold I ∞ M] in
private theorem strongChartRadiusSq_lt_imp_mem_core
    {a c x : M} (b : SmoothBumpFunction I a)
    (hc_dist : dist (extChartAt I a c) (extChartAt I a a) < b.rIn)
    (hq : strongChartRadiusSq (I := I) a c x <
      ((b.rIn - dist (extChartAt I a c) (extChartAt I a a)) /
        (2 * (‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1))) ^ 2) :
    dist (extChartAt I a x) (extChartAt I a a) < b.rIn := by
  let C : Real := ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1
  let s : Real :=
    (b.rIn - dist (extChartAt I a c) (extChartAt I a a)) / (2 * C)
  have hC : 0 < C := by
    dsimp [C]
    linarith [norm_nonneg
      (toEuclidean (E := E)).symm.toContinuousLinearMap]
  have hgap : 0 < b.rIn - dist (extChartAt I a c) (extChartAt I a a) :=
    sub_pos.mpr hc_dist
  have hs : 0 < s := by
    dsimp only [s]
    positivity
  have hxc_eucl : ‖(toEuclidean (E := E))
      (extChartAt I a x - extChartAt I a c)‖ < s := by
    apply (sq_lt_sq₀ (norm_nonneg _) hs.le).mp
    simpa only [strongChartRadiusSq, s, C] using hq
  have hxc : dist (extChartAt I a x) (extChartAt I a c) < C * s := by
    have hop := (toEuclidean (E := E)).symm.toContinuousLinearMap.le_opNorm
      ((toEuclidean (E := E)) (extChartAt I a x - extChartAt I a c))
    rw [dist_eq_norm]
    calc
      ‖extChartAt I a x - extChartAt I a c‖ ≤
          ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ *
            ‖(toEuclidean (E := E))
              (extChartAt I a x - extChartAt I a c)‖ := by
        simpa using hop
      _ < C * s := by
        apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        · dsimp [C]
          linarith [norm_nonneg
            (toEuclidean (E := E)).symm.toContinuousLinearMap]
        · exact hxc_eucl
        · exact (norm_nonneg _)
        · exact hC
  calc
    dist (extChartAt I a x) (extChartAt I a a) ≤
        dist (extChartAt I a x) (extChartAt I a c) +
          dist (extChartAt I a c) (extChartAt I a a) := dist_triangle _ _ _
    _ < C * s + dist (extChartAt I a c) (extChartAt I a a) :=
      by simpa [add_comm] using
        add_lt_add_right hxc (dist (extChartAt I a c) (extChartAt I a a))
    _ < b.rIn := by
      have hCs : C * s =
          (b.rIn - dist (extChartAt I a c) (extChartAt I a a)) / 2 := by
        dsimp [s]
        field_simp
      rw [hCs]
      nlinarith

private theorem exists_positive_terminal_cylinder
    {T : Real} (hT : 0 ≤ T) (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    {c : M} (hc : 0 < u T c) :
    ∃ delta eta : Real, 0 < delta ∧ 0 < eta ∧ ∃ V ∈ nhds c,
      ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x ∈ V, eta ≤ u t x := by
  let eta : Real := u T c / 2
  have heta : 0 < eta := by
    dsimp [eta]
    linarith
  have hp : (T, c) ∈ spacetimeSlab (M := M) T :=
    ⟨⟨hT, le_rfl⟩, Set.mem_univ c⟩
  have htarget : Set.Ioi eta ∈ nhds (u T c) := by
    exact Ioi_mem_nhds (by dsimp [eta]; linarith)
  have hpre : (fun p : Real × M => u p.1 p.2) ⁻¹' Set.Ioi eta ∈
      nhdsWithin (T, c) (spacetimeSlab (M := M) T) :=
    (hu_cont (T, c) hp).preimage_mem_nhdsWithin htarget
  change (fun p : Real × M => u p.1 p.2) ⁻¹' Set.Ioi eta ∈
      nhdsWithin (T, c) (Set.Icc 0 T ×ˢ Set.univ) at hpre
  rcases mem_nhdsWithin_prod_iff.mp hpre with ⟨U, hU, V, hV, hUV⟩
  rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨delta, hdelta, hball⟩
  have hV' : V ∈ nhds c := by simpa using hV
  refine ⟨delta, eta, hdelta, heta, V, hV', ?_⟩
  intro t ht htclose x hx
  have htball : t ∈ Metric.ball T delta := by
    change dist t T < delta
    rw [Real.dist_eq]
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith
  have htU : t ∈ U := hball ⟨htball, ht⟩
  have htx : (t, x) ∈ U ×ˢ V := ⟨htU, hx⟩
  have hpos := hUV htx
  exact le_of_lt hpos

private theorem fixed_metric_spatial_zero_drift
    [I.Boundaryless]
    [T2Space M] [ConnectedSpace M]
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
    {c : M} (hc : 0 < u T c) (y : M) :
    0 < u T y := by
  let P : Set M := {x | 0 < u T x}
  have hTs : T ∈ Set.Icc (0 : Real) T := ⟨hT.le, le_rfl⟩
  have hPopen : IsOpen P := by
    exact isOpen_lt continuous_const (hu_space T hTs hT).continuous
  have hPclosed : IsClosed P := by
    rw [← closure_subset_iff_isClosed]
    intro a ha
    by_cases haP : a ∈ P
    · exact haP
    let b : SmoothBumpFunction I a := Classical.choice inferInstance
    let C : Real :=
      ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1
    have hC : 0 < C := by
      dsimp [C]
      linarith [norm_nonneg
        (toEuclidean (E := E)).symm.toContinuousLinearMap]
    let S : Set E :=
      Metric.ball (extChartAt I a a) (b.rIn / 2) ∩
        {z | ‖(toEuclidean (E := E)) (z - extChartAt I a a)‖ <
          b.rIn / (4 * C)}
    have hSopen : IsOpen S := by
      exact Metric.isOpen_ball.inter (isOpen_lt (by fun_prop) (by fun_prop))
    have haS : extChartAt I a a ∈ S := by
      constructor
      · change dist (extChartAt I a a) (extChartAt I a a) < b.rIn / 2
        rw [dist_self]
        exact half_pos b.rIn_pos
      · change ‖(toEuclidean (E := E))
          (extChartAt I a a - extChartAt I a a)‖ < b.rIn / (4 * C)
        rw [sub_self, map_zero, norm_zero]
        exact div_pos b.rIn_pos (mul_pos (by norm_num) hC)
    let U : Set M := (chartAt H a).source ∩ extChartAt I a ⁻¹' S
    have hUopen : IsOpen U := isOpen_extChartAt_preimage a hSopen
    have haU : a ∈ U := ⟨mem_chart_source H a, haS⟩
    obtain ⟨c, hcU, hcP⟩ := (mem_closure_iff.mp ha) U hUopen haU
    have hcsource : c ∈ (chartAt H a).source := hcU.1
    have hc_dist_half :
        dist (extChartAt I a c) (extChartAt I a a) < b.rIn / 2 := hcU.2.1
    have hc_dist :
        dist (extChartAt I a c) (extChartAt I a a) < b.rIn := by
      linarith [b.rIn_pos]
    have hc_eucl_small :
        ‖(toEuclidean (E := E))
          (extChartAt I a c - extChartAt I a a)‖ < b.rIn / (4 * C) := hcU.2.2
    let s : Real :=
      (b.rIn - dist (extChartAt I a c) (extChartAt I a a)) / (2 * C)
    have hs : 0 < s := by
      dsimp [s]
      exact div_pos (sub_pos.mpr hc_dist) (mul_pos (by norm_num) hC)
    have hsmall_lt_s : b.rIn / (4 * C) < s := by
      have hden : 0 < 4 * C := mul_pos (by norm_num) hC
      calc
        b.rIn / (4 * C) <
            (2 * (b.rIn - dist (extChartAt I a c) (extChartAt I a a))) /
              (4 * C) := by
          apply (div_lt_div_iff₀ hden hden).mpr
          nlinarith [hc_dist_half]
        _ = s := by
          dsimp [s]
          field_simp
          ring
    have hc_eucl : ‖(toEuclidean (E := E))
        (extChartAt I a c - extChartAt I a a)‖ < s :=
      hc_eucl_small.trans hsmall_lt_s
    let Q : Real := s ^ 2
    have hQ : 0 < Q := sq_pos_of_pos hs
    have hqaQ : strongChartRadiusSq (I := I) a c a < Q := by
      apply (sq_lt_sq₀ (norm_nonneg _) hs.le).mpr
      change ‖(toEuclidean (E := E))
        (extChartAt I a a - extChartAt I a c)‖ < s
      simpa only [map_sub, norm_sub_rev] using hc_eucl
    obtain ⟨delta, eta, hdelta, heta, V, hV, hlocal⟩ :=
      exists_positive_terminal_cylinder (M := M) hT.le u hu_cont hcP
    obtain ⟨r, hr, hrV⟩ := exists_strongPropagationRadius_sublevel_subset (I := I)
      b hcsource hQ hV
    let rho : M → Real := strongPropagationRadius (I := I) b c Q
    have hrho : ContMDiff I 𝓘(Real, Real) ∞ rho :=
      strongPropagationRadius_contMDiff (I := I) b Q
    have hrho_nonneg : ∀ x : M, 0 ≤ rho x :=
      strongPropagationRadius_nonneg (I := I) b hQ.le
    have hbc : b c = 1 := b.one_of_dist_le hcsource hc_dist.le
    have hrhoc : rho c = 0 := by
      simp [rho, strongPropagationRadius, strongChartRadiusSq, hbc]
    have hrhoa : rho a = strongChartRadiusSq (I := I) a c a := by
      simp [rho, strongPropagationRadius]
    let R : Real := (rho a + Q) / 2
    have hrhoaR : rho a < R := by
      dsimp [R]
      rw [hrhoa]
      linarith
    have hRQ : R < Q := by
      dsimp [R]
      rw [hrhoa]
      linarith
    have hR : 0 < R := lt_of_le_of_lt (hrho_nonneg a) hrhoaR
    have hcompact : IsCompact {x : M | rho x ≤ R} := by
      apply b.hasCompactSupport.of_isClosed_subset
        (isClosed_le hrho.continuous continuous_const)
      intro x hx
      change rho x ≤ R at hx
      have hmidR : R < (R + Q) / 2 := by linarith
      have hmidQ : (R + Q) / 2 < Q := by linarith
      have hltmid : rho x < (R + Q) / 2 := hx.trans_lt hmidR
      have hrad := strongPropagationRadius_lt_imp (I := I) b hmidQ hltmid
      apply subset_closure
      exact hrad.1.ne'
    have hgrad : ∀ x : M, r ≤ rho x → rho x ≤ R →
        gradientFun (I := I) g rho x ≠ 0 := by
      intro x hxr hxR
      have hmidR : R < (R + Q) / 2 := by linarith
      have hmidQ : (R + Q) / 2 < Q := by linarith
      have hltmid : rho x < (R + Q) / 2 := hxR.trans_lt hmidR
      have hrad := strongPropagationRadius_lt_imp (I := I) b hmidQ hltmid
      have hbx : b x ≠ 0 := ne_of_gt hrad.1
      have hxsource : x ∈ (chartAt H a).source := by
        apply b.support_subset_source
        simpa [Function.mem_support] using hbx
      have hxcore :
          dist (extChartAt I a x) (extChartAt I a a) < b.rIn := by
        apply strongChartRadiusSq_lt_imp_mem_core (I := I) b hc_dist
        simpa [Q, s, C] using hrad.2
      have hxc : x ≠ c := by
        intro heq
        subst x
        rw [hrhoc] at hxr
        linarith
      exact strongPropagationRadius_gradient_ne_zero (I := I) g b hcsource
        hxsource hxcore hxc Q
    have hlocal' : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
        rho x < r → eta ≤ u t x := by
      intro t ht htnear x hxr
      exact hlocal t ht htnear x (hrV hxr)
    have hpos :=
      scalar_strong_maximum_principle_fixed_metric_of_compact_sublevel_barrier (I := I)
      g hT u hu_cont hu_nonneg hu_time hu_space hu_super hrho hrho_nonneg
      hR hdelta heta hlocal' hcompact hgrad hrhoaR
    exact (haP hpos).elim
  have hPuniv : P = Set.univ :=
    IsClopen.eq_univ ⟨hPclosed, hPopen⟩ ⟨c, hc⟩
  have hyP : y ∈ P := by rw [hPuniv]; exact Set.mem_univ y
  exact hyP

private theorem fixed_metric_lower_bound_from_positive_time
    [I.Boundaryless]
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {T a m : Real} (ha : 0 < a) (haT : a ≤ T)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_space : ∀ t ∈ Set.Icc 0 T, 0 < t →
      ContMDiff I 𝓘(Real, Real) ∞ (u t))
    (hu_super : ∀ (t : Real) (ht : t ∈ Set.Icc 0 T) (htpos : 0 < t)
      (x : M),
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x)
    (hinit : ∀ x : M, m ≤ u a x) :
    ∀ t ∈ Set.Icc a T, ∀ x : M, m ≤ u t x := by
  let S : Real := T - a
  have hS : 0 ≤ S := sub_nonneg.mpr haT
  let v : Real → M → Real := fun s x => u (a + s) x - m
  let G : MetricConnectionFamily (I := I) (M := M) Real :=
    globalStrongStaticMetricFamily (I := I) g
  have hshift : a +ᵥ Set.Icc (0 : Real) S = Set.Icc a T := by
    dsimp [S]
    exact vadd_Icc_eq_Icc (a := a) (T := T)
  have hsub : Set.Icc a T ⊆ Set.Icc (0 : Real) T := by
    intro t ht
    exact ⟨ha.le.trans ht.1, ht.2⟩
  have hv_cont : ContinuousOn (fun p : Real × M => v p.1 p.2)
      (spacetimeSlab (M := M) S) := by
    have hmap : Set.MapsTo (fun p : Real × M => (a + p.1, p.2))
        (spacetimeSlab (M := M) S) (spacetimeSlab (M := M) T) := by
      intro p hp
      exact ⟨⟨by linarith [ha, hp.1.1], by dsimp [S] at hp; linarith [hp.1.2]⟩,
        Set.mem_univ p.2⟩
    have hcomp := hu_cont.comp (by fun_prop) hmap
    rw [show (fun p : Real × M => v p.1 p.2) =
        ((fun p : Real × M => u p.1 p.2) ∘
          fun p : Real × M => (a + p.1, p.2)) - fun _ => m by
      funext p
      rfl]
    exact hcomp.sub continuous_const.continuousOn
  have hv0 : ∀ x : M, 0 ≤ v 0 x := by
    intro x
    simpa [v] using sub_nonneg.mpr (hinit x)
  have hv_time : ∀ s ∈ Set.Icc 0 S, 0 < s → ∀ x : M,
      DifferentiableWithinAt Real (fun q => v q x) (Set.Icc 0 S) s := by
    intro s hs hspos x
    have hq : a + s ∈ Set.Icc (0 : Real) T := by
      apply hsub
      rw [← hshift]
      exact ⟨s, hs, rfl⟩
    have hqpos : 0 < a + s := by linarith
    have hmap : Set.MapsTo (fun q : Real => a + q)
        (Set.Icc 0 S) (Set.Icc 0 T) := by
      intro q hq'
      apply hsub
      rw [← hshift]
      exact ⟨q, hq', rfl⟩
    have hcomp := (hu_time (a + s) hq hqpos x).comp s
      (by fun_prop) hmap
    simpa [v] using hcomp.sub_const m
  have hv_space : ∀ s ∈ Set.Icc 0 S, 0 < s →
      ContMDiff I 𝓘(Real, Real) ∞ (v s) := by
    intro s hs hspos
    have hq : a + s ∈ Set.Icc (0 : Real) T := by
      apply hsub
      rw [← hshift]
      exact ⟨s, hs, rfl⟩
    have hqpos : 0 < a + s := by linarith
    simpa [v] using (hu_space (a + s) hq hqpos).sub contMDiff_const
  have hv_mdiff : ∀ s ∈ Set.Icc 0 S, 0 < s → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (v s) x := by
    intro s hs hspos x
    exact (hv_space s hs hspos).mdifferentiable (by simp) x
  have hv_grad : ∀ s ∈ Set.Icc 0 S, 0 < s → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric s) (v s) y) x := by
    intro s hs hspos x
    simpa [G] using gradientFun_mdiffAt (I := I) g (hv_space s hs hspos) x
  have hv_super : ∀ s ∈ Set.Icc 0 S, 0 < s → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G S (fun _ _ => 0) v s x := by
    intro s hs hspos x
    have hq : a + s ∈ Set.Icc (0 : Real) T := by
      apply hsub
      rw [← hshift]
      exact ⟨s, hs, rfl⟩
    have hqpos : 0 < a + s := by linarith
    have hderiv_shift := derivWithin_comp_const_add
      (fun q : Real => u q x) a (Set.Icc 0 S) s
    rw [hshift] at hderiv_shift
    have haTlt : a < T := by
      dsimp [S] at hs
      linarith [hs.2, hspos]
    have hqaT : a + s ∈ Set.Icc a T := by
      rw [← hshift]
      exact ⟨s, hs, rfl⟩
    have hderiv_subset := derivWithin_subset hsub
      ((uniqueDiffOn_Icc haTlt).uniqueDiffWithinAt hqaT)
      (hu_time (a + s) hq hqpos x)
    have hderiv : derivWithin (fun q => v q x) (Set.Icc 0 S) s =
        derivWithin (fun q => u q x) (Set.Icc 0 T) (a + s) := by
      rw [show (fun q => v q x) =
          fun q => u (a + q) x - m from rfl]
      rw [derivWithin_sub_const]
      exact hderiv_shift.trans hderiv_subset
    have hheat := heatOperatorWithDrift_sub_const (I := I) G s
      (fun _ : M => 0) m
      (fun y => (hu_space (a + s) hq hqpos).mdifferentiable (by simp) y) x
    have hlapAt := laplacianAt_eq_delta (I := I) G s
      (hu_space (a + s) hq hqpos) rfl x
    unfold parabolicOperatorWithDrift
    rw [hderiv]
    change 0 ≤ derivWithin (fun q => u q x) (Set.Icc 0 T) (a + s) -
      heatOperatorWithDrift (I := I) G s (fun _ : M => 0) (v s) x
    rw [show heatOperatorWithDrift (I := I) G s (fun _ : M => 0) (v s) x =
        heatOperatorWithDrift (I := I) G s (fun _ : M => 0) (u (a + s)) x by
      simpa [v] using hheat]
    unfold heatOperatorWithDrift driftTerm
    rw [hlapAt]
    simpa [G] using hu_super (a + s) hq hqpos x
  have hv_nonneg := strict_barrier_positive_region (I := I) G S (fun _ _ => 0) v
    hv_cont hv0 hv_time hv_mdiff hv_grad
    (fun s hs hspos x _ => hv_super s hs hspos x)
  intro t ht x
  have hs : t - a ∈ Set.Icc (0 : Real) S := by
    dsimp [S]
    constructor <;> linarith [ht.1, ht.2]
  have hv := hv_nonneg (t - a) hs x
  simpa [v] using hv

private theorem exists_positive_time_of_initial_value
    {T : Real} (hT : 0 < T) (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    {x : M} (hx : 0 < u 0 x) :
    ∃ t ∈ Set.Ioc (0 : Real) T, 0 < u t x := by
  let eta : Real := u 0 x / 2
  have heta : 0 < eta := by dsimp [eta]; linarith
  have hcurve : ContinuousOn (fun t : Real => u t x) (Set.Icc 0 T) := by
    have hmap : Set.MapsTo (fun t : Real => (t, x)) (Set.Icc 0 T)
        (spacetimeSlab (M := M) T) := by
      intro t ht
      exact ⟨ht, Set.mem_univ x⟩
    rw [show (fun t : Real => u t x) =
        (fun p : Real × M => u p.1 p.2) ∘ fun t : Real => (t, x) by
      funext t
      rfl]
    exact hu_cont.comp (by fun_prop) hmap
  have htarget : Set.Ioi eta ∈ nhds (u 0 x) :=
    Ioi_mem_nhds (by dsimp [eta]; linarith)
  have hpre : (fun t : Real => u t x) ⁻¹' Set.Ioi eta ∈
      nhdsWithin 0 (Set.Icc 0 T) :=
    (hcurve 0 ⟨le_rfl, hT.le⟩).preimage_mem_nhdsWithin htarget
  rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨epsilon, hepsilon, hball⟩
  let t : Real := min (T / 2) (epsilon / 2)
  have ht : 0 < t := lt_min (half_pos hT) (half_pos hepsilon)
  have htT : t ≤ T := (min_le_left _ _).trans (half_le_self hT.le)
  have htball : t ∈ Metric.ball (0 : Real) epsilon := by
    change dist t 0 < epsilon
    rw [Real.dist_eq, sub_zero]
    rw [abs_of_nonneg ht.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hepsilon)
  have hpos := hball ⟨htball, ⟨ht.le, htT⟩⟩
  exact ⟨t, ⟨ht, htT⟩, heta.trans hpos⟩

private theorem scalar_strong_maximum_principle_fixed_metric_spatial_at
    [I.Boundaryless]
    [T2Space M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {T t : Real} (ht : 0 < t) (htT : t ≤ T)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ s ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u s x)
    (hu_time : ∀ s ∈ Set.Icc 0 T, 0 < s → ∀ x : M,
      DifferentiableWithinAt Real (fun q => u q x) (Set.Icc 0 T) s)
    (hu_space : ∀ s ∈ Set.Icc 0 T, 0 < s →
      ContMDiff I 𝓘(Real, Real) ∞ (u s))
    (hu_super : ∀ (s : Real) (hs : s ∈ Set.Icc 0 T) (hspos : 0 < s)
      (x : M),
      0 ≤ derivWithin (fun q => u q x) (Set.Icc 0 T) s -
        ΔG (I := I) g ⟨u s, hu_space s hs hspos⟩ x)
    {c : M} (hc : 0 < u t c) (y : M) :
    0 < u t y := by
  have hsub : Set.Icc (0 : Real) t ⊆ Set.Icc 0 T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans htT⟩
  have hu_time' : ∀ s ∈ Set.Icc 0 t, 0 < s → ∀ x : M,
      DifferentiableWithinAt Real (fun q => u q x) (Set.Icc 0 t) s := by
    intro s hs hspos x
    exact (hu_time s (hsub hs) hspos x).mono hsub
  have hu_space' : ∀ s ∈ Set.Icc 0 t, 0 < s →
      ContMDiff I 𝓘(Real, Real) ∞ (u s) := by
    intro s hs hspos
    exact hu_space s (hsub hs) hspos
  have hu_super' : ∀ (s : Real) (hs : s ∈ Set.Icc 0 t) (hspos : 0 < s)
      (x : M),
      0 ≤ derivWithin (fun q => u q x) (Set.Icc 0 t) s -
        ΔG (I := I) g ⟨u s, hu_space' s hs hspos⟩ x := by
    intro s hs hspos x
    have hderiv := derivWithin_subset hsub
      ((uniqueDiffOn_Icc ht).uniqueDiffWithinAt hs)
      (hu_time s (hsub hs) hspos x)
    rw [hderiv]
    exact hu_super s (hsub hs) hspos x
  exact fixed_metric_spatial_zero_drift (I := I)
    g ht u (hu_cont.mono (fun p hp => ⟨hsub hp.1, hp.2⟩))
    (fun s hs x => hu_nonneg s (hsub hs) x) hu_time' hu_space'
    hu_super' hc y

private theorem fixed_metric_zero_drift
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
    {y : M} (hy : u T y = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, u t x = 0 := by
  intro t ht x
  apply le_antisymm (le_of_not_gt ?_) (hu_nonneg t ht x)
  intro htx
  obtain ⟨a, ha, haT, c, hc⟩ :
      ∃ a : Real, 0 < a ∧ a ≤ T ∧ ∃ c : M, 0 < u a c := by
    by_cases ht0 : t = 0
    · subst t
      obtain ⟨a, haI, haPos⟩ :=
        exists_positive_time_of_initial_value (M := M) hT u hu_cont htx
      exact ⟨a, haI.1, haI.2, x, haPos⟩
    · exact ⟨t, lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2, x, htx⟩
  have hslice : ∀ z : M, 0 < u a z := by
    intro z
    exact scalar_strong_maximum_principle_fixed_metric_spatial_at (I := I)
      g ha haT u hu_cont hu_nonneg hu_time hu_space hu_super hc z
  obtain ⟨xm, _, hxmin⟩ := (isCompact_univ : IsCompact (Set.univ : Set M)).exists_isMinOn
    Set.univ_nonempty (hu_space a ⟨ha.le, haT⟩ ha).continuous.continuousOn
  let m : Real := u a xm
  have hm : 0 < m := hslice xm
  have hinit : ∀ z : M, m ≤ u a z := by
    intro z
    exact hxmin (Set.mem_univ z)
  have hlower := fixed_metric_lower_bound_from_positive_time (I := I)
    g ha haT u hu_cont hu_time hu_space hu_super hinit T ⟨haT, le_rfl⟩ y
  rw [hy] at hlower
  exact (not_lt_of_ge hlower hm).elim

private theorem fixed_metric_positive_zero_drift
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
    {t : Real} (ht : t ∈ Set.Icc 0 T) {x : M} (hx : 0 < u t x)
    (y : M) :
    0 < u T y := by
  by_contra hy
  have hy0 : u T y = 0 := le_antisymm (le_of_not_gt hy)
    (hu_nonneg T ⟨hT.le, le_rfl⟩ y)
  have hpast := fixed_metric_zero_drift (I := I)
    g hT u hu_cont hu_nonneg hu_time hu_space hu_super hy0 t ht x
  linarith

private theorem fixed_metric_with_drift_strong_maximum_principle_of_barrier
    [I.Boundaryless]
    [T2Space M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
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
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (u t) x)))
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
      rho x < r → eta ≤ u t x)
    {C : Real} (hC : 0 ≤ C)
    (hX : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      g.inner x (X t x) (X t x) ≤ C)
    (hcompact : IsCompact {x : M | rho x ≤ R})
    (hgrad_ne : ∀ x : M, r ≤ rho x → rho x ≤ R →
      gradientFun (I := I) g rho x ≠ 0)
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  let K : Set M := {x : M | r ≤ rho x ∧ rho x ≤ R}
  let q : M → Real := fun x => g.inner x
    (gradientFun (I := I) g rho x) (gradientFun (I := I) g rho x)
  let ell : M → Real := fun x => |ΔG (I := I) g ⟨rho, hrho⟩ x|
  have hKcompact : IsCompact K := by
    apply hcompact.of_isClosed_subset
      ((isClosed_le continuous_const hrho.continuous).inter
        (isClosed_le hrho.continuous continuous_const))
    intro x hx
    exact hx.2
  have hq_cont : Continuous q := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hgrad : ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
        (T% fun y : M => gradientFun (I := I) g rho y) x :=
      (gradientFun_smooth (I := I) g hrho).contMDiffAt
    exact (CovariantDerivative.metric_inner_contMDiffAt
      (I := I) g hgrad hgrad le_rfl).continuousAt
  have hell_cont : Continuous ell :=
    continuous_abs.comp (Δ_g_contMDiff (I := I) g ⟨rho, hrho⟩).continuous
  obtain ⟨m, B, hm, hB, hgrad_lower, hheat_upper⟩ :
      ∃ m B : Real, 0 < m ∧ 0 ≤ B ∧
        (∀ x ∈ K, m ≤ q x) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x ∈ K,
          ΔG (I := I) g ⟨rho, hrho⟩ x +
            g.inner x (X t x) (gradientFun (I := I) g rho x) ≤ B) := by
    by_cases hKne : K.Nonempty
    · obtain ⟨xm, hxm, hxmin⟩ := hKcompact.exists_isMinOn
        (by simpa [K] using hKne) hq_cont.continuousOn
      obtain ⟨xq, hxq, hxqmax⟩ := hKcompact.exists_isMaxOn
        (by simpa [K] using hKne) hq_cont.continuousOn
      obtain ⟨xB, hxB, hxBmax⟩ := hKcompact.exists_isMaxOn
        (by simpa [K] using hKne) hell_cont.continuousOn
      have hqm : 0 < q xm := g.pos xm _ (hgrad_ne xm hxm.1 hxm.2)
      have hqq : 0 ≤ q xq := metric_inner_self_nonneg (I := I) (M := M) g _ _
      refine ⟨q xm, ell xB + C + q xq, hqm, by positivity,
        (fun x hx => hxmin (by simpa [K] using hx)), ?_⟩
      intro t ht x hx
      have hqx : q x ≤ q xq := hxqmax (by simpa [K] using hx)
      have hq0 : 0 ≤ q x := metric_inner_self_nonneg (I := I) (M := M) g _ _
      have hcs := metric_inner_cauchy_schwarz_sq (I := I) (M := M) g x
        (X t x) (gradientFun (I := I) g rho x)
      have hsq : (g.inner x (X t x) (gradientFun (I := I) g rho x)) ^ 2 ≤
          C * q xq := by
        exact hcs.trans (mul_le_mul (hX t ht x hx.1 hx.2) hqx hq0 hC)
      have hdrift : g.inner x (X t x) (gradientFun (I := I) g rho x) ≤
          C + q xq := by
        nlinarith [sq_nonneg (C - q xq),
          sq_nonneg (g.inner x (X t x) (gradientFun (I := I) g rho x) +
            C + q xq)]
      have hlap := hxBmax (by simpa [K] using hx)
      change |ΔG (I := I) g ⟨rho, hrho⟩ x| ≤ ell xB at hlap
      have hself : ΔG (I := I) g ⟨rho, hrho⟩ x ≤ ell xB :=
        (le_abs_self _).trans hlap
      linarith
    · refine ⟨1, 0, by positivity, le_rfl, ?_, ?_⟩
      · intro x hx
        exact (hKne ⟨x, hx⟩).elim
      · intro t ht x hx
        exact (hKne ⟨x, hx⟩).elim
  let kappa : Real := max (R / T ^ 2) (R / delta ^ 2) + 1
  have hT_sq : 0 < T ^ 2 := sq_pos_of_pos hT
  have hdelta_sq : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  have hkappa : 0 < kappa := by
    dsimp [kappa]
    linarith [le_max_left (R / T ^ 2) (R / delta ^ 2), div_pos hR hT_sq]
  have hinit : R ≤ kappa * T ^ 2 := by
    apply le_of_lt ((div_lt_iff₀ hT_sq).mp ?_)
    dsimp [kappa]
    linarith [le_max_left (R / T ^ 2) (R / delta ^ 2)]
  have htime : R ≤ kappa * delta ^ 2 := by
    apply le_of_lt ((div_lt_iff₀ hdelta_sq).mp ?_)
    dsimp [kappa]
    linarith [le_max_right (R / T ^ 2) (R / delta ^ 2)]
  let alpha : Real := (2 * kappa * T + B) / m + 1
  have hnum : 0 ≤ 2 * kappa * T + B := by positivity
  have halpha : 0 < alpha := by
    dsimp [alpha]
    have := div_nonneg hnum hm.le
    linarith
  have hdom : 2 * kappa * T + B ≤ alpha * m := by
    apply le_of_lt ((div_lt_iff₀ hm).mp ?_)
    dsimp [alpha]
    linarith
  apply scalar_strong_maximum_principle_fixed_metric_with_drift_of_compact_sublevel_barrier
    (I := I)
    g hT X u hu_cont hu_nonneg hu_time hu_space hu_super hrho hrho_nonneg
    hR hdelta heta hlocal hcompact
    (m := m) (B := B) (kappa := kappa) (alpha := alpha)
  · intro x hxr hxR
    exact hgrad_lower x ⟨hxr, hxR⟩
  · intro t ht htpos x hxr hxR
    exact hheat_upper t ht x ⟨hxr, hxR⟩
  · exact hkappa
  · exact hinit
  · exact htime
  · exact halpha
  · exact hdom
  · exact hy

theorem scalar_strong_maximum_principle_fixed_metric_with_locally_bounded_drift_spatial
    [I.Boundaryless]
    [T2Space M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (hX : ∀ K : Set M, IsCompact K →
      ∃ C : Real, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K,
        g.inner x (X t x) (X t x) ≤ C)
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
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (u t) x)))
    {c : M} (hc : 0 < u T c) (y : M) :
    0 < u T y := by
  let P : Set M := {x | 0 < u T x}
  have hTs : T ∈ Set.Icc (0 : Real) T := ⟨hT.le, le_rfl⟩
  have hPopen : IsOpen P := by
    exact isOpen_lt continuous_const (hu_space T hTs hT).continuous
  have hPclosed : IsClosed P := by
    rw [← closure_subset_iff_isClosed]
    intro a ha
    by_cases haP : a ∈ P
    · exact haP
    let b : SmoothBumpFunction I a := Classical.choice inferInstance
    let Cchart : Real :=
      ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1
    have hCchart : 0 < Cchart := by
      dsimp [Cchart]
      linarith [norm_nonneg
        (toEuclidean (E := E)).symm.toContinuousLinearMap]
    let S : Set E :=
      Metric.ball (extChartAt I a a) (b.rIn / 2) ∩
        {z | ‖(toEuclidean (E := E)) (z - extChartAt I a a)‖ <
          b.rIn / (4 * Cchart)}
    have hSopen : IsOpen S := by
      exact Metric.isOpen_ball.inter (isOpen_lt (by fun_prop) (by fun_prop))
    have haS : extChartAt I a a ∈ S := by
      constructor
      · change dist (extChartAt I a a) (extChartAt I a a) < b.rIn / 2
        rw [dist_self]
        exact half_pos b.rIn_pos
      · change ‖(toEuclidean (E := E))
          (extChartAt I a a - extChartAt I a a)‖ < b.rIn / (4 * Cchart)
        rw [sub_self, map_zero, norm_zero]
        exact div_pos b.rIn_pos (mul_pos (by norm_num) hCchart)
    let U : Set M := (chartAt H a).source ∩ extChartAt I a ⁻¹' S
    have hUopen : IsOpen U := isOpen_extChartAt_preimage a hSopen
    have haU : a ∈ U := ⟨mem_chart_source H a, haS⟩
    obtain ⟨c, hcU, hcP⟩ := (mem_closure_iff.mp ha) U hUopen haU
    have hcsource : c ∈ (chartAt H a).source := hcU.1
    have hc_dist_half :
        dist (extChartAt I a c) (extChartAt I a a) < b.rIn / 2 := hcU.2.1
    have hc_dist :
        dist (extChartAt I a c) (extChartAt I a a) < b.rIn := by
      linarith [b.rIn_pos]
    have hc_eucl_small :
        ‖(toEuclidean (E := E))
          (extChartAt I a c - extChartAt I a a)‖ < b.rIn / (4 * Cchart) := hcU.2.2
    let s : Real :=
      (b.rIn - dist (extChartAt I a c) (extChartAt I a a)) / (2 * Cchart)
    have hs : 0 < s := by
      dsimp [s]
      exact div_pos (sub_pos.mpr hc_dist) (mul_pos (by norm_num) hCchart)
    have hsmall_lt_s : b.rIn / (4 * Cchart) < s := by
      have hden : 0 < 4 * Cchart := mul_pos (by norm_num) hCchart
      calc
        b.rIn / (4 * Cchart) <
            (2 * (b.rIn - dist (extChartAt I a c) (extChartAt I a a))) /
              (4 * Cchart) := by
          apply (div_lt_div_iff₀ hden hden).mpr
          nlinarith [hc_dist_half]
        _ = s := by
          dsimp [s]
          field_simp
          ring
    have hc_eucl : ‖(toEuclidean (E := E))
        (extChartAt I a c - extChartAt I a a)‖ < s :=
      hc_eucl_small.trans hsmall_lt_s
    let Q : Real := s ^ 2
    have hQ : 0 < Q := sq_pos_of_pos hs
    have hqaQ : strongChartRadiusSq (I := I) a c a < Q := by
      apply (sq_lt_sq₀ (norm_nonneg _) hs.le).mpr
      change ‖(toEuclidean (E := E))
        (extChartAt I a a - extChartAt I a c)‖ < s
      simpa only [map_sub, norm_sub_rev] using hc_eucl
    obtain ⟨delta, eta, hdelta, heta, V, hV, hlocal⟩ :=
      exists_positive_terminal_cylinder (M := M) hT.le u hu_cont hcP
    obtain ⟨r, hr, hrV⟩ := exists_strongPropagationRadius_sublevel_subset (I := I)
      b hcsource hQ hV
    let rho : M → Real := strongPropagationRadius (I := I) b c Q
    have hrho : ContMDiff I 𝓘(Real, Real) ∞ rho :=
      strongPropagationRadius_contMDiff (I := I) b Q
    have hrho_nonneg : ∀ x : M, 0 ≤ rho x :=
      strongPropagationRadius_nonneg (I := I) b hQ.le
    have hbc : b c = 1 := b.one_of_dist_le hcsource hc_dist.le
    have hrhoc : rho c = 0 := by
      simp [rho, strongPropagationRadius, strongChartRadiusSq, hbc]
    have hrhoa : rho a = strongChartRadiusSq (I := I) a c a := by
      simp [rho, strongPropagationRadius]
    let R : Real := (rho a + Q) / 2
    have hrhoaR : rho a < R := by
      dsimp [R]
      rw [hrhoa]
      linarith
    have hRQ : R < Q := by
      dsimp [R]
      rw [hrhoa]
      linarith
    have hR : 0 < R := lt_of_le_of_lt (hrho_nonneg a) hrhoaR
    have hcompact : IsCompact {x : M | rho x ≤ R} := by
      apply b.hasCompactSupport.of_isClosed_subset
        (isClosed_le hrho.continuous continuous_const)
      intro x hx
      change rho x ≤ R at hx
      have hmidR : R < (R + Q) / 2 := by linarith
      have hmidQ : (R + Q) / 2 < Q := by linarith
      have hltmid : rho x < (R + Q) / 2 := hx.trans_lt hmidR
      have hrad := strongPropagationRadius_lt_imp (I := I) b hmidQ hltmid
      apply subset_closure
      exact hrad.1.ne'
    have hgrad : ∀ x : M, r ≤ rho x → rho x ≤ R →
        gradientFun (I := I) g rho x ≠ 0 := by
      intro x hxr hxR
      have hmidR : R < (R + Q) / 2 := by linarith
      have hmidQ : (R + Q) / 2 < Q := by linarith
      have hltmid : rho x < (R + Q) / 2 := hxR.trans_lt hmidR
      have hrad := strongPropagationRadius_lt_imp (I := I) b hmidQ hltmid
      have hbx : b x ≠ 0 := ne_of_gt hrad.1
      have hxsource : x ∈ (chartAt H a).source := by
        apply b.support_subset_source
        simpa [Function.mem_support] using hbx
      have hxcore :
          dist (extChartAt I a x) (extChartAt I a a) < b.rIn := by
        apply strongChartRadiusSq_lt_imp_mem_core (I := I) b hc_dist
        simpa [Q, s, Cchart] using hrad.2
      have hxc : x ≠ c := by
        intro heq
        subst x
        rw [hrhoc] at hxr
        linarith
      exact strongPropagationRadius_gradient_ne_zero (I := I) g b hcsource
        hxsource hxcore hxc Q
    have hlocal' : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
        rho x < r → eta ≤ u t x := by
      intro t ht htnear x hxr
      exact hlocal t ht htnear x (hrV hxr)
    have hcompact_annulus : IsCompact {x : M | r ≤ rho x ∧ rho x ≤ R} := by
      apply hcompact.of_isClosed_subset
        ((isClosed_le continuous_const hrho.continuous).inter
          (isClosed_le hrho.continuous continuous_const))
      intro x hx
      exact hx.2
    obtain ⟨C, hC, hXC⟩ := hX _ hcompact_annulus
    have hpos :=
      fixed_metric_with_drift_strong_maximum_principle_of_barrier (I := I)
        g hT X u hu_cont hu_nonneg hu_time hu_space hu_super hrho hrho_nonneg
      hR hdelta heta hlocal' hC
        (fun t ht x hxr hxR => hXC t ht x ⟨hxr, hxR⟩)
        hcompact hgrad hrhoaR
    exact (haP hpos).elim
  have hPuniv : P = Set.univ :=
    IsClopen.eq_univ ⟨hPclosed, hPopen⟩ ⟨c, hc⟩
  have hyP : y ∈ P := by rw [hPuniv]; exact Set.mem_univ y
  exact hyP

theorem scalar_strong_maximum_principle_fixed_metric_with_drift_spatial
    [I.Boundaryless]
    [T2Space M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    {C : Real} (hC : 0 ≤ C)
    (hX : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      g.inner x (X t x) (X t x) ≤ C)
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
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (u t) x)))
    {c : M} (hc : 0 < u T c) (y : M) :
    0 < u T y := by
  apply scalar_strong_maximum_principle_fixed_metric_with_locally_bounded_drift_spatial
    (I := I) g hT X
      (fun K hK => ⟨C, hC, fun t ht x _ => hX t ht x⟩)
      u hu_cont hu_nonneg hu_time hu_space hu_super hc y

private theorem fixed_metric_with_drift_lower_bound_from_positive_time
    [I.Boundaryless]
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {T a m : Real} (ha : 0 < a) (haT : a ≤ T)
    (X : Real → (x : M) → TangentSpace I x)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_space : ∀ t ∈ Set.Icc 0 T, 0 < t →
      ContMDiff I 𝓘(Real, Real) ∞ (u t))
    (hu_super : ∀ (t : Real) (ht : t ∈ Set.Icc 0 T) (htpos : 0 < t)
      (x : M),
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (u t) x)))
    (hinit : ∀ x : M, m ≤ u a x) :
    ∀ t ∈ Set.Icc a T, ∀ x : M, m ≤ u t x := by
  let S : Real := T - a
  have hS : 0 ≤ S := sub_nonneg.mpr haT
  let v : Real → M → Real := fun s x => u (a + s) x - m
  let G : MetricConnectionFamily (I := I) (M := M) Real :=
    globalStrongStaticMetricFamily (I := I) g
  let X' : Real → (x : M) → TangentSpace I x := fun s x => X (a + s) x
  have hshift : a +ᵥ Set.Icc (0 : Real) S = Set.Icc a T := by
    dsimp [S]
    exact vadd_Icc_eq_Icc (a := a) (T := T)
  have hsub : Set.Icc a T ⊆ Set.Icc (0 : Real) T := by
    intro t ht
    exact ⟨ha.le.trans ht.1, ht.2⟩
  have hv_cont : ContinuousOn (fun p : Real × M => v p.1 p.2)
      (spacetimeSlab (M := M) S) := by
    have hmap : Set.MapsTo (fun p : Real × M => (a + p.1, p.2))
        (spacetimeSlab (M := M) S) (spacetimeSlab (M := M) T) := by
      intro p hp
      exact ⟨⟨by linarith [ha, hp.1.1], by dsimp [S] at hp; linarith [hp.1.2]⟩,
        Set.mem_univ p.2⟩
    have hcomp := hu_cont.comp (by fun_prop) hmap
    rw [show (fun p : Real × M => v p.1 p.2) =
        ((fun p : Real × M => u p.1 p.2) ∘
          fun p : Real × M => (a + p.1, p.2)) - fun _ => m by
      funext p
      rfl]
    exact hcomp.sub continuous_const.continuousOn
  have hv0 : ∀ x : M, 0 ≤ v 0 x := by
    intro x
    simpa [v] using sub_nonneg.mpr (hinit x)
  have hv_time : ∀ s ∈ Set.Icc 0 S, 0 < s → ∀ x : M,
      DifferentiableWithinAt Real (fun q => v q x) (Set.Icc 0 S) s := by
    intro s hs hspos x
    have hq : a + s ∈ Set.Icc (0 : Real) T := by
      apply hsub
      rw [← hshift]
      exact ⟨s, hs, rfl⟩
    have hqpos : 0 < a + s := by linarith
    have hmap : Set.MapsTo (fun q : Real => a + q)
        (Set.Icc 0 S) (Set.Icc 0 T) := by
      intro q hq'
      apply hsub
      rw [← hshift]
      exact ⟨q, hq', rfl⟩
    have hcomp := (hu_time (a + s) hq hqpos x).comp s
      (by fun_prop) hmap
    simpa [v] using hcomp.sub_const m
  have hv_space : ∀ s ∈ Set.Icc 0 S, 0 < s →
      ContMDiff I 𝓘(Real, Real) ∞ (v s) := by
    intro s hs hspos
    have hq : a + s ∈ Set.Icc (0 : Real) T := by
      apply hsub
      rw [← hshift]
      exact ⟨s, hs, rfl⟩
    have hqpos : 0 < a + s := by linarith
    simpa [v] using (hu_space (a + s) hq hqpos).sub contMDiff_const
  have hv_mdiff : ∀ s ∈ Set.Icc 0 S, 0 < s → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (v s) x := by
    intro s hs hspos x
    exact (hv_space s hs hspos).mdifferentiable (by simp) x
  have hv_grad : ∀ s ∈ Set.Icc 0 S, 0 < s → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric s) (v s) y) x := by
    intro s hs hspos x
    simpa [G] using gradientFun_mdiffAt (I := I) g (hv_space s hs hspos) x
  have hv_super : ∀ s ∈ Set.Icc 0 S, 0 < s → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G S X' v s x := by
    intro s hs hspos x
    have hq : a + s ∈ Set.Icc (0 : Real) T := by
      apply hsub
      rw [← hshift]
      exact ⟨s, hs, rfl⟩
    have hqpos : 0 < a + s := by linarith
    have hderiv_shift := derivWithin_comp_const_add
      (fun q : Real => u q x) a (Set.Icc 0 S) s
    rw [hshift] at hderiv_shift
    have haTlt : a < T := by
      dsimp [S] at hs
      linarith [hs.2, hspos]
    have hqaT : a + s ∈ Set.Icc a T := by
      rw [← hshift]
      exact ⟨s, hs, rfl⟩
    have hderiv_subset := derivWithin_subset hsub
      ((uniqueDiffOn_Icc haTlt).uniqueDiffWithinAt hqaT)
      (hu_time (a + s) hq hqpos x)
    have hderiv : derivWithin (fun q => v q x) (Set.Icc 0 S) s =
        derivWithin (fun q => u q x) (Set.Icc 0 T) (a + s) := by
      rw [show (fun q => v q x) =
          fun q => u (a + q) x - m from rfl]
      rw [derivWithin_sub_const]
      exact hderiv_shift.trans hderiv_subset
    have hheat := heatOperatorWithDrift_sub_const (I := I) G s
      (X' s) m
      (fun y => (hu_space (a + s) hq hqpos).mdifferentiable (by simp) y) x
    have hlapAt := laplacianAt_eq_delta (I := I) G s
      (hu_space (a + s) hq hqpos) rfl x
    unfold parabolicOperatorWithDrift
    rw [hderiv]
    change 0 ≤ derivWithin (fun q => u q x) (Set.Icc 0 T) (a + s) -
      heatOperatorWithDrift (I := I) G s (X' s) (v s) x
    rw [show heatOperatorWithDrift (I := I) G s (X' s) (v s) x =
        heatOperatorWithDrift (I := I) G s (X' s) (u (a + s)) x by
      simpa [v] using hheat]
    unfold heatOperatorWithDrift driftTerm gradientAt
    rw [hlapAt]
    simpa [G, X'] using hu_super (a + s) hq hqpos x
  have hv_nonneg := strict_barrier_positive_region (I := I) G S X' v
    hv_cont hv0 hv_time hv_mdiff hv_grad
    (fun s hs hspos x _ => hv_super s hs hspos x)
  intro t ht x
  have hs : t - a ∈ Set.Icc (0 : Real) S := by
    dsimp [S]
    constructor <;> linarith [ht.1, ht.2]
  have hv := hv_nonneg (t - a) hs x
  simpa [v] using hv

private theorem scalar_strong_maximum_principle_fixed_metric_with_drift_spatial_at
    [I.Boundaryless]
    [T2Space M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {T t : Real} (ht : 0 < t) (htT : t ≤ T)
    (X : Real → (x : M) → TangentSpace I x)
    {C : Real} (hC : 0 ≤ C)
    (hX : ∀ s ∈ Set.Icc 0 T, ∀ x : M,
      g.inner x (X s x) (X s x) ≤ C)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ s ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u s x)
    (hu_time : ∀ s ∈ Set.Icc 0 T, 0 < s → ∀ x : M,
      DifferentiableWithinAt Real (fun q => u q x) (Set.Icc 0 T) s)
    (hu_space : ∀ s ∈ Set.Icc 0 T, 0 < s →
      ContMDiff I 𝓘(Real, Real) ∞ (u s))
    (hu_super : ∀ (s : Real) (hs : s ∈ Set.Icc 0 T) (hspos : 0 < s)
      (x : M),
      0 ≤ derivWithin (fun q => u q x) (Set.Icc 0 T) s -
        (ΔG (I := I) g ⟨u s, hu_space s hs hspos⟩ x +
          g.inner x (X s x) (gradientFun (I := I) g (u s) x)))
    {c : M} (hc : 0 < u t c) (y : M) :
    0 < u t y := by
  have hsub : Set.Icc (0 : Real) t ⊆ Set.Icc 0 T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans htT⟩
  have hu_time' : ∀ s ∈ Set.Icc 0 t, 0 < s → ∀ x : M,
      DifferentiableWithinAt Real (fun q => u q x) (Set.Icc 0 t) s := by
    intro s hs hspos x
    exact (hu_time s (hsub hs) hspos x).mono hsub
  have hu_space' : ∀ s ∈ Set.Icc 0 t, 0 < s →
      ContMDiff I 𝓘(Real, Real) ∞ (u s) := by
    intro s hs hspos
    exact hu_space s (hsub hs) hspos
  have hu_super' : ∀ (s : Real) (hs : s ∈ Set.Icc 0 t) (hspos : 0 < s)
      (x : M),
      0 ≤ derivWithin (fun q => u q x) (Set.Icc 0 t) s -
        (ΔG (I := I) g ⟨u s, hu_space' s hs hspos⟩ x +
          g.inner x (X s x) (gradientFun (I := I) g (u s) x)) := by
    intro s hs hspos x
    have hderiv := derivWithin_subset hsub
      ((uniqueDiffOn_Icc ht).uniqueDiffWithinAt hs)
      (hu_time s (hsub hs) hspos x)
    rw [hderiv]
    exact hu_super s (hsub hs) hspos x
  exact scalar_strong_maximum_principle_fixed_metric_with_drift_spatial (I := I)
    g ht X hC (fun s hs x => hX s (hsub hs) x) u (hu_cont.mono (fun p hp => ⟨hsub hp.1, hp.2⟩))
    (fun s hs x => hu_nonneg s (hsub hs) x) hu_time' hu_space'
    hu_super' hc y

theorem scalar_strong_maximum_principle_fixed_metric_with_drift
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    {C : Real} (hC : 0 ≤ C)
    (hX : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      g.inner x (X t x) (X t x) ≤ C)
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
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (u t) x)))
    {y : M} (hy : u T y = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, u t x = 0 := by
  intro t ht x
  apply le_antisymm (le_of_not_gt ?_) (hu_nonneg t ht x)
  intro htx
  obtain ⟨a, ha, haT, c, hc⟩ :
      ∃ a : Real, 0 < a ∧ a ≤ T ∧ ∃ c : M, 0 < u a c := by
    by_cases ht0 : t = 0
    · subst t
      obtain ⟨a, haI, haPos⟩ :=
        exists_positive_time_of_initial_value (M := M) hT u hu_cont htx
      exact ⟨a, haI.1, haI.2, x, haPos⟩
    · exact ⟨t, lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2, x, htx⟩
  have hslice : ∀ z : M, 0 < u a z := by
    intro z
    exact scalar_strong_maximum_principle_fixed_metric_with_drift_spatial_at (I := I)
      g ha haT X hC hX u hu_cont hu_nonneg hu_time hu_space hu_super hc z
  obtain ⟨xm, _, hxmin⟩ := (isCompact_univ : IsCompact (Set.univ : Set M)).exists_isMinOn
    Set.univ_nonempty (hu_space a ⟨ha.le, haT⟩ ha).continuous.continuousOn
  let m : Real := u a xm
  have hm : 0 < m := hslice xm
  have hinit : ∀ z : M, m ≤ u a z := by
    intro z
    exact hxmin (Set.mem_univ z)
  have hlower := fixed_metric_with_drift_lower_bound_from_positive_time (I := I)
    g ha haT X u hu_cont hu_time hu_space hu_super hinit T ⟨haT, le_rfl⟩ y
  rw [hy] at hlower
  exact (not_lt_of_ge hlower hm).elim

theorem scalar_strong_maximum_principle_fixed_metric_with_drift_positive
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    {C : Real} (hC : 0 ≤ C)
    (hX : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      g.inner x (X t x) (X t x) ≤ C)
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
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (u t) x)))
    {t : Real} (ht : t ∈ Set.Icc 0 T) {x : M} (hx : 0 < u t x)
    (y : M) :
    0 < u T y := by
  by_contra hy
  have hy0 : u T y = 0 := le_antisymm (le_of_not_gt hy)
    (hu_nonneg T ⟨hT.le, le_rfl⟩ y)
  have hpast := scalar_strong_maximum_principle_fixed_metric_with_drift (I := I)
    g hT X hC hX u hu_cont hu_nonneg hu_time hu_space hu_super hy0 t ht x
  linarith

private theorem time_dependent_metric_with_drift_strong_maximum_principle_of_barrier
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
      rho x < r → eta ≤ u t x)
    (hcompact : IsCompact {x : M | r ≤ rho x ∧ rho x ≤ R})
    (hgrad_ne : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      gradientFun (I := I) (G.metric t) rho x ≠ 0)
    (hgrad_cont : ContinuousOn (fun p : Real × M =>
      (G.metric p.1).inner p.2
        (gradientFun (I := I) (G.metric p.1) rho p.2)
        (gradientFun (I := I) (G.metric p.1) rho p.2))
      (spacetimeSlab (M := M) T))
    (hheat_cont : ContinuousOn (fun p : Real × M =>
      heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
      (spacetimeSlab (M := M) T))
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  let K : Set M := {x : M | r ≤ rho x ∧ rho x ≤ R}
  let S : Set (Real × M) := Set.Icc 0 T ×ˢ K
  let q : Real × M → Real := fun p => (G.metric p.1).inner p.2
    (gradientFun (I := I) (G.metric p.1) rho p.2)
    (gradientFun (I := I) (G.metric p.1) rho p.2)
  let ell : Real × M → Real := fun p =>
    |heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2|
  have hScompact : IsCompact S := isCompact_Icc.prod hcompact
  have hq_cont : ContinuousOn q S := by
    exact hgrad_cont.mono (fun p hp => ⟨hp.1, Set.mem_univ p.2⟩)
  have hell_cont : ContinuousOn ell S := by
    exact (hheat_cont.abs).mono (fun p hp => ⟨hp.1, Set.mem_univ p.2⟩)
  obtain ⟨m, B, hm, hB, hgrad_lower, hheat_upper⟩ :
      ∃ m B : Real, 0 < m ∧ 0 ≤ B ∧
        (∀ p ∈ S, m ≤ q p) ∧
        (∀ p ∈ S,
          heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2 ≤ B) := by
    by_cases hKne : K.Nonempty
    · have hSne : S.Nonempty := by
        obtain ⟨x, hx⟩ := hKne
        exact ⟨(0, x), ⟨⟨le_rfl, hT.le⟩, hx⟩⟩
      obtain ⟨pm, hpm, hpmin⟩ := hScompact.exists_isMinOn hSne hq_cont
      obtain ⟨pB, hpB, hpBmax⟩ := hScompact.exists_isMaxOn hSne hell_cont
      have hqm : 0 < q pm := by
        exact (G.metric pm.1).pos pm.2 _
          (hgrad_ne pm.1 hpm.1 pm.2 hpm.2.1 hpm.2.2)
      refine ⟨q pm, ell pB, hqm, by positivity, hpmin, ?_⟩
      intro p hp
      have habs := hpBmax hp
      have hself := le_abs_self
        (heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
      change |heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2| ≤
        ell pB at habs
      exact hself.trans habs
    · refine ⟨1, 0, by positivity, le_rfl, ?_, ?_⟩
      · intro p hp
        exact (hKne ⟨p.2, hp.2⟩).elim
      · intro p hp
        exact (hKne ⟨p.2, hp.2⟩).elim
  let kappa : Real := max (R / T ^ 2) (R / delta ^ 2) + 1
  have hT_sq : 0 < T ^ 2 := sq_pos_of_pos hT
  have hdelta_sq : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  have hkappa : 0 < kappa := by
    dsimp [kappa]
    linarith [le_max_left (R / T ^ 2) (R / delta ^ 2), div_pos hR hT_sq]
  have hinit : R ≤ kappa * T ^ 2 := by
    apply le_of_lt ((div_lt_iff₀ hT_sq).mp ?_)
    dsimp [kappa]
    linarith [le_max_left (R / T ^ 2) (R / delta ^ 2)]
  have htime : R ≤ kappa * delta ^ 2 := by
    apply le_of_lt ((div_lt_iff₀ hdelta_sq).mp ?_)
    dsimp [kappa]
    linarith [le_max_right (R / T ^ 2) (R / delta ^ 2)]
  let alpha : Real := (2 * kappa * T + B) / m + 1
  have hnum : 0 ≤ 2 * kappa * T + B := by positivity
  have halpha : 0 < alpha := by
    dsimp [alpha]
    have := div_nonneg hnum hm.le
    linarith
  have hdom : 2 * kappa * T + B ≤ alpha * m := by
    apply le_of_lt ((div_lt_iff₀ hm).mp ?_)
    dsimp [alpha]
    linarith
  apply scalar_strong_maximum_principle_of_barrier (I := I)
    G hT X u hu_cont hu_nonneg hu_time hu_mdiff hu_grad hu_super hrho
    hrho_nonneg hR hdelta heta hlocal (m := m) (B := B)
    (kappa := kappa) (alpha := alpha)
  · intro t ht htpos x hxr hxR
    exact hgrad_lower (t, x) ⟨ht, hxr, hxR⟩
  · intro t ht htpos x hxr hxR
    exact hheat_upper (t, x) ⟨ht, hxr, hxR⟩
  · exact hkappa
  · exact hinit
  · exact htime
  · exact halpha
  · exact hdom
  · exact hy

private theorem time_dependent_metric_with_drift_strong_maximum_principle_of_barrier_interior_region
    [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (u : Real → M → Real)
    (U : Set M)
    (hUopen : IsOpen U)
    (hUint : U ⊆ I.interior M)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hsublevel : ∀ x : M, rho x < R → x ∈ U)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x ∈ U,
      rho x < r → eta ≤ u t x)
    (hcompact : IsCompact {x : M | r ≤ rho x ∧ rho x ≤ R})
    (hgrad_ne : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      gradientFun (I := I) (G.metric t) rho x ≠ 0)
    (hgrad_cont : ContinuousOn (fun p : Real × M =>
      (G.metric p.1).inner p.2
        (gradientFun (I := I) (G.metric p.1) rho p.2)
        (gradientFun (I := I) (G.metric p.1) rho p.2))
      (spacetimeSlab (M := M) T))
    (hheat_cont : ContinuousOn (fun p : Real × M =>
      heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
      (spacetimeSlab (M := M) T))
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  let K : Set M := {x : M | r ≤ rho x ∧ rho x ≤ R}
  let S : Set (Real × M) := Set.Icc 0 T ×ˢ K
  let q : Real × M → Real := fun p => (G.metric p.1).inner p.2
    (gradientFun (I := I) (G.metric p.1) rho p.2)
    (gradientFun (I := I) (G.metric p.1) rho p.2)
  let ell : Real × M → Real := fun p =>
    |heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2|
  have hScompact : IsCompact S := isCompact_Icc.prod hcompact
  have hq_cont : ContinuousOn q S := by
    exact hgrad_cont.mono (fun p hp => ⟨hp.1, Set.mem_univ p.2⟩)
  have hell_cont : ContinuousOn ell S := by
    exact (hheat_cont.abs).mono (fun p hp => ⟨hp.1, Set.mem_univ p.2⟩)
  obtain ⟨m, B, hm, hB, hgrad_lower, hheat_upper⟩ :
      ∃ m B : Real, 0 < m ∧ 0 ≤ B ∧
        (∀ p ∈ S, m ≤ q p) ∧
        (∀ p ∈ S,
          heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2 ≤ B) := by
    by_cases hKne : K.Nonempty
    · have hSne : S.Nonempty := by
        obtain ⟨x, hx⟩ := hKne
        exact ⟨(0, x), ⟨⟨le_rfl, hT.le⟩, hx⟩⟩
      obtain ⟨pm, hpm, hpmin⟩ := hScompact.exists_isMinOn hSne hq_cont
      obtain ⟨pB, hpB, hpBmax⟩ := hScompact.exists_isMaxOn hSne hell_cont
      have hqm : 0 < q pm := by
        exact (G.metric pm.1).pos pm.2 _
          (hgrad_ne pm.1 hpm.1 pm.2 hpm.2.1 hpm.2.2)
      refine ⟨q pm, ell pB, hqm, by positivity, hpmin, ?_⟩
      intro p hp
      have habs := hpBmax hp
      have hself := le_abs_self
        (heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
      change |heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2| ≤
        ell pB at habs
      exact hself.trans habs
    · refine ⟨1, 0, by positivity, le_rfl, ?_, ?_⟩
      · intro p hp
        exact (hKne ⟨p.2, hp.2⟩).elim
      · intro p hp
        exact (hKne ⟨p.2, hp.2⟩).elim
  let kappa : Real := max (R / T ^ 2) (R / delta ^ 2) + 1
  have hT_sq : 0 < T ^ 2 := sq_pos_of_pos hT
  have hdelta_sq : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  have hkappa : 0 < kappa := by
    dsimp [kappa]
    linarith [le_max_left (R / T ^ 2) (R / delta ^ 2), div_pos hR hT_sq]
  have hinit : R ≤ kappa * T ^ 2 := by
    apply le_of_lt ((div_lt_iff₀ hT_sq).mp ?_)
    dsimp [kappa]
    linarith [le_max_left (R / T ^ 2) (R / delta ^ 2)]
  have htime : R ≤ kappa * delta ^ 2 := by
    apply le_of_lt ((div_lt_iff₀ hdelta_sq).mp ?_)
    dsimp [kappa]
    linarith [le_max_right (R / T ^ 2) (R / delta ^ 2)]
  let alpha : Real := (2 * kappa * T + B) / m + 1
  have hnum : 0 ≤ 2 * kappa * T + B := by positivity
  have halpha : 0 < alpha := by
    dsimp [alpha]
    have := div_nonneg hnum hm.le
    linarith
  have hdom : 2 * kappa * T + B ≤ alpha * m := by
    apply le_of_lt ((div_lt_iff₀ hm).mp ?_)
    dsimp [alpha]
    linarith
  apply scalar_strong_maximum_principle_of_barrier_interior_region (I := I)
    G hT X u U hUopen hUint hu_cont hu_nonneg hu_time hu_mdiff hu_grad
    hu_super hrho hrho_nonneg hR hdelta heta hsublevel hlocal
    (m := m) (B := B)
    (kappa := kappa) (alpha := alpha)
  · intro t ht htpos x hx hxr hxR
    exact hgrad_lower (t, x) ⟨ht, hxr, hxR⟩
  · intro t ht htpos x hx hxr hxR
    exact hheat_upper (t, x) ⟨ht, hxr, hxR⟩
  · exact hkappa
  · exact hinit
  · exact htime
  · exact halpha
  · exact hdom
  · exact hy

private theorem time_dependent_metric_strong_maximum_principle_of_barrier
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        laplacianAt (I := I) G t (u t) x)
    {rho : M → Real}
    (hrho : ContMDiff I 𝓘(Real, Real) ∞ rho)
    (hrho_nonneg : ∀ x : M, 0 ≤ rho x)
    {r R delta eta : Real}
    (hR : 0 < R) (hdelta : 0 < delta) (heta : 0 < eta)
    (hlocal : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
      rho x < r → eta ≤ u t x)
    (hcompact : IsCompact {x : M | r ≤ rho x ∧ rho x ≤ R})
    (hgrad_ne : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      r ≤ rho x → rho x ≤ R →
      gradientFun (I := I) (G.metric t) rho x ≠ 0)
    (hgrad_cont : ContinuousOn (fun p : Real × M =>
      (G.metric p.1).inner p.2
        (gradientFun (I := I) (G.metric p.1) rho p.2)
        (gradientFun (I := I) (G.metric p.1) rho p.2))
      (spacetimeSlab (M := M) T))
    (hlaplacian_cont : ContinuousOn (fun p : Real × M =>
      laplacianAt (I := I) G p.1 rho p.2)
      (spacetimeSlab (M := M) T))
    {y : M} (hy : rho y < R) :
    0 < u T y := by
  let K : Set M := {x : M | r ≤ rho x ∧ rho x ≤ R}
  let S : Set (Real × M) := Set.Icc 0 T ×ˢ K
  let q : Real × M → Real := fun p => (G.metric p.1).inner p.2
    (gradientFun (I := I) (G.metric p.1) rho p.2)
    (gradientFun (I := I) (G.metric p.1) rho p.2)
  let ell : Real × M → Real := fun p => |laplacianAt (I := I) G p.1 rho p.2|
  have hScompact : IsCompact S := isCompact_Icc.prod hcompact
  have hq_cont : ContinuousOn q S := by
    exact hgrad_cont.mono (fun p hp => ⟨hp.1, Set.mem_univ p.2⟩)
  have hell_cont : ContinuousOn ell S := by
    exact (hlaplacian_cont.abs).mono (fun p hp => ⟨hp.1, Set.mem_univ p.2⟩)
  obtain ⟨m, B, hm, hB, hgrad_lower, hlap_upper⟩ :
      ∃ m B : Real, 0 < m ∧ 0 ≤ B ∧
        (∀ p ∈ S, m ≤ q p) ∧
        (∀ p ∈ S, laplacianAt (I := I) G p.1 rho p.2 ≤ B) := by
    by_cases hKne : K.Nonempty
    · have hSne : S.Nonempty := by
        obtain ⟨x, hx⟩ := hKne
        exact ⟨(0, x), ⟨⟨le_rfl, hT.le⟩, hx⟩⟩
      obtain ⟨pm, hpm, hpmin⟩ := hScompact.exists_isMinOn hSne hq_cont
      obtain ⟨pB, hpB, hpBmax⟩ := hScompact.exists_isMaxOn hSne hell_cont
      have hqm : 0 < q pm := by
        exact (G.metric pm.1).pos pm.2 _
          (hgrad_ne pm.1 hpm.1 pm.2 hpm.2.1 hpm.2.2)
      refine ⟨q pm, ell pB, hqm, by positivity, hpmin, ?_⟩
      intro p hp
      have habs := hpBmax hp
      have hself := le_abs_self (laplacianAt (I := I) G p.1 rho p.2)
      change |laplacianAt (I := I) G p.1 rho p.2| ≤ ell pB at habs
      exact hself.trans habs
    · refine ⟨1, 0, by positivity, le_rfl, ?_, ?_⟩
      · intro p hp
        exact (hKne ⟨p.2, hp.2⟩).elim
      · intro p hp
        exact (hKne ⟨p.2, hp.2⟩).elim
  let kappa : Real := max (R / T ^ 2) (R / delta ^ 2) + 1
  have hT_sq : 0 < T ^ 2 := sq_pos_of_pos hT
  have hdelta_sq : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  have hkappa : 0 < kappa := by
    dsimp [kappa]
    linarith [le_max_left (R / T ^ 2) (R / delta ^ 2), div_pos hR hT_sq]
  have hinit : R ≤ kappa * T ^ 2 := by
    apply le_of_lt ((div_lt_iff₀ hT_sq).mp ?_)
    dsimp [kappa]
    linarith [le_max_left (R / T ^ 2) (R / delta ^ 2)]
  have htime : R ≤ kappa * delta ^ 2 := by
    apply le_of_lt ((div_lt_iff₀ hdelta_sq).mp ?_)
    dsimp [kappa]
    linarith [le_max_right (R / T ^ 2) (R / delta ^ 2)]
  let alpha : Real := (2 * kappa * T + B) / m + 1
  have hnum : 0 ≤ 2 * kappa * T + B := by positivity
  have halpha : 0 < alpha := by
    dsimp [alpha]
    have := div_nonneg hnum hm.le
    linarith
  have hdom : 2 * kappa * T + B ≤ alpha * m := by
    apply le_of_lt ((div_lt_iff₀ hm).mp ?_)
    dsimp [alpha]
    linarith
  apply scalar_strong_maximum_principle_time_dependent_metric_of_barrier (I := I)
    G hT u hu_cont hu_nonneg hu_time hu_mdiff hu_grad hu_super hrho
    hrho_nonneg hR hdelta heta hlocal (m := m) (B := B)
    (kappa := kappa) (alpha := alpha)
  · intro t ht htpos x hxr hxR
    exact hgrad_lower (t, x) ⟨ht, hxr, hxR⟩
  · intro t ht htpos x hxr hxR
    exact hlap_upper (t, x) ⟨ht, hxr, hxR⟩
  · exact hkappa
  · exact hinit
  · exact htime
  · exact halpha
  · exact hdom
  · exact hy

theorem exists_spatial_barrier_positive_at
    [T2Space M]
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
    {c : M} {V : Set M} (hV : V ∈ nhds c)
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∃ b : M → Real, ∃ C : Real,
      ContMDiff I 𝓘(Real, Real) ∞ b ∧
      0 < b c ∧
      (∀ x : M, b x < epsilon) ∧
      (∀ x : M, 0 < b x → x ∈ V) ∧
      0 ≤ C ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 < b x →
        -C * b x ≤ heatOperatorWithDrift (I := I) G t (X t) b x := by
  let bump : SmoothBumpFunction I c := Classical.choice inferInstance
  let chartBound : Real :=
    ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1
  have hchartBound : 0 < chartBound := by
    dsimp [chartBound]
    linarith [norm_nonneg
      (toEuclidean (E := E)).symm.toContinuousLinearMap]
  let s : Real := bump.rIn / (2 * chartBound)
  have hs : 0 < s := by
    dsimp [s]
    exact div_pos bump.rIn_pos (mul_pos (by norm_num) hchartBound)
  let Q : Real := s ^ 2
  have hQ : 0 < Q := sq_pos_of_pos hs
  have hcsource : c ∈ (chartAt H c).source := mem_chart_source H c
  obtain ⟨R0, hR0, hR0V⟩ :=
    SmoothBumpFunction.exists_cutoffChartRadiusSq_sublevel_subset (I := I)
      bump hcsource hQ hV
  let R : Real := min R0 (Q / 2)
  have hR : 0 < R := lt_min hR0 (half_pos hQ)
  have hRR0 : R ≤ R0 := min_le_left _ _
  have hRQ : R < Q :=
    (min_le_right R0 (Q / 2)).trans_lt (half_lt_self hQ)
  let rho : M → Real := SmoothBumpFunction.cutoffChartRadiusSq (I := I) bump c Q
  have hrho : ContMDiff I 𝓘(Real, Real) ∞ rho :=
    SmoothBumpFunction.cutoffChartRadiusSq_contMDiff (I := I) bump Q
  have hrho_nonneg : ∀ x : M, 0 ≤ rho x :=
    SmoothBumpFunction.cutoffChartRadiusSq_nonneg (I := I) bump hQ.le
  have hrhoc : rho c = 0 := by
    simp [rho, SmoothBumpFunction.cutoffChartRadiusSq, SmoothBumpFunction.chartRadiusSq]
  have hsublevel : ∀ x : M, rho x < R → x ∈ V := by
    intro x hx
    exact hR0V (hx.trans_le hRR0)
  let L : Set M := {x : M | rho x ≤ R}
  have hLcompact : IsCompact L :=
    SmoothBumpFunction.isCompact_sublevel_cutoffChartRadiusSq (I := I) bump hRQ
  have hcL : c ∈ L := by
    change rho c ≤ R
    rw [hrhoc]
    exact hR.le
  let K : Set M := {x : M | R / 2 ≤ rho x ∧ rho x ≤ R}
  have hKcompact : IsCompact K := by
    have hclosed : IsClosed (rho ⁻¹' Set.Icc (R / 2) R) :=
      isClosed_Icc.preimage hrho.continuous
    change IsCompact (rho ⁻¹' Set.Icc (R / 2) R)
    exact hLcompact.of_isClosed_subset hclosed (fun _ hx => hx.2)
  have hgrad_ne : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K,
      gradientFun (I := I) (G.metric t) rho x ≠ 0 := by
    intro t ht x hx
    have hmidR : R < (R + Q) / 2 := by linarith
    have hmidQ : (R + Q) / 2 < Q := by linarith
    have hrad := SmoothBumpFunction.pos_and_chartRadiusSq_lt_of_cutoffChartRadiusSq_lt (I := I) bump hmidQ
      (hx.2.trans_lt hmidR)
    have hbumpx : bump x ≠ 0 := ne_of_gt hrad.1
    have hxsource : x ∈ (chartAt H c).source := by
      apply bump.support_subset_source
      simpa [Function.mem_support] using hbumpx
    have hc_dist :
        dist (extChartAt I c c) (extChartAt I c c) < bump.rIn := by
      simpa using bump.rIn_pos
    have hxcore :
        dist (extChartAt I c x) (extChartAt I c c) < bump.rIn := by
      apply SmoothBumpFunction.dist_lt_rIn_of_chartRadiusSq_lt (I := I) bump hc_dist
      simpa [Q, s, chartBound] using hrad.2
    have hxc : x ≠ c := by
      intro heq
      subst x
      change R / 2 ≤ rho c ∧ rho c ≤ R at hx
      rw [hrhoc] at hx
      linarith
    exact SmoothBumpFunction.cutoffChartRadiusSq_gradient_ne_zero (I := I) (G.metric t)
      bump hcsource hxsource hxcore hxc Q
  let q : Real × M → Real := fun p =>
    (G.metric p.1).inner p.2
      (gradientFun (I := I) (G.metric p.1) rho p.2)
      (gradientFun (I := I) (G.metric p.1) rho p.2)
  let Souter : Set (Real × M) := Set.Icc 0 T ×ˢ K
  have hSouter_compact : IsCompact Souter := isCompact_Icc.prod hKcompact
  have hq_cont : ContinuousOn q Souter := by
    exact (hgrad_cont rho hrho).mono
      (fun p hp => ⟨hp.1, Set.mem_univ p.2⟩)
  obtain ⟨m, hm, hq_lower⟩ :
      ∃ m : Real, 0 < m ∧ ∀ p ∈ Souter, m ≤ q p := by
    by_cases hKne : K.Nonempty
    · have hSne : Souter.Nonempty := by
        obtain ⟨x, hx⟩ := hKne
        refine ⟨(0, x), ?_⟩
        change 0 ∈ Set.Icc (0 : Real) T ∧ x ∈ K
        exact ⟨⟨le_rfl, hT.le⟩, hx⟩
      obtain ⟨pm, hpm, hpmin⟩ :=
        hSouter_compact.exists_isMinOn hSne hq_cont
      have hqm : 0 < q pm := by
        exact (G.metric pm.1).pos pm.2 _
          (hgrad_ne pm.1 hpm.1 pm.2 hpm.2)
      exact ⟨q pm, hqm, hpmin⟩
    · refine ⟨1, by positivity, ?_⟩
      intro p hp
      exact (hKne ⟨p.2, hp.2⟩).elim
  let ell : Real × M → Real := fun p =>
    |heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2|
  have hslab_compact : IsCompact (Set.Icc 0 T ×ˢ L) :=
    isCompact_Icc.prod hLcompact
  have hslab_nonempty : (Set.Icc 0 T ×ˢ L).Nonempty :=
    ⟨(0, c), ⟨⟨le_rfl, hT.le⟩, hcL⟩⟩
  have hell_cont : ContinuousOn ell (Set.Icc 0 T ×ˢ L) :=
    (hheat_cont rho hrho).abs.mono (fun _ hp => ⟨hp.1, Set.mem_univ _⟩)
  obtain ⟨pB, hpB, hpBmax⟩ :=
    hslab_compact.exists_isMaxOn hslab_nonempty hell_cont
  let B : Real := ell pB
  have hB : 0 ≤ B := by
    dsimp [B, ell]
    exact abs_nonneg _
  have hheat_abs : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ L,
      |heatOperatorWithDrift (I := I) G t (X t) rho x| ≤ B := by
    intro t ht x hx
    change ell (t, x) ≤ ell pB
    apply hpBmax
    exact ⟨ht, hx⟩
  let alpha : Real := B / m + 1
  have halpha : 0 < alpha := by
    dsimp [alpha]
    have hdiv := div_nonneg hB hm.le
    linarith
  have hBalpha : B ≤ alpha * m := by
    calc
      B = B / m * m := (div_mul_cancel₀ B hm.ne').symm
      _ ≤ (B / m + 1) * m := by nlinarith
      _ = alpha * m := by rfl
  let phi : Real → Real := fun z =>
    epsilon * (Real.exp (-alpha * z) - Real.exp (-alpha * R))
  have hphi : Differentiable Real phi := by
    intro z
    dsimp [phi]
    fun_prop
  have hphi_deriv : ∀ z : Real,
      deriv phi z = -epsilon * alpha * Real.exp (-alpha * z) := by
    intro z
    have hlinear : HasDerivAt (fun y : Real => -alpha * y) (-alpha) z := by
      simpa using (hasDerivAt_id z).const_mul (-alpha)
    have hderiv := (((Real.hasDerivAt_exp (-alpha * z)).comp z hlinear).sub_const
      (Real.exp (-alpha * R))).const_mul epsilon
    have hev : phi =ᶠ[nhds z] fun y : Real =>
        epsilon * ((Real.exp ∘ HMul.hMul (-alpha)) y - Real.exp (-alpha * R)) :=
      Filter.Eventually.of_forall fun _ => rfl
    exact ((hderiv.congr_of_eventuallyEq hev).congr_deriv (by ring)).deriv
  have hphi_deriv_eq : deriv phi = fun z : Real =>
      -epsilon * alpha * Real.exp (-alpha * z) :=
    funext hphi_deriv
  have hphi_second : ∀ z : Real,
      deriv (deriv phi) z =
        epsilon * alpha ^ 2 * Real.exp (-alpha * z) := by
    intro z
    rw [hphi_deriv_eq]
    have hlinear : HasDerivAt (fun y : Real => -alpha * y) (-alpha) z := by
      simpa using (hasDerivAt_id z).const_mul (-alpha)
    have hderiv := ((Real.hasDerivAt_exp (-alpha * z)).comp z hlinear).const_mul
      (-epsilon * alpha)
    have hev : (fun y : Real => -epsilon * alpha * Real.exp (-alpha * y)) =ᶠ[nhds z]
        fun y : Real => -epsilon * alpha * (Real.exp ∘ HMul.hMul (-alpha)) y :=
      Filter.Eventually.of_forall fun _ => rfl
    exact ((hderiv.congr_of_eventuallyEq hev).congr_deriv (by ring)).deriv
  let b : M → Real := fun x => phi (rho x)
  have hb : ContMDiff I 𝓘(Real, Real) ∞ b := by
    have harg : ContMDiff I 𝓘(Real, Real) ∞
        (fun x : M => -alpha * rho x) := contMDiff_const.mul hrho
    change ContMDiff I 𝓘(Real, Real) ∞
      (fun x : M => epsilon *
        (Real.exp (-alpha * rho x) - Real.exp (-alpha * R)))
    exact contMDiff_const.mul
      ((Real.contDiff_exp.contMDiff.comp harg).sub contMDiff_const)
  have hbc : 0 < b c := by
    have harg : -alpha * R < 0 := by nlinarith
    have hexp : Real.exp (-alpha * R) < 1 :=
      (Real.exp_lt_one_iff).mpr harg
    change 0 < epsilon *
      (Real.exp (-alpha * rho c) - Real.exp (-alpha * R))
    rw [hrhoc, mul_zero, Real.exp_zero]
    exact mul_pos hepsilon (sub_pos.mpr hexp)
  have hb_lt : ∀ x : M, b x < epsilon := by
    intro x
    have hexp_le : Real.exp (-alpha * rho x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr halpha.le) (hrho_nonneg x)
    have hexpR : 0 < Real.exp (-alpha * R) := Real.exp_pos _
    change epsilon *
      (Real.exp (-alpha * rho x) - Real.exp (-alpha * R)) < epsilon
    have hdiff : Real.exp (-alpha * rho x) - Real.exp (-alpha * R) < 1 := by
      linarith
    nlinarith [mul_pos hepsilon (sub_pos.mpr hdiff)]
  have hb_pos_imp : ∀ x : M, 0 < b x → rho x < R := by
    intro x hbx
    have hdiff : 0 < Real.exp (-alpha * rho x) - Real.exp (-alpha * R) := by
      change 0 < epsilon *
        (Real.exp (-alpha * rho x) - Real.exp (-alpha * R)) at hbx
      rcases mul_pos_iff.mp hbx with h | h
      · exact h.2
      · exact (not_lt_of_ge hepsilon.le h.1).elim
    have harg := Real.exp_lt_exp.mp (sub_pos.mp hdiff)
    have hscaled : alpha * rho x < alpha * R := by
      simpa [neg_mul] using neg_lt_neg harg
    exact lt_of_mul_lt_mul_left hscaled halpha.le
  have hb_pos_mem : ∀ x : M, 0 < b x → x ∈ V := by
    intro x hbx
    exact hsublevel x (hb_pos_imp x hbx)
  let d : Real := epsilon *
    (Real.exp (-alpha * (R / 2)) - Real.exp (-alpha * R))
  have hd : 0 < d := by
    have harg : -alpha * R < -alpha * (R / 2) := by nlinarith
    exact mul_pos hepsilon (sub_pos.mpr (Real.exp_lt_exp.mpr harg))
  let C : Real := epsilon * alpha * B / d
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hCd : C * d = epsilon * alpha * B := by
    dsimp [C]
    field_simp
  have hheat_formula : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      heatOperatorWithDrift (I := I) G t (X t) b x =
        epsilon * Real.exp (-alpha * rho x) *
          (-alpha * heatOperatorWithDrift (I := I) G t (X t) rho x +
            alpha ^ 2 * q (t, x)) := by
    intro t ht x
    have hphi' : DifferentiableAt Real (deriv phi) (rho x) := by
      rw [hphi_deriv_eq]
      fun_prop
    have hchain := heatDrift_comp (I := I) G t (X t)
      hphi hphi'
      (fun y => hrho.mdifferentiable (by simp) y)
      (gradientFun_mdiffAt (I := I) (G.metric t) hrho x)
    change heatOperatorWithDrift (I := I) G t (X t) b x = _
    change heatOperatorWithDrift (I := I) G t (X t)
        (fun y : M => phi (rho y)) x = _ at hchain
    rw [hchain, hphi_deriv, hphi_second]
    unfold gradientAt
    dsimp only [q]
    ring
  have hheat_lower : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 < b x →
      -C * b x ≤ heatOperatorWithDrift (I := I) G t (X t) b x := by
    intro t ht x hbx
    have hrhoR := hb_pos_imp x hbx
    have hheat_le :
        heatOperatorWithDrift (I := I) G t (X t) rho x ≤ B :=
      (le_abs_self _).trans (hheat_abs t ht x hrhoR.le)
    rw [hheat_formula t ht x]
    by_cases hinner : rho x ≤ R / 2
    · have hexp_mono : Real.exp (-alpha * (R / 2)) ≤
          Real.exp (-alpha * rho x) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have hb_lower : d ≤ b x := by
        change epsilon *
            (Real.exp (-alpha * (R / 2)) - Real.exp (-alpha * R)) ≤
          epsilon * (Real.exp (-alpha * rho x) - Real.exp (-alpha * R))
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub_right hexp_mono _) hepsilon.le
      have hCb : C * d ≤ C * b x :=
        mul_le_mul_of_nonneg_left hb_lower hC
      have hleft : -C * b x ≤ -(epsilon * alpha * B) := by
        rw [← hCd]
        linarith
      have hexp_le : Real.exp (-alpha * rho x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr halpha.le) (hrho_nonneg x)
      have hneg : -alpha * B ≤ 0 :=
        calc
          -alpha * B = -(alpha * B) := by ring
          _ ≤ 0 := neg_nonpos.mpr (mul_nonneg halpha.le hB)
      have hscaled_exp : -alpha * B ≤
          Real.exp (-alpha * rho x) * (-alpha * B) := by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right hexp_le hneg
      have hq_nonneg : 0 ≤ q (t, x) := by
        change 0 ≤ (G.metric t).inner x
          (gradientFun (I := I) (G.metric t) rho x)
          (gradientFun (I := I) (G.metric t) rho x)
        by_cases hzero : gradientFun (I := I) (G.metric t) rho x = 0
        · rw [hzero]
          simp
        · exact ((G.metric t).pos x _ hzero).le
      have hbracket : -alpha * B ≤
          -alpha * heatOperatorWithDrift (I := I) G t (X t) rho x +
            alpha ^ 2 * q (t, x) := by
        nlinarith [sq_nonneg alpha]
      have hfactor_nonneg :
          0 ≤ epsilon * Real.exp (-alpha * rho x) :=
        mul_nonneg hepsilon.le (Real.exp_pos _).le
      have hproduct : epsilon * Real.exp (-alpha * rho x) * (-alpha * B) ≤
          epsilon * Real.exp (-alpha * rho x) *
            (-alpha * heatOperatorWithDrift (I := I) G t (X t) rho x +
              alpha ^ 2 * q (t, x)) :=
        mul_le_mul_of_nonneg_left hbracket hfactor_nonneg
      calc
        -C * b x ≤ -(epsilon * alpha * B) := hleft
        _ = epsilon * (-alpha * B) := by ring
        _ ≤ epsilon *
            (Real.exp (-alpha * rho x) * (-alpha * B)) :=
          mul_le_mul_of_nonneg_left hscaled_exp hepsilon.le
        _ = epsilon * Real.exp (-alpha * rho x) * (-alpha * B) := by ring
        _ ≤ epsilon * Real.exp (-alpha * rho x) *
            (-alpha * heatOperatorWithDrift (I := I) G t (X t) rho x +
              alpha ^ 2 * q (t, x)) := hproduct
    · have hxK : x ∈ K := ⟨le_of_not_ge hinner, hrhoR.le⟩
      have hq_m : m ≤ q (t, x) := hq_lower (t, x) ⟨ht, hxK⟩
      have hbracket : 0 ≤
          -alpha * heatOperatorWithDrift (I := I) G t (X t) rho x +
            alpha ^ 2 * q (t, x) := by
        nlinarith [sq_nonneg alpha]
      have hheat_nonneg : 0 ≤ epsilon * Real.exp (-alpha * rho x) *
          (-alpha * heatOperatorWithDrift (I := I) G t (X t) rho x +
            alpha ^ 2 * q (t, x)) :=
        mul_nonneg (mul_nonneg hepsilon.le (Real.exp_pos _).le) hbracket
      exact (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hC) hbx.le).trans hheat_nonneg
  exact ⟨b, C, hb, hbc, hb_lt, hb_pos_mem, hC, hheat_lower⟩


theorem scalar_strong_maximum_principle_time_dependent_metric_with_drift_spatial_interior_region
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
    (u : Real → M → Real)
    (U : Set M)
    (hUopen : IsOpen U)
    (hUint : U ⊆ I.interior M)
    (hUconn : IsPreconnected U)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ U,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    {c : M} (hcU : c ∈ U) (hc : 0 < u T c) (y : M) (hyU : y ∈ U) :
    0 < u T y := by
  let P : Set M := U ∩ {x | 0 < u T x}
  have hTs : T ∈ Set.Icc (0 : Real) T := ⟨hT.le, le_rfl⟩
  have huT_cont : Continuous (u T) := by
    rw [← continuousOn_univ]
    have hmap : Set.MapsTo (fun x : M => (T, x)) Set.univ
        (spacetimeSlab (M := M) T) := by
      intro x hx
      exact ⟨hTs, hx⟩
    change ContinuousOn
      ((fun p : Real × M => u p.1 p.2) ∘ fun x : M => (T, x)) Set.univ
    exact hu_cont.comp (by fun_prop) hmap
  have hPopen : IsOpen P := hUopen.inter (isOpen_lt continuous_const huT_cont)
  have hPclosure : closure P ∩ U ⊆ P := by
    intro a ha
    by_cases haP : a ∈ P
    · exact haP
    obtain ⟨b, -, hbU⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := I) a).mem_iff.mp
        (hUopen.mem_nhds ha.2)
    let Cchart : Real :=
      ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1
    have hCchart : 0 < Cchart := by
      dsimp [Cchart]
      linarith [norm_nonneg
        (toEuclidean (E := E)).symm.toContinuousLinearMap]
    let S : Set E :=
      Metric.ball (extChartAt I a a) (b.rIn / 2) ∩
        {z | ‖(toEuclidean (E := E)) (z - extChartAt I a a)‖ <
          b.rIn / (4 * Cchart)}
    have hSopen : IsOpen S := by
      exact Metric.isOpen_ball.inter (isOpen_lt (by fun_prop) (by fun_prop))
    have haS : extChartAt I a a ∈ S := by
      constructor
      · change dist (extChartAt I a a) (extChartAt I a a) < b.rIn / 2
        rw [dist_self]
        exact half_pos b.rIn_pos
      · change ‖(toEuclidean (E := E))
          (extChartAt I a a - extChartAt I a a)‖ < b.rIn / (4 * Cchart)
        rw [sub_self, map_zero, norm_zero]
        exact div_pos b.rIn_pos (mul_pos (by norm_num) hCchart)
    let W : Set M := (chartAt H a).source ∩ extChartAt I a ⁻¹' S
    have hWopen : IsOpen W := isOpen_extChartAt_preimage a hSopen
    have haW : a ∈ W := ⟨mem_chart_source H a, haS⟩
    obtain ⟨c, hcW, hcP⟩ := (mem_closure_iff.mp ha.1) W hWopen haW
    have hcsource : c ∈ (chartAt H a).source := hcW.1
    have hc_dist_half :
        dist (extChartAt I a c) (extChartAt I a a) < b.rIn / 2 := hcW.2.1
    have hc_dist :
        dist (extChartAt I a c) (extChartAt I a a) < b.rIn := by
      linarith [b.rIn_pos]
    have hc_eucl_small :
        ‖(toEuclidean (E := E))
          (extChartAt I a c - extChartAt I a a)‖ < b.rIn / (4 * Cchart) := hcW.2.2
    let s : Real :=
      (b.rIn - dist (extChartAt I a c) (extChartAt I a a)) / (2 * Cchart)
    have hs : 0 < s := by
      dsimp [s]
      exact div_pos (sub_pos.mpr hc_dist) (mul_pos (by norm_num) hCchart)
    have hsmall_lt_s : b.rIn / (4 * Cchart) < s := by
      have hden : 0 < 4 * Cchart := mul_pos (by norm_num) hCchart
      calc
        b.rIn / (4 * Cchart) <
            (2 * (b.rIn - dist (extChartAt I a c) (extChartAt I a a))) /
              (4 * Cchart) := by
          apply (div_lt_div_iff₀ hden hden).mpr
          nlinarith [hc_dist_half]
        _ = s := by
          dsimp [s]
          field_simp
          ring
    have hc_eucl : ‖(toEuclidean (E := E))
        (extChartAt I a c - extChartAt I a a)‖ < s :=
      hc_eucl_small.trans hsmall_lt_s
    let Q : Real := s ^ 2
    have hQ : 0 < Q := sq_pos_of_pos hs
    have hqaQ : SmoothBumpFunction.chartRadiusSq (I := I) a c a < Q := by
      apply (sq_lt_sq₀ (norm_nonneg _) hs.le).mpr
      change ‖(toEuclidean (E := E))
        (extChartAt I a a - extChartAt I a c)‖ < s
      simpa only [map_sub, norm_sub_rev] using hc_eucl
    obtain ⟨delta, eta, hdelta, heta, V, hV, hlocal⟩ :=
      exists_positive_terminal_cylinder (M := M) hT.le u hu_cont hcP.2
    obtain ⟨r, hr, hrV⟩ := SmoothBumpFunction.exists_cutoffChartRadiusSq_sublevel_subset (I := I)
      b hcsource hQ hV
    let rho : M → Real := SmoothBumpFunction.cutoffChartRadiusSq (I := I) b c Q
    have hrho : ContMDiff I 𝓘(Real, Real) ∞ rho :=
      SmoothBumpFunction.cutoffChartRadiusSq_contMDiff (I := I) b Q
    have hrho_nonneg : ∀ x : M, 0 ≤ rho x :=
      SmoothBumpFunction.cutoffChartRadiusSq_nonneg (I := I) b hQ.le
    have hbc : b c = 1 := b.one_of_dist_le hcsource hc_dist.le
    have hrhoc : rho c = 0 := by
      simp [rho, SmoothBumpFunction.cutoffChartRadiusSq, SmoothBumpFunction.chartRadiusSq, hbc]
    have hrhoa : rho a = SmoothBumpFunction.chartRadiusSq (I := I) a c a := by
      simp [rho, SmoothBumpFunction.cutoffChartRadiusSq]
    let R : Real := (rho a + Q) / 2
    have hrhoaR : rho a < R := by
      dsimp [R]
      rw [hrhoa]
      linarith
    have hRQ : R < Q := by
      dsimp [R]
      rw [hrhoa]
      linarith
    have hR : 0 < R := lt_of_le_of_lt (hrho_nonneg a) hrhoaR
    have hsublevel : ∀ x : M, rho x < R → x ∈ U := by
      intro x hxR
      have hrad := SmoothBumpFunction.pos_and_chartRadiusSq_lt_of_cutoffChartRadiusSq_lt (I := I) b hRQ hxR
      apply hbU
      exact subset_closure (by
        simpa [Function.mem_support] using ne_of_gt hrad.1)
    have hcompact : IsCompact {x : M | r ≤ rho x ∧ rho x ≤ R} := by
      have hclosed : IsClosed (rho ⁻¹' Set.Icc r R) :=
        isClosed_Icc.preimage hrho.continuous
      change IsCompact (rho ⁻¹' Set.Icc r R)
      exact hclosed.isCompact
    have hgrad : ∀ t ∈ Set.Icc 0 T, ∀ x : M, r ≤ rho x → rho x ≤ R →
        gradientFun (I := I) (G.metric t) rho x ≠ 0 := by
      intro t _ x hxr hxR
      have hmidR : R < (R + Q) / 2 := by linarith
      have hmidQ : (R + Q) / 2 < Q := by linarith
      have hltmid : rho x < (R + Q) / 2 := hxR.trans_lt hmidR
      have hrad := SmoothBumpFunction.pos_and_chartRadiusSq_lt_of_cutoffChartRadiusSq_lt (I := I) b hmidQ hltmid
      have hbx : b x ≠ 0 := ne_of_gt hrad.1
      have hxsource : x ∈ (chartAt H a).source := by
        apply b.support_subset_source
        simpa [Function.mem_support] using hbx
      have hxcore :
          dist (extChartAt I a x) (extChartAt I a a) < b.rIn := by
        apply SmoothBumpFunction.dist_lt_rIn_of_chartRadiusSq_lt (I := I) b hc_dist
        simpa [Q, s, Cchart] using hrad.2
      have hxc : x ≠ c := by
        intro heq
        subst x
        rw [hrhoc] at hxr
        linarith
      exact SmoothBumpFunction.cutoffChartRadiusSq_gradient_ne_zero (I := I) (G.metric t) b hcsource
        hxsource hxcore hxc Q
    have hlocal' : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x ∈ U,
        rho x < r → eta ≤ u t x := by
      intro t ht htnear x hx hxr
      exact hlocal t ht htnear x (hrV hxr)
    have hpos :=
      time_dependent_metric_with_drift_strong_maximum_principle_of_barrier_interior_region
      (I := I) G hT X u U hUopen hUint hu_cont hu_nonneg
      hu_time hu_mdiff hu_grad hu_super hrho hrho_nonneg hR hdelta heta
      hsublevel hlocal' hcompact hgrad
      (hgrad_cont rho hrho) (hheat_cont rho hrho) hrhoaR
    exact (haP ⟨ha.2, hpos⟩).elim
  have hUP : U ⊆ P :=
    hUconn.subset_of_closure_inter_subset hPopen
      ⟨c, hcU, ⟨hcU, hc⟩⟩ hPclosure
  exact (hUP hyU).2

theorem scalar_strong_maximum_principle_time_dependent_metric_with_drift_spatial
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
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
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    {c : M} (hc : 0 < u T c) (y : M) :
    0 < u T y := by
  let P : Set M := {x | 0 < u T x}
  have hTs : T ∈ Set.Icc (0 : Real) T := ⟨hT.le, le_rfl⟩
  have huT_cont : Continuous (u T) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hu_mdiff T hTs hT x).continuousAt
  have hPopen : IsOpen P := isOpen_lt continuous_const huT_cont
  have hPclosed : IsClosed P := by
    rw [← closure_subset_iff_isClosed]
    intro a ha
    by_cases haP : a ∈ P
    · exact haP
    let b : SmoothBumpFunction I a := Classical.choice inferInstance
    let Cchart : Real :=
      ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1
    have hCchart : 0 < Cchart := by
      dsimp [Cchart]
      linarith [norm_nonneg
        (toEuclidean (E := E)).symm.toContinuousLinearMap]
    let S : Set E :=
      Metric.ball (extChartAt I a a) (b.rIn / 2) ∩
        {z | ‖(toEuclidean (E := E)) (z - extChartAt I a a)‖ <
          b.rIn / (4 * Cchart)}
    have hSopen : IsOpen S := by
      exact Metric.isOpen_ball.inter (isOpen_lt (by fun_prop) (by fun_prop))
    have haS : extChartAt I a a ∈ S := by
      constructor
      · change dist (extChartAt I a a) (extChartAt I a a) < b.rIn / 2
        rw [dist_self]
        exact half_pos b.rIn_pos
      · change ‖(toEuclidean (E := E))
          (extChartAt I a a - extChartAt I a a)‖ < b.rIn / (4 * Cchart)
        rw [sub_self, map_zero, norm_zero]
        exact div_pos b.rIn_pos (mul_pos (by norm_num) hCchart)
    let U : Set M := (chartAt H a).source ∩ extChartAt I a ⁻¹' S
    have hUopen : IsOpen U := isOpen_extChartAt_preimage a hSopen
    have haU : a ∈ U := ⟨mem_chart_source H a, haS⟩
    obtain ⟨c, hcU, hcP⟩ := (mem_closure_iff.mp ha) U hUopen haU
    have hcsource : c ∈ (chartAt H a).source := hcU.1
    have hc_dist_half :
        dist (extChartAt I a c) (extChartAt I a a) < b.rIn / 2 := hcU.2.1
    have hc_dist :
        dist (extChartAt I a c) (extChartAt I a a) < b.rIn := by
      linarith [b.rIn_pos]
    have hc_eucl_small :
        ‖(toEuclidean (E := E))
          (extChartAt I a c - extChartAt I a a)‖ < b.rIn / (4 * Cchart) := hcU.2.2
    let s : Real :=
      (b.rIn - dist (extChartAt I a c) (extChartAt I a a)) / (2 * Cchart)
    have hs : 0 < s := by
      dsimp [s]
      exact div_pos (sub_pos.mpr hc_dist) (mul_pos (by norm_num) hCchart)
    have hsmall_lt_s : b.rIn / (4 * Cchart) < s := by
      have hden : 0 < 4 * Cchart := mul_pos (by norm_num) hCchart
      calc
        b.rIn / (4 * Cchart) <
            (2 * (b.rIn - dist (extChartAt I a c) (extChartAt I a a))) /
              (4 * Cchart) := by
          apply (div_lt_div_iff₀ hden hden).mpr
          nlinarith [hc_dist_half]
        _ = s := by
          dsimp [s]
          field_simp
          ring
    have hc_eucl : ‖(toEuclidean (E := E))
        (extChartAt I a c - extChartAt I a a)‖ < s :=
      hc_eucl_small.trans hsmall_lt_s
    let Q : Real := s ^ 2
    have hQ : 0 < Q := sq_pos_of_pos hs
    have hqaQ : strongChartRadiusSq (I := I) a c a < Q := by
      apply (sq_lt_sq₀ (norm_nonneg _) hs.le).mpr
      change ‖(toEuclidean (E := E))
        (extChartAt I a a - extChartAt I a c)‖ < s
      simpa only [map_sub, norm_sub_rev] using hc_eucl
    obtain ⟨delta, eta, hdelta, heta, V, hV, hlocal⟩ :=
      exists_positive_terminal_cylinder (M := M) hT.le u hu_cont hcP
    obtain ⟨r, hr, hrV⟩ := exists_strongPropagationRadius_sublevel_subset (I := I)
      b hcsource hQ hV
    let rho : M → Real := strongPropagationRadius (I := I) b c Q
    have hrho : ContMDiff I 𝓘(Real, Real) ∞ rho :=
      strongPropagationRadius_contMDiff (I := I) b Q
    have hrho_nonneg : ∀ x : M, 0 ≤ rho x :=
      strongPropagationRadius_nonneg (I := I) b hQ.le
    have hbc : b c = 1 := b.one_of_dist_le hcsource hc_dist.le
    have hrhoc : rho c = 0 := by
      simp [rho, strongPropagationRadius, strongChartRadiusSq, hbc]
    have hrhoa : rho a = strongChartRadiusSq (I := I) a c a := by
      simp [rho, strongPropagationRadius]
    let R : Real := (rho a + Q) / 2
    have hrhoaR : rho a < R := by
      dsimp [R]
      rw [hrhoa]
      linarith
    have hRQ : R < Q := by
      dsimp [R]
      rw [hrhoa]
      linarith
    have hR : 0 < R := lt_of_le_of_lt (hrho_nonneg a) hrhoaR
    have hcompact : IsCompact {x : M | r ≤ rho x ∧ rho x ≤ R} := by
      have hclosed : IsClosed (rho ⁻¹' Set.Icc r R) :=
        isClosed_Icc.preimage hrho.continuous
      change IsCompact (rho ⁻¹' Set.Icc r R)
      exact hclosed.isCompact
    have hgrad : ∀ t ∈ Set.Icc 0 T, ∀ x : M, r ≤ rho x → rho x ≤ R →
        gradientFun (I := I) (G.metric t) rho x ≠ 0 := by
      intro t _ x hxr hxR
      have hmidR : R < (R + Q) / 2 := by linarith
      have hmidQ : (R + Q) / 2 < Q := by linarith
      have hltmid : rho x < (R + Q) / 2 := hxR.trans_lt hmidR
      have hrad := strongPropagationRadius_lt_imp (I := I) b hmidQ hltmid
      have hbx : b x ≠ 0 := ne_of_gt hrad.1
      have hxsource : x ∈ (chartAt H a).source := by
        apply b.support_subset_source
        simpa [Function.mem_support] using hbx
      have hxcore :
          dist (extChartAt I a x) (extChartAt I a a) < b.rIn := by
        apply strongChartRadiusSq_lt_imp_mem_core (I := I) b hc_dist
        simpa [Q, s, Cchart] using hrad.2
      have hxc : x ≠ c := by
        intro heq
        subst x
        rw [hrhoc] at hxr
        linarith
      exact strongPropagationRadius_gradient_ne_zero (I := I) (G.metric t) b hcsource
        hxsource hxcore hxc Q
    have hlocal' : ∀ t ∈ Set.Icc 0 T, T - delta < t → ∀ x : M,
        rho x < r → eta ≤ u t x := by
      intro t ht htnear x hxr
      exact hlocal t ht htnear x (hrV hxr)
    have hpos :=
      time_dependent_metric_with_drift_strong_maximum_principle_of_barrier (I := I)
      G hT X u hu_cont hu_nonneg hu_time hu_mdiff hu_grad hu_super hrho
      hrho_nonneg hR hdelta heta hlocal' hcompact hgrad
      (hgrad_cont rho hrho) (hheat_cont rho hrho) hrhoaR
    exact (haP hpos).elim
  have hPuniv : P = Set.univ :=
    IsClopen.eq_univ ⟨hPclosed, hPopen⟩ ⟨c, hc⟩
  have hyP : y ∈ P := by rw [hPuniv]; exact Set.mem_univ y
  exact hyP

theorem scalar_strong_maximum_principle_time_dependent_metric_spatial
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) T))
    (hlaplacian_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        laplacianAt (I := I) G p.1 rho p.2)
        (spacetimeSlab (M := M) T))
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        laplacianAt (I := I) G t (u t) x)
    {c : M} (hc : 0 < u T c) (y : M) :
    0 < u T y := by
  let X : Real → (x : M) → TangentSpace I x := fun _ x => 0
  have hheat_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (spacetimeSlab (M := M) T) := by
    intro rho hrho
    simpa [heatOperatorWithDrift, driftTerm, gradientAt, X] using
      hlaplacian_cont rho hrho
  have hu_super' : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x := by
    intro t ht htpos x
    simpa [parabolicOperatorWithDrift, heatOperatorWithDrift, driftTerm,
      gradientAt, X] using hu_super t ht htpos x
  exact scalar_strong_maximum_principle_time_dependent_metric_with_drift_spatial
    (I := I) G hT X hgrad_cont hheat_cont u hu_cont hu_nonneg
      hu_time hu_mdiff hu_grad hu_super' hc y

private theorem time_dependent_metric_with_drift_lower_bound_from_positive_time
    [I.Boundaryless] [CompactSpace M]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T a m : Real} (ha : 0 < a) (haT : a ≤ T)
    (X : Real → (x : M) → TangentSpace I x)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    (hinit : ∀ x : M, m ≤ u a x) :
    ∀ t ∈ Set.Icc a T, ∀ x : M, m ≤ u t x := by
  let S : Real := T - a
  have hS : 0 ≤ S := sub_nonneg.mpr haT
  let v : Real → M → Real := fun s x => u (a + s) x - m
  let G' : MetricConnectionFamily (I := I) (M := M) Real :=
    shiftedStrongMetricFamily G a
  let X' : Real → (x : M) → TangentSpace I x := fun s x => X (a + s) x
  have hshift : a +ᵥ Set.Icc (0 : Real) S = Set.Icc a T := by
    dsimp [S]
    exact vadd_Icc_eq_Icc (a := a) (T := T)
  have hsub : Set.Icc a T ⊆ Set.Icc (0 : Real) T := by
    intro t ht
    exact ⟨ha.le.trans ht.1, ht.2⟩
  have hv_cont : ContinuousOn (fun p : Real × M => v p.1 p.2)
      (spacetimeSlab (M := M) S) := by
    have hmap : Set.MapsTo (fun p : Real × M => (a + p.1, p.2))
        (spacetimeSlab (M := M) S) (spacetimeSlab (M := M) T) := by
      intro p hp
      exact ⟨⟨by linarith [ha, hp.1.1], by dsimp [S] at hp; linarith [hp.1.2]⟩,
        Set.mem_univ p.2⟩
    have hcomp := hu_cont.comp (by fun_prop) hmap
    rw [show (fun p : Real × M => v p.1 p.2) =
        ((fun p : Real × M => u p.1 p.2) ∘
          fun p : Real × M => (a + p.1, p.2)) - fun _ => m by
      funext p
      rfl]
    exact hcomp.sub continuous_const.continuousOn
  have hv0 : ∀ x : M, 0 ≤ v 0 x := by
    intro x
    simpa [v] using sub_nonneg.mpr (hinit x)
  have hv_time : ∀ s ∈ Set.Icc 0 S, 0 < s → ∀ x : M,
      DifferentiableWithinAt Real (fun q => v q x) (Set.Icc 0 S) s := by
    intro s hs hspos x
    have hq : a + s ∈ Set.Icc (0 : Real) T := by
      apply hsub
      rw [← hshift]
      exact ⟨s, hs, rfl⟩
    have hqpos : 0 < a + s := by linarith
    have hmap : Set.MapsTo (fun q : Real => a + q)
        (Set.Icc 0 S) (Set.Icc 0 T) := by
      intro q hq'
      apply hsub
      rw [← hshift]
      exact ⟨q, hq', rfl⟩
    have hcomp := (hu_time (a + s) hq hqpos x).comp s
      (by fun_prop) hmap
    simpa [v] using hcomp.sub_const m
  have hv_mdiff : ∀ s ∈ Set.Icc 0 S, 0 < s → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (v s) x := by
    intro s hs hspos x
    have hq : a + s ∈ Set.Icc (0 : Real) T := by
      apply hsub
      rw [← hshift]
      exact ⟨s, hs, rfl⟩
    exact (hu_mdiff (a + s) hq (by linarith) x).sub mdifferentiableAt_const
  have hv_grad : ∀ s ∈ Set.Icc 0 S, 0 < s → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G'.metric s) (v s) y) x := by
    intro s hs hspos x
    have hq : a + s ∈ Set.Icc (0 : Real) T := by
      apply hsub
      rw [← hshift]
      exact ⟨s, hs, rfl⟩
    have hqpos : 0 < a + s := by linarith
    have heq : (fun y : M => gradientFun (I := I) (G'.metric s) (v s) y) =
        fun y : M => gradientFun (I := I) (G.metric (a + s)) (u (a + s)) y := by
      funext y
      rw [show v s = fun z => u (a + s) z - m from rfl]
      rw [gradientFun_sub (I := I) (G'.metric s)
        (hu_mdiff (a + s) hq hqpos y) mdifferentiableAt_const]
      rw [gradientFun_const, sub_zero]
      rfl
    rw [show (T% fun y : M =>
        gradientFun (I := I) (G'.metric s) (v s) y) =
        (T% fun y : M =>
          gradientFun (I := I) (G.metric (a + s)) (u (a + s)) y) by
      funext y
      simpa using congrFun heq y]
    exact hu_grad (a + s) hq hqpos x
  have hv_super : ∀ s ∈ Set.Icc 0 S, 0 < s → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G' S X' v s x := by
    intro s hs hspos x
    have hq : a + s ∈ Set.Icc (0 : Real) T := by
      apply hsub
      rw [← hshift]
      exact ⟨s, hs, rfl⟩
    have hqpos : 0 < a + s := by linarith
    have hderiv_shift := derivWithin_comp_const_add
      (fun q : Real => u q x) a (Set.Icc 0 S) s
    rw [hshift] at hderiv_shift
    have haTlt : a < T := by
      dsimp [S] at hs
      linarith [hs.2, hspos]
    have hqaT : a + s ∈ Set.Icc a T := by
      rw [← hshift]
      exact ⟨s, hs, rfl⟩
    have hderiv_subset := derivWithin_subset hsub
      ((uniqueDiffOn_Icc haTlt).uniqueDiffWithinAt hqaT)
      (hu_time (a + s) hq hqpos x)
    have hderiv : derivWithin (fun q => v q x) (Set.Icc 0 S) s =
        derivWithin (fun q => u q x) (Set.Icc 0 T) (a + s) := by
      rw [show (fun q => v q x) = fun q => u (a + q) x - m from rfl]
      rw [derivWithin_sub_const]
      exact hderiv_shift.trans hderiv_subset
    have hheat := heatOperatorWithDrift_sub_const (I := I) G' s
      (X' s) m (fun y => hu_mdiff (a + s) hq hqpos y) x
    unfold parabolicOperatorWithDrift
    rw [hderiv]
    rw [show heatOperatorWithDrift (I := I) G' s (X' s) (v s) x =
        heatOperatorWithDrift (I := I) G' s (X' s) (u (a + s)) x by
      simpa [v] using hheat]
    simpa [G', X', shiftedStrongMetricFamily, heatOperatorWithDrift, driftTerm,
      gradientAt, parabolicOperatorWithDrift] using
        hu_super (a + s) hq hqpos x
  have hv_nonneg := strict_barrier_positive_region (I := I) G' S X' v
    hv_cont hv0 hv_time hv_mdiff hv_grad
    (fun s hs hspos x _ => hv_super s hs hspos x)
  intro t ht x
  have hs : t - a ∈ Set.Icc (0 : Real) S := by
    dsimp [S]
    constructor <;> linarith [ht.1, ht.2]
  have hv := hv_nonneg (t - a) hs x
  simpa [v] using hv

private theorem time_dependent_metric_lower_bound_from_positive_time
    [I.Boundaryless] [CompactSpace M]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T a m : Real} (ha : 0 < a) (haT : a ≤ T)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        laplacianAt (I := I) G t (u t) x)
    (hinit : ∀ x : M, m ≤ u a x) :
    ∀ t ∈ Set.Icc a T, ∀ x : M, m ≤ u t x := by
  let X : Real → (x : M) → TangentSpace I x := fun _ x => 0
  have hu_super' : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x := by
    intro t ht htpos x
    simpa [parabolicOperatorWithDrift, heatOperatorWithDrift, driftTerm,
      gradientAt, X] using hu_super t ht htpos x
  exact time_dependent_metric_with_drift_lower_bound_from_positive_time
    (I := I) G ha haT X u hu_cont hu_time hu_mdiff hu_grad hu_super' hinit

private theorem scalar_strong_maximum_principle_time_dependent_metric_with_drift_spatial_at
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T t : Real} (ht : 0 < t) (htT : t ≤ T)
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
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ s ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u s x)
    (hu_time : ∀ s ∈ Set.Icc 0 T, 0 < s → ∀ x : M,
      DifferentiableWithinAt Real (fun q => u q x) (Set.Icc 0 T) s)
    (hu_mdiff : ∀ s ∈ Set.Icc 0 T, 0 < s → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u s) x)
    (hu_grad : ∀ s ∈ Set.Icc 0 T, 0 < s → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric s) (u s) y) x)
    (hu_super : ∀ s ∈ Set.Icc 0 T, 0 < s → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u s x)
    {c : M} (hc : 0 < u t c) (y : M) :
    0 < u t y := by
  have hsub : Set.Icc (0 : Real) t ⊆ Set.Icc 0 T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans htT⟩
  have hgrad_cont' : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) t) := by
    intro rho hrho
    exact (hgrad_cont rho hrho).mono fun p hp => ⟨hsub hp.1, hp.2⟩
  have hheat_cont' : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (spacetimeSlab (M := M) t) := by
    intro rho hrho
    exact (hheat_cont rho hrho).mono fun p hp => ⟨hsub hp.1, hp.2⟩
  have hu_time' : ∀ s ∈ Set.Icc 0 t, 0 < s → ∀ x : M,
      DifferentiableWithinAt Real (fun q => u q x) (Set.Icc 0 t) s := by
    intro s hs hspos x
    exact (hu_time s (hsub hs) hspos x).mono hsub
  have hu_mdiff' : ∀ s ∈ Set.Icc 0 t, 0 < s → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u s) x := by
    intro s hs hspos x
    exact hu_mdiff s (hsub hs) hspos x
  have hu_grad' : ∀ s ∈ Set.Icc 0 t, 0 < s → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric s) (u s) y) x := by
    intro s hs hspos x
    exact hu_grad s (hsub hs) hspos x
  have hu_super' : ∀ s ∈ Set.Icc 0 t, 0 < s → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G t X u s x := by
    intro s hs hspos x
    have hderiv := derivWithin_subset hsub
      ((uniqueDiffOn_Icc ht).uniqueDiffWithinAt hs)
      (hu_time s (hsub hs) hspos x)
    rw [parabolicOperatorWithDrift_eq, hderiv]
    exact hu_super s (hsub hs) hspos x
  exact scalar_strong_maximum_principle_time_dependent_metric_with_drift_spatial
    (I := I) G ht X hgrad_cont' hheat_cont' u
    (hu_cont.mono fun p hp => ⟨hsub hp.1, hp.2⟩)
    (fun s hs x => hu_nonneg s (hsub hs) x) hu_time' hu_mdiff'
    hu_grad' hu_super' hc y

private theorem scalar_strong_maximum_principle_time_dependent_metric_spatial_at
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T t : Real} (ht : 0 < t) (htT : t ≤ T)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) T))
    (hlaplacian_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        laplacianAt (I := I) G p.1 rho p.2)
        (spacetimeSlab (M := M) T))
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ s ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u s x)
    (hu_time : ∀ s ∈ Set.Icc 0 T, 0 < s → ∀ x : M,
      DifferentiableWithinAt Real (fun q => u q x) (Set.Icc 0 T) s)
    (hu_mdiff : ∀ s ∈ Set.Icc 0 T, 0 < s → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u s) x)
    (hu_grad : ∀ s ∈ Set.Icc 0 T, 0 < s → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric s) (u s) y) x)
    (hu_super : ∀ s ∈ Set.Icc 0 T, 0 < s → ∀ x : M,
      0 ≤ derivWithin (fun q => u q x) (Set.Icc 0 T) s -
        laplacianAt (I := I) G s (u s) x)
    {c : M} (hc : 0 < u t c) (y : M) :
    0 < u t y := by
  let X : Real → (x : M) → TangentSpace I x := fun _ x => 0
  have hheat_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (spacetimeSlab (M := M) T) := by
    intro rho hrho
    simpa [heatOperatorWithDrift, driftTerm, gradientAt, X] using
      hlaplacian_cont rho hrho
  have hu_super' : ∀ s ∈ Set.Icc 0 T, 0 < s → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u s x := by
    intro s hs hspos x
    simpa [parabolicOperatorWithDrift, heatOperatorWithDrift, driftTerm,
      gradientAt, X] using hu_super s hs hspos x
  exact
    scalar_strong_maximum_principle_time_dependent_metric_with_drift_spatial_at
      (I := I) G ht htT X hgrad_cont hheat_cont u hu_cont hu_nonneg
        hu_time hu_mdiff hu_grad hu_super' hc y

theorem scalar_strong_maximum_principle_time_dependent_metric_with_drift
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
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
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    {y : M} (hy : u T y = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, u t x = 0 := by
  intro t ht x
  apply le_antisymm (le_of_not_gt ?_) (hu_nonneg t ht x)
  intro htx
  obtain ⟨a, ha, haT, c, hc⟩ :
      ∃ a : Real, 0 < a ∧ a ≤ T ∧ ∃ c : M, 0 < u a c := by
    by_cases ht0 : t = 0
    · subst t
      obtain ⟨a, haI, haPos⟩ :=
        exists_positive_time_of_initial_value (M := M) hT u hu_cont htx
      exact ⟨a, haI.1, haI.2, x, haPos⟩
    · exact ⟨t, lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2, x, htx⟩
  have hslice : ∀ z : M, 0 < u a z := by
    intro z
    exact
      scalar_strong_maximum_principle_time_dependent_metric_with_drift_spatial_at
        (I := I) G ha haT X hgrad_cont hheat_cont u hu_cont hu_nonneg
          hu_time hu_mdiff hu_grad hu_super hc z
  have hua_cont : Continuous (u a) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (hu_mdiff a ⟨ha.le, haT⟩ ha z).continuousAt
  obtain ⟨xm, _, hxmin⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set M)).exists_isMinOn
      Set.univ_nonempty hua_cont.continuousOn
  let m : Real := u a xm
  have hm : 0 < m := hslice xm
  have hinit : ∀ z : M, m ≤ u a z := by
    intro z
    exact hxmin (Set.mem_univ z)
  have hlower :=
    time_dependent_metric_with_drift_lower_bound_from_positive_time (I := I)
      G ha haT X u hu_cont hu_time hu_mdiff hu_grad hu_super hinit
      T ⟨haT, le_rfl⟩ y
  rw [hy] at hlower
  exact (not_lt_of_ge hlower hm).elim

theorem scalar_strong_maximum_principle_time_dependent_metric_with_drift_positive
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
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
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x)
    {t : Real} (ht : t ∈ Set.Icc 0 T) {x : M} (hx : 0 < u t x)
    (y : M) :
    0 < u T y := by
  by_contra hy
  have hy0 : u T y = 0 := le_antisymm (le_of_not_gt hy)
    (hu_nonneg T ⟨hT.le, le_rfl⟩ y)
  have hpast :=
    scalar_strong_maximum_principle_time_dependent_metric_with_drift (I := I)
      G hT X hgrad_cont hheat_cont u hu_cont hu_nonneg hu_time
        hu_mdiff hu_grad hu_super hy0 t ht x
  linarith

theorem scalar_strong_maximum_principle_time_dependent_metric
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) T))
    (hlaplacian_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        laplacianAt (I := I) G p.1 rho p.2)
        (spacetimeSlab (M := M) T))
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        laplacianAt (I := I) G t (u t) x)
    {y : M} (hy : u T y = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, u t x = 0 := by
  intro t ht x
  apply le_antisymm (le_of_not_gt ?_) (hu_nonneg t ht x)
  intro htx
  obtain ⟨a, ha, haT, c, hc⟩ :
      ∃ a : Real, 0 < a ∧ a ≤ T ∧ ∃ c : M, 0 < u a c := by
    by_cases ht0 : t = 0
    · subst t
      obtain ⟨a, haI, haPos⟩ :=
        exists_positive_time_of_initial_value (M := M) hT u hu_cont htx
      exact ⟨a, haI.1, haI.2, x, haPos⟩
    · exact ⟨t, lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2, x, htx⟩
  have hslice : ∀ z : M, 0 < u a z := by
    intro z
    exact scalar_strong_maximum_principle_time_dependent_metric_spatial_at (I := I)
      G ha haT hgrad_cont hlaplacian_cont u hu_cont hu_nonneg hu_time
      hu_mdiff hu_grad hu_super hc z
  have hua_cont : Continuous (u a) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (hu_mdiff a ⟨ha.le, haT⟩ ha z).continuousAt
  obtain ⟨xm, _, hxmin⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set M)).exists_isMinOn
      Set.univ_nonempty hua_cont.continuousOn
  let m : Real := u a xm
  have hm : 0 < m := hslice xm
  have hinit : ∀ z : M, m ≤ u a z := by
    intro z
    exact hxmin (Set.mem_univ z)
  have hlower := time_dependent_metric_lower_bound_from_positive_time (I := I)
    G ha haT u hu_cont hu_time hu_mdiff hu_grad hu_super hinit
    T ⟨haT, le_rfl⟩ y
  rw [hy] at hlower
  exact (not_lt_of_ge hlower hm).elim

theorem scalar_strong_maximum_principle_time_dependent_metric_positive
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) T))
    (hlaplacian_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        laplacianAt (I := I) G p.1 rho p.2)
        (spacetimeSlab (M := M) T))
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        laplacianAt (I := I) G t (u t) x)
    {t : Real} (ht : t ∈ Set.Icc 0 T) {x : M} (hx : 0 < u t x)
    (y : M) :
    0 < u T y := by
  by_contra hy
  have hy0 : u T y = 0 := le_antisymm (le_of_not_gt hy)
    (hu_nonneg T ⟨hT.le, le_rfl⟩ y)
  have hpast := scalar_strong_maximum_principle_time_dependent_metric (I := I)
    G hT hgrad_cont hlaplacian_cont u hu_cont hu_nonneg hu_time
    hu_mdiff hu_grad hu_super hy0 t ht x
  linarith

private theorem time_dependent_potential_exp_rescale_super
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (V : Real → M → Real) (L : Real)
    (u : Real → M → Real)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        laplacianAt (I := I) G t (u t) x - V t x * u t x)
    (hV : ∀ t ∈ Set.Icc 0 T, ∀ x : M, L ≤ V t x) :
    ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ derivWithin
          (fun s => Real.exp (-L * s) * u s x) (Set.Icc 0 T) t -
        laplacianAt (I := I) G t
          (fun y => Real.exp (-L * t) * u t y) x := by
  let X : Real → (x : M) → TangentSpace I x := fun _ x => 0
  intro t ht htpos x
  have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t :=
    (uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht
  have hscale : DifferentiableWithinAt Real
      (fun s => Real.exp (-L * s)) (Set.Icc 0 T) t := by
    exact ((Real.hasDerivAt_exp (-L * t)).comp t
      ((hasDerivAt_id t).const_mul (-L))).differentiableAt.differentiableWithinAt
  have hident := parabolic_exp_rescale_identity (I := I)
    G T L X u t huniq (hu_mdiff t ht htpos) x
    (hu_grad t ht htpos x) (hu_time t ht htpos x) hscale
  have hVu : 0 ≤ (V t x - L) * u t x :=
    mul_nonneg (sub_nonneg.mpr (hV t ht x)) (hu_nonneg t ht x)
  have hop : parabolicOperatorWithDrift (I := I) G T X u t x =
      derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        laplacianAt (I := I) G t (u t) x := by
    rw [parabolicOperatorWithDrift_eq]
    rw [show X t = (fun y : M => (0 : TangentSpace I y)) from rfl]
    rw [heatOperatorWithDrift_zero_drift, heatOperator_eq_laplacianAt]
  have hbase : 0 ≤
      parabolicOperatorWithDrift (I := I) G T X u t x - L * u t x := by
    rw [hop]
    linarith [hu_super t ht htpos x]
  have hzP : 0 ≤ parabolicOperatorWithDrift (I := I) G T X
      (fun s y => Real.exp (-L * s) * u s y) t x := by
    rw [hident]
    exact mul_nonneg (Real.exp_pos _).le hbase
  rw [parabolicOperatorWithDrift_eq] at hzP
  rw [show X t = (fun y : M => (0 : TangentSpace I y)) from rfl] at hzP
  rw [heatOperatorWithDrift_zero_drift, heatOperator_eq_laplacianAt] at hzP
  exact hzP

theorem scalar_strong_maximum_principle_time_dependent_metric_with_potential
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) T))
    (hlaplacian_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        laplacianAt (I := I) G p.1 rho p.2)
        (spacetimeSlab (M := M) T))
    (V : Real → M → Real) (L : Real)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        laplacianAt (I := I) G t (u t) x - V t x * u t x)
    (hV : ∀ t ∈ Set.Icc 0 T, ∀ x : M, L ≤ V t x)
    {y : M} (hy : u T y = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, u t x = 0 := by
  let z : Real → M → Real := fun t x => Real.exp (-L * t) * u t x
  have hz_cont : ContinuousOn (fun p : Real × M => z p.1 p.2)
      (spacetimeSlab (M := M) T) := by
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst)).continuousOn.mul hu_cont
  have hz_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ z t x := by
    intro t ht x
    exact mul_nonneg (Real.exp_pos _).le (hu_nonneg t ht x)
  have hscale_time : ∀ t : Real,
      DifferentiableWithinAt Real (fun s => Real.exp (-L * s))
        (Set.Icc 0 T) t := by
    intro t
    exact ((Real.hasDerivAt_exp (-L * t)).comp t
      ((hasDerivAt_id t).const_mul (-L))).differentiableAt.differentiableWithinAt
  have hz_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => z s x) (Set.Icc 0 T) t := by
    intro t ht htpos x
    exact (hscale_time t).mul (hu_time t ht htpos x)
  have hz_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (z t) x := by
    intro t ht htpos x
    exact (hu_mdiff t ht htpos x).const_smul (Real.exp (-L * t))
  have hz_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (z t) y) x := by
    intro t ht htpos x
    have heq :
        (T% fun y : M => gradientFun (I := I) (G.metric t) (z t) y) =
          (T% fun y : M => Real.exp (-L * t) •
            gradientFun (I := I) (G.metric t) (u t) y) := by
      funext y
      apply congrArg (fun q =>
        (⟨y, q⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      change gradientFun (I := I) (G.metric t)
        (Real.exp (-L * t) • u t) y = _
      exact gradientFun_const_smul (I := I) (G.metric t)
        (Real.exp (-L * t)) (hu_mdiff t ht htpos y)
    rw [heq]
    exact mdifferentiableAt_const.smul_section (hu_grad t ht htpos x)
  have hz_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ derivWithin (fun s => z s x) (Set.Icc 0 T) t -
        laplacianAt (I := I) G t (z t) x := by
    simpa only [z] using time_dependent_potential_exp_rescale_super (I := I)
      G hT V L u hu_nonneg hu_time hu_mdiff hu_grad hu_super hV
  have hzy : z T y = 0 := by simp [z, hy]
  have hzzero := scalar_strong_maximum_principle_time_dependent_metric (I := I)
    G hT hgrad_cont hlaplacian_cont z hz_cont hz_nonneg hz_time
    hz_mdiff hz_grad hz_super hzy
  intro t ht x
  have hz := hzzero t ht x
  change Real.exp (-L * t) * u t x = 0 at hz
  exact (mul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _)

theorem scalar_strong_maximum_principle_time_dependent_metric_with_potential_positive
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) T))
    (hlaplacian_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        laplacianAt (I := I) G p.1 rho p.2)
        (spacetimeSlab (M := M) T))
    (V : Real → M → Real) (L : Real)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        laplacianAt (I := I) G t (u t) x - V t x * u t x)
    (hV : ∀ t ∈ Set.Icc 0 T, ∀ x : M, L ≤ V t x)
    {t : Real} (ht : t ∈ Set.Icc 0 T) {x : M} (hx : 0 < u t x)
    (y : M) :
    0 < u T y := by
  by_contra hy
  have hy0 : u T y = 0 := le_antisymm (le_of_not_gt hy)
    (hu_nonneg T ⟨hT.le, le_rfl⟩ y)
  have hpast :=
    scalar_strong_maximum_principle_time_dependent_metric_with_potential (I := I)
      G hT hgrad_cont hlaplacian_cont V L u hu_cont hu_nonneg hu_time
      hu_mdiff hu_grad hu_super hV hy0 t ht x
  linarith

theorem scalar_strong_maximum_principle_time_dependent_metric_with_drift_and_potential
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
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
    (V : Real → M → Real) (L : Real)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x -
        V t x * u t x)
    (hV : ∀ t ∈ Set.Icc 0 T, ∀ x : M, L ≤ V t x)
    {y : M} (hy : u T y = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, u t x = 0 := by
  let z : Real → M → Real := fun t x => Real.exp (-L * t) * u t x
  have hz_cont : ContinuousOn (fun p : Real × M => z p.1 p.2)
      (spacetimeSlab (M := M) T) := by
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst)).continuousOn.mul hu_cont
  have hz_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ z t x := by
    intro t ht x
    exact mul_nonneg (Real.exp_pos _).le (hu_nonneg t ht x)
  have hz_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => z s x) (Set.Icc 0 T) t := by
    intro t ht htpos x
    have hscale : DifferentiableWithinAt Real
        (fun s => Real.exp (-L * s)) (Set.Icc 0 T) t := by
      exact ((Real.hasDerivAt_exp (-L * t)).comp t
        ((hasDerivAt_id t).const_mul (-L))).differentiableAt.differentiableWithinAt
    exact hscale.mul (hu_time t ht htpos x)
  have hz_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (z t) x := by
    intro t ht htpos x
    exact (hu_mdiff t ht htpos x).const_smul (Real.exp (-L * t))
  have hz_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (z t) y) x := by
    intro t ht htpos x
    have heq :
        (T% fun y : M => gradientFun (I := I) (G.metric t) (z t) y) =
          (T% fun y : M => Real.exp (-L * t) •
            gradientFun (I := I) (G.metric t) (u t) y) := by
      funext y
      apply congrArg (fun q =>
        (⟨y, q⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      change gradientFun (I := I) (G.metric t)
        (Real.exp (-L * t) • u t) y = _
      exact gradientFun_const_smul (I := I) (G.metric t)
        (Real.exp (-L * t)) (hu_mdiff t ht htpos y)
    rw [heq]
    exact mdifferentiableAt_const.smul_section (hu_grad t ht htpos x)
  have hz_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X z t x := by
    intro t ht htpos x
    simpa only [z] using parabolic_exp_rescale_nonneg_of_potential (I := I)
      G T hT L X V u t ht (hu_mdiff t ht htpos) x
        (hu_grad t ht htpos x) (hu_time t ht htpos x)
        (hu_nonneg t ht x) (hV t ht x) (hu_super t ht htpos x)
  have hzy : z T y = 0 := by simp [z, hy]
  have hzzero :=
    scalar_strong_maximum_principle_time_dependent_metric_with_drift (I := I)
      G hT X hgrad_cont hheat_cont z hz_cont hz_nonneg hz_time
        hz_mdiff hz_grad hz_super hzy
  intro t ht x
  have hz := hzzero t ht x
  change Real.exp (-L * t) * u t x = 0 at hz
  exact (mul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _)

theorem scalar_strong_maximum_principle_time_dependent_metric_with_drift_and_potential_positive
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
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
    (V : Real → M → Real) (L : Real)
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_super : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      0 ≤ parabolicOperatorWithDrift (I := I) G T X u t x -
        V t x * u t x)
    (hV : ∀ t ∈ Set.Icc 0 T, ∀ x : M, L ≤ V t x)
    {t : Real} (ht : t ∈ Set.Icc 0 T) {x : M} (hx : 0 < u t x)
    (y : M) :
    0 < u T y := by
  by_contra hy
  have hy0 : u T y = 0 := le_antisymm (le_of_not_gt hy)
    (hu_nonneg T ⟨hT.le, le_rfl⟩ y)
  have hpast :=
    scalar_strong_maximum_principle_time_dependent_metric_with_drift_and_potential
      (I := I) G hT X hgrad_cont hheat_cont V L u hu_cont hu_nonneg
        hu_time hu_mdiff hu_grad hu_super hV hy0 t ht x
  linarith

theorem scalar_strong_maximum_principle_fixed_metric_spatial
    [I.Boundaryless]
    [T2Space M] [ConnectedSpace M]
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
    {c : M} (hc : 0 < u T c) (y : M) :
    0 < u T y := by
  apply scalar_strong_maximum_principle_fixed_metric_with_drift_spatial (I := I)
    g hT (fun _ x => (0 : TangentSpace I x)) (C := 0) le_rfl
    (fun _ _ _ => by simp) u hu_cont hu_nonneg hu_time hu_space
  · intro t ht htpos x
    simpa using hu_super t ht htpos x
  · exact hc

theorem scalar_strong_maximum_principle_fixed_metric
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
    {y : M} (hy : u T y = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, u t x = 0 := by
  apply scalar_strong_maximum_principle_fixed_metric_with_drift (I := I)
    g hT (fun _ x => (0 : TangentSpace I x)) (C := 0) le_rfl
    (fun _ _ _ => by simp) u hu_cont hu_nonneg hu_time hu_space
  · intro t ht htpos x
    simpa using hu_super t ht htpos x
  · exact hy

theorem scalar_strong_maximum_principle_fixed_metric_positive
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
    {t : Real} (ht : t ∈ Set.Icc 0 T) {x : M} (hx : 0 < u t x)
    (y : M) :
    0 < u T y := by
  apply scalar_strong_maximum_principle_fixed_metric_with_drift_positive (I := I)
    g hT (fun _ x => (0 : TangentSpace I x)) (C := 0) le_rfl
    (fun _ _ _ => by simp) u hu_cont hu_nonneg hu_time hu_space
  · intro s hs hspos z
    simpa using hu_super s hs hspos z
  · exact ht
  · exact hx

private theorem potential_exp_rescale_super
    [I.Boundaryless] [T2Space M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (V : Real → M → Real) (L : Real)
    (u : Real → M → Real)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_space : ∀ t ∈ Set.Icc 0 T, 0 < t →
      ContMDiff I 𝓘(Real, Real) ∞ (u t))
    (hz_space : ∀ t ∈ Set.Icc 0 T, 0 < t →
      ContMDiff I 𝓘(Real, Real) ∞
        (fun y => Real.exp (-L * t) * u t y))
    (hu_super : ∀ (t : Real) (ht : t ∈ Set.Icc 0 T) (htpos : 0 < t)
      (x : M),
      0 ≤ derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (u t) x)) -
        V t x * u t x)
    (hV : ∀ t ∈ Set.Icc 0 T, ∀ x : M, L ≤ V t x) :
    ∀ (t : Real) (ht : t ∈ Set.Icc 0 T) (htpos : 0 < t) (x : M),
      0 ≤ derivWithin
          (fun s => Real.exp (-L * s) * u s x) (Set.Icc 0 T) t -
        (ΔG (I := I) g
            ⟨fun y => Real.exp (-L * t) * u t y, hz_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g
            (fun y => Real.exp (-L * t) * u t y) x)) := by
  let G : MetricConnectionFamily (I := I) (M := M) Real :=
    globalStrongStaticMetricFamily (I := I) g
  intro t ht htpos x
  have hscale_time : DifferentiableWithinAt Real
      (fun s => Real.exp (-L * s)) (Set.Icc 0 T) t := by
    exact ((Real.hasDerivAt_exp (-L * t)).comp t
      ((hasDerivAt_id t).const_mul (-L))).differentiableAt.differentiableWithinAt
  have hu_mdiff : ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) y := fun y =>
    (hu_space t ht htpos).mdifferentiable (by simp) y
  have hu_grad : MDiffAt
      (T% fun y : M => gradientFun (I := I) g (u t) y) x :=
    gradientFun_mdiffAt (I := I) g (hu_space t ht htpos) x
  have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t :=
    (uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht
  have hident := parabolic_exp_rescale_identity (I := I)
    G T L X u t huniq hu_mdiff x (by simpa [G] using hu_grad)
    (hu_time t ht htpos x) hscale_time
  have hbase : 0 ≤
      derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (u t) x)) -
        L * u t x := by
    have hVu : 0 ≤ (V t x - L) * u t x :=
      mul_nonneg (sub_nonneg.mpr (hV t ht x)) (hu_nonneg t ht x)
    linarith [hu_super t ht htpos x]
  have hopEq := globalStrongStaticMetricFamily_parabolicOperator (I := I)
    g T X u (hu_space t ht htpos) x
  have hopEqG : parabolicOperatorWithDrift (I := I) G T X u t x =
      derivWithin (fun s => u s x) (Set.Icc 0 T) t -
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (u t) x)) := by
    simpa only [G] using hopEq
  have hoperator : 0 ≤
      parabolicOperatorWithDrift (I := I) G T X u t x - L * u t x := by
    rw [hopEqG]
    exact hbase
  have hzP : 0 ≤ parabolicOperatorWithDrift (I := I) G T X
      (fun s y => Real.exp (-L * s) * u s y) t x := by
    rw [hident]
    exact mul_nonneg (Real.exp_pos _).le hoperator
  have hopZ := globalStrongStaticMetricFamily_parabolicOperator (I := I)
    g T X (fun s y => Real.exp (-L * s) * u s y)
      (hz_space t ht htpos) x
  have hopZG : parabolicOperatorWithDrift (I := I) G T X
      (fun s y => Real.exp (-L * s) * u s y) t x =
      derivWithin (fun s => Real.exp (-L * s) * u s x) (Set.Icc 0 T) t -
        (ΔG (I := I) g
            ⟨fun y => Real.exp (-L * t) * u t y, hz_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g
            (fun y => Real.exp (-L * t) * u t y) x)) := by
    simpa only [G] using hopZ
  rw [hopZG] at hzP
  exact hzP

theorem scalar_strong_maximum_principle_fixed_metric_with_drift_and_potential
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    {C : Real} (hC : 0 ≤ C)
    (hX : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      g.inner x (X t x) (X t x) ≤ C)
    (V : Real → M → Real) (L : Real)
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
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (u t) x)) -
        V t x * u t x)
    (hV : ∀ t ∈ Set.Icc 0 T, ∀ x : M, L ≤ V t x)
    {y : M} (hy : u T y = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, u t x = 0 := by
  let z : Real → M → Real := fun t x => Real.exp (-L * t) * u t x
  have hz_cont : ContinuousOn (fun p : Real × M => z p.1 p.2)
      (spacetimeSlab (M := M) T) := by
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst)).continuousOn.mul hu_cont
  have hz_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ z t x := by
    intro t ht x
    exact mul_nonneg (Real.exp_pos _).le (hu_nonneg t ht x)
  have hz_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => z s x) (Set.Icc 0 T) t := by
    intro t ht htpos x
    have hscale : DifferentiableWithinAt Real
        (fun s => Real.exp (-L * s)) (Set.Icc 0 T) t := by
      exact ((Real.hasDerivAt_exp (-L * t)).comp t
        ((hasDerivAt_id t).const_mul (-L))).differentiableAt.differentiableWithinAt
    exact hscale.mul (hu_time t ht htpos x)
  have hz_space : ∀ t ∈ Set.Icc 0 T, 0 < t →
      ContMDiff I 𝓘(Real, Real) ∞ (z t) := by
    intro t ht htpos
    exact contMDiff_const.mul (hu_space t ht htpos)
  have hz_super := potential_exp_rescale_super (I := I) g hT X V L u
    hu_nonneg hu_time hu_space hz_space hu_super hV
  have hzy : z T y = 0 := by simp [z, hy]
  have hzzero := scalar_strong_maximum_principle_fixed_metric_with_drift (I := I)
    g hT X hC hX z hz_cont hz_nonneg hz_time hz_space hz_super hzy
  intro t ht x
  have hz := hzzero t ht x
  change Real.exp (-L * t) * u t x = 0 at hz
  exact (mul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _)

theorem scalar_strong_maximum_principle_fixed_metric_with_drift_and_potential_positive
    [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    {C : Real} (hC : 0 ≤ C)
    (hX : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      g.inner x (X t x) (X t x) ≤ C)
    (V : Real → M → Real) (L : Real)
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
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ x +
          g.inner x (X t x) (gradientFun (I := I) g (u t) x)) -
        V t x * u t x)
    (hV : ∀ t ∈ Set.Icc 0 T, ∀ x : M, L ≤ V t x)
    {t : Real} (ht : t ∈ Set.Icc 0 T) {x : M} (hx : 0 < u t x)
    (y : M) :
    0 < u T y := by
  by_contra hy
  have hy0 : u T y = 0 := le_antisymm (le_of_not_gt hy)
    (hu_nonneg T ⟨hT.le, le_rfl⟩ y)
  have hpast := scalar_strong_maximum_principle_fixed_metric_with_drift_and_potential
    (I := I) g hT X hC hX V L u hu_cont
    hu_nonneg hu_time hu_space hu_super hV hy0 t ht x
  linarith

end

end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Strong.lean ======
