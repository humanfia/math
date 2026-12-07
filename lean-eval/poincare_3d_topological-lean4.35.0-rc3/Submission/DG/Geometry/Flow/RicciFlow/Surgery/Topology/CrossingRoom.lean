-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabGradientScalarControl.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BackwardTraceScalarControl.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CrossingRoom.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.Derivative.ClippedReciprocal
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalSliceNoncollapse
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalarTime
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabEndpoints
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapScalar
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingScalar
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SlabPointPicking

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabGradientScalarControl.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [T2Space M] {D : RealTimeInterval}

theorem scalar_le_four_mul_max_of_gradient_bound (S : SolutionOn (I := I) (M := M) D)
    {Cgrad : ℝ≥0} {qcan t r : ℝ} {x y : M}
    (hgrad : ∀ w, qcan < S.scalar t w → ∀ v : TangentSpace I w,
      |scalarDifferential (I := I) S t w v| ≤
        Cgrad * S.scalar t w * Real.sqrt (S.scalar t w) *
          Real.sqrt ((S.base.metric t).inner w v v))
    (hx : 0 < S.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (S.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := I) (S.base.metric t) x r) :
    S.scalar t y ≤ 4 * max (S.scalar t x) qcan := by
  set N := max (S.scalar t x) qcan with hNdef
  have hN : 0 < N := hx.trans_le (le_max_left _ _)
  set m := Real.sqrt N with hmdef
  have hm : 0 < m := Real.sqrt_pos.2 hN
  have hmsq : m ^ 2 = N := Real.sq_sqrt hN.le
  have hC : (0 : ℝ) ≤ Cgrad := Cgrad.coe_nonneg
  set r0 := max r 0 with hr0def
  have hr0 : 0 ≤ r0 := le_max_right _ _
  have hy0 : y ∈ riemannianClosedBallOf (I := I) (S.base.metric t) x r0 :=
    riemannianClosedBallOf_mono (I := I) _ _ (le_max_left _ _) hy
  have hr0b : (Cgrad : ℝ) * r0 * m ≤ 1 / 4 := by
    rcases le_total r 0 with h | h
    · rw [hr0def, max_eq_right h]
      norm_num
    · rwa [hr0def, max_eq_left h]
  set η := 1 / (16 * ((Cgrad : ℝ) + 1) * m) with hηdef
  have hη : 0 < η := by positivity
  have hηb : (Cgrad : ℝ) * η * m ≤ 1 / 16 := by
    rw [hηdef, show (Cgrad : ℝ) * (1 / (16 * ((Cgrad : ℝ) + 1) * m)) * m =
      (Cgrad : ℝ) / (16 * ((Cgrad : ℝ) + 1)) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨gam, hgam, hgam0, hgam1, hspeed⟩ :=
    exists_path_lintegral_speed_lt_of_mem_closedBall (I := I) (S.base.metric t) hr0 hη hy0
  have hcont : ContinuousOn (fun sig : ℝ => S.scalar t (gam sig)) (Icc 0 1) :=
    (((scalarSmoothOfSolution (I := I) S t).continuous).comp hgam.continuous).continuousOn
  have hkey : ∀ τ ∈ Icc (0 : ℝ) 1, (fun sig : ℝ => S.scalar t (gam sig)) τ ≤ 4 * N := by
    refine forall_le_of_no_crossing (B := 9 / 4 * N) (by linarith) hcont ?_
    intro uu vv h0u huv hv1 hge hstart hend
    have hsub : Icc uu vv ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0u hv1
    have hpos : ∀ w ∈ Icc uu vv, 0 < S.scalar t (gam w) := fun w hw =>
      lt_of_lt_of_le (by positivity) (hge w hw)
    have hqw : ∀ w ∈ Icc uu vv, qcan < S.scalar t (gam w) := fun w hw =>
      lt_of_lt_of_le (by linarith [le_max_right (S.scalar t x) qcan]) (hge w hw)
    have hderiv : ∀ w ∈ Icc uu vv,
        HasDerivAt (fun sig : ℝ => (Real.sqrt (S.scalar t (gam sig)))⁻¹)
          (-(1 / (2 * Real.sqrt (S.scalar t (gam w))) *
              scalarDifferential (I := I) S t (gam w)
                (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))) /
              Real.sqrt (S.scalar t (gam w)) ^ 2) w := fun w hw =>
      hasDerivAt_inv_sqrt (hasDerivAt_scalar_comp (I := I) S t hgam w) (hpos w hw)
    have hbdd : ∀ w ∈ Icc uu vv,
        |-(1 / (2 * Real.sqrt (S.scalar t (gam w))) *
            scalarDifferential (I := I) S t (gam w)
              (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))) /
            Real.sqrt (S.scalar t (gam w)) ^ 2| ≤
          (Cgrad : ℝ) / 2 * Real.sqrt ((S.base.metric t).inner (gam w)
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))) := by
      intro w hw
      refine abs_deriv_inv_sqrt_le (hpos w hw) ?_
      have hgd := hgrad (gam w) (hqw w hw) (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
      refine hgd.trans_eq ?_
      ring
    have hbud := abs_sub_le_of_hasDerivAt_of_lintegral_le
      (f := fun sig : ℝ => (Real.sqrt (S.scalar t (gam sig)))⁻¹)
      (a := uu) (b := vv)
      (v := fun w : ℝ => Real.sqrt ((S.base.metric t).inner (gam w)
        (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
        (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))))
      huv hsub (by positivity) (by positivity) hderiv hbdd hspeed.le
    have hstart' : S.scalar t (gam uu) ≤ max (9 / 4 * N) (S.scalar t (gam 0)) := hstart
    rw [hgam0] at hstart'
    have hstart2 : S.scalar t (gam uu) ≤ 9 / 4 * N :=
      hstart'.trans (max_le le_rfl ((le_max_left (S.scalar t x) qcan).trans (by linarith)))
    have hend' : 4 * N ≤ S.scalar t (gam vv) := hend
    have hsu : Real.sqrt (S.scalar t (gam uu)) ≤ 3 / 2 * m := by
      calc Real.sqrt (S.scalar t (gam uu)) ≤ Real.sqrt ((3 / 2 * m) ^ 2) :=
            Real.sqrt_le_sqrt (by rw [mul_pow, hmsq]; linarith)
        _ = 3 / 2 * m := Real.sqrt_sq (by positivity)
    have hsv : 2 * m ≤ Real.sqrt (S.scalar t (gam vv)) := by
      calc 2 * m = Real.sqrt ((2 * m) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (S.scalar t (gam vv)) :=
            Real.sqrt_le_sqrt (by rw [mul_pow, hmsq]; linarith)
    have hA : (3 / 2 * m)⁻¹ ≤ (Real.sqrt (S.scalar t (gam uu)))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (hpos uu (left_mem_Icc.2 huv))) hsu
    have hB : (Real.sqrt (S.scalar t (gam vv)))⁻¹ ≤ (2 * m)⁻¹ :=
      inv_anti₀ (by positivity) hsv
    have hgap : (3 / 2 * m)⁻¹ - (2 * m)⁻¹ ≤ (Cgrad : ℝ) / 2 * (r0 + η) := by
      have := neg_abs_le ((Real.sqrt (S.scalar t (gam vv)))⁻¹ -
        (Real.sqrt (S.scalar t (gam uu)))⁻¹)
      linarith
    have hgapm : (3 / 2 * m)⁻¹ - (2 * m)⁻¹ = 1 / 6 * m⁻¹ := by
      field_simp
      ring
    rw [hgapm] at hgap
    have hmul := mul_le_mul_of_nonneg_right hgap hm.le
    rw [mul_assoc, inv_mul_cancel₀ hm.ne'] at hmul
    nlinarith
  have h1 := hkey 1 ⟨by norm_num, le_rfl⟩
  simp only [hgam1] at h1
  exact h1

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

namespace OrientedThreeStage.IncomingSlab

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem scalar_le_four_mul_max_of_gradient_bound_at_time
    {Cgrad : ℝ≥0} {qcan t r : ℝ} {x y : P.Carrier}
    (hgrad : ∀ w, qcan < G.flow.scalar t w → ∀ v : TangentSpace I3 w,
      |scalarDifferential G.flow t w v| ≤
        Cgrad * G.flow.scalar t w * Real.sqrt (G.flow.scalar t w) *
          Real.sqrt ((G.flow.base.metric t).inner w v v))
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := I3) (G.flow.base.metric t) x r) :
    G.flow.scalar t y ≤ 4 * max (G.flow.scalar t x) qcan := by
  have : IsManifold I3 1 P.Carrier := IsManifold.of_le (n := ∞) (by decide)
  exact scalar_le_four_mul_max_of_gradient_bound G.flow hgrad hx hr hy

theorem scalar_le_four_mul_max_of_gradientBoundBefore
    {Cgrad : ℝ≥0} {qcan t₀ t r : ℝ} {x y : P.Carrier}
    (hG : G.GradientBoundBefore Cgrad qcan t₀) (ht : t ∈ Ioo a t₀)
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := I3) (G.flow.base.metric t) x r) :
    G.flow.scalar t y ≤ 4 * max (G.flow.scalar t x) qcan :=
  G.scalar_le_four_mul_max_of_gradient_bound_at_time (fun w hw => hG w t ht hw) hx hr hy

theorem scalar_le_four_mul_max_of_gradientBoundOn
    {Cgrad : ℝ≥0} {qcan t₀ η t r : ℝ} {x y : P.Carrier}
    (hG : G.GradientBoundOn Cgrad qcan t₀ η) (hat : a < t) (ht₀ : t₀ ≤ t)
    (htη : t < t₀ + η) (hts : t < s)
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := I3) (G.flow.base.metric t) x r) :
    G.flow.scalar t y ≤ 4 * max (G.flow.scalar t x) qcan :=
  G.scalar_le_four_mul_max_of_gradient_bound_at_time
    (fun w hw => hG w t hat ht₀ htη hts hw) hx hr hy

private theorem scalar_le_two_mul_of_derivativeBoundBefore_at
    {Ctime : ℝ≥0} {qcan K t v : ℝ} (y : P.Carrier)
    (hG : G.DerivativeBoundBefore Ctime qcan t) (hts : t < s)
    (hav : a ≤ v) (hvt : v ≤ t) (hK : 0 < K) (hqcan : qcan ≤ K)
    (hscalar : G.flow.scalar t y ≤ K) (htime : Ctime * K * (t - v) ≤ 1 / 2) :
    G.flow.scalar v y ≤ 2 * K := by
  have hsub : Icc a t ⊆ (RealTimeInterval.closedOpen a s G.lt).carrier :=
    fun _ hw => ⟨hw.1, hw.2.trans_lt hts⟩
  have hlip : LipschitzOnWith Ctime (fun w => (max K (G.flow.scalar w y))⁻¹) (Icc a t) := by
    apply DifferentialGeometry.Analysis.lipschitzOnWith_inv_max_of_quadratic_deriv_bound_Icc
      (r' := fun w => derivWithin (fun z => G.flow.scalar z y) (Iic w) w) hK
    · intro w hw
      exact (G.equation.scalarTime hw hsub y).continuousWithinAt
    · intro w hw _
      have hd : DifferentiableAt ℝ (fun z => G.flow.scalar z y) w :=
        (G.equation.scalarTime (K := Ioo a t) hw (Ioo_subset_Icc_self.trans hsub)
          y).differentiableAt (Ioo_mem_nhds hw.1 hw.2)
      rw [hd.derivWithin (uniqueDiffWithinAt_Iic w)]
      exact hd.hasDerivAt
    · exact fun w hw hR => hG y w hw (hqcan.trans_lt hR)
  have hd := hlip.dist_le_mul v ⟨hav, hvt⟩ t ⟨hav.trans hvt, le_rfl⟩
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm v t, abs_of_nonneg (sub_nonneg.mpr hvt),
    max_eq_left hscalar] at hd
  have hlow := (abs_le.mp hd).1
  have hhalf : (Ctime : ℝ) * (t - v) ≤ (2 * K)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 2 * K)]
    nlinarith
  have htwo : K⁻¹ = 2 * (2 * K)⁻¹ := by field_simp
  have hinv : (2 * K)⁻¹ ≤ (max K (G.flow.scalar v y))⁻¹ := by linarith
  exact (le_max_right K _).trans
    ((inv_le_inv₀ (by positivity : 0 < 2 * K) (hK.trans_le (le_max_left K _))).mp hinv)

theorem scalar_le_eight_mul_max_of_gradient_bound_of_derivativeBoundBefore
    {Cgrad Ctime : ℝ≥0} {qcan t r v : ℝ} {x y : P.Carrier}
    (hgrad : ∀ w, qcan < G.flow.scalar t w → ∀ e : TangentSpace I3 w,
      |scalarDifferential G.flow t w e| ≤
        Cgrad * G.flow.scalar t w * Real.sqrt (G.flow.scalar t w) *
          Real.sqrt ((G.flow.base.metric t).inner w e e))
    (hderiv : G.DerivativeBoundBefore Ctime qcan t) (hts : t < s)
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := I3) (G.flow.base.metric t) x r)
    (hav : a ≤ v) (hvt : v ≤ t)
    (htime : Ctime * max (G.flow.scalar t x) qcan * (t - v) ≤ 1 / 8) :
    G.flow.scalar v y ≤ 8 * max (G.flow.scalar t x) qcan := by
  have hN : 0 < max (G.flow.scalar t x) qcan := hx.trans_le (le_max_left _ _)
  have hspace := G.scalar_le_four_mul_max_of_gradient_bound_at_time hgrad hx hr hy
  have h := scalar_le_two_mul_of_derivativeBoundBefore_at G y hderiv hts hav hvt
    (by positivity : 0 < 4 * max (G.flow.scalar t x) qcan)
    (by linarith [le_max_right (G.flow.scalar t x) qcan]) hspace (by nlinarith)
  linarith

theorem scalar_le_eight_mul_max_of_gradientBoundBefore_of_derivativeBoundBefore
    {Cgrad Ctime : ℝ≥0} {qcan t₀ t r v : ℝ} {x y : P.Carrier}
    (hG : G.GradientBoundBefore Cgrad qcan t₀) (hD : G.DerivativeBoundBefore Ctime qcan t₀)
    (ht : t ∈ Ioo a t₀) (hts : t < s)
    (hx : 0 < G.flow.scalar t x)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := I3) (G.flow.base.metric t) x r)
    (hav : a ≤ v) (hvt : v ≤ t)
    (htime : Ctime * max (G.flow.scalar t x) qcan * (t - v) ≤ 1 / 8) :
    G.flow.scalar v y ≤ 8 * max (G.flow.scalar t x) qcan :=
  G.scalar_le_eight_mul_max_of_gradient_bound_of_derivativeBoundBefore
    (fun w hw => hG w t ht hw) (G.derivativeBoundBefore_mono ht.2.le hD) hts hx hr hy hav hvt
    htime

end OrientedThreeStage.IncomingSlab

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabGradientScalarControl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BackwardTraceScalarControl.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private theorem le_two_mul_of_abs_inv_max_sub_le {M R Rt Δ : ℝ} {C : ℝ≥0} (hM : 0 < M)
    (hRt : Rt ≤ M) (hrec : |(max M R)⁻¹ - (max M Rt)⁻¹| ≤ C * Δ)
    (htime : C * M * Δ ≤ 1 / 2) : R ≤ 2 * M := by
  rw [max_eq_left hRt] at hrec
  have hlow := (abs_le.mp hrec).1
  have hhalf : C * Δ ≤ (2 * M)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 2 * M)]
    nlinarith
  have htwo : M⁻¹ = 2 * (2 * M)⁻¹ := by field_simp
  have hinv : (2 * M)⁻¹ ≤ (max M R)⁻¹ := by linarith
  exact (le_max_right M R).trans
    ((inv_le_inv₀ (by positivity : 0 < 2 * M) (hM.trans_le (le_max_left M R))).mp hinv)

private theorem lipschitzOnWith_inv_max_scalar_Icc {P : OrientedThreeStage.{u}}
    {D : RealTimeInterval} {S : SolutionOn (I := ThreeModel) (M := P.Carrier) D}
    (hS : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn S) {a b q : ℝ} {C : ℝ≥0}
    (hq : 0 < q) (hsub : Icc a b ⊆ D.carrier) (x : P.Carrier)
    (hbound : ∀ v ∈ Ioo a b, q < S.scalar v x →
      |derivWithin (fun w => S.scalar w x) (Iic v) v| ≤ C * S.scalar v x ^ 2) :
    LipschitzOnWith C (fun v => (max q (S.scalar v x))⁻¹) (Icc a b) := by
  apply DifferentialGeometry.Analysis.lipschitzOnWith_inv_max_of_quadratic_deriv_bound_Icc
    (r' := fun v => derivWithin (fun w => S.scalar w x) (Iic v) v) hq
  · intro v hv
    exact (hS.scalarTime hv hsub x).continuousWithinAt
  · intro v hv _
    have hd : DifferentiableAt ℝ (fun w => S.scalar w x) v :=
      (hS.scalarTime (K := Ioo a b) hv (Ioo_subset_Icc_self.trans hsub) x).differentiableAt
        (Ioo_mem_nhds hv.1 hv.2)
    rw [hd.derivWithin (uniqueDiffWithinAt_Iic v)]
    exact hd.hasDerivAt
  · exact hbound

namespace OrientedThreeStage.IncomingSlab

variable {P : OrientedThreeStage.{u}} {a s : ℝ}

theorem lipschitzOnWith_inv_max_scalar_of_derivativeBoundBefore (G : P.IncomingSlab a s)
    {Ctime : ℝ≥0} {qcan q t : ℝ} (hq : 0 < q) (hqcan : qcan ≤ q) (hts : t < s)
    (hG : G.DerivativeBoundBefore Ctime qcan t) (y : P.Carrier) :
    LipschitzOnWith Ctime (fun v => (max q (G.flow.scalar v y))⁻¹) (Icc a t) :=
  lipschitzOnWith_inv_max_scalar_Icc G.equation hq (fun _ hv => ⟨hv.1, hv.2.trans_lt hts⟩) y
    (fun v hv hR => hG y v hv (hqcan.trans_lt hR))

theorem scalar_le_two_mul_of_derivativeBoundBefore (G : P.IncomingSlab a s)
    {Ctime : ℝ≥0} {qcan M t u v : ℝ} (y : P.Carrier)
    (hG : G.DerivativeBoundBefore Ctime qcan t) (hts : t < s)
    (hau : a ≤ u) (huv : u ≤ v) (hvt : v ≤ t)
    (hM : 0 < M) (hqcan : qcan ≤ M) (hscalar : G.flow.scalar t y ≤ M)
    (htime : Ctime * M * (t - u) ≤ 1 / 2) : G.flow.scalar v y ≤ 2 * M := by
  have hlip := G.lipschitzOnWith_inv_max_scalar_of_derivativeBoundBefore hM hqcan hts hG y
  have hd := hlip.dist_le_mul v ⟨hau.trans huv, hvt⟩ t ⟨hau.trans (huv.trans hvt), le_rfl⟩
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm v t, abs_of_nonneg (sub_nonneg.mpr hvt)] at hd
  refine le_two_mul_of_abs_inv_max_sub_le hM hscalar hd ?_
  have hC : 0 ≤ (Ctime : ℝ) * M := mul_nonneg Ctime.coe_nonneg hM.le
  nlinarith

end OrientedThreeStage.IncomingSlab

namespace BackwardPointTrace

variable {K : ObservedHistory.{u}}

private theorem lipschitzOnWith_inv_max_stageMetric_scalar (k : Fin (K.eventCount + 1))
    (x : (K.stage k).Carrier) {Ctime : ℝ≥0} {qcan q t : ℝ} (hq : 0 < q) (hqcan : qcan ≤ q)
    (hnext : ∀ i : Fin K.eventCount, k = i.castSucc → t < K.time i.succ) (ht : t ≤ K.horizon)
    (hcurrent : ∀ i : Fin K.eventCount, i.castSucc = k →
      (K.event i).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : K.time (Fin.last K.eventCount) < K.horizon, k = Fin.last K.eventCount →
      ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t) :
    LipschitzOnWith Ctime (fun v => (max q (metricScalarAt (K.stageMetric k v) x))⁻¹)
      (Icc (K.time k) t) := by
  cases k using Fin.lastCases with
  | last =>
    by_cases h : K.time (Fin.last K.eventCount) < K.horizon
    · simp only [ObservedHistory.stageMetric_last_of_lt (h := h)]
      exact lipschitzOnWith_inv_max_scalar_Icc (K.finalSlab h).equation hq
        (fun _ hv => ⟨hv.1, hv.2.trans ht⟩) x
        (fun v hv hR => hfinal h rfl x v hv (hqcan.trans_lt hR))
    · simp only [ObservedHistory.stageMetric_last_of_le (not_lt.mp h)]
      exact (LipschitzWith.const _).lipschitzOnWith.weaken zero_le
  | cast i =>
    simp only [ObservedHistory.stageMetric_castSucc_apply]
    exact (K.event i).incoming.lipschitzOnWith_inv_max_scalar_of_derivativeBoundBefore hq hqcan
      (hnext i rfl) (hcurrent i rfl) x

theorem inv_max_stageMetric_scalar_sub_le_of_derivativeBoundBefore
    {first k : Fin (K.eventCount + 1)} {hle : first ≤ k} {x : (K.stage k).Carrier}
    (A : BackwardPointTrace K first k hle x) {Ctime : ℝ≥0} {qcan q t : ℝ}
    (hq : 0 < q) (hqcan : qcan ≤ q) (htk : K.time k ≤ t)
    (hnext : ∀ i : Fin K.eventCount, k = i.castSucc → t < K.time i.succ) (ht : t ≤ K.horizon)
    (hslabs : ∀ i : Fin K.eventCount, i.castSucc < k →
      (K.event i).incoming.DerivativeBoundBefore Ctime qcan (K.time i.succ))
    (hcurrent : ∀ i : Fin K.eventCount, i.castSucc = k →
      (K.event i).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : K.time (Fin.last K.eventCount) < K.horizon, k = Fin.last K.eventCount →
      ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (j : Fin (K.eventCount + 1)) (hfj : first ≤ j) (hjk : j ≤ k) {v : ℝ}
    (hjv : K.time j ≤ v) (hvnext : ∀ i : Fin K.eventCount, j = i.castSucc → v < K.time i.succ)
    (hvt : v ≤ t) :
    |(max q (metricScalarAt (K.stageMetric j v) (A.point j hfj hjk)))⁻¹ -
      (max q (metricScalarAt (K.stageMetric k t) x))⁻¹| ≤ Ctime * (t - v) := by
  have hlip := lipschitzOnWith_inv_max_stageMetric_scalar k x hq hqcan hnext ht hcurrent hfinal
  rcases hjk.lt_or_eq with hlt | heq
  · have hjl : j ≠ Fin.last K.eventCount := ne_of_lt (hlt.trans_le (Fin.le_last k))
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
    have hsucc : j'.succ ≤ k := Fin.castSucc_lt_iff_succ_le.mp hlt
    have hstep := A.inv_max_scalar_sub_endpoint_le_at_time hq
      (fun i hf hl w hw hR => hslabs i (i.castSucc_lt_succ.trans_le hl) _ w hw
        (hqcan.trans_lt hR)) j' hfj hsucc ⟨hjv, hvnext j' rfl⟩
    have htop := hlip.dist_le_mul (K.time k) ⟨le_rfl, htk⟩ t ⟨htk, le_rfl⟩
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (K.time k) t,
      abs_of_nonneg (sub_nonneg.mpr htk)] at htop
    simp only [K.stageMetric_initial] at htop
    rw [ObservedHistory.stageMetric_castSucc_apply]
    have htri := abs_sub_le
      ((max q ((K.event j').incoming.flow.scalar v (A.point j'.castSucc hfj hjk)))⁻¹)
      ((max q (metricScalarAt (K.initialMetric k) x))⁻¹)
      ((max q (metricScalarAt (K.stageMetric k t) x))⁻¹)
    change |(max q ((K.event j').incoming.flow.scalar v (A.point j'.castSucc hfj hjk)))⁻¹ -
      (max q (metricScalarAt (K.stageMetric k t) x))⁻¹| ≤ _
    nlinarith
  · subst heq
    have hpt : A.point j hfj hjk = x := A.endpoint_eq
    rw [hpt]
    have hd := hlip.dist_le_mul v ⟨hjv, hvt⟩ t ⟨htk, le_rfl⟩
    rwa [Real.dist_eq, Real.dist_eq, abs_sub_comm v t,
      abs_of_nonneg (sub_nonneg.mpr hvt)] at hd

end BackwardPointTrace

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

private theorem lt_time_succ_of_activeStage_eq (t : Icc (0 : ℝ) H.toHistory.horizon)
    (i : Fin H.eventCount) (hi : H.toHistory.activeStage t = i.castSucc) :
    (t : ℝ) < H.time i.succ := by
  have hval : (H.toHistory.activeStage t).val < H.toHistory.eventCount := by
    rw [hi]
    exact i.isLt
  have h := H.toHistory.activeStage_before_next t hval
  have he : (⟨(H.toHistory.activeStage t).val + 1, Nat.succ_lt_succ hval⟩ :
      Fin (H.toHistory.eventCount + 1)) = i.succ := by
    ext
    simp [hi]
  rw [he] at h
  exact h

theorem scalar_le_two_mul_of_backwardPointTrace_of_derivative_bounds
    {Ctime : ℝ≥0} {qcan M : ℝ} {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    {p : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier}
    (A : BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) p)
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hM : 0 < M) (hqcan : qcan ≤ M)
    (hscalar : metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) p ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2) :
    ∀ (v : Icc (0 : ℝ) H.toHistory.horizon) (huv : u ≤ v) (hvt : v ≤ t),
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
        (A.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
          (H.toHistory.activeStage_mono hvt)) ≤ 2 * M := by
  intro v huv hvt
  have hrec := A.inv_max_stageMetric_scalar_sub_le_of_derivativeBoundBefore hM hqcan
    (H.toHistory.activeStage_time_le t)
    (fun i hi => H.lt_time_succ_of_activeStage_eq t i hi) t.2.2 hslabs hcurrent hfinal
    (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
    (H.toHistory.activeStage_mono hvt) (H.toHistory.activeStage_time_le v)
    (fun i hi => H.lt_time_succ_of_activeStage_eq v i hi) hvt
  refine le_two_mul_of_abs_inv_max_sub_le hM hscalar hrec ?_
  have huv' : (u : ℝ) ≤ v := huv
  have hC : 0 ≤ (Ctime : ℝ) * M := mul_nonneg Ctime.coe_nonneg hM.le
  nlinarith

theorem extendHorizon_scalar_le_two_mul_of_backwardPointTrace
    {T s : ℝ} (hT : H.horizon ≤ T) (hlT : H.time (Fin.last H.eventCount) < T) (hTs : T < s)
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {Ctime : ℝ≥0} {qcan M : ℝ}
    {u t : Icc (0 : ℝ) (H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.horizon}
    (hut : u ≤ t)
    {p : ((H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.stage
      ((H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.activeStage t)).Carrier}
    (A : BackwardPointTrace (H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory
      ((H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.activeStage u)
      ((H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.activeStage t)
      ((H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.activeStage_mono hut) p)
    (hslabs : H.EventSlabsDerivative Ctime qcan
      ((H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc =
      (H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hterminal : G.DerivativeBoundBefore Ctime qcan t)
    (hM : 0 < M) (hqcan : qcan ≤ M)
    (hscalar : metricScalarAt
      ((H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.stageMetric
        ((H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.activeStage t) t) p ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2) :
    ∀ (v : Icc (0 : ℝ) (H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.horizon)
      (huv : u ≤ v) (hvt : v ≤ t),
      metricScalarAt ((H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.stageMetric
        ((H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.activeStage v) v)
        (A.point ((H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.activeStage v)
          ((H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.activeStage_mono huv)
          ((H.extendHorizon T hT (G.closedPrefix T hlT hTs) hG).toHistory.activeStage_mono hvt)) ≤
        2 * M :=
  scalar_le_two_mul_of_backwardPointTrace_of_derivative_bounds _ hut A hslabs hcurrent
    (fun _ _ y v hv hR => hterminal y v hv hR) hM hqcan hscalar htime

end RetainedCoreHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BackwardTraceScalarControl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CrossingRoom.lean ======
section


set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

private local instance : SigmaCompactSpace E.incoming.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      E.incoming.terminalRegularOpen.isOpen)

theorem RegularCrossing.rmNormSq_eq
    {p : E.incoming.terminalRegularOpen} {q : Q.Carrier}
    (h : E.RegularCrossing p.val q) :
    normSq0S E.terminal.metric p 4 (metricRm04At E.terminal.metric p) =
      normSq0S E.outputMetric q 4 (metricRm04At E.outputMetric q) := by
  obtain ⟨F, _, hp, heq, _, _, hmetric⟩ := h.exists_survivor_partialDiffeomorph E
  let U : Opens E.incoming.terminalRegularOpen := ⟨F.source, F.open_source⟩
  let V : Opens Q.Carrier :=
    ⟨(F : E.incoming.terminalRegularOpen → Q.Carrier) ''
      (U : Set E.incoming.terminalRegularOpen),
      DifferentialGeometry.image_opens_isOpen F Subset.rfl⟩
  let e : U ≃ₘ⟮ThreeModel, ThreeModel⟯ V :=
    DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo F Subset.rfl
  have hmet : Diffeomorph.pullbackMetricCross (E.outputMetric.restrictOpen V) e =
      E.terminal.metric.restrictOpen U := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    have hd := DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo
      F (show (U : Set E.incoming.terminalRegularOpen) ⊆ F.source from Subset.rfl) x
    change E.outputMetric.inner (F x.val) (mfderiv ThreeModel ThreeModel e x v)
      (mfderiv ThreeModel ThreeModel e x w) = _
    rw [hd v, hd w]
    exact hmetric x.val x.property v w
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel U.isOpen)
  have hn :=
    CheegerGromovCompactness.riemannNormSq_cross (E.outputMetric.restrictOpen V) e ⟨p, hp⟩
  rw [hmet, Perelman.CanonicalNeighborhood.rmNormSq_restrictOpen,
    Perelman.CanonicalNeighborhood.rmNormSq_restrictOpen] at hn
  subst heq
  exact hn

end MetricCutCapEvent

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

private theorem time_lt_succ_of_activeStage_eq (t : Icc (0 : ℝ) H.toHistory.horizon)
    (i : Fin H.eventCount) (hi : H.toHistory.activeStage t = i.castSucc) :
    (t : ℝ) < H.time i.succ := by
  have hval : (H.toHistory.activeStage t).val < H.toHistory.eventCount := by
    rw [hi]
    exact i.isLt
  have h := H.toHistory.activeStage_before_next t hval
  have he : (⟨(H.toHistory.activeStage t).val + 1, Nat.succ_lt_succ hval⟩ :
      Fin (H.toHistory.eventCount + 1)) = i.succ := by
    ext
    simp [hi]
  rw [he] at h
  exact h

private theorem normSq_le_of_sqrt_le {N C R M : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hsqrt : Real.sqrt N ≤ C * max R 1) (hR : R ≤ 2 * M) (hM : 1 ≤ M) :
    N ≤ (2 * C * M) ^ 2 := by
  have hmax : max R 1 ≤ 2 * M := max_le hR (by linarith)
  have h1 : Real.sqrt N ≤ 2 * C * M := hsqrt.trans (by nlinarith)
  calc N = Real.sqrt N ^ 2 := (Real.sq_sqrt hN).symm
    _ ≤ (2 * C * M) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2

theorem sqrt_rmNormSq_stageMetric_le_of_pinched {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    (v : Icc (0 : ℝ) H.toHistory.horizon)
    (hv : H.toHistory.activeStage v = Fin.last H.eventCount →
      ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
        Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    (z : (H.stage (H.toHistory.activeStage v)).Carrier) :
    Real.sqrt (normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage v) v) z 4
        (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage v) v) z)) ≤
      4 * Real.sqrt 3 * (1 + phi 1 + phi 0) *
        max (metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v) z) 1 := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp
  have hlow := H.toHistory.activeStage_time_le v
  have hnext := H.time_lt_succ_of_activeStage_eq v
  have hup := v.2.2
  generalize H.toHistory.activeStage v = k at hlow hnext hv z ⊢
  cases k using Fin.lastCases with
  | last =>
    obtain ⟨h, hfp⟩ := hv rfl
    have := IsManifold.of_le (I := ThreeModel) (M := (H.stage (Fin.last H.eventCount)).Carrier)
      (n := ∞) (m := 1) (by decide)
    have hb :=
      Perelman.CanonicalNeighborhood.sqrt_rmNormSq_le_mul_max_scalar_one_of_phiAlmostNonnegative
      hphi hfp hdim ⟨hlow, hup⟩ z
    rw [ObservedHistory.stageMetric_last_of_lt (h := h)]
    exact hb
  | cast i =>
    have := IsManifold.of_le (I := ThreeModel) (M := (H.stage i.castSucc).Carrier)
      (n := ∞) (m := 1) (by decide)
    have hb :=
      Perelman.CanonicalNeighborhood.sqrt_rmNormSq_le_mul_max_scalar_one_of_phiAlmostNonnegative
      hphi (hpinch i) hdim ⟨hlow, hnext i rfl⟩ z
    rw [ObservedHistory.stageMetric_castSucc_apply]
    exact hb

private theorem trace_normSq_eq_of_stage_eq {K : ObservedHistory.{u}}
    {first last : Fin (K.eventCount + 1)} {hle : first ≤ last} {x : (K.stage last).Carrier}
    (A : BackwardPointTrace K first last hle x) {j k : Fin (K.eventCount + 1)} (hjk : j = k)
    (hj : first ≤ j) (hjl : j ≤ last) (hk : first ≤ k) (hkl : k ≤ last) (v : ℝ) :
    normSq0S (K.stageMetric j v) (A.point j hj hjl) 4
      (metricRm04At (K.stageMetric j v) (A.point j hj hjl)) =
    normSq0S (K.stageMetric k v) (A.point k hk hkl) 4
      (metricRm04At (K.stageMetric k v) (A.point k hk hkl)) := by
  subst hjk
  rfl

theorem isRmControlled_of_backwardPointTrace_of_derivative_bounds
    {Ctime : ℝ≥0} {qcan M r : ℝ} {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (hlast : H.toHistory.activeStage t = Fin.last H.eventCount →
      ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
        Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    {p : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier}
    (A : BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) p)
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hM : 1 ≤ M) (hqcan : qcan ≤ M)
    (hscalar : metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) p ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2)
    (hrM : r ^ 4 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ^ 2 ≤ 1) :
    A.isRmControlled (hat := hut) r := by
  have hC : 0 ≤ 4 * Real.sqrt 3 * (1 + phi 1 + phi 0) := by
    have := hphi.pos 0
    have := hphi.pos 1
    positivity
  have hscal := H.scalar_le_two_mul_of_backwardPointTrace_of_derivative_bounds hut A hslabs
    hcurrent hfinal (by linarith) hqcan hscalar htime
  have hall : ∀ (v : Icc (0 : ℝ) H.toHistory.horizon) (huv : u ≤ v) (hvt : v ≤ t),
      r ^ 4 * normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
        (A.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
          (H.toHistory.activeStage_mono hvt)) 4
        (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
          (A.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
            (H.toHistory.activeStage_mono hvt))) ≤ 1 := by
    intro v huv hvt
    have hv : H.toHistory.activeStage v = Fin.last H.eventCount →
        ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
          Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
            (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi := fun h =>
      hlast (le_antisymm (Fin.le_last _) (h ▸ H.toHistory.activeStage_mono hvt))
    have hs := H.sqrt_rmNormSq_stageMetric_le_of_pinched hphi hpinch v hv
      (A.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
        (H.toHistory.activeStage_mono hvt))
    have hN := normSq_le_of_sqrt_le (normSq0S_nonneg _ _ _ _) hC hs (hscal v huv hvt) hM
    calc _ ≤ r ^ 4 * (2 * (4 * Real.sqrt 3 * (1 + phi 1 + phi 0)) * M) ^ 2 :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = r ^ 4 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ^ 2 := by ring
      _ ≤ 1 := hrM
  refine ⟨hall, ?_⟩
  intro i hf hl x
  have hIoc := (H.toHistory.crossed_event_iff_mem_Ioc u t i).mp ⟨hf, hl⟩
  let v : Icc (0 : ℝ) H.toHistory.horizon :=
    ⟨H.time i.succ, H.toHistory.time_nonneg _, H.toHistory.time_le_horizon_at _⟩
  have hav : H.toHistory.activeStage v = i.succ := H.toHistory.activeStage_at_time i.succ
  have huv : u ≤ v := hIoc.1.le
  have hvt : v ≤ t := hIoc.2
  have hb := hall v huv hvt
  rw [trace_normSq_eq_of_stage_eq A hav (H.toHistory.activeStage_mono huv)
    (H.toHistory.activeStage_mono hvt) (hf.trans (Fin.castSucc_lt_succ (i := i)).le) hl] at hb
  have hx := MetricCutCapEvent.RegularCrossing.rmNormSq_eq (H.toHistory.event i) (p := x)
    (A.crossing i hf hl)
  rw [hx, H.toHistory.event_output i, ← H.toHistory.stageMetric_initial]
  exact hb

theorem capWindowPoint_of_isEmpty_backwardPointTrace {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    {Ctime : ℝ≥0} {qcan M Dcap θcap : ℝ} {u t : Icc (0 : ℝ) H.toHistory.horizon}
    (hut : u ≤ t)
    (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hy : IsEmpty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) y))
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hM : 0 < M) (hqcan : qcan ≤ M)
    (hscalar : metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2)
    (hD : StandardCap.transitionEnd < Dcap + 1) (hθ : 4 * M * ((t : ℝ) - u) ≤ θcap) :
    H.CapWindowPoint records (H.toHistory.activeStage t) y t Dcap θcap := by
  obtain ⟨j, hf, hl, A, b, z, x, -, hz, hxn, hx⟩ :=
    H.toHistory.exists_cap_capture records hcan (H.toHistory.activeStage_mono hut) y hy
  refine ⟨j, hl, A, b, x, hx, hxn.trans_lt hD, ?_⟩
  have hju : (u : ℝ) < H.time j.succ := by
    by_contra hle
    have h := H.toHistory.le_activeStage u j.succ (not_lt.mp hle)
    exact absurd (h.trans hf) (not_le_of_gt (Fin.castSucc_lt_succ (i := j)))
  have hjt : H.time j.succ ≤ t :=
    (H.time_strictMono.monotone hl).trans (H.toHistory.activeStage_time_le t)
  have hrec := A.inv_max_stageMetric_scalar_sub_le_of_derivativeBoundBefore hM hqcan
    (H.toHistory.activeStage_time_le t) (fun i hi => H.time_lt_succ_of_activeStage_eq t i hi)
    t.2.2 hslabs hcurrent hfinal j.succ le_rfl hl le_rfl
    (fun i hi => hi ▸ H.time_strictMono (Fin.castSucc_lt_succ (i := i))) hjt
  rw [max_eq_left hscalar, H.toHistory.stageMetric_initial, ← H.toHistory.event_output j, hz,
    ← ((records j).static b).scalar_eq] at hrec
  set S := ((records j).static b).neck.scale with hSdef
  have hSpos : 0 < S := ((records j).static b).neck.scale_pos
  have hlow := hscale j b z
  set R := metricScalarAt ((records j).static b).witness.metric
    (((records j).static b).witness.cap z) with hRdef
  have hgap : M⁻¹ - (max M R)⁻¹ ≤ Ctime * ((t : ℝ) - H.time j.succ) := by
    have := (abs_le.mp hrec).1
    linarith
  have hC : 0 ≤ (Ctime : ℝ) := Ctime.coe_nonneg
  have htu : (t : ℝ) - H.time j.succ ≤ (t : ℝ) - u := by linarith
  have hnn : 0 ≤ (t : ℝ) - H.time j.succ := by linarith
  have hCt : (Ctime : ℝ) * ((t : ℝ) - H.time j.succ) ≤ (2 * M)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hmax : max M R ≤ 2 * M := by
    have hinv : (2 * M)⁻¹ ≤ (max M R)⁻¹ := by
      have htwo : M⁻¹ = 2 * (2 * M)⁻¹ := by field_simp
      linarith
    exact (inv_le_inv₀ (by positivity) (hM.trans_le (le_max_left M R))).mp hinv
  have hS : S ≤ 4 * M := by linarith [le_max_right M R]
  rw [← div_eq_mul_inv, le_div_iff₀ hSpos]
  nlinarith

theorem nonempty_backwardPointTrace_of_not_capWindowPoint {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    {Ctime : ℝ≥0} {qcan M Dcap θcap : ℝ} {u t : Icc (0 : ℝ) H.toHistory.horizon}
    (hut : u ≤ t)
    (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hnot : ¬ H.CapWindowPoint records (H.toHistory.activeStage t) y t Dcap θcap)
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hM : 0 < M) (hqcan : qcan ≤ M)
    (hscalar : metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2)
    (hD : StandardCap.transitionEnd < Dcap + 1) (hθ : 4 * M * ((t : ℝ) - u) ≤ θcap) :
    Nonempty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) y) := by
  by_contra h
  exact hnot (H.capWindowPoint_of_isEmpty_backwardPointTrace records hcan hscale hut y
    (not_nonempty_iff.mp h) hslabs hcurrent hfinal hM hqcan hscalar htime hD hθ)

theorem isParabolicallyRmControlledBall_of_forall_nonempty_backwardPointTrace
    {Ctime : ℝ≥0} {qcan M r : ℝ} {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t) (hr : 0 < r)
    (hu : (u : ℝ) = t - r ^ 2)
    (hlast : H.toHistory.activeStage t = Fin.last H.eventCount →
      ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
        Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hM : 1 ≤ M) (hqcan : qcan ≤ M)
    (hspace : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
        y r,
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x ≤ M)
    (htime : Ctime * M * r ^ 2 ≤ 1 / 2)
    (hrM : r ^ 4 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ^ 2 ≤ 1)
    (htrace : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
        y r,
      Nonempty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
        (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) x)) :
    H.toHistory.isParabolicallyRmControlledBall t y r := by
  refine ⟨hr, u, hut, hu, fun x hx => ?_⟩
  obtain ⟨A⟩ := htrace x hx
  refine ⟨A, H.isRmControlled_of_backwardPointTrace_of_derivative_bounds hphi hpinch
    hut hlast A hslabs hcurrent hfinal hM hqcan (hspace x hx) ?_ hrM⟩
  rw [hu, sub_sub_cancel]
  exact htime

theorem scalar_le_four_mul_max_on_ball_of_gradient_bound (t : Icc (0 : ℝ) H.toHistory.horizon)
    (i : Fin H.eventCount) (hi : H.toHistory.activeStage t = i.castSucc)
    {Cgrad : ℝ≥0} {qcan r : ℝ}
    (hgrad : ∀ w, qcan < (H.toHistory.event i).incoming.flow.scalar t w →
      ∀ v : TangentSpace I3 w,
        |Perelman.CanonicalNeighborhood.scalarDifferential (H.toHistory.event i).incoming.flow
          t w v| ≤
          Cgrad * (H.toHistory.event i).incoming.flow.scalar t w *
            Real.sqrt ((H.toHistory.event i).incoming.flow.scalar t w) *
            Real.sqrt (((H.toHistory.event i).incoming.flow.base.metric t).inner w v v))
    (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hy : 0 < metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)
    (hr : (Cgrad : ℝ) * r *
      Real.sqrt (max (metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)
        qcan) ≤ 1 / 4) :
    ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r,
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x ≤
        4 * max (metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)
          qcan := by
  revert y
  rw [hi]
  intro y hy hr x hx
  rw [ObservedHistory.stageMetric_castSucc_apply] at hy hr hx ⊢
  have hx' : x ∈ riemannianClosedBallOf ((H.toHistory.event i).incoming.flow.base.metric t) y r :=
    le_of_lt (α := ENNReal) hx
  exact (H.toHistory.event i).incoming.scalar_le_four_mul_max_of_gradient_bound_at_time hgrad hy
    hr hx'

theorem isParabolicallyRmControlledBall_of_forall_nonempty_backwardPointTrace_of_gradient_bound
    {Ctime Cgrad : ℝ≥0} {qcan c : ℝ} {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    (t : Icc (0 : ℝ) H.toHistory.horizon) (i : Fin H.eventCount)
    (hi : H.toHistory.activeStage t = i.castSucc)
    (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hqR : qcan ≤ metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)
    (hR : 1 ≤ 4 * metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)
    (hc : 0 < c) (hcgrad : (Cgrad : ℝ) * c ≤ 1 / 4) (hctime : 8 * Ctime * c ^ 2 ≤ 1)
    (hcpinch : 3072 * (1 + phi 1 + phi 0) ^ 2 * c ^ 4 ≤ 1)
    {u : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (hu : (u : ℝ) = t - c ^ 2 /
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : (H.toHistory.event i).incoming.DerivativeBoundBefore Ctime qcan t)
    (hgrad : ∀ w, qcan < (H.toHistory.event i).incoming.flow.scalar t w →
      ∀ v : TangentSpace I3 w,
        |Perelman.CanonicalNeighborhood.scalarDifferential (H.toHistory.event i).incoming.flow
          t w v| ≤
          Cgrad * (H.toHistory.event i).incoming.flow.scalar t w *
            Real.sqrt ((H.toHistory.event i).incoming.flow.scalar t w) *
            Real.sqrt (((H.toHistory.event i).incoming.flow.base.metric t).inner w v v))
    (htrace : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y
        (c / Real.sqrt
          (metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)),
      Nonempty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
        (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) x)) :
    H.toHistory.isParabolicallyRmControlledBall t y
      (c / Real.sqrt
        (metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y)) := by
  set R := metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y with hRdef
  have hRpos : 0 < R := by linarith
  have hsq : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRpos
  have hsqsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hRpos.le
  have hmax : max R qcan = R := max_eq_left hqR
  have hne : H.toHistory.activeStage t ≠ Fin.last H.eventCount := by
    rw [hi]
    exact Fin.castSucc_ne_last i
  have hr2 : (c / Real.sqrt R) ^ 2 = c ^ 2 / R := by rw [div_pow, hsqsq]
  have hr4 : (c / Real.sqrt R) ^ 4 = c ^ 4 / R ^ 2 := by
    rw [show (c / Real.sqrt R) ^ 4 = ((c / Real.sqrt R) ^ 2) ^ 2 by ring, hr2, div_pow]
    ring
  have hC : (0 : ℝ) ≤ Ctime := Ctime.coe_nonneg
  apply H.isParabolicallyRmControlledBall_of_forall_nonempty_backwardPointTrace hphi hpinch
    (M := 4 * R) hut (by positivity) (by rw [hu, hr2]) (fun h => absurd h hne) y hslabs
    (fun j hj => by
      have : j = i := Fin.castSucc_injective _ (hj.trans hi)
      subst this
      exact hcurrent)
    (fun _ h => absurd h hne) hR (by linarith [le_max_right R qcan])
  · intro x hx
    have h := H.scalar_le_four_mul_max_on_ball_of_gradient_bound t i hi hgrad y hRpos
      (by rw [← hRdef, hmax, mul_assoc, div_mul_cancel₀ c hsq.ne']; exact hcgrad) x hx
    rwa [← hRdef, hmax] at h
  · rw [hr2]
    field_simp
    nlinarith
  · rw [hr4]
    have hK : (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * (4 * R)) ^ 2 =
        3072 * (1 + phi 1 + phi 0) ^ 2 * R ^ 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      ring_nf
      rw [h3]
      ring
    rw [hK]
    field_simp
    nlinarith
  · exact htrace

end RetainedCoreHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CrossingRoom.lean ======
