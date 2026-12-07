import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.ExistenceJets
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorMetric
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Gauge
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.GaugeStatements

/-!
# Existence of a Ricci–DeTurck flow (gauged Ricci flow)

The system `Cutoff.op` (`RDF/SystemOp.lean`) is solved by `Sys.act_glued` with initial value the
encoding `u0` of the background metric `g₀`. For a short time `T'` the solution `w` stays close
to `u0` (`exists_time_small`), so its decoding is a metric `g t = metric (w t)` (`Cutoff.positive`)
and the cutoff is inactive (`χ = 1`). In every chart `k`, the quadratic form of the glued operator
is then (`FrameSetup.loc_quad`) the quadratic form of the Ricci–DeTurck operator `rdfJ` on the
coordinate jets of `g t` (`metJ12_eq`), which is `-2 Ric(g t) + L_W g t` (`rdfJ_quadratic_eq`),
`W` the DeTurck field; summing with `Σ σ_k² = 1` (`FrameSetup.op_total`) gives the gauged Ricci
flow equation for `(g s)(v, v)`.

What is needed of the DeTurck vector field is collected in `DeTurckData` (a smooth vector field
for each smooth metric, whose chart jets are the DeTurck jets `deT`, `ddeT` relative to `g₀`, and
which is jointly smooth along jointly smooth families of metrics).

Main results: `exists_gaugedFlow` (for a `FrameSetup`), `gauged_existence_of_deTurckData` (the
conclusion of `GaugedExistenceStatement` for a fixed smooth `g₀`, `2 ≤ finrank ℝ E`, given
`DeTurckData` for every basis).
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology BigOperators

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemGeometry
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] {d : ℕ}

variable (I M) in
/-- What is needed of the DeTurck vector field `W(h)` of a metric `h` relative to `g₀`: smooth,
with chart jets the DeTurck jets, jointly smooth along jointly smooth families. -/
structure DeTurckData (b : Module.Basis (Fin d) ℝ E)
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) where
  W : RiemannianMetric (TangentSpace I : M → Type _) → (x : M) → TangentSpace I x
  smooth : ∀ h, SmoothMetric h → ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (W h x))
  jet0 : ∀ h, SmoothMetric h → ∀ x₀ y : M, y ∈ (chartAt H x₀).source →
    fldJ0 b x₀ (W h) (extChartAt I x₀ y) =
      deT (inv (metJ0 b h x₀ (extChartAt I x₀ y))) (metJ1 b h x₀ (extChartAt I x₀ y))
        (inv (metJ0 b g₀ x₀ (extChartAt I x₀ y))) (metJ1 b g₀ x₀ (extChartAt I x₀ y))
  jet1 : ∀ h, SmoothMetric h → ∀ x₀ y : M, y ∈ (chartAt H x₀).source →
    fldJ1 b x₀ (W h) (extChartAt I x₀ y) =
      ddeT (inv (metJ0 b h x₀ (extChartAt I x₀ y))) (metJ1 b h x₀ (extChartAt I x₀ y))
        (metJ2 b h x₀ (extChartAt I x₀ y)) (inv (metJ0 b g₀ x₀ (extChartAt I x₀ y)))
        (metJ1 b g₀ x₀ (extChartAt I x₀ y)) (metJ2 b g₀ x₀ (extChartAt I x₀ y))
  joint : ∀ (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (T : ℝ),
    JointlySmooth g (Ico 0 T) → JointlySmoothField (fun t => W (g t)) (Ico 0 T)

lemma sum_mul_quad {N : ℕ} (L : Fin N → ℝ) (T : Fin N → Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    ∑ α, L α * ∑ i, ∑ i', v i * v i' * T α i i' = ∑ i, ∑ i', jH0 T L i i' * v i * v i' := by
  simp only [jH0, Finset.mul_sum, Finset.sum_mul]
  rw [sum_swap3]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
    Finset.sum_congr rfl fun α _ => by ring

namespace FrameSetup

variable (D : FrameSetup I M d) {g₀ : RiemannianMetric (TangentSpace I : M → Type _)}

namespace Cutoff

variable {D} (C : D.Cutoff g₀)

/-- Values of the unknown close to the background encoding decode to positive forms. -/
lemma positive {x : M} {L : Fin D.N → ℝ} (hL : ∑ α, (L α - D.u0 g₀ α x) ^ 2 ≤ C.r ^ 2) :
    D.F.Positive x (D.umat L) := by
  intro v hv
  obtain ⟨k, hk⟩ := CoreB2.exists_sigma_ne D.A x
  have hxs : x ∈ tsupport (D.A.σ k) := subset_tsupport _ hk
  have hx : x ∈ (chartAt H (D.pt k)).source := by
    rw [← D.ch_source k]
    exact D.A.σ_supp k hxs
  have hθ : C.θ k (D.A.ch k x) = 1 := C.θ_one k x hxs
  have hzθ : D.A.ch k x ∈ tsupport (C.θ k) :=
    subset_tsupport _ (by rw [Function.mem_support, hθ]; exact one_ne_zero)
  have hdist : D.dist2 g₀ k (D.A.ch k x) L ≤ C.r ^ 2 := by
    simp only [dist2, D.symm_ch hx]
    exact hL
  have hPD := C.pos k _ hzθ L hdist
  obtain ⟨vc, hvc⟩ := D.exists_frame_coords hx v
  have hvc0 : vc ≠ 0 := by
    rintro rfl
    apply hv
    rw [← hvc]
    simp
  have hq := hPD.dotProduct_mulVec_pos hvc0
  rw [quad_eq_dotProduct] at hq
  rw [← hvc, D.decode_umat_quad hx L vc, sum_mul_quad]
  simpa using hq

end Cutoff

/-- **The local identity**: in chart `k`, at a point of the support of `σ_k`, the decoded
quadratic form of the chart operator is the gauged Ricci operator of the decoded metric. -/
lemma loc_quad (C : D.Cutoff g₀) (DT : DeTurckData I M D.b g₀) [CompactSpace M]
    {u : Fin D.N → M → ℝ} (hu : ∀ α, D.A.Smooth (u α))
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h)
    (hdec : ∀ (x : M) (v w : TangentSpace I x), h.inner x v w =
      D.F.decode x (SmoothSpanningFrame.symmetrize (D.umat (fun α => u α x))) v w)
    (hsmall : ∀ x, ∑ α, (u α x - D.u0 g₀ α x) ^ 2 ≤ C.r ^ 2 / 4)
    {k : D.A.ι} {x : M} (hx : x ∈ tsupport (D.A.σ k)) (v : TangentSpace I x) :
    ∑ α, C.op.loc k u α x * D.F.coefficients x v (D.eN α).1 * D.F.coefficients x v (D.eN α).2 =
      -2 * ricciForm h hh x v + gaugeTerm h (metricGeometry h hh).connection (DT.W h) x v := by
  have hxs : x ∈ (D.A.ch k).source := D.A.σ_supp k hx
  have hxc : x ∈ (chartAt H (D.pt k)).source := by rw [← D.ch_source k]; exact hxs
  have hz : D.A.ch k x ∈ (D.A.ch k).target := (D.A.ch k).map_source hxs
  have hθ : C.θ k (D.A.ch k x) = 1 := C.θ_one k x hx
  obtain ⟨vc, hvc⟩ := D.exists_frame_coords hxc v
  subst hvc
  -- the jets of the decoded metric
  have h0 : ∀ ζ ∈ (D.A.ch k).target, metJ0 D.b h (D.pt k) (D.e.symm ζ) =
      jH0 (D.T k ζ) (fun α => D.A.hat k (u α) ζ) := by
    intro ζ hζ
    funext i j
    rw [D.jH0_eq_decode]
    simp only [Atlas.hat, Function.comp_apply]
    rw [← hdec]
    simp only [metJ0, coordMetric1]
    rw [← D.ch_symm_eq k ζ]
  have hJ := D.metJ12_eq h (ŵ := fun α => D.A.hat k (u α)) (fun α => hu α k) h0 hz
  have hJ0 := h0 _ hz
  have hhat : (fun α => D.A.hat k (u α) (D.A.ch k x)) = fun α => u α x :=
    funext fun α => CoreB2.hat_apply_ch D.A (u α) hxs
  rw [hhat] at hJ0 hJ
  have hext : D.e.symm (D.A.ch k x) = extChartAt I (D.pt k) x := by
    rw [D.ch_eq k x, ContinuousLinearEquiv.symm_apply_apply]
  rw [hext] at hJ0 hJ
  -- the symmetry of the second derivatives of the unknown
  have hQ : ∀ (β : Fin D.N) (c e : Fin d),
      fderiv ℝ (fun y => fderiv ℝ (D.A.hat k (u β)) y (eb e)) (D.A.ch k x) (eb c) =
        fderiv ℝ (fun y => fderiv ℝ (D.A.hat k (u β)) y (eb c)) (D.A.ch k x) (eb e) :=
    fun β c e => fderiv_fderiv_comm (CoreB2.smooth_contDiffAt D.A (hu β) hz) (eb c) (eb e)
  have hUd : D.dist2 g₀ k (D.A.ch k x) (fun β => u β x) ≤ C.r ^ 2 / 4 := by
    simp only [dist2, D.symm_ch hxc]
    exact hsmall x
  set W : Fields I M := ⟨DT.W h, DT.smooth h hh⟩
  calc ∑ α, C.op.loc k u α x *
        D.F.coefficients x (frameMap I (D.pt k) x (∑ i, vc i • D.b i)) (D.eN α).1 *
        D.F.coefficients x (frameMap I (D.pt k) x (∑ i, vc i • D.b i)) (D.eN α).2
      = D.F.decode x (D.umat (fun α => C.op.loc k u α x))
          (frameMap I (D.pt k) x (∑ i, vc i • D.b i))
          (frameMap I (D.pt k) x (∑ i, vc i • D.b i)) := (D.decode_umat x _ _ _).symm
    _ = ∑ α, C.op.loc k u α x * ∑ i, ∑ i', vc i * vc i' * D.T k (D.A.ch k x) α i i' :=
        D.decode_umat_quad hxc _ vc
    _ = ∑ i, ∑ i', vc i * vc i' * rdfJ (jH0 (D.T k (D.A.ch k x)) (fun β => u β x))
          (jH1 (D.T k (D.A.ch k x)) (D.dT k (D.A.ch k x)) (fun β => u β x)
            (fun β c => fderiv ℝ (D.A.hat k (u β)) (D.A.ch k x) (eb c)))
          (jH2 (D.T k (D.A.ch k x)) (D.dT k (D.A.ch k x)) (D.ddT k (D.A.ch k x))
            (fun β => u β x) (fun β c => fderiv ℝ (D.A.hat k (u β)) (D.A.ch k x) (eb c))
            (fun β c e => fderiv ℝ (fun y => fderiv ℝ (D.A.hat k (u β)) y (eb e))
              (D.A.ch k x) (eb c)))
          (D.B0 g₀ k (D.A.ch k x)) (D.B1 g₀ k (D.A.ch k x)) (D.B2 g₀ k (D.A.ch k x)) i i' :=
        C.op_quad hz hθ hUd _ _ hQ vc
    _ = ∑ i, ∑ i', vc i * vc i' * rdfJ (metJ0 D.b h (D.pt k) (extChartAt I (D.pt k) x))
          (metJ1 D.b h (D.pt k) (extChartAt I (D.pt k) x))
          (metJ2 D.b h (D.pt k) (extChartAt I (D.pt k) x))
          (metJ0 D.b g₀ (D.pt k) (extChartAt I (D.pt k) x))
          (metJ1 D.b g₀ (D.pt k) (extChartAt I (D.pt k) x))
          (metJ2 D.b g₀ (D.pt k) (extChartAt I (D.pt k) x)) i i' := by
        rw [hJ0, hJ.1, hJ.2]
        simp only [B0, B1, B2, hext]
    _ = -2 * ricciForm h hh x (frameMap I (D.pt k) x (∑ i, vc i • D.b i)) +
          gaugeTerm h (metricGeometry h hh).connection (DT.W h) x
            (frameMap I (D.pt k) x (∑ i, vc i • D.b i)) :=
        rdfJ_quadratic_eq D.b h hh (metricGeometry h hh).property W (D.pt k) hxc _ _ _
          (DT.jet0 h hh (D.pt k) x hxc) (DT.jet1 h hh (D.pt k) x hxc) vc

/-- **The global identity**: the decoded quadratic form of the glued operator is the gauged Ricci
operator of the decoded metric. -/
lemma op_total (C : D.Cutoff g₀) (DT : DeTurckData I M D.b g₀) [CompactSpace M]
    {u : Fin D.N → M → ℝ} (hu : ∀ α, D.A.Smooth (u α))
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h)
    (hdec : ∀ (x : M) (v w : TangentSpace I x), h.inner x v w =
      D.F.decode x (SmoothSpanningFrame.symmetrize (D.umat (fun α => u α x))) v w)
    (hsmall : ∀ x, ∑ α, (u α x - D.u0 g₀ α x) ^ 2 ≤ C.r ^ 2 / 4) (x : M)
    (v : TangentSpace I x) :
    D.F.decode x (D.umat (fun α => C.op.op u α x)) v v =
      -2 * ricciForm h hh x v + gaugeTerm h (metricGeometry h hh).connection (DT.W h) x v := by
  rw [D.decode_umat]
  have hsplit : ∑ α, C.op.op u α x * D.F.coefficients x v (D.eN α).1 *
      D.F.coefficients x v (D.eN α).2 = ∑ k, D.A.σ k x ^ 2 * ∑ α, C.op.loc k u α x *
        D.F.coefficients x v (D.eN α).1 * D.F.coefficients x v (D.eN α).2 := by
    simp only [QOp.op, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => by ring
  rw [hsplit]
  have hk : ∀ k, D.A.σ k x ^ 2 * (∑ α, C.op.loc k u α x * D.F.coefficients x v (D.eN α).1 *
      D.F.coefficients x v (D.eN α).2) = D.A.σ k x ^ 2 * (-2 * ricciForm h hh x v +
        gaugeTerm h (metricGeometry h hh).connection (DT.W h) x v) := by
    intro k
    by_cases hσ : D.A.σ k x = 0
    · simp [hσ]
    · rw [D.loc_quad C DT hu h hh hdec hsmall (subset_tsupport _ hσ) v]
  rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.sum_mul, D.A.σ_sum x, one_mul]

lemma metric_congr {κ : Type} [Fintype κ] (F : SmoothSpanningFrame (I := I) (M := M) κ)
    {U U' : M → κ → κ → ℝ} (h : U = U') (hU : ∀ x, F.Positive x (U x))
    (hU' : ∀ x, F.Positive x (U' x)) : F.metric U hU = F.metric U' hU' := by
  subst h
  rfl

set_option maxHeartbeats 20000000 in
/-- **Existence of a gauged Ricci flow** (Ricci–DeTurck flow) starting at a smooth metric. -/
theorem exists_gaugedFlow [CompactSpace M] (hd : 0 < d) (hg₀ : SmoothMetric g₀)
    (DT : DeTurckData I M D.b g₀) :
    ∃ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (W : ℝ → (x : M) → TangentSpace I x),
      0 < T ∧ g 0 = g₀ ∧ GaugedFlow (T : WithTop ℝ) g c R W := by
  classical
  obtain ⟨C⟩ := D.exists_cutoff g₀ hg₀
  obtain ⟨T, hT, w, hw0, hwsm, hder⟩ :=
    Sys.act_glued d D.N hd D.A C.op (D.u0 g₀) (D.u0_smooth g₀ hg₀)
  have hwj : ∀ α, ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => w p.1 α p.2) (Ico 0 T ×ˢ univ) :=
    fun α => D.contMDiffOn_of_charts (f := fun t x => w t α x) (fun i => hwsm i α)
  have hu0c : ∀ α, Continuous (D.u0 g₀ α) :=
    fun α => CoreB2.smooth_continuous D.A (D.u0_smooth g₀ hg₀ α)
  have hr4 : 0 < C.r ^ 2 / 4 := by have := C.r_pos; positivity
  obtain ⟨T', hT', hT'T, hsmall⟩ := exists_time_small hT
    (f := fun t x => ∑ α, (w t α x - D.u0 g₀ α x) ^ 2)
    (continuousOn_finsetSum _ fun α _ => (((hwj α).continuousOn).sub
      ((hu0c α).comp continuous_snd).continuousOn).pow 2)
    (fun x => by simp [hw0]) hr4
  -- the unknown, frozen at the background encoding outside `[0, T')`
  set wt : ℝ → Fin D.N → M → ℝ := fun t α x => if t ∈ Ico 0 T' then w t α x else D.u0 g₀ α x
    with hwt
  have hwt_in : ∀ t ∈ Ico 0 T', wt t = w t := fun t ht => by
    funext α x
    simp only [hwt, ht, ite_true]
  have hwt_small : ∀ t x, ∑ α, (wt t α x - D.u0 g₀ α x) ^ 2 ≤ C.r ^ 2 / 4 := by
    intro t x
    by_cases ht : t ∈ Ico 0 T'
    · rw [hwt_in t ht]
      exact (hsmall t ht x).le
    · simp only [hwt, ht, ite_false, sub_self]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      exact hr4.le
  have hpos : ∀ t x, D.F.Positive x (D.umat (fun α => wt t α x)) := fun t x =>
    C.positive ((hwt_small t x).trans (by have := C.r_pos; nlinarith))
  set g : ℝ → RiemannianMetric (TangentSpace I : M → Type _) :=
    fun t => D.F.metric (fun x => D.umat (fun α => wt t α x)) (hpos t) with hg
  -- the initial value
  have hg0 : g 0 = g₀ := by
    have h0 : (fun x => D.umat (fun α => wt 0 α x)) =
        fun x => D.F.encode x (g₀.inner x).toLinearMap₁₂ := by
      funext x p q
      rw [hwt_in 0 ⟨le_rfl, hT'⟩]
      simp [umat, hw0, u0, SmoothSpanningFrame.encode]
    rw [hg]
    exact (metric_congr D.F h0 _ (D.F.positive_encode g₀)).trans (D.F.metric_encode g₀)
  -- joint smoothness
  have hgj : JointlySmooth g (Ico 0 T') := by
    refine D.F.metric_jointlySmooth (fun t x => D.umat (fun α => wt t α x)) hpos ?_
    intro a b
    refine ((hwj (D.eN.symm (a, b))).mono
      (prod_mono (Ico_subset_Ico_right hT'T) subset_rfl)).congr ?_
    rintro p ⟨hp, -⟩
    simp only [umat]
    rw [hwt_in p.1 hp]
  have hgj' : JointlySmooth g (timeDomain (T' : WithTop ℝ)) := by
    rw [timeDomain_coe]
    exact hgj
  set W : ℝ → (x : M) → TangentSpace I x := fun t => DT.W (g t) with hW
  have hWj : JointlySmoothField W (timeDomain (T' : WithTop ℝ)) := by
    rw [timeDomain_coe]
    exact DT.joint g T' hgj
  -- the evolution equation
  have hev : GaugedMetricEvolution (T' : WithTop ℝ) g hgj' W := by
    intro t ht x v
    have ht' : t ∈ Ico 0 T' := by simpa using ht
    have htT : t ∈ Ico 0 T := ⟨ht'.1, ht'.2.trans_le hT'T⟩
    have hu : ∀ α, D.A.Smooth (w t α) := fun α i =>
      (hwsm i α).comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨htT, hz⟩)
    have hdec : ∀ (y : M) (v w' : TangentSpace I y), (g t).inner y v w' =
        D.F.decode y (SmoothSpanningFrame.symmetrize (D.umat (fun α => w t α y))) v w' := by
      intro y v w'
      rw [hg, SmoothSpanningFrame.metric_inner, hwt_in t ht']
    have hsm' : ∀ y, ∑ α, (w t α y - D.u0 g₀ α y) ^ 2 ≤ C.r ^ 2 / 4 := fun y => by
      have := hwt_small t y
      rwa [hwt_in t ht'] at this
    have hval := D.op_total C DT hu (g t) (hgj'.slice ht) hdec hsm' x v
    -- the time derivative of the decoded quadratic form
    have h1 : ∀ a b, HasDerivWithinAt (fun s => D.umat (fun α => wt s α x) a b)
        (D.umat (fun α => C.op.op (w t) α x) a b) (Ico 0 T') t := by
      intro a b
      have := (hder t htT (D.eN.symm (a, b)) x).mono (Ico_subset_Ico_right hT'T)
      refine this.congr_of_mem (fun s hs => ?_) ht'
      simp only [umat]
      rw [hwt_in s hs]
    have h2 := D.F.decode_symmetrize_hasDerivWithinAt h1 x v v
    rw [SmoothSpanningFrame.decode_symmetrize, add_self_div_two, hval] at h2
    rw [timeDomain_coe]
    exact h2
  obtain ⟨c, R, hflow⟩ := gaugedFlow_of_metricEvolution (by exact_mod_cast hT') g hgj' W hWj hev
  exact ⟨T', g, c, R, W, hT', hg0, hflow⟩

end FrameSetup

/-- **Gauged existence** (the conclusion of `GaugedExistenceStatement` for a fixed smooth initial
metric `g₀`, in dimension `≥ 2`), given the DeTurck vector field (`DeTurckData`) for every basis
of `E` indexed by `Fin (finrank ℝ E)`. -/
theorem gauged_existence_of_deTurckData [CompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E) (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg₀ : SmoothMetric g₀)
    (DT : ∀ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, DeTurckData I M b g₀) :
    ∃ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (W : ℝ → (x : M) → TangentSpace I x),
      0 < T ∧ g 0 = g₀ ∧ GaugedFlow (T : WithTop ℝ) g c R W := by
  classical
  set n := Module.finrank ℝ E with hn
  have hd : 0 < n := by omega
  let e : E ≃L[ℝ] Rn n := ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  let b : Module.Basis (Fin n) ℝ E :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map e.symm.toLinearEquiv
  have he : ∀ c, e (b c) = eb c := fun c => by
    simp [b, EuclideanSpace.basisFun_apply]
  obtain ⟨A, pt, hA, -, hσ⟩ := exists_system_atlas (I := I) (M := M) e
  have hsupp : ∀ i, tsupport (A.σ i) ⊆ (chartAt H (pt i)).source := fun i => by
    have := A.σ_supp i
    rwa [hA i, euclideanChart_source] at this
  let D : FrameSetup I M n :=
    { e := e, b := b, he := he, A := A, pt := pt, hA := hA,
      F := partitionSpanningFrame b pt A.σ hσ hsupp A.σ_sum,
      N := Fintype.card ((A.ι × Fin n) × (A.ι × Fin n)),
      eN := (Fintype.equivFin _).symm }
  exact D.exists_gaugedFlow hd hg₀ (DT b)

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF
