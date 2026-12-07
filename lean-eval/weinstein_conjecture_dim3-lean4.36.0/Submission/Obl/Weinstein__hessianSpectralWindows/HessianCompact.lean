-- Adapted from this LOT tree, o008/x0023 at cdadef8, HessianCompact.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.GraphCompact
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianFamilies
import Submission.Obl.Weinstein__hessianSpectralWindows.BandSampling

/-! # Compact graph embedding of the framed differential Hessian -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__smallCurvaturePrimitive (pullOne)
open SpectralBands HessianGradient BandSampling ChartGaugeGradient MeasureTheory Set Filter
open scoped Manifold ContDiff Topology GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  [CompactSpace M] [BorelSpace M] [T2Space M]

local instance : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))

local instance : ∀ x : M, AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (AddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] in
private theorem zero_exterior : IsExteriorDerivative I (0 : OneForm I (M := M)) 0 := by
  intro X Y x
  change 0 = mfderiv I 𝓘(ℝ) (fun _ : M => (0:ℝ)) x _ -
    mfderiv I 𝓘(ℝ) (fun _ : M => (0:ℝ)) x _ - 0
  simp

variable [I.Boundaryless] {u : Configuration I M}
  (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

/-- On arbitrary fixed smooth coefficients, the physical graph norm controls
the entire first derivative energy in the background frame. -/
theorem graph_energy_bound : ∃ C ≥ (1 : ℝ), ∀ v : Domain g,
    (∫ x, kinetic g.frame 0 (field g v) x ∂g.vol) ≤ C*(‖v‖^2 + ‖operator g hu r t v‖^2) := by
  obtain ⟨B,hB,energy⟩ := covariant_energy_estimate g
  obtain ⟨G,hG,frame_bound⟩ := frameTerm_bound g.frame
  obtain ⟨L,hL,path_bound⟩ := operator_path_lipschitz g hu r
  let K := Real.sqrt ‖HessianEnergy.pair‖ * G + L*|t|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := 4+4*K^2+B
  refine ⟨C,by dsimp [C]; nlinarith only [hB,sq_nonneg K],?_⟩
  intro v
  let F := field g v
  have hv := field_smooth g v
  let W (x : M) := HessianGradient.principal fun i => nabla g.frame 0 i F x
  have hW : ContMDiff I 𝓘(ℝ,Variation) ∞ W := by
    exact ContMDiff.sum fun i _ => (hessianSymbolRow i).contDiff.contMDiff.comp (nabla_smooth g.frame 0 hv i)
  let w := ofSmooth g hW
  have ref (x : M) : field g (operator g hu r 0 v) x = W x + hessianFrameTerm g.frame x (F x) := by
    rw [operator_field,hessian_reference_expansion g r u hv]
    dsimp only [W,HessianGradient.principal]
    have hz (i : Fin 3) : nabla g.frame 0 i F x = g.frame.deriv i F x := by
      rw [nabla_expansion g.frame 0 (v := F) hv]
      change _ + (0:ℝ) • _ = _
      simp
    simp only [hz,F]
  have frame_est := norm_le_of_field_bound g (v := w-operator g hu r 0 v) (w := v) (zero_le_one.trans hG)
    (fun x => by
      change ‖W x - field g (operator g hu r 0 v) x‖ ≤ _
      rw [ref,sub_add_cancel_left, norm_neg]
      exact frame_bound x _)
  have path_est := path_bound 0 t v
  simp only [zero_sub,abs_neg] at path_est
  have norm_w : ‖w‖ ≤ ‖operator g hu r t v‖ + K*‖v‖ := by
    have m₁ := norm_sub_le (w-operator g hu r 0 v) (-(operator g hu r 0 v-operator g hu r t v))
    simp only [sub_neg_eq_add,sub_add_sub_cancel,norm_neg] at m₁
    have m₂ := norm_le_norm_add_norm_sub (operator g hu r t v) w
    rw [norm_sub_rev (operator g hu r t v) w] at m₂
    dsimp only [K]
    nlinarith only [frame_est,path_est,m₁,m₂]
  have eg := energy 0 0 zero_exterior 0 le_rfl (fun x => by change ‖(0 : Fin 3 → ℝ)‖ ≤ 0; simp) F hv
  change (∫ x, kinetic g.frame 0 F x ∂g.vol) ≤ 2*(∫ x, fiberPair (W x) (W x) ∂g.vol) +
    B*(1+0)*l2Pair g F F at eg
  have w₂ : ‖w‖^2 = ∫ x, fiberPair (W x) (W x) ∂g.vol := norm_sq_eq g w
  have v₂ : ‖v‖^2 = l2Pair g F F := norm_sq_eq g v
  rw [← w₂,← v₂] at eg
  apply eg.trans
  have hs := (sq_le_sq₀ (norm_nonneg w) (show 0 ≤ ‖operator g hu r t v‖+K*‖v‖ by positivity)).mpr norm_w
  dsimp only [C]
  nlinarith only [hs, sq_nonneg (‖operator g hu r t v‖-K*‖v‖),
    sq_nonneg (‖v‖), mul_nonneg (sq_nonneg K) (sq_nonneg (‖operator g hu r t v‖)),
    mul_nonneg (zero_le_one.trans hB) (sq_nonneg (‖operator g hu r t v‖))]

/-- Cell averages on the complete collection of smooth test variations. -/
def cellSamples (n : ℕ) [NeZero n] :
    Domain g →ₗ[ℝ] (Fin c.size → BoxGrid.Index n → Variation) where
  toFun v i j := ∫ p in BoxGrid.cell n j, gauged (fun _ => 0) (field g v ∘ c.chart i) p
  map_add' v w := by
    funext i j
    have hi (v : Domain g) : IntegrableOn (gauged (fun _ => 0) (field g v ∘ c.chart i)) (BoxGrid.cell n j) :=
      ((chart_gauged_smooth (c.smooth i) (field_smooth g v) contDiffOn_const).continuousOn.mono
        (cell_in_wide n j)).integrableOn_compact (BoxGrid.cell_compact n j)
    exact (integral_congr_ae (ae_of_all _ (fun p =>
      (turn (rotor (fun _ => 0) p)).map_add (field g v (c.chart i p)) (field g w (c.chart i p))))).trans
      (integral_add (hi v) (hi w))
  map_smul' k v := by
    funext i j
    exact (integral_congr_ae (ae_of_all _ (fun p =>
      (turn (rotor (fun _ => 0) p)).map_smul k (field g v (c.chart i p))))).trans (integral_smul k _)

/-- The completed graph embedding is compact for every smooth configuration and
all real scales and path parameters. -/
theorem hessian_graph_inclusion_compact :
    IsCompactOperator (GraphHilbert.inclusion (operator g hu r t)) := by
  let A := operator g hu r t
  obtain ⟨T,hT,sampling⟩ := sampling_estimate g
  obtain ⟨C,hC,energy⟩ := graph_energy_bound g hu r t
  apply GraphHilbert.compact_inclusion_of_samples
  intro ε he
  have ht := (tendsto_const_div_atTop_nhds_zero_nat BoxGrid.scale).pow 2
  have hlim : Tendsto (fun n : ℕ => T*C*(BoxGrid.scale/n)^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := T*C)).mul ht
  obtain ⟨n,hn,mesh⟩ := ((eventually_gt_atTop (0:ℕ)).and (hlim.eventually_lt_const (sq_pos_of_pos he))).exists
  let : NeZero n := ⟨hn.ne'⟩
  let F := (cellSamples g n).comp (GraphHilbert.value A).toLinearMap
  refine ⟨F.ker, Module.Finite.equiv F.quotKerEquivRange.symm,?_⟩
  intro v hv
  let z := GraphHilbert.value A v
  have hm (i : Fin c.size) (j : BoxGrid.Index n) :
      (∫ p in BoxGrid.cell n j, gauged (fun _ => 0) (field g z ∘ c.chart i) p) = 0 :=
    congrFun (congrFun (LinearMap.mem_ker.mp hv) i) j
  have hA (i : Fin c.size) (j : BoxGrid.Index n) (p : BoxSpace) (_hp : p ∈ BoxGrid.cell n j) :
      ‖pullOne I (c.chart i) (0:OneForm I (M := M)) p - fderiv ℝ (fun _ : BoxSpace => (0:ℝ)) p‖ ≤ 0 := by
    change ‖(0 : TangentSpace I (c.chart i p) →L[ℝ] ℝ).comp _ - _‖ ≤ 0
    simp
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have est := sampling 0 n (fun _ _ _ => 0) 0 le_rfl (fun _ _ => contDiffOn_const)
    hA (field g z) (field_smooth g z) hm
  have eq_v : ‖z‖^2 = l2Pair g (field g z) (field g z) := norm_sq_eq g z
  rw [← eq_v] at est
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at est
  have graph_sq : ‖v‖^2 = ‖z‖^2 + ‖A z‖^2 := GraphHilbert.norm_sq A v
  have en := energy z
  change _ ≤ C*(‖z‖^2 + ‖A z‖^2) at en
  rw [← graph_sq] at en
  apply le_of_sq_le_sq _ (mul_nonneg he.le (norm_nonneg v))
  rw [mul_pow]
  calc
    ‖z‖^2 ≤ _ := est
    _ ≤ T*(BoxGrid.scale/n)^2*(C*‖v‖^2) :=
      mul_le_mul_of_nonneg_left en (mul_nonneg (zero_le_one.trans hT) (sq_nonneg _))
    _ = T*C*(BoxGrid.scale/n)^2*‖v‖^2 := by ring
    _ ≤ ε^2*‖v‖^2 := mul_le_mul_of_nonneg_right mesh.le (sq_nonneg _)

end Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
