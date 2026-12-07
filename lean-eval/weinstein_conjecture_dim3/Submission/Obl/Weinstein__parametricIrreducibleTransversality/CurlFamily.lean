import Submission.Obl.Weinstein__parametricIrreducibleTransversality.SmoothPerturbations
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedVolume
import Submission.Lib.MonopoleProjection
import Submission.Lib.FramedWeitzenbock.SpinorJet

/-! # A norm-controlled perturbation family detecting all smooth curls -/

noncomputable section
namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality

open Function Set Filter TopologicalSpace MeasureTheory
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock Submission.Lib.MonopoleProjection
open scoped Manifold ContDiff Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
theorem continuous_curl_pair (μ : Measure X) [IsFiniteMeasure μ] (b : C(X, Fin 3 → ℝ)) :
    Continuous (fun v : C(X, Fin 3 → ℝ) => ∫ x, ∑ j, b x j * v x j ∂μ) := by
  let S : (Fin 3 → ℝ) →L[ℝ] ℝ := ∑ j, ContinuousLinearMap.proj j
  let F (v : C(X,Fin 3 → ℝ)) : C(X,ℝ) := S.compLeftContinuous ℝ X (b * v)
  have hF : Continuous F := (S.compLeftContinuous ℝ X).continuous.comp (continuous_const.mul continuous_id)
  have h := MeasureTheory.continuous_integral.comp ((ContinuousMap.toLp 1 μ ℝ (E := ℝ)).continuous.comp hF)
  apply h.congr
  intro v
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp μ (F v) (p := 1) (𝕜 := ℝ)] with x hx
  refine hx.trans ?_
  change (∑ j : Fin 3, (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)) ((b * v) x) = _
  simp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M}

/-- Choose countably many smooth one-forms with uniformly dense curls in the
set of all smooth curls. Put scaled copies on the coordinate axes of the
perturbation Hilbert space to preserve both density and smoothness. -/
theorem exists_curl_family (g : Background a c) : Nonempty (CurlFamily g) := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let curl (k : OneForm I (M := M)) : C(M, Fin 3 → ℝ) :=
    ⟨g.frame.curl (g.frame.components k),continuous_pi fun j => (smooth_frame_curl g.frame k j).continuous⟩
  let Y := Set.range curl
  let : Nonempty Y := ⟨⟨curl a, mem_range_self a⟩⟩
  let k (n : ℕ) : OneForm I (M := M) := (denseSeq Y n).2.choose
  have hk (n : ℕ) : curl (k n) = (denseSeq Y n).val := (denseSeq Y n).2.choose_spec
  obtain ⟨b,w,hb,hw,hax⟩ := smooth_dual_tests c g.frame k
  let L := formsOfDual g.frame b hb
  have hL (n : ℕ) : L ((w n)⁻¹ • parameterAxis n) = k n := by
    apply form_ext g.frame
    intro x j
    change g.frame.components (formsOfDual g.frame b hb _) x j = _
    rw [components_formsOfDual]
    change b j x ((w n)⁻¹ • parameterAxis n) = _
    rw [map_smul,hax]
    simp [smul_eq_mul, (hw n).ne']
  obtain ⟨C,hC,hsmall⟩ := small_formsOfDual g.frame b hb
  let f (p : Parameters) := L (C⁻¹ • p)
  let G := curlMap g.frame b hb
  let F : Parameters →L[ℝ] C(M,Fin 3 → ℝ) := C⁻¹ • G
  have eqn (p : Parameters) : F p = curl (f p) := by
    ext x j
    calc
      F p x j = G (C⁻¹ • p) x j := by rw [map_smul]; rfl
      _ = _ := curlMap_eq g.frame hb _ x j
  refine ⟨{ form := f, force := F, force_eq := fun p x => ContinuousMap.congr_fun (eqn p) x,
            small := ?_, total := ?_ }⟩
  · intro p
    have h := hsmall (C⁻¹ • p)
    rwa [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 hC.le),← mul_assoc,
      mul_inv_cancel₀ hC.ne',one_mul] at h
  · intro t ht q
    let obs (z : C(M,Fin 3 → ℝ)) := ∫ x, ∑ j, t x j * z x j ∂g.vol
    have hz (n : ℕ) : obs (denseSeq Y n).val = 0 := by
      let e := (w n)⁻¹ • parameterAxis n
      have hfe : f (C • e) = k n := by
        change L (C⁻¹ • C • e) = k n
        simpa only [inv_smul_smul₀ hC.ne'] using hL n
      have h := ht (C • e)
      rwa [eqn, hfe, hk] at h
    exact (denseRange_denseSeq Y).induction_on (p := fun z => obs z.val = 0)
      ⟨curl q, mem_range_self q⟩
      (isClosed_eq ((continuous_curl_pair g.vol t).comp continuous_subtype_val) continuous_const) hz

end Submission.Obl.Weinstein__parametricIrreducibleTransversality
