-- Adapted from this LOT tree, o060 at f6e9829, PhysicalCoulombGrading.lean.
-- Adapted from this LOT tree, o058/x0147 at 45f5aa8, PhysicalCoulombGrading.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CofinalGaugeIndex

/-! The frozen monopole grading as an index on the ordinary Coulomb
Galerkin slice, divided by the residual phase direction. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading

open Set Module Filter
open Submission.Obl.Weinstein__hessianSpectralWindows
open DiscreteSpectral MorseIndex
open scoped Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

section Square
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (D : Reference V)

private theorem square_mem (n : ℕ) {e : ℝ} (he : |e| ≤ n) {v : V}
    (sq : D.op (D.op v) = (e*e) • v) : v ∈ space D n := by
  by_cases h : e = 0
  · subst e
    have dd : D.op (D.op v) = 0 := by simpa only [zero_mul,zero_smul] using sq
    have dv : D.op v = 0 := inner_self_eq_zero.mp (by rw [D.symmetric,dd,inner_zero_right])
    exact Submodule.subset_span ⟨0,he,by rw [zero_smul,dv]⟩
  · let p := v + e⁻¹ • D.op v
    let q := v - e⁻¹ • D.op v
    have ep : D.op p = e • p := by
      dsimp only [p]
      rw [map_add,map_smul,sq,smul_add,smul_smul,smul_smul,← mul_assoc,inv_mul_cancel₀ h,
        mul_inv_cancel₀ h,one_mul,one_smul,add_comm]
    have eqn : D.op q = (-e) • q := by
      dsimp only [q]
      rw [map_sub,map_smul,sq,neg_smul,smul_sub,smul_smul,smul_smul,← mul_assoc,inv_mul_cancel₀ h,
        mul_inv_cancel₀ h,one_smul,one_mul,neg_sub]
    have hp : p ∈ space D n := Submodule.subset_span ⟨e,he,ep⟩
    have hq : q ∈ space D n := Submodule.subset_span ⟨-e,by change |-e| ≤ n; simpa only [abs_neg] using he,eqn⟩
    have mid : v = (1/2:ℝ) • (p+q) := by dsimp only [p,q]; module
    exact mid ▸ (space D n).smul_mem _ ((space D n).add_mem hp hq)

private theorem invariant_window (S : End ℝ V) (sq : ∀ v, D.op (D.op (S v)) = S (D.op (D.op v)))
    (n : ℕ) {v : V} (hv : v ∈ space D n) : S v ∈ space D n := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e,he,ev⟩ := hv
    exact square_mem D n he (by rw [sq,ev,map_smul,ev,smul_smul,map_smul])
  | zero => rw [map_zero]; exact (space D n).zero_mem
  | add x y _ _ hx hy => exact (S.map_add ..).symm ▸ (space D n).add_mem hx hy
  | smul t x _ hx => exact (S.map_smul ..).symm ▸ (space D n).smul_mem _ hx

end Square

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock)
open CoulombAction CoulombNullity GaugeInertia HessianGradient
open scoped Manifold ContDiff
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (hu : Solves g h r u)

local notation "S" => onSmooth g scalarBlock
local notation "A" => operator g (And.left hu) r 1
local notation "h₀" => And.left (reference_solves g 0)
local notation "D₀" => operator g h₀ 0 1
local notation "p₀" => S (scalarTest g (contMDiff_const (c := (1 : ℝ))))

/-- The fixed, unperturbed operator at the start of the frozen grading path. -/
def reference : Reference (Domain g) :=
  ⟨D₀,operator_symmetric g h₀ 0 1,
    (hessian_resolution_of_weak_eigen g h₀ 0 1 (fun e _ hv => weakEigen_smooth_rep g 0 _ 1 e h₀ hv)).some⟩

private theorem start : operator g hu.1 r 0 = (reference g).op := by
  ext1 v
  apply field_injective g
  funext x
  change field g (operator g hu.1 r 0 v) x = field g (D₀ v) x
  rw [operator_field,operator_field,hessian_of_coefficients,hessian_of_coefficients]
  have hz : g.frame.components (0 : OneForm I (M := M)) x = 0 := funext fun _ => rfl
  simp [coefficients,referenceConfig,hz]

theorem ref_constant : D₀ p₀ = 0 := by
  apply field_injective g
  rw [GaugeModes.scalar_image g (reference_solves g 0)]
  funext x
  apply Prod.ext
  · funext j
    change -g.frame.deriv j (fun _ => (1:ℝ)) x = 0
    simp [Frame.deriv,mfderiv_const]
    exact neg_zero
  · apply Prod.ext
    · change (1:ℝ) • (Complex.I • (Real.sqrt (2*0) • (0:Spinor))) = 0
      simp
    · rfl

theorem scalar_column_difference {f : Domain g} (sf : S f = f) :
    S (A f-D₀ f) = 0 ∧ S (D₀ (A f-D₀ f)) = 0 := by
  have sf₁ : S (A f) = 0 := by simpa only [sf] using GaugeModes.scalar_orth g hu f
  have sf₂ : S (D₀ f) = 0 := by simpa only [sf] using GaugeModes.scalar_orth g (reference_solves g 0) f
  refine ⟨by rw [map_sub,sf₁,sf₂,sub_zero],?_⟩
  have form : (fun y => (field g (A f-D₀ f) y).1) = (0 : M → Fin 3 → ℝ) := by
    funext y j
    change (field g (A f) y).1 j - (field g (D₀ f) y).1 j = 0
    rw [← sf,GaugeModes.scalar_image g hu,GaugeModes.scalar_image g (reference_solves g 0)]
    exact sub_self _
  apply field_injective g
  funext x
  change ((0 : Fin 3 → ℝ),(0 : Spinor),(field g (D₀ (A f-D₀ f)) x).2.2) = (0,0,0)
  rw [reference_rows g 0]
  congr 2
  change g.frame.divergence (fun y => (field g (A f-D₀ f) y).1) x = 0
  rw [form]
  simp [Frame.divergence,Frame.deriv,mfderiv_const]
  exact Finset.sum_eq_zero (fun _ _ => sub_self (0:ℝ))

theorem path_bound :
    ∃ L ≥ (1:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ v, ‖operator g hu.1 r t v-(reference g).op v‖ ≤ L*‖v‖ := by
  obtain ⟨L,hL,est⟩ := operator_path_lipschitz g hu.1 r
  refine ⟨L,hL,fun t ht v => ?_⟩
  rw [← start g hu]
  have q := est t 0 v
  rw [sub_zero,abs_of_nonneg ht.1] at q
  exact q.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (zero_le_one.trans hL) ht.2) (norm_nonneg _))

theorem ref_invariant (n : ℕ) (v : Domain g) (hv : v ∈ space (reference g) n) :
    S v ∈ space (reference g) n :=
  invariant_window (reference g) S (GaugeModes.square_commutes (scalar_symm g) (reference g).symmetric
    (GaugeModes.scalar_square g (reference_solves g 0))) n hv

theorem ref_constants [ConnectedSpace M] (v : Domain g) (sv : S v = v) (dv : (reference g).op v = 0) :
    ∃ t : ℝ, v = t • p₀ := by
  have hq : D₀ (S v) ∈ slice g 0 := by rw [sv]; exact dv ▸ (slice g 0).zero_mem
  obtain ⟨t,ht⟩ := gauge_mem_slice g 0 (reference_solves g 0) v hq
  exact ⟨t,sv.symm.trans ht⟩

theorem ref_nonzero [Nonempty M] : (p₀ : Domain g) ≠ 0 := by
  intro eqn
  let x : M := Classical.choice (inferInstance : Nonempty M)
  exact one_ne_zero (show (1:ℝ) = 0 from congrArg (fun v => (field g v x).2.2) eqn)

/-- At a regular irreducible monopole the finite phase-transverse inertia
formula holds uniformly for small quadratic perturbations in the physical norm. -/
theorem stationary_stable_signature [ConnectedSpace M] (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0)
    (regular : inGap g r u 1 0) :
    ∃ η > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ J : QuadraticForm ℝ (transverseSpace (reference g) S (phase g h hu) n),
      (∀ v, |J v| ≤ η*‖v‖^2) → below (compress (reference g) n A) 0 =
        (sigNeg (((energy A).restrict (transverseSpace (reference g) S (phase g h hu) n)) + J) : ℤ) +
        (finrank ℝ (scalarSpace (reference g) S n) : ℤ) := by
  let D := reference g
  have refSq := GaugeModes.square_commutes (scalar_symm g) D.symmetric
    (GaugeModes.scalar_square g (reference_solves g 0))
  have invKer (v : Domain g) (hv : D.op v = 0) : D.op (S v) = 0 := by
    have hsq : D.op (D.op (S v)) = 0 := by rw [refSq,hv,map_zero,map_zero]
    exact inner_self_eq_zero.mp (by rw [D.symmetric,hsq,inner_zero_right])
  obtain ⟨L,hL,bound⟩ := path_bound g hu
  exact cofinal_stable_signature D A S (operator_symmetric g hu.1 r 1) (scalar_symm g) (scalar_idem g)
    (GaugeModes.scalar_orth g (reference_solves g 0)) (ref_invariant g) invKer
    p₀ (scalar_idem g _) (ref_constant g) (phase_ne_zero g h hu hr irr) (ref_constants g)
    (fun _ sf => scalar_column_difference g hu sf) (GaugeModes.scalar_square g hu) (zero_le_one.trans hL)
    (bound 1 ⟨zero_le_one,le_rfl⟩)
    (hessian_resolution_of_weak_eigen g hu.1 r 1 (fun e _ hv => weakEigen_smooth_rep g r u 1 e hu.1 hv)).some
    ((gap_iff g hu.1 r 1 0).mpr regular)

/-- For a regular irreducible endpoint, genuine reference-window
compressions and ordinary Coulomb restrictions differ by exactly the
dimension of the scalar test space. -/
theorem stationary_count [ConnectedSpace M] (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0)
    (regular : inGap g r u 1 0) :
    ∀ᶠ n : ℕ in atTop, below (compress (reference g) n A) 0 =
      below (compression A (transverseSpace (reference g) S (phase g h hu) n)) 0 +
        (finrank ℝ (scalarSpace (reference g) S n) : ℤ) := by
  obtain ⟨η,hη,stable⟩ := stationary_stable_signature g hu hr irr regular
  filter_upwards [stable] with n hn
  have eqn := hn 0 (fun v => by change |(0:ℝ)| ≤ _; rw [abs_zero]; positivity)
  rw [compression_count A _ (operator_symmetric g hu.1 r 1)]
  simpa only [add_zero] using eqn

/-- The actual frozen grading at any regular irreducible monopole, computed
from the finite Coulomb Hessian modulo its constant-phase tangent. -/
theorem grading_formula [ConnectedSpace M] (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0)
    (regular : inGap g r u 1 0) {d : ℤ} (grade : HasGrading g r u d) :
    ∀ᶠ n : ℕ in atTop, d = below (compress (reference g) n (reference g).op) 0 -
      below (compression A (transverseSpace (reference g) S (phase g h hu) n)) 0 -
      (finrank ℝ (scalarSpace (reference g) S n) : ℤ) := by
  obtain ⟨P,hp⟩ := (hasGrading_iff_windowIndex g r u d).mp grade
  let path := operator g hu.1 r
  let Q : SpectralWindows.Cover 0 1 (fun t w => 0 < w ∧ Gap (path t) w) :=
    ⟨P.n,P.node,P.width,P.first,P.last,P.mono,fun i t ht =>
      ⟨(P.gaps i t ht).1,(gap_iff g hu.1 r t _).mpr (P.gaps i t ht).2.1⟩⟩
  have index : Q.index (fun t w => finrank ℝ (band (path t) (Ico 0 w))) = d := by
    rw [hp]
    unfold SpectralWindows.Cover.index
    apply Finset.sum_congr rfl
    intro i _
    change (finrank ℝ (band (path _) _) : ℤ) - (finrank ℝ (band (path _) _):ℤ) =
      (windowRank g r u _ _ : ℤ) - (windowRank g r u _ _ : ℤ)
    rw [VariationHilbert.band_rank g hu.1 r,VariationHilbert.band_rank g hu.1 r]
    rfl
  obtain ⟨L,hL,bound⟩ := path_bound g hu
  have rank0 : finrank ℝ (band (path 1) (Ico 0 0)) = 0 := by
    have empty : {v : Domain g | ∃ e ∈ Ico (0:ℝ) 0, path 1 v = e • v} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨e,he,_⟩; exact (not_lt_of_ge he.1) he.2)
    rw [band,empty,Submodule.span_empty,finrank_bot]
  have eqn := eventual_index_at_cut (reference g) path (start g hu) (fun t => operator_symmetric g hu.1 r t)
    (fun t => hessian_resolution_of_weak_eigen g hu.1 r t
      (fun e _ hv => weakEigen_smooth_rep g r u t e hu.1 hv))
    (path_continuous_difference g hu.1 r) (zero_le_one.trans hL) bound le_rfl
    ((gap_iff g hu.1 r 1 0).mpr regular) Q
  filter_upwards [eqn,stationary_count g hu hr irr regular] with n hn count
  rw [index,rank0,Nat.cast_zero,add_zero] at hn
  rw [hn]
  change _ - below (compress (reference g) n A) 0 = _
  rw [count]
  ring

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading
