-- Adapted from this LOT tree, o070/x0171 at deb4397, AbelianEquilibrium.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PenalizedAction
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactDivergence

/-! The fixed critical point of the harmonic-penalized action in every ordinary
Coulomb window of width at least two. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity (couplingTest)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (referenceConfig reference_solves onSmooth scalarBlock)
open MorseIndex HessianGradient SpectralBands Module MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "K" => trialHarmonic g
local notation "j" => spatialInclusion D S (physicalEquiv g)
local notation "h₀" h => And.left (reference_solves g h)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless] in
private theorem dirac_zero_spinor (P : M → Fin 3 → ℝ) (x : M) :
    g.frame.dirac P (fun _ => 0) x = 0 := by
  simpa only [zero_smul] using ContactSpinConnection.dirac_complex_smul g.frame P
    (s := fun _ => 0) contMDiff_const 0 x

-- The eigenmode and residual arguments adapt AbelianBlock.lean from this LOT
-- tree, o060/x0156 at 97ddc20, originally o058/x0142 at d8dabf1.
theorem contact_eigenmode : (D).op (couplingTest g) = (2 : ℝ) • couplingTest g := by
  apply field_injective g
  funext x
  rw [show field g ((D).op (couplingTest g)) x = _ from CoulombAction.reference_rows g 0 _ x]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    change g.frame.curl (g.frame.components a) x i - g.frame.deriv i (fun _ => 0) x =
      2 * g.frame.components a x i
    rw [g.adapted,Frame.deriv,mfderiv_const]
    exact sub_zero _
  · change g.frame.dirac _ (fun _ => 0) x = (2 : ℝ) • (0 : Spinor)
    rw [smul_zero,dirac_zero_spinor]
  · change g.frame.divergence (g.frame.components a) x = 2*(0:ℝ)
    simpa using framed_contact_divergence_zero g x

/-- The actual contact forcing as a vector in the finite Coulomb space. -/
def contactColumn {n : ℕ} (hn : 2 ≤ n) : C n := by
  have hS : S (couplingTest g) = 0 := field_injective g rfl
  refine ⟨couplingTest g, (mem_spatialSpace ..).mpr ⟨?_,hS,?_⟩⟩
  · apply Submodule.subset_span
    exact ⟨2, by change |(2:ℝ)| ≤ n; rw [abs_of_pos (by norm_num)]; exact_mod_cast hn,
      contact_eigenmode g⟩
  · rw [contact_eigenmode,map_smul,hS,smul_zero]

/-- The uncompressed reference operator preserves the ordinary Coulomb window. -/
def spatialOperator (n : ℕ) : C n →ₗ[ℝ] C n := by
  refine ((D).op.comp (C n).subtype).codRestrict (C n) ?_
  intro d
  obtain ⟨hb,hs,hd⟩ := (mem_spatialSpace ..).mp d.property
  apply (mem_spatialSpace ..).mpr
  refine ⟨preserves_band _ _ hb,hd,?_⟩
  change S ((D).op ((D).op d.val)) = 0
  rw [← GaugeModes.square_commutes (CoulombAction.scalar_symm g) (D).symmetric
      (GaugeModes.scalar_square g (reference_solves g 0)),hs,map_zero,map_zero]

theorem spatialOperator_symm (n : ℕ) : (spatialOperator g n).IsSymmetric :=
  fun x y => (D).symmetric x.val y.val

theorem spatialOperator_contact {n : ℕ} (hn : 2 ≤ n) :
    spatialOperator g n (contactColumn g hn) = (2 : ℝ) • contactColumn g hn :=
  Subtype.ext (contact_eigenmode g)

private theorem fixed_operator (h : OneForm I (M := M)) (v : Domain g)
    (fixed : ∀ x, (field g v x).2.1 = 0) :
    operator g (h₀ h) 0 1 v = (D).op v := by
  apply field_injective g
  funext x
  change field g (operator g (h₀ h) 0 1 v) x = field g (operator g (h₀ 0) 0 1 v) x
  rw [CoulombAction.reference_rows,CoulombAction.reference_rows]
  have zero : (fun y => (field g v y).2.1) = fun _ => (0 : Spinor) := funext fixed
  rw [zero,dirac_zero_spinor,dirac_zero_spinor]

private theorem fixed_residual (h : OneForm I (M := M)) (r : ℝ) (v : Domain g)
    (fixed : ∀ x, (field g v x).2.1 = 0) :
    monopoleResidual g (h₀ h) 0 (GraphHilbert.testGraph _ v,r) =
      smoothAsLp g ((D).op v + r • couplingTest g) := by
  let hu := (reference_solves g h).1
  let z := GraphHilbert.testGraph (operator g hu 0 1) v
  have hQ : graphBilinear g hu 0 1 quadraticFiber z z = 0 := by
    apply Lp.ext
    filter_upwards [graphBilinear_test g hu 0 1 quadraticFiber v v, Lp.coeFn_zero Fiber 2 g.vol] with x hx hz
    change graphBilinear g hu 0 1 quadraticFiber (GraphHilbert.testGraph _ v)
      (GraphHilbert.testGraph _ v) x = _
    rw [hx,quadraticFiber_apply,fixed]
    simp only [hz,Pi.zero_apply]
    simp [cliff,realPair]
    rfl
  change (graphAction g hu 0 1 z + r • smoothAsLp g (couplingTest g)) + _ = _
  rw [hQ,add_zero,graphAction_test,physicalEquiv_coe,fixed_operator g h v fixed,map_add,map_smul]

theorem fixed_gradient (h : OneForm I (M := M)) (r : ℝ) {n : ℕ} (hn : 2 ≤ n) (d : C n)
    (fixed : ∀ x, (field g d.val x).2.1 = 0) :
    physicalGradient g h n (r,d) = spatialOperator g n d + r • contactColumn g hn := by
  let w := spatialOperator g n d + r • contactColumn g hn
  change (j n).adjoint (monopoleResidual g (h₀ h) 0 (GraphHilbert.testGraph _ d.val,r)) = w
  rw [fixed_residual g h r d.val fixed, ← show j n w = smoothAsLp g ((D).op d.val + r • couplingTest g)
    from physicalEquiv_coe g w.val]
  exact ext_inner_right ℝ fun v => ((j n).adjoint_inner_left v (j n w)).trans (window_inner _ _ _ _)

/-- The fixed state is the contact eigenmode translated by the coupling. -/
def fixedCenter {n : ℕ} (hn : 2 ≤ n) (r : ℝ) : C n := (-(r/2)) • contactColumn g hn

theorem fixedCenter_spinor {n : ℕ} (hn : 2 ≤ n) (r : ℝ) (x : M) :
    (field g (fixedCenter g hn r).val x).2.1 = 0 := smul_zero _

theorem projection_spatialOperator (n : ℕ) (v : C n) :
    (K n).orthogonalProjectionOnto (spatialOperator g n v) = 0 := by
  apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
  intro k hk
  change ⟪k.val,(D).op v.val⟫ = 0
  rw [← (D).symmetric,hk.1,inner_zero_left]

theorem fixedCenter_projection {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    (K n).orthogonalProjectionOnto (fixedCenter g hn r) = 0 := by
  have hc := projection_spatialOperator g n (contactColumn g hn)
  rw [spatialOperator_contact,map_smul,smul_eq_zero] at hc
  rw [fixedCenter,map_smul,hc.resolve_left (by norm_num),smul_zero]

theorem fixedCenter_gradient (h : OneForm I (M := M)) {n : ℕ} (hn : 2 ≤ n)
    (r : ℝ) : physicalGradient g h n (r,fixedCenter g hn r) = 0 := by
  rw [fixed_gradient g h r hn _ (fixedCenter_spinor g hn r),fixedCenter,map_smul,
    spatialOperator_contact,smul_smul,← add_smul,show -(r/2)*2+r=0 by ring,zero_smul]

/-- The proper harmonic height singles out one lift of the reducible. This
classification is exact at fixed cutoff and independent of the positive weight. -/
theorem fixed_stationary_iff (h : OneForm I (M := M)) {n : ℕ} (hn : 2 ≤ n) (r μ : ℝ)
    (hμ : 0 < μ) (d : C n) (fixed : ∀ x, (field g d.val x).2.1 = 0) :
    physicalGradient g h n (r,d) + μ • harmonicGradient g n d = 0 ↔
      d = fixedCenter g hn r := by
  let P := (K n).orthogonalProjectionOnto
  have c₀ := fixedCenter_projection g hn r
  have cen := fixedCenter_gradient g h hn r
  rw [fixed_gradient g h r hn _ (fixedCenter_spinor g hn r)] at cen
  constructor
  · intro hd
    rw [fixed_gradient g h r hn d fixed] at hd
    have sub : spatialOperator g n (d-fixedCenter g hn r) + μ • harmonicGradient g n d = 0 := by
      rw [map_sub]
      calc
        _ = (spatialOperator g n d + r • contactColumn g hn + μ • harmonicGradient g n d) -
            (spatialOperator g n (fixedCenter g hn r) + r • contactColumn g hn) := by abel
        _ = 0 := by rw [hd,cen,sub_self]
    have hp := congrArg P sub
    have pf : P (harmonicGradient g n d) = HarmonicPenalty.force (P d) :=
      (K n).orthogonalProjectionOnto_mem_subspace_eq_self _
    change P (_ + _ • _) = P 0 at hp
    rw [map_add,map_smul,map_zero,projection_spatialOperator,zero_add,pf] at hp
    have pd := HarmonicPenalty.force_eq_zero.mp ((smul_eq_zero.mp hp).resolve_left hμ.ne')
    have hg : harmonicGradient g n d = 0 := by
      exact congrArg (fun z : K n => (z : C n)) (HarmonicPenalty.force_eq_zero.mpr pd)
    rw [hg,smul_zero,add_zero] at sub
    have mem : d-fixedCenter g hn r ∈ K n :=
      ⟨congrArg Subtype.val sub,fun x => sub_eq_zero.mpr ((fixed x).trans (fixedCenter_spinor g hn r x).symm)⟩
    have same := congrArg Subtype.val ((K n).orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,mem⟩)
    change (P (d-fixedCenter g hn r) : C n) = d-fixedCenter g hn r at same
    rw [map_sub,pd,c₀,sub_zero,Submodule.coe_zero] at same
    exact sub_eq_zero.mp same.symm
  · rintro rfl
    rw [fixedCenter_gradient,harmonicGradient,c₀,HarmonicPenalty.force,smul_zero,Submodule.coe_zero,smul_zero,add_zero]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
