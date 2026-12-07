-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, GaugeSpectrum.lean.
-- Adapted from this LOT tree, o060/x0156 at 5f01301, GaugeSpectrum.lean.
-- Adapted from this LOT tree, o058/x0147 at fa0fbc4, GaugeSpectrum.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombRows
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge

/-! Pairing of the gauge and scalar modes in a stationary endpoint Hessian. -/

noncomputable section

namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.GaugeModes
open Submission.Obl.Weinstein__hessianSpectralWindows
open Set Module
open scoped RealInnerProductSpace

section Linear
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (A S : V →ₗ[ℝ] V)

/-- The extended gauge directions include the scalar tests and their Hessian images. -/
def vertical := LinearMap.range S ⊔ (LinearMap.range S).map A

private theorem mem_vertical_iff (v : V) : v ∈ vertical A S ↔ ∃ x y, v = S x + A (S y) := by
  constructor
  · intro hv
    obtain ⟨_,⟨x,rfl⟩,_,⟨_,⟨y,rfl⟩,rfl⟩,he⟩ := Submodule.mem_sup.mp hv
    exact ⟨x,y,he.symm⟩
  · rintro ⟨x,y,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨_,⟨y,rfl⟩,rfl⟩,rfl⟩

/-- Reflection in the spatial part of the extended domain. -/
def reflect : V →ₗ[ℝ] V := LinearMap.id - (2:ℝ) • S

private theorem reflect_apply (x : V) : reflect S x = x - (2:ℝ) • S x := rfl

variable {A S}
private theorem reflect_involutive (idem : ∀ x, S (S x) = S x) : Function.Involutive (reflect S) := by
  intro x
  change (x - (2:ℝ) • S x) - (2:ℝ) • S (x - (2:ℝ) • S x) = x
  rw [map_sub,S.map_smul,idem]
  simp only [two_smul]
  abel

private def reflectEquiv (idem : ∀ x, S (S x) = S x) : V ≃ₗ[ℝ] V :=
  { reflect S with
    invFun := reflect S
    left_inv := reflect_involutive idem
    right_inv := reflect_involutive idem }

private theorem reflect_scalar (idem : ∀ x, S (S x) = S x) (x : V) :
    reflect S (S x) = -S x := by rw [reflect_apply,idem,two_smul]; abel

private theorem reflect_image (orth : ∀ x, S (A (S x)) = 0) (x : V) :
    reflect S (A (S x)) = A (S x) := by rw [reflect_apply,orth,smul_zero,sub_zero]

private theorem reflect_vertical (idem : ∀ x, S (S x) = S x) (orth : ∀ x, S (A (S x)) = 0)
    {v : V} (hv : v ∈ vertical A S) : reflect S v ∈ vertical A S := by
  obtain ⟨x,y,rfl⟩ := (mem_vertical_iff A S v).mp hv
  rw [map_add,reflect_scalar idem,reflect_image orth]
  exact (mem_vertical_iff A S _).mpr ⟨-x,y,by rw [map_neg]⟩

private theorem anticommute (idem : ∀ x, S (S x) = S x) (orth : ∀ x, S (A (S x)) = 0)
    (square : ∀ x, A (A (S x)) = S (A (A (S x)))) {v : V} (hv : v ∈ vertical A S) :
    A (reflect S v) = -reflect S (A v) := by
  obtain ⟨x,y,rfl⟩ := (mem_vertical_iff A S v).mp hv
  have sq : reflect S (A (A (S y))) = -A (A (S y)) := by
    rw [reflect_apply,← square,two_smul]; abel
  simp only [map_add,reflect_scalar idem,reflect_image orth,map_neg,sq]
  abel

/-- The span of the gauge eigenvectors whose eigenvalues are in the specified set. -/
def verticalBand (A S : V →ₗ[ℝ] V) (J : Set ℝ) :=
  Submodule.span ℝ {v | v ∈ vertical A S ∧ ∃ e ∈ J, A v = e • v}

/-- The gauge spectrum in a band and its reflected band have equal multiplicity. -/
theorem band_pairing (idem : ∀ x, S (S x) = S x) (orth : ∀ x, S (A (S x)) = 0)
    (square : ∀ x, A (A (S x)) = S (A (A (S x)))) (J : Set ℝ) :
    finrank ℝ (verticalBand A S J) = finrank ℝ (verticalBand A S (Neg.neg '' J)) := by
  let R := reflectEquiv idem
  let V₀ (J : Set ℝ) := {v | v ∈ vertical A S ∧ ∃ e ∈ J, A v = e • v}
  have neg {v : V} {e : ℝ} (hv : v ∈ vertical A S) (h : A v = e • v) : A (R v) = (-e) • R v := by
    change A (reflect S v) = _
    rw [anticommute idem orth square hv,h,map_smul,neg_smul]
    rfl
  have eqn : R.toLinearMap '' V₀ J = V₀ (Neg.neg '' J) := by
    ext v
    constructor
    · rintro ⟨z,⟨hz,e,he,ev⟩,rfl⟩
      exact ⟨reflect_vertical idem orth hz,-e,⟨e,he,rfl⟩,neg hz ev⟩
    · rintro ⟨hv,_,⟨e,he,rfl⟩,ev⟩
      refine ⟨R v,⟨reflect_vertical idem orth hv,e,he,?_⟩,reflect_involutive idem v⟩
      simpa only [neg_neg] using neg hv ev
  change finrank ℝ (Submodule.span ℝ (V₀ J)) = finrank ℝ (Submodule.span ℝ (V₀ _))
  rw [← eqn,← Submodule.map_span]
  exact (Submodule.equivMapOfInjective R.toLinearMap R.injective _).finrank_eq

theorem kernel_vertical_scalar (hs : S.IsSymmetric) (ha : A.IsSymmetric) (idem : ∀ x, S (S x) = S x)
    (orth : ∀ x, S (A (S x)) = 0) {v : V} (hv : v ∈ vertical A S) (hz : A v = 0) : v = S v := by
  obtain ⟨x,y,eqn⟩ := (mem_vertical_iff A S v).mp hv
  have e₁ : ⟪v,A (S y)⟫ = 0 := by rw [← ha,hz,inner_zero_left]
  have e₂ : ⟪S x,A (S y)⟫ = 0 := by rw [hs,orth,inner_zero_right]
  rw [eqn,inner_add_left,e₂,zero_add,real_inner_self_eq_norm_sq] at e₁
  have hv₀ := norm_eq_zero.mp (sq_eq_zero_iff.mp e₁)
  rw [eqn,hv₀,add_zero,idem]

theorem square_commutes (hS : S.IsSymmetric) (hA : A.IsSymmetric)
    (square : ∀ x, A (A (S x)) = S (A (A (S x)))) (v : V) : A (A (S v)) = S (A (A v)) := by
  apply ext_inner_right ℝ
  intro w
  calc
    ⟪A (A (S v)),w⟫ = ⟪A (A (S v)),S w⟫ :=
      (congrArg (fun z => ⟪z,w⟫) (square v)).trans (hS _ _)
    _ = ⟪v,A (A (S w))⟫ := by rw [hA (A (S v)),hA (S v),hS v,← square w]
    _ = ⟪S (A (A v)),w⟫ := by rw [hS (A (A v)) w,hA (A v),hA v]

/-- The complementary eigenvectors have vanishing scalar and gauge rows. -/
def horizontalBand (A S : V →ₗ[ℝ] V) (J : Set ℝ) :=
  Submodule.span ℝ {v | S v = 0 ∧ ∃ e ∈ J, A v = e • v}

private theorem eigen_parts (hS : S.IsSymmetric) (hA : A.IsSymmetric) (idem : ∀ x, S (S x) = S x)
    (orth : ∀ x, S (A (S x)) = 0) (square : ∀ x, A (A (S x)) = S (A (A (S x))))
    {v : V} {e : ℝ} (ev : A v = e • v) :
    ∃ z ∈ vertical A S, A z = e • z ∧ S z = S v := by
  have s₂ : A (A (S v)) = (e * e) • S v := by
    rw [square_commutes hS hA square,ev,map_smul,ev,smul_smul,map_smul]
  by_cases he : e = 0
  · subst e
    have vv : A (A (S v)) = 0 := by simpa only [zero_mul,zero_smul] using s₂
    have e₀ := hA (S v) (A (S v))
    rw [vv,inner_zero_right,real_inner_self_eq_norm_sq] at e₀
    refine ⟨S v,Submodule.mem_sup_left ⟨v,rfl⟩,?_,idem v⟩
    rw [zero_smul,(norm_eq_zero.mp (sq_eq_zero_iff.mp e₀))]
  · let z := S v + e⁻¹ • A (S v)
    refine ⟨z,(mem_vertical_iff A S z).mpr ⟨v,e⁻¹ • v,by simp [z]⟩,?_,?_⟩
    · dsimp only [z]
      rw [map_add,map_smul,s₂,smul_add,smul_smul,smul_smul,← mul_assoc,inv_mul_cancel₀ he,
        one_mul,mul_inv_cancel₀ he,one_smul,add_comm]
    · simp only [z,map_add,map_smul,idem,orth,smul_zero,add_zero]

/-- At a stationary Hessian every eigenvector has a horizontal component and
a gauge component with the very same eigenvalue, including at zero. -/
theorem band_decomposition (hS : S.IsSymmetric) (hA : A.IsSymmetric) (idem : ∀ x, S (S x) = S x)
    (orth : ∀ x, S (A (S x)) = 0) (square : ∀ x, A (A (S x)) = S (A (A (S x)))) (J : Set ℝ) :
    DiscreteSpectral.band A J = horizontalBand A S J ⊔ verticalBand A S J := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨e,he,ev⟩
    obtain ⟨z,hz,ez,sz⟩ := eigen_parts hS hA idem orth square ev
    apply Submodule.mem_sup.mpr
    exact ⟨v-z,Submodule.subset_span ⟨by rw [map_sub,sz,sub_self],e,he,by rw [map_sub,ev,ez,smul_sub]⟩,
      z,Submodule.subset_span ⟨hz,e,he,ez⟩,sub_add_cancel v z⟩
  · exact sup_le (Submodule.span_mono (fun _ h => h.2)) (Submodule.span_mono (fun _ h => h.2))

theorem bands_disjoint (hS : S.IsSymmetric) (hA : A.IsSymmetric) (J : Set ℝ) :
    Disjoint (horizontalBand A S J) (verticalBand A S J) := by
  have hor {v} (hv : v ∈ horizontalBand A S J) (z : V) (hz : z ∈ vertical A S) : ⟪v,z⟫ = 0 := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨sx,e,_,ex⟩ := hx
      obtain ⟨a,b,rfl⟩ := (mem_vertical_iff A S z).mp hz
      rw [inner_add_right,← hS x a,← hA x (S b),ex,real_inner_smul_left,← hS x b,sx,inner_zero_left,inner_zero_left,mul_zero,add_zero]
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
    | smul t x _ hx => rw [real_inner_smul_left,hx,mul_zero]
  have inc : verticalBand A S J ≤ vertical A S := Submodule.span_le.mpr fun _ h => h.1
  exact Submodule.disjoint_def.mpr fun x hx hy => (inner_self_eq_zero.mp (hor hx x (inc hy)))

end Linear

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open CoulombAction HessianGradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) {h : OneForm I (M := M)}
  {r : ℝ} {u : Configuration I M} (hu : Solves g h r u)

local notation "A" => operator g (And.left hu) r 1
local notation "S" => onSmooth g scalarBlock

theorem scalar_image (v : Domain g) : field g (A (S v)) =
    gauge g.frame (scaledSpinor r u) (fun x => (field g v x).2.2) := by
  funext x
  rw [operator_field]
  exact hessian_scalar g r u _ x

theorem scalar_orth (v : Domain g) : S (A (S v)) = 0 := by
  apply field_injective g
  funext x
  change ((0 : Fin 3 → ℝ),(0 : Spinor),(field g (A (S v)) x).2.2) = (0,0,0)
  rw [scalar_image g hu]
  rfl

theorem scalar_square (v : Domain g) : A (A (S v)) = S (A (A (S v))) := by
  let z := fun x => (field g v x).2.2
  have hz : ContMDiff I 𝓘(ℝ) ∞ z := gaugePart.contDiff.contMDiff.comp (field_smooth g v)
  have he (x) : field g (A (A (S v))) x = _ :=
    (congrFun (operator_field g hu.1 r 1 (A (S v))) x).trans
      ((congrArg (fun s => hessian g r u 1 s x) (scalar_image g hu v)).trans (hessian_gauge g hu hz x))
  apply field_injective g
  funext x
  change field g (A (A (S v))) x = (0,0,(field g (A (A (S v))) x).2.2)
  rw [he x]
  rfl

/-- On every actual smooth stationary Hessian, positive and negative pure
gauge modes come in pairs, including their multiplicities. -/
theorem stationary_gauge_band_pairing (J : Set ℝ) :
    finrank ℝ (verticalBand A S J) = finrank ℝ (verticalBand A S (Neg.neg '' J)) :=
  band_pairing (scalar_idem g) (scalar_orth g hu) (scalar_square g hu) J

theorem vertical_kernel_trivial [PreconnectedSpace M] (hr : 0 < r) (hirr : ∃ x, u.spinor x ≠ 0)
    {v : Domain g} (hv : v ∈ vertical A S) (hz : A v = 0) : v = 0 := by
  have he : Eigen g r u 1 0 (field g v) := (mem_eigenspace_iff g hu.1 r 1 0 v).mp
    (Module.End.mem_eigenspace_iff.mpr (by simpa only [zero_smul] using hz))
  have sc := kernel_scalar_zero g hr hu hirr he
  have sv := kernel_vertical_scalar (scalar_symm g) (operator_symmetric g hu.1 r 1) (scalar_idem g)
    (scalar_orth g hu) hv hz
  apply field_injective g
  funext x
  rw [sv]
  change ((0 : Fin 3 → ℝ),(0 : Spinor),(field g v x).2.2) = (0,0,0)
  rw [sc x]

/-- In every bounded band the two pieces of the stationary Hessian contribute
additively to the actual smooth spectral multiplicity. -/
theorem stationary_band_rank (J : Set ℝ) {R : ℝ} (bound : ∀ e ∈ J, |e| ≤ R) :
    finrank ℝ (SpectralBands.band g r u 1 J) = finrank ℝ (horizontalBand A S J) +
      finrank ℝ (verticalBand A S J) := by
  let b := (hessian_resolution_of_weak_eigen g hu.1 r 1
    (fun e _ hv => weakEigen_smooth_rep g r u 1 e hu.1 hv)).some
  let := b.finite_band (operator_symmetric g hu.1 r 1) bound
  have decomp := band_decomposition (scalar_symm g) (operator_symmetric g hu.1 r 1)
    (scalar_idem g) (scalar_orth g hu) (scalar_square g hu) J
  have i₁ : horizontalBand A S J ≤ DiscreteSpectral.band A J := decomp ▸ le_sup_left
  have i₂ : verticalBand A S J ≤ DiscreteSpectral.band A J := decomp ▸ le_sup_right
  let := Submodule.finiteDimensional_of_le i₁
  let := Submodule.finiteDimensional_of_le i₂
  have eqn := Submodule.finrank_sup_add_finrank_inf_eq (horizontalBand A S J) (verticalBand A S J)
  rw [(bands_disjoint (scalar_symm g) (operator_symmetric g hu.1 r 1) J).eq_bot,finrank_bot,add_zero,← decomp,band_rank g hu.1] at eqn
  exact eqn

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.GaugeModes
