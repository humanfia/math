-- Adapted from this LOT tree, o070/x0171 at deb4397, TrialProjections.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, TrialProjections.lean.
-- Adapted from this LOT tree, o060/x0156 at c381b92, TrialProjections.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombWindows
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.GaugeCutoffSpace

/-! # Measured spatial and exact projections of the grading windows -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open Submission.Obl.Weinstein__hessianSpectralWindows
open MorseIndex UniformSpace Set Filter
open scoped Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (D : Reference V) (S : V →ₗ[ℝ] V) (F : Completion V ≃ₗᵢ[ℝ] Y)

def exactSpace (n : ℕ) : Submodule ℝ V := (scalarSpace D S n).map D.op

theorem exact_le_window (n : ℕ) : exactSpace D S n ≤ space D n := by
  rintro _ ⟨x,hx,rfl⟩
  exact preserves_band _ _ hx.1

scoped instance (n : ℕ) : FiniteDimensional ℝ (exactSpace D S n) :=
  Submodule.finiteDimensional_of_le (exact_le_window D S n)

private def measuredTest : V →ₗᵢ[ℝ] Y := F.toLinearIsometry.comp (Completion.toComplₗᵢ (𝕜 := ℝ))

abbrev spatialInclusion (n : ℕ) := includeWindow F (spatialSpace D S n)
abbrev exactInclusion (n : ℕ) := includeWindow F (exactSpace D S n)

private theorem perp_scalar (hs : S.IsSymmetric) {x z : V} (hx : S x = 0) (hz : S z = z) :
    ⟪x,z⟫ = 0 := by
  calc
    ⟪x,z⟫ = ⟪x,S z⟫ := congrArg (fun w => ⟪x,w⟫) hz.symm
    _ = ⟪S x,z⟫ := (hs x z).symm
    _ = 0 := by rw [hx,inner_zero_left]

theorem reference_perp (hs : S.IsSymmetric) (n : ℕ)
    (x : spatialSpace D S n) (y : exactSpace D S n) :
    ⟪spatialInclusion D S F n x,exactInclusion D S F n y⟫ = 0 := by
  change ⟪measuredTest F x.val,measuredTest F y.val⟫ = 0
  rw [(measuredTest F).inner_map_map]
  obtain ⟨z,hz,eqn⟩ := y.property
  rw [← eqn,← D.symmetric]
  exact perp_scalar S hs ((mem_spatialSpace ..).mp x.property).2.2 ((mem_scalarSpace ..).mp hz).2

/-- For a measured residual with vanishing scalar row, the two projections in
the corrected metric sum to the full original spectral projection. -/
theorem reference_projection (hs : S.IsSymmetric) (idem : ∀ x, S (S x) = S x)
    (orth : ∀ x, S (D.op (S x)) = 0) (n : ℕ)
    (inv : ∀ v ∈ space D n, S v ∈ space D n) (y : Y)
    (zeroRow : ∀ z ∈ scalarSpace D S n, ⟪y,F (z : Completion V)⟫ = 0) :
    let j := spatialInclusion D S F n
    let e := exactInclusion D S F n
    j (j.adjoint y) + e (e.adjoint y) =
      includeWindow F (space D n) ((includeWindow F (space D n)).adjoint y) := by
  let j := spatialInclusion D S F n
  let e := exactInclusion D S F n
  let ι := measuredTest F
  let c₀ := j.adjoint y
  let e₀ := e.adjoint y
  let v := j c₀+e e₀
  have pair := reference_perp D S F hs n
  have cpair (x : spatialSpace D S n) : ⟪y-v,j x⟫ = 0 := by
    change ⟪y-(j c₀+e e₀),j x⟫ = 0
    have ec : ⟪e e₀,j x⟫ = 0 := (real_inner_comm _ _).trans (pair x e₀)
    rw [inner_sub_left,inner_add_left,ec,add_zero,window_inner]
    exact sub_eq_zero.mpr (j.adjoint_inner_left x y).symm
  have epair (x : exactSpace D S n) : ⟪y-v,e x⟫ = 0 := by
    change ⟪y-(j c₀+e e₀),e x⟫ = 0
    rw [inner_sub_left,inner_add_left,pair,zero_add,window_inner]
    exact sub_eq_zero.mpr (e.adjoint_inner_left x y).symm
  have spair (z : V) (hz : z ∈ scalarSpace D S n) : ⟪y-v,ι z⟫ = 0 := by
    have fix := ((mem_scalarSpace D S n _).mp hz).2
    have ec : S e₀.val = 0 := by
      obtain ⟨a,ha,ea⟩ := e₀.property
      rw [← ea,← ((mem_scalarSpace ..).mp ha).2]
      exact orth _
    change ⟪y-(ι c₀.val+ι e₀.val),ι z⟫ = 0
    rw [inner_sub_left,inner_add_left,ι.inner_map_map,ι.inner_map_map,show ⟪y,ι z⟫ = 0 from zeroRow z hz,
      perp_scalar S hs ((mem_spatialSpace ..).mp c₀.property).2.1 fix,perp_scalar S hs ec fix]
    simp
  rw [← projection_window]
  apply Eq.symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨⟨c₀.val+e₀.val,(space D n).add_mem c₀.property.1 (exact_le_window D S n e₀.property)⟩,
      ι.map_add ..⟩
  · rintro _ ⟨w,rfl⟩
    obtain ⟨c,hc,f,hf,z,hz,eqn⟩ := reference_decompose D S hs idem orth n inv w
    change ⟪y-v,ι w.val⟫ = 0
    rw [eqn,map_add,map_add,inner_add_right,inner_add_right,spair z hz]
    exact (by rw [show ⟪y-v,ι c⟫ = 0 from cpair ⟨c,hc⟩,
      show ⟪y-v,ι (D.op f)⟫ = 0 from epair ⟨_,⟨f,hf,rfl⟩⟩,zero_add,zero_add])

/-- On a smooth spatial test the full spectral projection already lies in the
finite Coulomb slice. This is used on the spinor-valued phase outputs. -/
theorem project_spatial_test (hs : S.IsSymmetric) (n : ℕ)
    (inv : ∀ v ∈ space D n, S v ∈ space D n) (v : V) (hv : S v = 0) (hd : S (D.op v) = 0) :
    let y := F (v : Completion V)
    let j := spatialInclusion D S F n
    j (j.adjoint y) = (windowRange F (space D n)).starProjection y := by
  let W := space D n
  let C := spatialSpace D S n
  let ι := measuredTest F
  let w := W.starProjection v
  have cw : w ∈ C := proj_spatial D S n inv hs hv hd
  have full : (windowRange F W).starProjection (ι v) = ι w := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (show ι w ∈ windowRange F W from ⟨⟨w,cw.1⟩,rfl⟩)
    rintro _ ⟨x,rfl⟩
    change ⟪ι v-ι w,ι x.val⟫ = 0
    rw [← map_sub,ι.inner_map_map]
    exact W.starProjection_inner_eq_zero v x.val x.property
  change includeWindow F C ((includeWindow F C).adjoint (ι v)) = (windowRange F W).starProjection (ι v)
  rw [← projection_window,full]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (show ι w ∈ windowRange F C from ⟨⟨w,cw⟩,rfl⟩)
  rintro _ ⟨x,rfl⟩
  change ⟪ι v-ι w,ι x.val⟫ = 0
  rw [← map_sub,ι.inner_map_map]
  exact W.starProjection_inner_eq_zero v x.val x.property.1

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
