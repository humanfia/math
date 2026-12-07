-- Adapted from this LOT tree, o070/x0183 at fb27250, CoulombProjectionLimit.lean.
-- Adapted from this LOT tree, o060/x0157 at de317ea, CoulombProjectionLimit.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialProjections

/-! # Strong convergence of the finite exact and spatial Coulomb projections -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open Submission.Obl.Weinstein__hessianSpectralWindows
open MorseIndex UniformSpace Set Filter
open scoped Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (D : Reference V) (S : V →ₗ[ℝ] V) (F : Completion V ≃ₗᵢ[ℝ] Y)

private abbrev core := F.toLinearIsometry.comp (Completion.toComplₗᵢ (𝕜 := ℝ))

omit [CompleteSpace Y] in
theorem original_window_mono : Monotone (space D) := by
  intro n m hn
  apply Submodule.span_mono
  rintro _ ⟨e,he,hx⟩
  change |e| ≤ (n:ℝ) at he
  exact ⟨e,show |e| ≤ (m:ℝ) from he.trans (Nat.cast_le.mpr hn),hx⟩

omit [CompleteSpace Y] in
/-- All ordinary measured spectral projections converge strongly to identity. -/
theorem original_window_limit (y : Y) :
    Tendsto (fun n => (windowRange F (space D n)).starProjection y) atTop (𝓝 y) := by
  apply (compact_window D.resolution F (space D) (original_window_mono D) _ (isCompact_singleton (x := y))).tendsto_at
    (mem_singleton y)
  intro i
  obtain ⟨n,hn⟩ := exists_nat_ge |D.resolution.value i|
  exact ⟨n,D.resolution.mem_band hn⟩

omit [CompleteSpace Y] in
/-- Measured projection of a smooth core input is the physical inclusion of
its algebraic orthogonal projection onto the same window. -/
theorem project_measured_core (W : Submodule ℝ V) [FiniteDimensional ℝ W] (v : V) :
    (windowRange F W).starProjection (core F v) = core F (W.starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨⟨W.starProjection v,W.starProjection_apply_mem v⟩,rfl⟩
  · rintro _ ⟨w,rfl⟩
    change ⟪core F v-core F (W.starProjection v),core F w.val⟫ = 0
    rw [←map_sub,(core F).inner_map_map]
    exact W.starProjection_inner_eq_zero _ _ w.property

/-- The continuum exact subspace is the measured closure of the gradients
of all smooth scalar tests. -/
def closedExact := (((core F).toLinearMap.comp D.op).comp S).range.topologicalClosure

local notation "U" => fun n => windowRange F (exactSpace D S n)

omit [CompleteSpace Y] in
theorem exact_range_mono : Monotone (U) := by
  rintro n m hn _ ⟨v,rfl⟩
  have hv : (v:V) ∈ exactSpace D S m := by
    obtain ⟨z,hz,e⟩ := v.property
    exact ⟨z,⟨original_window_mono D hn hz.1,hz.2⟩,e⟩
  exact ⟨⟨v.val,hv⟩,rfl⟩

omit [CompleteSpace Y] in
/-- Every smooth scalar generator is approximated by actual exact columns
inside the original finite band, with no estimate for an inverse gauge. -/
theorem exact_exhaustion (symm : S.IsSymmetric) (idem : ∀ v, S (S v) = S v)
    (inv : ∀ n v, v ∈ space D n → S v ∈ space D n) :
    (⨆ n, U n).topologicalClosure = closedExact D S F := by
  let W (n : ℕ) := space D n
  let X := ⨆ n, U n
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    apply iSup_le
    rintro n _ ⟨v,rfl⟩
    obtain ⟨z,hz,e⟩ := v.property
    exact ⟨z,congrArg (core F) ((congrArg D.op ((mem_scalarSpace D S n z).mp hz).2).trans e)⟩
  · apply Submodule.topologicalClosure_minimal _ _ X.isClosed_topologicalClosure
    rintro _ ⟨v,rfl⟩
    let y := core F (D.op (S v))
    apply mem_closure_of_tendsto (original_window_limit D F y)
    filter_upwards with n
    apply le_iSup (U) n
    let z := (W n).starProjection (S v)
    have sz : S z = z := by
      have commute (w : V) : (W n).starProjection (S w) = S ((W n).starProjection w) := by
        apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (inv n _ ((W n).starProjection_apply_mem w))
        intro a ha
        rw [←map_sub,symm]
        exact (W n).starProjection_inner_eq_zero _ _ (inv n a ha)
      exact (commute (S v)).symm.trans (congrArg (W n).starProjection (idem v))
    have hz : z ∈ scalarSpace D S n := (mem_scalarSpace D S n _).mpr ⟨(W n).starProjection_apply_mem _,sz⟩
    refine ⟨⟨D.op z,⟨z,hz,rfl⟩⟩,?_⟩
    change core F (D.op z) = (windowRange F (W n)).starProjection (core F (D.op (S v)))
    rw [project_measured_core,project_reference]

/-- The projection used by the finite Coulomb metric converges to the
orthogonal projection onto the measured exact gradients. -/
theorem exact_projection_limit (symm : S.IsSymmetric) (idem : ∀ v, S (S v) = S v)
    (inv : ∀ n v, v ∈ space D n → S v ∈ space D n)
    [(closedExact D S F).HasOrthogonalProjection] (y : Y) :
    Tendsto (fun n => exactInclusion D S F n ((exactInclusion D S F n).adjoint y))
      atTop (𝓝 ((closedExact D S F).starProjection y)) := by
  have eq := exact_exhaustion D S F symm idem inv
  let : (⨆ n, U n).topologicalClosure.HasOrthogonalProjection := eq.symm ▸ inferInstance
  have lim := Submodule.starProjection_tendsto_closure_iSup (U) (exact_range_mono D S F) y
  simp only [eq,projection_window] at lim
  exact lim

/-- Retain the scalar summand in the spatial projection on the ambient
Hilbert space. It agrees with the actual finite spatial projection on every
scalar-free force and has the full Coulomb complement as its strong limit. -/
def extendedSpatialProjection (n : ℕ) : Y →L[ℝ] Y :=
  (windowRange F (space D n)).starProjection.comp ((U n)ᗮ.starProjection)

omit [CompleteSpace Y] in
theorem extended_projection_norm (n : ℕ) : ‖extendedSpatialProjection D S F n‖ ≤ 1 := by
  exact ((windowRange F (space D n)).starProjection.opNorm_comp_le _).trans
    ((mul_le_mul (Submodule.starProjection_norm_le _) (Submodule.starProjection_norm_le _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul (1:ℝ)))

theorem extended_projection_value (n : ℕ) (y : Y) :
    extendedSpatialProjection D S F n y =
      (windowRange F (space D n)).starProjection y - exactInclusion D S F n ((exactInclusion D S F n).adjoint y) := by
  let W := windowRange F (space D n)
  let E := U n
  have sub : E ≤ W := by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨v.val,exact_le_window D S n v.property⟩,rfl⟩
  change W.starProjection (Eᗮ.starProjection y) = W.starProjection y-_
  rw [Submodule.starProjection_orthogonal_val,map_sub,Submodule.starProjection_eq_self_iff.mpr
    (sub (E.starProjection_apply_mem y)),show E.starProjection y = _ from projection_window F (exactSpace D S n) y]

theorem extended_projection_spatial (hs : S.IsSymmetric) (idem : ∀ v, S (S v) = S v)
    (orth : ∀ v, S (D.op (S v)) = 0) (n : ℕ) (inv : ∀ v ∈ space D n, S v ∈ space D n)
    (y : Y) (zeroRow : ∀ z ∈ scalarSpace D S n, ⟪y,F (z : Completion V)⟫ = 0) :
    extendedSpatialProjection D S F n y = spatialInclusion D S F n ((spatialInclusion D S F n).adjoint y) := by
  have pair := reference_projection D S F hs idem orth n inv y zeroRow
  rw [extended_projection_value,projection_window]
  exact (eq_sub_of_add_eq pair).symm

/-- The auxiliary extension converges strongly on all measured rows, so the
cutoff-limit theorem can be applied before restricting back to scalar-free
inputs. -/
theorem extended_projection_limit (symm : S.IsSymmetric) (idem : ∀ v, S (S v) = S v)
    (inv : ∀ n v, v ∈ space D n → S v ∈ space D n)
    [(closedExact D S F).HasOrthogonalProjection] (y : Y) :
    Tendsto (fun n => extendedSpatialProjection D S F n y) atTop
      (𝓝 ((closedExact D S F)ᗮ.starProjection y)) := by
  simp_rw [extended_projection_value,Submodule.starProjection_orthogonal_val]
  exact (original_window_limit D F y).sub (exact_projection_limit D S F symm idem inv y)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
