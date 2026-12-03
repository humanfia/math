/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshTimeLimits.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshTimeLimits.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DyadicShapeEndpoints
import Submission.Obl.br3_selected_profile_affine_block_laws.TimeProfile

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped FiniteApertureMesh

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}

scoped instance sampleNonempty (M : FiniteApertureMesh γ ρ L V A c originalLaw stages) :
    Nonempty M.Ω := by
  classical
  by_contra h
  letI : IsEmpty M.Ω := not_nonempty_iff.mp h
  have hh := M.prob
  simpa using hh

scoped instance sampleMeasurableSpace (M : FiniteApertureMesh γ ρ L V A c originalLaw stages) :
    MeasurableSpace M.Ω := ⊤

scoped instance sampleMeasurableSingleton (M : FiniteApertureMesh γ ρ L V A c originalLaw stages) :
    MeasurableSingletonClass M.Ω := ⟨fun _ => trivial⟩

noncomputable def sampleMeasure (M : FiniteApertureMesh γ ρ L V A c originalLaw stages) :
    Measure M.Ω := tableMeasure M.p

scoped instance sampleProbability (M : FiniteApertureMesh γ ρ L V A c originalLaw stages) :
    IsProbabilityMeasure M.sampleMeasure := tableMeasure_probability M.p M.nonneg M.prob

/-- Time information is always computed on the mesh's actual law and
conditioned on its original particle label. -/
noncomputable def timeProfile (M : FiniteApertureMesh γ ρ L V A c originalLaw stages) : ℝ → ℝ :=
  finiteTimeProfile M.sampleMeasure (fun ω => (M.source ω).1) ρ (fun ω => c (M.source ω).2)

end FiniteApertureMesh

namespace DyadicShapeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}

noncomputable def reindex (R : DyadicShapeLimits S) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    DyadicShapeLimits S where
  index := R.index ∘ φ
  index_strict := R.index_strict.comp hφ
  b := R.b
  a := R.a
  bounds := R.bounds
  b_tendsto := fun q => (R.b_tendsto q).comp hφ.tendsto_atTop
  a_tendsto := fun q => (R.a_tendsto q).comp hφ.tendsto_atTop

end DyadicShapeLimits

/-- Simultaneous scalar shape limits and a conditional time-entropy limit,
all on a single subsequence of the supplied actual critical meshes. -/
structure DyadicShapeTimeLimits {γ β m : ℝ} {F : CriticalInput γ β m}
    (S : CriticalDyadicMeshes F) where
  shape : DyadicShapeLimits S
  time : ℝ → ℝ
  time_lipschitz : LipschitzWith 1 time
  time_zero : time 0 = 0
  time_monotone : Monotone time
  time_tendsto : TendstoLocallyUniformly
    (fun n => (S.mesh (shape.index n)).timeProfile) time atTop

theorem exists_dyadic_shape_time_limits {γ β m : ℝ} {F : CriticalInput γ β m}
    (S : CriticalDyadicMeshes F) : Nonempty (DyadicShapeTimeLimits S) := by
  classical
  obtain ⟨R⟩ := exists_dyadic_shape_limits S
  have hρlim := (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp
    R.index_strict.tendsto_atTop
  have hlog := Submission.Lib.BR3DepthProfiles.log_precision_tendsto
    (fun n => F.seq.precision_pos (S.index (R.index n))) hρlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlog.eventually_ge_atTop 1)
  let shift : ℕ → ℕ := fun n => N + n
  have hshift : StrictMono shift := fun _ _ h => Nat.add_lt_add_left h N
  let idx := fun n => R.index (shift n)
  let Ω := fun n => (S.mesh (idx n)).Ω
  let μ := fun n => (S.mesh (idx n)).sampleMeasure
  let particle := fun n (ω : Ω n) => ((S.mesh (idx n)).source ω).1
  let time := fun n (ω : Ω n) => (F.seq.data (S.index (idx n))).c
    ((S.mesh (idx n)).source ω).2
  let ρ := fun n => F.seq.ρ (S.index (idx n))
  have htime (n : ℕ) (ω : Ω n) : |time n ω| ≤ 1 := by
    have ht := ((F.seq.data (S.index (idx n))).time ((S.mesh (idx n)).source ω).2).1
    change |(F.seq.data (S.index (idx n))).c ((S.mesh (idx n)).source ω).2| ≤ 1
    rw [abs_of_nonneg ht.1]
    exact ht.2
  obtain ⟨T, φ, hφ, hLip, hz, hmono, hlim⟩ := exists_finiteTimeProfile_limit
    μ particle time ρ
    (fun n => F.seq.precision_pos (S.index (idx n)))
    (fun n => F.seq.precision_lt_one (S.index (idx n)))
    (fun n => hN (shift n) (Nat.le_add_right N n))
    (hρlim.comp hshift.tendsto_atTop) htime
  refine ⟨{
    shape := R.reindex (shift ∘ φ) (hshift.comp hφ)
    time := T
    time_lipschitz := hLip
    time_zero := hz
    time_monotone := hmono
    time_tendsto := ?_ }⟩
  exact hlim

end Submission.Obl.br3_selected_profile_affine_block_laws
