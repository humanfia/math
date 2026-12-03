/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshPhysicalProfileLimits.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshPhysicalProfileLimits.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshOriginalFrame
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshTimeLimits
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedProfileLimits

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology MeasureTheory
open scoped FiniteApertureMesh

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}

/-- The canonical five-coordinate profile on the actual mesh law, using
its ORIGINAL particle, time, physical coordinates and retained normal. -/
noncomputable def physicalDepthProfile
    (M : FiniteApertureMesh γ ρ L V A c originalLaw stages) (aspect : ℝ) : (Fin 5 → ℝ) → ℝ :=
  PhysicalProfile.matchedPhysicalProfile M.sampleMeasure (fun ω => (M.source ω).1) V A ρ aspect
    (fun ω => c (M.source ω).2) M.originalSlope

end FiniteApertureMesh

/-- A physical profile extracted on a further strict subsequence of the
already selected scalar/time meshes. Their limits and original laws are
retained; the normal is the actual original sampled unit frame's slope. -/
structure MeshPhysicalProfileLimits {γ β m : ℝ} {F : CriticalInput γ β m}
    {S : CriticalDyadicMeshes F} (R : DyadicShapeTimeLimits S) where
  index : ℕ → ℕ
  index_strict : StrictMono index
  profile : (Fin 5 → ℝ) → ℝ
  profileK : NNReal
  profile_lipschitz : LipschitzWith profileK profile
  profile_tendsto : TendstoLocallyUniformlyOn
    (fun n => (S.mesh (R.shape.index (index n))).physicalDepthProfile m) profile atTop
    (PhysicalProfile.matchedProfileDomain m)
  profile_bounds : PhysicalProfile.MatchedProfileBounds m profile

theorem exists_mesh_physical_profile_limits {γ β m : ℝ} {F : CriticalInput γ β m}
    {S : CriticalDyadicMeshes F} (R : DyadicShapeTimeLimits S) :
    Nonempty (MeshPhysicalProfileLimits R) := by
  have hm : 0 ≤ m := (F.seq.aspect_pos 0).le.trans (F.seq.aspect_le 0)
  have hρlim := (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp
    R.shape.index_strict.tendsto_atTop
  have hlog := Submission.Lib.BR3DepthProfiles.log_precision_tendsto
    (fun n => F.seq.precision_pos (S.index (R.shape.index n))) hρlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlog.eventually_ge_atTop 1)
  let shift := fun n => N + n
  have hshift : StrictMono shift := fun _ _ h => Nat.add_lt_add_left h N
  let idx := fun n => R.shape.index (shift n)
  let μ := fun n => (S.mesh (idx n)).sampleMeasure
  let particle := fun n ω => ((S.mesh (idx n)).source ω).1
  let V := fun n => (F.seq.data (S.index (idx n))).V
  let A := fun n => (F.seq.data (S.index (idx n))).A₀
  let time := fun n ω => (F.seq.data (S.index (idx n))).c ((S.mesh (idx n)).source ω).2
  let normal := fun n => (S.mesh (idx n)).originalSlope
  let ρ := fun n => F.seq.ρ (S.index (idx n))
  have htime (n : ℕ) (ω : (S.mesh (idx n)).Ω) : |time n ω| ≤ 1 := by
    have ht := ((F.seq.data (S.index (idx n))).time ((S.mesh (idx n)).source ω).2).1
    rw [abs_of_nonneg ht.1]
    exact ht.2
  obtain ⟨g, φ, hφ, hLip, _hanchor, hconv, hbounds⟩ :=
    PhysicalProfile.exists_matchedPhysicalProfile_with_bounds μ particle V A time normal hm ρ
      (fun n => F.seq.precision_pos _) (fun n => F.seq.precision_lt_one _)
      (fun n => hN (shift n) (Nat.le_add_right N n)) (hρlim.comp hshift.tendsto_atTop) 2 htime
      (fun n ω => (S.mesh (idx n)).originalSlope_abs ω)
      (fun n i => ((F.seq.data (S.index (idx n))).norm i).1)
      (fun n i => ((F.seq.data (S.index (idx n))).norm i).2)
  refine ⟨{
    index := shift ∘ φ
    index_strict := hshift.comp hφ
    profile := g
    profileK := ⟨5 + m, by linarith⟩
    profile_lipschitz := hLip
    profile_tendsto := hconv
    profile_bounds := hbounds }⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
