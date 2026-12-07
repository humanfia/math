-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/SurfacePi1EndomorphismMap.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfacePi1EndomorphismMap
section

variable {C Y : Type*} [TopologicalSpace C] [T2Space C] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.nullhomotopic_of_parametrizing_loop, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/CircleNullhomotopy.lean:16-58, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | section | variable {C Y : Type*} [TopologicalSpace C] [T2Space C] [TopologicalSpace Y]
/-- Triviality of the image of the parametrizing loop gives a free nullhomotopy
of the whole circle map. -/
theorem nullhomotopic_of_parametrizing_loop {c : C} (q : Path c c)
    (hq : Function.Surjective q)
    (hfib : ∀ s t : unitInterval, q s = q t →
      s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0)
    (f : ContinuousMap C Y)
    (h : FundamentalGroup.map f c
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) = 1) :
    f.Homotopic (ContinuousMap.const C (f c)) := by
  have hloop : (q.map f.continuous).Homotopic (Path.refl (f c)) := by
    apply Path.Homotopic.Quotient.exact
    exact congrArg FundamentalGroup.toPath h
  obtain ⟨H⟩ := hloop
  let Q : ContinuousMap (unitInterval × unitInterval) (unitInterval × C) :=
    (ContinuousMap.id unitInterval).prodMap q.toContinuousMap
  have hQsurj : Function.Surjective Q := by
    rintro ⟨s, z⟩
    obtain ⟨t, rfl⟩ := hq z
    exact ⟨(s, t), rfl⟩
  have hQ : Topology.IsQuotientMap Q := .of_surjective_continuous hQsurj Q.continuous
  have hrespect : ∀ a b, Q a = Q b → H a = H b := by
    rintro ⟨s, u⟩ ⟨t, v⟩ heq
    have hst : s = t := congrArg Prod.fst heq
    have huv : q u = q v := congrArg Prod.snd heq
    subst t
    rcases hfib u v huv with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp
    · simp
  let K := hQ.lift H.toContinuousMap hrespect
  have hK (s t : unitInterval) : K (s, q t) = H (s, t) :=
    ContinuousMap.congr_fun (hQ.lift_comp H.toContinuousMap hrespect) (s, t)
  refine ⟨{
    toContinuousMap := K
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro z
    obtain ⟨t, rfl⟩ := hq z
    exact (hK 0 t).trans (H.apply_zero t)
  · intro z
    obtain ⟨t, rfl⟩ := hq z
    exact (hK 1 t).trans (H.apply_one t)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.addCircleGenerator, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/CircleNullhomotopy.lean:60-65, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | section | variable {C Y : Type*} [TopologicalSpace C] [T2Space C] [TopologicalSpace Y]
/-- Once around the additive unit circle. -/
def addCircleGenerator : Path (0 : AddCircle (1 : ℝ)) 0 where
  toFun t := ((t : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun := (AddCircle.continuous_mk' 1).comp continuous_subtype_val
  source' := by simp
  target' := by simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.addCircleGenerator_surjective, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/CircleNullhomotopy.lean:67-73, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | section | variable {C Y : Type*} [TopologicalSpace C] [T2Space C] [TopologicalSpace Y]
theorem addCircleGenerator_surjective : Function.Surjective addCircleGenerator := by
  intro z
  have hz : z ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc 0 (0 + 1) := by
    rw [AddCircle.coe_image_Icc_eq]
    trivial
  obtain ⟨t, ht, rfl⟩ := hz
  exact ⟨⟨t, by simpa using ht⟩, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.addCircleGenerator_fibres, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/CircleNullhomotopy.lean:75-97, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | section | variable {C Y : Type*} [TopologicalSpace C] [T2Space C] [TopologicalSpace Y]
theorem addCircleGenerator_fibres (s t : unitInterval)
    (h : addCircleGenerator s = addCircleGenerator t) :
    s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  have hinj : ∀ u v : unitInterval, u ≠ 1 → v ≠ 1 →
      addCircleGenerator u = addCircleGenerator v → u = v := by
    intro u v hu hv huv
    apply Subtype.ext
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) ?_ ?_).mp huv
    · exact ⟨u.property.1, by
        simpa using lt_of_le_of_ne u.property.2 (fun he => hu (Subtype.ext he))⟩
    · exact ⟨v.property.1, by
        simpa using lt_of_le_of_ne v.property.2 (fun he => hv (Subtype.ext he))⟩
  have h01 : addCircleGenerator 0 = addCircleGenerator 1 :=
    addCircleGenerator.source.trans addCircleGenerator.target.symm
  by_cases hs : s = 1
  · by_cases ht : t = 1
    · exact Or.inl (hs.trans ht.symm)
    · subst s
      exact Or.inr (Or.inr ⟨rfl, (hinj 0 t zero_ne_one ht (h01.trans h)).symm⟩)
  · by_cases ht : t = 1
    · subst t
      exact Or.inr (Or.inl ⟨hinj s 0 hs zero_ne_one (h.trans h01.symm), rfl⟩)
    · exact Or.inl (hinj s t hs ht h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.addCircle_nullhomotopic_of_generator, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/CircleNullhomotopy.lean:99-105, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | section | variable {C Y : Type*} [TopologicalSpace C] [T2Space C] [TopologicalSpace Y]
/-- A map from the additive circle is nullhomotopic if its generator maps to one. -/
theorem addCircle_nullhomotopic_of_generator (f : ContinuousMap (AddCircle (1 : ℝ)) Y)
    (h : FundamentalGroup.map f 0
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk addCircleGenerator)) = 1) :
    f.Homotopic (ContinuousMap.const _ (f 0)) :=
  nullhomotopic_of_parametrizing_loop addCircleGenerator addCircleGenerator_surjective
    addCircleGenerator_fibres f h

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfacePi1EndomorphismMap

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfacePi1EndomorphismMap
section

open Metric
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:27-33, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | open Metric | section | variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
def diskRadial :
    ContinuousMap (unitInterval × sphere (0 : E) 1) (closedBall (0 : E) 1) where
  toFun p := ⟨(p.1 : ℝ) • (p.2 : E), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg p.1.property.1,
      mem_sphere_zero_iff_norm.mp p.2.property, mul_one]
    exact p.1.property.2)⟩
  continuous_toFun := by fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial_norm, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:35-39, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | open Metric | section | variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
theorem diskRadial_norm (p : unitInterval × sphere (0 : E) 1) :
    ‖(diskRadial p : E)‖ = (p.1 : ℝ) := by
  change ‖(p.1 : ℝ) • (p.2 : E)‖ = (p.1 : ℝ)
  rw [norm_smul, Real.norm_of_nonneg p.1.property.1,
    mem_sphere_zero_iff_norm.mp p.2.property, mul_one]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial_zero, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:41-43, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | open Metric | section | variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
theorem diskRadial_zero (s : sphere (0 : E) 1) :
    diskRadial (0, s) = (⟨0, by simp⟩ : closedBall (0 : E) 1) :=
  Subtype.ext (zero_smul ℝ s.val)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial_one, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:45-48, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | open Metric | section | variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
theorem diskRadial_one (s : sphere (0 : E) 1) :
    diskRadial (1, s) =
      (⟨s, sphere_subset_closedBall s.property⟩ : closedBall (0 : E) 1) :=
  Subtype.ext (one_smul ℝ s.val)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial_surjective, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:50-58, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | open Metric | section | variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
theorem diskRadial_surjective (s₀ : sphere (0 : E) 1) :
    Function.Surjective (diskRadial (E := E)) := by
  intro z
  by_cases hz : z.val = 0
  · exact ⟨(0, s₀), (diskRadial_zero s₀).trans (Subtype.ext hz.symm)⟩
  · let t : unitInterval := ⟨‖z.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.property⟩
    let s : sphere (0 : E) 1 :=
      ⟨NormedSpace.normalize z.val, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩
    exact ⟨(t, s), Subtype.ext (NormedSpace.norm_smul_normalize z.val)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial_eq_iff, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:60-78, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | open Metric | section | variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
theorem diskRadial_eq_iff (p q : unitInterval × sphere (0 : E) 1) :
    diskRadial p = diskRadial q ↔ p = q ∨ p.1 = 0 ∧ q.1 = 0 := by
  constructor
  · intro h
    have ht : p.1 = q.1 := Subtype.ext ((diskRadial_norm p).symm.trans
      ((congrArg (fun z : closedBall (0 : E) 1 => ‖(z : E)‖) h).trans (diskRadial_norm q)))
    by_cases hp : p.1 = 0
    · exact Or.inr ⟨hp, ht.symm.trans hp⟩
    · apply Or.inl
      apply Prod.ext ht
      apply Subtype.ext
      have hn : (p.1 : ℝ) ≠ 0 := fun he => hp (Subtype.ext he)
      have hv : (p.1 : ℝ) • (p.2 : E) = (q.1 : ℝ) • (q.2 : E) := congrArg Subtype.val h
      rw [← ht] at hv
      exact (smul_right_inj hn).mp hv
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · change diskRadial (p.1, p.2) = diskRadial (q.1, q.2)
      rw [hp, hq, diskRadial_zero, diskRadial_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.diskRadial_isQuotientMap, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:80-82, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | open Metric | section | variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
theorem diskRadial_isQuotientMap [FiniteDimensional ℝ E]
    (s₀ : sphere (0 : E) 1) : Topology.IsQuotientMap (diskRadial (E := E)) :=
  .of_surjective_continuous (diskRadial_surjective s₀) diskRadial.continuous

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.exists_disk_extension_of_nullhomotopic, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/DiskExtension.lean:84-109, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Copyright (c) 2026 Boris Alexeev. All rights reserved.
--     Released under Apache 2.0 license as described in the file LICENSE.
--     The radial quotient construction below is adapted from the private
--     `Degree.DiskCone` declarations in `LeanPool.HopfProblem`, file
--     `LeanPool/HopfProblem/Recognition/Degree1.lean`. Those private declarations cannot
--     be imported as a public API. The extension criterion is stated for an arbitrary
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | open Metric | section | variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
/-- A nullhomotopy of the boundary gives an extension over the closed unit ball,
with the center sent to the constant endpoint of the homotopy. -/
theorem exists_disk_extension_of_nullhomotopic [FiniteDimensional ℝ E]
    (s₀ : sphere (0 : E) 1) (f : ContinuousMap (sphere (0 : E) 1) Y) (y : Y)
    (hf : (ContinuousMap.const _ y).Homotopic f) :
    ∃ F : ContinuousMap (closedBall (0 : E) 1) Y,
      (∀ s : sphere (0 : E) 1, F ⟨s, sphere_subset_closedBall s.property⟩ = f s) ∧
        F ⟨0, by simp⟩ = y := by
  obtain ⟨H⟩ := hf
  have hrespect : ∀ p q : unitInterval × sphere (0 : E) 1,
      diskRadial p = diskRadial q → H p = H q := by
    intro p q hpq
    rcases (diskRadial_eq_iff p q).mp hpq with rfl | ⟨hp, hq⟩
    · rfl
    · change H (p.1, p.2) = H (q.1, q.2)
      rw [hp, hq, H.apply_zero, H.apply_zero]
      rfl
  let F := (diskRadial_isQuotientMap s₀).lift H.toContinuousMap hrespect
  have hF (t : unitInterval) (s : sphere (0 : E) 1) : F (diskRadial (t, s)) = H (t, s) :=
    ContinuousMap.congr_fun ((diskRadial_isQuotientMap s₀).lift_comp H.toContinuousMap hrespect) (t, s)
  refine ⟨F, ?_, ?_⟩
  · intro s
    rw [← diskRadial_one s, hF]
    exact H.apply_one s
  · rw [← diskRadial_zero s₀, hF]
    exact H.apply_zero s₀

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfacePi1EndomorphismMap
