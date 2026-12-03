import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.hs304_sphere_homotopy_extension`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_sphere_homotopy_extension`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_sphere_homotopy_extension/`
belong to this obligation.
-/

theorem Submission.hs304_sphere_homotopy_extension : ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] (F : Set Y), IsClosed F → ∀ (d : ℕ) (f : C(Y, ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) (H : C(↥unitInterval × ↥F, ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))), (∀ y : ↥F, H (0, y) = f (y : Y)) → ∃ H' : C(↥unitInterval × Y, ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)), (∀ y : Y, H' (0, y) = f y) ∧ ∀ (t : ↥unitInterval) (y : ↥F), H' (t, (y : Y)) = H (t, y) := by
  classical
  intro Y _ _ _ F hF d f H h0
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let fE : C(Y, E) := ⟨fun y => (f y : E), by fun_prop⟩
  let HE : C(unitInterval × F, E) := ⟨fun p => (H p : E), by fun_prop⟩
  have hi : Topology.IsClosedEmbedding
      (Prod.map (id : unitInterval → unitInterval) (Subtype.val : F → Y)) :=
    Topology.IsClosedEmbedding.id.prodMap hF.isClosedEmbedding_subtypeVal
  obtain ⟨G, hG⟩ := HE.exists_extension' hi
  have hGval (t : unitInterval) (y : F) : G (t, (y : Y)) = HE (t, y) :=
    congrFun hG (t, y)
  -- Correct the extension so that it has the prescribed value at time zero.
  let P : C(unitInterval × Y, E) :=
    ⟨fun p => G p - G (0, p.2) + fE p.2, by fun_prop⟩
  have hP0 (y : Y) : P (0, y) = fE y := by simp [P]
  have hPF (t : unitInterval) (y : F) : P (t, (y : Y)) = HE (t, y) := by
    have hzero : HE (0, y) = fE (y : Y) := congrArg Subtype.val (h0 y)
    change G (t, (y : Y)) - G (0, (y : Y)) + fE (y : Y) = HE (t, y)
    rw [hGval, hGval, hzero, sub_add_cancel]
  have hf_norm (y : Y) : ‖fE y‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (f y).property
  have hH_norm (t : unitInterval) (y : F) : ‖HE (t, y)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (H (t, y)).property
  -- A point outside this closed projection has no zero anywhere above it.
  let B : Set Y := Prod.snd '' {p : unitInterval × Y | P p = 0}
  have hB : IsClosed B :=
    isClosedMap_snd_of_compactSpace _ (isClosed_eq P.continuous continuous_const)
  have hBF : Disjoint B F := by
    refine Set.disjoint_left.mpr ?_
    intro y hyB hyF
    rcases hyB with ⟨⟨t, z⟩, hz, rfl⟩
    have hn : ‖P (t, z)‖ = 1 := by
      rw [hPF t ⟨z, hyF⟩]
      exact hH_norm t ⟨z, hyF⟩
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨a, haB, haF, haI⟩ := exists_continuous_zero_one_of_isClosed hB hF hBF
  let cutoff : C(Y, unitInterval) := ⟨fun y => ⟨a y, haI y⟩, by fun_prop⟩
  have hcutB (y : Y) (hy : y ∈ B) : cutoff y = 0 := by
    apply Subtype.ext
    exact haB hy
  have hcutF (y : F) : cutoff (y : Y) = 1 := by
    apply Subtype.ext
    exact haF y.property
  let R : C(unitInterval × Y, E) :=
    ⟨fun p => P (p.1 * cutoff p.2, p.2), by fun_prop⟩
  have hRne (p : unitInterval × Y) : R p ≠ 0 := by
    intro hzero
    have hyB : p.2 ∈ B := ⟨(p.1 * cutoff p.2, p.2), hzero, rfl⟩
    have hR : R p = fE p.2 := by
      change P (p.1 * cutoff p.2, p.2) = fE p.2
      rw [hcutB p.2 hyB, mul_zero, hP0]
    have hn := hf_norm p.2
    rw [← hR, hzero, norm_zero] at hn
    exact zero_ne_one hn
  let H' : C(unitInterval × Y, Metric.sphere (0 : E) 1) :=
    ⟨fun p => ⟨‖R p‖⁻¹ • R p,
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (hRne p))⟩,
      ((R.continuous.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hRne p))).smul
        R.continuous).subtype_mk _⟩
  refine ⟨H', ?_, ?_⟩
  · intro y
    apply Subtype.ext
    have hR0 : R (0, y) = fE y := by simp [R, hP0]
    change ‖R (0, y)‖⁻¹ • R (0, y) = (f y : E)
    rw [hR0, hf_norm, inv_one, one_smul]
    rfl
  · intro t y
    apply Subtype.ext
    have hRF : R (t, (y : Y)) = HE (t, y) := by
      change P (t * cutoff (y : Y), (y : Y)) = HE (t, y)
      rw [hcutF, mul_one, hPF]
    change ‖R (t, (y : Y))‖⁻¹ • R (t, (y : Y)) = (H (t, y) : E)
    rw [hRF, hH_norm, inv_one, one_smul]
    rfl
