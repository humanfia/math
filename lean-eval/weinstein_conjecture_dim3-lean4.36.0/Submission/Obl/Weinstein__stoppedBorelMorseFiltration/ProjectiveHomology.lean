-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, ProjectiveHomology.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, ProjectiveHomology.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveChart
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CellHomology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Nonzero classes in the even degrees of finite complex projective space -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell

open CellHomology Set Module Projectivization
open Submission.Lib.ModTwoCompactSupports Submission.Lib.ModTwoSingularChains
open scoped LinearAlgebra.Projectivization

/-- An invertible continuous complex change of coordinates induces a homeomorphism on rays. -/
def changeBasis {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : V ≃L[ℂ] W) : (ℙ ℂ V) ≃ₜ (ℙ ℂ W) where
  toFun := Projectivization.map e.toLinearEquiv.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearEquiv.toLinearMap e.symm.injective
  left_inv x := by
    induction x with | h x hx =>
      simp only [Projectivization.map_mk]
      exact (mk_eq_mk_iff' ..).mpr ⟨1,by simp⟩
  right_inv x := by
    induction x with | h x hx =>
      simp only [Projectivization.map_mk]
      exact (mk_eq_mk_iff' ..).mpr ⟨1,by simp⟩
  continuous_toFun := Projectivization.continuous_map e.injective e.continuous
  continuous_invFun := Projectivization.continuous_map e.symm.injective e.symm.continuous

abbrev CP (n : ℕ) := ℙ ℂ (Fin (n+1) → ℂ)

theorem relative_center (d k : ℕ) :
    RelativeVanishes ({center (Fin d → ℂ)} : Set (ℙ ℂ ((Fin d → ℂ) × ℂ))) k ↔ k+1 ≠ 2*d := by
  let V := Fin d → ℂ
  have hd : finrank ℝ (Fin (2*d) → ℝ) = finrank ℝ V := by
    rw [finrank_fin_fun,← finrank_mul_finrank ℝ ℂ V,Complex.finrank_real_complex,finrank_fin_fun]
  let e := (LinearEquiv.ofFinrankEq _ _ hd).toContinuousLinearEquiv
  let f : C(Fin (2*d) → ℝ,ℙ ℂ (V × ℂ)) := (affine V).comp ⟨e,e.continuous⟩
  have he : f 0 = center V := by change affine V (e 0) = affine V 0; rw [map_zero]
  rw [← he]
  exact relative_chart _ f ((affine_open V).comp e.toHomeomorph.isOpenEmbedding)
    (he ▸ center_closed V) k

private theorem puncture_exact (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] (k : ℕ) :
    Exact (puncture V) k ↔ Exact (ℙ ℂ V) k := by
  have eqn : (retractPlane V).comp (includePlane V) = ContinuousMap.id _ :=
    ContinuousMap.ext (retract_include V)
  exact ⟨exact_retract (includePlane V) (retractPlane V) (eqn ▸ ContinuousMap.Homotopy.refl _),
    exact_retract (retractPlane V) (includePlane V) (punctureHomotopy V)⟩

/-- Singular homology of complex projective n-space in positive degrees.
In every even degree through 2n there is an actual nonbounding mod-two cycle. -/
theorem exact_iff (n k : ℕ) : Exact (CP n) k ↔ (k+1)%2 = 1 ∨ 2*n < k+1 := by
  induction n generalizing k with
  | zero =>
    have hdim : finrank ℂ (Fin (0+1) → ℂ) = 1 := finrank_fin_fun _
    let : Subsingleton (CP 0) := ⟨fun x y => Projectivization.submodule_injective
      ((Submodule.eq_top_of_finrank_eq (x.finrank_submodule.trans hdim.symm)).trans
        (Submodule.eq_top_of_finrank_eq (y.finrank_submodule.trans hdim.symm)).symm)⟩
    refine iff_of_true (fun z hz => ?_) (Or.inr (by omega))
    exact Submission.Lib.ModTwoRectangleHomology.ReducedChains.fill_contractible k z hz
  | succ n ih =>
    let V := Fin (n+1) → ℂ
    have hd : finrank ℂ (Fin (n+1+1) → ℂ) = finrank ℂ (V × ℂ) := by
      rw [finrank_prod,finrank_self,finrank_fin_fun,finrank_fin_fun]
    rw [exact_homeomorph (changeBasis (LinearEquiv.ofFinrankEq _ _ hd).toContinuousLinearEquiv)]
    have hp (j : ℕ) : Exact (puncture V) j ↔ (j+1)%2 = 1 ∨ 2*n < j+1 :=
      (puncture_exact V _).trans (ih _)
    have hr (j : ℕ) : RelativeVanishes {center V} j ↔ j+1 ≠ 2*(n+1) := relative_center _ _
    by_cases ht : k+1 = 2*(n+1)
    · cases k with
      | zero => omega
      | succ k =>
        apply iff_of_false _ (by omega)
        intro hx
        exact (hr (k+1)).mp (relative_of_below hx ((hp k).mpr (by omega))) ht
    · constructor
      · intro hx
        by_contra hf
        have above : RelativeVanishes {center V} (k+1) := (hr _).mpr (by omega)
        have h := (hp k).mp (exact_complement_of_above hx above)
        omega
      · intro h
        exact exact_of_relative ((hp k).mpr (by omega)) ((hr k).mpr ht)

/-- Representatives can be used as ordinary chains in a relative minmax:
their boundary is zero and they have no filling in the projective space. -/
theorem even_cycle (n i : ℕ) (hi : i < n) :
    ∃ z : Chains (CP n) (2*i+2), bd (CP n) (2*i+1) z = 0 ∧
      z ∉ (bd (CP n) (2*i+2)).range := by
  have h : ¬ Exact (CP n) (2*i+1) := fun he => by have h' := (exact_iff n _).mp he; omega
  simpa [Exact,not_forall] using h

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell
