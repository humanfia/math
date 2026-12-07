import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.Nakayama
namespace Submission.Lib.CurvePicardDiagonal
open scoped TensorProduct Pointwise
open Algebra
noncomputable section
variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
theorem diagonal_ideal_generator [Nontrivial B] [IsStandardSmoothOfRelativeDimension 1 A B] :
    let I := KaehlerDifferential.ideal A B
    ∃ (g : I) (r : B ⊗[A] B), g.val ≠ 0 ∧ r - 1 ∈ I ∧ r • I ≤ Ideal.span {g.val} := by
  let I := KaehlerDifferential.ideal A B
  have : IsStandardSmooth A B := IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
  obtain ⟨w, hw, H⟩ := rank_eq_one_iff.mp
    (show Module.rank B Ω[B⁄A] = 1 by
      simpa using IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := A) (S := B) 1)
  obtain ⟨g, hg⟩ := KaehlerDifferential.fromIdeal_surjective A B w
  have hn : g.val ≠ 0 := by
    intro h
    have : g = 0 := Subtype.ext h
    exact hw (hg.symm.trans (this ▸ map_zero _))
  have hle : I ≤ Ideal.span {g.val} ⊔ I • I := by
    intro x hx
    let x' : I := ⟨x, hx⟩
    obtain ⟨b, hb⟩ := H (KaehlerDifferential.fromIdeal A B x')
    let a := algebraMap B (B ⊗[A] B) b
    have h : I.toCotangent (a • g) = I.toCotangent x' := by
      rw [map_smul]
      change (algebraMap B (B ⊗[A] B) b) • (KaehlerDifferential.fromIdeal A B g) = _
      rw [hg, IsScalarTower.algebraMap_smul]
      exact hb
    have hdiff : a * g.val - x ∈ I ^ 2 := I.toCotangent_eq.mp h
    have h1 : a * g.val ∈ Ideal.span {g.val} := Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have h2 : a * g.val - x ∈ I • I := by simpa only [pow_two, Ideal.smul_eq_mul] using hdiff
    exact Submodule.mem_sup.mpr ⟨_, h1, _, Submodule.neg_mem _ h2, by simp⟩
  obtain ⟨r, hr, hrg⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := I) (KaehlerDifferential.ideal_fg A B) le_rfl hle
  exact ⟨g, r, hn, hr, hrg⟩
theorem map_ideal_eq_span_of_unit_multiplier {R T : Type*} [CommRing R] [CommRing T]
    (I : Ideal R) {g r : R} (hg : g ∈ I) (hr : r • I ≤ Ideal.span {g}) (f : R →+* T)
    (hu : IsUnit (f r)) : I.map f = Ideal.span {f g} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have h : r * x ∈ Ideal.span {g} := hr (Submodule.smul_mem_pointwise_smul x r I hx)
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp h
    change f x ∈ Ideal.span {f g}
    rw [Ideal.mem_span_singleton]
    exact (hu.dvd_mul_left).mp (show f g ∣ f r * f x from
      ⟨f v, by simpa only [map_mul] using congrArg f hv⟩)
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem f hg)
end
end Submission.Lib.CurvePicardDiagonal
