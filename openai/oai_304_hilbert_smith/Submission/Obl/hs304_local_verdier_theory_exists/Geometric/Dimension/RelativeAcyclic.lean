-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/RelativeAcyclic.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.H0Line
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ClosedSubsetSurjection

/-! Acyclic relative pairs, with their actual kernel sheaf and derived cohomology. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

noncomputable section

variable {X : TopCat.{0}} [CompactSpace X] [T2Space X]

omit [CompactSpace X] [T2Space X] in
/-- The long exact sequence of a relative pair is zero in every degree
when its two spaces are acyclic and restriction is an isomorphism in degree zero. -/
theorem H_acyclic_of_shortExact {S : ShortComplex (RealSheaf X)} (hS : S.ShortExact)
    (h₀ : Function.Bijective ((H 0 X).map S.g))
    (h₂ : ∀ q : ℤ, 0 < q → IsZero ((H q X).obj S.X₂))
    (h₃ : ∀ q : ℤ, 0 < q → IsZero ((H q X).obj S.X₃)) (q : ℤ) :
    IsZero ((H q X).obj S.X₁) := by
  by_cases hneg : q < 0
  · exact isZero_H_neg q hneg _
  rw [ModuleCat.isZero_iff_subsingleton]
  apply _root_.subsingleton_of_forall_eq 0
  intro v
  by_cases hq₀ : q = 0
  · subst hq₀
    apply H0_injective hS
    rw [map_zero]
    apply h₀.1
    rw [map_zero]
    exact H_comp_zero 0 v
  have hpos : 0 < q := by omega
  by_cases hq₁ : q = 1
  · subst hq₁
    obtain ⟨x, rfl⟩ := H_exact₁ hS 0 1 (by norm_num) v
      ((ModuleCat.isZero_iff_subsingleton.mp (h₂ 1 (by norm_num))).elim _ _)
    obtain ⟨y, rfl⟩ := h₀.2 x
    exact H_comp_δ hS 0 1 (by norm_num) y
  · obtain ⟨x, rfl⟩ := H_exact₁ hS (q - 1) q (by ring) v
      ((ModuleCat.isZero_iff_subsingleton.mp (h₂ q hpos)).elim _ _)
    have hx : x = 0 :=
      (ModuleCat.isZero_iff_subsingleton.mp (h₃ (q - 1) (by omega))).elim _ _
    rw [hx, map_zero]

omit [CompactSpace X] [T2Space X] in
/-- The actual connecting map is an isomorphism when the adjacent
cohomology groups of the middle term vanish. -/
theorem Hδ_bijective_of_middle_isZero {S : ShortComplex (RealSheaf X)} (hS : S.ShortExact)
    (q q' : ℤ) (h : q + 1 = q')
    (hz : IsZero ((H q X).obj S.X₂)) (hz' : IsZero ((H q' X).obj S.X₂)) :
    Function.Bijective (Hδ hS q q' h) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := H_exact₃ hS q q' h x hx
    have hy : y = 0 := (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _
    rw [hy, map_zero]
  · intro y
    exact H_exact₁ hS q q' h y ((ModuleCat.isZero_iff_subsingleton.mp hz').elim _ _)

omit [CompactSpace X] [T2Space X] in
/-- The relative constant sheaf is the actual kernel of restriction to
the closed subset. Its short exact sequence reuses the accepted closed restriction theorem. -/
theorem relative_shortExact {C B : Set X} (hBC : B ⊆ C) (hB : IsClosed B) :
    (ShortComplex.kernelSequence (res hBC)).ShortExact := by
  letI : Epi (res hBC) := by
    change Epi
      (Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientRestriction
        ℝ X C B hBC)
    exact Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientRestriction_epi
      ℝ X C B hBC hB
  exact {
    exact := ShortComplex.kernelSequence_exact _
    mono_f := by change Mono (kernel.ι (res hBC)); infer_instance
    epi_g := by change Epi (res hBC); infer_instance }

/-- Relative constant cohomology of a nonempty inclusion of acyclic
preconnected subspaces vanishes in all integer degrees. -/
theorem relative_cohomology_isZero {C B : Set X} (hBC : B ⊆ C) (hB : IsClosed B)
    (hcC : _root_.IsPreconnected C) (hcB : _root_.IsPreconnected B) (b : B)
    (hCacy : ∀ q : ℤ, 0 < q → IsZero ((H q X).obj (L C)))
    (hBacy : ∀ q : ℤ, 0 < q → IsZero ((H q X).obj (L B))) (q : ℤ) :
    IsZero ((H q X).obj (kernel (res hBC))) :=
  H_acyclic_of_shortExact (relative_shortExact hBC hB)
    (H0_res_bijective_preconnected hBC hcC hcB b) hCacy hBacy q

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
