import Mathlib

/-! # Integral homology of an augmented resolution of chain complexes -/

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.Resolution

open CategoryTheory Limits HomologicalComplex

noncomputable section

abbrev Ch := ChainComplex (ModuleCat.{0} ℤ) ℕ

/-- Exactness over the integers preserves finite generation in the middle. -/
theorem finiteModule_of_exact (S : ShortComplex (ModuleCat.{0} ℤ)) (h : S.Exact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₃] : Module.Finite ℤ S.X₂ := by
  refine ⟨(⊤ : Submodule ℤ S.X₂).fg_of_fg_map_of_fg_inf_ker S.g.hom ?_ ?_⟩
  · exact IsNoetherian.noetherian _
  · rw [top_inf_eq, ← h.moduleCat_range_eq_ker]
    exact Submodule.fg_range S.f.hom

theorem finite_homology_succ_of_shortExact (S : ShortComplex Ch) (h : S.ShortExact) (n : ℕ)
    [Module.Finite ℤ (S.X₂.homology (n+1))] [Module.Finite ℤ (S.X₁.homology n)] :
    Module.Finite ℤ (S.X₃.homology (n+1)) :=
  finiteModule_of_exact _ (h.homology_exact₃ (n+1) n rfl)

theorem finite_homology_zero_of_epi {C D : Ch} (q : C ⟶ D) [Epi q]
    [Module.Finite ℤ (C.homology 0)] : Module.Finite ℤ (D.homology 0) := by
  have : Epi (homologyMap q 0) := epi_homologyMap_of_epi_of_not_rel q 0 (by simp)
  exact Module.Finite.of_surjective (homologyMap q 0).hom ((ModuleCat.epi_iff_surjective _).mp this)

/-- A degreewise exact resolution by chain complexes with finitely generated homology
gives finitely generated homology in the augmented term. -/
theorem finite_homology_of_resolution (C : ℕ → Ch) (d : ∀ p, C (p+1) ⟶ C p)
    (hd : ∀ p, d (p+1) ≫ d p = 0)
    (hex : ∀ p n (x : (C (p+1)).X n), (d p).f n x = 0 → ∃ y, (d (p+1)).f n y = x)
    (hfin : ∀ p j, Module.Finite ℤ ((C p).homology j))
    (n p : ℕ) {D : Ch} (q : C p ⟶ D) (hq : Epi q)
    (dz : d p ≫ q = 0)
    (qex : ∀ i (x : (C p).X i), q.f i x = 0 → ∃ y, (d p).f i y = x) :
    Module.Finite ℤ (D.homology n) := by
  induction n generalizing p D with
  | zero => exact finite_homology_zero_of_epi q
  | succ n ih =>
    let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel (kernelIsKernel q)) (inferInstanceAs (Mono (kernel.ι q))) hq
    have eqx : (ShortComplex.mk (d p) q dz).Exact := by
      apply exact_of_degreewise_exact
      intro i
      exact (ShortComplex.moduleCat_exact_iff _).mpr (qex i)
    let g := kernel.lift q (d p) dz
    have hg : g ≫ kernel.ι q = d p := kernel.lift_ι _ _ _
    have gz : d (p+1) ≫ g = 0 := by rw [← cancel_mono (kernel.ι q), Category.assoc, hg, zero_comp, hd]
    have : Module.Finite ℤ ((kernel q).homology n) := by
      apply ih (p+1) g eqx.epi_kernelLift gz
      intro i x hx
      apply hex
      rw [← hg]
      change (kernel.ι q).f i (g.f i x) = 0
      rw [hx, map_zero]
    exact finite_homology_succ_of_shortExact S hS n

end
end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.Resolution
