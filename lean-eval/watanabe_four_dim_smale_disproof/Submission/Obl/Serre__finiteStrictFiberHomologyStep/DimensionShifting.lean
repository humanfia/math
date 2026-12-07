import Submission.Lib.SimplicialSections

open CategoryTheory Limits Opposite AlgebraicTopology
open Submission.Lib.SimplicialSections
open scoped Simplicial

namespace Submission.Obl.Serre__finiteStrictFiberHomologyStep

noncomputable section

private theorem finiteMiddle (S : ShortComplex ModZ) (hS : S.Exact)
    (h₁ : Finite S.X₁) (h₃ : Finite S.X₃) : Finite S.X₂ := by
  apply S.g.hom.toAddMonoidHom.finite_iff_finite_ker_range.mpr
  refine ⟨?_, inferInstance⟩
  let f : S.X₁ → S.g.hom.toAddMonoidHom.ker := fun x ↦
    ⟨S.f x, congr($(S.zero) x)⟩
  apply Finite.of_surjective f
  intro x
  obtain ⟨z,hz⟩ := S.moduleCat_exact_iff.mp hS x x.prop
  exact ⟨z, Subtype.ext hz⟩

private abbrev Alt := alternatingFaceMapComplex ModZ

private theorem alt_shortExact {S : ShortComplex (SimplicialObject ModZ)} (hS : S.ShortExact) :
    (S.map Alt).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact hS.map ((evaluation _ ModZ).obj (op ⦋i⦌))

private theorem finiteFirst {S : ShortComplex (SimplicialObject ModZ)} (hS : S.ShortExact)
    (i : ℕ) (h₃ : Finite (horizontalHomology S.X₃ (i+1)))
    (h₂ : Finite (horizontalHomology S.X₂ i)) : Finite (horizontalHomology S.X₁ i) :=
  finiteMiddle _ ((alt_shortExact hS).homology_exact₁ (i+1) i rfl) h₃ h₂

variable (P : ChainComplex (SimplicialObject ModZ) ℕ)

private abbrev bdMap (q : ℕ) := P.toCycles (q+1) q
private abbrev bd (q : ℕ) := image (bdMap P q)

private def cyclesSequence (q : ℕ) : ShortComplex (SimplicialObject ModZ) :=
  ShortComplex.mk (P.iCycles (q+1)) (factorThruImage (bdMap P q)) (by
    rw [← cancel_mono (image.ι (bdMap P q) ≫ P.iCycles q)]
    simp [bdMap])

private def boundariesSequence (q : ℕ) : ShortComplex (SimplicialObject ModZ) :=
  ShortComplex.mk (image.ι (bdMap P q)) (P.homologyπ q) (by
    rw [← cancel_epi (factorThruImage (bdMap P q))]
    simp [bdMap])

set_option backward.isDefEq.respectTransparency false in
private theorem cyclesShortExact (q : ℕ) : (cyclesSequence P q).ShortExact := by
  let S := ShortComplex.mk (P.iCycles (q+1)) (P.d (q+1) q) (P.iCycles_d ..)
  let f : cyclesSequence P q ⟶ S := {
    τ₁ := 𝟙 _
    τ₂ := 𝟙 _
    τ₃ := image.ι (bdMap P q) ≫ P.iCycles q
    comm₂₃ := by simp [S, cyclesSequence, bdMap] }
  have : Epi f.τ₁ := by dsimp [f, S, cyclesSequence, boundariesSequence]; infer_instance
  have : IsIso f.τ₂ := by dsimp [f, S, cyclesSequence, boundariesSequence]; infer_instance
  have : Mono f.τ₃ := by dsimp [f, S, cyclesSequence, boundariesSequence]; infer_instance
  have : Mono (cyclesSequence P q).f := by dsimp [cyclesSequence]; infer_instance
  have : Epi (cyclesSequence P q).g := by dsimp [cyclesSequence]; infer_instance
  exact ⟨(ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mpr
    (S.exact_of_f_is_kernel (P.cyclesIsKernel _ _ (by simp)))⟩

set_option backward.isDefEq.respectTransparency false in
private theorem boundariesShortExact (q : ℕ) : (boundariesSequence P q).ShortExact := by
  let S := ShortComplex.mk (bdMap P q) (P.homologyπ q) (P.toCycles_comp_homologyπ ..)
  let f : S ⟶ boundariesSequence P q := {
    τ₁ := factorThruImage (bdMap P q)
    τ₂ := 𝟙 _
    τ₃ := 𝟙 _
    comm₁₂ := by simp [S, boundariesSequence] }
  have : Epi f.τ₁ := by dsimp [f, S, cyclesSequence, boundariesSequence]; infer_instance
  have : IsIso f.τ₂ := by dsimp [f, S, cyclesSequence, boundariesSequence]; infer_instance
  have : Mono f.τ₃ := by dsimp [f, S, cyclesSequence, boundariesSequence]; infer_instance
  have : Mono (boundariesSequence P q).f := by dsimp [boundariesSequence]; infer_instance
  have : Epi (boundariesSequence P q).g := by dsimp [boundariesSequence]; infer_instance
  exact ⟨(ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mp
    (S.exact_of_g_is_cokernel (P.homologyIsCokernel _ _ (by simp)))⟩

/-- Run dimension shifting up the vertical cycles, then pass to their quotient
at the left edge. -/
theorem finiteEdge (n : ℕ)
    (h₀ : Finite (horizontalHomology (P.X 0) n))
    (hP : ∀ q i : ℕ, IsZero (horizontalHomology (P.X (q+1)) i))
    (hH : ∀ q i : ℕ, q + i + 1 = n → Finite (horizontalHomology (P.homology q) (i+2))) :
    Finite (horizontalHomology (P.homology n) 0) := by
  have step : ∀ q i : ℕ, q+i = n → Finite (horizontalHomology (P.cycles q) i) := by
    intro q
    induction q with
    | zero =>
      intro i hi
      have hi' : i = n := by omega
      subst i
      let e := (P.iCyclesIso 0 0 (by simp) (P.shape _ _ (by simp)))
      let H := Alt ⋙ HomologicalComplex.homologyFunctor ModZ (.down ℕ) n
      have : Finite (H.obj (P.X 0)) := h₀
      let iso := H.mapIso e
      exact Finite.of_injective iso.hom ((ModuleCat.mono_iff_injective _).mp (by change Mono iso.hom; infer_instance))
    | succ q ih =>
      intro i hi
      have h := finiteFirst (boundariesShortExact P q) (i+1) (hH q i (by omega))
        (ih (i+1) (by omega))
      have := ModuleCat.subsingleton_of_isZero (hP q i)
      exact finiteFirst (cyclesShortExact P q) i h (inferInstanceAs (Finite (horizontalHomology (P.X (q+1)) i)))
  have := step n 0 (by omega)
  let f := Alt.map (P.homologyπ n)
  have : Epi (f.f 0) := by
    change Epi (((evaluation _ ModZ).obj (op ⦋0⦌)).map (P.homologyπ n))
    infer_instance
  have := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel f 0 (by simp)
  exact Finite.of_surjective (HomologicalComplex.homologyMap f 0)
    ((ModuleCat.epi_iff_surjective _).mp this)

end
end Submission.Obl.Serre__finiteStrictFiberHomologyStep
