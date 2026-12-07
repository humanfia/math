import Mathlib

-- From o015/x0035, SerrePages.lean at 54dbe85.
open scoped Simplicial
open CategoryTheory CategoryTheory.Limits SSet

namespace Submission.Obl.Serre__finiteStrictFiberHomologyStep

noncomputable section

private theorem finite_exact_middle (S : ShortComplex (ModuleCat ℤ)) (h : S.Exact)
    [Finite S.X₁] [Finite S.X₃] : Finite S.X₂ := by
  let := Fintype.ofFinite S.X₁
  let := Fintype.ofFinite S.X₃
  let := AddGroup.fintypeOfKerLeRange S.f.hom.toAddMonoidHom S.g.hom.toAddMonoidHom
    ((ShortComplex.moduleCat_exact_iff_ker_sub_range S).mp h)
  exact Finite.of_fintype _

private abbrev coefficientChains (K : SSet.{0}) : ModuleCat.{0} ℤ ⥤ ChainComplex (ModuleCat ℤ) ℕ :=
  SSet.chainComplexFunctor (ModuleCat ℤ) ⋙ (evaluation _ _).obj K

private abbrev coefficientHomology (K : SSet.{0}) (n : ℕ) : ModuleCat.{0} ℤ ⥤ ModuleCat ℤ :=
  coefficientChains K ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- Simplicial homology with the indicated abelian coefficient group. -/
abbrev moduleHomology (K : SSet.{0}) (M : ModuleCat.{0} ℤ) (n : ℕ) : ModuleCat ℤ := K.homology M n

private theorem finite_homology_free_coeff (K : SSet.{0}) (n : ℕ) (M : ModuleCat.{0} ℤ)
    [Module.Finite ℤ M] [Module.Free ℤ M] [Finite (moduleHomology K (ModuleCat.of ℤ ℤ) n)] :
    Finite (moduleHomology K M n) := by
  classical
  let G := coefficientHomology K n
  let I := Module.Free.ChooseBasisIndex ℤ M
  let f := fun _ : I ↦ ModuleCat.of ℤ ℤ
  let e : M ≅ ⨁ f := (Module.Free.chooseBasis ℤ M).equivFun.toModuleIso ≪≫
    (ModuleCat.biproductIsoPi f).symm
  let e' := G.mapIso e ≪≫ G.mapBiproduct f ≪≫ ModuleCat.biproductIsoPi (G.obj ∘ f)
  exact Finite.of_injective (β := I → moduleHomology K (ModuleCat.of ℤ ℤ) n) e'.hom ((ModuleCat.mono_iff_injective e'.hom).mp inferInstance)

private theorem coeff_chain_map {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) (K : SSet.{0}) {n : ℕ} (s : K _⦋n⦌) :
    Sigma.ι (fun _ : K _⦋n⦌ ↦ M) s ≫ (((SSet.chainComplexFunctor _).map f).app K).f n =
      f ≫ Sigma.ι (fun _ : K _⦋n⦌ ↦ N) s := by
  change Sigma.ι _ s ≫ Limits.Sigma.map (fun _ : K _⦋n⦌ ↦ f) = _
  simp

private theorem coefficient_shortExact (K : SSet.{0}) {T : ShortComplex (ModuleCat.{0} ℤ)}
    (hT : T.ShortExact) : (T.map (coefficientChains K)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  let D := Discrete (K _⦋n⦌)
  let P : ModuleCat.{0} ℤ ⥤ ModuleCat ℤ := Functor.const D ⋙ colim
  have h := hT.map_of_exact P
  let e (M : ModuleCat ℤ) : P.obj M ≅ (K.chainComplex M).X n :=
    HasColimit.isoOfNatIso (Discrete.natIso (fun _ ↦ Iso.refl _))
  apply ShortComplex.shortExact_of_iso _ h
  refine ShortComplex.isoMk (e _) (e _) (e _) ?_ ?_
  all_goals
    apply colimit.hom_ext
    rintro ⟨s⟩
    simp -congrConsts [e, P, D]
    apply coeff_chain_map

/-- A free presentation over the integers reduces finite generation of the
coefficient module to the two adjacent integral homology groups. -/
theorem finite_homology_coefficients (K : SSet.{0}) (M : ModuleCat.{0} ℤ) [Module.Finite ℤ M]
    (n : ℕ) [Finite (moduleHomology K (ModuleCat.of ℤ ℤ) n)] [Finite (moduleHomology K (ModuleCat.of ℤ ℤ) (n+1))] :
    Finite (moduleHomology K M (n+1)) := by
  obtain ⟨d, f, hf⟩ := Module.Finite.exists_fin' ℤ M
  let T := f.shortComplexKer
  have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer hf
  let W := T.map (coefficientChains K)
  have hW : W.ShortExact := coefficient_shortExact K hT
  have : Finite (W.X₂.homology (n+1)) := finite_homology_free_coeff K (n+1) (ModuleCat.of ℤ (Fin d → ℤ))
  have : Finite (W.X₁.homology n) := finite_homology_free_coeff K n (ModuleCat.of ℤ f.ker)
  exact finite_exact_middle _ (hW.homology_exact₃ (n+1) n rfl)

end
end Submission.Obl.Serre__finiteStrictFiberHomologyStep
