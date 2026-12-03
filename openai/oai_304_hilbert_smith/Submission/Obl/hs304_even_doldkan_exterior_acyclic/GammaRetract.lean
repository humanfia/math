import Submission.Obl.hs304_even_doldkan_exterior_acyclic.ExteriorAcyclic

set_option linter.unusedVariables false

/-!
# The Dold–Kan retract trick

If a simplicial rational vector space `T` has nonzero `n`-th homology, then the
Dold–Kan model `Γ (ℚ[n])` of the single complex is a retract of `T`: a non-boundary
`n`-cycle `z` and a functional `φ` killing boundaries with `φ z = 1` give chain maps
`ℚ[n] ⟶ N T ⟶ ℚ[n]` composing to the identity, and `Γ ⊣ N` is an equivalence.
Applying any functor degreewise, `F ∘ Γ (ℚ[n])` is a retract of `F ∘ T`.

With `T = Tsusp a` and `F = ⋀^p` this proves that the exterior powers `⋀^p Γ(ℚ[a])`
(`a` even, `p ≥ 2`) have vanishing normalized Moore homology.
-/

namespace Submission.Obl.hs304_even_doldkan_exterior_acyclic

open CategoryTheory MonoidalCategory Limits Opposite ZeroObject

/-- `H (𝟙_) 0 ≅ ℚ`. -/
noncomputable def HunitZeroIso : H (𝟙_ SMod) 0 ≅ ModuleCat.of ℚ ℚ :=
  (HomologicalComplex.homologyFunctor _ _ 0).mapIso
    (AlgebraicTopology.alternatingFaceMapComplexConst.app (ModuleCat.of ℚ ℚ)) ≪≫
  ChainComplex.alternatingConstHomologyZero _

lemma not_isZero_H_unit : ¬ IsZero (H (𝟙_ SMod) 0) := fun h => by
  have h' := ModuleCat.subsingleton_of_isZero (h.of_iso HunitZeroIso.symm)
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)

lemma not_isZero_H_Tsusp (a : ℕ) : ¬ IsZero (H (Tsusp a) a) := by
  intro h
  apply not_isZero_H_unit
  have h' : IsZero (H (𝟙_ SMod ⊗ Tsusp a) (0 + a)) := by
    rw [zero_add]; exact h.of_iso (Hiso (λ_ (Tsusp a)) a)
  exact h'.of_iso (shiftIso (𝟙_ SMod) a 0).symm

/-- Normalized Moore homology agrees with the homology of the alternating face map complex. -/
noncomputable def NHomologyIso (X : SMod) (q : ℕ) :
    ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{0} ℚ)).obj X).homology q ≅ H X q :=
  (AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (Y := X)).toHomologyIso q

/-- A functional killing a subspace and equal to `1` on a vector outside it. -/
lemma exists_functional {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] (d : W →ₗ[ℚ] V) (z : V) (hz : z ∉ LinearMap.range d) :
    ∃ φ : V →ₗ[ℚ] ℚ, φ z = 1 ∧ ∀ y, φ (d y) = 0 := by
  obtain ⟨f, hfz, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  let f' : V →ₗ[ℚ] ℚ := f
  have hfz' : f' z ≠ 0 := hfz
  refine ⟨(f' z)⁻¹ • f', ?_, fun y => ?_⟩
  · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hfz']
  · have : f' (d y) = 0 := by
      have hm : f' (d y) ∈ Submodule.map f' (LinearMap.range d) :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self _ y)
      have hf' : Submodule.map f' (LinearMap.range d) = ⊥ := hf
      rw [hf'] at hm
      simpa using hm
    rw [LinearMap.smul_apply, this, smul_zero]

/-- A cycle and a functional exhibiting nonzero homology of a complex of rational vector
spaces. -/
lemma exists_cycle_functional (L : ChainComplex (ModuleCat.{0} ℚ) ℕ) (a : ℕ)
    (h : ¬ IsZero (L.homology a)) :
    ∃ (z : L.X a) (φ : L.X a →ₗ[ℚ] ℚ), (∀ k, (L.d a k).hom z = 0) ∧ φ z = 1 ∧
      ∀ y, φ ((L.d (a + 1) a).hom y) = 0 := by
  have hnext : (ComplexShape.down ℕ).next a = a - 1 := by
    cases a <;> simp
  have hne : ¬ (L.sc' (a + 1) a (a - 1)).Exact := by
    rw [← HomologicalComplex.exactAt_iff' L (a + 1) a (a - 1) (by simp) hnext,
      HomologicalComplex.exactAt_iff_isZero_homology]
    exact h
  rw [ShortComplex.moduleCat_exact_iff] at hne
  push_neg at hne
  obtain ⟨z, hz, hnot⟩ := hne
  have hz' : ∀ k, (L.d a k).hom z = 0 := by
    intro k
    by_cases hk : (ComplexShape.down ℕ).Rel a k
    · have : k = a - 1 := by rw [← hnext, (ComplexShape.down ℕ).next_eq' hk]
      subst this
      exact hz
    · rw [L.shape _ _ hk]; rfl
  have hmem : z ∉ LinearMap.range (L.d (a + 1) a).hom := by
    rintro ⟨y, hy⟩
    exact hnot y hy
  obtain ⟨φ, hφz, hφ⟩ := exists_functional (L.d (a + 1) a).hom z hmem
  exact ⟨z, φ, hz', hφz, hφ⟩

/-- A complex of rational vector spaces with nonzero `n`-th homology retracts onto `ℚ[n]`. -/
lemma exists_single_retract (L : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ)
    (h : ¬ IsZero (L.homology n)) :
    ∃ (φc : (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).obj
        (ModuleCat.of ℚ ℚ) ⟶ L)
      (ψc : L ⟶ (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).obj
        (ModuleCat.of ℚ ℚ)), φc ≫ ψc = 𝟙 _ := by
  obtain ⟨z, φ, hz, hφz, hφ⟩ := exists_cycle_functional L n h
  refine ⟨HomologicalComplex.mkHomFromSingle (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ z))
      (fun k _ => by
        ext
        change (L.d n k).hom ((LinearMap.toSpanSingleton ℚ _ z) 1) = 0
        rw [LinearMap.toSpanSingleton_apply, one_smul]
        exact hz k),
    HomologicalComplex.mkHomToSingle (ModuleCat.ofHom φ)
      (fun i hi => by
        have hi' : i = n + 1 := by simpa using hi.symm
        subst hi'
        ext y
        exact hφ y), ?_⟩
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f,
    HomologicalComplex.mkHomToSingle_f, HomologicalComplex.id_f]
  have : ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ z) ≫ ModuleCat.ofHom φ =
      𝟙 (ModuleCat.of ℚ ℚ) := by
    ext
    change φ ((LinearMap.toSpanSingleton ℚ _ z) 1) = 1
    rw [LinearMap.toSpanSingleton_apply, one_smul, hφz]
  rw [Category.assoc, reassoc_of% this, Iso.hom_inv_id]

/-- The retract: for a simplicial rational vector space `T` with nonzero `n`-th
homology, `Γ(ℚ[n])` is a retract of `T`. -/
lemma exists_gamma_retract (T : SMod) (n : ℕ) (h : ¬ IsZero (H T n)) :
    ∃ (f : CategoryTheory.Abelian.DoldKan.Γ.obj
        ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).obj
          (ModuleCat.of ℚ ℚ)) ⟶ T)
      (g : T ⟶ CategoryTheory.Abelian.DoldKan.Γ.obj
        ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).obj
          (ModuleCat.of ℚ ℚ))), f ≫ g = 𝟙 _ := by
  have hL : ¬ IsZero (((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{0} ℚ)).obj T).homology
      n) := fun h' => h (h'.of_iso (NHomologyIso T n).symm)
  obtain ⟨φc, ψc, hcomp⟩ := exists_single_retract _ n hL
  let ε : CategoryTheory.Abelian.DoldKan.Γ.obj
      ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{0} ℚ)).obj T) ≅ T :=
    ((CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{0} ℚ)).unitIso.app T).symm
  refine ⟨CategoryTheory.Abelian.DoldKan.Γ.map φc ≫ ε.hom,
    ε.inv ≫ CategoryTheory.Abelian.DoldKan.Γ.map ψc, ?_⟩
  rw [Category.assoc, ε.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, hcomp,
    CategoryTheory.Functor.map_id]

/-- Exterior powers `⋀^p` of the Dold–Kan model of `ℚ[2j+2]` have vanishing normalized
Moore homology for `p ≥ 2`. -/
theorem exteriorPower_gamma_even_acyclic (j p q : ℕ) (hp : 2 ≤ p) :
    Subsingleton (((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{0} ℚ)).obj
      (CategoryTheory.Abelian.DoldKan.Γ.obj
        ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (2 * j + 2)).obj
          (ModuleCat.of ℚ ℚ)) ⋙ ModuleCat.exteriorPower.functor ℚ p)).homology q) := by
  obtain ⟨f, g, hfg⟩ := exists_gamma_retract (Tsusp (2 * j + 2)) (2 * j + 2)
    (not_isZero_H_Tsusp _)
  have hT := acyclic_extS_Tsusp (2 * j + 2) ⟨j + 1, by ring⟩ p hp
  have hA : Acyclic (extS (CategoryTheory.Abelian.DoldKan.Γ.obj
      ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (2 * j + 2)).obj
        (ModuleCat.of ℚ ℚ))) p) := by
    refine acyclic_of_retract_nsmul (Functor.whiskerRight f _) (Functor.whiskerRight g _) 1
      one_ne_zero ?_ hT
    rw [← Functor.whiskerRight_comp, hfg, Functor.whiskerRight_id', one_smul]
  exact ModuleCat.subsingleton_of_isZero ((hA q).of_iso (NHomologyIso _ q))

end Submission.Obl.hs304_even_doldkan_exterior_acyclic
