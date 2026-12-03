import Submission.Lib.HS304SheafCharacters.ModuleSheafExactSections
import Submission.Lib.HS304SheafCharacters.GodementFlasque
import Submission.Lib.HS304CoefficientSheaf.CompactCoefficientExtension

/-!
Local lifting of cocycles detects exactness of module sheaves. For a
closed map with compact fibers, lifting on neighborhoods of compact
subsets gives local lifting after the actual sheaf direct image.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_bounded

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

variable {K : Type} [Field K] {X Y : TopCat.{0}}

/-- Retracts of flasque module sheaves are flasque. -/
theorem moduleSheaf_isFlasque_of_retract
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} (r : Retract F G)
    [TopCat.Sheaf.IsFlasque G] : TopCat.Sheaf.IsFlasque F where
  epi {U V} i := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro s
    obtain ⟨g, hg⟩ := (ModuleCat.epi_iff_surjective (G.obj.map i)).mp
      inferInstance (r.i.hom.app V s)
    refine ⟨r.r.hom.app U g, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← r.r.hom.naturality,
      ConcreteCategory.comp_apply, hg]
    exact congrArg (fun f : F ⟶ F ↦ f.hom.app V s) r.retract

/-- An injective module sheaf is a retract of its actual flasque Godement
target, so every restriction map is an epimorphism. -/
theorem injective_moduleSheaf_isFlasque (F : TopCat.Sheaf (ModuleCat.{0} K) X)
    [Injective F] : TopCat.Sheaf.IsFlasque F := by
  have : Mono (godementUnit F) := godementUnit_mono F
  have : TopCat.Sheaf.IsFlasque (godementSheaf F) := godementSheaf_isFlasque F
  exact moduleSheaf_isFlasque_of_retract
    { i := godementUnit F
      r := Injective.factorThru (𝟙 F) (godementUnit F)
      retract := Injective.comp_factorThru (𝟙 F) (godementUnit F) }

/-- Exactness of module sheaves is equivalent to local lifting of middle
sections killed by the second map. -/
theorem moduleSheaf_exact_iff_local_lifting
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)) :
    S.Exact ↔ ∀ (U : Opens X) (s : S.X₂.obj.obj (op U)),
      S.g.hom.app (op U) s = 0 → ∀ x ∈ U,
      ∃ (V : Opens X) (hVU : V ≤ U), x ∈ V ∧
        ∃ t : S.X₁.obj.obj (op V),
          S.f.hom.app (op V) t = S.X₂.obj.map (homOfLE hVU).op s := by
  constructor
  · intro hS U s hs x hx
    let T := ShortComplex.mk S.iCycles S.g S.iCycles_g
    have hT : T.Exact := ShortComplex.exact_of_f_is_kernel T S.cyclesIsKernel
    obtain ⟨u, hu⟩ := moduleSheaf_sections_exact_of_left_exact hT inferInstance U s hs
    change S.iCycles.hom.app (op U) u = s at hu
    have : Epi S.toCycles := hS.epi_toCycles
    have hloc := (TopCat.Presheaf.isLocallySurjective_iff S.toCycles.hom).mp
      ((TopCat.Sheaf.isLocallySurjective_iff_epi _).mpr inferInstance)
    obtain ⟨V, hVU, ⟨t, ht⟩, hxV⟩ := hloc U u x hx
    refine ⟨V, hVU, hxV, t, ?_⟩
    rw [← S.toCycles_i]
    change S.iCycles.hom.app (op V) (S.toCycles.hom.app (op V) t) = _
    rw [ht]
    change S.iCycles.hom.app (op V) (S.cycles.obj.map (homOfLE hVU).op u) = _
    rw [← ConcreteCategory.comp_apply, S.iCycles.hom.naturality,
      ConcreteCategory.comp_apply, hu]
  · intro hS
    apply S.exact_iff_epi_toCycles.mpr
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
    apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro U u x hx
    let s := S.iCycles.hom.app (op U) u
    have hs : S.g.hom.app (op U) s = 0 := by
      change (S.iCycles ≫ S.g).hom.app (op U) u = 0
      rw [S.iCycles_g]
      rfl
    obtain ⟨V, hVU, hxV, t, ht⟩ := hS U s hs x hx
    refine ⟨V, hVU, ⟨t, ?_⟩, hxV⟩
    have : Mono S.iCycles.hom :=
      inferInstanceAs (Mono ((TopCat.Sheaf.forget (ModuleCat.{0} K) X).map S.iCycles))
    apply (ModuleCat.mono_iff_injective (S.iCycles.hom.app (op V))).mp
      inferInstance
    change (S.toCycles ≫ S.iCycles).hom.app (op V) t = _
    rw [S.toCycles_i]
    rw [ht]
    change S.X₂.obj.map (homOfLE hVU).op s =
      S.iCycles.hom.app (op V) (S.cycles.obj.map (homOfLE hVU).op u)
    simpa only [s, ConcreteCategory.comp_apply] using
      (congrArg (fun f ↦ f u) (S.iCycles.hom.naturality (homOfLE hVU).op)).symm

/-- Exactness at one degree gives the concrete local primitive statement
for a cochain complex of module sheaves. -/
theorem cochain_local_lifting_of_exactAt
    (I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} K) X) ℤ)
    (p q : ℤ) (hpq : p + 1 = q) (hI : I.ExactAt q)
    (U : Opens X) (s : (I.X q).obj.obj (op U))
    (hs : (I.d q (q + 1)).hom.app (op U) s = 0) (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (hVU : V ≤ U), x ∈ V ∧
      ∃ t : (I.X p).obj.obj (op V),
        (I.d p q).hom.app (op V) t = (I.X q).obj.map (homOfLE hVU).op s := by
  have hS : (I.sc' p q (q + 1)).Exact :=
    (HomologicalComplex.exactAt_iff' I p q (q + 1)
      (by simp only [CochainComplex.prev]; omega) (by simp)).mp hI
  exact (moduleSheaf_exact_iff_local_lifting (I.sc' p q (q + 1))).mp hS U s hs x hx

/-- A closed map with compact fibers preserves exactness in a given degree
when cycles in that degree lift near every compact subset of the source. -/
theorem closed_pushforward_exact_of_compact_lifting
    (f : X ⟶ Y) (hf : IsClosedMap f)
    (hcompact : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X))
    (hS : ∀ (U : Opens X) (s : S.X₂.obj.obj (op U)),
      S.g.hom.app (op U) s = 0 → ∀ (C : Set X), IsCompact C → C ⊆ U →
      ∃ (V : Opens X) (hVU : V ≤ U), C ⊆ V ∧
        ∃ t : S.X₁.obj.obj (op V),
          S.f.hom.app (op V) t = S.X₂.obj.map (homOfLE hVU).op s) :
    (S.map (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f)).Exact := by
  apply (moduleSheaf_exact_iff_local_lifting _).mpr
  intro U s hs y hy
  let UX : Opens X := (Opens.map f).obj U
  have hCU : f ⁻¹' {y} ⊆ UX := by
    intro x hx
    change f x ∈ U
    rw [hx]
    exact hy
  obtain ⟨O, hOU, hCO, t, ht⟩ := hS UX s hs _ (hcompact y) hCU
  obtain ⟨V, hV, hyV, hVO⟩ :=
    Submission.Lib.HS304CoefficientSheaf.closedMap_exists_open_preimage_subset
      f.hom hf y O O.isOpen hCO
  let V' : Opens Y := ⟨V ∩ (U : Set Y), hV.inter U.isOpen⟩
  have hVU : V' ≤ U := fun z hz ↦ hz.2
  let VX : Opens X := (Opens.map f).obj V'
  have hXO : VX ≤ O := fun x hx ↦ hVO hx.1
  refine ⟨V', hVU, ⟨hyV, hy⟩, S.X₁.obj.map (homOfLE hXO).op t, ?_⟩
  change S.f.hom.app (op VX) (S.X₁.obj.map (homOfLE hXO).op t) =
    S.X₂.obj.map ((Opens.map f).map (homOfLE hVU)).op s
  rw [← ConcreteCategory.comp_apply, S.f.hom.naturality,
    ConcreteCategory.comp_apply, ht]
  rw [← ConcreteCategory.comp_apply, ← S.X₂.obj.map_comp]
  rfl

end

end Submission.Obl.hs304_compact_source_bounded
