import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Finite free resolutions over a Noetherian ring

Adapted from the unaccepted source in this LOT tree, obligation o061,
session x0210, commit 1fc1fd7d78b5a2d0cb84deae785b5884e297956d,
file `Submission/Lib/HS304GroupHomologyFinite/Resolution.lean`. The prepared library was not yet admitted when adapted.

Repeatedly take a finite free cover and then its kernel. Noetherianity
keeps each kernel finitely generated. The resulting augmented complex is
an actual Mathlib projective resolution, with a finite free module in
every degree.
-/

noncomputable section

namespace Submission.Obl.hs304_fg_abelian_group_homology_finite_coefficients.FiniteResolution

open CategoryTheory

universe u
variable (R : Type u) [CommRing R] [IsNoetherianRing R]

structure FiniteModule where
  obj : ModuleCat.{u} R
  finite : Module.Finite R obj

local instance (M : FiniteModule R) : Module.Finite R M.obj := M.finite

structure FreeCover (M : ModuleCat.{u} R) where
  rank : ℕ
  map : (Fin rank → R) →ₗ[R] M
  surjective : Function.Surjective map

noncomputable def freeCover (M : ModuleCat.{u} R) [Module.Finite R M] : FreeCover R M :=
  Classical.choice (by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
    exact ⟨⟨n, f, hf⟩⟩)

noncomputable def nextModule (M : FiniteModule R) : FiniteModule R where
  obj := ModuleCat.of R (LinearMap.ker (freeCover R M.obj).map)
  finite := inferInstance

noncomputable def stage (M : FiniteModule R) : ℕ → FiniteModule R
  | 0 => M
  | n + 1 => nextModule R (stage M n)

noncomputable abbrev term (M : FiniteModule R) (n : ℕ) :=
  ModuleCat.of R (Fin (freeCover R (stage R M n).obj).rank → R)

noncomputable abbrev quotientMap (M : FiniteModule R) (n : ℕ) :
    term R M n →ₗ[R] (stage R M n).obj :=
  (freeCover R (stage R M n).obj).map

noncomputable def differential (M : FiniteModule R) (n : ℕ) :
    term R M (n + 1) →ₗ[R] term R M n :=
  (LinearMap.ker (quotientMap R M n)).subtype.comp (quotientMap R M (n + 1))

theorem differential_squared (M : FiniteModule R) (n : ℕ) :
    (differential R M n).comp (differential R M (n + 1)) = 0 := by
  apply LinearMap.ext
  intro v
  exact congrArg Subtype.val ((quotientMap R M (n + 2) v).property)

theorem differential_exact (M : FiniteModule R) (n : ℕ) :
    Function.Exact (differential R M (n + 1)) (differential R M n) := by
  intro v
  constructor
  · intro hv
    have hv' : quotientMap R M (n + 1) v = 0 := Subtype.ext hv
    let z : (stage R M (n + 2)).obj := ⟨v, hv'⟩
    obtain ⟨w, hw⟩ := (freeCover R (stage R M (n + 2)).obj).surjective z
    exact ⟨w, congrArg Subtype.val hw⟩
  · rintro ⟨w, rfl⟩
    exact LinearMap.congr_fun (differential_squared R M n) w

theorem augmentation_exact (M : FiniteModule R) :
    Function.Exact (differential R M 0) (quotientMap R M 0) := by
  intro v
  constructor
  · intro hv
    let z : (stage R M 1).obj := ⟨v, hv⟩
    obtain ⟨w, hw⟩ := (freeCover R (stage R M 1).obj).surjective z
    exact ⟨w, congrArg Subtype.val hw⟩
  · rintro ⟨w, rfl⟩
    exact (quotientMap R M 1 w).property

noncomputable def complex (M : FiniteModule R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (term R M) (fun n => ModuleCat.ofHom (differential R M n))
    (fun n => ModuleCat.hom_ext (differential_squared R M n))

theorem term_finite (M : FiniteModule R) (n : ℕ) :
    Module.Finite R ((complex R M).X n) := by
  change Module.Finite R (Fin (freeCover R (stage R M n).obj).rank → R)
  infer_instance

theorem term_projective (M : FiniteModule R) (n : ℕ) :
    CategoryTheory.Projective ((complex R M).X n) := by
  change CategoryTheory.Projective (ModuleCat.of R (Fin (freeCover R (stage R M n).obj).rank → R))
  infer_instance

@[simp] theorem complex_d_succ (M : FiniteModule R) (n : ℕ) :
    (complex R M).d (n + 1) n = ModuleCat.ofHom (differential R M n) := by
  simp only [complex, ChainComplex.of_d]

noncomputable def augmentation (M : FiniteModule R) :
    complex R M ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj M.obj :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom (quotientMap R M 0), by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact (quotientMap R M 1 v).property⟩

@[simp] theorem augmentation_f_zero (M : FiniteModule R) :
    (augmentation R M).f 0 = ModuleCat.ofHom (quotientMap R M 0) := by
  exact ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

theorem complex_exactAt_succ (M : FiniteModule R) (n : ℕ) :
    (complex R M).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro v hv
  change (complex R M).d (n + 1) n v = 0 at hv
  simp only [complex, ChainComplex.of_d] at hv
  obtain ⟨w, hw⟩ := (differential_exact R M n v).mp hv
  refine ⟨w, ?_⟩
  change (complex R M).d (n + 2) (n + 1) w = v
  rw [show (complex R M).d (n + 2) (n + 1) =
    ModuleCat.ofHom (differential R M (n + 1)) from complex_d_succ R M (n + 1)]
  exact hw

noncomputable def resolution (M : FiniteModule R) : ProjectiveResolution M.obj where
  complex := complex R M
  projective := term_projective R M
  π := augmentation R M
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,
        ShortComplex.quasiIso_iff_of_zeros' _ rfl (by
          change ((ChainComplex.single₀ (ModuleCat.{u} R)).obj M.obj).d 1 0 = 0
          exact HomologicalComplex.single_obj_d (c := ComplexShape.down ℕ) (0 : ℕ) M.obj 1 0) rfl]
      · constructor
        · apply (ShortComplex.moduleCat_exact_iff _).mpr
          intro v hv
          change quotientMap R M 0 v = 0 at hv
          obtain ⟨w, hw⟩ := (augmentation_exact R M v).mp hv
          refine ⟨w, ?_⟩
          change (complex R M).d 1 0 w = v
          rw [complex_d_succ]
          exact hw
        · change Epi ((augmentation R M).f 0)
          rw [augmentation_f_zero]
          exact (ModuleCat.epi_iff_surjective _).mpr (freeCover R M.obj).surjective
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact complex_exactAt_succ R M n
      · exact ChainComplex.exactAt_succ_single_obj _ n⟩

theorem resolution_term_finite (M : FiniteModule R) (n : ℕ) :
    Module.Finite R ((resolution R M).complex.X n) := term_finite R M n

/-- A finite module has a projective resolution with a finite module in every degree. -/
theorem exists_finite_projective_resolution (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ P : ProjectiveResolution M, ∀ n : ℕ, Module.Finite R (P.complex.X n) :=
  ⟨resolution R ⟨M, inferInstance⟩, resolution_term_finite R ⟨M, inferInstance⟩⟩

/-- The chosen resolution is termwise free of finite rank. -/
theorem resolution_term_free (M : FiniteModule R) (n : ℕ) :
    Module.Free R ((resolution R M).complex.X n) := by
  change Module.Free R (Fin (freeCover R (stage R M n).obj).rank → R)
  infer_instance

end Submission.Obl.hs304_fg_abelian_group_homology_finite_coefficients.FiniteResolution
