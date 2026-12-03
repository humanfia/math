-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/EpiKernelQuasiIso.lean.
-- Original provenance comments are retained below.
import Mathlib

/-! A concrete kernel criterion for a surjective map of module cochain complexes. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {R : Type} [Ring R]
    {K L : CochainComplex (ModuleCat.{0} R) ℕ}

def cochainKernelComponentIso (f : K ⟶ L) (n : ℕ) :
    (kernel f).X n ≅ ModuleCat.of R (LinearMap.ker (f.f n).hom) :=
  PreservesKernel.iso (HomologicalComplex.eval (ModuleCat.{0} R) (.up ℕ) n) f ≪≫
    ModuleCat.kernelIsoKer (f.f n)

theorem cochainKernelComponentIso_inv_ι (f : K ⟶ L) (n : ℕ) :
    (cochainKernelComponentIso f n).inv ≫ (kernel.ι f).f n =
      ModuleCat.ofHom (LinearMap.ker (f.f n).hom).subtype := by
  simp only [cochainKernelComponentIso, Iso.trans_inv, Category.assoc]
  change (ModuleCat.kernelIsoKer (f.f n)).inv ≫
      ((PreservesKernel.iso (HomologicalComplex.eval (ModuleCat.{0} R) (.up ℕ) n) f).inv ≫
        (HomologicalComplex.eval (ModuleCat.{0} R) (.up ℕ) n).map (kernel.ι f)) = _
  rw [PreservesKernel.iso_inv_ι]
  exact ModuleCat.kernelIsoKer_inv_kernel_ι (f.f n)

/-- A degreewise surjection is a quasi-isomorphism if its kernel has zero
zero-cocycles and every positive kernel cocycle has a kernel primitive. -/
theorem quasiIso_of_surjective_of_kernel_primitives (f : K ⟶ L)
    (hf : ∀ n : ℕ, Function.Surjective (f.f n))
    (hzero : ∀ z : K.X 0, f.f 0 z = 0 → K.d 0 1 z = 0 → z = 0)
    (hpos : ∀ (n : ℕ) (z : K.X (n + 1)),
      f.f (n + 1) z = 0 → K.d (n + 1) (n + 2) z = 0 →
        ∃ b : K.X n, f.f n b = 0 ∧ K.d n (n + 1) b = z) : QuasiIso f := by
  let κ := kernel.ι f
  have hκmono (n : ℕ) : Mono (κ.f n) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval (ModuleCat.{0} R) (.up ℕ) n).map κ))
  have hκinj (n : ℕ) : Function.Injective (κ.f n) :=
    (ModuleCat.mono_iff_injective _).mp (hκmono n)
  have hmem (n : ℕ) (w : (kernel f).X n) : f.f n (κ.f n w) = 0 :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (kernel.condition f) n) w
  have hcycle (n : ℕ) (w : (kernel f).X n)
      (hw : (kernel f).d n (n + 1) w = 0) : K.d n (n + 1) (κ.f n w) = 0 := by
    have he := ConcreteCategory.congr_hom (κ.comm n (n + 1)) w
    change K.d n (n + 1) (κ.f n w) = κ.f (n + 1) ((kernel f).d n (n + 1) w) at he
    exact he.trans (by rw [hw, map_zero])
  have hker : (kernel f).Acyclic := by
    intro n
    cases n with
    | zero =>
      apply (HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp)).mpr
      apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro w hw
      have hwzero : w = 0 := hκinj 0
        ((hzero (κ.f 0 w) (hmem 0 w) (hcycle 0 w hw)).trans (map_zero _).symm)
      refine ⟨0, ?_⟩
      change (kernel f).d 0 0 0 = w
      rw [map_zero, hwzero]
    | succ n =>
      apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)).mpr
      apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro w hw
      obtain ⟨b, hfb, hdb⟩ := hpos n (κ.f (n + 1) w) (hmem (n + 1) w)
        (hcycle (n + 1) w hw)
      let v := (cochainKernelComponentIso f n).inv ⟨b, hfb⟩
      refine ⟨v, ?_⟩
      apply hκinj (n + 1)
      calc
        κ.f (n + 1) ((kernel f).d n (n + 1) v) = K.d n (n + 1) (κ.f n v) :=
          (ConcreteCategory.congr_hom (κ.comm n (n + 1)) v).symm
        _ = K.d n (n + 1) b := congrArg (K.d n (n + 1))
          (ConcreteCategory.congr_hom (cochainKernelComponentIso_inv_ι f n) ⟨b, hfb⟩)
        _ = κ.f (n + 1) w := hdb
  have hfepi : Epi f := HomologicalComplex.epi_of_epi_f f
    (fun n => (ModuleCat.epi_iff_surjective _).mpr (hf n))
  let S := ShortComplex.mk κ f (kernel.condition f)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_kernel f
      mono_f := inferInstance
      epi_g := hfepi }
  constructor
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap f n).mpr
  have hmono : Mono (HomologicalComplex.homologyMap f n) :=
    (hS.homology_exact₂ n).mono_g ((hker n).isZero_homology.eq_of_src _ _)
  have hepi : Epi (HomologicalComplex.homologyMap f n) :=
    (hS.homology_exact₃ n (n + 1) rfl).epi_f
      ((hker (n + 1)).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
