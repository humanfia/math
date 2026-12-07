import Submission.Tower.EverywhereUnramifiedFiniteStage
import Mathlib.FieldTheory.Galois.Abelian

/-!
# Abelianizations of finite tower quotients as field stages

The abelianization of every finite quotient of the maximal unramified
pro-`p` Galois group is realized as the Galois group of a finite
everywhere-unramified abelian intermediate field.  Thus the standard
field-theoretic Hilbert-class-field cardinal bound implies the exact quotient
cardinal bound needed by the character argument.
-/

set_option linter.style.haveILetI false

open scoped NumberField

namespace Submission.Tower.FiniteAbelianQuotientStage

noncomputable section

open NumberField

variable (F : Type) [Field F] [NumberField F]

/-- The field-theoretic numerical consequence of unramified global Artin
reciprocity used here: the Galois group of every finite everywhere-unramified
abelian extension has cardinality at most the ordinary class number. -/
def UnramifiedAbelianClassNumberBound : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E]
    [NumberField E] [IsAbelianGalois F E],
      IsEverywhereUnramified F E →
        Nat.card Gal(E/F) ≤ NumberField.classNumber F

variable (p : ℕ) [Fact p.Prime]

private abbrev G := MaxUnramifiedProPGaloisGroup F p

/-- The composite from the full tower group to the abelianization of one
finite quotient. -/
noncomputable def abelianizationMap
    (N : OpenNormalSubgroup (G F p)) :
    G F p →* Group.Abelianization (G F p ⧸ (N : Subgroup (G F p))) :=
  Group.Abelianization.of.comp (QuotientGroup.mk' (N : Subgroup (G F p)))

theorem abelianizationMap_surjective
    (N : OpenNormalSubgroup (G F p)) :
    Function.Surjective (abelianizationMap F p N) := by
  intro z
  induction z using QuotientGroup.induction_on
  rename_i q
  induction q using QuotientGroup.induction_on
  rename_i g
  exact ⟨g, rfl⟩

/-- The kernel of the map to the quotient abelianization is open because it
contains the original open normal subgroup. -/
noncomputable def abelianKernel
    (N : OpenNormalSubgroup (G F p)) :
    OpenNormalSubgroup (G F p) where
  toOpenSubgroup :=
    { toSubgroup := (abelianizationMap F p N).ker
      isOpen' := by
        apply Subgroup.isOpen_mono
          (H₁ := (N : Subgroup (G F p)))
        · intro g hg
          rw [MonoidHom.mem_ker]
          change Group.Abelianization.of
              (QuotientGroup.mk' (N : Subgroup (G F p)) g) = 1
          have hq :
              QuotientGroup.mk' (N : Subgroup (G F p)) g = 1 :=
            (QuotientGroup.eq_one_iff g).2 hg
          rw [hq]
          exact map_one _
        · exact N.isOpen }
  isNormal' := by infer_instance

/-- The fixed field realizing the abelianization of `G/N`. -/
abbrev fixedAbelianStage
    (N : OpenNormalSubgroup (G F p)) :
    IntermediateField F (maximalUnramifiedProPF F p) :=
  IntermediateField.fixedField
    (abelianKernel F p N : Subgroup (G F p))

theorem fixedAbelianStage_finiteGalois
    (N : OpenNormalSubgroup (G F p)) :
    FiniteDimensional F (fixedAbelianStage F p N) ∧
      IsGalois F (fixedAbelianStage F p N) := by
  letI : IsGalois F (maximalUnramifiedProPF F p) :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F p
  exact fixedField_openNormal_finiteGalois F
    (maximalUnramifiedProPF F p) (abelianKernel F p N)

noncomputable def abelianKernelClosed
    (N : OpenNormalSubgroup (G F p)) :
    ClosedSubgroup (G F p) where
  toSubgroup := (abelianKernel F p N : Subgroup (G F p))
  isClosed' := Subgroup.isClosed_of_isOpen _ (abelianKernel F p N).isOpen

/-- Infinite Galois correspondence and the first isomorphism theorem identify
the fixed stage's automorphism group with the requested abelianization. -/
noncomputable def fixedAbelianStageAutEquiv
    (N : OpenNormalSubgroup (G F p)) :
    Gal(fixedAbelianStage F p N/F) ≃*
      Group.Abelianization (G F p ⧸ (N : Subgroup (G F p))) := by
  letI : IsGalois F (maximalUnramifiedProPF F p) :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F p
  letI : ((abelianKernelClosed F p N : ClosedSubgroup (G F p)) :
      Subgroup (G F p)).Normal := (abelianKernel F p N).isNormal'
  exact
    (InfiniteGalois.normalAutEquivQuotient
        (abelianKernelClosed F p N)).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (abelianizationMap F p N)
        (abelianizationMap_surjective F p N))

theorem fixedAbelianStage_isAbelianGalois
    (N : OpenNormalSubgroup (G F p)) :
    IsAbelianGalois F (fixedAbelianStage F p N) := by
  let hfg := fixedAbelianStage_finiteGalois F p N
  let _ : FiniteDimensional F (fixedAbelianStage F p N) := hfg.1
  let _ : IsGalois F (fixedAbelianStage F p N) := hfg.2
  refine { is_comm.comm := ?_ }
  intro σ τ
  apply (fixedAbelianStageAutEquiv F p N).injective
  rw [map_mul, map_mul, mul_comm]

/-- The standard field-theoretic unramified class-number theorem implies the
exact cardinal inequality for every finite quotient abelianization. -/
theorem abelianization_card_le_of_unramifiedAbelianClassNumberBound
    (h : UnramifiedAbelianClassNumberBound F)
    (N : OpenNormalSubgroup (G F p)) :
    Nat.card (Group.Abelianization (G F p ⧸ (N : Subgroup (G F p)))) ≤
      NumberField.classNumber F := by
  let hfg := fixedAbelianStage_finiteGalois F p N
  let _ : FiniteDimensional F (fixedAbelianStage F p N) := hfg.1
  let _ : NumberField (fixedAbelianStage F p N) :=
    NumberField.of_module_finite F (fixedAbelianStage F p N)
  let _ : IsGalois F (fixedAbelianStage F p N) := hfg.2
  let _ : IsAbelianGalois F (fixedAbelianStage F p N) :=
    fixedAbelianStage_isAbelianGalois F p N
  rw [← Nat.card_congr (fixedAbelianStageAutEquiv F p N).toEquiv]
  exact h (fixedAbelianStage F p N)
    (finite_galois_subextension_of_maximalUnramified_isEverywhereUnramified
      F p (fixedAbelianStage F p N))

end

end Submission.Tower.FiniteAbelianQuotientStage
