import Submission.Tower.Cohomology.LocallyConstantRationalAcyclicity
import Submission.Tower.Cohomology.IntegralCoefficientSequence
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The discrete coefficient sequence `0 -> ℤ -> ℚ -> ℚ/ℤ -> 0`

The rational and rational-mod-integer coefficient modules are modeled by
locally constant cochains, i.e. continuous cochains for their discrete
topologies.  The middle rational complex is exact in degrees one through
three, so the connecting maps give the two low-degree dimension-shift
isomorphisms needed by the Wingberg endpoints.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Submission.Tower.RationalCoefficientSequence

open CategoryTheory
open CategoryTheory.Limits
open IntegralCoefficientSequence
open LocallyConstantCochains
open LocallyConstantRationalAcyclicity

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The additive group `ℚ/ℤ`, used with the discrete coefficient topology
through locally constant cochains. -/
abbrev RatModInt := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- The quotient map `ℚ -> ℚ/ℤ`. -/
def ratToRatModInt : ℚ →+ RatModInt :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))

/-- A continuous integer-valued cochain is intrinsically locally constant. -/
def integralToLocallyConstant (n : ℕ) :
    IntegralCochain G n →ₗ[ℤ] Cochain G ℤ n where
  toFun f :=
    { toFun := f
      isLocallyConstant :=
        (IsLocallyConstant.iff_continuous f).mpr f.continuous }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem integralToLocallyConstant_apply (n : ℕ)
    (f : IntegralCochain G n) (x : Fin n → G) :
    integralToLocallyConstant G n f x = f x := rfl

theorem d_integralToLocallyConstant (n : ℕ) :
    (d G ℤ n).comp (integralToLocallyConstant G n) =
      (integralToLocallyConstant G (n + 1)).comp (integralD G n) := by
  apply LinearMap.ext
  intro f
  apply Cochain.ext G ℤ
  intro x
  rfl

/-- Inclusion of integral cochains into discrete rational cochains. -/
def integralToRational (n : ℕ) :
    IntegralCochain G n →ₗ[ℤ] Cochain G ℚ n :=
  (map G ℤ (Int.castAddHom ℚ) n).comp (integralToLocallyConstant G n)

@[simp]
theorem integralToRational_apply (n : ℕ)
    (f : IntegralCochain G n) (x : Fin n → G) :
    integralToRational G n f x = (f x : ℚ) := rfl

theorem d_integralToRational (n : ℕ) :
    (d G ℚ n).comp (integralToRational G n) =
      (integralToRational G (n + 1)).comp (integralD G n) := by
  apply LinearMap.ext
  intro f
  apply Cochain.ext G ℚ
  intro x
  change
    (f (fun i => x i.succ) : ℚ) +
        (Finset.univ : Finset (Fin (n + 1))).sum
          (fun j => (-1 : ℤ) ^ ((j : ℕ) + 1) •
            (f (Fin.contractNth j (· * ·) x) : ℚ)) =
      ((f (fun i => x i.succ) +
        (Finset.univ : Finset (Fin (n + 1))).sum
          (fun j => (-1 : ℤ) ^ ((j : ℕ) + 1) •
            f (Fin.contractNth j (· * ·) x)) : ℤ) : ℚ)
  rw [Int.cast_add, Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact (map_zsmul (Int.castAddHom ℚ)
    ((-1 : ℤ) ^ ((j : ℕ) + 1))
    (f (Fin.contractNth j (· * ·) x))).symm

/-- Reduction of discrete rational cochains modulo integers. -/
def rationalToRatModInt (n : ℕ) :
    Cochain G ℚ n →ₗ[ℤ] Cochain G RatModInt n :=
  map G ℚ ratToRatModInt n

@[simp]
theorem rationalToRatModInt_apply (n : ℕ)
    (f : Cochain G ℚ n) (x : Fin n → G) :
    rationalToRatModInt G n f x = ratToRatModInt (f x) := rfl

theorem d_rationalToRatModInt (n : ℕ) :
    (d G RatModInt n).comp (rationalToRatModInt G n) =
      (rationalToRatModInt G (n + 1)).comp (d G ℚ n) :=
  d_map G ℚ ratToRatModInt n

/-- The inclusion of integer cochains is injective. -/
theorem integralToRational_injective (n : ℕ) :
    Function.Injective (integralToRational G n) := by
  intro f g h
  apply IntegralCochain.ext G
  intro x
  have hx := DFunLike.congr_fun h x
  change (f x : ℚ) = (g x : ℚ) at hx
  exact_mod_cast hx

/-- Every locally constant `ℚ/ℤ`-valued cochain has a locally constant
rational lift: choose one representative for each value. -/
theorem rationalToRatModInt_surjective (n : ℕ) :
    Function.Surjective (rationalToRatModInt G n) := by
  classical
  intro f
  let lift : Cochain G ℚ n := LocallyConstant.map Quotient.out f
  refine ⟨lift, ?_⟩
  apply Cochain.ext G RatModInt
  intro x
  change ratToRatModInt (Quotient.out (f x)) = f x
  exact Quotient.out_eq (f x)

/-- Exactness of integer inclusion followed by reduction modulo integers,
degree by degree. -/
theorem integralToRational_rationalToRatModInt_exact (n : ℕ) :
    Function.Exact (integralToRational G n) (rationalToRatModInt G n) := by
  classical
  intro f
  constructor
  · intro hf
    have hex : ∀ x : Fin n → G, ∃ z : ℤ, (z : ℚ) = f x := by
      intro x
      have hx := DFunLike.congr_fun hf x
      change ratToRatModInt (f x) = 0 at hx
      have hmem : f x ∈ AddSubgroup.zmultiples (1 : ℚ) :=
        (QuotientAddGroup.eq_zero_iff (f x)).mp hx
      obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      exact ⟨z, by simpa using hz⟩
    choose z hz using hex
    have hzCastLocallyConstant :
        IsLocallyConstant (fun x : Fin n → G => (z x : ℚ)) := by
      have heq : (fun x : Fin n → G => (z x : ℚ)) = f := by
        funext x
        exact hz x
      rw [heq]
      exact f.isLocallyConstant
    have hzLocallyConstant : IsLocallyConstant z :=
      IsLocallyConstant.desc z (fun a : ℤ => (a : ℚ))
        hzCastLocallyConstant Int.cast_injective
    let zc : IntegralCochain G n :=
      { toFun := z
        continuous_toFun := hzLocallyConstant.continuous }
    refine ⟨zc, ?_⟩
    apply Cochain.ext G ℚ
    intro x
    exact hz x
  · rintro ⟨z, rfl⟩
    apply Cochain.ext G RatModInt
    intro x
    change ratToRatModInt ((z x : ℤ) : ℚ) = 0
    apply (QuotientAddGroup.eq_zero_iff ((z x : ℤ) : ℚ)).mpr
    apply AddSubgroup.mem_zmultiples_iff.mpr
    exact ⟨z x, by simp⟩

/-- Inclusion `ℤ -> ℚ` as a morphism of cochain complexes. -/
noncomputable def integralToRationalHom :
    integralComplex G ⟶ complex G ℚ where
  f n := ModuleCat.ofHom (integralToRational G n)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst j
    simp only [integralComplex, complex, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom] using
      d_integralToRational G i

/-- Reduction `ℚ -> ℚ/ℤ` as a morphism of cochain complexes. -/
noncomputable def rationalToRatModIntHom :
    complex G ℚ ⟶ complex G RatModInt where
  f n := ModuleCat.ofHom (rationalToRatModInt G n)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst j
    simp only [complex, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom] using
      d_rationalToRatModInt G i

/-- The coefficient short complex `ℤ -> ℚ -> ℚ/ℤ`. -/
noncomputable def coefficientShortComplex :
    ShortComplex (CochainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (integralToRationalHom G) (rationalToRatModIntHom G) (by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change IntegralCochain G n at f
    apply Cochain.ext G RatModInt
    intro x
    change ratToRatModInt ((f x : ℤ) : ℚ) = 0
    apply (QuotientAddGroup.eq_zero_iff ((f x : ℤ) : ℚ)).mpr
    apply AddSubgroup.mem_zmultiples_iff.mpr
    exact ⟨f x, by simp⟩)

/-- The discrete coefficient sequence is short exact degree by degree. -/
theorem coefficientShortComplex_shortExact :
    (coefficientShortComplex G).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  apply ModuleCat.shortComplex_shortExact
  · exact integralToRational_rationalToRatModInt_exact G n
  · exact integralToRational_injective G n
  · exact rationalToRatModInt_surjective G n

section Profinite

variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem rationalComplex_exactAt_one : (complex G ℚ).ExactAt 1 := by
  rw [(complex G ℚ).exactAt_iff' (i := 0) (j := 1) (k := 2)
    (by simp) (by simp)]
  apply ModuleCat.shortComplex_exact
  change Function.Exact (d G ℚ 0) (d G ℚ 1)
  exact exact_d_zero_d_one G

theorem rationalComplex_exactAt_two : (complex G ℚ).ExactAt 2 := by
  rw [(complex G ℚ).exactAt_iff' (i := 1) (j := 2) (k := 3)
    (by simp) (by simp)]
  apply ModuleCat.shortComplex_exact
  change Function.Exact (d G ℚ 1) (d G ℚ 2)
  exact exact_d_one_d_two G

theorem rationalComplex_exactAt_three : (complex G ℚ).ExactAt 3 := by
  rw [(complex G ℚ).exactAt_iff' (i := 2) (j := 3) (k := 4)
    (by simp) (by simp)]
  apply ModuleCat.shortComplex_exact
  change Function.Exact (d G ℚ 2) (d G ℚ 3)
  exact exact_d_two_d_three G

theorem rationalHomology_isZero_one :
    IsZero ((complex G ℚ).homology 1) :=
  (rationalComplex_exactAt_one G).isZero_homology

theorem rationalHomology_isZero_two :
    IsZero ((complex G ℚ).homology 2) :=
  (rationalComplex_exactAt_two G).isZero_homology

theorem rationalHomology_isZero_three :
    IsZero ((complex G ℚ).homology 3) :=
  (rationalComplex_exactAt_three G).isZero_homology

/-- Dimension shifting in degree one: `H¹(G,ℚ/ℤ) ≅ H²(G,ℤ)`. -/
noncomputable def dimensionShiftOne :
    (complex G RatModInt).homology 1 ≅ IntegralCohomology G 2 :=
  (coefficientShortComplex_shortExact G).δIso 1 2 (by rfl)
    (rationalHomology_isZero_one G) (rationalHomology_isZero_two G)

/-- Dimension shifting in degree two: `H²(G,ℚ/ℤ) ≅ H³(G,ℤ)`. -/
noncomputable def dimensionShiftTwo :
    (complex G RatModInt).homology 2 ≅ IntegralCohomology G 3 :=
  (coefficientShortComplex_shortExact G).δIso 2 3 (by rfl)
    (rationalHomology_isZero_two G) (rationalHomology_isZero_three G)

end Profinite

end Submission.Tower.RationalCoefficientSequence
