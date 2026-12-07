import Submission.Lib.SmoothCurveExtension.CurveExtension
import Submission.Lib.SmoothCurveExtension.CurveStalk
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
namespace Submission.Lib.CuspidalDivisorCriterion
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
noncomputable section
variable {X : Scheme.{u}} [IsIntegral X]
/-- A rational function on an integral Jacobson scheme, regular at every
closed point, is represented by a global section. -/
theorem global_of_regular_closed [JacobsonSpace X] (f : X.functionField)
    (hf : ∀ x : X, IsClosed ({x} : Set X) →
      ∃ a, algebraMap (X.presheaf.stalk x) X.functionField a = f) :
    ∃ a : Γ(X, ⊤), X.germToFunctionField ⊤ a = f := by
  classical
  have loc (x : closedPoints X) : ∃ (U : X.Opens) (hx : x.val ∈ U) (a : Γ(X, U)),
      X.presheaf.germ U (genericPoint X) ((genericPoint_specializes x.val).mem_open U.isOpen hx) a = f := by
    obtain ⟨b, hb⟩ := hf x.val x.property
    obtain ⟨U, hx, a, ha⟩ := X.presheaf.exists_germ_eq b
    have : Nonempty U := ⟨⟨x.val, hx⟩⟩
    exact ⟨U, hx, a, (X.algebraMap_germ_eq_germToFunctionField hx a).symm.trans (ha ▸ hb)⟩
  choose U hU s hs using loc
  have hg (x : closedPoints X) : genericPoint X ∈ U x :=
    (genericPoint_specializes x.val).mem_open (U x).isOpen (hU x)
  have hcov : (⊤ : X.Opens) ≤ iSup U := by
    intro x _
    by_contra hn
    obtain ⟨y, hy, hcy⟩ := nonempty_inter_closedPoints
      (Z := ((iSup U : X.Opens) : Set X)ᶜ) ⟨x, hn⟩ (iSup U).isOpen.isClosed_compl.isLocallyClosed
    exact hy (Opens.mem_iSup.mpr ⟨⟨y, hcy⟩, hU ⟨y, hcy⟩⟩)
  have hc : TopCat.Presheaf.IsCompatible X.presheaf U s := by
    intro x y
    let V := U x ⊓ U y
    have hV : genericPoint X ∈ V := ⟨hg x, hg y⟩
    apply germ_injective_of_isIntegral X (genericPoint X) hV
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply, hs, hs]
  obtain ⟨a, ha, _⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hcov s hc
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set X)) Set.univ_nonempty
    isOpen_univ.isLocallyClosed
  let y : closedPoints X := ⟨x,hx⟩
  refine ⟨a, ?_⟩
  change X.presheaf.germ ⊤ (genericPoint X) trivial a = f
  rw [← X.presheaf.germ_res_apply (homOfLE (show U y ≤ ⊤ from le_top)) (genericPoint X) (hg y)]
  exact (congrArg (X.presheaf.germ (U y) (genericPoint X) (hg y)) (ha y)).trans (hs y)
variable {K : Type u} [Field K] [PerfectField K]
/-- A function with nonnegative order at all closed points of a smooth
integral curve is global. -/
theorem global_of_ord_nonneg (p : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 p]
    [IsLocallyNoetherian X] (f : X.functionField)
    (hf : ∀ x : X, IsClosed ({x} : Set X) → 0 ≤ X.ord f x) :
    ∃ a : Γ(X, ⊤), X.germToFunctionField ⊤ a = f := by
  have : Smooth p := SmoothOfRelativeDimension.smooth (n := 1) p
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  apply global_of_regular_closed f
  intro x hx
  by_cases h : IsField (X.presheaf.stalk x)
  · exact IsFractionRing.surjective_iff_isField.mpr h f
  have hv := Submission.Lib.SmoothCurveExtension.valuationRing_stalk_of_smooth_curve p x
  have : IsDiscreteValuationRing (X.presheaf.stalk x) :=
    ((IsDiscreteValuationRing.TFAE (X.presheaf.stalk x) h).out 2 1).mp hv
  exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg f).mpr (hf x hx)
/-- The constant K-valued functions in the function field of a K-scheme. -/
def curveConstant (p : X ⟶ Spec (.of K)) : K →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop ≫ X.germToFunctionField ⊤).hom
/-- Over an algebraically closed field, every rational function without
poles on a proper smooth integral curve is constant. -/
theorem constant_of_ord_nonneg [IsAlgClosed K] (p : X ⟶ Spec (.of K))
    [SmoothOfRelativeDimension 1 p] [IsProper p] [IsLocallyNoetherian X] (f : X.functionField)
    (hf : ∀ x : X, IsClosed ({x} : Set X) → 0 ≤ X.ord f x) :
    ∃ c : K, curveConstant p c = f := by
  obtain ⟨a, ha⟩ := global_of_ord_nonneg p f hf
  let F := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom
  have hI : F.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed p
  let := F.toAlgebra
  have : Algebra.IsIntegral K Γ(X, ⊤) := ⟨hI⟩
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := Γ(X, ⊤))).surjective a
  exact ⟨c, (congrArg (X.germToFunctionField ⊤) hc).trans ha⟩
end
end Submission.Lib.CuspidalDivisorCriterion
