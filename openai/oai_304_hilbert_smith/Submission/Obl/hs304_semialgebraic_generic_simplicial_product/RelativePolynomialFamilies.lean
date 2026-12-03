import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.CompatibleFamilyProducts
import Submission.Obl.hs304_semialgebraic_sphere_duality.PolynomialSets
import Submission.Lib.HS304PolynomialSigns

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set
open Submission.Lib.HS304SphereWittInputs

/-- A literal Boolean polynomial set after substituting continuous parameter
coordinates, while retaining all source coordinates. -/
def RelativePolynomialSet {B κ : Type} {n : ℕ} (u : B → (κ → ℝ))
    (S : Set (B × (Fin n → ℝ))) : Prop :=
  ∃ A : Set ((Fin n ⊕ κ) → ℝ), PolynomialSet (Fin n ⊕ κ) A ∧
    S = (fun z => Sum.elim z.2 (u z.1)) ⁻¹' A

/-- The source-coordinate induction target: simultaneously triangulate a
finite closed bounded family after shrinking the parameter open. -/
def GenericCompatibleFamilyTriangulation (n : ℕ) : Prop :=
  ∀ {B κ I : Type} [TopologicalSpace B] [T2Space B] [LocallyConnectedSpace B]
    [Fintype κ] [Fintype I]
    (u : B → (κ → ℝ)), Continuous u →
    ∀ (S : I → Set (B × (Fin n → ℝ))),
      (∀ i, RelativePolynomialSet u (S i)) →
      (∀ i, IsClosed (S i)) →
      (∃ C : Set (Fin n → ℝ), IsCompact C ∧ ∀ i z, z ∈ S i → z.2 ∈ C) →
      ∀ (V : TopologicalSpace.Opens B), (V : Set B).Nonempty →
        ∃ W : TopologicalSpace.Opens B, W ≤ V ∧ (W : Set B).Nonempty ∧
          Nonempty (CompatibleFamilyProduct S W)

theorem genericCompatibleFamilyTriangulation_zero : GenericCompatibleFamilyTriangulation 0 := by
  intro B κ I _ _ _ _ _ u hu S hpoly hclosed hbound V hV
  exact generic_compatible_family_product_zero S hclosed V hV

/-- Polynomial zero tests restricted to a bounded source region are valid
members of the same relative family class. -/
theorem RelativePolynomialSet.inter {B κ : Type} {n : ℕ} {u : B → (κ → ℝ)}
    {S T : Set (B × (Fin n → ℝ))}
    (hS : RelativePolynomialSet u S) (hT : RelativePolynomialSet u T) :
    RelativePolynomialSet u (S ∩ T) := by
  obtain ⟨A, hA, rfl⟩ := hS
  obtain ⟨C, hC, rfl⟩ := hT
  exact ⟨A ∩ C, hA.inter hC, rfl⟩

theorem relativePolynomialSet_zero {B κ : Type} {n : ℕ}
    (u : B → (κ → ℝ)) (p : MvPolynomial (Fin n ⊕ κ) ℝ) :
    RelativePolynomialSet u {z : B × (Fin n → ℝ) |
      MvPolynomial.eval (Sum.elim z.2 (u z.1)) p = 0} :=
  ⟨_, Submission.Obl.hs304_semialgebraic_sphere_duality.PolynomialSets.zero p, rfl⟩

/-- One finite family of literal sign tests determines all members of a
finite relative polynomial family simultaneously. -/
theorem relativePolynomialSet_finite_family_sign_data {B κ I : Type} {n : ℕ} [Fintype I]
    (u : B → (κ → ℝ)) (S : I → Set (B × (Fin n → ℝ)))
    (hS : ∀ i, RelativePolynomialSet u (S i)) :
    ∃ P : Finset (MvPolynomial (Fin n ⊕ κ) ℝ), (∀ p ∈ P, p ≠ 0) ∧
      ∀ i z w,
        (∀ p ∈ P,
          (0 < MvPolynomial.eval (Sum.elim z.2 (u z.1)) p ↔
            0 < MvPolynomial.eval (Sum.elim w.2 (u w.1)) p)) →
        (z ∈ S i ↔ w ∈ S i) := by
  classical
  choose A hA hSA using hS
  have hdata (i : I) :=
    Submission.Lib.HS304PolynomialSigns.polynomialSet_finite_sign_data (hA i)
  choose P hP hsign using hdata
  refine ⟨Finset.univ.biUnion P, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, hp⟩ := Finset.mem_biUnion.mp hp
    exact hP i p hp
  · intro i z w hzw
    rw [hSA i]
    exact hsign i _ _ (fun p hp => hzw p
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩))

/-- Separate source monomials from polynomial parameter coefficients. -/
noncomputable def sourcePolynomialCore {κ : Type} {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ κ) ℝ) : MvPolynomial (Fin n) (MvPolynomial κ ℝ) :=
  MvPolynomial.sumAlgEquiv ℝ (Fin n) κ p

theorem sourcePolynomialCore_eval {κ : Type} {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ κ) ℝ) (x : Fin n → ℝ) (v : κ → ℝ) :
    MvPolynomial.eval₂ (MvPolynomial.eval v) x (sourcePolynomialCore p) =
      MvPolynomial.eval (Sum.elim x v) p := by
  change MvPolynomial.eval₂ (MvPolynomial.eval v) x
    (MvPolynomial.sumAlgEquiv ℝ (Fin n) κ p) = _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

/-- Parameter-independent source polynomial sets are relative polynomial
sets for every choice of continuous parameter coordinates. -/
theorem relativePolynomialSet_source {B κ : Type} {n : ℕ}
    (u : B → (κ → ℝ)) {C : Set (Fin n → ℝ)} (hC : PolynomialSet (Fin n) C) :
    RelativePolynomialSet u (Set.univ ×ˢ C) := by
  let A : Set ((Fin n ⊕ κ) → ℝ) := (fun z i => z (Sum.inl i)) ⁻¹' C
  refine ⟨A,
    Submission.Obl.hs304_semialgebraic_sphere_duality.PolynomialSets.coordinate_preimage
      Sum.inl hC, ?_⟩
  ext z
  simp only [mem_prod, mem_univ, true_and, mem_preimage, A, Sum.elim_inl]

/-- The same source induction supplies ordinary compact polynomial
triangulation by taking a one-point parameter space. -/
theorem compact_polynomial_model_of_generic_families {n : ℕ}
    (htri : GenericCompatibleFamilyTriangulation n)
    (S : Set (Fin n → ℝ)) (hpoly : PolynomialSet (Fin n) S) (hS : IsCompact S) :
    ∃ (m : ℕ) (K : PreAbstractSimplicialComplex (Fin m)),
      Nonempty (S ≃ₜ Submission.Lib.HS304SimplicialLocalProducts.realization K) := by
  classical
  let u : Unit → (Fin 0 → ℝ) := fun _ => Fin.elim0
  let T : Unit → Set (Unit × (Fin n → ℝ)) := fun _ => Set.univ ×ˢ S
  have hclosed (i : Unit) : IsClosed (T i) := isClosed_univ.prod hS.isClosed
  have hbound : ∃ C : Set (Fin n → ℝ), IsCompact C ∧ ∀ i z, z ∈ T i → z.2 ∈ C :=
    ⟨S, hS, fun _ _ hz => hz.2⟩
  obtain ⟨W, _, hW, ⟨M⟩⟩ := htri u continuous_const T
    (fun _ => relativePolynomialSet_source u hpoly) hclosed hbound ⊤ ⟨(), trivial⟩
  obtain ⟨w, hw⟩ := hW
  let w₀ : W := ⟨w, hw⟩
  let : Unique W := { default := w₀, uniq := fun x => Subsingleton.elim x w₀ }
  have hto (x : S) : (w₀, x.val) ∈ relativeFamilyUnion T W := ⟨(), trivial, x.property⟩
  have hfrom (z : relativeFamilyUnion T W) : z.val.2 ∈ S := by
    obtain ⟨_, _, hz⟩ := z.property
    exact hz
  let e₀ : S ≃ₜ relativeFamilyUnion T W :=
    { toFun := fun x => ⟨(w₀, x.val), hto x⟩
      invFun := fun z => ⟨z.val.2, hfrom z⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro z
        apply Subtype.ext
        exact Prod.ext (Subsingleton.elim _ _) rfl
      continuous_toFun :=
        (continuous_const.prodMk continuous_subtype_val).subtype_mk hto
      continuous_invFun := (continuous_snd.comp continuous_subtype_val).subtype_mk hfrom }
  exact ⟨M.vertices, M.complex,
    ⟨e₀.trans (M.homeomorph.trans (Homeomorph.uniqueProd _ _))⟩⟩

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
