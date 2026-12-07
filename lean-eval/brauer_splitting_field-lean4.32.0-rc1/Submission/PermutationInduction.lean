import Submission.IndBaseChange
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RepresentationTheory.FiniteIndex

namespace Submission.Helpers

open scoped MonoidAlgebra TensorProduct

noncomputable section

section PermutationCharacter

variable {K G X : Type}
variable [Field K] [Group G] [Fintype X] [MulAction G X]

/-- The trace of a permutation representation is the number of fixed points. -/
theorem character_ofMulAction_eq_fixedPoints_ncard
    (g : G) :
    (Representation.ofMulAction K G X).character g =
      (Function.fixedPoints (g • · : X → X)).ncard := by
  classical
  rw [Representation.character]
  rw [LinearMap.trace_eq_matrix_trace K
    (MonoidAlgebra.basis X K)]
  rw [Matrix.trace]
  have hdiag (x : X) :
      (LinearMap.toMatrix (MonoidAlgebra.basis X K) (MonoidAlgebra.basis X K)
        ((Representation.ofMulAction K G X) g)) x x =
        (MonoidAlgebra.single (g • x) 1 : K[X]).coeff x := by
    rw [LinearMap.toMatrix_apply]
    change (((Representation.ofMulAction K G X) g
      (MonoidAlgebra.single x 1)).coeff x) = _
    rw [Representation.ofMulAction_single]
  calc
    ∑ x, (LinearMap.toMatrix (MonoidAlgebra.basis X K)
      (MonoidAlgebra.basis X K)
      ((Representation.ofMulAction K G X) g)) x x =
        ∑ x, (MonoidAlgebra.single (g • x) 1 : K[X]).coeff x := by
      apply Finset.sum_congr rfl
      intro x _
      exact hdiag x
    _ =
        ∑ x, if g • x = x then (1 : K) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    _ = ((Finset.univ.filter fun x => g • x = x).card : K) := by
      rw [Finset.sum_boole]
    _ = (Function.fixedPoints (g • · : X → X)).ncard := by
      have hcard :
          (Finset.univ.filter fun x : X => g • x = x).card =
            (Function.fixedPoints (g • · : X → X)).ncard := by
        rw [Set.ncard_eq_toFinset_card]
        apply congrArg Finset.card
        ext x
        simp [Function.fixedPoints, Function.IsFixedPt]
      exact congrArg (fun n : ℕ => (n : K)) hcard

end PermutationCharacter

section RightCosets

variable {G : Type} [Group G]

/-- Right cosets, used with the right-translation convention built into
induced representations. -/
abbrev RightCoset (H : Subgroup G) :=
  Quotient (QuotientGroup.rightRel H)

namespace RightCoset

variable (H : Subgroup G)

/-- The right coset represented by an element of the ambient group. -/
def mk (x : G) : RightCoset H :=
  Quotient.mk'' x

/-- Right translation by the inverse gives a left group action on right
cosets.  This is the convention used by `Representation.ind`. -/
def smul (g : G) (q : RightCoset H) : RightCoset H :=
  Quotient.liftOn' q (fun x => mk H (x * g⁻¹)) fun x y hxy => by
    apply Quotient.sound'
    rw [QuotientGroup.rightRel_apply] at hxy ⊢
    simpa [mul_assoc] using hxy

instance : SMul G (RightCoset H) :=
  ⟨smul H⟩

@[simp]
theorem smul_mk (g x : G) :
    g • mk H x = mk H (x * g⁻¹) :=
  rfl

@[simp]
theorem mk_subgroup_mul (s : H) (x : G) :
    mk H (s * x) = mk H x := by
  apply Quotient.sound'
  rw [QuotientGroup.rightRel_apply]
  simp [mul_inv_rev]

instance : MulAction G (RightCoset H) where
  one_smul q := by
    induction q using Quotient.inductionOn' with
    | _ x =>
        change Quotient.mk'' (x * (1 : G)⁻¹) = Quotient.mk'' x
        rw [inv_one, mul_one]
  mul_smul g h q := by
    induction q using Quotient.inductionOn' with
    | _ x =>
        change Quotient.mk'' (x * (g * h)⁻¹) =
          Quotient.mk'' ((x * h⁻¹) * g⁻¹)
        congr 1
        rw [mul_inv_rev, mul_assoc]

end RightCoset

variable [Fintype G]

noncomputable instance (H : Subgroup G) : Fintype (RightCoset H) :=
  Fintype.ofFinite _

/-- The permutation representation on the right cosets of a subgroup. -/
noncomputable def cosetRepresentation
    (K : Type) [Field K] (H : Subgroup G) :
    Representation K G K[RightCoset H] :=
  Representation.ofMulAction K G (RightCoset H)

/-- The mark of a subgroup at an element: the number of right cosets fixed
by that element. -/
def cosetMark (H : Subgroup G) (g : G) : ℕ :=
  (Function.fixedPoints (g • · : RightCoset H → RightCoset H)).ncard

@[simp]
theorem cosetRepresentation_character
    (K : Type) [Field K] (H : Subgroup G) (g : G) :
    (cosetRepresentation K H).character g = (cosetMark H g : K) :=
  character_ofMulAction_eq_fixedPoints_ncard g

end RightCosets

section InducedTrivial

variable {K G : Type} [Field K] [Group G] [Fintype G]
variable (H : Subgroup G)

/-- Coinduction of the trivial representation, written as its invariant
function space. -/
abbrev TrivialCoindV :=
  Representation.coindV H.subtype (Representation.trivial K H K)

/-- A coinduced trivial function is exactly a function on right cosets. -/
noncomputable def coindTrivialCosetFunLinearEquiv :
    TrivialCoindV (K := K) H ≃ₗ[K] (RightCoset H → K) where
  toFun f q :=
    Quotient.liftOn' q f.1 fun x y hxy => by
      rw [QuotientGroup.rightRel_apply] at hxy
      let s : H := ⟨y * x⁻¹, hxy⟩
      have hy : (s : G) * x = y := by
        dsimp [s]
        simp
      calc
        f.1 x = (Representation.trivial K H K) s (f.1 x) := by simp
        _ = f.1 ((s : G) * x) := (f.2 s x).symm
        _ = f.1 y := congrArg f.1 hy
  invFun F :=
    ⟨fun g => F (RightCoset.mk H g), fun s g => by
      exact congrArg F (RightCoset.mk_subgroup_mul H s g)⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    rfl
  right_inv F := by
    funext q
    induction q using Quotient.inductionOn' with
    | _ g => rfl
  map_add' f₁ f₂ := by
    funext q
    induction q using Quotient.inductionOn' with
    | _ g => rfl
  map_smul' c f := by
    funext q
    induction q using Quotient.inductionOn' with
    | _ g => rfl

/-- The same equivalence in the finitely-supported model used by permutation
representations. -/
noncomputable def coindTrivialCosetLinearEquiv :
    TrivialCoindV (K := K) H ≃ₗ[K] K[RightCoset H] :=
  (coindTrivialCosetFunLinearEquiv (K := K) H).trans
    ((Finsupp.linearEquivFunOnFinite K K (RightCoset H)).symm.trans
      (MonoidAlgebra.coeffLinearEquiv K).symm)

@[simp]
theorem coindTrivialCosetLinearEquiv_apply_mk
    (f : TrivialCoindV (K := K) H) (g : G) :
    (coindTrivialCosetLinearEquiv (K := K) H f).coeff
        (RightCoset.mk H g) =
      f.1 g := by
  rfl

@[simp]
theorem coindTrivialCosetLinearEquiv_coind_apply_mk
    (g x : G) (f : TrivialCoindV (K := K) H) :
    (coindTrivialCosetLinearEquiv (K := K) H
        ((Representation.coind H.subtype
          (Representation.trivial K H K)) g f)).coeff
        (RightCoset.mk H x) =
      f.1 (x * g) := by
  rfl

omit [Fintype G] in
@[simp]
theorem cosetRepresentation_apply_mk
    (g x : G) (f : K[RightCoset H]) :
    (cosetRepresentation K H g f).coeff (RightCoset.mk H x) =
      f.coeff (RightCoset.mk H (x * g)) := by
  simp [cosetRepresentation, Representation.coeff_ofMulAction]

/-- Coinduction of the trivial subgroup representation is the right-coset
permutation module. -/
noncomputable def coindTrivialEquivCosetRepresentation :
    (Representation.coind H.subtype
      (Representation.trivial K H K)).Equiv
      (cosetRepresentation K H) := by
  apply Representation.Equiv.mk
    (coindTrivialCosetLinearEquiv (K := K) H)
  intro g
  apply LinearMap.ext
  intro f
  ext q
  induction q using Quotient.inductionOn' with
  | _ x =>
      change
        (coindTrivialCosetLinearEquiv (K := K) H
            ((Representation.coind H.subtype
              (Representation.trivial K H K)) g f)
            ).coeff (RightCoset.mk H x) =
          (cosetRepresentation K H g
            (coindTrivialCosetLinearEquiv (K := K) H f)).coeff
            (RightCoset.mk H x)
      calc
        (coindTrivialCosetLinearEquiv (K := K) H
            ((Representation.coind H.subtype
              (Representation.trivial K H K)) g f)
            ).coeff (RightCoset.mk H x) =
            f.1 (x * g) :=
          coindTrivialCosetLinearEquiv_coind_apply_mk H g x f
        _ = (coindTrivialCosetLinearEquiv (K := K) H f).coeff
            (RightCoset.mk H (x * g)) :=
          (coindTrivialCosetLinearEquiv_apply_mk H f (x * g)).symm
        _ = (cosetRepresentation K H g
            (coindTrivialCosetLinearEquiv (K := K) H f)).coeff
            (RightCoset.mk H x) :=
          (cosetRepresentation_apply_mk H g x
            (coindTrivialCosetLinearEquiv (K := K) H f)).symm

/-- Induction of the trivial subgroup representation is the right-coset
permutation module. -/
noncomputable def indTrivialEquivCosetRepresentation :
    (Representation.ind H.subtype
      (Representation.trivial K H K)).Equiv
      (cosetRepresentation K H) := by
  classical
  exact
    (Representation.equivOfIso
      (Rep.indCoindIso
        (Rep.of (Representation.trivial K H K)))).trans
      (coindTrivialEquivCosetRepresentation (K := K) H)

theorem indTrivial_character (g : G) :
    (Representation.ind H.subtype
      (Representation.trivial K H K)).character g =
      (cosetMark H g : K) := by
  calc
    (Representation.ind H.subtype
      (Representation.trivial K H K)).character g =
        (cosetRepresentation K H).character g :=
      congrFun
        (Representation.char_iso
          (indTrivialEquivCosetRepresentation (K := K) H)) g
    _ = (cosetMark H g : K) := cosetRepresentation_character K H g

end InducedTrivial

section ProjectionFormula

variable {K G V : Type}
variable [Field K] [Group G] [Fintype G]
variable [AddCommGroup V] [Module K V]
variable (rho : Representation K G V) (H : Subgroup G)

/-- The coinduced carrier of the restriction of `rho` to `H`. -/
abbrev RestrictedCoindV :=
  Representation.coindV H.subtype (rho.comp H.subtype)

/-- A section of the coset bundle is sent to the corresponding equivariant
function on the ambient group. -/
noncomputable def cosetSectionsToCoind :
    (RightCoset H →₀ V) →ₗ[K] RestrictedCoindV rho H where
  toFun u :=
    ⟨fun x => rho x (u (RightCoset.mk H x)), fun s x => by
      change
        rho ((s : G) * x)
            (u (RightCoset.mk H ((s : G) * x))) =
          rho (s : G) (rho x (u (RightCoset.mk H x)))
      rw [RightCoset.mk_subgroup_mul, map_mul]
      rfl⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    simp
  map_smul' c u := by
    apply Subtype.ext
    funext x
    simp

/-- Untwist a coinduced section at a right coset. -/
noncomputable def coindToCosetSectionsFun
    (f : RestrictedCoindV rho H) (q : RightCoset H) : V :=
  Quotient.liftOn' q
    (fun x => rho x⁻¹ (f.1 x))
    fun x y hxy => by
      rw [QuotientGroup.rightRel_apply] at hxy
      let s : H := ⟨y * x⁻¹, hxy⟩
      have hy : (s : G) * x = y := by
        dsimp [s]
        simp
      have hs :
          f.1 ((s : G) * x) = rho (s : G) (f.1 x) := by
        exact f.2 s x
      rw [← hy]
      rw [mul_inv_rev, hs, map_mul]
      rw [← Module.End.mul_apply, mul_assoc, ← map_mul]
      simp

omit [Fintype G] in
@[simp]
theorem coindToCosetSectionsFun_mk
    (f : RestrictedCoindV rho H) (x : G) :
    coindToCosetSectionsFun rho H f (RightCoset.mk H x) =
      rho x⁻¹ (f.1 x) :=
  rfl

theorem cosetSectionsToCoind_bijective :
    Function.Bijective (cosetSectionsToCoind rho H) := by
  constructor
  · intro u v huv
    apply Finsupp.ext
    intro q
    induction q using Quotient.inductionOn' with
    | _ x =>
        apply (rho.apply_bijective x).1
        exact congrArg (fun f : RestrictedCoindV rho H => f.1 x) huv
  · intro f
    let u : RightCoset H →₀ V :=
      (Finsupp.linearEquivFunOnFinite K V (RightCoset H)).symm
        (coindToCosetSectionsFun rho H f)
    refine ⟨u, ?_⟩
    apply Subtype.ext
    funext x
    change rho x (u (RightCoset.mk H x)) = f.1 x
    have hu :
        u (RightCoset.mk H x) =
          coindToCosetSectionsFun rho H f (RightCoset.mk H x) :=
      congrFun
        ((Finsupp.linearEquivFunOnFinite K V (RightCoset H)).apply_symm_apply
          (coindToCosetSectionsFun rho H f))
        (RightCoset.mk H x)
    rw [hu, coindToCosetSectionsFun_mk]
    rw [← Module.End.mul_apply, ← map_mul]
    simp

/-- Coset sections are linearly equivalent to coinduction of the restricted
representation. -/
noncomputable def cosetSectionsCoindLinearEquiv :
    (RightCoset H →₀ V) ≃ₗ[K] RestrictedCoindV rho H :=
  LinearEquiv.ofBijective (cosetSectionsToCoind rho H)
    (cosetSectionsToCoind_bijective rho H)

/-- Tensoring with the coset permutation carrier produces coinduction of the
restricted carrier. -/
noncomputable def tensorCosetCoindLinearEquiv :
    (V ⊗[K] K[RightCoset H]) ≃ₗ[K] RestrictedCoindV rho H :=
  by
    classical
    exact
      (TensorProduct.congr (LinearEquiv.refl K V)
        (MonoidAlgebra.coeffLinearEquiv K)).trans
      ((TensorProduct.finsuppScalarRight K K V (RightCoset H)).trans
        (cosetSectionsCoindLinearEquiv rho H)
      )

@[simp]
theorem tensorCosetCoindLinearEquiv_tmul_apply
    (v : V) (p : K[RightCoset H]) (x : G) :
    (tensorCosetCoindLinearEquiv rho H (v ⊗ₜ[K] p)).1 x =
      rho x (p.coeff (RightCoset.mk H x) • v) := by
  classical
  simp only [tensorCosetCoindLinearEquiv, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  change
    rho x
        ((TensorProduct.finsuppScalarRight K K V (RightCoset H)
          (v ⊗ₜ[K] p.coeff)) (RightCoset.mk H x)) =
      rho x (p.coeff (RightCoset.mk H x) • v)
  rw [TensorProduct.finsuppScalarRight_apply_tmul_apply]

omit [Fintype G] in
@[simp]
theorem restrictedCoind_apply
    (g x : G) (f : RestrictedCoindV rho H) :
    ((Representation.coind H.subtype (rho.comp H.subtype)) g f).1 x =
      f.1 (x * g) :=
  rfl

/-- The projection formula in the coinduced model. -/
noncomputable def tensorCosetEquivCoindRestriction :
    (rho.tprod (cosetRepresentation K H)).Equiv
      (Representation.coind H.subtype (rho.comp H.subtype)) := by
  apply Representation.Equiv.mk (tensorCosetCoindLinearEquiv rho H)
  intro g
  apply TensorProduct.ext'
  intro v p
  apply Subtype.ext
  funext x
  change
    (tensorCosetCoindLinearEquiv rho H
      ((rho.tprod (cosetRepresentation K H)) g (v ⊗ₜ[K] p))).1 x =
      ((Representation.coind H.subtype (rho.comp H.subtype)) g
        (tensorCosetCoindLinearEquiv rho H (v ⊗ₜ[K] p))).1 x
  rw [Representation.tprod_apply, TensorProduct.map_tmul,
    tensorCosetCoindLinearEquiv_tmul_apply,
    cosetRepresentation_apply_mk, restrictedCoind_apply,
    tensorCosetCoindLinearEquiv_tmul_apply]
  rw [map_smul, ← Module.End.mul_apply, ← map_mul]
  exact ((rho (x * g)).map_smul
    (p.coeff (RightCoset.mk H (x * g))) v).symm

/-- Projection formula: tensoring by the right-coset permutation module is
induction of the subgroup restriction. -/
noncomputable def tensorCosetEquivIndRestriction :
    (rho.tprod (cosetRepresentation K H)).Equiv
      (Representation.ind H.subtype (rho.comp H.subtype)) := by
  classical
  exact
    (tensorCosetEquivCoindRestriction rho H).trans
      (Representation.equivOfIso
        (Rep.indCoindIso
          (Rep.of (rho.comp H.subtype)))).symm

end ProjectionFormula

section ProjectionDescent

variable {K L G V : Type}
variable [Field K] [Field L] [Group G] [Fintype G]
variable [AddCommGroup V] [Module L V]

/-- If the restriction to a subgroup descends, then tensoring with the
corresponding coset permutation representation descends. -/
theorem Descends.tprod_cosetRepresentation
    (fieldMap : K →+* L) (rho : Representation L G V)
    (H : Subgroup G)
    (hres : Descends fieldMap (rho.comp H.subtype)) :
    Descends fieldMap (rho.tprod (cosetRepresentation L H)) := by
  have hind :
      Descends fieldMap
        (Representation.ind H.subtype (rho.comp H.subtype)) :=
    Descends.ind fieldMap H.subtype (rho.comp H.subtype) hres
  let e := (tensorCosetEquivIndRestriction rho H).symm
  exact Descends.of_equiv fieldMap
    (Representation.ind H.subtype (rho.comp H.subtype))
    (rho.tprod (cosetRepresentation L H))
    e.toLinearEquiv
    (fun g v =>
      LinearMap.congr_fun
        (e.toIntertwiningMap.isIntertwining' g) v)
    hind

variable [FiniteDimensional L V]

theorem tprod_cosetRepresentation_character
    (rho : Representation L G V) (H : Subgroup G) (g : G) :
    (rho.tprod (cosetRepresentation L H)).character g =
      rho.character g * (cosetMark H g : L) := by
  rw [congrFun (Representation.char_tensor rho
    (cosetRepresentation L H)) g]
  change rho.character g * (cosetRepresentation L H).character g =
    rho.character g * (cosetMark H g : L)
  rw [cosetRepresentation_character]

end ProjectionDescent

end

end Submission.Helpers
