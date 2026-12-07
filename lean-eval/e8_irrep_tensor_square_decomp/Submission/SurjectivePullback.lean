import Submission.LieIsotypicCertificate

namespace Submission.SurjectivePullback

noncomputable section

variable {R L₁ L₂ M : Type*} [CommRing R]
  [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
  [AddCommGroup M] [Module R M] [LieRingModule L₂ M]
  (f : L₁ →ₗ⁅R⁆ L₂)

abbrev PullbackSubmodule (M : Type*) [AddCommGroup M] [Module R M]
    [LieRingModule L₂ M] :=
  @LieSubmodule R L₁ M _ _ _ _
    (LieRingModule.compLieHom (R := R) (L₁ := L₁) (L₂ := L₂) M f)

/-- Restrict a submodule along a Lie hom. -/
def restrictSubmodule (S : LieSubmodule R L₂ M) : PullbackSubmodule f M := by
  letI : LieRingModule L₁ M :=
    LieRingModule.compLieHom (R := R) (L₁ := L₁) (L₂ := L₂) M f
  exact
    { __ := S.toSubmodule
      lie_mem := by
        intro x m hm
        exact S.lie_mem (x := f x) hm }

/-- For a surjective Lie hom, every submodule of the pullback action is already
a submodule for the original action. -/
def extendSubmodule (hf : Function.Surjective f)
    (S : PullbackSubmodule f M) : LieSubmodule R L₂ M := by
  letI : LieRingModule L₁ M :=
    LieRingModule.compLieHom (R := R) (L₁ := L₁) (L₂ := L₂) M f
  exact
    { __ := S.toSubmodule
      lie_mem := by
        intro x m hm
        obtain ⟨y, rfl⟩ := hf x
        exact S.lie_mem (x := y) hm }

/-- Pullback along a surjective Lie hom does not change the submodule lattice. -/
def submoduleOrderIso (hf : Function.Surjective f) :
    PullbackSubmodule f M ≃o LieSubmodule R L₂ M where
  toFun := extendSubmodule f hf
  invFun := restrictSubmodule f
  left_inv S := by
    letI : LieRingModule L₁ M :=
      LieRingModule.compLieHom (R := R) (L₁ := L₁) (L₂ := L₂) M f
    apply LieSubmodule.toSubmodule_injective
    rfl
  right_inv S := by
    apply LieSubmodule.toSubmodule_injective
    rfl
  map_rel_iff' := by
    intro S T
    rfl

theorem isIrreducible_iff (hf : Function.Surjective f) :
    @LieModule.IsIrreducible R L₁ M _ _ _ _
        (LieRingModule.compLieHom (R := R) (L₁ := L₁) (L₂ := L₂) M f) ↔
      LieModule.IsIrreducible R L₂ M :=
  (submoduleOrderIso f hf).isSimpleOrder_iff

variable {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule L₂ N]

abbrev PullbackEquiv (M N : Type*) [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [LieRingModule L₂ M] [LieRingModule L₂ N] :=
  @LieModuleEquiv R L₁ M N _ _ _ _ _ _
    (LieRingModule.compLieHom (R := R) (L₁ := L₁) (L₂ := L₂) M f)
    (LieRingModule.compLieHom (R := R) (L₁ := L₁) (L₂ := L₂) N f)

/-- An equivalence for the original action is an equivalence for the pullback. -/
def restrictEquiv (e : M ≃ₗ⁅R,L₂⁆ N) : PullbackEquiv f M N := by
  letI : LieRingModule L₁ M :=
    LieRingModule.compLieHom (R := R) (L₁ := L₁) (L₂ := L₂) M f
  letI : LieRingModule L₁ N :=
    LieRingModule.compLieHom (R := R) (L₁ := L₁) (L₂ := L₂) N f
  exact
    { e.toLinearEquiv with
      map_lie' := by
        intro x m
        exact e.map_lie (f x) m }

/-- Along a surjective Lie hom, every equivalence for the pullback action is
already an equivalence for the original action. -/
def extendEquiv (hf : Function.Surjective f) (e : PullbackEquiv f M N) :
    M ≃ₗ⁅R,L₂⁆ N := by
  letI : LieRingModule L₁ M :=
    LieRingModule.compLieHom (R := R) (L₁ := L₁) (L₂ := L₂) M f
  letI : LieRingModule L₁ N :=
    LieRingModule.compLieHom (R := R) (L₁ := L₁) (L₂ := L₂) N f
  exact
    { e.toLinearEquiv with
      map_lie' := by
        intro x m
        obtain ⟨y, rfl⟩ := hf x
        exact e.map_lie y m }

theorem nonempty_equiv_iff (hf : Function.Surjective f) :
    Nonempty (PullbackEquiv f M N) ↔ Nonempty (M ≃ₗ⁅R,L₂⁆ N) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨extendEquiv f hf e⟩
  · rintro ⟨e⟩
    exact ⟨restrictEquiv f e⟩

open LeanEval.RepresentationTheory

variable [LieModule R L₂ M]

/-- A concrete irreducible decomposition remains a decomposition with the same
isomorphism labels after pullback along a surjective Lie hom. -/
theorem ncard_eq_fin_of_surjective {J : Type*} (hf : Function.Surjective f)
    (n : Nat) (S : J → LieSubmodule R L₂ M)
    (irreducible : ∀ j, LieModule.IsIrreducible R L₂ (S j))
    (span : sSup (Set.range S) = ⊤)
    (label : J → Fin n) (representative : Fin n → J)
    (label_representative : ∀ i, label (representative i) = i)
    (classify : ∀ j k, Nonempty (S j ≃ₗ⁅R,L₂⁆ S k) ↔ label j = label k) :
    letI : LieRingModule L₁ M :=
      LieRingModule.compLieHom (R := R) (L₁ := L₁) (L₂ := L₂) M f
    letI : LieModule R L₁ M := LieModule.compLieHom M f
    (isotypicComponents (UniversalEnvelopingAlgebra R L₁) M).ncard = n := by
  letI : LieRingModule L₁ M :=
    LieRingModule.compLieHom (R := R) (L₁ := L₁) (L₂ := L₂) M f
  letI : LieModule R L₁ M := LieModule.compLieHom M f
  let e := (submoduleOrderIso (M := M) f hf).symm
  let T : J → LieSubmodule R L₁ M := fun j => e (S j)
  have irreducibleT (j : J) : LieModule.IsIrreducible R L₁ (T j) := by
    exact (isIrreducible_iff (M := S j) f hf).mpr (irreducible j)
  have spanT : sSup (Set.range T) = ⊤ := by
    rw [sSup_range]
    calc
      ⨆ j, T j = e (⨆ j, S j) := (e.map_iSup S).symm
      _ = e (sSup (Set.range S)) := by rw [sSup_range]
      _ = e ⊤ := by rw [span]
      _ = ⊤ := e.map_top
  have classifyT (j k : J) :
      Nonempty (T j ≃ₗ⁅R,L₁⁆ T k) ↔ label j = label k := by
    rw [← classify j k]
    exact nonempty_equiv_iff (M := S j) (N := S k) f hf
  exact Submission.LieIsotypicCertificate.ncard_eq_fin n T irreducibleT spanT label
    representative label_representative classifyT

end

end Submission.SurjectivePullback
