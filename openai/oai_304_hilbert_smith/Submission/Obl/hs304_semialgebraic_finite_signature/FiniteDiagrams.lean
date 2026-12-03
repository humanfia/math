import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_semialgebraic_finite_signature

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance finiteDiagramsDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance finiteDiagramsTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

variable {j : ℕ} {T : Geometry j}

/-- The laws needed of a signature on a finite collection of actual objects.
In the neutral case the collection contains the lagrangian object too. -/
structure SignatureLawsOn
    (O : Finset (TestCategory (TestSpace.sphere (2 * j + 3)).top))
    (σ : SemialgebraicForm T → ℤ) : Prop where
  isometry : ∀ (A B : SemialgebraicForm T), A.val.obj ∈ O → B.val.obj ∈ O →
    A.val.Isometry B.val → σ A = σ B
  orthogonal : ∀ (A B E : SemialgebraicForm T),
    A.val.obj ∈ O → B.val.obj ∈ O → E.val.obj ∈ O →
    A.val.IsOrthogonalSum B.val E.val → σ E = σ A + σ B
  opposite : ∀ (A B : SemialgebraicForm T), A.val.obj ∈ O → B.val.obj ∈ O →
    A.val.IsOpposite B.val → σ A + σ B = 0
  neutral : ∀ (A : SemialgebraicForm T) (L : A.val.Lagrangian),
    IsSemialgebraicObject T L.obj → A.val.obj ∈ O → L.obj ∈ O → σ A = 0

theorem SignatureLawsOn.mono
    {O P : Finset (TestCategory (TestSpace.sphere (2 * j + 3)).top)}
    {σ : SemialgebraicForm T → ℤ} (h : SignatureLawsOn O σ) (hPO : P ⊆ O) :
    SignatureLawsOn P σ where
  isometry A B hA hB e := h.isometry A B (hPO hA) (hPO hB) e
  orthogonal A B E hA hB hE e :=
    h.orthogonal A B E (hPO hA) (hPO hB) (hPO hE) e
  opposite A B hA hB e := h.opposite A B (hPO hA) (hPO hB) e
  neutral A L hL hA hLo := h.neutral A L hL (hPO hA) (hPO hLo)

theorem SignatureLawsOn.neg
    {O : Finset (TestCategory (TestSpace.sphere (2 * j + 3)).top)}
    {σ : SemialgebraicForm T → ℤ} (h : SignatureLawsOn O σ) :
    SignatureLawsOn O (fun A => -σ A) where
  isometry A B hA hB e := congrArg Neg.neg (h.isometry A B hA hB e)
  orthogonal A B E hA hB hE e := by
    rw [h.orthogonal A B E hA hB hE e, neg_add]
  opposite A B hA hB e := by
    rw [← neg_add, h.opposite A B hA hB e, neg_zero]
  neutral A L hL hA hLo := by
    rw [h.neutral A L hL hA hLo, neg_zero]

/-- An elementary relation has a finite collection of semialgebraic objects
on which the signature laws suffice. No elimination of a relation proof
into data is used. -/
theorem relation_has_finite_diagram
    {r : FreeAbelianGroup (SemialgebraicForm T)} (hr : SemialgebraicRelation T r) :
    ∃ O : Finset (TestCategory (TestSpace.sphere (2 * j + 3)).top),
      (∀ A ∈ O, IsSemialgebraicObject T A) ∧
      ∀ σ : SemialgebraicForm T → ℤ, SignatureLawsOn O σ →
        FreeAbelianGroup.lift σ r = 0 := by
  classical
  cases hr with
  | isometry A B e =>
      refine ⟨{A.val.obj, B.val.obj}, ?_, ?_⟩
      · intro C hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl
        · exact A.property
        · exact B.property
      · intro σ hσ
        simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
        exact hσ.isometry A B (by simp) (by simp) e
  | orthogonal A B E e =>
      refine ⟨{A.val.obj, B.val.obj, E.val.obj}, ?_, ?_⟩
      · intro C hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exact A.property
        · exact B.property
        · exact E.property
      · intro σ hσ
        simp only [map_sub, FreeAbelianGroup.lift_apply_of]
        rw [hσ.orthogonal A B E (by simp) (by simp) (by simp) e]
        omega
  | opposite A B e =>
      refine ⟨{A.val.obj, B.val.obj}, ?_, ?_⟩
      · intro C hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl
        · exact A.property
        · exact B.property
      · intro σ hσ
        simp only [map_add, FreeAbelianGroup.lift_apply_of]
        exact hσ.opposite A B (by simp) (by simp) e
  | neutral A L hL =>
      refine ⟨{A.val.obj, L.obj}, ?_, ?_⟩
      · intro C hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl
        · exact A.property
        · exact hL
      · intro σ hσ
        simp only [FreeAbelianGroup.lift_apply_of]
        exact hσ.neutral A L hL (by simp) (by simp)

/-- A finite relation list needs only finitely many objects, including all
lagrangian objects and the specified orientation object. -/
theorem relations_have_common_finite_diagram
    (h : SemialgebraicDuality T)
    (S : Finset (FreeAbelianGroup (SemialgebraicForm T)))
    (hS : ∀ r ∈ S, SemialgebraicRelation T r) :
    ∃ O : Finset (TestCategory (TestSpace.sphere (2 * j + 3)).top),
      T.orientation.obj ∈ O ∧
      (∀ A ∈ O, IsSemialgebraicObject T A) ∧
      ∀ σ : SemialgebraicForm T → ℤ, SignatureLawsOn O σ →
        ∀ r ∈ S, FreeAbelianGroup.lift σ r = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨{T.orientation.obj}, by simp, ?_, ?_⟩
      · intro A hA
        simpa only [Finset.mem_singleton.mp hA] using h.2
      · simp
  | @insert r S hrS ih =>
      obtain ⟨O, hu, hO, hkillO⟩ := ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))
      obtain ⟨P, hP, hkillP⟩ := relation_has_finite_diagram (hS r (Finset.mem_insert_self _ _))
      refine ⟨O ∪ P, Finset.mem_union_left _ hu, ?_, ?_⟩
      · intro A hA
        rcases Finset.mem_union.mp hA with hA | hA
        · exact hO A hA
        · exact hP A hA
      · intro σ hσ s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact hkillP σ (hσ.mono Finset.subset_union_right)
        · exact hkillO σ (hσ.mono Finset.subset_union_left) s hs

/-- The remaining geometric assertion, phrased independently of a particular
list of relations. A local signature may give either sign to the unit. -/
def FiniteObjectSignatures (T : Geometry j) (h : SemialgebraicDuality T) : Prop :=
  ∀ O : Finset (TestCategory (TestSpace.sphere (2 * j + 3)).top),
    T.orientation.obj ∈ O → (∀ A ∈ O, IsSemialgebraicObject T A) →
    ∃ σ : SemialgebraicForm T → ℤ,
      (σ (semialgebraicUnitForm T h) = 1 ∨ σ (semialgebraicUnitForm T h) = -1) ∧
      SignatureLawsOn O σ

/-- Sign normalization and finite diagram extraction give exactly the frozen
finite-relation assertion. -/
theorem finiteSignatureTests_of_finiteObjectSignatures
    (h : SemialgebraicDuality T) (hlocal : FiniteObjectSignatures T h) :
    FiniteSignatureTests T h := by
  intro S hS
  obtain ⟨O, hu, hO, hkill⟩ := relations_have_common_finite_diagram h S hS
  obtain ⟨σ, hunit, hσ⟩ := hlocal O hu hO
  rcases hunit with hunit | hunit
  · exact ⟨σ, hunit, hkill σ hσ⟩
  · refine ⟨fun A => -σ A, ?_, hkill _ hσ.neg⟩
    simp [hunit]

end

end Submission.Obl.hs304_semialgebraic_finite_signature
