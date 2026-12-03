import Submission.Lib.HS304Characters.Basic

/-!
Adapted from: here:o028

# The algebraic character direct sum

The representation on locally constant functions is an algebraic direct sum
of its p-primary character eigenspaces. Compactness is used only to obtain
finite character support for each function; no bound is imposed on the
number of characters in the entire representation.
-/

namespace Submission.Lib.HS304Characters

open scoped BigOperators

/-- The character set occurring in the compact p-adic orbit representation. -/
noncomputable abbrev PrimaryCircle (p : ℕ) := CommGroup.primaryComponent Circle p

noncomputable local instance {p : ℕ} : DecidableEq (PrimaryCircle p) := Classical.decEq _

/-- The standard finite cyclic characters as p-primary circle elements. -/
noncomputable def finiteRoot {p : ℕ} [Fact p.Prime] (k : ℕ)
    (i : ZMod (p ^ k)) : PrimaryCircle p :=
  ⟨ZMod.toCircle i, k, by
    rw [← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]⟩

/-- Translation on locally constant coefficient functions, as a linear map. -/
noncomputable def translateLinear {p : ℕ} [Fact p.Prime]
    {X : Type*} [TopologicalSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]
    (a : PadicInt p) : Module.End ℂ (LocallyConstant X ℂ) where
  toFun f := ⟨fun x => f (a +ᵥ x),
    f.isLocallyConstant.comp_continuous (continuous_const.vadd continuous_id)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The eigenspace of the unit translate indexed by a p-primary root. -/
noncomputable def characterEigenspace {p : ℕ} [Fact p.Prime]
    {X : Type*} [TopologicalSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]
    (zeta : PrimaryCircle p) : Submodule ℂ (LocallyConstant X ℂ) :=
  (translateLinear (X := X) (1 : PadicInt p)).eigenspace ((zeta : Circle) : ℂ)

/-- Distinct roots index linearly independent eigenspaces. -/
theorem characterEigenspaces_independent {p : ℕ} [Fact p.Prime]
    {X : Type*} [TopologicalSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X] :
    iSupIndep (characterEigenspace (p := p) (X := X)) := by
  apply (translateLinear (X := X) (1 : PadicInt p)).eigenspaces_iSupIndep.comp
  intro zeta eta h
  exact Subtype.ext (Subtype.ext h)

/-- Every locally constant function belongs to the sum of the p-primary
character eigenspaces. -/
theorem characterEigenspaces_iSup_eq_top {p : ℕ} [Fact p.Prime]
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X] :
    (⨆ zeta : PrimaryCircle p, characterEigenspace (X := X) zeta) = ⊤ := by
  apply top_unique
  intro f _
  obtain ⟨k, F, hsum, hF⟩ := exists_finite_character_decomposition (p := p) f
  have hmem (i : ZMod (p ^ k)) :
      F i ∈ characterEigenspace (X := X) (finiteRoot k i) := by
    rw [characterEigenspace, Module.End.mem_eigenspace_iff]
    ext x
    change F i ((1 : PadicInt p) +ᵥ x) =
      ((finiteRoot k i : Circle) : ℂ) * F i x
    simpa only [padicCharacter, AddChar.coe_mk, map_one, mul_one,
      finiteRoot, ZMod.stdAddChar_apply] using hF i 1 x
  have heq : (∑ i, F i) = f := by
    ext x
    calc
      (∑ i, F i) x = ∑ i, F i x :=
        map_sum (LocallyConstant.evalAddMonoidHom x) _ _
      _ = f x := hsum x
  rw [← heq]
  exact Submodule.sum_mem _ (fun i _ => Submodule.mem_iSup_of_mem (finiteRoot k i) (hmem i))

/-- The character decomposition is an actual algebraic direct sum. -/
theorem characterEigenspaces_isInternal {p : ℕ} [Fact p.Prime]
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X] :
    DirectSum.IsInternal (characterEigenspace (p := p) (X := X)) := by
  classical
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    characterEigenspaces_independent characterEigenspaces_iSup_eq_top

end Submission.Lib.HS304Characters
