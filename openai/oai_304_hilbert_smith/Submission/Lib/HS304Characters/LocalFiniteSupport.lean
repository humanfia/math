import Submission.Lib.HS304Characters.Basic

/-!
Adapted from: here:o028

# Local finite character support without global compactness

Over an invariant open set, a locally constant section need not have globally
finite character support. Around each compact p-adic orbit it does have one
uniform finite cyclic quotient. This is the local finiteness needed to pass
from functions on orbits to the sheaf direct sum in Lemma 6.1.
-/

namespace Submission.Lib.HS304Characters

open Set

/-- Every orbit has an invariant open neighborhood on which a locally
constant function is fixed by a single open subgroup. The space itself need
not be compact. -/
theorem exists_invariant_open_subgroup_fixing {p : ℕ} [Fact p.Prime]
    {X A : Type*} [TopologicalSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]
    {f : X → A} (hf : IsLocallyConstant f) (x : X) :
    ∃ (k : ℕ) (U : Set X), IsOpen U ∧ x ∈ U ∧
      (∀ (b : PadicInt p) (y : X), y ∈ U → b +ᵥ y ∈ U) ∧
      ∀ (a : PadicInt p) (y : X), y ∈ U →
        f (((p : PadicInt p) ^ k * a) +ᵥ y) = f y := by
  have horbit : IsLocallyConstant (fun b : PadicInt p => f (b +ᵥ x)) :=
    hf.comp_continuous (continuous_id.vadd continuous_const)
  obtain ⟨k, hk⟩ := exists_pow_forall_vadd_eq (p := p) horbit
  let E : Set ((PadicInt p × PadicInt p) × X) :=
    {z | f (((p : PadicInt p) ^ k * z.1.1) +ᵥ (z.1.2 +ᵥ z.2)) =
      f (z.1.2 +ᵥ z.2)}
  have hE : IsOpen E := by
    have hpair : IsLocallyConstant
        (fun z : (PadicInt p × PadicInt p) × X =>
          (f (((p : PadicInt p) ^ k * z.1.1) +ᵥ (z.1.2 +ᵥ z.2)),
            f (z.1.2 +ᵥ z.2))) :=
      (hf.comp_continuous (by fun_prop)).prodMk
        (hf.comp_continuous (by fun_prop))
    exact hpair {z : A × A | z.1 = z.2}
  let U : Set X := {y | ∀ (a b : PadicInt p),
    f (((p : PadicInt p) ^ k * a) +ᵥ (b +ᵥ y)) = f (b +ᵥ y)}
  have hU : IsOpen U := by
    have hclosed : IsClosed (Prod.snd '' Eᶜ) :=
      isClosedMap_snd_of_compactSpace _ hE.isClosed_compl
    have heq : U = (Prod.snd '' Eᶜ)ᶜ := by
      ext y
      change (∀ (a b : PadicInt p),
        f (((p : PadicInt p) ^ k * a) +ᵥ (b +ᵥ y)) = f (b +ᵥ y)) ↔
          y ∉ Prod.snd '' Eᶜ
      constructor
      · intro hy
        rintro ⟨⟨⟨a, b⟩, z⟩, hz, hzy⟩
        change z = y at hzy
        subst z
        exact hz (hy a b)
      · intro hy a b
        by_contra hab
        exact hy ⟨((a, b), y), hab, rfl⟩
    rw [heq]
    exact hclosed.isOpen_compl
  refine ⟨k, U, hU, ?_, ?_, ?_⟩
  · intro a b
    simpa only [vadd_eq_add, vadd_vadd] using hk a b
  · intro b y hy a c
    simpa only [vadd_vadd, add_assoc] using hy a (c + b)
  · intro a y hy
    simpa only [zero_vadd] using hy a 0

end Submission.Lib.HS304Characters
