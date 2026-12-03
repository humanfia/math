-- Adapted from this LOT tree, obligation o073, session x0244, commit 0b467d1,
-- Submission/Obl/hs304_acyclic_simply_connected_map_fiber_torsion/PermutationCoinvariants.lean.
-- These helpers had not been accepted into lib when adapted.
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit false

namespace Submission.Obl.hs304_locally_finite_cover_rational_homology
namespace PermutationCoinvariants

open Representation

noncomputable section

variable (k G A : Type*) [CommRing k] [Monoid G] [MulAction G A]

/-- The permutation representation on finitely supported coefficients. -/
def permutation : Representation k G (A →₀ k) where
  toFun g := Finsupp.lmapDomain k k (g • ·)
  map_one' := by
    apply Finsupp.lhom_ext
    intro a r
    simp
  map_mul' g h := by
    apply Finsupp.lhom_ext
    intro a r
    simp [mul_smul]

@[simp] theorem permutation_single (g : G) (a : A) (r : k) :
    permutation k G A g (Finsupp.single a r) = Finsupp.single (g • a) r := by
  simp [permutation]

variable {k G A} {B : Type*}

/-- The chain map induced by an invariant map of indexing sets. -/
def descent (p : A → B) (hp : ∀ (g : G) (a : A), p (g • a) = p a) :
    Coinvariants (permutation k G A) →ₗ[k] (B →₀ k) :=
  Coinvariants.lift _ (Finsupp.lmapDomain k k p) fun g => by
    apply Finsupp.lhom_ext
    intro a r
    simp [hp]

@[simp] theorem descent_mk_single (p : A → B)
    (hp : ∀ (g : G) (a : A), p (g • a) = p a) (a : A) (r : k) :
    descent p hp (Coinvariants.mk (permutation k G A) (Finsupp.single a r)) =
      Finsupp.single (p a) r := by
  simp [descent]

/-- Coinvariants of a permutation module are the free module on its orbit set.
The hypotheses identify `B` with that orbit set without choosing a quotient type. -/
def equivalence (p : A → B) (hp : ∀ (g : G) (a : A), p (g • a) = p a)
    (hs : Function.Surjective p)
    (hf : ∀ (a a' : A), p a = p a' → ∃ g : G, g • a = a') :
    Coinvariants (permutation k G A) ≃ₗ[k] (B →₀ k) := by
  let s : B → A := fun b => (hs b).choose
  have hps (b : B) : p (s b) = b := (hs b).choose_spec
  let inv : (B →₀ k) →ₗ[k] Coinvariants (permutation k G A) :=
    Finsupp.linearCombination k
      (fun b => Coinvariants.mk (permutation k G A) (Finsupp.single (s b) 1))
  have hi (b : B) (r : k) :
      inv (Finsupp.single b r) =
        Coinvariants.mk (permutation k G A) (Finsupp.single (s b) r) := by
    simp [inv, Finsupp.linearCombination_single, ← map_smul]
  refine LinearEquiv.ofLinearMap (descent p hp) inv ?_ ?_
  · apply Finsupp.lhom_ext
    intro b r
    simp [LinearMap.comp_apply, hi, hps]
  · apply Coinvariants.hom_ext
    apply Finsupp.lhom_ext
    intro a r
    simp only [LinearMap.comp_apply, descent_mk_single, hi, LinearMap.id_apply]
    obtain ⟨g, hg⟩ := hf a (s (p a)) (hps (p a)).symm
    rw [← hg, ← permutation_single]
    exact Coinvariants.mk_self_apply _ g _

/-- The equivalence sends a coefficient function to the sum over its projection fibers. -/
theorem equivalence_apply_mk (p : A → B)
    (hp : ∀ (g : G) (a : A), p (g • a) = p a) (hs : Function.Surjective p)
    (hf : ∀ (a a' : A), p a = p a' → ∃ g : G, g • a = a') (x : A →₀ k) :
    equivalence p hp hs hf (Coinvariants.mk (permutation k G A) x) =
      Finsupp.lmapDomain k k p x := rfl

@[simp] theorem equivalence_mk_single (p : A → B)
    (hp : ∀ (g : G) (a : A), p (g • a) = p a) (hs : Function.Surjective p)
    (hf : ∀ (a a' : A), p a = p a' → ∃ g : G, g • a = a') (a : A) (r : k) :
    equivalence p hp hs hf (Coinvariants.mk (permutation k G A) (Finsupp.single a r)) =
      Finsupp.single (p a) r :=
  descent_mk_single p hp a r

/-- The only relations killed by the indexing projection are the orbit relations. -/
theorem ker_lmapDomain_eq (p : A → B)
    (hp : ∀ (g : G) (a : A), p (g • a) = p a) (hs : Function.Surjective p)
    (hf : ∀ (a a' : A), p a = p a' → ∃ g : G, g • a = a') :
    LinearMap.ker (Finsupp.lmapDomain k k p) = Coinvariants.ker (permutation k G A) := by
  ext x
  change Finsupp.lmapDomain k k p x = 0 ↔ x ∈ Coinvariants.ker (permutation k G A)
  rw [← Coinvariants.mk_eq_zero]
  change equivalence p hp hs hf (Coinvariants.mk (permutation k G A) x) = 0 ↔ _
  exact (equivalence p hp hs hf).map_eq_zero_iff

variable {A' B' : Type*} [MulAction G A']

/-- An equivariant indexing map induces a map of permutation representations. -/
def map (f : A → A') (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) :
    Representation.IntertwiningMap (permutation k G A) (permutation k G A') where
  toLinearMap := Finsupp.lmapDomain k k f
  isIntertwining' g := by
    apply Finsupp.lhom_ext
    intro a r
    simp [hf]

@[simp] theorem map_single (f : A → A')
    (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) (a : A) (r : k) :
    map f hf (Finsupp.single a r) = Finsupp.single (f a) r := by
  simp [map]

/-- Descent commutes with equivariant maps and their maps of orbit sets. -/
theorem descent_natural
    (p : A → B) (hp : ∀ (g : G) (a : A), p (g • a) = p a)
    (p' : A' → B') (hp' : ∀ (g : G) (a : A'), p' (g • a) = p' a)
    (f : A → A') (hf : ∀ (g : G) (a : A), f (g • a) = g • f a)
    (f' : B → B') (hcomm : ∀ a : A, p' (f a) = f' (p a)) :
    descent p' hp' ∘ₗ Coinvariants.map _ _ (map f hf) =
      Finsupp.lmapDomain k k f' ∘ₗ descent p hp := by
  apply Coinvariants.hom_ext
  apply Finsupp.lhom_ext
  intro a r
  simp [hcomm]

end

end PermutationCoinvariants
end Submission.Obl.hs304_locally_finite_cover_rational_homology
