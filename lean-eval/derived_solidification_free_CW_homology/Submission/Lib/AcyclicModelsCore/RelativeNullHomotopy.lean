import Mathlib
import ChallengeDeps

/-!
A relative version of the bounded-complex nullhomotopy induction.
The proof follows the cochain induction of Mathlib's
`CochainComplex.isKInjective_of_injective`, with explicit lifting hypotheses
in place of global injectivity and exactness.
-/

noncomputable section

open CategoryTheory Limits Preadditive Opposite
open CochainComplex.HomComplex

namespace Submission.Lib.AcyclicModelsCore

variable {C : Type*} [Category* C] [Preadditive C]
  {K L : CochainComplex C ℤ}

theorem improve_nullhomotopy
    (f : K ⟶ L) (α : Cochain K L (-1)) (n m : ℤ) (hnm : n + 1 = m)
    (hlift : ∀ u : K.X m ⟶ L.X m, K.d (m - 1) m ≫ u = 0 →
      ∃ β : K.X (m + 1) ⟶ L.X m, K.d m (m + 1) ≫ β = u)
    (hα : (δ (-1) 0 α).EqUpTo (Cochain.ofHom f) n) :
    ∃ h : K.X (n + 2) ⟶ L.X (n + 1),
      (δ (-1) 0 (α + Cochain.single h (-1))).EqUpTo (Cochain.ofHom f) m := by
  subst m
  have h₁ : n + 1 - 1 = n := by omega
  have h₂ : n + 1 + 1 = n + 2 := by omega
  rw [h₁, h₂] at hlift
  let u := f.f (n + 1) - α.v (n + 1) n (by lia) ≫ L.d n (n + 1) -
    K.d (n + 1) (n + 2) ≫ α.v (n + 2) (n + 1) (by lia)
  have hu : K.d n (n + 1) ≫ u = 0 := by
    have eq := hα n n (add_zero n) (by rfl)
    simp only [δ_v (-1) 0 (neg_add_cancel 1) α n n (add_zero _) (n - 1) (n + 1)
      (by lia) (by lia), Int.negOnePow_zero, one_smul, Cochain.ofHom_v] at eq
    simp only [u, comp_sub, HomologicalComplex.d_comp_d_assoc, zero_comp,
      ← f.comm, ← eq, add_comp, Category.assoc, L.d_comp_d, comp_zero, zero_add, sub_self]
  obtain ⟨β, hβ⟩ := hlift u hu
  refine ⟨β, ?_⟩
  intro p q hpq hp
  obtain rfl : p = q := by lia
  obtain hp | rfl := hp.lt_or_eq
  · rw [δ_add, Cochain.add_v, hα p p (by lia) (by lia), add_eq_left,
      δ_v (-1) 0 (neg_add_cancel 1) _ p p hpq (p - 1) (p + 1) rfl rfl,
      Cochain.single_v_eq_zero _ _ _ _ _ (by lia),
      Cochain.single_v_eq_zero _ _ _ _ _ (by lia)]
    simp
  · rw [δ_v (-1) 0 (neg_add_cancel 1) _ (n + 1) (n + 1) (by lia) n (n + 2)
      (by lia) (by lia), Cochain.add_v,
      Cochain.single_v_eq_zero _ _ _ _ _ (by lia)]
    simp [hβ, u]

open Cochain.InductionUp in
/-- For a bounded-below target, degreewise factorization of cocycles supplies
a nullhomotopy, without a global injectivity hypothesis. -/
theorem nullhomotopy_of_relative_lifts (f : K ⟶ L) (d : ℤ) [L.IsStrictlyGE d]
    (hlift : ∀ m : ℤ, d ≤ m →
      ∀ u : K.X m ⟶ L.X m, K.d (m - 1) m ≫ u = 0 →
        ∃ β : K.X (m + 1) ⟶ L.X m, K.d m (m + 1) ≫ β = u) :
    Nonempty (Homotopy f 0) := by
  let X (n : ℕ) : Set (Cochain K L (-1)) :=
    { α | (δ (-1) 0 α).EqUpTo (Cochain.ofHom f) (n + d - 1) }
  let x₀ : X 0 := ⟨0, fun p q hpq hp ↦
    Limits.IsZero.eq_of_tgt (L.isZero_of_isStrictlyGE d _ (by lia)) _ _⟩
  let φ (n : ℕ) (α : X n) : X (n + 1) :=
    ⟨_, (improve_nullhomotopy f α.1 (n + d - 1) ((n + 1 : ℕ) + d - 1)
      (by lia) (hlift _ (by lia)) α.2).choose_spec⟩
  have hφ (k : ℕ) (x : X k) : (φ k x).1.EqUpTo x.1 (d + k) := fun p q hpq hp ↦ by
    dsimp [φ]
    rw [add_eq_left, Cochain.single_v_eq_zero _ _ _ _ _ (by lia)]
  refine ⟨(Cochain.equivHomotopy f 0).symm ⟨limitSequence φ hφ x₀, ?_⟩⟩
  rw [Cochain.ofHom_zero, add_zero]
  ext n
  let k₀ := (n - d + 1).toNat
  rw [← (sequence φ x₀ k₀).2 n n (add_zero n) (by lia),
    δ_v (-1) 0 (neg_add_cancel 1) _ n n (by lia) (n - 1) (n + 1) rfl (by lia),
    δ_v (-1) 0 (neg_add_cancel 1) _ n n (by lia) (n - 1) (n + 1) rfl (by lia),
    limitSequence_eqUpTo φ hφ x₀ k₀ n (n - 1) (by lia) (by lia),
    limitSequence_eqUpTo φ hφ x₀ k₀ (n + 1) n (by lia) (by lia)]

/-- The bounded-above form, suited to a source with free representable terms. -/
theorem nullhomotopy_from_relative_lifts (f : K ⟶ L) (d : ℤ) [K.IsStrictlyLE d]
    (hlift : ∀ m : ℤ, m ≤ d →
      ∀ u : K.X m ⟶ L.X m, u ≫ L.d m (m + 1) = 0 →
        ∃ β : K.X m ⟶ L.X (m - 1), β ≫ L.d (m - 1) m = u) :
    Nonempty (Homotopy f 0) := by
  let K' := (CochainComplex.opEquivalence C).functor.obj (op L)
  let L' := (CochainComplex.opEquivalence C).functor.obj (op K)
  have : L'.IsStrictlyGE (-d) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact (K.isZero_of_isStrictlyLE d (-i) (by lia)).op
  obtain ⟨h⟩ := nullhomotopy_of_relative_lifts
    ((CochainComplex.opEquivalence C).functor.map f.op) (-d) (fun n hn u hu ↦ by
      have hu' := congrArg Quiver.Hom.unop hu
      change u.unop ≫ L.d (-n) (-(n - 1)) = 0 at hu'
      rw [show -(n - 1) = -n + 1 by omega] at hu'
      obtain ⟨β, hβ⟩ := hlift (-n) (by lia) u.unop hu'
      change ∃ β' : op (L.X (-(n + 1))) ⟶ op (K.X (-n)),
        (L.d (-(n + 1)) (-n)).op ≫ β' = u
      rw [show -(n + 1) = -n - 1 by omega]
      refine ⟨β.op, ?_⟩
      apply Quiver.Hom.unop_inj
      exact hβ)
  exact ⟨CochainComplex.homotopyUnop (h.trans (.ofEq (by simp)))⟩

end Submission.Lib.AcyclicModelsCore
