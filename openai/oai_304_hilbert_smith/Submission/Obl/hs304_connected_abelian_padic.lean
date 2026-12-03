import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_compact_characters_separate
import Submission.Obl.hs304_compact_bidual_surjective
import Submission.Obl.hs304_primary_circle_cogenerator
import Submission.Obl.hs304_padic_character_identification
set_option linter.unusedVariables false

/-!
# Nontrivial p-adic homomorphisms into compact abelian groups

The four children supply compact character separation, surjectivity of compact
evaluation into the bidual, primary circle cogeneration, and the p-adic character
calculation. The glue transposes the resulting pairing and inverts evaluation.
-/

namespace Submission.Obl.hs304_connected_abelian_padic

/-- Transpose a character pairing whose second variable is discrete. -/
noncomputable def transpose {A D : Type*} [Monoid A] [TopologicalSpace A]
    [Monoid D] [TopologicalSpace D] [DiscreteTopology D]
    (F : D →* PontryaginDual A) : A →ₜ* PontryaginDual D where
  toFun a :=
    { toFun := fun d => F d a
      map_one' := by simp
      map_mul' d e := by rw [map_mul]; rfl
      continuous_toFun := continuous_of_discreteTopology }
  map_one' := PontryaginDual.ext fun d => map_one (F d)
  map_mul' a b := PontryaginDual.ext fun d => map_mul (F d) a b
  continuous_toFun := by
    apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    exact continuous_prod_of_discrete_right.mpr fun d => (F d).continuous

@[simp]
theorem transpose_apply {A D : Type*} [Monoid A] [TopologicalSpace A]
    [Monoid D] [TopologicalSpace D] [DiscreteTopology D]
    (F : D →* PontryaginDual A) (a : A) (d : D) :
    transpose F a d = F d a := rfl

/-- The construction only needs compactness, commutativity, and nontriviality. -/
theorem exists_padicHom (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [Nontrivial K] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (φ : Multiplicative (PadicInt p) →* K),
      Continuous φ ∧ φ ≠ 1 := by
  classical
  let E : K →ₜ* PontryaginDual (PontryaginDual K) :=
    transpose (MonoidHom.id (PontryaginDual K))
  have hEinj : Function.Injective E := by
    apply (injective_iff_map_eq_one E).mpr
    intro x hx
    by_contra hne
    obtain ⟨χ, hχ⟩ := Submission.hs304_compact_characters_separate K x hne
    apply hχ
    simpa [E] using DFunLike.congr_fun hx χ
  have hEsurj : Function.Surjective E := by
    intro ψ
    obtain ⟨x, hx⟩ := Submission.hs304_compact_bidual_surjective K ψ
    exact ⟨x, PontryaginDual.ext hx⟩
  let e : K ≃* PontryaginDual (PontryaginDual K) :=
    MulEquiv.ofBijective E.toMonoidHom ⟨hEinj, hEsurj⟩
  have he : Continuous e := E.continuous
  have hei : Continuous e.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) he
  have : Nontrivial (PontryaginDual K) := by
    obtain ⟨x, hx⟩ := exists_ne (1 : K)
    obtain ⟨χ, hχ⟩ := Submission.hs304_compact_characters_separate K x hx
    refine ⟨⟨χ, 1, ?_⟩⟩
    intro h
    apply hχ
    simp [h]
  obtain ⟨p, hp, f, hf⟩ :=
    Submission.hs304_primary_circle_cogenerator (PontryaginDual K)
  have : Fact p.Prime := hp
  obtain ⟨ep, hep⟩ := Submission.hs304_padic_character_identification p
  let F : PontryaginDual K →* PontryaginDual (Multiplicative (PadicInt p)) :=
    ep.symm.toMonoidHom.comp f
  let A : Multiplicative (PadicInt p) →ₜ* PontryaginDual (PontryaginDual K) :=
    transpose F
  let φ : Multiplicative (PadicInt p) →* K :=
    e.symm.toMonoidHom.comp A.toMonoidHom
  refine ⟨p, hp, φ, hei.comp A.continuous, ?_⟩
  intro hφ
  apply hf
  apply MonoidHom.ext
  intro χ
  apply Subtype.ext
  change (f χ : Circle) = 1
  have hEA (a : Multiplicative (PadicInt p)) : E (φ a) = A a :=
    e.apply_symm_apply (A a)
  calc
    (f χ : Circle) = F χ (Multiplicative.ofAdd (1 : PadicInt p)) := by
      simpa [F] using hep (ep.symm (f χ))
    _ = A (Multiplicative.ofAdd (1 : PadicInt p)) χ := rfl
    _ = E (φ (Multiplicative.ofAdd (1 : PadicInt p))) χ := by rw [hEA]
    _ = 1 := by rw [hφ]; simp

end Submission.Obl.hs304_connected_abelian_padic

theorem Submission.hs304_connected_abelian_padic : ∀ {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K] [ConnectedSpace K], (∀ a b : K, a * b = b * a) → Nontrivial K → (∀ x : K, IsOfFinOrder x → x = 1) → ∃ (p : ℕ) (_ : Fact p.Prime) (φ : Multiplicative (PadicInt p) →* K), Continuous φ ∧ φ ≠ 1 := by
  intro K _ _ _ _ _ _ _ hcomm hnontrivial _
  let : CommGroup K := { ‹Group K› with mul_comm := hcomm }
  have : Nontrivial K := hnontrivial
  exact Submission.Obl.hs304_connected_abelian_padic.exists_padicHom K
