import Mathlib
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.FiniteAlgebra
/-! Adapted from o035/x0177, commit da70c85, NormalizationBounds.lean.
on a cover. The estimates here allow a different polynomial base on each open. -/
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open Polynomial
/-- Every element enters a single finitely generated submodule after multiplication
by some power of the indicated scalar. -/
def FiniteAway {A : Type*} [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]
    (r : A) : Prop := ∃ N : Submodule A M, N.FG ∧ ∀ x : M, ∃ n : ℕ, r ^ n • x ∈ N
theorem finite_of_finiteAway {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (h : ∀ q : Ideal A, q.IsMaximal → ∃ r ∉ q, FiniteAway M r) : Module.Finite A M := by
  classical
  let s := {r : A | FiniteAway M r}
  have hs : Ideal.span s = ⊤ := by
    by_contra hn
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨r, hr, h⟩ := h q hq
    exact hr (hle (Ideal.subset_span h))
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  choose N hN hx using fun i : t ↦ (hts i.property : FiniteAway M i.val)
  let L := t.attach.sup N
  have hL : L.FG := Submodule.fg_finset_sup _ _ fun i _ ↦ hN i
  have he : L = ⊤ := by
    apply top_unique
    intro x _
    apply L.mem_of_span_eq_top_of_smul_pow_mem (t : Set A) ht x
    intro i
    obtain ⟨n, hn⟩ := hx i x
    exact ⟨n, Finset.le_sup (f := N) (t.mem_attach i) hn⟩
  exact Module.Finite.of_fg_top (he ▸ hL)
section Tower
variable {P A B : Type*} [CommRing P] [CommRing A] [CommRing B] [Algebra P A]
    [Algebra A B] [Algebra P B] [IsScalarTower P A B]
/-- Denominators clearing the coefficients of an integral equation also clear its root. -/
private theorem clear_integral_root {r : A} (hr : IsIntegral P r)
    (h : ∀ a : A, ∃ n : ℕ, IsIntegral P (r ^ n * a))
    {x : B} (hx : IsIntegral A x) : ∃ n : ℕ, IsIntegral P (r ^ n • x) := by
  classical
  obtain ⟨f, hf, hfx⟩ := hx
  choose e he using fun i : ℕ ↦ h (f.coeff i)
  let n := f.support.sup e
  let g := C (r ^ n) * f
  let D := integralClosure P A
  obtain ⟨g', hg⟩ : ∃ p : D[X], p.map (algebraMap D A) = g := by
    apply (mem_lifts _).mp
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    refine ⟨⟨g.coeff i, ?_⟩, rfl⟩
    rw [show g.coeff i = r ^ n * f.coeff i from coeff_C_mul ..]
    by_cases hi : i ∈ f.support
    · have hi' : e i ≤ n := Finset.le_sup hi
      rw [show n = (n - e i) + e i by omega, pow_add, mul_assoc]
      exact (hr.pow _).mul (he i)
    · simp [notMem_support_iff.mp hi]
  let : Algebra D B := ((algebraMap A B).comp (algebraMap D A)).toAlgebra
  let : SMul D B := Algebra.toSMul
  have : IsScalarTower P D B := .of_algebraMap_eq' (by
    ext a; exact IsScalarTower.algebraMap_apply P A B a)
  have hz : aeval x g' = 0 := by
    have heq : aeval x g = 0 := by simp [g, aeval_def, hfx]
    simpa only [← hg, aeval_def, eval₂_map, RingHom.algebraMap_toAlgebra] using heq
  have hl : algebraMap D A g'.leadingCoeff = r ^ n := by
    rw [← leadingCoeff_map_of_injective (f := algebraMap D A) Subtype.val_injective, hg]
    exact hf.leadingCoeff_C_mul _
  refine ⟨n, ?_⟩
  have h' := isIntegral_trans (R := P) _ (isIntegral_leadingCoeff_smul g' x hz)
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, hl] using h'
/-- At a point quasi-finite over a normal polynomial base, Zariski's Main Theorem
provides a neighborhood on which the relative integral closure has finite generators. -/
theorem finiteAway_of_quasiFiniteAt [IsDomain P] [IsIntegrallyClosed P] [IsNoetherianRing P]
    [CharZero P] [IsDomain B] [Algebra.FiniteType P A] [Algebra.FiniteType A B]
    (hi : Function.Injective (algebraMap P B))
    (q : Ideal A) [q.IsPrime] [Algebra.QuasiFiniteAt P q] :
    ∃ r ∉ q, FiniteAway (integralClosure A B) r := by
  classical
  have : Algebra.FiniteType P B := .trans (S := A) inferInstance inferInstance
  have := Mazur__abelian_hom_connected_finite_factor.finite_integralClosure_over_normal P B hi
  let C := integralClosure A B
  let j : integralClosure P B →ₗ[P] C := {
    toFun := fun x ↦ ⟨x, x.property.tower_top⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  obtain ⟨r, hr, hrP, hs⟩ := Algebra.zariskisMainProperty_iff.mp
    (Algebra.ZariskisMainProperty.of_finiteType (R := P) q)
  obtain ⟨t, ht⟩ := (Submodule.fg_range j)
  let N := Submodule.span A (t : Set C)
  refine ⟨r, hr, N, Submodule.fg_span t.finite_toSet, fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := clear_integral_root hrP hs x.property
  refine ⟨n, (Submodule.span_le_restrictScalars P A (t : Set C)) ?_⟩
  rw [ht]
  exact ⟨⟨r ^ n • (x : B), hn⟩, rfl⟩
end Tower
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
