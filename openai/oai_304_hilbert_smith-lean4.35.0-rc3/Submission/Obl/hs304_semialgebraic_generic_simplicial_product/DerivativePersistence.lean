import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.PolynomialRoots
import Mathlib.Algebra.Polynomial.FieldDivision

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

open Polynomial Filter Topology

/-- In characteristic zero, iterated differentiation lowers the natural
degree by exactly the iteration count, with truncated subtraction. -/
theorem natDegree_iterated_derivative_eq
    {R : Type*} [CommRing R] [IsAddTorsionFree R] (p : Polynomial R) (k : ℕ) :
    (Polynomial.derivative^[k] p).natDegree = p.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Polynomial.natDegree_derivative, ih]
    omega

/-- Every derivative strictly below the polynomial's degree remains nonzero. -/
theorem iterate_derivative_ne_zero_of_lt
    {R : Type*} [CommRing R] [IsAddTorsionFree R] (p : Polynomial R)
    (k : ℕ) (hk : k < p.natDegree) : Polynomial.derivative^[k] p ≠ 0 := by
  intro hzero
  have hd := congrArg Polynomial.natDegree hzero
  rw [natDegree_iterated_derivative_eq, Polynomial.natDegree_zero] at hd
  omega

/-- Every root of a nonzero characteristic-zero polynomial is a simple root
of one of its derivatives. The chosen derivative is below the degree. -/
theorem exists_simple_iterated_derivative_root
    {F : Type*} [Field F] [CharZero F] (p : Polynomial F) (hp : p ≠ 0)
    (t : F) (ht : p.IsRoot t) :
    ∃ k : ℕ, k < p.natDegree ∧ (Polynomial.derivative^[k] p).IsRoot t ∧
      (Polynomial.derivative^[k] p).derivative.eval t ≠ 0 := by
  let m := p.rootMultiplicity t
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hp).mpr ht
  have hlast : (Polynomial.derivative^[m] p).eval t ≠ 0 := by
    rw [Polynomial.eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero t hp)
  have hmdeg : m ≤ p.natDegree := by
    by_contra h
    exact hlast (by rw [Polynomial.iterate_derivative_eq_zero (lt_of_not_ge h),
      Polynomial.eval_zero])
  have hkm : m - 1 + 1 = m := Nat.sub_add_cancel hm
  refine ⟨m - 1, (Nat.sub_lt hm (by omega)).trans_le hmdeg,
    Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (Nat.sub_lt hm (by omega)), ?_⟩
  rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one, hkm]
  exact hlast

/-- The simple derivative can be chosen from the original polynomial family,
before specializing its coefficient parameters. -/
theorem exists_simple_derivative_family_root
    {ι : Type*} (P : Polynomial (MvPolynomial ι ℝ)) (a : ι → ℝ)
    (ha : P.map (MvPolynomial.eval a) ≠ 0)
    (t : ℝ) (ht : Polynomial.eval₂ (MvPolynomial.eval a) t P = 0) :
    ∃ k : ℕ, k < P.natDegree ∧
      Polynomial.eval₂ (MvPolynomial.eval a) t (Polynomial.derivative^[k] P) = 0 ∧
      Polynomial.eval₂ (MvPolynomial.eval a) t (Polynomial.derivative^[k] P).derivative ≠ 0 := by
  obtain ⟨k, hk, hkr, hks⟩ := exists_simple_iterated_derivative_root
    (P.map (MvPolynomial.eval a)) ha t (by simpa only [Polynomial.IsRoot.def,
      Polynomial.eval_map] using ht)
  refine ⟨k, hk.trans_le Polynomial.natDegree_map_le, ?_, ?_⟩
  · simpa only [Polynomial.iterate_derivative_map, Polynomial.IsRoot.def,
      Polynomial.eval_map] using hkr
  · simpa only [Polynomial.iterate_derivative_map, Polynomial.derivative_map,
      Polynomial.eval_map] using hks

/-- A root persists locally as a root of one fixed derivative, also after
an arbitrary continuous pullback of the coefficient parameters. -/
theorem exists_local_derivative_root_section
    {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    (P : Polynomial (MvPolynomial ι ℝ)) (A : X → (ι → ℝ)) (hA : Continuous A)
    (x : X) (t : ℝ) (ha : P.map (MvPolynomial.eval (A x)) ≠ 0)
    (ht : Polynomial.eval₂ (MvPolynomial.eval (A x)) t P = 0) :
    ∃ (k : ℕ) (g : X → ℝ), k < P.natDegree ∧ ContinuousAt g x ∧ g x = t ∧
      ∀ᶠ y in 𝓝 x,
        Polynomial.eval₂ (MvPolynomial.eval (A y)) (g y) (Polynomial.derivative^[k] P) = 0 := by
  obtain ⟨k, hk, hroot, hsimple⟩ := exists_simple_derivative_family_root P (A x) ha t ht
  obtain ⟨g, hg, hgt, hgr, _⟩ := exists_local_polynomial_root
    (Polynomial.derivative^[k] P) (A x) t hroot hsimple
  refine ⟨k, fun y => g (A y), hk, hg.continuousAt.comp hA.continuousAt, hgt, ?_⟩
  exact hA.continuousAt hgr

/-- The union of all nonconstant derivative root sets projects openly to
the parameter base when those derivative specializations stay nonzero. -/
theorem derivative_root_projection_isOpenMap
    {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    (P : Polynomial (MvPolynomial ι ℝ)) (A : X → (ι → ℝ)) (hA : Continuous A)
    (hne : ∀ (x : X) (k : ℕ), k < P.natDegree →
      (Polynomial.derivative^[k] P).map (MvPolynomial.eval (A x)) ≠ 0) :
    IsOpenMap (fun z : {w : X × ℝ // ∃ k < P.natDegree,
      Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 (Polynomial.derivative^[k] P) = 0} =>
      z.val.1) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨z, hz, rfl⟩
  rcases z.property with ⟨k, hk, hroot⟩
  obtain ⟨j, g, hj, hg, hgt, hgr⟩ := exists_local_derivative_root_section
    (Polynomial.derivative^[k] P) A hA z.val.1 z.val.2 (hne z.val.1 k hk) hroot
  have hjk : j + k < P.natDegree := by
    have hd := Polynomial.natDegree_iterate_derivative P k
    omega
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
  have hzV : z.val ∈ V := by rwa [← hVU] at hz
  have hcont : ContinuousAt (fun y : X => (y, g y)) z.val.1 :=
    continuousAt_id.prodMk hg
  have hnear : ∀ᶠ y in 𝓝 z.val.1, (y, g y) ∈ V :=
    hcont (by simpa only [hgt, Prod.mk.eta] using hV.mem_nhds hzV)
  filter_upwards [hnear, hgr] with y hyV hyroot
  have hyroot' : Polynomial.eval₂ (MvPolynomial.eval (A y)) (g y)
      (Polynomial.derivative^[j + k] P) = 0 := by
    rwa [Function.iterate_add_apply]
  let zy : {w : X × ℝ // ∃ k < P.natDegree,
      Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 (Polynomial.derivative^[k] P) = 0} :=
    ⟨(y, g y), j + k, hjk, hyroot'⟩
  refine ⟨zy, ?_, rfl⟩
  rw [← hVU]
  exact hyV

/-- Nonvanishing of the original leading coefficient suffices for openness
of the union of its derivative root projections. -/
theorem derivative_root_projection_isOpenMap_of_leading_nonzero
    {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    (P : Polynomial (MvPolynomial ι ℝ)) (A : X → (ι → ℝ)) (hA : Continuous A)
    (hlead : ∀ x : X, MvPolynomial.eval (A x) P.leadingCoeff ≠ 0) :
    IsOpenMap (fun z : {w : X × ℝ // ∃ k < P.natDegree,
      Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 (Polynomial.derivative^[k] P) = 0} =>
      z.val.1) := by
  apply derivative_root_projection_isOpenMap P A hA
  intro x k hk
  rw [← Polynomial.iterate_derivative_map]
  apply iterate_derivative_ne_zero_of_lt
  rwa [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (MvPolynomial.eval (A x)) (hlead x)]

/-- Finite continuous sections which exhaust an open relation projection
over a dense base subset exhaust it everywhere. Their graphs are closed. -/
theorem finite_sections_exhaustive_of_dense_and_open_projection
    {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y] [T2Space Y]
    (R : B → Set Y)
    (hopen : IsOpenMap (fun z : {w : B × Y // w.2 ∈ R w.1} => z.val.1))
    (D : Set B) (hD : Dense D) (n : ℕ) (r : Fin n → C(B, Y))
    (hroot : ∀ b ∈ D, ∀ t ∈ R b, ∃ i, r i b = t) :
    ∀ (b : B) (t : Y), t ∈ R b → ∃ i, r i b = t := by
  let Z := {w : B × Y // w.2 ∈ R w.1}
  let π : Z → B := fun z => z.val.1
  let C : Set Z := {z | ∃ i, r i z.val.1 = z.val.2}
  have hdense : Dense (π ⁻¹' D) := fun z =>
    hopen.preimage_closure_subset_closure_preimage (hD (π z))
  have hbase : Continuous π := continuous_fst.comp continuous_subtype_val
  have hvalue : Continuous (fun z : Z => z.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hclosed : IsClosed C := by
    simpa only [C, Set.ofPred_exists, Function.comp_apply, π] using
      isClosed_iUnion_of_finite (fun i : Fin n =>
        isClosed_eq ((r i).continuous.comp hbase) hvalue)
  have hsub : π ⁻¹' D ⊆ C := fun z hz => hroot _ hz _ z.property
  have hall : closure (π ⁻¹' D) ⊆ C := closure_minimal hsub hclosed
  intro b t ht
  exact hall (hdense (⟨(b, t), ht⟩ : Z))

/-- Extending a complete derivative-root stack from a dense cell introduces
no missing boundary roots. This includes collisions at the boundary. -/
theorem derivative_root_sections_exhaustive_of_dense
    {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    (P : Polynomial (MvPolynomial ι ℝ)) (A : X → (ι → ℝ)) (hA : Continuous A)
    (hlead : ∀ x : X, MvPolynomial.eval (A x) P.leadingCoeff ≠ 0)
    (D : Set X) (hD : Dense D) (n : ℕ) (r : Fin n → C(X, ℝ))
    (hroot : ∀ x ∈ D, ∀ t : ℝ,
      (∃ k < P.natDegree, Polynomial.eval₂ (MvPolynomial.eval (A x)) t
        (Polynomial.derivative^[k] P) = 0) → ∃ i, r i x = t) :
    ∀ (x : X) (t : ℝ),
      (∃ k < P.natDegree, Polynomial.eval₂ (MvPolynomial.eval (A x)) t
        (Polynomial.derivative^[k] P) = 0) → ∃ i, r i x = t := by
  exact finite_sections_exhaustive_of_dense_and_open_projection
    (fun x => {t | ∃ k < P.natDegree, Polynomial.eval₂ (MvPolynomial.eval (A x)) t
      (Polynomial.derivative^[k] P) = 0})
    (derivative_root_projection_isOpenMap_of_leading_nonzero P A hA hlead)
    D hD n r hroot

end
end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
