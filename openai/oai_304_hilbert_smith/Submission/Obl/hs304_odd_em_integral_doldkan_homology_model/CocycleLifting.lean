module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_polyhedral_primary_obstruction.HornFilling
import all Submission.Obl.hs304_polyhedral_primary_obstruction.SimplexQuotient
import all Submission.Obl.hs304_rational_em_homology_detection.Bridge
import all Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.TopLifting

/-!
# Filling in the degree of an integral cocycle

Let `c` be an integral cocycle on singular `n + 2`-chains of `Y` which, on every
simplex constant on its boundary at `y`, is the coordinate of its homotopy class
under an isomorphism `e : π_{n+2}(Y, y) ≃ ℤ`.

* A compatible family of `n + 2`-simplices whose alternating `c`-sum vanishes is
  the boundary of an `n + 3`-simplex (`exists_fill_of_cocycle_sum_eq_zero`).
* When `π_{n+1}` vanishes, every compatible family of `n + 1`-simplices bounds an
  `n + 2`-simplex with any prescribed value of `c` (`exists_fill_with_value`).

The prism operator and its boundary formula are the private API of
`LeanPool.HopfProblem` (`Hurewicz/SecondHurewicz.lean`). Relative homotopy classes
of based simplices are compared through the accepted modules
`Submission.Obl.hs304_polyhedral_primary_obstruction.SimplexQuotient` (prefix
quotient) and `Submission.Obl.hs304_rational_em_homology_detection.Bridge`
(its agreement with the HopfProblem simplex quotient).
-/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.TopLifting

open Mathoverflow1973 SecondHurewicz.SimplyConnected HigherHurewicz.SimplexGeometry
open scoped unitInterval

noncomputable section

/-! ### An alternating double sum -/

/-- The involution pairing the two terms of `∂ ∘ ∂` that cancel. -/
def swapPair (n : ℕ) (p : Fin (n + 3) × Fin (n + 2)) : Fin (n + 3) × Fin (n + 2) :=
  if h : p.1.val ≤ p.2.val then (p.2.succ, ⟨p.1.val, by omega⟩)
  else (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩)

theorem swapPair_swapPair (n : ℕ) (p : Fin (n + 3) × Fin (n + 2)) :
    swapPair n (swapPair n p) = p := by
  obtain ⟨i, j⟩ := p
  by_cases h : i.val ≤ j.val
  · have h2 : ¬ (j.succ.val ≤ i.val) := by simp only [Fin.val_succ]; omega
    simp only [swapPair, h, dite_true, h2, dite_false]
    ext <;> simp
  · have h2 : j.val ≤ i.val - 1 := by omega
    simp only [swapPair, h, dite_false]
    simp only [h2, dite_true]
    ext
    · simp only [Fin.val_succ]
      omega
    · simp

theorem swapPair_of_le {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)} (h : i.val ≤ j.val) :
    swapPair n (i, j) = (j.succ, ⟨i.val, by omega⟩) := by
  simp [swapPair, h]

theorem swapPair_of_lt {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)} (h : j.val < i.val) :
    swapPair n (i, j) = (j.castSucc, ⟨i.val - 1, by omega⟩) := by
  simp only [swapPair, not_le.mpr h, dite_false]
  rfl

theorem alternating_double_sum_eq_zero {A : Type*} [AddCommGroup A] {n : ℕ}
    (a : Fin (n + 3) → Fin (n + 2) → A)
    (h : ∀ i j : Fin (n + 2), i ≤ j → a j.succ i = a i.castSucc j) :
    ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (i.val + j.val)) • a i j = 0 := by
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => ((-1 : ℤ) ^ (i.val + j.val)) • a i j)]
  refine Finset.sum_involution (fun p _ => swapPair n p) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun p _ => swapPair_swapPair n p)
  · rintro ⟨i, j⟩ -
    dsimp only
    by_cases hij : i.val ≤ j.val
    · rw [swapPair_of_le hij]
      dsimp only
      have hle : (⟨i.val, by omega⟩ : Fin (n + 2)) ≤ j := Fin.le_iff_val_le_val.mpr hij
      have hk := h ⟨i.val, by omega⟩ j hle
      have hii : (⟨i.val, by omega⟩ : Fin (n + 2)).castSucc = i := Fin.ext rfl
      rw [hii] at hk
      rw [hk, Fin.val_succ]
      have he : j.val + 1 + i.val = (i.val + j.val) + 1 := by ring
      rw [he, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
    · have hlt : j.val < i.val := lt_of_not_ge hij
      rw [swapPair_of_lt hlt]
      dsimp only
      have hle : j ≤ (⟨i.val - 1, by omega⟩ : Fin (n + 2)) :=
        Fin.le_iff_val_le_val.mpr (by simp only; omega)
      have hk := h j ⟨i.val - 1, by omega⟩ hle
      have hii : (⟨i.val - 1, by omega⟩ : Fin (n + 2)).succ = i := Fin.ext (by simp; omega)
      rw [hii] at hk
      rw [← hk, Fin.val_castSucc]
      have he : i.val + j.val = (j.val + (i.val - 1)) + 1 := by omega
      rw [he, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  · rintro ⟨i, j⟩ - -
    by_cases hij : i.val ≤ j.val
    · rw [swapPair_of_le hij]
      intro h1
      have := congrArg (fun p => p.1.val) h1
      simp only [Fin.val_succ] at this
      omega
    · rw [swapPair_of_lt (lt_of_not_ge hij)]
      intro h1
      have := congrArg (fun p => p.1.val) h1
      simp only [Fin.val_castSucc] at this
      omega

/-! ### The prism formula for a cocycle -/

variable {Y : Type} [TopologicalSpace Y]

theorem timeSlice_eq_atTime {A : Type} [TopologicalSpace A] (H : C(I × A, Y)) (t : I) :
    timeSlice H t = atTime H t := ContinuousMap.ext fun _ => rfl

/-- The value of a cocycle on the prism of a homotopy of `n + 1`-simplices. -/
def prismValue {n : ℕ} (c : FirstHurewicz.Chains Y (n + 2) →ₗ[ℤ] ℤ)
    (h : C(I × FirstHurewicz.Simplex (n + 1), Y)) : ℤ :=
  c (simplexPrism (n + 1) h)

theorem prism_cocycle {n : ℕ} (c : FirstHurewicz.Chains Y (n + 2) →ₗ[ℤ] ℤ)
    (hc : c.comp ((FirstHurewicz.singularComplex Y).d (n + 3) (n + 2)).hom = 0)
    (H : C(I × FirstHurewicz.Simplex (n + 2), Y)) :
    c (FirstHurewicz.simplexChain Y (n + 2) (atTime H 1)) -
        c (FirstHurewicz.simplexChain Y (n + 2) (atTime H 0)) =
      ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val *
        prismValue c (H.comp ((ContinuousMap.id I).prodMap (FirstHurewicz.simplexFace (n + 1) i))) := by
  have h := LinearMap.congr_fun hc (simplexPrism (n + 2) H)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
  rw [simplexPrism_boundary (n + 1) H, map_sub, map_sub, map_sum] at h
  simp only [map_zsmul, smul_eq_mul, timeSlice_eq_atTime] at h
  unfold prismValue
  linarith

/-- The alternating sum of a cocycle over a family of faces. -/
def sphereSum {n : ℕ} (c : FirstHurewicz.Chains Y (n + 2) →ₗ[ℤ] ℤ)
    (g : Fin (n + 4) → C(FirstHurewicz.Simplex (n + 2), Y)) : ℤ :=
  ∑ i : Fin (n + 4), (-1 : ℤ) ^ i.val * c (FirstHurewicz.simplexChain Y (n + 2) (g i))

/-- The alternating sum is invariant under compatible face homotopies. -/
theorem sphereSum_invariant {n : ℕ} (c : FirstHurewicz.Chains Y (n + 2) →ₗ[ℤ] ℤ)
    (hc : c.comp ((FirstHurewicz.singularComplex Y).d (n + 3) (n + 2)).hom = 0)
    (F : Fin (n + 4) → C(I × FirstHurewicz.Simplex (n + 2), Y)) (hF : FaceCompatible F) :
    sphereSum c (fun i => atTime (F i) 1) = sphereSum c (fun i => atTime (F i) 0) := by
  rw [← sub_eq_zero]
  unfold sphereSum
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub, prism_cocycle c hc, Finset.mul_sum, ← mul_assoc, ← pow_add]
  have := alternating_double_sum_eq_zero (n := n + 1)
    (fun i j => prismValue c ((F i).comp
      ((ContinuousMap.id I).prodMap (FirstHurewicz.simplexFace (n + 1) j))))
    (fun i j hij => by
      congr 1
      ext ⟨t, u⟩
      change F j.succ (t, FirstHurewicz.simplexFace (n + 1) i u) =
        F i.castSucc (t, FirstHurewicz.simplexFace (n + 1) j u)
      apply hF
      exact congrArg (fun f => f u) (PeriodTorusLineBundle.ChernCocycle.simplexFace_comp hij))
  simpa only [smul_eq_mul] using this

/-! ### Comparing based simplices through the prefix quotient -/

theorem simplexQuotient_eq_prefix (n : ℕ) :
    simplexQuotient n = (FirstHurewicz.toSimplex n).comp
      (Submission.Obl.hs304_polyhedral_primary_obstruction.prefixQuotient n) := by
  have h := Submission.Obl.hs304_polyhedral_primary_obstruction.prefixQuotient_eq_of_weights
    (Submission.Obl.hs304_rational_em_homology_detection.nativeSimplexQuotient n)
    (fun u i => Submission.Obl.hs304_rational_em_homology_detection.nativeSimplexQuotient_weights
      n u i)
  ext u : 1
  rw [ContinuousMap.comp_apply, ← h]
  change simplexQuotient n u =
    FirstHurewicz.toSimplex n (FirstHurewicz.ofSimplex n (simplexQuotient n u))
  rw [FirstHurewicz.toSimplex_ofSimplex]

theorem ofSimplex_comp_simplexQuotient (n : ℕ) :
    (FirstHurewicz.ofSimplex n).comp (simplexQuotient n) =
      Submission.Obl.hs304_polyhedral_primary_obstruction.prefixQuotient n :=
  Submission.Obl.hs304_polyhedral_primary_obstruction.prefixQuotient_eq_of_weights
    (Submission.Obl.hs304_rational_em_homology_detection.nativeSimplexQuotient n)
    (fun u i => Submission.Obl.hs304_rational_em_homology_detection.nativeSimplexQuotient_weights
      n u i)

theorem toSimplex_mem_boundary {n : ℕ} {s : Submission.Obl.hs304_polyhedral_primary_obstruction.Simplex n}
    (hs : s ∈ Submission.Obl.hs304_polyhedral_primary_obstruction.simplexBoundary n) :
    FirstHurewicz.toSimplex n s ∈ simplexBoundary n := by
  obtain ⟨i, hi⟩ := hs
  exact ⟨i, hi⟩

theorem ofSimplex_mem_boundary {n : ℕ} {s : FirstHurewicz.Simplex n}
    (hs : s ∈ simplexBoundary n) :
    FirstHurewicz.ofSimplex n s ∈ Submission.Obl.hs304_polyhedral_primary_obstruction.simplexBoundary n := by
  obtain ⟨i, hi⟩ := hs
  exact ⟨i, by change s.val i = 0; exact hi⟩

/-- Based simplices with the same homotopy class are homotopic relative to
their boundary. -/
theorem homotopyRel_of_loop_eq {n : ℕ} {y : Y} (τ₀ τ₁ : BasedSimplex n y)
    (h : (Quotient.mk' (basedSimplexLoop τ₀) : HomotopyGroup.Pi n Y y) =
      Quotient.mk' (basedSimplexLoop τ₁)) :
    Nonempty (τ₀.val.HomotopyRel τ₁.val (simplexBoundary n)) := by
  let ρ₀ := τ₀.val.comp (FirstHurewicz.toSimplex n)
  let ρ₁ := τ₁.val.comp (FirstHurewicz.toSimplex n)
  have hρ₀ : ∀ s ∈ Submission.Obl.hs304_polyhedral_primary_obstruction.simplexBoundary n,
      ρ₀ s = y := fun s hs => τ₀.property _ (toSimplex_mem_boundary hs)
  have hρ₁ : ∀ s ∈ Submission.Obl.hs304_polyhedral_primary_obstruction.simplexBoundary n,
      ρ₁ s = y := fun s hs => τ₁.property _ (toSimplex_mem_boundary hs)
  have hl : ∀ (τ : BasedSimplex n y) (hσ : ∀ s ∈
      Submission.Obl.hs304_polyhedral_primary_obstruction.simplexBoundary n,
        τ.val.comp (FirstHurewicz.toSimplex n) s = y),
      Submission.Obl.hs304_polyhedral_primary_obstruction.basedPrefixLoop y
        (τ.val.comp (FirstHurewicz.toSimplex n)) hσ = basedSimplexLoop τ := by
    intro τ hσ
    apply GenLoop.ext
    intro u
    change τ.val (FirstHurewicz.toSimplex n
      (Submission.Obl.hs304_polyhedral_primary_obstruction.prefixQuotient n u)) =
        τ.val (simplexQuotient n u)
    rw [simplexQuotient_eq_prefix]
    rfl
  let H := Submission.Obl.hs304_polyhedral_primary_obstruction.basedSimplexHomotopy_of_class_eq
    y ρ₀ ρ₁ hρ₀ hρ₁ (by rw [hl τ₀ hρ₀, hl τ₁ hρ₁]; exact h)
  exact ⟨{
    toFun z := H (z.1, FirstHurewicz.ofSimplex n z.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk ((FirstHurewicz.ofSimplex n).continuous.comp continuous_snd))
    map_zero_left := fun s => by
      rw [H.apply_zero]
      exact congrArg τ₀.val (FirstHurewicz.toSimplex_ofSimplex n s)
    map_one_left := fun s => by
      rw [H.apply_one]
      exact congrArg τ₁.val (FirstHurewicz.toSimplex_ofSimplex n s)
    prop' := fun t s hs => by
      exact (H.eq_fst t (ofSimplex_mem_boundary hs)).trans
        (congrArg τ₀.val (FirstHurewicz.toSimplex_ofSimplex n s)) }⟩

/-- Every homotopy class is the class of a based simplex. -/
theorem exists_basedSimplex_loop {n : ℕ} {y : Y} (p : HomotopyGroup.Pi n Y y) :
    ∃ τ : BasedSimplex n y, (Quotient.mk' (basedSimplexLoop τ) : HomotopyGroup.Pi n Y y) = p := by
  obtain ⟨p₀, rfl⟩ := Quotient.mk'_surjective p
  obtain ⟨ρ, hρ, hhom⟩ :=
    Submission.Obl.hs304_polyhedral_primary_obstruction.exists_basedSimplex_representative y p₀
  let τ : BasedSimplex n y :=
    ⟨ρ.comp (FirstHurewicz.ofSimplex n), fun s hs => hρ _ (ofSimplex_mem_boundary hs)⟩
  refine ⟨τ, ?_⟩
  have hl : basedSimplexLoop τ =
      Submission.Obl.hs304_polyhedral_primary_obstruction.basedPrefixLoop y ρ hρ := by
    apply GenLoop.ext
    intro u
    change ρ (FirstHurewicz.ofSimplex n (simplexQuotient n u)) =
      ρ (Submission.Obl.hs304_polyhedral_primary_obstruction.prefixQuotient n u)
    rw [← ofSimplex_comp_simplexQuotient]
    rfl
  rw [hl]
  exact Quotient.sound hhom


/-! ### Elementary face families -/

/-- The homotopy constant in space along a path. -/
def pathHomotopy {A : Type} [TopologicalSpace A] {y₀ y₁ : Y} (γ : Path y₀ y₁) : C(I × A, Y) :=
  ⟨fun z => γ z.1, γ.continuous.comp continuous_fst⟩

@[simp]
theorem pathHomotopy_apply {A : Type} [TopologicalSpace A] {y₀ y₁ : Y} (γ : Path y₀ y₁)
    (t : I) (a : A) : pathHomotopy (A := A) γ (t, a) = γ t := rfl

section Families

variable {m : ℕ}

/-- Move the boundary of a based face along a path, extending over the face. -/
def pathFaceZero {y₀ y₁ : Y} (G : C(FirstHurewicz.Simplex (m + 1), Y))
    (hG : ∀ s ∈ simplexBoundary (m + 1), G s = y₀) (γ : Path y₀ y₁) :
    C(I × FirstHurewicz.Simplex (m + 1), Y) :=
  extendBoundaryHomotopy G (pathHomotopy γ) (fun b => by
    change γ 0 = G b.val
    rw [γ.source, hG b.val b.property])

/-- The face family moving a based face `0`, with constant other faces, along a path. -/
def pathFamily {y₀ y₁ : Y} (G : C(FirstHurewicz.Simplex (m + 1), Y))
    (hG : ∀ s ∈ simplexBoundary (m + 1), G s = y₀) (γ : Path y₀ y₁) :
    Fin (m + 3) → C(I × FirstHurewicz.Simplex (m + 1), Y) :=
  Fin.cases (pathFaceZero G hG γ) (fun _ => pathHomotopy γ)

theorem pathFamily_boundary {y₀ y₁ : Y} (G : C(FirstHurewicz.Simplex (m + 1), Y))
    (hG : ∀ s ∈ simplexBoundary (m + 1), G s = y₀) (γ : Path y₀ y₁) (i : Fin (m + 3)) (r : I)
    (s : FirstHurewicz.Simplex (m + 1)) (hs : s ∈ simplexBoundary (m + 1)) :
    pathFamily G hG γ i (r, s) = γ r := by
  cases i using Fin.cases with
  | zero =>
    change extendBoundaryHomotopy _ _ _ (r, s) = _
    rw [extendBoundaryHomotopy_boundary _ _ _ r s hs]
    rfl
  | succ i => rfl

theorem pathFamily_compatible {y₀ y₁ : Y} (G : C(FirstHurewicz.Simplex (m + 1), Y))
    (hG : ∀ s ∈ simplexBoundary (m + 1), G s = y₀) (γ : Path y₀ y₁) :
    FaceCompatible (pathFamily G hG γ) :=
  faceCompatible_of_boundary_path _ (fun t => γ t) (pathFamily_boundary G hG γ)

/-- The constant-in-space face family along a path. -/
def constPathFamily {y₀ y₁ : Y} (γ : Path y₀ y₁) :
    Fin (m + 3) → C(I × FirstHurewicz.Simplex (m + 1), Y) :=
  fun _ => pathHomotopy γ

theorem constPathFamily_compatible {y₀ y₁ : Y} (γ : Path y₀ y₁) :
    FaceCompatible (constPathFamily (m := m) γ) :=
  faceCompatible_of_boundary_path _ (fun t => γ t) (fun _ _ _ _ => rfl)

/-- The face family null-homotoping a based face `0`, with constant other faces. -/
def nullFamily (y : Y) {G : C(FirstHurewicz.Simplex (m + 1), Y)}
    (N : G.HomotopyRel (ContinuousMap.const _ y) (simplexBoundary (m + 1))) :
    Fin (m + 3) → C(I × FirstHurewicz.Simplex (m + 1), Y) :=
  Fin.cases N.toHomotopy.toContinuousMap (fun _ => ContinuousMap.const _ y)

theorem nullFamily_compatible (y : Y) {G : C(FirstHurewicz.Simplex (m + 1), Y)}
    (N : G.HomotopyRel (ContinuousMap.const _ y) (simplexBoundary (m + 1))) :
    FaceCompatible (nullFamily y N) := by
  refine Submission.Obl.hs304_polyhedral_primary_obstruction.Horn.faceCompatible_of_boundary
    (y := y) _ (fun i r s hs => ?_)
  cases i using Fin.cases with
  | zero =>
    change N (r, s) = y
    rw [N.eq_fst r hs]
    have := N.eq_fst 1 hs
    rw [N.apply_one] at this
    exact this.symm
  | succ i => rfl

end Families

/-! ### Values of a cocycle along transports -/

/-- The total prism value of a face family, run backwards. -/
def familyValue {n : ℕ} (c : FirstHurewicz.Chains Y (n + 2) →ₗ[ℤ] ℤ)
    (F : Fin (n + 3) → C(I × FirstHurewicz.Simplex (n + 1), Y)) : ℤ :=
  ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val * prismValue c (reverseTime (F i))

theorem transport_value {n : ℕ} (c : FirstHurewicz.Chains Y (n + 2) →ₗ[ℤ] ℤ)
    (hc : c.comp ((FirstHurewicz.singularComplex Y).d (n + 3) (n + 2)).hom = 0)
    (F : Fin (n + 3) → C(I × FirstHurewicz.Simplex (n + 1), Y)) (hF : FaceCompatible F)
    (g : C(FirstHurewicz.Simplex (n + 2), Y))
    (hg : ∀ i s, g (FirstHurewicz.simplexFace (n + 1) i s) = F i (1, s)) :
    c (FirstHurewicz.simplexChain Y (n + 2) (transport F hF g hg)) =
      c (FirstHurewicz.simplexChain Y (n + 2) g) + familyValue c F := by
  have h := prism_cocycle c hc (transportHomotopy F hF g hg)
  have h0 : atTime (transportHomotopy F hF g hg) 0 = g :=
    ContinuousMap.ext (transportHomotopy_zero F hF g hg)
  simp only [transportHomotopy_comp_face] at h
  rw [h0] at h
  change c (FirstHurewicz.simplexChain Y (n + 2) (atTime (transportHomotopy F hF g hg) 1)) = _
  unfold familyValue
  linarith

/-! ### The cocycle on based simplices -/

section Normalized

variable {n : ℕ} (y : Y) (e : HomotopyGroup.Pi (n + 2) Y y ≃* Multiplicative ℤ)
  (c : FirstHurewicz.Chains Y (n + 2) →ₗ[ℤ] ℤ)

/-- The normalization of the cocycle on based simplices. -/
def IsNormalized : Prop :=
  ∀ τ : BasedSimplex (n + 2) y, c (FirstHurewicz.simplexChain Y (n + 2) τ.val) =
    Multiplicative.toAdd (e (Quotient.mk' (basedSimplexLoop τ)))

theorem basedSimplexLoop_const :
    basedSimplexLoop (⟨ContinuousMap.const _ y, fun _ _ => rfl⟩ : BasedSimplex (n + 2) y) =
      GenLoop.const := by
  apply GenLoop.ext
  intro u
  rfl

theorem normalized_const (hnorm : IsNormalized y e c) :
    c (FirstHurewicz.simplexChain Y (n + 2) (ContinuousMap.const _ y)) = 0 := by
  have h := hnorm ⟨ContinuousMap.const _ y, fun _ _ => rfl⟩
  rw [basedSimplexLoop_const] at h
  change _ = Multiplicative.toAdd (e 1) at h
  simpa only [map_one, toAdd_one] using h

/-- A based simplex on which the cocycle vanishes is null-homotopic relative to
its boundary. -/
theorem nullHomotopy_of_value_zero (hnorm : IsNormalized y e c) (τ : BasedSimplex (n + 2) y)
    (hτ : c (FirstHurewicz.simplexChain Y (n + 2) τ.val) = 0) :
    Nonempty (τ.val.HomotopyRel (ContinuousMap.const _ y) (simplexBoundary (n + 2))) := by
  have h := homotopyRel_of_loop_eq τ ⟨ContinuousMap.const _ y, fun _ _ => rfl⟩ (by
    apply e.injective
    apply Multiplicative.toAdd.injective
    rw [← hnorm, ← hnorm]
    exact hτ.trans (normalized_const y e c hnorm).symm)
  exact h

theorem exists_based_value (hnorm : IsNormalized y e c) (a : ℤ) :
    ∃ τ : BasedSimplex (n + 2) y, c (FirstHurewicz.simplexChain Y (n + 2) τ.val) = a := by
  obtain ⟨τ, hτ⟩ := exists_basedSimplex_loop (e.symm (Multiplicative.ofAdd a))
  refine ⟨τ, ?_⟩
  rw [hnorm, hτ, MulEquiv.apply_symm_apply]
  rfl

end Normalized

/-! ### Filling in the cocycle degree -/

/-- A compatible family of `n + 2`-simplices with vanishing alternating cocycle
sum bounds an `n + 3`-simplex. -/
theorem exists_fill_of_cocycle_sum_eq_zero {n : ℕ} [PathConnectedSpace Y] (y : Y)
    (e : HomotopyGroup.Pi (n + 2) Y y ≃* Multiplicative ℤ)
    (c : FirstHurewicz.Chains Y (n + 2) →ₗ[ℤ] ℤ)
    (hc : c.comp ((FirstHurewicz.singularComplex Y).d (n + 3) (n + 2)).hom = 0)
    (hnorm : IsNormalized y e c)
    (g : Fin (n + 4) → C(FirstHurewicz.Simplex (n + 2), Y)) (hg : IsSphere g)
    (hsum : sphereSum c g = 0) :
    ∃ τ : C(FirstHurewicz.Simplex (n + 3), Y),
      ∀ i s, τ (FirstHurewicz.simplexFace (n + 2) i s) = g i s := by
  let y' := vertexValue g hg
  let G₀ := pushedFace g hg
  have hG₀ : ∀ s ∈ simplexBoundary (n + 2), G₀ s = y' := pushedFace_boundary g hg
  let γ : Path y' y := (PathConnectedSpace.joined y' y).somePath
  let F₁ := pushFamily g hg
  have hF₁ : FaceCompatible F₁ := pushFamily_compatible g hg
  let F₂ := pathFamily G₀ hG₀ γ
  have hF₂ : FaceCompatible F₂ := pathFamily_compatible G₀ hG₀ γ
  have hjunction : ∀ i, atTime (F₂ i) 0 = atTime (F₁ i) 1 := by
    intro i
    ext s
    cases i using Fin.cases with
    | zero =>
      change pathFaceZero G₀ hG₀ γ (0, s) = pushedFace g hg s
      exact extendBoundaryHomotopy_bottom _ _ _ s
    | succ i =>
      change γ 0 = pushFamily g hg i.succ (1, s)
      rw [pushFamily_time_one_succ, γ.source]
  have hstart : (fun i => atTime (F₁ i) 0) = g := by
    funext i
    ext s
    exact pushFamily_time_zero g hg i s
  let G₁ := atTime (pathFaceZero G₀ hG₀ γ) 1
  have hG₁ : ∀ s ∈ simplexBoundary (n + 2), G₁ s = y := by
    intro s hs
    change pathFaceZero G₀ hG₀ γ (1, s) = y
    unfold pathFaceZero
    rw [extendBoundaryHomotopy_boundary _ _ _ 1 s hs]
    exact γ.target
  have hend : (fun i => atTime (F₂ i) 1) =
      Fin.cases (motive := fun _ => C(FirstHurewicz.Simplex (n + 2), Y)) G₁
        (fun _ => ContinuousMap.const _ y) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      ext s
      exact γ.target
  have hS : sphereSum c (fun i => atTime (F₂ i) 1) = 0 := by
    rw [sphereSum_invariant c hc F₂ hF₂, funext hjunction, sphereSum_invariant c hc F₁ hF₁,
      hstart, hsum]
  rw [hend] at hS
  have hG₁c : c (FirstHurewicz.simplexChain Y (n + 2) G₁) = 0 := by
    unfold sphereSum at hS
    rw [Fin.sum_univ_succ] at hS
    simp only [Fin.cases_zero, Fin.cases_succ, normalized_const y e c hnorm, mul_zero,
      Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul] at hS
    exact hS
  obtain ⟨N⟩ := nullHomotopy_of_value_zero y e c hnorm ⟨G₁, hG₁⟩ hG₁c
  obtain ⟨τ₂, hτ₂⟩ := fill_of_based_faceZero y G₁ N
  obtain ⟨τ₁, hτ₁⟩ := fill_of_faceHomotopy F₂ hF₂ τ₂ (fun i s => by
    rw [hτ₂ i s]
    exact (congrArg (fun f => f s) (congrFun hend i)).symm)
  obtain ⟨τ, hτ⟩ := fill_of_faceHomotopy F₁ hF₁ τ₁ (fun i s => by
    rw [hτ₁ i s]
    exact congrArg (fun f => f s) (hjunction i))
  exact ⟨τ, fun i s => (hτ i s).trans (pushFamily_time_zero g hg i s)⟩

/-- When `π_{n+1}` vanishes, every compatible family of `n + 1`-simplices bounds an
`n + 2`-simplex with any prescribed cocycle value. -/
theorem exists_fill_with_value {n : ℕ} [PathConnectedSpace Y] (y : Y)
    (e : HomotopyGroup.Pi (n + 2) Y y ≃* Multiplicative ℤ)
    (c : FirstHurewicz.Chains Y (n + 2) →ₗ[ℤ] ℤ)
    (hc : c.comp ((FirstHurewicz.singularComplex Y).d (n + 3) (n + 2)).hom = 0)
    (hnorm : IsNormalized y e c)
    (hπ : ∀ y' : Y, Subsingleton (HomotopyGroup.Pi (n + 1) Y y'))
    (g : Fin (n + 3) → C(FirstHurewicz.Simplex (n + 1), Y)) (hg : IsSphere g) (a : ℤ) :
    ∃ smp : C(FirstHurewicz.Simplex (n + 2), Y),
      (∀ i s, smp (FirstHurewicz.simplexFace (n + 1) i s) = g i s) ∧
        c (FirstHurewicz.simplexChain Y (n + 2) smp) = a := by
  let y' := vertexValue g hg
  let G₀ := pushedFace g hg
  have hG₀ : ∀ s ∈ simplexBoundary (n + 1), G₀ s = y' := pushedFace_boundary g hg
  have := hπ y'
  let N := HigherHurewicz.simplexNullHomotopy
    (⟨G₀, hG₀⟩ : HigherHurewicz.BasedSimplex (n + 1) y')
  let γ : Path y' y := (PathConnectedSpace.joined y' y).somePath
  let F₁ := pushFamily g hg
  have hF₁ : FaceCompatible F₁ := pushFamily_compatible g hg
  let F₂ := nullFamily y' N
  have hF₂ : FaceCompatible F₂ := nullFamily_compatible y' N
  let F₃ : Fin (n + 3) → C(I × FirstHurewicz.Simplex (n + 1), Y) := constPathFamily γ
  have hF₃ : FaceCompatible F₃ := constPathFamily_compatible γ
  obtain ⟨β, hβ⟩ := exists_based_value y e c hnorm
    (a - (familyValue c F₁ + familyValue c F₂ + familyValue c F₃))
  have h₃ : ∀ i s, β.val (FirstHurewicz.simplexFace (n + 1) i s) = F₃ i (1, s) := by
    intro i s
    rw [β.property _ (simplexFace_mem_boundary (n + 1) i s)]
    exact γ.target.symm
  let σ₃ := transport F₃ hF₃ β.val h₃
  have h₂ : ∀ i s, σ₃ (FirstHurewicz.simplexFace (n + 1) i s) = F₂ i (1, s) := by
    intro i s
    rw [transport_face]
    change γ 0 = _
    rw [γ.source]
    cases i using Fin.cases with
    | zero =>
      change y' = N (1, s)
      rw [N.apply_one]
      rfl
    | succ i => rfl
  let σ₂ := transport F₂ hF₂ σ₃ h₂
  have h₁ : ∀ i s, σ₂ (FirstHurewicz.simplexFace (n + 1) i s) = F₁ i (1, s) := by
    intro i s
    rw [transport_face]
    cases i using Fin.cases with
    | zero =>
      change N (0, s) = pushedFace g hg s
      rw [N.apply_zero]
    | succ i =>
      change y' = pushFamily g hg i.succ (1, s)
      rw [pushFamily_time_one_succ]
  refine ⟨transport F₁ hF₁ σ₂ h₁, fun i s => ?_, ?_⟩
  · rw [transport_face]
    exact pushFamily_time_zero g hg i s
  · rw [transport_value c hc, transport_value c hc, transport_value c hc, hβ]
    ring

end

end Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.TopLifting
