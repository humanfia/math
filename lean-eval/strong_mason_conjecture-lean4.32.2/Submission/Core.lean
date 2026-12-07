import Mathlib.Combinatorics.Matroid.Map
import Submission.Hyperbolic
import Submission.WeightedIndependence

namespace Submission.Core

open MvPolynomial
open WeightedIndependence

variable {α : Type*} [Fintype α]

/-- The finite type of nonloops of a matroid. -/
abbrev Nonloops (M : Matroid α) := {e : α // M.IsNonloop e}

noncomputable instance nonloopsFintype (M : Matroid α) :
    Fintype (Nonloops M) :=
  Fintype.ofFinite _

/-- Restrict a matroid to its nonloops and use those nonloops as the ambient
type. -/
def core (M : Matroid α) : Matroid (Nonloops M) :=
  M.restrictSubtype {e | M.IsNonloop e}

omit [Fintype α] in
@[simp] theorem core_ground (M : Matroid α) : (core M).E = Set.univ := by
  change (M.restrictSubtype {e | M.IsNonloop e}).E = Set.univ
  exact Matroid.restrictSubtype_ground

/-- The subtype embedding of the nonloops into the ambient type. -/
def nonloopsEmbedding (M : Matroid α) : Nonloops M ↪ α :=
  ⟨Subtype.val, Subtype.val_injective⟩

omit [Fintype α] in
private theorem nonloopsEmbedding_image (M : Matroid α) (S : Set (Nonloops M)) :
    (nonloopsEmbedding M : Nonloops M → α) '' S = Subtype.val '' S := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

omit [Fintype α] in
theorem core_indep_iff (M : Matroid α) {I : Set (Nonloops M)} :
    (core M).Indep I ↔
      M.Indep ((nonloopsEmbedding M : Nonloops M → α) '' I) := by
  change (M.restrictSubtype {e | M.IsNonloop e}).Indep I ↔ _
  rw [Matroid.restrictSubtype_indep_iff, nonloopsEmbedding_image]
  rfl

omit [Fintype α] in
theorem core_isNonloop (M : Matroid α) (e : Nonloops M) :
    (core M).IsNonloop e := by
  rw [← Matroid.indep_singleton, core_indep_iff, Set.image_singleton]
  exact e.property.indep

/-- Inclusion of the homogenizing coordinate and all nonloop coordinates. -/
def coordinateInclusion (M : Matroid α) : Option (Nonloops M) → Option α :=
  Option.map ((↑) : Nonloops M → α)

omit [Fintype α] in
theorem coordinateInclusion_injective (M : Matroid α) :
    Function.Injective (coordinateInclusion M) := by
  intro i j hij
  cases i with
  | none =>
      cases j with
      | none => rfl
      | some j => simp [coordinateInclusion] at hij
  | some i =>
      cases j with
      | none => simp [coordinateInclusion] at hij
      | some j =>
          simp only [coordinateInclusion, Option.map_some, Option.some.injEq] at hij ⊢
          exact Subtype.ext hij

private theorem map_nonloops_mem_indepUpTo (M : Matroid α) (d : ℕ)
    (J : Finset (Nonloops M)) (hJ : J ∈ indepUpTo (core M) d) :
    J.map (nonloopsEmbedding M) ∈ indepUpTo M d := by
  rw [mem_indepUpTo] at hJ ⊢
  refine ⟨?_, ?_⟩
  · rw [Finset.card_map]
    exact hJ.1
  rw [core_indep_iff] at hJ
  rw [Finset.coe_map]
  exact hJ.2

omit [Fintype α] in
private theorem setMonomial_rename_include (M : Matroid α) (J : Finset (Nonloops M)) :
    rename (coordinateInclusion M) (setMonomial J) =
      setMonomial (J.map (nonloopsEmbedding M)) := by
  classical
  simp [setMonomial, coordinateInclusion, nonloopsEmbedding]

/-- Removing loops merely renames the variables of the weighted independence
polynomial; no coefficient changes. -/
theorem rename_core_independencePoly (N d : ℕ) (M : Matroid α) :
    rename (coordinateInclusion M) (independencePoly N d (core M)) =
      independencePoly N d M := by
  classical
  simp only [independencePoly, map_sum, map_mul, map_pow, rename_C, rename_X]
  apply Finset.sum_bij
      (s := indepUpTo (core M) d) (t := indepUpTo M d)
      (fun J _ ↦ J.map (nonloopsEmbedding M))
  · exact map_nonloops_mem_indepUpTo M d
  · intro J₁ hJ₁ J₂ hJ₂ hEq
    exact Finset.map_injective (nonloopsEmbedding M) hEq
  · intro I hI
    have hI' := (mem_indepUpTo M d I).mp hI
    let emb : ↥I ↪ Nonloops M :=
      ⟨fun e ↦ ⟨e.1, hI'.2.isNonloop_of_mem e.2⟩,
        fun _ _ h ↦
          Subtype.ext (congrArg (fun e : Nonloops M ↦ e.1) h)⟩
    let J : Finset (Nonloops M) := I.attach.map emb
    have hmap : J.map (nonloopsEmbedding M) = I := by
      ext e
      constructor
      · intro he
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
        change (x : α) ∈ I
        change x ∈ I.attach.map emb at hx
        obtain ⟨y, -, hxy⟩ := Finset.mem_map.mp hx
        have hyx : (y : α) = (x : α) :=
          congrArg (fun z : Nonloops M ↦ (z : α)) hxy
        rw [← hyx]
        exact y.property
      · intro he
        let y : ↥I := ⟨e, he⟩
        have hy : y ∈ I.attach := by simp [y]
        have hyJ : emb y ∈ J := by
          change emb y ∈ I.attach.map emb
          exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
        exact Finset.mem_map.mpr ⟨emb y, hyJ, rfl⟩
    have hcardJ : J.card = I.card := by
      calc
        J.card = (J.map (nonloopsEmbedding M)).card := (Finset.card_map _).symm
        _ = I.card := congrArg Finset.card hmap
    have hJ : J ∈ indepUpTo (core M) d := by
      rw [mem_indepUpTo]
      refine ⟨by simpa only [hcardJ] using hI'.1, ?_⟩
      rw [core_indep_iff]
      have hcoe : ((J.map (nonloopsEmbedding M) : Finset α) : Set α) =
          (I : Set α) := congrArg (fun K : Finset α ↦ (K : Set α)) hmap
      rw [Finset.coe_map] at hcoe
      rw [hcoe]
      exact hI'.2
    exact ⟨J, hJ, hmap⟩
  · intro J hJ
    have hcard : (J.map (nonloopsEmbedding M)).card = J.card :=
      Finset.card_map _
    rw [setMonomial_rename_include]
    simp only [hcard, coordinateInclusion, Option.map_none]

/-- Restriction of a direction to the homogenizing coordinate and nonloop
coordinates. -/
def restrictCoordinates (M : Matroid α) :
    (Option α → ℝ) →ₗ[ℝ] (Option (Nonloops M) → ℝ) where
  toFun x := x ∘ coordinateInclusion M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype α] in
@[simp] theorem restrictCoordinates_apply (M : Matroid α) (x : Option α → ℝ)
    (i : Option (Nonloops M)) :
    restrictCoordinates M x i = x (coordinateInclusion M i) := rfl

theorem hessian_include (N d : ℕ) (M : Matroid α) (p : Option α → ℝ)
    (i j : Option (Nonloops M)) :
    Polynomial.hessian (independencePoly N d M) p
        (coordinateInclusion M i) (coordinateInclusion M j) =
      Polynomial.hessian (independencePoly N d (core M))
        (p ∘ coordinateInclusion M) i j := by
  rw [← rename_core_independencePoly N d M]
  simp only [Polynomial.hessian]
  rw [MvPolynomial.pderiv_rename (coordinateInclusion_injective M) j,
    MvPolynomial.pderiv_rename (coordinateInclusion_injective M) i,
    MvPolynomial.eval_rename]

private theorem restrictCoordinates_basis_none (M : Matroid α) :
    restrictCoordinates M (Pi.basisFun ℝ (Option α) none) =
      Pi.basisFun ℝ (Option (Nonloops M)) none := by
  classical
  ext i
  cases i <;> simp [restrictCoordinates, coordinateInclusion, Pi.basisFun_apply]

private theorem restrictCoordinates_basis_some (M : Matroid α) (e : α)
    (he : M.IsNonloop e) :
    restrictCoordinates M (Pi.basisFun ℝ (Option α) (some e)) =
      Pi.basisFun ℝ (Option (Nonloops M)) (some ⟨e, he⟩) := by
  classical
  ext i
  cases i with
  | none => simp [restrictCoordinates, coordinateInclusion, Pi.basisFun_apply]
  | some f =>
      simp only [restrictCoordinates_apply, coordinateInclusion, Option.map_some,
        Pi.basisFun_apply]
      by_cases h : f.1 = e
      · subst e
        simp
      · have h' : f ≠ ⟨e, he⟩ := fun hfe ↦ h (congrArg Subtype.val hfe)
        simp [h, h']

private theorem restrictCoordinates_basis_loop (M : Matroid α) (e : α)
    (he : ¬M.IsNonloop e) :
    restrictCoordinates M (Pi.basisFun ℝ (Option α) (some e)) = 0 := by
  classical
  ext i
  cases i with
  | none => simp [restrictCoordinates, coordinateInclusion, Pi.basisFun_apply]
  | some f =>
      have hne : f.1 ≠ e := fun h ↦ he (h ▸ f.2)
      simp [restrictCoordinates, coordinateInclusion, Pi.basisFun_apply, hne]

/-- The Hessian form before deleting loops is the pullback of the core
Hessian form.  Loop coordinates are null directions. -/
theorem hessianForm_eq_core_comp (N d : ℕ) (M : Matroid α) (p : Option α → ℝ) :
    Polynomial.hessianForm (independencePoly N d M) p =
      (Polynomial.hessianForm (independencePoly N d (core M))
        (p ∘ coordinateInclusion M)).comp
          (restrictCoordinates M) (restrictCoordinates M) := by
  classical
  apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ (Option α))
  intro i j
  cases i with
  | none =>
      cases j with
      | none =>
          simp only [Polynomial.hessianForm_basis, LinearMap.BilinForm.comp_apply,
            restrictCoordinates_basis_none]
          exact hessian_include N d M p none none
      | some e =>
          by_cases he : M.IsNonloop e
          · simp only [Polynomial.hessianForm_basis, LinearMap.BilinForm.comp_apply,
              restrictCoordinates_basis_none, restrictCoordinates_basis_some M e he]
            exact hessian_include N d M p none (some ⟨e, he⟩)
          · rw [Polynomial.hessianForm_basis, Polynomial.hessian,
              WeightedIndependence.pderiv_some_eq_zero_of_not_isNonloop N d M e he,
              map_zero, LinearMap.BilinForm.comp_apply,
              restrictCoordinates_basis_none, restrictCoordinates_basis_loop M e he]
            simp
  | some e =>
      by_cases he : M.IsNonloop e
      · cases j with
        | none =>
            simp only [Polynomial.hessianForm_basis, LinearMap.BilinForm.comp_apply,
              restrictCoordinates_basis_some M e he, restrictCoordinates_basis_none]
            exact hessian_include N d M p (some ⟨e, he⟩) none
        | some f =>
            by_cases hf : M.IsNonloop f
            · simp only [Polynomial.hessianForm_basis, LinearMap.BilinForm.comp_apply,
                restrictCoordinates_basis_some M e he,
                restrictCoordinates_basis_some M f hf]
              exact hessian_include N d M p (some ⟨e, he⟩) (some ⟨f, hf⟩)
            · rw [Polynomial.hessianForm_basis, Polynomial.hessian,
                WeightedIndependence.pderiv_some_eq_zero_of_not_isNonloop N d M f hf,
                map_zero, map_zero, LinearMap.BilinForm.comp_apply,
                restrictCoordinates_basis_some M e he,
                restrictCoordinates_basis_loop M f hf]
              simp
      · rw [Polynomial.hessianForm_basis, Polynomial.hessian,
          Polynomial.pderiv_comm, WeightedIndependence.pderiv_some_eq_zero_of_not_isNonloop N d M e he,
          map_zero, map_zero, LinearMap.BilinForm.comp_apply,
          restrictCoordinates_basis_loop M e he]
        simp

theorem hessianForm_hyperbolic_of_core (N d : ℕ) (M : Matroid α)
    (p : Option α → ℝ)
    (h : Hyperbolic.IsHyperbolicAt
      (Polynomial.hessianForm (independencePoly N d (core M))
        (p ∘ coordinateInclusion M))
      (p ∘ coordinateInclusion M)) :
    Hyperbolic.IsHyperbolicAt (Polynomial.hessianForm (independencePoly N d M) p) p := by
  rw [hessianForm_eq_core_comp]
  exact h.comp (restrictCoordinates M) rfl

end Submission.Core
