import Submission.IntegralWeights

namespace Submission.HighestWeight

open LieModule

noncomputable section

variable {L M I : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
  [FiniteDimensional ℂ M] [Fintype I]

variable (b : LieAlgebra.Basis I ℂ L)

/-- The integral coordinate of a weight on a simple coroot. -/
def integralCoordinate (χ : Weight ℂ b.cartan M) (i : I) : ℤ :=
  Classical.choose (IntegralWeights.weight_apply_h'_eq_int (M := M) b χ i)

@[simp]
theorem integralCoordinate_spec (χ : Weight ℂ b.cartan M) (i : I) :
    (integralCoordinate (M := M) b χ i : ℂ) = χ (b.h' i) :=
  (Classical.choose_spec
    (IntegralWeights.weight_apply_h'_eq_int (M := M) b χ i)).symm

/-- An integer-valued height functional on the finite set of weights. -/
def height (c : I → ℤ) (χ : Weight ℂ b.cartan M) : ℤ :=
  ∑ i, c i * integralCoordinate (M := M) b χ i

theorem integralCoordinate_add_baseSupp
    (χ ψ : Weight ℂ b.cartan M) (i j : I)
    (hψ : (ψ : Module.Dual ℂ b.cartan) =
      b.baseSupp i + (χ : Module.Dual ℂ b.cartan)) :
    integralCoordinate (M := M) b ψ j =
      b.A i j + integralCoordinate (M := M) b χ j := by
  apply (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℂ)))
  rw [Int.cast_add, integralCoordinate_spec, integralCoordinate_spec]
  have h := LinearMap.congr_fun hψ (b.h' j)
  simpa using h

theorem height_add_baseSupp (c : I → ℤ)
    (hc : ∀ i, ∑ j, c j * b.A i j = 1)
    (χ ψ : Weight ℂ b.cartan M) (i : I)
    (hψ : (ψ : Module.Dual ℂ b.cartan) =
      b.baseSupp i + (χ : Module.Dual ℂ b.cartan)) :
    height (M := M) b c ψ = height (M := M) b c χ + 1 := by
  simp only [height]
  simp_rw [integralCoordinate_add_baseSupp (M := M) b χ ψ i _ hψ]
  calc
    ∑ j, c j * (b.A i j + integralCoordinate (M := M) b χ j) =
        ∑ j, (c j * b.A i j +
          c j * integralCoordinate (M := M) b χ j) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ j, c j * b.A i j) +
        ∑ j, c j * integralCoordinate (M := M) b χ j :=
      Finset.sum_add_distrib
    _ = ∑ j, c j * integralCoordinate (M := M) b χ j + 1 := by
      rw [hc i]
      omega

theorem weight_nonempty [Nontrivial M] : Nonempty (Weight ℂ b.cartan M) := by
  by_contra! h
  simpa only [iSup_of_empty, bot_ne_top] using
    (iSup_genWeightSpace_eq_top' ℂ b.cartan M)

theorem exists_height_max (c : I → ℤ) [Nontrivial M] :
    ∃ χ : Weight ℂ b.cartan M,
      ∀ ψ : Weight ℂ b.cartan M,
        height (M := M) b c ψ ≤ height (M := M) b c χ := by
  classical
  letI : Nonempty (Weight ℂ b.cartan M) := weight_nonempty (M := M) b
  obtain ⟨χ, _, hχ⟩ := Finset.exists_max_image Finset.univ
    (height (M := M) b c) Finset.univ_nonempty
  exact ⟨χ, fun ψ => hχ ψ (Finset.mem_univ ψ)⟩

private theorem e_mem_rootSpace (i : I) :
    b.e i ∈ LieAlgebra.rootSpace b.cartan (b.baseSupp i) := by
  rw [mem_genWeightSpace]
  intro x
  refine ⟨1, ?_⟩
  simp [toEnd_apply_apply]

theorem lie_e_eq_zero_of_height_max (c : I → ℤ)
    (hc : ∀ i, ∑ j, c j * b.A i j = 1)
    (χ : Weight ℂ b.cartan M)
    (hχ : ∀ ψ : Weight ℂ b.cartan M,
      height (M := M) b c ψ ≤ height (M := M) b c χ)
    (i : I) {m : M} (hm : m ∈ genWeightSpace M χ) :
    ⁅b.e i, m⁆ = 0 := by
  let ψfun : b.cartan → ℂ :=
    (b.baseSupp i : b.cartan → ℂ) + (χ : b.cartan → ℂ)
  have hmem : ⁅b.e i, m⁆ ∈ genWeightSpace M ψfun :=
    LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace
      (e_mem_rootSpace b i) hm
  by_contra hne
  let ψ : Weight ℂ b.cartan M :=
    ⟨ψfun, by
      intro hbot
      apply hne
      exact (LieSubmodule.mem_bot _).mp (hbot ▸ hmem)⟩
  have hheight : height (M := M) b c ψ = height (M := M) b c χ + 1 := by
    apply height_add_baseSupp (M := M) b c hc χ ψ i
    ext x
    rfl
  have hle := hχ ψ
  omega

theorem exists_highest_weight_vector (c : I → ℤ)
    (hc : ∀ i, ∑ j, c j * b.A i j = 1) [Nontrivial M] :
    ∃ (χ : Weight ℂ b.cartan M) (v : M),
      v ≠ 0 ∧
      (∀ x : b.cartan, ⁅(x : L), v⁆ = χ x • v) ∧
      ∀ i, ⁅b.e i, v⁆ = 0 := by
  obtain ⟨χ, hχ⟩ := exists_height_max (M := M) b c
  obtain ⟨v, hv, hvχ⟩ := exists_forall_lie_eq_smul ℂ b.cartan M χ
  refine ⟨χ, v, hv, ?_, ?_⟩
  · exact hvχ
  · intro i
    apply lie_e_eq_zero_of_height_max (M := M) b c hc χ hχ i
    rw [mem_genWeightSpace]
    intro x
    refine ⟨1, ?_⟩
    simp [toEnd_apply_apply, hvχ]

/-- The highest weight can be chosen dominant: its values on the simple
coroots are natural numbers. -/
theorem exists_dominant_highest_weight_vector (c : I → ℤ)
    (hc : ∀ i, ∑ j, c j * b.A i j = 1) [Nontrivial M] :
    ∃ (χ : Weight ℂ b.cartan M) (v : M),
      v ≠ 0 ∧
      (∀ x : b.cartan, ⁅(x : L), v⁆ = χ x • v) ∧
      (∀ i, ⁅b.e i, v⁆ = 0) ∧
      ∀ i, ∃ n : ℕ, χ (b.h' i) = n := by
  obtain ⟨χ, v, hv, hvχ, hve⟩ :=
    exists_highest_weight_vector (M := M) b c hc
  refine ⟨χ, v, hv, hvχ, hve, ?_⟩
  intro i
  let p : (b.sl2 i).HasPrimitiveVectorWith v (χ (b.h' i)) :=
    { ne_zero := hv
      lie_h := by
        change ⁅(b.h' i : L), v⁆ = χ (b.h' i) • v
        exact hvχ (b.h' i)
      lie_e := hve i }
  exact p.exists_nat

/-- A cyclic vector spanning the common kernel of the simple raising operators
forces a finite-dimensional module to be irreducible. -/
theorem isIrreducible_of_cyclic_highest_line (c : I → ℤ)
    (hc : ∀ i, ∑ j, c j * b.A i j = 1) [Nontrivial M]
    (v₀ : M)
    (cyclic : ∀ N : LieSubmodule ℂ L M, v₀ ∈ N → N = ⊤)
    (highest_line : ∀ v : M, (∀ i, ⁅b.e i, v⁆ = 0) →
      ∃ a : ℂ, v = a • v₀) :
    LieModule.IsIrreducible ℂ L M := by
  apply LieModule.IsIrreducible.mk
  intro N hN
  letI : Nontrivial N :=
    (LieSubmodule.nontrivial_iff_ne_bot ℂ L M).mpr hN
  obtain ⟨χ, w, hw, _, hwe⟩ :=
    exists_highest_weight_vector (M := N) b c hc
  have hwe' : ∀ i, ⁅b.e i, (w : M)⁆ = 0 := by
    intro i
    have h := congrArg (fun z : N => (z : M)) (hwe i)
    simpa using h
  obtain ⟨a, ha⟩ := highest_line (w : M) hwe'
  have ha0 : a ≠ 0 := by
    intro ha0
    apply hw
    apply Subtype.ext
    change (w : M) = 0
    simpa [ha0] using ha
  have hmem : a⁻¹ • (w : M) ∈ N := N.smul_mem a⁻¹ w.property
  have hrecover : a⁻¹ • (w : M) = v₀ := by
    rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  rw [hrecover] at hmem
  exact cyclic N hmem

end

end Submission.HighestWeight
