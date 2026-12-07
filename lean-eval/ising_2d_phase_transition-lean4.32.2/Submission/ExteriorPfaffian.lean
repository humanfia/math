import Mathlib

open scoped BigOperators

namespace Submission.ExteriorPfaffian

open ExteriorAlgebra

variable {α : Type*} [Fintype α] [LinearOrder α]

abbrev Coordinate (α : Type*) := α → ℝ

noncomputable abbrev coordinateBasis :
    Module.Basis α ℝ (Coordinate α) :=
  Pi.basisFun ℝ α

noncomputable def wedgeBasis (s : Finset α) :
    ExteriorAlgebra ℝ (Coordinate α) :=
  coordinateBasis.ExteriorAlgebra s

noncomputable def topPowerset :
    Set.powersetCard α (Fintype.card α) :=
  ⟨Finset.univ, Finset.card_univ⟩

noncomputable def topIndex : Fin (Fintype.card α) → α :=
  Set.powersetCard.ofFinEmbEquiv.symm (topPowerset (α := α))

theorem topIndex_bijective : Function.Bijective (topIndex (α := α)) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · exact (Set.powersetCard.ofFinEmbEquiv.symm
      (topPowerset (α := α))).injective
  · simp

noncomputable def topIndexEquiv : Fin (Fintype.card α) ≃ α :=
  Equiv.ofBijective topIndex topIndex_bijective

@[simp]
theorem topIndexEquiv_apply (i : Fin (Fintype.card α)) :
    topIndexEquiv i = topIndex i := rfl

noncomputable def topExteriorCoefficient :
    (⋀[ℝ]^(Fintype.card α) (Coordinate α)) →ₗ[ℝ] ℝ :=
  exteriorPower.ιMultiDual ℝ (Fintype.card α) coordinateBasis
    (topPowerset (α := α))

noncomputable def topCoefficientOnTop :
    (⋀[ℝ]^(Fintype.card α) (Coordinate α)) →ₗ[ℝ] ℝ :=
  (coordinateBasis.ExteriorAlgebra.coord Finset.univ).comp
    (Submodule.subtype (⋀[ℝ]^(Fintype.card α) (Coordinate α)))

theorem topExteriorCoefficient_eq_topCoefficientOnTop :
    topExteriorCoefficient (α := α) = topCoefficientOnTop (α := α) := by
  apply (coordinateBasis.exteriorPower (Fintype.card α)).ext
  intro s
  have hsval : s.val = (Finset.univ : Finset α) :=
    s.val.card_eq_iff_eq_univ.mp (by simp)
  have hs : s = topPowerset (α := α) := by
    apply Subtype.ext
    exact hsval
  subst s
  rw [topExteriorCoefficient, topCoefficientOnTop]
  simp only [LinearMap.comp_apply, Submodule.coe_subtype]
  rw [exteriorPower.basis_apply]
  rw [exteriorPower.ιMultiDual_apply_diag]
  simp only [exteriorPower.ιMulti_family_apply_coe]
  rw [← ExteriorAlgebra.basis_apply_powersetCard]
  simp [hsval]

@[simp]
theorem topExteriorCoefficient_ιMulti
    (v : Fin (Fintype.card α) → Coordinate α) :
    topExteriorCoefficient (exteriorPower.ιMulti ℝ _ v) =
      (Matrix.of fun i j => v i (topIndex j)).det := by
  simp [topExteriorCoefficient, topIndex]

noncomputable def topCoefficient
    (x : ExteriorAlgebra ℝ (Coordinate α)) : ℝ :=
  (coordinateBasis.ExteriorAlgebra.repr x) Finset.univ

theorem topExteriorCoefficient_eq_topCoefficient
    (x : ⋀[ℝ]^(Fintype.card α) (Coordinate α)) :
    topExteriorCoefficient x = topCoefficient (x : ExteriorAlgebra ℝ (Coordinate α)) := by
  rw [topExteriorCoefficient_eq_topCoefficientOnTop]
  rfl

@[simp]
theorem topCoefficient_zero :
    topCoefficient (0 : ExteriorAlgebra ℝ (Coordinate α)) = 0 := by
  simp [topCoefficient]

@[simp]
theorem topCoefficient_add
    (x y : ExteriorAlgebra ℝ (Coordinate α)) :
    topCoefficient (x + y) = topCoefficient x + topCoefficient y := by
  simp [topCoefficient]

@[simp]
theorem topCoefficient_smul (r : ℝ)
    (x : ExteriorAlgebra ℝ (Coordinate α)) :
    topCoefficient (r • x) = r * topCoefficient x := by
  simp [topCoefficient]

@[simp]
theorem topCoefficient_sum {ι : Type*} [Fintype ι]
    (f : ι → ExteriorAlgebra ℝ (Coordinate α)) :
    topCoefficient (∑ i, f i) = ∑ i, topCoefficient (f i) := by
  simp [topCoefficient]

@[simp]
theorem topCoefficient_finset_sum {ι : Type*}
    (s : Finset ι) (f : ι → ExteriorAlgebra ℝ (Coordinate α)) :
    topCoefficient (∑ i ∈ s, f i) =
      ∑ i ∈ s, topCoefficient (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

@[simp]
theorem topCoefficient_nsmul (n : ℕ)
    (x : ExteriorAlgebra ℝ (Coordinate α)) :
    topCoefficient (n • x) = n • topCoefficient x := by
  simpa only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using
    topCoefficient_smul (α := α) (n : ℝ) x

@[simp]
theorem topCoefficient_list_sum
    (l : List (ExteriorAlgebra ℝ (Coordinate α))) :
    topCoefficient l.sum = (l.map topCoefficient).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

theorem topCoefficient_ιMulti_equiv
    (e : Fin (Fintype.card α) ≃ α) :
    topCoefficient
        (ExteriorAlgebra.ιMulti ℝ (Fintype.card α)
          (coordinateBasis ∘ e)) =
      (((Equiv.Perm.sign (e.trans topIndexEquiv.symm) : ℤˣ) : ℤ) : ℝ) := by
  let x : ⋀[ℝ]^(Fintype.card α) (Coordinate α) :=
    exteriorPower.ιMulti ℝ (Fintype.card α) (coordinateBasis ∘ e)
  change topCoefficient
    (x : ExteriorAlgebra ℝ (Coordinate α)) = _
  rw [← topExteriorCoefficient_eq_topCoefficient x]
  dsimp only [x]
  rw [topExteriorCoefficient_ιMulti]
  let σ : Equiv.Perm (Fin (Fintype.card α)) :=
    e.trans topIndexEquiv.symm
  have hmatrix :
      (Matrix.of fun i j : Fin (Fintype.card α) =>
        (coordinateBasis ∘ e) i (topIndex j)) =
        σ.permMatrix ℝ := by
    ext i j
    have hiff :
        topIndex j = e i ↔
          j = (topIndexEquiv (α := α)).symm (e i) := by
      rw [← topIndexEquiv_apply]
      exact
        (topIndexEquiv (α := α)).apply_eq_iff_eq_symm_apply
    simp [σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      coordinateBasis, Pi.single_apply, hiff, eq_comm]
  rw [hmatrix, Matrix.det_permutation]

theorem topCoefficient_ιMulti_equiv_sq
    (e : Fin (Fintype.card α) ≃ α) :
    topCoefficient
        (ExteriorAlgebra.ιMulti ℝ (Fintype.card α)
          (coordinateBasis ∘ e)) ^ 2 = 1 := by
  rw [topCoefficient_ιMulti_equiv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e.trans topIndexEquiv.symm)) with
      h | h <;> simp [h]

@[simp]
theorem topCoefficient_wedgeBasis_univ :
    topCoefficient (wedgeBasis (α := α) Finset.univ) = 1 := by
  simp [topCoefficient, wedgeBasis]

@[simp]
theorem topCoefficient_wedgeBasis_of_ne
    {s : Finset α} (hs : s ≠ Finset.univ) :
    topCoefficient (wedgeBasis (α := α) s) = 0 := by
  simp [topCoefficient, wedgeBasis, hs]

noncomputable def edgeWedge (i j : α) :
    ExteriorAlgebra ℝ (Coordinate α) :=
  ExteriorAlgebra.ι ℝ (coordinateBasis i) *
    ExteriorAlgebra.ι ℝ (coordinateBasis j)

theorem edgeWedge_eq_ιMulti (i j : α) :
    edgeWedge i j = ExteriorAlgebra.ιMulti ℝ 2
      ![coordinateBasis i, coordinateBasis j] := by
  simp [edgeWedge, ExteriorAlgebra.ιMulti_apply]

omit [LinearOrder α] in
theorem edgeWedge_swap (i j : α) :
    edgeWedge j i = -edgeWedge i j := by
  rw [edgeWedge, edgeWedge, eq_neg_iff_add_eq_zero]
  exact ExteriorAlgebra.ι_add_mul_swap _ _

@[simp]
theorem edgeWedge_self (i : α) : edgeWedge i i = 0 := by
  simp [edgeWedge]

omit [LinearOrder α] in
theorem edgeWedge_comm (i j k l : α) :
    edgeWedge i j * edgeWedge k l =
      edgeWedge k l * edgeWedge i j := by
  have hswap (x y : Coordinate α) :
      ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y =
        -(ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) := by
    rw [eq_neg_iff_add_eq_zero]
    exact ExteriorAlgebra.ι_add_mul_swap _ _
  simp only [edgeWedge]
  calc
    (ExteriorAlgebra.ι ℝ (coordinateBasis i) *
          ExteriorAlgebra.ι ℝ (coordinateBasis j)) *
        (ExteriorAlgebra.ι ℝ (coordinateBasis k) *
          ExteriorAlgebra.ι ℝ (coordinateBasis l)) =
        ExteriorAlgebra.ι ℝ (coordinateBasis i) *
          (ExteriorAlgebra.ι ℝ (coordinateBasis j) *
            ExteriorAlgebra.ι ℝ (coordinateBasis k)) *
          ExteriorAlgebra.ι ℝ (coordinateBasis l) := by ac_rfl
    _ = ExteriorAlgebra.ι ℝ (coordinateBasis i) *
          (-(ExteriorAlgebra.ι ℝ (coordinateBasis k) *
            ExteriorAlgebra.ι ℝ (coordinateBasis j))) *
          ExteriorAlgebra.ι ℝ (coordinateBasis l) := by
      rw [hswap]
    _ = -((ExteriorAlgebra.ι ℝ (coordinateBasis i) *
          ExteriorAlgebra.ι ℝ (coordinateBasis k)) *
          ExteriorAlgebra.ι ℝ (coordinateBasis j) *
          ExteriorAlgebra.ι ℝ (coordinateBasis l)) := by
      simp only [mul_neg, neg_mul]
      ac_rfl
    _ = -((-(ExteriorAlgebra.ι ℝ (coordinateBasis k) *
          ExteriorAlgebra.ι ℝ (coordinateBasis i))) *
          ExteriorAlgebra.ι ℝ (coordinateBasis j) *
          ExteriorAlgebra.ι ℝ (coordinateBasis l)) := by
      rw [hswap (coordinateBasis i) (coordinateBasis k)]
    _ = ExteriorAlgebra.ι ℝ (coordinateBasis k) *
          ExteriorAlgebra.ι ℝ (coordinateBasis i) *
          ExteriorAlgebra.ι ℝ (coordinateBasis j) *
          ExteriorAlgebra.ι ℝ (coordinateBasis l) := by
      simp only [neg_mul, neg_neg]
    _ = ExteriorAlgebra.ι ℝ (coordinateBasis k) *
          (ExteriorAlgebra.ι ℝ (coordinateBasis i) *
            (ExteriorAlgebra.ι ℝ (coordinateBasis j) *
              ExteriorAlgebra.ι ℝ (coordinateBasis l))) := by ac_rfl
    _ = ExteriorAlgebra.ι ℝ (coordinateBasis k) *
          (ExteriorAlgebra.ι ℝ (coordinateBasis i) *
            (-(ExteriorAlgebra.ι ℝ (coordinateBasis l) *
              ExteriorAlgebra.ι ℝ (coordinateBasis j)))) := by
      rw [hswap (coordinateBasis j) (coordinateBasis l)]
    _ = ExteriorAlgebra.ι ℝ (coordinateBasis k) *
          (-((ExteriorAlgebra.ι ℝ (coordinateBasis i) *
            ExteriorAlgebra.ι ℝ (coordinateBasis l)) *
              ExteriorAlgebra.ι ℝ (coordinateBasis j))) := by
      simp only [mul_neg]
      ac_rfl
    _ = ExteriorAlgebra.ι ℝ (coordinateBasis k) *
          (-((-(ExteriorAlgebra.ι ℝ (coordinateBasis l) *
            ExteriorAlgebra.ι ℝ (coordinateBasis i))) *
              ExteriorAlgebra.ι ℝ (coordinateBasis j))) := by
      rw [hswap (coordinateBasis i) (coordinateBasis l)]
    _ = ExteriorAlgebra.ι ℝ (coordinateBasis k) *
          ExteriorAlgebra.ι ℝ (coordinateBasis l) *
          ExteriorAlgebra.ι ℝ (coordinateBasis i) *
          ExteriorAlgebra.ι ℝ (coordinateBasis j) := by
      simp only [neg_mul, neg_neg]
      ac_rfl
    _ = (ExteriorAlgebra.ι ℝ (coordinateBasis k) *
          ExteriorAlgebra.ι ℝ (coordinateBasis l)) *
        (ExteriorAlgebra.ι ℝ (coordinateBasis i) *
          ExteriorAlgebra.ι ℝ (coordinateBasis j)) := by ac_rfl

abbrev OrderedPair (α : Type*) [LT α] :=
  {p : α × α // p.1 < p.2}

def pairDecompositionFun : (OrderedPair α × Bool) ⊕ α → α × α
  | Sum.inl (p, false) => p.1
  | Sum.inl (p, true) => (p.1.2, p.1.1)
  | Sum.inr i => (i, i)

noncomputable def pairDecompositionInv (p : α × α) :
    (OrderedPair α × Bool) ⊕ α :=
  if h : p.1 < p.2 then Sum.inl (⟨p, h⟩, false)
  else if h : p.2 < p.1 then
    Sum.inl (⟨(p.2, p.1), h⟩, true)
  else Sum.inr p.1

noncomputable def pairDecomposition :
    (OrderedPair α × Bool) ⊕ α ≃ α × α where
  toFun := pairDecompositionFun
  invFun := pairDecompositionInv
  left_inv := by
    rintro (⟨p, b⟩ | i)
    · fin_cases b <;>
        simp [pairDecompositionFun, pairDecompositionInv, p.2, p.2.not_gt]
    · simp [pairDecompositionFun, pairDecompositionInv]
  right_inv := by
    rintro ⟨i, j⟩
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [pairDecompositionFun, pairDecompositionInv, hij]
    · subst j
      simp [pairDecompositionFun, pairDecompositionInv]
    · simp [pairDecompositionFun, pairDecompositionInv, hij, hij.not_gt]

theorem sum_pairDecomposition {M : Type*} [AddCommMonoid M]
    (f : α → α → M) :
    (∑ i : α, ∑ j : α, f i j) =
      (∑ p : OrderedPair α, (f p.1.1 p.1.2 + f p.1.2 p.1.1)) +
        ∑ i : α, f i i := by
  calc
    (∑ i : α, ∑ j : α, f i j) =
        ∑ p : α × α, f p.1 p.2 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ x : (OrderedPair α × Bool) ⊕ α,
        f (pairDecomposition (α := α) x).1
          (pairDecomposition (α := α) x).2 := by
      exact ((pairDecomposition (α := α)).sum_comp
        (fun p : α × α => f p.1 p.2)).symm
    _ = (∑ p : OrderedPair α,
          (f p.1.1 p.1.2 + f p.1.2 p.1.1)) +
        ∑ i : α, f i i := by
      rw [Fintype.sum_sum_type]
      rw [Fintype.sum_prod_type]
      simp [pairDecomposition, pairDecompositionFun]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      rw [add_comm]

noncomputable def wordWeight (A : Matrix α α ℝ) {n : ℕ}
    (f : Fin n → OrderedPair α) : ℝ :=
  ∏ k, A (f k).1.1 (f k).1.2

noncomputable def wordExterior {n : ℕ}
    (f : Fin n → OrderedPair α) :
    ExteriorAlgebra ℝ (Coordinate α) :=
  (List.ofFn fun k => edgeWedge (f k).1.1 (f k).1.2).prod

omit [Fintype α] in
@[simp]
theorem wordWeight_zero (A : Matrix α α ℝ)
    (f : Fin 0 → OrderedPair α) : wordWeight A f = 1 := by
  simp [wordWeight]

@[simp]
theorem wordExterior_zero (f : Fin 0 → OrderedPair α) :
    wordExterior f = 1 := by
  simp [wordExterior]

omit [Fintype α] in
theorem wordWeight_cons {n : ℕ} (A : Matrix α α ℝ)
    (p : OrderedPair α) (f : Fin n → OrderedPair α) :
    wordWeight A (Fin.cons p f) =
      A p.1.1 p.1.2 * wordWeight A f := by
  simp [wordWeight, Fin.prod_univ_succ]

theorem wordExterior_cons {n : ℕ} (p : OrderedPair α)
    (f : Fin n → OrderedPair α) :
    wordExterior (Fin.cons p f) =
      edgeWedge p.1.1 p.1.2 * wordExterior f := by
  simp [wordExterior, List.ofFn_succ]

noncomputable def wordSign {n : ℕ} (f : Fin n → OrderedPair α) : ℝ :=
  topCoefficient (wordExterior f)

noncomputable def twoForm (A : Matrix α α ℝ) :
    ExteriorAlgebra ℝ (Coordinate α) :=
  ∑ p : OrderedPair α, A p.1.1 p.1.2 • edgeWedge p.1.1 p.1.2

/-- Order-free presentation of the two-form associated with a skew matrix.
For a skew matrix this agrees with `twoForm`; retaining the full double sum
makes relabelling arguments transparent. -/
noncomputable def skewTwoForm (A : Matrix α α ℝ) :
    ExteriorAlgebra ℝ (Coordinate α) :=
  (1 / 2 : ℝ) • ∑ i : α, ∑ j : α, A i j • edgeWedge i j

theorem skewTwoForm_mem_exteriorPower_two (A : Matrix α α ℝ) :
    skewTwoForm A ∈ (⋀[ℝ]^2 (Coordinate α)) := by
  classical
  rw [skewTwoForm]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  rw [edgeWedge_eq_ιMulti]
  exact ExteriorAlgebra.ιMulti_range ℝ 2 ⟨_, rfl⟩

theorem skewTwoForm_pow_mem (A : Matrix α α ℝ) (n : ℕ) :
    skewTwoForm A ^ n ∈ (⋀[ℝ]^(2 * n) (Coordinate α)) := by
  change skewTwoForm A ^ n ∈
    (LinearMap.range (ExteriorAlgebra.ι ℝ) ^ (2 * n) :
      Submodule ℝ (ExteriorAlgebra ℝ (Coordinate α)))
  convert SetLike.pow_mem_graded n (skewTwoForm_mem_exteriorPower_two A) using 1
  simp [mul_comm]

noncomputable def skewTopTwoFormPower (n : ℕ)
    (hcard : Fintype.card α = 2 * n) (A : Matrix α α ℝ) :
    ⋀[ℝ]^(Fintype.card α) (Coordinate α) :=
  ⟨skewTwoForm A ^ n, by
    rw [hcard]
    exact skewTwoForm_pow_mem A n⟩

noncomputable def skewPfaffian (n : ℕ)
    (hcard : Fintype.card α = 2 * n) (A : Matrix α α ℝ) : ℝ :=
  topExteriorCoefficient (skewTopTwoFormPower n hcard A) / n.factorial

theorem skewTwoForm_eq_twoForm (A : Matrix α α ℝ)
    (hskew : ∀ i j, A j i = -A i j) :
    skewTwoForm A = twoForm A := by
  classical
  rw [skewTwoForm, sum_pairDecomposition]
  have hdiag :
      (∑ i : α, A i i • edgeWedge i i) =
        (0 : ExteriorAlgebra ℝ (Coordinate α)) := by simp
  rw [hdiag, add_zero, twoForm]
  calc
    (1 / 2 : ℝ) •
        ∑ p : OrderedPair α,
          (A p.1.1 p.1.2 • edgeWedge p.1.1 p.1.2 +
            A p.1.2 p.1.1 • edgeWedge p.1.2 p.1.1) =
        (1 / 2 : ℝ) •
          ∑ p : OrderedPair α,
            (2 : ℝ) • (A p.1.1 p.1.2 • edgeWedge p.1.1 p.1.2) := by
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      rw [hskew p.1.1 p.1.2, edgeWedge_swap]
      module
    _ = ∑ p : OrderedPair α,
          A p.1.1 p.1.2 • edgeWedge p.1.1 p.1.2 := by
      rw [← Finset.smul_sum]
      rw [smul_smul]
      norm_num

noncomputable def coordinatePerm (σ : Equiv.Perm α) :
    Coordinate α →ₗ[ℝ] Coordinate α where
  toFun v i := v (σ.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def topPerm (σ : Equiv.Perm α) :
    Equiv.Perm (Fin (Fintype.card α)) :=
  ((topIndexEquiv (α := α)).trans σ).trans (topIndexEquiv (α := α)).symm

theorem topIndex_topPerm (σ : Equiv.Perm α)
    (i : Fin (Fintype.card α)) :
    topIndex (topPerm σ i) = σ (topIndex i) := by
  change topIndexEquiv (topPerm σ i) = σ (topIndexEquiv i)
  simp [topPerm]

@[simp]
theorem coordinatePerm_coordinateBasis (σ : Equiv.Perm α) (i : α) :
    coordinatePerm σ (coordinateBasis i) = coordinateBasis (σ i) := by
  classical
  ext j
  by_cases h : j = σ i
  · subst j
    simp [coordinatePerm, coordinateBasis]
  · have hsymm : σ.symm j ≠ i := by
      intro h'
      apply h
      rw [← σ.apply_symm_apply j, h']
    simp [coordinatePerm, coordinateBasis, h, hsymm]

@[simp]
theorem exteriorMap_coordinatePerm_edgeWedge
    (σ : Equiv.Perm α) (i j : α) :
    ExteriorAlgebra.map (coordinatePerm σ) (edgeWedge i j) =
      edgeWedge (σ i) (σ j) := by
  rw [edgeWedge, edgeWedge, map_mul]
  rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
    coordinatePerm_coordinateBasis, coordinatePerm_coordinateBasis]

theorem exteriorMap_coordinatePerm_skewTwoForm
    (σ : Equiv.Perm α) (A : Matrix α α ℝ) :
    ExteriorAlgebra.map (coordinatePerm σ) (skewTwoForm A) =
      skewTwoForm (Matrix.reindex σ σ A) := by
  classical
  rw [skewTwoForm, skewTwoForm, map_smul]
  simp_rw [map_sum, map_smul, exteriorMap_coordinatePerm_edgeWedge]
  congr 1
  have hinner (i : α) :
      (∑ j : α, A i j • edgeWedge (σ i) (σ j)) =
        ∑ y : α, A i (σ.symm y) • edgeWedge (σ i) y := by
    simpa using
      (Equiv.sum_comp σ (fun y : α =>
        A i (σ.symm y) • edgeWedge (σ i) y))
  calc
    (∑ i : α, ∑ j : α, A i j • edgeWedge (σ i) (σ j)) =
        ∑ i : α, ∑ y : α,
          A i (σ.symm y) • edgeWedge (σ i) y := by
      apply Finset.sum_congr rfl
      intro i _
      exact hinner i
    _ = ∑ x : α, ∑ y : α,
          A (σ.symm x) (σ.symm y) • edgeWedge x y := by
      simpa using
        (Equiv.sum_comp σ (fun x : α => ∑ y : α,
          A (σ.symm x) (σ.symm y) • edgeWedge x y))
    _ = ∑ x : α, ∑ y : α,
          Matrix.reindex σ σ A x y • edgeWedge x y := by
      rfl

theorem exteriorPowerMap_coordinatePerm_topBasis
    (σ : Equiv.Perm α) :
    exteriorPower.map (Fintype.card α) (coordinatePerm σ)
        ((coordinateBasis.exteriorPower (Fintype.card α))
          (topPowerset (α := α))) =
      Equiv.Perm.sign (topPerm σ) •
        (coordinateBasis.exteriorPower (Fintype.card α))
          (topPowerset (α := α)) := by
  rw [exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family]
  simp only [exteriorPower.ιMulti_family]
  let v : Fin (Fintype.card α) → Coordinate α :=
    coordinateBasis ∘ topIndex
  have hv :
      (coordinatePerm σ ∘ coordinateBasis) ∘ topIndex =
        v ∘ topPerm σ := by
    funext i
    simp only [Function.comp_apply, v, coordinatePerm_coordinateBasis]
    rw [topIndex_topPerm]
  change (exteriorPower.ιMulti ℝ (Fintype.card α))
      ((coordinatePerm σ ∘ coordinateBasis) ∘ topIndex) =
    Equiv.Perm.sign (topPerm σ) •
      (exteriorPower.ιMulti ℝ (Fintype.card α))
        (coordinateBasis ∘ topIndex)
  rw [hv]
  exact (exteriorPower.ιMulti ℝ (Fintype.card α)).map_perm v (topPerm σ)

theorem topExteriorCoefficient_map_coordinatePerm_sq
    (σ : Equiv.Perm α)
    (x : ⋀[ℝ]^(Fintype.card α) (Coordinate α)) :
    (topExteriorCoefficient
        (exteriorPower.map (Fintype.card α) (coordinatePerm σ) x)) ^ 2 =
      topExteriorCoefficient x ^ 2 := by
  let b := (coordinateBasis (α := α)).exteriorPower (Fintype.card α)
  have hsTop (s : Set.powersetCard α (Fintype.card α)) :
      s = topPowerset (α := α) := by
    apply Subtype.ext
    exact s.val.card_eq_iff_eq_univ.mp (by simp)
  rcases Int.units_eq_one_or (Equiv.Perm.sign (topPerm σ)) with hs | hs
  · have hmaps :
        topExteriorCoefficient.comp
            (exteriorPower.map (Fintype.card α) (coordinatePerm σ)) =
          topExteriorCoefficient := by
      apply b.ext
      intro s
      have hsSet := hsTop s
      subst s
      simp only [LinearMap.comp_apply]
      rw [exteriorPowerMap_coordinatePerm_topBasis, hs, one_smul]
    have hx := LinearMap.congr_fun hmaps x
    change topExteriorCoefficient
      (exteriorPower.map (Fintype.card α) (coordinatePerm σ) x) =
        topExteriorCoefficient x at hx
    rw [hx]
  · have hmaps :
        topExteriorCoefficient.comp
            (exteriorPower.map (Fintype.card α) (coordinatePerm σ)) =
          -topExteriorCoefficient := by
      apply b.ext
      intro s
      have hsSet := hsTop s
      subst s
      simp only [LinearMap.comp_apply, LinearMap.neg_apply]
      rw [exteriorPowerMap_coordinatePerm_topBasis, hs]
      simp [b]
    have hx := LinearMap.congr_fun hmaps x
    change topExteriorCoefficient
      (exteriorPower.map (Fintype.card α) (coordinatePerm σ) x) =
        -topExteriorCoefficient x at hx
    rw [hx]
    ring

theorem exteriorPowerMap_coordinatePerm_skewTopTwoFormPower
    (n : ℕ) (hcard : Fintype.card α = 2 * n)
    (σ : Equiv.Perm α) (A : Matrix α α ℝ) :
    exteriorPower.map (Fintype.card α) (coordinatePerm σ)
        (skewTopTwoFormPower n hcard A) =
      skewTopTwoFormPower n hcard (Matrix.reindex σ σ A) := by
  apply Subtype.ext
  have hcoe (x : ⋀[ℝ]^(Fintype.card α) (Coordinate α)) :
      ((exteriorPower.map (Fintype.card α) (coordinatePerm σ) x :
          ⋀[ℝ]^(Fintype.card α) (Coordinate α)) :
          ExteriorAlgebra ℝ (Coordinate α)) =
        ExteriorAlgebra.map (coordinatePerm σ)
          (x : ExteriorAlgebra ℝ (Coordinate α)) := by
    let inclusion : (⋀[ℝ]^(Fintype.card α) (Coordinate α)) →ₗ[ℝ]
        ExteriorAlgebra ℝ (Coordinate α) := Submodule.subtype _
    have hmaps : inclusion.comp
          (exteriorPower.map (Fintype.card α) (coordinatePerm σ)) =
        (ExteriorAlgebra.map (coordinatePerm σ)).toLinearMap.comp inclusion := by
      apply (coordinateBasis.exteriorPower (Fintype.card α)).ext
      intro s
      rw [exteriorPower.basis_apply]
      simp only [LinearMap.comp_apply, inclusion, Submodule.coe_subtype]
      rw [exteriorPower.map_apply_ιMulti_family,
        exteriorPower.ιMulti_family_apply_coe,
        exteriorPower.ιMulti_family_apply_coe]
      change ExteriorAlgebra.ιMulti ℝ (Fintype.card α)
          ((coordinatePerm σ ∘ coordinateBasis) ∘
            Set.powersetCard.ofFinEmbEquiv.symm s) =
        ExteriorAlgebra.map (coordinatePerm σ)
          (ExteriorAlgebra.ιMulti ℝ (Fintype.card α)
            (coordinateBasis ∘ Set.powersetCard.ofFinEmbEquiv.symm s))
      rw [ExteriorAlgebra.map_apply_ιMulti]
      rfl
    exact LinearMap.congr_fun hmaps x
  rw [hcoe]
  change ExteriorAlgebra.map (coordinatePerm σ) (skewTwoForm A ^ n) =
    skewTwoForm (Matrix.reindex σ σ A) ^ n
  rw [map_pow, exteriorMap_coordinatePerm_skewTwoForm]

theorem skewPfaffian_reindex_sq
    (n : ℕ) (hcard : Fintype.card α = 2 * n)
    (σ : Equiv.Perm α) (A : Matrix α α ℝ) :
    skewPfaffian n hcard (Matrix.reindex σ σ A) ^ 2 =
      skewPfaffian n hcard A ^ 2 := by
  have hcoeff := topExteriorCoefficient_map_coordinatePerm_sq σ
    (skewTopTwoFormPower n hcard A)
  rw [exteriorPowerMap_coordinatePerm_skewTopTwoFormPower] at hcoeff
  rw [skewPfaffian, skewPfaffian, div_pow, div_pow, hcoeff]

theorem twoForm_comm (A B : Matrix α α ℝ) :
    twoForm A * twoForm B = twoForm B * twoForm A := by
  classical
  rw [twoForm, twoForm]
  calc
    (∑ p : OrderedPair α,
          A p.1.1 p.1.2 • edgeWedge p.1.1 p.1.2) *
        (∑ q : OrderedPair α,
          B q.1.1 q.1.2 • edgeWedge q.1.1 q.1.2) =
        ∑ p : OrderedPair α, ∑ q : OrderedPair α,
          (A p.1.1 p.1.2 • edgeWedge p.1.1 p.1.2) *
            (B q.1.1 q.1.2 • edgeWedge q.1.1 q.1.2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
    _ = ∑ q : OrderedPair α, ∑ p : OrderedPair α,
          (A p.1.1 p.1.2 • edgeWedge p.1.1 p.1.2) *
            (B q.1.1 q.1.2 • edgeWedge q.1.1 q.1.2) :=
      Finset.sum_comm
    _ = ∑ q : OrderedPair α, ∑ p : OrderedPair α,
          (B q.1.1 q.1.2 • edgeWedge q.1.1 q.1.2) *
            (A p.1.1 p.1.2 • edgeWedge p.1.1 p.1.2) := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro p _
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [edgeWedge_comm, mul_comm
        (B q.1.1 q.1.2) (A p.1.1 p.1.2)]
    _ = (∑ q : OrderedPair α,
          B q.1.1 q.1.2 • edgeWedge q.1.1 q.1.2) *
        (∑ p : OrderedPair α,
          A p.1.1 p.1.2 • edgeWedge p.1.1 p.1.2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum]

theorem twoForm_mem_exteriorPower_two (A : Matrix α α ℝ) :
    twoForm A ∈ (⋀[ℝ]^2 (Coordinate α)) := by
  classical
  rw [twoForm]
  apply Submodule.sum_mem
  intro p _
  apply Submodule.smul_mem
  rw [edgeWedge_eq_ιMulti]
  exact ExteriorAlgebra.ιMulti_range ℝ 2 ⟨_, rfl⟩

theorem twoForm_pow_mem (A : Matrix α α ℝ) (n : ℕ) :
    twoForm A ^ n ∈ (⋀[ℝ]^(2 * n) (Coordinate α)) := by
  change twoForm A ^ n ∈
    (LinearMap.range (ExteriorAlgebra.ι ℝ) ^ (2 * n) :
      Submodule ℝ (ExteriorAlgebra ℝ (Coordinate α)))
  convert SetLike.pow_mem_graded n (twoForm_mem_exteriorPower_two A) using 1
  simp [mul_comm]

theorem twoForm_pow (A : Matrix α α ℝ) (n : ℕ) :
    twoForm A ^ n =
      ∑ f : Fin n → OrderedPair α,
        wordWeight A f • wordExterior f := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', ih, twoForm]
      calc
        (∑ p : OrderedPair α,
              A p.1.1 p.1.2 • edgeWedge p.1.1 p.1.2) *
            (∑ f : Fin n → OrderedPair α,
              wordWeight A f • wordExterior f) =
            ∑ pf : OrderedPair α × (Fin n → OrderedPair α),
              (A pf.1.1.1 pf.1.1.2 •
                  edgeWedge pf.1.1.1 pf.1.1.2) *
                (wordWeight A pf.2 • wordExterior pf.2) := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Fintype.sum_prod_type]
        _ = ∑ f : Fin (n + 1) → OrderedPair α,
              wordWeight A f • wordExterior f := by
          rw [← (Fin.consEquiv fun _ : Fin (n + 1) => OrderedPair α).sum_comp]
          apply Finset.sum_congr rfl
          intro pf _
          rcases pf with ⟨p, f⟩
          change
            (A p.1.1 p.1.2 • edgeWedge p.1.1 p.1.2) *
                (wordWeight A f • wordExterior f) =
              wordWeight A (Fin.cons p f) • wordExterior (Fin.cons p f)
          rw [wordWeight_cons, wordExterior_cons, smul_mul_assoc,
            mul_smul_comm, smul_smul]

theorem topCoefficient_twoForm_pow (A : Matrix α α ℝ) (n : ℕ) :
    topCoefficient (twoForm A ^ n) =
      ∑ f : Fin n → OrderedPair α, wordWeight A f * wordSign f := by
  rw [twoForm_pow]
  simp [topCoefficient, wordSign]

/-- The exterior-algebra normalization of the Pfaffian in dimension `2 * n`.
The cardinality hypothesis is carried by the theorems using this definition. -/
noncomputable def exteriorPfaffian (n : ℕ) (A : Matrix α α ℝ) : ℝ :=
  topCoefficient (twoForm A ^ n) / n.factorial

noncomputable def topTwoFormPower (n : ℕ)
    (hcard : Fintype.card α = 2 * n) (A : Matrix α α ℝ) :
    ⋀[ℝ]^(Fintype.card α) (Coordinate α) :=
  ⟨twoForm A ^ n, by
    rw [hcard]
    exact twoForm_pow_mem A n⟩

/-- The same normalization, packaged in the top exterior power so that
change-of-basis arguments can use `exteriorPower.map`. -/
noncomputable def topPfaffian (n : ℕ)
    (hcard : Fintype.card α = 2 * n) (A : Matrix α α ℝ) : ℝ :=
  topExteriorCoefficient (topTwoFormPower n hcard A) / n.factorial

theorem topPfaffian_eq_exteriorPfaffian (n : ℕ)
    (hcard : Fintype.card α = 2 * n) (A : Matrix α α ℝ) :
    topPfaffian n hcard A = exteriorPfaffian n A := by
  rw [topPfaffian, exteriorPfaffian,
    topExteriorCoefficient_eq_topCoefficient]
  rfl

omit [LinearOrder α] in
theorem skewTwoForm_add (A B : Matrix α α ℝ) :
    skewTwoForm (A + B) = skewTwoForm A + skewTwoForm B := by
  classical
  rw [skewTwoForm, skewTwoForm, skewTwoForm]
  change (1 / 2 : ℝ) • ∑ i, ∑ j,
      (A i j + B i j) • edgeWedge i j =
    (1 / 2 : ℝ) • ∑ i, ∑ j, A i j • edgeWedge i j +
      (1 / 2 : ℝ) • ∑ i, ∑ j, B i j • edgeWedge i j
  simp_rw [add_smul, Finset.sum_add_distrib]
  module

omit [LinearOrder α] in
theorem skewTwoForm_smul (r : ℝ) (A : Matrix α α ℝ) :
    skewTwoForm (r • A) = r • skewTwoForm A := by
  classical
  rw [skewTwoForm, skewTwoForm]
  change (1 / 2 : ℝ) • ∑ i, ∑ j,
      (r * A i j) • edgeWedge i j =
    r • ((1 / 2 : ℝ) • ∑ i, ∑ j, A i j • edgeWedge i j)
  simp_rw [mul_smul, ← Finset.smul_sum]
  module

theorem skewPfaffian_eq_exteriorPfaffian_of_skew
    (n : ℕ) (hcard : Fintype.card α = 2 * n) (A : Matrix α α ℝ)
    (hskew : ∀ i j, A j i = -A i j) :
    skewPfaffian n hcard A = exteriorPfaffian n A := by
  rw [skewPfaffian, exteriorPfaffian,
    topExteriorCoefficient_eq_topCoefficient]
  change topCoefficient (skewTwoForm A ^ n) / ↑n.factorial =
    topCoefficient (twoForm A ^ n) / ↑n.factorial
  rw [skewTwoForm_eq_twoForm A hskew]

theorem skewPfaffian_smul
    (n : ℕ) (hcard : Fintype.card α = 2 * n)
    (r : ℝ) (A : Matrix α α ℝ) :
    skewPfaffian n hcard (r • A) = r ^ n * skewPfaffian n hcard A := by
  rw [skewPfaffian, skewPfaffian,
    topExteriorCoefficient_eq_topCoefficient,
    topExteriorCoefficient_eq_topCoefficient]
  change topCoefficient (skewTwoForm (r • A) ^ n) / ↑n.factorial =
    r ^ n * (topCoefficient (skewTwoForm A ^ n) / ↑n.factorial)
  rw [skewTwoForm_smul]
  have hpow : (r • skewTwoForm A) ^ n =
      r ^ n • skewTwoForm A ^ n := by
    simp only [Algebra.smul_def]
    rw [(show Commute
      ((algebraMap ℝ (ExteriorAlgebra ℝ (Coordinate α))) r)
      (skewTwoForm A) from Algebra.commutes r _).mul_pow]
    rw [map_pow]
  rw [hpow, topCoefficient_smul]
  ring

end Submission.ExteriorPfaffian
