import Submission.CofiniteExtension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

namespace Submission.RadicalFlag

universe u

variable {K T : Type u} [Field K] [LieRing T] [LieAlgebra K T]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The inner derivation of an ideal induced by an ambient element. -/
def idealAdDerivation (I : LieIdeal K T) (x : T) : LieDerivation K I I where
  toLinearMap :=
    { toFun := fun y ↦ ⟨⁅x, (y : T)⁆, I.lie_mem y.2⟩
      map_add' := by
        intro y z
        apply Subtype.ext
        simp
      map_smul' := by
        intro c y
        apply Subtype.ext
        simp }
  leibniz' := by
    intro y z
    apply Subtype.ext
    change ⁅x, ⁅(y : T), (z : T)⁆⁆ =
      ⁅(y : T), ⁅x, (z : T)⁆⁆ - ⁅(z : T), ⁅x, (y : T)⁆⁆
    rw [leibniz_lie]
    rw [show ⁅⁅x, (y : T)⁆, (z : T)⁆ = -⁅(z : T), ⁅x, (y : T)⁆⁆ by
      exact (lie_skew (⁅x, (y : T)⁆ : T) (z : T)).symm]
    abel

@[simp]
theorem idealAdDerivation_apply (I : LieIdeal K T) (x : T) (y : I) :
    (idealAdDerivation I x y : T) = ⁅x, (y : T)⁆ :=
  rfl

/-- Scalar multiples of one derivation form an abelian one-dimensional Lie action. -/
def scalarDerivationLieHom {I : Type u} [LieRing I] [LieAlgebra K I]
    (D : LieDerivation K I I) : K →ₗ⁅K⁆ LieDerivation K I I where
  toFun a := a • D
  map_add' a b := by rw [add_smul]
  map_smul' a b := by simp [smul_smul]
  map_lie' := by simp [Ring.lie_def, mul_comm]

/-- The kernel of a functional annihilating the derived ideal is a Lie ideal. -/
def functionalKernelIdeal (φ : T →ₗ[K] K)
    (hderived : LieAlgebra.derivedSeries K T 1 ≤ LinearMap.ker φ) : LieIdeal K T where
  toSubmodule := LinearMap.ker φ
  lie_mem := by
    intro x y hy
    change φ ⁅x, y⁆ = 0
    rw [← LinearMap.mem_ker]
    apply hderived
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨x, y, rfl⟩

@[simp]
theorem mem_functionalKernelIdeal (φ : T →ₗ[K] K)
    (hderived : LieAlgebra.derivedSeries K T 1 ≤ LinearMap.ker φ) (x : T) :
    x ∈ functionalKernelIdeal φ hderived ↔ φ x = 0 :=
  LinearMap.mem_ker

/-- A nonzero functional annihilating the derived ideal presents the algebra as a split
codimension-one extension of its kernel. -/
noncomputable def functionalKernelSplitEquiv (φ : T →ₗ[K] K)
    (hderived : LieAlgebra.derivedSeries K T 1 ≤ LinearMap.ker φ)
    (x : T) (hx : φ x = 1) :
    (functionalKernelIdeal φ hderived ⋊⁅scalarDerivationLieHom
      (idealAdDerivation (functionalKernelIdeal φ hderived) x)⁆ K) ≃ₗ⁅K⁆ T := by
  let I := functionalKernelIdeal φ hderived
  let D := idealAdDerivation I x
  let ψ := scalarDerivationLieHom D
  let e : (I ⋊⁅ψ⁆ K) ≃ₗ[K] T :=
    { toFun := fun z ↦ (z.left : T) + z.right • x
      invFun := fun y ↦
        { left := ⟨y - φ y • x, by
            change φ (y - φ y • x) = 0
            simp [hx]⟩
          right := φ y }
      left_inv := by
        intro z
        apply LieAlgebra.SemiDirectSum.ext
        · apply Subtype.ext
          have hz : φ (z.left : T) = 0 := z.left.2
          simp [hx, hz]
        · have hz : φ (z.left : T) = 0 := z.left.2
          simp [hx, hz]
      right_inv := by
        intro y
        simp
      map_add' := by
        intro y z
        simp [add_smul]
        abel
      map_smul' := by
        intro c y
        simp [smul_smul] }
  exact
    { __ := e
      map_lie' := by
        intro y z
        change
          ((⁅y.left, z.left⁆ + ψ y.right z.left - ψ z.right y.left : I) : T) +
              ⁅y.right, z.right⁆ • x =
            ⁅(y.left : T) + y.right • x, (z.left : T) + z.right • x⁆
        simp only [Ring.lie_def, mul_comm, sub_self, zero_smul, add_zero]
        change ⁅(y.left : T), (z.left : T)⁆ +
              y.right • ⁅x, (z.left : T)⁆ - z.right • ⁅x, (y.left : T)⁆ = _
        simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, smul_zero,
          add_zero]
        have hskew : ⁅(y.left : T), x⁆ = -⁅x, (y.left : T)⁆ := by
          exact (lie_skew (y.left : T) x).symm
        rw [hskew, smul_neg]
        abel }

@[simp]
theorem functionalKernelSplitEquiv_inl (φ : T →ₗ[K] K)
    (hderived : LieAlgebra.derivedSeries K T 1 ≤ LinearMap.ker φ)
    (x : T) (hx : φ x = 1) (y : functionalKernelIdeal φ hderived) :
    functionalKernelSplitEquiv φ hderived x hx
        (LieAlgebra.SemiDirectSum.inl
          (scalarDerivationLieHom (idealAdDerivation (functionalKernelIdeal φ hderived) x)) y) =
      (y : T) := by
  change (y : T) + (0 : K) • x = (y : T)
  simp

/-- The image of a central Lie map is a central Lie ideal. -/
def centralRangeIdeal {Z : Type u} [LieRing Z] [LieAlgebra K Z]
    (centerMap : Z →ₗ⁅K⁆ T) (hcentral : ∀ (z : Z) (t : T), ⁅centerMap z, t⁆ = 0) :
    LieIdeal K T where
  toSubmodule := LinearMap.range centerMap.toLinearMap
  lie_mem := by
    intro x y hy
    rcases hy with ⟨z, rfl⟩
    have hzero : ⁅x, (centerMap z : T)⁆ = 0 := by
      calc
        ⁅x, (centerMap z : T)⁆ = -⁅centerMap z, x⁆ :=
          (lie_skew x (centerMap z)).symm
        _ = 0 := by rw [hcentral z x, neg_zero]
    change ⁅x, (centerMap z : T)⁆ ∈ LinearMap.range centerMap.toLinearMap
    rw [hzero]
    exact Submodule.zero_mem _

@[simp]
theorem mem_centralRangeIdeal {Z : Type u} [LieRing Z] [LieAlgebra K Z]
    (centerMap : Z →ₗ⁅K⁆ T) (hcentral : ∀ (z : Z) (t : T), ⁅centerMap z, t⁆ = 0)
    (x : T) :
    x ∈ centralRangeIdeal centerMap hcentral ↔ x ∈ LinearMap.range centerMap.toLinearMap :=
  Iff.rfl

/-- The quotient by a Lie ideal as a Lie homomorphism. -/
def quotientLieHom (I : LieIdeal K T) : T →ₗ⁅K⁆ T ⧸ I where
  toLinearMap := I.toSubmodule.mkQ
  map_lie' := by
    intro x y
    rfl

@[simp]
theorem quotientLieHom_apply (I : LieIdeal K T) (x : T) :
    quotientLieHom I x = LieSubmodule.Quotient.mk x :=
  rfl

theorem quotientLieHom_surjective (I : LieIdeal K T) :
    Function.Surjective (quotientLieHom I) :=
  Submodule.mkQ_surjective I.toSubmodule

/-- A central ideal is internally nilpotent. -/
theorem centralRangeIdeal_isNilpotent {Z : Type u} [LieRing Z] [LieAlgebra K Z]
    [FiniteDimensional K T] (centerMap : Z →ₗ⁅K⁆ T)
    (hcentral : ∀ (z : Z) (t : T), ⁅centerMap z, t⁆ = 0) :
    LieRing.IsNilpotent (centralRangeIdeal centerMap hcentral) := by
  let I := centralRangeIdeal centerMap hcentral
  apply (LieAlgebra.isNilpotent_iff_forall (R := K) (L := I)).2
  intro x
  refine ⟨1, ?_⟩
  rw [pow_one]
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  change ⁅(x : T), (y : T)⁆ = 0
  rcases x.2 with ⟨z, hz⟩
  rw [← hz]
  change ⁅(centerMap z : T), (y : T)⁆ = 0
  exact hcentral z (y : T)

/-- Every central image lies in the nilradical. -/
theorem centralRangeIdeal_le_nilradical {Z : Type u} [LieRing Z] [LieAlgebra K Z]
    [CharZero K] [FiniteDimensional K T] (centerMap : Z →ₗ⁅K⁆ T)
    (hcentral : ∀ (z : Z) (t : T), ⁅centerMap z, t⁆ = 0) :
    centralRangeIdeal centerMap hcentral ≤ Submission.Nilradical.nilradical K T :=
  Submission.Nilradical.le_nilradical _
    (centralRangeIdeal_isNilpotent centerMap hcentral)

/-- The derived ideal maps into the derived ideal of every Lie quotient. -/
theorem derived_le_comap_derived (I : LieIdeal K T) :
    LieAlgebra.derivedSeries K T 1 ≤
      LieIdeal.comap (quotientLieHom I) (LieAlgebra.derivedSeries K (T ⧸ I) 1) := by
  intro y hy
  change y ∈ ((LieAlgebra.derivedSeries K T 1 : LieIdeal K T) :
    LieSubalgebra K T).toSubmodule at hy
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hy
  refine Submodule.span_induction (p := fun y _ ↦ quotientLieHom I y ∈
      LieAlgebra.derivedSeries K (T ⧸ I) 1) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨x, z, rfl⟩
    change ⁅quotientLieHom I x, quotientLieHom I z⁆ ∈
      ((LieAlgebra.derivedSeries K (T ⧸ I) 1 : LieIdeal K (T ⧸ I)) :
        LieSubalgebra K (T ⧸ I)).toSubmodule
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨quotientLieHom I x, quotientLieHom I z, rfl⟩
  · simp
  · intro x z _ _ hx hz
    simpa using (LieAlgebra.derivedSeries K (T ⧸ I) 1).toSubmodule.add_mem hx hz
  · intro c x _ hx
    simpa using (LieAlgebra.derivedSeries K (T ⧸ I) 1).toSubmodule.smul_mem c hx

/-- If a central image is proper in a solvable algebra, a nonzero functional can annihilate both
that image and the derived ideal. -/
theorem exists_functional_vanishing_central_and_derived
    {Z : Type u} [LieRing Z] [LieAlgebra K Z]
    [FiniteDimensional K T] [LieAlgebra.IsSolvable T]
    (centerMap : Z →ₗ⁅K⁆ T)
    (hcentral : ∀ (z : Z) (t : T), ⁅centerMap z, t⁆ = 0)
    (hproper : ¬ Function.Surjective centerMap) :
    ∃ (φ : T →ₗ[K] K) (x : T), φ ≠ 0 ∧ φ x = 1 ∧
      centralRangeIdeal centerMap hcentral ≤ LinearMap.ker φ ∧
      LieAlgebra.derivedSeries K T 1 ≤ LinearMap.ker φ := by
  let I := centralRangeIdeal centerMap hcentral
  let q : T →ₗ⁅K⁆ T ⧸ I := quotientLieHom I
  have hIne : I ≠ ⊤ := by
    intro htop
    apply hproper
    intro y
    have hy : y ∈ I := by rw [htop]; trivial
    rcases hy with ⟨z, hz⟩
    exact ⟨z, hz⟩
  have hIsub : I.toSubmodule ≠ ⊤ := by
    intro htop
    apply hIne
    ext y
    change y ∈ I.toSubmodule ↔ y ∈ (⊤ : Submodule K T)
    rw [htop]
  letI : Nontrivial (T ⧸ I) := Submodule.Quotient.nontrivial_iff.2 hIsub
  letI : FiniteDimensional K (T ⧸ I) := by infer_instance
  letI : LieAlgebra.IsSolvable (T ⧸ I) :=
    (quotientLieHom_surjective I).lieAlgebra_isSolvable
  let DQ := LieAlgebra.derivedSeries K (T ⧸ I) 1
  have hDQ : DQ < ⊤ :=
    LieAlgebra.derivedSeries_lt_top_of_solvable (R := K) (L := T ⧸ I)
  let A : LieIdeal K T := LieIdeal.comap q DQ
  have hAne : A ≠ ⊤ := by
    intro htop
    have hDQtop : DQ = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := quotientLieHom_surjective I y
      have hx : x ∈ A := by rw [htop]; trivial
      exact hx
    exact hDQ.ne hDQtop
  have hAsub : A.toSubmodule < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hAne
    ext y
    change y ∈ A.toSubmodule ↔ y ∈ (⊤ : Submodule K T)
    rw [htop]
  obtain ⟨φ, hφne, hAker⟩ := A.toSubmodule.exists_le_ker_of_lt_top hAsub
  obtain ⟨x, hx⟩ := LinearMap.surjective hφne (1 : K)
  refine ⟨φ, x, hφne, hx, ?_, ?_⟩
  · apply le_trans (b := A.toSubmodule) ?_ hAker
    intro y hy
    change q y ∈ DQ
    have hzero : q y = 0 := (Submodule.Quotient.mk_eq_zero I.toSubmodule).2 hy
    rw [hzero]
    exact Submodule.zero_mem _
  · exact le_trans (derived_le_comap_derived I) hAker

/-- In the nonnilpotent solvable case, a codimension-one functional can be chosen to annihilate
the full nilradical (and hence the tracked center and the derived ideal). -/
theorem exists_functional_vanishing_nilradical
    {Z : Type u} [LieRing Z] [LieAlgebra K Z]
    [CharZero K] [FiniteDimensional K T] [LieAlgebra.IsSolvable T]
    (centerMap : Z →ₗ⁅K⁆ T)
    (hcentral : ∀ (z : Z) (t : T), ⁅centerMap z, t⁆ = 0)
    (hnil : ¬ LieRing.IsNilpotent T) :
    ∃ (φ : T →ₗ[K] K) (x : T), φ ≠ 0 ∧ φ x = 1 ∧
      centralRangeIdeal centerMap hcentral ≤ LinearMap.ker φ ∧
      LieAlgebra.derivedSeries K T 1 ≤ LinearMap.ker φ ∧
      Submission.Nilradical.nilradical K T ≤ LinearMap.ker φ := by
  let N := Submission.Nilradical.nilradical K T
  have hNne : N ≠ ⊤ := by
    intro htop
    apply hnil
    have hsurjective : Function.Surjective N.incl := by
      intro y
      exact ⟨⟨y, by rw [htop]; trivial⟩, rfl⟩
    exact hsurjective.lieAlgebra_isNilpotent
  have hNsub : N.toSubmodule < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hNne
    ext y
    change y ∈ N.toSubmodule ↔ y ∈ (⊤ : Submodule K T)
    rw [htop]
  obtain ⟨φ, hφne, hNker⟩ := N.toSubmodule.exists_le_ker_of_lt_top hNsub
  obtain ⟨x, hx⟩ := LinearMap.surjective hφne (1 : K)
  refine ⟨φ, x, hφne, hx, ?_, ?_, hNker⟩
  · exact le_trans (centralRangeIdeal_le_nilradical centerMap hcentral) hNker
  · apply le_trans (b := N.toSubmodule) ?_ hNker
    intro y hy
    change y ∈ ((LieAlgebra.derivedSeries K T 1 : LieIdeal K T) :
      LieSubalgebra K T).toSubmodule at hy
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hy
    refine Submodule.span_induction (p := fun y _ ↦ y ∈ N) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, b, rfl⟩
      apply Submission.Nilradical.commutator_radical_le_nilradical
      rw [LieAlgebra.radical_eq_top_of_isSolvable]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    · simp
    · intro a b _ _ ha hb
      exact N.toSubmodule.add_mem ha hb
    · intro c a _ ha
      exact N.toSubmodule.smul_mem c ha

/-- When an ideal contains the ambient nilradical, inclusion identifies its local nilradical with
the ambient one. -/
noncomputable def localNilradicalEquivAmbient [CharZero K] [FiniteDimensional K T]
    (I : LieIdeal K T)
    (hNle : Submission.Nilradical.nilradical K T ≤ I.toSubmodule) :
    Submission.Nilradical.nilradical K I ≃ₗ⁅K⁆ Submission.Nilradical.nilradical K T := by
  let NI := Submission.Nilradical.nilradical K I
  let NT := Submission.Nilradical.nilradical K T
  let P : LieIdeal K T :=
    { toSubmodule := NI.toSubmodule.map I.incl.toLinearMap
      lie_mem := by
        intro x y hy
        rcases hy with ⟨z, hz, rfl⟩
        let D := idealAdDerivation I x
        have hDz : D z ∈ NI :=
          Submission.Nilradical.derivation_nilradical_le D z hz
        exact ⟨D z, hDz, rfl⟩ }
  let fP : NI →ₗ⁅K⁆ P :=
    { toFun := fun z ↦ ⟨((z : I) : T), ⟨z, z.2, rfl⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      map_lie' := by
        intro x y
        apply Subtype.ext
        rfl }
  have hfP : Function.Surjective fP := by
    intro y
    rcases y.2 with ⟨z, hz, hzy⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    apply Subtype.ext
    exact hzy
  letI : LieRing.IsNilpotent P := hfP.lieAlgebra_isNilpotent
  have hPle : P ≤ NT := Submission.Nilradical.le_nilradical P inferInstance
  have hforward (z : NI) : ((z : I) : T) ∈ NT := by
    apply hPle
    exact ⟨z, z.2, rfl⟩
  let J : LieIdeal K I := LieIdeal.comap I.incl NT
  let fJ : J →ₗ⁅K⁆ NT :=
    { toFun := fun z ↦ ⟨((z : I) : T), z.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      map_lie' := by
        intro x y
        apply Subtype.ext
        rfl }
  have hfJ : Function.Injective fJ := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    have hxy' := congrArg (fun z : NT ↦ (z : T)) hxy
    change (((x : J) : I) : T) = (((y : J) : I) : T) at hxy'
    exact hxy'
  letI : LieRing.IsNilpotent J := hfJ.lieAlgebra_isNilpotent
  have hJle : J ≤ NI := Submission.Nilradical.le_nilradical J inferInstance
  have hbackward (z : NT) : (⟨(z : T), hNle z.2⟩ : I) ∈ NI := by
    apply hJle
    exact z.2
  exact
    { toFun := fun z ↦ ⟨(((z : NI) : I) : T), hforward z⟩
      invFun := fun z ↦ ⟨⟨(z : T), hNle z.2⟩, hbackward z⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      map_lie' := by
        intro x y
        apply Subtype.ext
        rfl }

@[simp]
theorem localNilradicalEquivAmbient_coe [CharZero K] [FiniteDimensional K T]
    (I : LieIdeal K T)
    (hNle : Submission.Nilradical.nilradical K T ≤ I.toSubmodule)
    (x : Submission.Nilradical.nilradical K I) :
    ((localNilradicalEquivAmbient I hNle x :
      Submission.Nilradical.nilradical K T) : T) = ((x : I) : T) := by
  unfold localNilradicalEquivAmbient
  rfl

/-- Lie equivalences carry nilradicals to nilradicals. -/
noncomputable def nilradicalEquivOfLieEquiv
    {A B : Type u} [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    [CharZero K] [FiniteDimensional K A] [FiniteDimensional K B]
    (e : A ≃ₗ⁅K⁆ B) :
    Submission.Nilradical.nilradical K A ≃ₗ⁅K⁆
      Submission.Nilradical.nilradical K B := by
  let NA := Submission.Nilradical.nilradical K A
  let NB := Submission.Nilradical.nilradical K B
  let P : LieIdeal K B :=
    { toSubmodule := NA.toSubmodule.map e.toLinearEquiv.toLinearMap
      lie_mem := by
        intro x y hy
        rcases hy with ⟨z, hz, rfl⟩
        let xA := e.symm x
        refine ⟨⁅xA, z⁆, NA.lie_mem hz, ?_⟩
        change e ⁅xA, z⁆ = ⁅x, e z⁆
        rw [e.map_lie, e.apply_symm_apply] }
  let fP : NA →ₗ⁅K⁆ P :=
    { toFun := fun z ↦ ⟨e z, ⟨z, z.2, rfl⟩⟩
      map_add' := by intros; apply Subtype.ext; simp
      map_smul' := by intros; apply Subtype.ext; simp
      map_lie' := by intro x y; apply Subtype.ext; exact e.map_lie x y }
  have hfP : Function.Surjective fP := by
    intro y
    rcases y.2 with ⟨z, hz, hzy⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    apply Subtype.ext
    exact hzy
  letI : LieRing.IsNilpotent P := hfP.lieAlgebra_isNilpotent
  have hPle : P ≤ NB := Submission.Nilradical.le_nilradical P inferInstance
  have hforward (z : NA) : e z ∈ NB := hPle ⟨z, z.2, rfl⟩
  let Q : LieIdeal K A :=
    { toSubmodule := NB.toSubmodule.map e.symm.toLinearEquiv.toLinearMap
      lie_mem := by
        intro x y hy
        rcases hy with ⟨z, hz, rfl⟩
        let xB := e x
        refine ⟨⁅xB, z⁆, NB.lie_mem hz, ?_⟩
        change e.symm ⁅xB, z⁆ = ⁅x, e.symm z⁆
        rw [e.symm.map_lie, e.symm_apply_apply] }
  let fQ : NB →ₗ⁅K⁆ Q :=
    { toFun := fun z ↦ ⟨e.symm z, ⟨z, z.2, rfl⟩⟩
      map_add' := by intros; apply Subtype.ext; simp
      map_smul' := by intros; apply Subtype.ext; simp
      map_lie' := by intro x y; apply Subtype.ext; exact e.symm.map_lie x y }
  have hfQ : Function.Surjective fQ := by
    intro y
    rcases y.2 with ⟨z, hz, hzy⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    apply Subtype.ext
    exact hzy
  letI : LieRing.IsNilpotent Q := hfQ.lieAlgebra_isNilpotent
  have hQle : Q ≤ NA := Submission.Nilradical.le_nilradical Q inferInstance
  have hbackward (z : NB) : e.symm z ∈ NA := hQle ⟨z, z.2, rfl⟩
  exact
    { toFun := fun z ↦ ⟨e z, hforward z⟩
      invFun := fun z ↦ ⟨e.symm z, hbackward z⟩
      left_inv := by intro z; apply Subtype.ext; exact e.symm_apply_apply z
      right_inv := by intro z; apply Subtype.ext; exact e.apply_symm_apply z
      map_add' := by intros; apply Subtype.ext; simp
      map_smul' := by intros; apply Subtype.ext; simp
      map_lie' := by intro x y; apply Subtype.ext; exact e.map_lie x y }

@[simp]
theorem nilradicalEquivOfLieEquiv_coe
    {A B : Type u} [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    [CharZero K] [FiniteDimensional K A] [FiniteDimensional K B]
    (e : A ≃ₗ⁅K⁆ B) (x : Submission.Nilradical.nilradical K A) :
    ((nilradicalEquivOfLieEquiv e x : Submission.Nilradical.nilradical K B) : B) = e x := by
  unfold nilradicalEquivOfLieEquiv
  rfl

/-- The functional defining the next flag predecessor can always be chosen to contain the tracked
center, and in the nonnilpotent case to contain the ambient nilradical. -/
theorem exists_flagFunctional
    {Z : Type u} [LieRing Z] [LieAlgebra K Z]
    [CharZero K] [FiniteDimensional K T] [LieAlgebra.IsSolvable T]
    (centerMap : Z →ₗ⁅K⁆ T)
    (hcentral : ∀ (z : Z) (t : T), ⁅centerMap z, t⁆ = 0)
    (hproper : ¬ Function.Surjective centerMap) :
    ∃ (φ : T →ₗ[K] K) (x : T), φ ≠ 0 ∧ φ x = 1 ∧
      centralRangeIdeal centerMap hcentral ≤ LinearMap.ker φ ∧
      LieAlgebra.derivedSeries K T 1 ≤ LinearMap.ker φ ∧
      (LieRing.IsNilpotent T ∨
        Submission.Nilradical.nilradical K T ≤ LinearMap.ker φ) := by
  classical
  by_cases hnil : LieRing.IsNilpotent T
  · obtain ⟨φ, x, hφ, hx, hcenter, hderived⟩ :=
      exists_functional_vanishing_central_and_derived centerMap hcentral hproper
    exact ⟨φ, x, hφ, hx, hcenter, hderived, Or.inl hnil⟩
  · obtain ⟨φ, x, hφ, hx, hcenter, hderived, hN⟩ :=
      exists_functional_vanishing_nilradical centerMap hcentral hnil
    exact ⟨φ, x, hφ, hx, hcenter, hderived, Or.inr hN⟩

/-- Lift a central map through a functional kernel containing its range. -/
def centerMapToFunctionalKernel
    {Z : Type u} [LieRing Z] [LieAlgebra K Z]
    (centerMap : Z →ₗ⁅K⁆ T) (φ : T →ₗ[K] K)
    (hderived : LieAlgebra.derivedSeries K T 1 ≤ LinearMap.ker φ)
    (hcenter : LinearMap.range centerMap.toLinearMap ≤ LinearMap.ker φ) :
    Z →ₗ⁅K⁆ functionalKernelIdeal φ hderived where
  toFun := fun z ↦ ⟨centerMap z, hcenter ⟨z, rfl⟩⟩
  map_add' := by intros; apply Subtype.ext; simp
  map_smul' := by intros; apply Subtype.ext; simp
  map_lie' := by intro x y; apply Subtype.ext; exact centerMap.map_lie x y

@[simp]
theorem centerMapToFunctionalKernel_coe
    {Z : Type u} [LieRing Z] [LieAlgebra K Z]
    (centerMap : Z →ₗ⁅K⁆ T) (φ : T →ₗ[K] K)
    (hderived : LieAlgebra.derivedSeries K T 1 ≤ LinearMap.ker φ)
    (hcenter : LinearMap.range centerMap.toLinearMap ≤ LinearMap.ker φ) (z : Z) :
    ((centerMapToFunctionalKernel centerMap φ hderived hcenter z :
      functionalKernelIdeal φ hderived) : T) = centerMap z :=
  rfl

/-- Iterating the codimension-one successor construction gives a finite-dimensional
representation of a solvable algebra that is nilpotent on its nilradical and separates a fixed
central subalgebra. -/
theorem exists_centerSeparatedNilradicalRepresentation
    {Z : Type u} [LieRing Z] [LieAlgebra K Z]
    [CharZero K] [FiniteDimensional K T] [LieAlgebra.IsSolvable T]
    (centerMap : Z →ₗ⁅K⁆ T) (hcenterMap : Function.Injective centerMap)
    (hcentral : ∀ (z : Z) (t : T), ⁅centerMap z, t⁆ = 0) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (_ : FiniteDimensional K V) (σ : T →ₗ⁅K⁆ Module.End K V),
      (∀ z : Z, σ (centerMap z) = 0 → z = 0) ∧
        Submission.Nilrepresentation.IsNilrepresentation
          (σ.comp (Submission.Nilradical.nilradical K T).incl) := by
  classical
  suffices ∀ n : ℕ, ∀ (T : Type u) [LieRing T] [LieAlgebra K T]
      [FiniteDimensional K T] [LieAlgebra.IsSolvable T],
      Module.finrank K T = n →
      ∀ (centerMap : Z →ₗ⁅K⁆ T), Function.Injective centerMap →
        (∀ (z : Z) (t : T), ⁅centerMap z, t⁆ = 0) →
        ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
          (_ : FiniteDimensional K V) (σ : T →ₗ⁅K⁆ Module.End K V),
          (∀ z : Z, σ (centerMap z) = 0 → z = 0) ∧
            Submission.Nilrepresentation.IsNilrepresentation
              (σ.comp (Submission.Nilradical.nilradical K T).incl) by
    exact this (Module.finrank K T) T rfl centerMap hcenterMap hcentral
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro T _ _ _ _ hdim centerMap hcenterMap hcentral
      by_cases hsurj : Function.Surjective centerMap
      · let toCenter : T →ₗ⁅K⁆ LieAlgebra.center K T :=
          { toFun := fun x ↦ ⟨x, by
              intro y
              obtain ⟨z, rfl⟩ := hsurj x
              rw [show ⁅y, centerMap z⁆ = -⁅centerMap z, y⁆ by
                exact (lie_skew y (centerMap z)).symm, hcentral, neg_zero]⟩
            map_add' := by intros; rfl
            map_smul' := by intros; rfl
            map_lie' := by intros; rfl }
        let σ := (Submission.Helpers.centerNilrep (K := K) (L := T)).comp toCenter
        refine ⟨K × LieAlgebra.center K T, inferInstance, inferInstance, inferInstance,
          σ, ?_, ?_⟩
        · intro z hz
          have htc : toCenter (centerMap z) = 0 :=
            Submission.Helpers.centerNilrep_injective (by simpa [σ] using hz)
          apply hcenterMap
          rw [map_zero]
          exact congrArg Subtype.val htc
        · intro x
          exact Submission.Nilrepresentation.centerNilrep_isNilrepresentation (toCenter (x : T))
      · obtain ⟨φ, x, hφ, hx, hcenter, hderived, hcase⟩ :=
          exists_flagFunctional centerMap hcentral hsurj
        let I := functionalKernelIdeal φ hderived
        let centerMapI : Z →ₗ⁅K⁆ I :=
          centerMapToFunctionalKernel centerMap φ hderived
            (le_trans (by
              intro y hy
              exact hy) hcenter)
        have hcenterMapI : Function.Injective centerMapI := by
          intro a b hab
          apply hcenterMap
          exact congrArg Subtype.val hab
        have hcentralI : ∀ (z : Z) (t : I), ⁅centerMapI z, t⁆ = 0 := by
          intro z t
          apply Subtype.ext
          exact hcentral z (t : T)
        letI : LieAlgebra.IsSolvable I := I.incl_injective.lieAlgebra_isSolvable
        have hfinrank : Module.finrank K I < n := by
          have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
          change Module.finrank K I + 1 = Module.finrank K T at hker
          rw [hdim] at hker
          omega
        obtain ⟨V, instAdd, instModule, instFinite, σ, hσcenter, hσnil⟩ :=
          ih (Module.finrank K I) hfinrank I rfl centerMapI hcenterMapI hcentralI
        letI : AddCommGroup V := instAdd
        letI : Module K V := instModule
        letI : FiniteDimensional K V := instFinite
        let D := idealAdDerivation I x
        let ψ := scalarDerivationLieHom D
        letI : FiniteDimensional K (I ⋊⁅ψ⁆ K) :=
          (LieAlgebra.SemiDirectSum.toProdl ψ).symm.finiteDimensional
        let e : (I ⋊⁅ψ⁆ K) ≃ₗ⁅K⁆ T := functionalKernelSplitEquiv φ hderived x hx
        have hsuccessor : LieRing.IsNilpotent (I ⋊⁅ψ⁆ K) ∨
            ∃ eN : Submission.Nilradical.nilradical K I ≃ₗ⁅K⁆
                Submission.Nilradical.nilradical K (I ⋊⁅ψ⁆ K),
              ∀ y : Submission.Nilradical.nilradical K I,
                ((eN y : Submission.Nilradical.nilradical K (I ⋊⁅ψ⁆ K)) :
                    I ⋊⁅ψ⁆ K) = LieAlgebra.SemiDirectSum.inl ψ (y : I) := by
          rcases hcase with hnil | hN
          · exact Or.inl e.injective.lieAlgebra_isNilpotent
          · right
            let eIT := localNilradicalEquivAmbient I hN
            let eET := nilradicalEquivOfLieEquiv e
            let eN := eIT.trans eET.symm
            refine ⟨eN, ?_⟩
            intro y
            apply e.injective
            change e ((eET.symm (eIT y) :
                Submission.Nilradical.nilradical K (I ⋊⁅ψ⁆ K)) : I ⋊⁅ψ⁆ K) =
              e (LieAlgebra.SemiDirectSum.inl ψ (y : I))
            calc
              e ((eET.symm (eIT y) :
                  Submission.Nilradical.nilradical K (I ⋊⁅ψ⁆ K)) : I ⋊⁅ψ⁆ K) =
                  ((eET (eET.symm (eIT y)) :
                    Submission.Nilradical.nilradical K T) : T) :=
                (nilradicalEquivOfLieEquiv_coe e _).symm
              _ = ((eIT y : Submission.Nilradical.nilradical K T) : T) :=
                congrArg Subtype.val (eET.apply_symm_apply (eIT y))
              _ = ((y : I) : T) := localNilradicalEquivAmbient_coe I hN y
              _ = e (LieAlgebra.SemiDirectSum.inl ψ (y : I)) :=
                (functionalKernelSplitEquiv_inl φ hderived x hx y).symm
        obtain ⟨Q, instQAdd, instQModule, instQFinite, τ, hτker, hτnil⟩ :=
          Submission.CofiniteExtension.exists_splitExtensionRepresentation σ hσnil ψ hsuccessor
        letI : AddCommGroup Q := instQAdd
        letI : Module K Q := instQModule
        letI : FiniteDimensional K Q := instQFinite
        let τT : T →ₗ⁅K⁆ Module.End K Q := τ.comp e.symm
        refine ⟨Q, inferInstance, inferInstance, inferInstance, τT, ?_, ?_⟩
        · intro z hz
          apply hσcenter z
          apply hτker
          rw [LinearMap.mem_ker]
          change τ (LieAlgebra.SemiDirectSum.inl ψ (centerMapI z)) = 0
          change τ (e.symm (centerMap z)) = 0 at hz
          have heq : e.symm (centerMap z) =
              LieAlgebra.SemiDirectSum.inl ψ (centerMapI z) := by
            apply e.injective
            calc
              e (e.symm (centerMap z)) = centerMap z := e.apply_symm_apply _
              _ = (centerMapI z : T) := rfl
              _ = e (LieAlgebra.SemiDirectSum.inl ψ (centerMapI z)) :=
                (functionalKernelSplitEquiv_inl φ hderived x hx (centerMapI z)).symm
          rw [heq] at hz
          exact hz
        · intro y
          let eNE := nilradicalEquivOfLieEquiv e.symm
          obtain ⟨power, hpower⟩ := hτnil (eNE y)
          refine ⟨power, ?_⟩
          have haction : τ (e.symm (y : T)) = τ ((eNE y :
              Submission.Nilradical.nilradical K (I ⋊⁅ψ⁆ K)) : I ⋊⁅ψ⁆ K) := by
            congr 1
          change (τ (e.symm (y : T))) ^ power = 0
          rw [haction]
          exact hpower

/-- The original center embeds centrally in the solvable radical. -/
def centerToRadical {L : Type u} [LieRing L] [LieAlgebra K L]
    (z : LieAlgebra.center K L) : LieAlgebra.radical K L :=
  ⟨z, LieAlgebra.center_le_radical K L z.2⟩

/-- The radical admits a finite-dimensional representation which separates the original center
and is nilpotent on the radical's own nilradical. -/
theorem exists_radicalRepresentation
    {L : Type u} [LieRing L] [LieAlgebra K L]
    [CharZero K] [FiniteDimensional K L] :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (_ : FiniteDimensional K V)
      (σ : LieAlgebra.radical K L →ₗ⁅K⁆ Module.End K V),
      (∀ z : LieAlgebra.center K L, σ (centerToRadical z) = 0 → z = 0) ∧
        Submission.Nilrepresentation.IsNilrepresentation
          (σ.comp (Submission.Nilradical.nilradical K
            (LieAlgebra.radical K L)).incl) := by
  let centerMap : LieAlgebra.center K L →ₗ⁅K⁆ LieAlgebra.radical K L :=
    { toFun := centerToRadical
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      map_lie' := by
        intro x y
        apply Subtype.ext
        rfl }
  have hcenterMap : Function.Injective centerMap := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun r : LieAlgebra.radical K L ↦ (r : L)) hxy
  have hcentral : ∀ (z : LieAlgebra.center K L) (r : LieAlgebra.radical K L),
      ⁅centerMap z, r⁆ = 0 := by
    intro z r
    apply Subtype.ext
    change ⁅(z : L), (r : L)⁆ = 0
    rw [show ⁅(z : L), (r : L)⁆ = -⁅(r : L), (z : L)⁆ by
      exact (lie_skew (z : L) (r : L)).symm, z.2, neg_zero]
  rcases exists_centerSeparatedNilradicalRepresentation centerMap hcenterMap hcentral with
    ⟨V, instAdd, instModule, instFinite, σ, hseparates, hnil⟩
  refine ⟨V, instAdd, instModule, instFinite, σ, ?_, hnil⟩
  intro z hz
  apply hseparates z
  change σ (centerMap z) = 0
  exact hz

end Submission.RadicalFlag
