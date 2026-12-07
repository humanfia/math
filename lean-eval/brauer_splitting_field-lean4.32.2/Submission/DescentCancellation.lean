import Submission.BrauerReduction
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace Submission.Helpers

open scoped BigOperators TensorProduct

section MatrixSpecialization

variable {K L ι κ m n : Type}
variable [Field K] [Field L] [Algebra K L] [Infinite K]
variable [Fintype ι] [Fintype κ] [Fintype m] [Fintype n]
variable [DecidableEq m]

/-- If two finite families of rectangular matrices over an infinite field have
scalar-extension linear combinations whose product is nonsingular, then such
linear combinations already exist over the base field. -/
theorem exists_matrix_combinations_det_ne_zero
    (F : ι → Matrix n m K) (Q : κ → Matrix m n K)
    (c : ι → L) (d : κ → L)
    (h :
      Matrix.det
        ((∑ j, d j • (Q j).map (algebraMap K L)) *
          (∑ i, c i • (F i).map (algebraMap K L))) ≠ 0) :
    ∃ (a : ι → K) (b : κ → K),
      Matrix.det ((∑ j, b j • Q j) * (∑ i, a i • F i)) ≠ 0 := by
  classical
  let vars := ι ⊕ κ
  let FP : Matrix n m (MvPolynomial vars K) :=
    ∑ i, MvPolynomial.X (R := K) (Sum.inl i : vars) •
      (F i).map (MvPolynomial.C : K →+* MvPolynomial vars K)
  let QP : Matrix m n (MvPolynomial vars K) :=
    ∑ j, MvPolynomial.X (R := K) (Sum.inr j : vars) •
      (Q j).map (MvPolynomial.C : K →+* MvPolynomial vars K)
  let p : MvPolynomial vars K := Matrix.det (QP * FP)
  have hFP : ∀ r s, (FP r s).IsHomogeneous 1 := by
    intro r s
    dsimp only [FP]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply]
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    change
      (MvPolynomial.X (R := K) (Sum.inl i : vars) *
        MvPolynomial.C (F i r s)).IsHomogeneous 1
    simpa only [Nat.add_zero] using
      (MvPolynomial.isHomogeneous_X (R := K) (Sum.inl i)).mul
        (MvPolynomial.isHomogeneous_C vars (F i r s))
  have hQP : ∀ r s, (QP r s).IsHomogeneous 1 := by
    intro r s
    dsimp only [QP]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply]
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    change
      (MvPolynomial.X (R := K) (Sum.inr j : vars) *
        MvPolynomial.C (Q j r s)).IsHomogeneous 1
    simpa only [Nat.add_zero] using
      (MvPolynomial.isHomogeneous_X (R := K) (Sum.inr j)).mul
        (MvPolynomial.isHomogeneous_C vars (Q j r s))
  have hmul : ∀ r s, ((QP * FP) r s).IsHomogeneous 2 := by
    intro r s
    simp only [Matrix.mul_apply]
    apply MvPolynomial.IsHomogeneous.sum
    intro k _
    simpa using (hQP r k).mul (hFP k s)
  have hpHom :
      p.IsHomogeneous (2 * Fintype.card m) := by
    dsimp only [p]
    rw [Matrix.det_apply]
    apply MvPolynomial.IsHomogeneous.sum
    intro e _
    have hprod := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i => (QP * FP) (e i) i) (fun _ => 2)
      (fun i _ => hmul (e i) i)
    have hprod' :
        (∏ i, (QP * FP) (e i) i).IsHomogeneous
          (2 * Fintype.card m) := by
      convert hprod using 1
      simp [mul_comm]
    obtain he | he := Int.units_eq_one_or (Equiv.Perm.sign e)
    · simpa [he] using hprod'
    · simpa [he] using hprod'.neg
  let z : vars → L := Sum.elim c d
  let ev : MvPolynomial vars K →+* L :=
    MvPolynomial.eval₂Hom (algebraMap K L) z
  have hFP_eval :
      (FP.map ev) = ∑ i, c i • (F i).map (algebraMap K L) := by
    ext r s
    dsimp only [FP]
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [ev, z, MvPolynomial.eval₂Hom]
  have hQP_eval :
      (QP.map ev) = ∑ j, d j • (Q j).map (algebraMap K L) := by
    ext r s
    dsimp only [QP]
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [ev, z, MvPolynomial.eval₂Hom]
  have hp_eval :
      ev p =
        Matrix.det
          ((∑ j, d j • (Q j).map (algebraMap K L)) *
            (∑ i, c i • (F i).map (algebraMap K L))) := by
    calc
      ev p = Matrix.det ((QP * FP).map ev) := ev.map_det (QP * FP)
      _ = Matrix.det (QP.map ev * FP.map ev) := by rw [Matrix.map_mul]
      _ = _ := by rw [hQP_eval, hFP_eval]
  have hp0 : p ≠ 0 := by
    intro hp
    apply h
    rw [← hp_eval, hp]
    exact map_zero ev
  have hex : ∃ x : vars → K, MvPolynomial.eval x p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp0 (hpHom.eq_zero_of_forall_eval_eq_zero hall)
  rcases hex with ⟨x, hx⟩
  refine ⟨fun i => x (Sum.inl i), fun j => x (Sum.inr j), ?_⟩
  let evK : MvPolynomial vars K →+* K := MvPolynomial.eval x
  have hFP_evalK :
      FP.map evK = ∑ i, x (Sum.inl i) • F i := by
    ext r s
    dsimp only [FP]
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      map_sum, smul_eq_mul, map_mul, evK, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
  have hQP_evalK :
      QP.map evK = ∑ j, x (Sum.inr j) • Q j := by
    ext r s
    dsimp only [QP]
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      map_sum, smul_eq_mul, map_mul, evK, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
  have hp_evalK :
      evK p =
        Matrix.det
          ((∑ j, x (Sum.inr j) • Q j) *
            (∑ i, x (Sum.inl i) • F i)) := by
    calc
      evK p = Matrix.det ((QP * FP).map evK) := evK.map_det (QP * FP)
      _ = Matrix.det (QP.map evK * FP.map evK) := by rw [Matrix.map_mul]
      _ = _ := by rw [hQP_evalK, hFP_evalK]
  rw [← hp_evalK]
  exact hx

end MatrixSpecialization

section IntertwiningBaseChange

variable {K L G A B : Type}
variable [Field K] [Field L] [Algebra K L] [Group G]
variable [AddCommGroup A] [Module K A]
variable [AddCommGroup B] [Module K B]

/-- Scalar extension of an intertwining map. -/
def baseChangeIntertwiningMap
    (rho : Representation K G A) (tau : Representation K G B)
    (f : rho.IntertwiningMap tau) :
    (baseChangeRepresentation (L := L) rho).IntertwiningMap
      (baseChangeRepresentation (L := L) tau) where
  toLinearMap := f.toLinearMap.baseChange L
  isIntertwining' g := by
    simpa only [baseChangeRepresentation_apply, LinearMap.baseChange_comp] using
      congrArg (fun q : A →ₗ[K] B => q.baseChange L) (f.isIntertwining' g)

@[simp]
theorem baseChangeIntertwiningMap_apply_tmul
    (rho : Representation K G A) (tau : Representation K G B)
    (f : rho.IntertwiningMap tau) (c : L) (a : A) :
    baseChangeIntertwiningMap (L := L) rho tau f (c ⊗ₜ[K] a) =
      c ⊗ₜ[K] f a := by
  rfl

/-- The scalar-extension map on spaces of intertwining maps. -/
noncomputable def baseChangeIntertwining
    (rho : Representation K G A) (tau : Representation K G B) :
    L ⊗[K] (rho.IntertwiningMap tau) →ₗ[L]
      (baseChangeRepresentation (L := L) rho).IntertwiningMap
        (baseChangeRepresentation (L := L) tau) := by
  let T :=
    (baseChangeRepresentation (L := L) rho).IntertwiningMap
      (baseChangeRepresentation (L := L) tau)
  letI : Module K T := Module.compHom T (algebraMap K L)
  letI : IsScalarTower K L T := IsScalarTower.of_compHom K L T
  exact TensorProduct.AlgebraTensorModule.lift
    { toFun := fun (c : L) =>
        { toFun := fun f => c • baseChangeIntertwiningMap (L := L) rho tau f
          map_add' := fun f g => by
            apply Representation.IntertwiningMap.ext
            apply LinearMap.ext
            intro x
            simp [baseChangeIntertwiningMap]
          map_smul' := fun (r : K) f => by
            have hbc :
                baseChangeIntertwiningMap (L := L) rho tau (r • f) =
                  algebraMap K L r •
                    baseChangeIntertwiningMap (L := L) rho tau f := by
              apply Representation.IntertwiningMap.ext
              apply LinearMap.ext
              intro x
              simp only [baseChangeIntertwiningMap,
                Representation.IntertwiningMap.toLinearMap_smul,
                LinearMap.baseChange_smul]
              simp only [LinearMap.smul_apply]
              exact (IsScalarTower.algebraMap_smul L r
                (LinearMap.baseChange L f.toLinearMap x)).symm
            rw [hbc]
            change
              c • (algebraMap K L r •
                  baseChangeIntertwiningMap (L := L) rho tau f) =
                algebraMap K L r •
                  (c • baseChangeIntertwiningMap (L := L) rho tau f)
            exact smul_comm c (algebraMap K L r)
              (baseChangeIntertwiningMap (L := L) rho tau f) }
      map_add' := fun (c d : L) => by
        apply LinearMap.ext
        intro f
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        simp [add_smul]
      map_smul' := fun (c d : L) => by
        apply LinearMap.ext
        intro f
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        simp [mul_smul] }

@[simp]
theorem baseChangeIntertwining_tmul_apply
    (rho : Representation K G A) (tau : Representation K G B)
    (c : L) (f : rho.IntertwiningMap tau) (x : L ⊗[K] A) :
    baseChangeIntertwining (L := L) rho tau (c ⊗ₜ[K] f) x =
      c • f.toLinearMap.baseChange L x := by
  simp [baseChangeIntertwining, baseChangeIntertwiningMap]

theorem baseChangeRepresentation_character
    [Module.Finite K A] (rho : Representation K G A) (g : G) :
    (baseChangeRepresentation (L := L) rho).character g =
      algebraMap K L (rho.character g) := by
  simp only [Representation.character, baseChangeRepresentation_apply]
  exact LinearMap.trace_baseChange (rho g) L

variable [Fintype G] [CharZero K] [CharZero L]
variable [Module.Finite K A] [Module.Finite K B]

/-- Scalar extension preserves the dimension of an intertwining-map space in
characteristic zero. -/
theorem finrank_intertwiningMap_baseChange
    (rho : Representation K G A) (tau : Representation K G B) :
    Module.finrank K (rho.IntertwiningMap tau) =
      Module.finrank L
        ((baseChangeRepresentation (L := L) rho).IntertwiningMap
          (baseChangeRepresentation (L := L) tau)) := by
  letI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  letI : NeZero (Nat.card G : K) := NeZero.charZero
  letI : NeZero (Nat.card G : L) := NeZero.charZero
  letI : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (NeZero.ne (Nat.card G : K))
  letI : Invertible (Nat.card G : L) :=
    invertibleOfNonzero (NeZero.ne (Nat.card G : L))
  have hK :=
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank rho tau
  have hL :=
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank
      (baseChangeRepresentation (L := L) rho)
      (baseChangeRepresentation (L := L) tau)
  apply Nat.cast_injective (R := L)
  calc
    (Module.finrank K (rho.IntertwiningMap tau) : L) =
        algebraMap K L
          (Module.finrank K (rho.IntertwiningMap tau) : K) := by simp
    _ = algebraMap K L
        ((Nat.card G : K)⁻¹ *
          ∑ g : G, tau.character g * rho.character g⁻¹) := by rw [hK]
    _ = (Nat.card G : L)⁻¹ *
        ∑ g : G,
          (baseChangeRepresentation (L := L) tau).character g *
            (baseChangeRepresentation (L := L) rho).character g⁻¹ := by
      simp [baseChangeRepresentation_character]
    _ = (Module.finrank L
        ((baseChangeRepresentation (L := L) rho).IntertwiningMap
          (baseChangeRepresentation (L := L) tau)) : L) := hL

/-- Every intertwining map between scalar-extended finite-dimensional
representations is a scalar-extension linear combination of intertwining maps
over the base field. -/
theorem baseChangeIntertwining_bijective
    (rho : Representation K G A) (tau : Representation K G B) :
    Function.Bijective (baseChangeIntertwining (L := L) rho tau) := by
  let inc :
      rho.IntertwiningMap tau →ₗ[K] A →ₗ[K] B :=
    Representation.IntertwiningMap.toLinearMapl (ρ := rho) (σ := tau)
  have hinc : Function.Injective inc :=
    Representation.IntertwiningMap.toLinearMap_injective rho tau
  have hincL : Function.Injective (inc.baseChange L) :=
    Module.Flat.lTensor_preserves_injective_linearMap inc hinc
  have hnatural :
      ∀ (t : L ⊗[K] (rho.IntertwiningMap tau)) (a : A),
        lTensorHomEquivHomLTensor K A L B (inc.baseChange L t) a =
          baseChangeIntertwining (L := L) rho tau t (1 ⊗ₜ[K] a) := by
    intro t a
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c f =>
        simp [inc, lTensorHomEquivHomLTensor_apply,
          TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy =>
        simp only [map_add]
        change
          lTensorHomEquivHomLTensor K A L B (inc.baseChange L x) a +
              lTensorHomEquivHomLTensor K A L B (inc.baseChange L y) a =
            baseChangeIntertwining (L := L) rho tau x (1 ⊗ₜ[K] a) +
              baseChangeIntertwining (L := L) rho tau y (1 ⊗ₜ[K] a)
        exact congrArg₂ (· + ·) hx hy
  have hinj : Function.Injective (baseChangeIntertwining (L := L) rho tau) := by
    intro x y hxy
    apply hincL
    apply (lTensorHomEquivHomLTensor K A L B).injective
    apply LinearMap.ext
    intro a
    rw [hnatural, hnatural, hxy]
  have hdim :
      Module.finrank L (L ⊗[K] rho.IntertwiningMap tau) =
        Module.finrank L
          ((baseChangeRepresentation (L := L) rho).IntertwiningMap
            (baseChangeRepresentation (L := L) tau)) := by
    rw [Module.finrank_baseChange,
      finrank_intertwiningMap_baseChange (L := L) rho tau]
  have hsurj : Function.Surjective (baseChangeIntertwining (L := L) rho tau) :=
    have hiff :
        Function.Injective (baseChangeIntertwining (L := L) rho tau) ↔
          Function.Surjective (baseChangeIntertwining (L := L) rho tau) :=
      LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (V := L ⊗[K] (rho.IntertwiningMap tau))
        (V₂ :=
          (baseChangeRepresentation (L := L) rho).IntertwiningMap
            (baseChangeRepresentation (L := L) tau))
        (f := baseChangeIntertwining (L := L) rho tau) hdim
    hiff.mp hinj
  exact ⟨hinj, hsurj⟩

end IntertwiningBaseChange

section FiniteIntertwiningExpansion

variable {K L G A B : Type}
variable [Field K] [Field L] [Algebra K L] [Group G] [Fintype G]
variable [CharZero K] [CharZero L]
variable [AddCommGroup A] [Module K A] [FiniteDimensional K A]
variable [AddCommGroup B] [Module K B] [FiniteDimensional K B]

omit [Fintype G] [CharZero K] [FiniteDimensional K A]
    [FiniteDimensional K B] in
theorem intertwiningMap_toLinearMap_fintype_sum
    {ι : Type} [Fintype ι]
    (rho : Representation K G A) (tau : Representation K G B)
    (F : ι → rho.IntertwiningMap tau) :
    (∑ i, F i).toLinearMap = ∑ i, (F i).toLinearMap := by
  classical
  change
    Representation.IntertwiningMap.toLinearMapl rho tau (∑ i, F i) =
      ∑ i, Representation.IntertwiningMap.toLinearMapl rho tau (F i)
  simp

/-- An intertwining map after scalar extension is a finite linear combination
of scalar extensions of intertwining maps over the base field. -/
theorem exists_finite_baseChangeIntertwining_expansion
    (rho : Representation K G A) (tau : Representation K G B)
    (u :
      (baseChangeRepresentation (L := L) rho).IntertwiningMap
        (baseChangeRepresentation (L := L) tau)) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → rho.IntertwiningMap tau)
      (c : ι → L),
      u = ∑ i, c i • baseChangeIntertwiningMap (L := L) rho tau (F i) := by
  classical
  obtain ⟨t, rfl⟩ :=
    (baseChangeIntertwining_bijective (L := L) rho tau).2 u
  induction t using TensorProduct.induction_on with
  | zero =>
      refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, ?_⟩
      simp
  | tmul c f =>
      refine ⟨Unit, inferInstance, fun _ => f, fun _ => c, ?_⟩
      simp only [Fintype.sum_unique]
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      change
        baseChangeIntertwining (L := L) rho tau (c ⊗ₜ[K] f) x =
          c • LinearMap.baseChange L f.toLinearMap x
      exact baseChangeIntertwining_tmul_apply (L := L) rho tau c f x
  | add x y hx hy =>
      rcases hx with ⟨ι, instι, F, c, hx⟩
      rcases hy with ⟨κ, instκ, Q, d, hy⟩
      letI : Fintype ι := instι
      letI : Fintype κ := instκ
      refine ⟨ι ⊕ κ, inferInstance, Sum.elim F Q, Sum.elim c d, ?_⟩
      rw [map_add, hx, hy]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

end FiniteIntertwiningExpansion

section IntertwiningSpecialization

variable {K L G A B : Type}
variable [Field K] [Field L] [Algebra K L] [Infinite K]
variable [Group G] [Fintype G] [CharZero K] [CharZero L]
variable [AddCommGroup A] [Module K A] [FiniteDimensional K A]
variable [AddCommGroup B] [Module K B] [FiniteDimensional K B]

/-- A split injection between scalar-extended representations can be replaced
by a split injection already defined over the base field. -/
theorem exists_intertwining_split_of_baseChange_split
    (rho : Representation K G A) (tau : Representation K G B)
    (fL :
      (baseChangeRepresentation (L := L) rho).IntertwiningMap
        (baseChangeRepresentation (L := L) tau))
    (qL :
      (baseChangeRepresentation (L := L) tau).IntertwiningMap
        (baseChangeRepresentation (L := L) rho))
    (hsplit : qL.comp fL =
      Representation.IntertwiningMap.id
        (baseChangeRepresentation (L := L) rho)) :
    ∃ (f : rho.IntertwiningMap tau) (q : tau.IntertwiningMap rho),
      Function.Bijective (q.comp f) := by
  classical
  rcases exists_finite_baseChangeIntertwining_expansion
      (L := L) rho tau fL with ⟨ι, instι, F, c, hfL⟩
  rcases exists_finite_baseChangeIntertwining_expansion
      (L := L) tau rho qL with ⟨κ, instκ, Q, d, hqL⟩
  letI : Fintype ι := instι
  letI : Fintype κ := instκ
  let bA := Module.Free.chooseBasis K A
  let bB := Module.Free.chooseBasis K B
  letI : Fintype (Module.Free.ChooseBasisIndex K A) :=
    Fintype.ofFinite (Module.Free.ChooseBasisIndex K A)
  letI : Fintype (Module.Free.ChooseBasisIndex K B) :=
    Fintype.ofFinite (Module.Free.ChooseBasisIndex K B)
  letI : DecidableEq (Module.Free.ChooseBasisIndex K A) :=
    Classical.typeDecidableEq (Module.Free.ChooseBasisIndex K A)
  letI : DecidableEq (Module.Free.ChooseBasisIndex K B) :=
    Classical.typeDecidableEq (Module.Free.ChooseBasisIndex K B)
  let FM : ι → Matrix (Module.Free.ChooseBasisIndex K B)
      (Module.Free.ChooseBasisIndex K A) K :=
    fun i => LinearMap.toMatrix bA bB (F i).toLinearMap
  let QM : κ → Matrix (Module.Free.ChooseBasisIndex K A)
      (Module.Free.ChooseBasisIndex K B) K :=
    fun j => LinearMap.toMatrix bB bA (Q j).toLinearMap
  have hdetL :
      Matrix.det
        ((∑ j, d j • (QM j).map (algebraMap K L)) *
          (∑ i, c i • (FM i).map (algebraMap K L))) ≠ 0 := by
    have hmatrixF :
        ∑ i, c i • (FM i).map (algebraMap K L) =
          LinearMap.toMatrix (Algebra.TensorProduct.basis L bA)
            (Algebra.TensorProduct.basis L bB)
            fL.toLinearMap := by
      have hlinearF :
          fL.toLinearMap =
            ∑ i, c i • (F i).toLinearMap.baseChange L := by
        rw [hfL, intertwiningMap_toLinearMap_fintype_sum]
        simp only [Representation.IntertwiningMap.toLinearMap_smul,
          baseChangeIntertwiningMap]
      rw [hlinearF, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      dsimp only [FM]
      rw [LinearMap.toMatrix_baseChange]
    have hmatrixQ :
        ∑ j, d j • (QM j).map (algebraMap K L) =
          LinearMap.toMatrix (Algebra.TensorProduct.basis L bB)
            (Algebra.TensorProduct.basis L bA)
            qL.toLinearMap := by
      have hlinearQ :
          qL.toLinearMap =
            ∑ j, d j • (Q j).toLinearMap.baseChange L := by
        rw [hqL, intertwiningMap_toLinearMap_fintype_sum]
        simp only [Representation.IntertwiningMap.toLinearMap_smul,
          baseChangeIntertwiningMap]
      rw [hlinearQ, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      dsimp only [QM]
      rw [LinearMap.toMatrix_baseChange]
    rw [hmatrixF, hmatrixQ, ← LinearMap.toMatrix_comp]
    have hlinear :
        qL.toLinearMap.comp fL.toLinearMap = LinearMap.id := by
      exact congrArg Representation.IntertwiningMap.toLinearMap hsplit
    rw [hlinear, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨a, b, hab⟩ :=
    exists_matrix_combinations_det_ne_zero FM QM c d hdetL
  let f : rho.IntertwiningMap tau := ∑ i, a i • F i
  let q : tau.IntertwiningMap rho := ∑ j, b j • Q j
  refine ⟨f, q, ?_⟩
  have hmatrixK :
      LinearMap.toMatrix bA bA (q.toLinearMap.comp f.toLinearMap) =
        (∑ j, b j • QM j) * (∑ i, a i • FM i) := by
    have hlinearF :
        f.toLinearMap = ∑ i, a i • (F i).toLinearMap := by
      dsimp only [f]
      rw [intertwiningMap_toLinearMap_fintype_sum]
      simp only [Representation.IntertwiningMap.toLinearMap_smul]
    have hlinearQ :
        q.toLinearMap = ∑ j, b j • (Q j).toLinearMap := by
      dsimp only [q]
      rw [intertwiningMap_toLinearMap_fintype_sum]
      simp only [Representation.IntertwiningMap.toLinearMap_smul]
    rw [LinearMap.toMatrix_comp bA bB bA]
    rw [hlinearQ, hlinearF, map_sum, map_sum]
    simp only [map_smul, FM, QM]
  let hdet :
      LinearMap.det (q.toLinearMap.comp f.toLinearMap) ≠ 0 := by
    rw [← LinearMap.det_toMatrix bA, hmatrixK]
    exact hab
  exact (LinearMap.equivOfDetNeZero
    (q.toLinearMap.comp f.toLinearMap) hdet).bijective

end IntertwiningSpecialization

section SplitComplement

variable {K G A B : Type}
variable [Field K] [Group G]
variable [AddCommGroup A] [Module K A]
variable [AddCommGroup B] [Module K B]

/-- An equivariant split injection identifies its codomain with the product of
its domain and the kernel of the retraction. -/
noncomputable def splitComplementEquiv
    (rho : Representation K G A) (tau : Representation K G B)
    (f : rho.IntertwiningMap tau) (q : tau.IntertwiningMap rho)
    (hsplit : q.comp f = Representation.IntertwiningMap.id rho) :
    (rho.prod q.ker.toRepresentation).Equiv tau := by
  have hqf (a : A) : q (f a) = a := by
    have h := congrArg (fun u : rho.IntertwiningMap rho => u a) hsplit
    simpa using h
  let e : (A × q.ker.toSubmodule) ≃ₗ[K] B :=
    { toFun := fun x => f x.1 + x.2.1
      map_add' := fun x y => by
        change f (x.1 + y.1) + (x.2.1 + y.2.1) =
          (f x.1 + x.2.1) + (f y.1 + y.2.1)
        rw [map_add]
        abel
      map_smul' := fun c x => by
        change f (c • x.1) + c • x.2.1 = c • (f x.1 + x.2.1)
        rw [map_smul, smul_add]
      invFun := fun y =>
        (q y, ⟨y - f (q y), by
          change q (y - f (q y)) = 0
          rw [map_sub, hqf, sub_self]⟩)
      left_inv := fun x => by
        have hc : q x.2.1 = 0 := x.2.2
        apply Prod.ext
        · change q (f x.1 + x.2.1) = x.1
          rw [map_add, hqf, hc, add_zero]
        · apply Subtype.ext
          change f x.1 + x.2.1 - f (q (f x.1 + x.2.1)) = x.2.1
          rw [map_add, hqf, hc, add_zero, add_sub_cancel_left]
      right_inv := fun y => by
        change f (q y) + (y - f (q y)) = y
        abel }
  apply Representation.Equiv.mk e
  intro g
  apply LinearMap.ext
  rintro ⟨a, c⟩
  change f (rho g a) + tau g c.1 = tau g (f a + c.1)
  rw [f.isIntertwining, map_add]

end SplitComplement

section IntertwiningCancellation

variable {K G V A B : Type}
variable [Field K] [Group G]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup A] [Module K A]
variable [AddCommGroup B] [Module K B]

/-- Postcomposition with an equivalence gives an equivalence of intertwining
spaces. -/
noncomputable def intertwiningMapTargetEquiv
    (rho : Representation K G V)
    {tau : Representation K G A} {upsilon : Representation K G B}
    (e : tau.Equiv upsilon) :
    rho.IntertwiningMap tau ≃ₗ[K] rho.IntertwiningMap upsilon where
  toFun f := e.toIntertwiningMap.comp f
  map_add' f g := by rw [Representation.IntertwiningMap.add_comp]
  map_smul' c f := by
    simpa only [RingHom.id_apply] using
      Representation.IntertwiningMap.comp_smul
        rho tau upsilon c e.toIntertwiningMap f
  invFun f := e.symm.toIntertwiningMap.comp f
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    simp
  right_inv f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    simp

/-- Intertwining into a product is the product of the two intertwining
spaces. -/
noncomputable def intertwiningMapProdEquiv
    (rho : Representation K G V)
    (tau : Representation K G A) (upsilon : Representation K G B) :
    rho.IntertwiningMap (tau.prod upsilon) ≃ₗ[K]
      (rho.IntertwiningMap tau × rho.IntertwiningMap upsilon) := by
  let fstI : (tau.prod upsilon).IntertwiningMap tau :=
    { toLinearMap := LinearMap.fst K A B
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        rintro ⟨a, b⟩
        rfl }
  let sndI : (tau.prod upsilon).IntertwiningMap upsilon :=
    { toLinearMap := LinearMap.snd K A B
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        rintro ⟨a, b⟩
        rfl }
  let pairI :
      (rho.IntertwiningMap tau × rho.IntertwiningMap upsilon) →
        rho.IntertwiningMap (tau.prod upsilon) :=
    fun p =>
      { toLinearMap := LinearMap.prod p.1.toLinearMap p.2.toLinearMap
        isIntertwining' := by
          intro g
          apply LinearMap.ext
          intro x
          apply Prod.ext
          · exact Representation.IntertwiningMap.isIntertwining rho tau p.1 g x
          · exact Representation.IntertwiningMap.isIntertwining rho upsilon p.2 g x }
  exact
    { toFun := fun f => (fstI.comp f, sndI.comp f)
      map_add' := fun f g => by
        apply Prod.ext
        · change fstI.comp (f + g) = fstI.comp f + fstI.comp g
          exact Representation.IntertwiningMap.add_comp
            rho (tau.prod upsilon) tau fstI f g
        · change sndI.comp (f + g) = sndI.comp f + sndI.comp g
          exact Representation.IntertwiningMap.add_comp
            rho (tau.prod upsilon) upsilon sndI f g
      map_smul' := fun c f => by
        apply Prod.ext
        · change fstI.comp (c • f) = c • fstI.comp f
          exact Representation.IntertwiningMap.comp_smul
            rho (tau.prod upsilon) tau c fstI f
        · change sndI.comp (c • f) = c • sndI.comp f
          exact Representation.IntertwiningMap.comp_smul
            rho (tau.prod upsilon) upsilon c sndI f
      invFun := pairI
      left_inv := fun f => by
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        rfl
      right_inv := fun p => by
        apply Prod.ext <;>
          apply Representation.IntertwiningMap.ext <;>
          apply LinearMap.ext <;>
          intro x <;>
          rfl }

variable [IsAlgClosed K]
variable [FiniteDimensional K V] [FiniteDimensional K A]
variable [FiniteDimensional K B]

/-- Cancellation of a common summand in semisimple finite-group
representations, when the remaining source summand is irreducible. -/
theorem nonempty_equiv_cancel_prod_of_irreducible
    (rho : Representation K G V) [Representation.IsIrreducible rho]
    (tau : Representation K G A) (upsilon : Representation K G B)
    (e : (tau.prod upsilon).Equiv (rho.prod tau)) :
    Nonempty (rho.Equiv upsilon) := by
  let ep := intertwiningMapProdEquiv rho tau upsilon
  let ep' := intertwiningMapProdEquiv rho rho tau
  let et := intertwiningMapTargetEquiv rho e
  have hp :
      Module.finrank K (rho.IntertwiningMap (tau.prod upsilon)) =
        Module.finrank K (rho.IntertwiningMap tau) +
          Module.finrank K (rho.IntertwiningMap upsilon) := by
    rw [LinearEquiv.finrank_eq ep, Module.finrank_prod]
  have hp' :
      Module.finrank K (rho.IntertwiningMap (rho.prod tau)) =
        Module.finrank K (rho.IntertwiningMap rho) +
          Module.finrank K (rho.IntertwiningMap tau) := by
    rw [LinearEquiv.finrank_eq ep', Module.finrank_prod]
  have ht :
      Module.finrank K (rho.IntertwiningMap (tau.prod upsilon)) =
        Module.finrank K (rho.IntertwiningMap (rho.prod tau)) :=
    LinearEquiv.finrank_eq et
  have hhom :
      Module.finrank K (rho.IntertwiningMap upsilon) = 1 := by
    have hself :=
      Representation.IsIrreducible.finrank_intertwiningMap_self rho
    omega
  have hhompos :
      0 < Module.finrank K (rho.IntertwiningMap upsilon) := by omega
  obtain ⟨u, hu⟩ :=
    (Module.finrank_pos_iff_exists_ne_zero (R := K)).mp hhompos
  have huinj : Function.Injective u :=
    (Representation.IsIrreducible.injective_or_eq_zero u).resolve_right hu
  have hdim : Module.finrank K V = Module.finrank K B := by
    have hedim := e.toLinearEquiv.finrank_eq
    simp only [Module.finrank_prod] at hedim
    omega
  have husurj : Function.Surjective u :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := u.toLinearMap) hdim).mp huinj
  exact ⟨u.ofBijective ⟨huinj, husurj⟩⟩

end IntertwiningCancellation

section BaseChangeEquivalences

variable {K L G A B A' B' : Type}
variable [Field K] [Field L] [Algebra K L] [Group G]
variable [AddCommGroup A] [Module K A]
variable [AddCommGroup B] [Module K B]
variable [AddCommGroup A'] [Module K A']
variable [AddCommGroup B'] [Module K B']

/-- Products preserve equivalences of representations. -/
noncomputable def prodRepresentationEquiv
    {rho : Representation K G A} {rho' : Representation K G A'}
    {tau : Representation K G B} {tau' : Representation K G B'}
    (e : rho.Equiv rho') (f : tau.Equiv tau') :
    (rho.prod tau).Equiv (rho'.prod tau') := by
  apply Representation.Equiv.mk
    (e.toLinearEquiv.prodCongr f.toLinearEquiv)
  intro g
  apply LinearMap.ext
  rintro ⟨a, b⟩
  apply Prod.ext
  · exact Representation.IntertwiningMap.isIntertwining
      rho rho' e.toIntertwiningMap g a
  · exact Representation.IntertwiningMap.isIntertwining
      tau tau' f.toIntertwiningMap g b

/-- Scalar extension carries an equivalence of representations to an
equivalence of their scalar extensions. -/
noncomputable def baseChangeRepresentationEquiv
    (rho : Representation K G A) (tau : Representation K G B)
    (e : rho.Equiv tau) :
    (baseChangeRepresentation (L := L) rho).Equiv
      (baseChangeRepresentation (L := L) tau) := by
  apply Representation.Equiv.mk
    (e.toLinearEquiv.baseChange K L A B)
  intro g
  simpa only [baseChangeRepresentation_apply, LinearEquiv.coe_baseChange,
    LinearMap.baseChange_comp] using
    congrArg (fun f : A →ₗ[K] B => f.baseChange L)
      (e.toIntertwiningMap.isIntertwining' g)

/-- Scalar extension commutes with the product of two representations. -/
noncomputable def baseChangeProdEquiv
    (rho : Representation K G A) (tau : Representation K G B) :
    (baseChangeRepresentation (L := L) (rho.prod tau)).Equiv
      ((baseChangeRepresentation (L := L) rho).prod
        (baseChangeRepresentation (L := L) tau)) := by
  let e : (L ⊗[K] (A × B)) ≃ₗ[L]
      (L ⊗[K] A) × (L ⊗[K] B) :=
    TensorProduct.prodRight K L L A B
  apply Representation.Equiv.mk e
  intro g
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul c x => simp [e]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

end BaseChangeEquivalences

section DescentCancellation

variable {K L G V U : Type}
variable [Field K] [Field L] [CharZero K] [CharZero L]
variable [Group G] [Fintype G] [IsAlgClosed L]
variable [AddCommGroup V] [Module L V] [FiniteDimensional L V]
variable [AddCommGroup U] [Module L U] [FiniteDimensional L U]

/-- Descent is closed under cancellation of a common summand when the
remaining summand is irreducible. -/
theorem Descends.cancel_prod
    (fieldMap : K →+* L)
    (rho : Representation L G V) [Representation.IsIrreducible rho]
    (tau : Representation L G U)
    (hprod : Descends fieldMap (rho.prod tau))
    (htau : Descends fieldMap tau) :
    Descends fieldMap rho := by
  rcases hprod with
    ⟨WA, instAddA, instModuleA, sigmaA, eA, heA⟩
  rcases htau with
    ⟨WB, instAddB, instModuleB, sigmaB, eB, heB⟩
  letI : AddCommGroup WA := instAddA
  letI : Module K WA := instModuleA
  letI : AddCommGroup WB := instAddB
  letI : Module K WB := instModuleB
  letI : Algebra K L := fieldMap.toAlgebra
  let equivA :
      (baseChangeRepresentation (L := L) sigmaA).Equiv (rho.prod tau) := by
    apply Representation.Equiv.mk eA
    intro g
    apply LinearMap.ext
    intro x
    exact heA g x
  let equivB :
      (baseChangeRepresentation (L := L) sigmaB).Equiv tau := by
    apply Representation.Equiv.mk eB
    intro g
    apply LinearMap.ext
    intro x
    exact heB g x
  letI : Module.Finite L (L ⊗[K] WA) :=
    Module.Finite.equiv equivA.toLinearEquiv.symm
  letI : Module.Finite L (L ⊗[K] WB) :=
    Module.Finite.equiv equivB.toLinearEquiv.symm
  letI : Module.Finite K WA :=
    Module.Finite.of_finite_tensorProduct_of_faithfullyFlat L
  letI : Module.Finite K WB :=
    Module.Finite.of_finite_tensorProduct_of_faithfullyFlat L
  let equivRight :
      (rho.prod tau).Equiv
        (rho.prod (baseChangeRepresentation (L := L) sigmaB)) :=
    prodRepresentationEquiv (Representation.Equiv.refl rho) equivB.symm
  let equivStable :
      (baseChangeRepresentation (L := L) sigmaA).Equiv
        (rho.prod (baseChangeRepresentation (L := L) sigmaB)) :=
    equivA.trans equivRight
  let inrI :
      (baseChangeRepresentation (L := L) sigmaB).IntertwiningMap
        (rho.prod (baseChangeRepresentation (L := L) sigmaB)) :=
    { toLinearMap := LinearMap.inr L V (L ⊗[K] WB)
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro x
        apply Prod.ext <;> simp }
  let sndI :
      (rho.prod (baseChangeRepresentation (L := L) sigmaB)).IntertwiningMap
        (baseChangeRepresentation (L := L) sigmaB) :=
    { toLinearMap := LinearMap.snd L V (L ⊗[K] WB)
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        rintro ⟨v, w⟩
        rfl }
  let fL := equivStable.symm.toIntertwiningMap.comp inrI
  let qL := sndI.comp equivStable.toIntertwiningMap
  have hsplitL :
      qL.comp fL =
        Representation.IntertwiningMap.id
          (baseChangeRepresentation (L := L) sigmaB) := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    simp [qL, fL, sndI, inrI]
  obtain ⟨f, q, hqf⟩ :=
    exists_intertwining_split_of_baseChange_split
      (L := L) sigmaB sigmaA fL qL hsplitL
  let u : sigmaB.Equiv sigmaB := (q.comp f).ofBijective hqf
  let r : sigmaA.IntertwiningMap sigmaB :=
    u.symm.toIntertwiningMap.comp q
  have hrf :
      r.comp f = Representation.IntertwiningMap.id sigmaB := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change u.symm (q (f x)) = x
    change u.symm (u x) = x
    exact u.symm_apply_apply x
  let sigmaC := r.ker.toRepresentation
  let equivSplitK :
      (sigmaB.prod sigmaC).Equiv sigmaA :=
    splitComplementEquiv sigmaB sigmaA f r hrf
  let equivSplitL :
      ((baseChangeRepresentation (L := L) sigmaB).prod
        (baseChangeRepresentation (L := L) sigmaC)).Equiv
          (baseChangeRepresentation (L := L) sigmaA) :=
    (baseChangeProdEquiv (L := L) sigmaB sigmaC).symm.trans
      (baseChangeRepresentationEquiv (L := L)
        (sigmaB.prod sigmaC) sigmaA equivSplitK)
  let equivCancel :
      ((baseChangeRepresentation (L := L) sigmaB).prod
        (baseChangeRepresentation (L := L) sigmaC)).Equiv
          (rho.prod (baseChangeRepresentation (L := L) sigmaB)) :=
    equivSplitL.trans equivStable
  obtain ⟨equivC⟩ :=
    nonempty_equiv_cancel_prod_of_irreducible rho
      (baseChangeRepresentation (L := L) sigmaB)
      (baseChangeRepresentation (L := L) sigmaC) equivCancel
  refine ⟨r.ker.toSubmodule, inferInstance, inferInstance, sigmaC,
    equivC.symm.toLinearEquiv, ?_⟩
  intro g x
  exact LinearMap.congr_fun
    (equivC.symm.toIntertwiningMap.isIntertwining' g) x

end DescentCancellation

section StableDescent

variable {K L G V U T : Type}
variable [Field K] [Field L] [CharZero K] [CharZero L]
variable [Group G] [Fintype G] [IsAlgClosed L]
variable [AddCommGroup V] [Module L V] [FiniteDimensional L V]
variable [AddCommGroup U] [Module L U] [FiniteDimensional L U]
variable [AddCommGroup T] [Module L T]

/-- An irreducible representation descends from any stable equivalence
`rho ⊕ tau ≃ upsilon` whose two auxiliary representations descend.  This is
the form in which an integral induction relation is used. -/
theorem Descends.of_stable_equiv
    (fieldMap : K →+* L)
    (rho : Representation L G V) [Representation.IsIrreducible rho]
    (tau : Representation L G U) (upsilon : Representation L G T)
    (e : (rho.prod tau).Equiv upsilon)
    (htau : Descends fieldMap tau)
    (hupsilon : Descends fieldMap upsilon) :
    Descends fieldMap rho := by
  apply Descends.cancel_prod fieldMap rho tau
  · exact Descends.of_equiv fieldMap upsilon (rho.prod tau)
      e.symm.toLinearEquiv
      (fun g x ↦ LinearMap.congr_fun
        (e.symm.toIntertwiningMap.isIntertwining' g) x)
      hupsilon
  · exact htau

end StableDescent

end Submission.Helpers
