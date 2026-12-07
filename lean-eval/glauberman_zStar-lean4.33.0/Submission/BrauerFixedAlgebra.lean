import Submission.BrauerBlockIdempotent
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

namespace Submission

noncomputable section

noncomputable def groupAlgebraConjugation
    {G : Type*} [Group G] (q : G) :
    MonoidAlgebra BrauerField G ≃ₐ[BrauerField]
      MonoidAlgebra BrauerField G :=
  MonoidAlgebra.domCongr BrauerField BrauerField (MulAut.conj q)

theorem groupAlgebraConjugation_apply
    {G : Type*} [Group G] (q : G)
    (x : MonoidAlgebra BrauerField G) :
    groupAlgebraConjugation q x =
      MonoidAlgebra.single q 1 * x * MonoidAlgebra.single q⁻¹ 1 := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp [groupAlgebraConjugation, MulAut.conj_apply]
  | add x y hx hy => simp [hx, hy, mul_add, add_mul]
  | smul r x hx =>
      simp [hx, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

noncomputable def brauerFixedSubalgebra
    {G : Type*} [Group G] (Q : Subgroup G) :
    Subalgebra BrauerField (MonoidAlgebra BrauerField G) :=
  ⨅ q : Q, AlgHom.equalizer
    (groupAlgebraConjugation (q : G)).toAlgHom
    (AlgHom.id BrauerField (MonoidAlgebra BrauerField G))

theorem mem_brauerFixedSubalgebra
    {G : Type*} [Group G] (Q : Subgroup G)
    (x : MonoidAlgebra BrauerField G) :
    x ∈ brauerFixedSubalgebra Q ↔
      ∀ q : Q, groupAlgebraConjugation (q : G) x = x := by
  simp [brauerFixedSubalgebra]

theorem brauerFixedSubalgebra_coeff_conj
    {G : Type*} [Group G] (Q : Subgroup G)
    (x : brauerFixedSubalgebra Q) (q : Q) (g : G) :
    x.1.coeff ((q : G) * g * (q : G)⁻¹) = x.1.coeff g := by
  have hfixed := (mem_brauerFixedSubalgebra Q x.1).mp x.2 q
  have hcoeff := congrArg
    (fun y : MonoidAlgebra BrauerField G =>
      y.coeff ((q : G) * g * (q : G)⁻¹)) hfixed
  have hcoeff' : x.1.coeff
      ((q : G)⁻¹ * ((q : G) * g * (q : G)⁻¹) * (q : G)) =
      x.1.coeff ((q : G) * g * (q : G)⁻¹) := by
    simpa [groupAlgebraConjugation, MulAut.conj_apply] using hcoeff
  rw [show (q : G)⁻¹ * ((q : G) * g * (q : G)⁻¹) * (q : G) = g by
    group] at hcoeff'
  exact hcoeff'.symm

noncomputable def blockIdempotentFixed
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (B : BrauerBlock G) : brauerFixedSubalgebra Q :=
  ⟨blockIdempotent B, by
    rw [mem_brauerFixedSubalgebra]
    intro q
    rw [groupAlgebraConjugation_apply]
    calc
      MonoidAlgebra.single (q : G) 1 * blockIdempotent B *
          MonoidAlgebra.single (q : G)⁻¹ 1 =
        blockIdempotent B * MonoidAlgebra.single (q : G) 1 *
          MonoidAlgebra.single (q : G)⁻¹ 1 := by
            rw [blockIdempotent_mem_center]
      _ = blockIdempotent B := by
        rw [mul_assoc, MonoidAlgebra.single_mul_single]
        rw [mul_inv_cancel, one_mul, ← MonoidAlgebra.one_def, mul_one]⟩

noncomputable def brauerProjection
    {G : Type*} [Group G] (Q : Subgroup G) :
    brauerFixedSubalgebra Q →ₗ[BrauerField]
      MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) where
  toFun x := MonoidAlgebra.comapDomain
    (fun c : Subgroup.centralizer (Q : Set G) => (c : G))
    Subtype.val_injective x.1
  map_add' x y := by
    ext c
    simp
  map_smul' r x := by
    ext c
    simp

@[simp]
theorem brauerProjection_coeff
    {G : Type*} [Group G] (Q : Subgroup G)
    (x : brauerFixedSubalgebra Q)
    (c : Subgroup.centralizer (Q : Set G)) :
    (brauerProjection Q x).coeff c = x.1.coeff (c : G) := by
  simp [brauerProjection]

end

end Submission
