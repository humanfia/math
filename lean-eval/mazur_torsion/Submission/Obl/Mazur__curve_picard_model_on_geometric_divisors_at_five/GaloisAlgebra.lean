import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace GaloisAlgebra
open TensorProduct
open scoped TensorProduct
noncomputable section
variable {R B C G : Type*} [CommRing R] [CommRing B] [CommRing C] [Group G]
    [Algebra R B] [Algebra R C] (σ : G →* (B →ₐ[R] B)) (τ : G →* (C →ₐ[R] C))
def fixed : Subalgebra R C where
  carrier := {x | ∀ g, τ g x = x}
  add_mem' ha hb g := by rw [map_add, ha, hb]
  mul_mem' ha hb g := by rw [map_mul, ha, hb]
  algebraMap_mem' r g := (τ g).commutes r
variable [Fintype G]
def orbitSum : C →ₗ[R] fixed τ where
  toFun x := ⟨∑ g, τ g x, fun g => by
    simp only [map_sum]
    exact (Equiv.sum_comp (Equiv.mulLeft g) (fun h => τ h x)).symm ▸ by simp [map_mul]⟩
  map_add' x y := Subtype.ext (by simp [Finset.sum_add_distrib])
  map_smul' r x := Subtype.ext (by simp [Finset.smul_sum])
variable [Algebra B C] [IsScalarTower R B C]
    (equivariant : ∀ g b, τ g (algebraMap B C b) = algebraMap B C (σ g b))
    {ι : Type*} [Fintype ι] (a b : ι → B)
    (delta : ∀ g, ∑ i, a i * σ g (b i) = (open Classical in if g = 1 then 1 else 0))
include equivariant delta in
omit [IsScalarTower R B C] in
theorem trace_span (x : C) :
    ∑ i, algebraMap B C (a i) * (orbitSum τ (algebraMap B C (b i) * x) : C) = x := by
  classical
  change ∑ i, algebraMap B C (a i) * ∑ g, τ g (algebraMap B C (b i) * x) = x
  simp only [Finset.mul_sum, map_mul, equivariant, ← mul_assoc]
  simp only [← map_mul (algebraMap B C)]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, delta]
  simp [apply_ite, ite_mul]
def map : B ⊗[R] fixed τ →ₐ[B] C :=
  Algebra.TensorProduct.lift (Algebra.ofId B C) (fixed τ).val (fun _ _ => Commute.all ..)
omit [Fintype G] in
theorem map_tmul (b : B) (x : fixed τ) : map τ (b ⊗ₜ[R] x) = algebraMap B C b * x.val :=
  Algebra.TensorProduct.lift_tmul ..
def inverse (x : C) : B ⊗[R] fixed τ := ∑ i, a i ⊗ₜ[R] orbitSum τ (algebraMap B C (b i) * x)
omit [IsScalarTower R B C] in
theorem inverse_add (x y : C) : inverse τ a b (x + y) = inverse τ a b x + inverse τ a b y := by
  simp [inverse, mul_add, tmul_add, Finset.sum_add_distrib]
variable (scalars : ∀ z : fixed σ, ∃ r : R, algebraMap R B r = z.val)
include scalars equivariant delta in
theorem inverse_tmul (v : B) (w : fixed τ) :
    inverse τ a b (algebraMap B C v * w.val) = v ⊗ₜ[R] w := by
  choose r hr using fun i => scalars (orbitSum σ (b i * v))
  have h (i) : orbitSum τ (algebraMap B C (b i) * (algebraMap B C v * w.val)) = r i • w := by
    apply Subtype.ext
    change ∑ g, τ g _ = r i • w.val
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R B C, hr]
    change _ = algebraMap B C (∑ g, σ g (b i * v)) * w.val
    have hw (g : G) : τ g w.val = w.val := w.property g
    simp only [map_sum, Finset.sum_mul, map_mul, equivariant, hw, mul_assoc]
  have coef : ∑ i, r i • a i = v := by
    have := trace_span σ σ (fun _ _ => rfl) a b delta v
    simpa only [Algebra.smul_def, hr, Algebra.algebraMap_self_apply, mul_comm] using this
  simp only [inverse, h, ← smul_tmul, ← sum_tmul, coef]
include scalars equivariant delta in
theorem bijective : Function.Bijective (map τ : B ⊗[R] fixed τ → C) := by
  have left : Function.LeftInverse (inverse τ a b) (map τ) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul v w => rw [map_tmul, inverse_tmul σ τ equivariant a b delta scalars]
    | add x y hx hy => rw [map_add, inverse_add, hx, hy]
  have right : Function.RightInverse (inverse τ a b) (map τ) := fun x => by
    simp only [inverse, map_sum, map_tmul]
    exact trace_span σ τ equivariant a b delta x
  exact ⟨left.injective,right.surjective⟩
end
end GaloisAlgebra
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
