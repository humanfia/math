-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, GaugeInertia.lean.
-- Adapted from this LOT tree, o060/x0156 at f9926de, GaugeInertia.lean.
-- Adapted from this LOT tree, o058/x0147 at 45f5aa8, GaugeInertia.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.GaugeSpectrum
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-! Inertia of the doubled gauge block in a finite stationary Hessian. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.GaugeInertia

open Module LinearMap
open scoped RealInnerProductSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def normForm : QuadraticForm ℝ W := LinearMap.BilinMap.toQuadraticMap (innerₛₗ ℝ)

def diagonal (Q : QuadraticForm ℝ X) : QuadraticForm ℝ (X × W × W) :=
  Q.prod ((normForm W).prod (-(normForm W)))

theorem diagonal_apply (Q : QuadraticForm ℝ X) (x : X × W × W) :
    diagonal W Q x = Q x.1 + (‖x.2.1‖ ^ 2 - ‖x.2.2‖ ^ 2) := by
  change Q x.1 + (⟪x.2.1,x.2.1⟫ + -⟪x.2.2,x.2.2⟫) = _
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,sub_eq_add_neg]

/-- Adding a positive and a negative copy of a Euclidean space increases
the negative index by precisely its dimension, even for a singular form. -/
theorem diagonal_index [FiniteDimensional ℝ X] [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ X) :
    sigNeg (diagonal W Q) = sigNeg Q + finrank ℝ W := by
  let D := diagonal W Q
  apply le_antisymm
  · obtain ⟨H,rankH,negH⟩ := exists_finrank_eq_sigNeg_and_negDef D
    let last := (LinearMap.snd ℝ W W).comp ((LinearMap.snd ℝ X (W × W)).comp H.subtype)
    let first := (LinearMap.fst ℝ X (W × W)).comp (H.subtype.comp last.ker.subtype)
    have negK (x : last.ker) (hx : x ≠ 0) : Q (first x) < 0 := by
      have neg := negH x.val (by simpa using hx)
      change 0 < - D x.val.val at neg
      rw [diagonal_apply] at neg
      have h₀ : x.val.val.2.2 = 0 := x.property
      rw [h₀,norm_zero] at neg
      change Q x.val.val.1 < 0
      nlinarith only [neg,sq_nonneg ‖x.val.val.2.1‖]
    have kernel (x : last.ker) (hx : first x = 0) : x = 0 := by
      by_contra ne
      have neg := negK x ne
      rw [hx,map_zero] at neg
      exact lt_irrefl _ neg
    have inj : Function.Injective first := fun x y eqn =>
      sub_eq_zero.mp (kernel (x-y) ((first.map_sub x y).trans (sub_eq_zero.mpr eqn)))
    have defK : ((-Q).restrict first.range).PosDef := by
      intro z hz
      obtain ⟨x,hx⟩ := z.property
      have hne : x ≠ 0 := fun e => hz (Subtype.ext (by rw [← hx,e, map_zero]; rfl))
      change 0 < -Q z.val
      rw [← hx]
      exact neg_pos.mpr (negK x hne)
    have small := le_sigNeg_of_negDef Q defK
    rw [LinearMap.finrank_range_of_inj inj] at small
    have bound := last.range.finrank_le
    have rr := last.finrank_range_add_finrank_ker
    change sigNeg D ≤ _
    omega
  · obtain ⟨K,rankK,negK⟩ := exists_finrank_eq_sigNeg_and_negDef Q
    let F : K × W →ₗ[ℝ] X × W × W :=
      (K.subtype.comp (LinearMap.fst ℝ K W)).prod ((0 : K × W →ₗ[ℝ] W).prod (LinearMap.snd ℝ K W))
    have inj : Function.Injective F := by
      rintro ⟨x,y⟩ ⟨x',y'⟩ eqn
      exact Prod.ext (Subtype.ext (congrArg Prod.fst eqn)) (congrArg (fun p => p.2.2) eqn)
    have defF : ((-D).restrict F.range).PosDef := by
      intro z hz
      obtain ⟨⟨x,y⟩,eqn⟩ := z.property
      change 0 < - D z.val
      rw [← eqn,diagonal_apply]
      change 0 < -(Q x.val + (‖(0:W)‖^2 - ‖y‖^2))
      rw [norm_zero]
      by_cases hx : x = 0
      · subst x
        have hy : y ≠ 0 := fun e => hz (Subtype.ext (by rw [← eqn,e]; exact F.map_zero))
        change 0 < -(Q 0 + (0^2 - ‖y‖^2))
        rw [map_zero]
        nlinarith only [sq_pos_of_pos (norm_pos_iff.mpr hy)]
      · have hn := negK x hx
        change 0 < -Q x.val at hn
        nlinarith only [hn,sq_nonneg ‖y‖]
    have bound := le_sigNeg_of_negDef D defF
    rwa [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,rankK] at bound


variable {W} {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

/-- Complete the square in two copies of the scalar gauge space, allowing a
mixed term from the spatial tests. -/
def coordinates (P : X →ₗ[ℝ] W) (e : Z ≃ₗ[ℝ] W) : (X × Z × Z) ≃ₗ[ℝ] (X × W × W) where
  toFun a := (a.1,P a.1 + e a.2.1 + (1/2:ℝ) • e a.2.2,P a.1 + e a.2.1 - (1/2:ℝ) • e a.2.2)
  invFun a := (a.1,e.symm ((1/2:ℝ) • (a.2.1+a.2.2) - P a.1), e.symm (a.2.1-a.2.2))
  left_inv := by
    rintro ⟨x,z,t⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · apply e.injective
      dsimp only [Prod.fst,Prod.snd]
      rw [e.apply_symm_apply]
      module
    · apply e.injective
      dsimp only [Prod.fst,Prod.snd]
      rw [e.apply_symm_apply]
      module
  right_inv := by
    rintro ⟨x,p,m⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only [Prod.fst,Prod.snd] <;>
      rw [e.apply_symm_apply,e.apply_symm_apply] <;> module
  map_add' := by
    rintro ⟨x,z,t⟩ ⟨y,b,c⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change P (x+y) + e (z+b) + (1/2:ℝ) • e (t+c) =
        (P x + e z + (1/2:ℝ) • e t) + (P y + e b + (1/2:ℝ) • e c)
      simp only [map_add,smul_add]
      abel
    · change P (x+y) + e (z+b) - (1/2:ℝ) • e (t+c) =
        (P x + e z - (1/2:ℝ) • e t) + (P y + e b - (1/2:ℝ) • e c)
      simp only [map_add,smul_add]
      abel
  map_smul' := by
    rintro k ⟨x,z,t⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_add,smul_sub] <;>
      rw [smul_comm (1/2:ℝ) k]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def energy (A : V →ₗ[ℝ] V) : QuadraticForm ℝ V :=
  LinearMap.BilinMap.toQuadraticMap ((innerₛₗ ℝ).comp A)

/-- Embed the Coulomb tests and both copies of the scalar tests in the full
extended domain using the actual Hessian for the infinitesimal gauge action. -/
def adaptedLift (A : V →ₗ[ℝ] V) (C Z : Submodule ℝ V) : C × Z × Z →ₗ[ℝ] V :=
  C.subtype.comp (LinearMap.fst ℝ C (Z × Z)) +
  (A.comp Z.subtype).comp ((LinearMap.fst ℝ Z Z).comp (LinearMap.snd ℝ C (Z × Z))) +
  Z.subtype.comp ((LinearMap.snd ℝ Z Z).comp (LinearMap.snd ℝ C (Z × Z)))

theorem adapted_energy (A S : V →ₗ[ℝ] V) (ha : A.IsSymmetric) (hs : S.IsSymmetric)
    (orth : ∀ x, S (A (S x)) = 0) (sq : ∀ x, A (A (S x)) = S (A (A (S x))))
    {c f z : V} (hc : S c = 0) (hf : S f = f) (hz : S z = z) :
    ⟪A (c + A f + z),c + A f + z⟫ = ⟪A c,c⟫ + 2 * ⟪c + A f,A z⟫ := by
  have sf : S (A f) = 0 := by simpa only [hf] using orth f
  have sz : S (A z) = 0 := by simpa only [hz] using orth z
  have ff : A (A f) = S (A (A f)) := by simpa only [hf] using sq f
  have perp (x : V) (hx : S x = 0) : ⟪A (A f),x⟫ = 0 := by
    calc
      _ = ⟪S (A (A f)),x⟫ := congrArg (fun t => ⟪t,x⟫) ff
      _ = 0 := by rw [hs,hx,inner_zero_right]
  have cf : ⟪A c,A f⟫ = 0 := (ha c (A f)).trans ((real_inner_comm _ _).trans (perp c hc))
  have zz : ⟪A z,z⟫ = 0 := by
    calc
      _ = ⟪A z,S z⟫ := congrArg (fun t => ⟪A z,t⟫) hz.symm
      _ = 0 := by rw [← hs,sz,inner_zero_left]
  simp only [map_add,inner_add_left,inner_add_right,cf,perp c hc,perp (A f) sf,zz,
    ha c z,ha (A f) z,real_inner_comm (A z) c,real_inner_comm (A z) (A f)]
  ring


theorem norm_difference (x y : W) :
    ‖x + (1/2:ℝ) • y‖^2 - ‖x - (1/2:ℝ) • y‖^2 = 2 * ⟪x,y⟫ := by
  rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_right]
  ring

/-- An extra quadratic perturbation of the constrained Hessian leaves the
doubled scalar block and its contribution to the signature unchanged. -/
theorem adapted_index_with_form (A S : V →ₗ[ℝ] V) (ha : A.IsSymmetric) (hs : S.IsSymmetric)
    (orth : ∀ x, S (A (S x)) = 0) (sq : ∀ x, A (A (S x)) = S (A (A (S x))))
    (C Z : Submodule ℝ V) [FiniteDimensional ℝ C] [FiniteDimensional ℝ Z]
    (spatial : ∀ c : C, S c = 0) (scalar : ∀ z : Z, S z = z)
    (injective : Function.Injective (A.comp Z.subtype)) :
    ∀ J : QuadraticForm ℝ C,
      sigNeg (((energy A).comp (adaptedLift A C Z)) + J.comp (LinearMap.fst ℝ C (Z × Z))) =
        sigNeg (((energy A).restrict C) + J) + finrank ℝ Z := by
  intro J
  let G := A.comp Z.subtype
  let U := G.range
  let e : Z ≃ₗ[ℝ] U := LinearEquiv.ofInjective G injective
  let P := U.orthogonalProjectionOnto.toLinearMap.comp C.subtype
  let Q := (energy A).restrict C + J
  let R := (energy A).comp (adaptedLift A C Z) + J.comp (LinearMap.fst ℝ C (Z × Z))
  have he : R.Equivalent (diagonal U Q) := by
    refine ⟨{ toLinearEquiv := coordinates P e, map_app' := ?_ }⟩
    rintro ⟨x,f,z⟩
    rw [diagonal_apply]
    change Q x + (‖(P x + e f) + (1/2:ℝ) • e z‖^2 - ‖(P x + e f) - (1/2:ℝ) • e z‖^2) =
      ⟪A ((x:V) + A f + z),(x:V) + A f + z⟫ + J x
    rw [adapted_energy A S ha hs orth sq (spatial x) (scalar f) (scalar z),
      norm_difference,inner_add_left,inner_add_left]
    have proj : ⟪P x,e z⟫ = ⟪(x:V),A z⟫ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (e z) (x:V)
    have gg : ⟪e f,e z⟫ = ⟪A f,A z⟫ := rfl
    rw [proj,gg]
    change (⟪A x,(x:V)⟫ + J x) + _ = _
    ring
  exact he.sigNeg_eq.trans ((diagonal_index U Q).trans (congrArg (sigNeg Q + ·) e.finrank_eq.symm))

/-- In a finite adapted space the stationary full Hessian has one additional
negative direction per independent gauge generator. -/
theorem adapted_index (A S : V →ₗ[ℝ] V) (ha : A.IsSymmetric) (hs : S.IsSymmetric)
    (orth : ∀ x, S (A (S x)) = 0) (sq : ∀ x, A (A (S x)) = S (A (A (S x))))
    (C Z : Submodule ℝ V) [FiniteDimensional ℝ C] [FiniteDimensional ℝ Z]
    (spatial : ∀ c : C, S c = 0) (scalar : ∀ z : Z, S z = z)
    (injective : Function.Injective (A.comp Z.subtype)) :
    sigNeg ((energy A).comp (adaptedLift A C Z)) = sigNeg ((energy A).restrict C) + finrank ℝ Z := by
  have zero : (0 : QuadraticForm ℝ C).comp (LinearMap.fst ℝ C (Z × Z)) = 0 := by ext1 v; rfl
  simpa only [zero,add_zero] using
    adapted_index_with_form A S ha hs orth sq C Z spatial scalar injective 0

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.GaugeInertia
