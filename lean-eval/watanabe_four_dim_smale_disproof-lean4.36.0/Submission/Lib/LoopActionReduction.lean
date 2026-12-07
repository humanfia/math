-- Adapted from: here:o014
import Mathlib
import Submission.Lib.LoopClutching

/-! # The kernel and cokernel of the signed overlap map -/

namespace Submission.Lib.LoopActionReduction

variable {D A : Type*} [AddCommGroup D] [AddCommGroup A]

/-- A class killed by the two components is precisely a class in the projection
kernel killed by the action. -/
def signedPairKerEquiv (p t : D →+ A) :
    (p.prod (-t)).ker ≃+ (t.comp p.ker.subtype).ker where
  toFun x := ⟨⟨x.1, congrArg Prod.fst x.2⟩, neg_eq_zero.mp (congrArg Prod.snd x.2)⟩
  invFun x := ⟨x.1.1, Prod.ext x.1.2 (neg_eq_zero.mpr x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Splitting the projection identifies the cokernel with the quotient by
the action on the projection kernel. -/
noncomputable def signedPairCokerEquiv (p t : D →+ A) (s : A →+ D)
    (hp : ∀ a, p (s a) = a) :
    ((A × A) ⧸ (p.prod (-t)).range) ≃+ (A ⧸ (t.comp p.ker.subtype).range) := by
  let r := t.comp p.ker.subtype
  let q := (QuotientAddGroup.mk' r.range).comp
    ((t.comp s).comp (AddMonoidHom.fst A A) + AddMonoidHom.snd A A)
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨a, rfl⟩ := (QuotientAddGroup.mk'_surjective r.range) z
    use (0,a)
    change (QuotientAddGroup.mk' r.range) (t (s 0)+a) = _
    rw [map_zero, map_zero, zero_add]
  have hker : (p.prod (-t)).range = q.ker := by
    ext ⟨a,b⟩
    change (∃ d : D, (p d, -(t d)) = (a,b)) ↔ ((t (s a)+b : A) : A ⧸ r.range) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      refine ⟨⟨s (p d) - d, ?_⟩, ?_⟩
      · change p (s (p d) - d) = 0
        rw [map_sub, hp, sub_self]
      · change t (s (p d) - d) = t (s (p d)) + -(t d)
        rw [map_sub, sub_eq_add_neg]
    · rintro ⟨k, hk⟩
      change t k.1 = t (s a)+b at hk
      refine ⟨s a - k.1, Prod.ext ?_ ?_⟩
      · change p (s a - k.1) = a
        rw [map_sub, hp, show p k.1 = 0 from k.2, sub_zero]
      · change -(t (s a - k.1)) = b
        rw [map_sub, hk]
        abel
  rw [hker]
  exact QuotientAddGroup.quotientKerEquivOfSurjective q hq

/-- A nonzero map between infinite cyclic additive groups is injective with
finite cokernel. -/
theorem finite_kernel_cokernel_cyclic (eD : D ≃+ ℤ) (eA : A ≃+ ℤ) (f : D →+ A) (hf : f ≠ 0) :
    Subsingleton f.ker ∧ Finite (A ⧸ f.range) := by
  let d := eD.symm 1
  have generated (x : D) : x = (eD x) • d := by
    apply eD.injective
    simp [d]
  let m := eA (f d)
  have image (x : D) : eA (f x) = eD x * m := by
    conv_lhs => rw [generated x]
    simp [map_zsmul, m]
  have hm : m ≠ 0 := by
    intro hz
    apply hf
    ext x
    apply eA.injective
    simp [image, hz]
  have hi : Function.Injective f := by
    intro x y h
    exact eD.injective (mul_right_cancel₀ hm ((image x).symm.trans ((congrArg eA h).trans (image y))))
  let q := (QuotientAddGroup.mk' f.range).comp eA.symm.toAddMonoidHom
  have hq := (QuotientAddGroup.mk'_surjective f.range).comp eA.symm.surjective
  have hz : AddSubgroup.zmultiples m ≤ q.ker := by
    rw [AddSubgroup.zmultiples_le]
    change ((eA.symm (eA (f d)) : A) : A ⧸ f.range) = 0
    rw [eA.symm_apply_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨d,rfl⟩
  let l := QuotientAddGroup.lift _ q hz
  let : NeZero m.natAbs := ⟨Int.natAbs_ne_zero.mpr hm⟩
  have := Finite.of_equiv _ (Int.quotientZMultiplesEquivZMod m).symm.toEquiv
  refine ⟨⟨fun x y ↦ Subtype.ext (hi (x.2.trans y.2.symm))⟩, Finite.of_surjective l ?_⟩
  intro b
  obtain ⟨a, ha⟩ := hq b
  exact ⟨QuotientAddGroup.mk a, ha⟩

open Submission.Lib.LoopClutching
open CategoryTheory

/-- A continuous map induces an additive map on integral singular homology. -/
noncomputable def inducedAdd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (j : ℕ) : H X j →+ H Y j :=
  (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) j).hom.toAddMonoidHom

/-- The action on the summand killed by projection. -/
noncomputable def reducedAction {T B : Type} [TopologicalSpace T] [TopologicalSpace B]
    {y : B} (τ : C(T, Path y y)) (j : ℕ) :
    (inducedAdd (ContinuousMap.snd : C(T × Path y y, Path y y)) j).ker →+ H (Path y y) j :=
  (inducedAdd (action τ) j).comp (inducedAdd ContinuousMap.snd j).ker.subtype

/-- Only the action on the kernel of projection contributes to the kernel
and cokernel of the signed Mayer–Vietoris overlap. -/
theorem overlap_reduced {T B : Type} [TopologicalSpace T] [TopologicalSpace B] {y : B}
    (a : T) (τ : C(T, Path y y)) (j : ℕ) :
    Nonempty ((overlap τ j).ker ≃+ (reducedAction τ j).ker) ∧
      Nonempty (((H (Path y y) j × H (Path y y) j) ⧸ (overlap τ j).range) ≃+
        H (Path y y) j ⧸ (reducedAction τ j).range) := by
  let i : C(Path y y, T × Path y y) := ⟨fun γ ↦ (a,γ), continuous_const.prodMk continuous_id⟩
  let p := (ContinuousMap.snd : C(T × Path y y, Path y y))
  let F := (AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) j).obj (ModuleCat.of ℤ ℤ)
  have compId : TopCat.ofHom i ≫ TopCat.ofHom p = 𝟙 _ := rfl
  have h := F.map_comp (TopCat.ofHom i) (TopCat.ofHom p)
  rw [compId, F.map_id] at h
  exact ⟨⟨signedPairKerEquiv _ _⟩, ⟨signedPairCokerEquiv _ _ (inducedAdd i j) fun x ↦
    (congrArg (fun f ↦ f.hom x) h).symm⟩⟩

end Submission.Lib.LoopActionReduction
