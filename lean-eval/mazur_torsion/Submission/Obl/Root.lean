import ChallengeDeps
import Submission.Lib.RationalTorsionShape
import Submission.Obl.Mazur__prime_point_order_le_thirteen
import Submission.Obl.Mazur__exclude_genus_one_orders
import Submission.Obl.Mazur__exclude_genus_two_orders
import Submission.Obl.Mazur__exclude_odd_composite_orders
import Submission.Obl.Mazur__no_stable_cyclic_subgroup
import Submission.Obl.Mazur__exclude_mixed_two_orders
open LeanEval.NumberTheory.MazurTorsion
open scoped WeierstrassCurve
namespace Submission
namespace Obl.Root
private def allowedOrders : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12}
private def genusOneLevels : Finset ℕ := {11, 14, 15}
private def genusTwoLevels : Finset ℕ := {13, 16, 18}
private def oddCompositeLevels : Finset ℕ := {21, 25, 27}
private def isogenyLevels : Finset ℕ := {20, 24, 35, 49}
private def forbiddenLevels : Finset ℕ :=
  genusOneLevels ∪ (genusTwoLevels ∪ (oddCompositeLevels ∪ isogenyLevels))
/-- Multiplication by another small prime either stays in the list or introduces
one of the forbidden levels as a divisor. -/
private lemma prime_step :
    ∀ p ∈ Finset.Icc 2 13, Nat.Prime p → ∀ k ∈ allowedOrders,
      p * k ∈ allowedOrders ∨ ∃ d ∈ forbiddenLevels, d ∣ p * k := by
  decide
private lemma order_mem_of_divisors {n : ℕ} (hn : 0 < n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 13)
    (hexcl : ∀ d ∈ forbiddenLevels, ¬ d ∣ n) : n ∈ allowedOrders := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hone : n = 1
    · subst n
      decide
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd hone
    have hk : 0 < k := Nat.pos_of_mul_pos_left hn
    have hlt : k < p * k := by nlinarith [hp.two_le]
    have hkd : k ∣ p * k := dvd_mul_left k p
    have hmem := ih k hlt hk
      (fun q hq hd ↦ hprime q hq (hd.trans hkd))
      (fun d hd hdvd ↦ hexcl d hd (hdvd.trans hkd))
    have hple := hprime p hp (dvd_mul_right p k)
    rcases prime_step p (Finset.mem_Icc.mpr ⟨hp.two_le, hple⟩) hp k hmem with good | ⟨d, hd, hdvd⟩
    · exact good
    · exact (hexcl d hd hdvd).elim
/-- A rational point gives a Galois-stable cyclic subgroup after base change. -/
private lemma order_notin_isogeny_levels (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∀ P : E.toAffine.Point, addOrderOf P ∉ isogenyLevels := by
  let _ : DecidableEq (AlgebraicClosure ℚ) := Classical.decEq _
  intro P
  let ι := WeierstrassCurve.Affine.Point.baseChange (W' := E) ℚ (AlgebraicClosure ℚ)
  have hord : addOrderOf (ι P) = addOrderOf P :=
    addOrderOf_injective ι (WeierstrassCurve.Affine.Point.map_injective _) P
  intro h
  apply Mazur.no_stable_cyclic_subgroup E (ι P) (hord.symm ▸ h)
  intro σ
  rw [WeierstrassCurve.Affine.Point.map_baseChange (W' := E) σ.toAlgHom P]
  exact AddSubgroup.mem_zmultiples _
private lemma order_mem_of_embedding (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {n : ℕ} (hn : 0 < n) (f : ZMod n →+ E.toAffine.Point) (hf : Function.Injective f) :
    n ∈ allowedOrders := by
  have hord := (addOrderOf_injective f hf 1).trans (ZMod.addOrderOf_one n)
  have realizes (d : ℕ) (hd : d ∣ n) : ∃ P : E.toAffine.Point, addOrderOf P = d := by
    refine ⟨(addOrderOf (f 1) / d) • f 1, addOrderOf_nsmul_addOrderOf_sub ?_ ?_⟩
    · exact hord.trans_ne hn.ne'
    · rwa [hord]
  apply order_mem_of_divisors hn
  · intro p hp hd
    obtain ⟨P, hP⟩ := realizes p hd
    exact hP ▸ Mazur.prime_point_order_le_thirteen E P (hP.symm ▸ hp)
  · intro d hd hdvd
    obtain ⟨P, hP⟩ := realizes d hdvd
    simp only [forbiddenLevels, Finset.mem_union] at hd
    rcases hd with h | h | h | h
    · exact Mazur.exclude_genus_one_orders E P (hP.symm ▸ h)
    · exact Mazur.exclude_genus_two_orders E P (hP.symm ▸ h)
    · exact Mazur.exclude_odd_composite_orders E P (hP.symm ▸ h)
    · exact order_notin_isogeny_levels E P (hP.symm ▸ h)
private lemma allowed_product_orders :
    ∀ n ∈ allowedOrders, 2 ∣ n → n ∉ ({10, 12} : Finset ℕ) →
      n ∈ ({2, 4, 6, 8} : Finset ℕ) := by
  decide
end Obl.Root
open Obl.Root in
theorem mazur_torsion (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    IsInMazurClass ↥(AddCommGroup.torsion (WeierstrassCurve.Affine.Point E)) := by
  let T := AddCommGroup.torsion E.toAffine.Point
  rcases Lib.RationalTorsionShape.rational_torsion_shape E with
    ⟨n, hpos, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩
  · let f := T.subtype.comp e.symm.toAddMonoidHom
    have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
    exact Or.inl ⟨n, order_mem_of_embedding E hpos f hf, ⟨e⟩⟩
  · let n := 2 * m
    have hpos : 0 < n := Nat.mul_pos (by decide) hm
    have heven : 2 ∣ n := dvd_mul_right 2 m
    let f : (ZMod 2 × ZMod n) →+ E.toAffine.Point := T.subtype.comp e.symm.toAddMonoidHom
    have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
    let j := AddMonoidHom.inr (ZMod 2) (ZMod n)
    have hj : Function.Injective j := fun a b hab ↦ congrArg Prod.snd hab
    have hn := order_mem_of_embedding E hpos (f.comp j) (hf.comp hj)
    have hmixed := Mazur.exclude_mixed_two_orders E n f hf
    exact Or.inr ⟨n, allowed_product_orders n hn heven hmixed, ⟨e⟩⟩
end Submission
