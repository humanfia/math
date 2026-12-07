import Submission.E8UnitaryWeights
import Submission.HighestWeightData

namespace Submission.E8CasimirPairs

open LieAlgebra LieModule
open Submission.E8Complex Submission.E8HighestWeight Submission.E8Killing
open Submission.E8Freudenthal Submission.E8CasimirRoot
open Submission.E8FreudenthalScratch

noncomputable section

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

local instance e8IndexNeg : InvolutiveNeg E8RootSystem.Index :=
  E8Complex.e8Pairing.indexNeg

theorem latticeRoot_neg (a : E8RootSystem.Index) :
    E8RootSystem.latticeRoot (-a) = -E8RootSystem.latticeRoot a := by
  have hroot : E8Complex.root (-a) = -E8Complex.root a := by
    change E8Complex.e8Pairing.root
        (E8Complex.e8Pairing.reflectionPerm a a) =
      -E8Complex.e8Pairing.root a
    rw [E8Complex.e8Pairing.root_reflectionPerm,
      E8Complex.e8Pairing.reflection_apply_self]
  funext k
  have hk := congrFun hroot k
  change (E8RootSystem.latticeRoot (-a) k : ℂ) =
    -(E8RootSystem.latticeRoot a k : ℂ) at hk
  exact_mod_cast hk

theorem simpleCoeff_neg (a : E8RootSystem.Index) :
    E8RootSystem.simpleCoeff (-a) = -E8RootSystem.simpleCoeff a := by
  have hreconstruct (b : E8RootSystem.Index) :
      E8Complex.root b = ∑ i : Fin 8,
        (E8RootSystem.simpleCoeff b i : ℂ) •
          E8Complex.root (E8RootSystem.simple i) := by
    ext k
    change (E8RootSystem.latticeRoot b k : ℂ) =
      ∑ i : Fin 8, (E8RootSystem.simpleCoeff b i : ℂ) *
        (E8RootSystem.latticeRoot (E8RootSystem.simple i) k : ℂ)
    rw [E8RootSystem.simpleCoeff_reconstruct]
    push_cast
    rfl
  have hsum :
      (∑ i : Fin 8, (E8RootSystem.simpleCoeff (-a) i : ℂ) •
          E8Complex.root (E8RootSystem.simple i)) =
        ∑ i : Fin 8, (-(E8RootSystem.simpleCoeff a i : ℂ)) •
          E8Complex.root (E8RootSystem.simple i) := by
    calc
      (∑ i : Fin 8, (E8RootSystem.simpleCoeff (-a) i : ℂ) •
          E8Complex.root (E8RootSystem.simple i)) = E8Complex.root (-a) :=
        (hreconstruct (-a)).symm
      _ = -E8Complex.root a := by
        change E8Complex.e8Pairing.root
            (E8Complex.e8Pairing.reflectionPerm a a) =
          -E8Complex.e8Pairing.root a
        rw [E8Complex.e8Pairing.root_reflectionPerm,
          E8Complex.e8Pairing.reflection_apply_self]
      _ = ∑ i : Fin 8, (-(E8RootSystem.simpleCoeff a i : ℂ)) •
          E8Complex.root (E8RootSystem.simple i) := by
        rw [hreconstruct a]
        simp
  funext i
  have hi := E8Complex.simpleRoot_linearIndependent.eq_coords_of_eq hsum i
  exact_mod_cast hi

theorem rootCoroot_neg (a : E8RootSystem.Index) :
    rootCoroot (-a) = -rootCoroot a := by
  rw [rootCoroot_eq_sum_simple, rootCoroot_eq_sum_simple,
    simpleCoeff_neg]
  simp only [Pi.neg_apply, Int.cast_neg, neg_smul,
    Finset.sum_neg_distrib]

theorem exists_smul_chosenRootTriple_f_neg (a : E8RootSystem.Index) :
    ∃ c : ℂ, c • (chosenRootTriple (-a)).f = (chosenRootTriple a).e := by
  apply exists_smul_chosenRootTriple_f (-a)
  have hidx : -(-a) = a := neg_neg a
  simpa only [hidx] using (chosenRootTriple a).e_mem

theorem chosenRootTriple_neg_scalars (a : E8RootSystem.Index) :
    ∃ c : ℂ,
      c • (chosenRootTriple a).f = (chosenRootTriple (-a)).e ∧
      c • (chosenRootTriple (-a)).f = (chosenRootTriple a).e := by
  obtain ⟨c, hc⟩ := exists_smul_chosenRootTriple_f_neg a
  obtain ⟨d, hd⟩ := exists_smul_chosenRootTriple_f a
    (chosenRootTriple (-a)).e_mem
  have hcoroot : (chosenRootTriple (-a)).h = -(chosenRootTriple a).h := by
    rw [chosenRootTriple_h, chosenRootTriple_h]
    simpa using congrArg Subtype.val (rootCoroot_neg a)
  have hcd : c = d := by
    have hbracket : c • (chosenRootTriple (-a)).h =
        d • (-(chosenRootTriple a).h) := by
      calc
        c • (chosenRootTriple (-a)).h =
            ⁅(chosenRootTriple (-a)).e,
              c • (chosenRootTriple (-a)).f⁆ := by
                rw [lie_smul, (chosenRootTriple (-a)).triple.lie_e_f]
        _ = ⁅d • (chosenRootTriple a).f,
              (chosenRootTriple a).e⁆ := by rw [hc, hd]
        _ = d • (-(chosenRootTriple a).h) := by
          rw [smul_lie]
          congr 1
          calc
            ⁅(chosenRootTriple a).f, (chosenRootTriple a).e⁆ =
                -⁅(chosenRootTriple a).e, (chosenRootTriple a).f⁆ :=
              (lie_skew _ _).symm
            _ = -(chosenRootTriple a).h := by
              rw [(chosenRootTriple a).triple.lie_e_f]
    rw [hcoroot] at hbracket
    have hbracketNeg : -(c • (chosenRootTriple a).h) =
        -(d • (chosenRootTriple a).h) := by
      simpa only [smul_neg] using hbracket
    have hbracket' : c • (chosenRootTriple a).h =
        d • (chosenRootTriple a).h := by
      exact neg_injective hbracketNeg
    have hscalar : (c - d) • (chosenRootTriple a).h = 0 := by
      rw [sub_smul, hbracket', sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hscalar).resolve_right
      (chosenRootTriple a).triple.h_ne_zero)
  exact ⟨c, hcd ▸ hd, hc⟩

theorem chosenRootTriple_neg_double_lie
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule L M] [LieModule ℂ L M]
    (a : E8RootSystem.Index) (m : M) :
    ⁅(chosenRootTriple (-a)).e, ⁅(chosenRootTriple (-a)).f, m⁆⁆ =
      ⁅(chosenRootTriple a).f, ⁅(chosenRootTriple a).e, m⁆⁆ := by
  obtain ⟨c, he, hf⟩ := chosenRootTriple_neg_scalars a
  calc
    ⁅(chosenRootTriple (-a)).e, ⁅(chosenRootTriple (-a)).f, m⁆⁆ =
        ⁅c • (chosenRootTriple a).f,
          ⁅(chosenRootTriple (-a)).f, m⁆⁆ := by rw [he]
    _ = ⁅(chosenRootTriple a).f,
        ⁅c • (chosenRootTriple (-a)).f, m⁆⁆ := by
      simp only [smul_lie, lie_smul]
    _ = ⁅(chosenRootTriple a).f, ⁅(chosenRootTriple a).e, m⁆⁆ := by
      rw [hf]

theorem positive_or_negative_positive (a : E8RootSystem.Index) :
    a ∈ Submission.HighestWeightData.positiveRoots ∨
      -a ∈ Submission.HighestWeightData.positiveRoots := by
  rcases E8RootSystem.simpleCoeff_same_sign a with ha | ha
  · left
    simpa [Submission.HighestWeightData.positiveRoots] using ha
  · right
    simp only [Submission.HighestWeightData.positiveRoots,
      Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    rw [congrFun (simpleCoeff_neg a) i]
    simp only [Pi.neg_apply]
    exact neg_nonneg.mpr (ha i)

theorem positive_not_negative_positive (a : E8RootSystem.Index)
    (ha : a ∈ Submission.HighestWeightData.positiveRoots) :
    -a ∉ Submission.HighestWeightData.positiveRoots := by
  simp only [Submission.HighestWeightData.positiveRoots,
    Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  intro hneg
  have hc : ∀ i, E8RootSystem.simpleCoeff a i = 0 := by
    intro i
    have hp := ha i
    have hn := hneg i
    rw [congrFun (simpleCoeff_neg a) i] at hn
    simp only [Pi.neg_apply] at hn
    omega
  have hlattice : E8RootSystem.latticeRoot a = 0 := by
    funext k
    rw [E8RootSystem.simpleCoeff_reconstruct]
    simp [hc]
  apply E8Complex.e8Pairing.ne_zero a
  change E8Complex.root a = 0
  ext k
  change (E8RootSystem.latticeRoot a k : ℂ) = 0
  rw [show E8RootSystem.latticeRoot a k = 0 by
    exact congrFun hlattice k]
  simp

theorem negativeRoots_disjoint :
    Disjoint Submission.HighestWeightData.positiveRoots
      (Submission.HighestWeightData.positiveRoots.image fun a ↦ -a) := by
  rw [Finset.disjoint_left]
  intro a ha hneg
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hneg
  exact positive_not_negative_positive b hb ha

theorem positive_union_negative :
    Submission.HighestWeightData.positiveRoots ∪
        (Submission.HighestWeightData.positiveRoots.image fun a ↦ -a) =
      Finset.univ := by
  ext a
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
  rcases positive_or_negative_positive a with ha | ha
  · exact Or.inl ha
  · exact Or.inr ⟨-a, ha, neg_neg a⟩

theorem sum_roots_eq_sum_positive_pairs
    {A : Type*} [AddCommMonoid A] (F : E8RootSystem.Index → A) :
    ∑ a : E8RootSystem.Index, F a =
      ∑ a ∈ Submission.HighestWeightData.positiveRoots, (F a + F (-a)) := by
  rw [← positive_union_negative]
  rw [Finset.sum_union negativeRoots_disjoint]
  rw [Finset.sum_image]
  · rw [Finset.sum_add_distrib]
  · intro a _ b _ hab
    exact neg_injective hab

end

end Submission.E8CasimirPairs
