/-
Adapted from the shared own-tree o133 code of session x0479,
commit 4014d195575e5777d1f1b9a3c1ed65bf0bb451a1, file Submission/Lib/HS304BarCycles.lean.
The author's original attribution comments are retained below.
The separate coefficient-row import is omitted; the signed-cycle proofs use only Mathlib.
-/
/-
Adapted from: here:o133
Developed on the o133 desk by session x0479.
-/
import Mathlib

/-!
# Antisymmetrized rational group bar cycles

Signed sums of permutations of commuting group elements are bar cycles.
Their wedge evaluation is the factorial times the associated exterior product.
The last lemma gives surjectivity for a homology map with this cycle evaluation.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory
open scoped BigOperators
namespace Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar.Cycles

noncomputable def signedPermSum {I V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup W] (F : (I → V) → W) (v : I → V) : W :=
  ∑ σ : Equiv.Perm I, Equiv.Perm.sign σ • F (v ∘ σ)

lemma signedPermSum_comp {I V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup W] (F : (I → V) → W) (v : I → V) (τ : Equiv.Perm I) :
    signedPermSum (fun x => F (x ∘ τ)) v = Equiv.Perm.sign τ • signedPermSum F v := by
  classical
  unfold signedPermSum
  have h : (∑ σ : Equiv.Perm I, Equiv.Perm.sign (σ * τ) • F (v ∘ (σ * τ))) =
      ∑ σ : Equiv.Perm I, Equiv.Perm.sign σ • F (v ∘ σ) :=
    Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
  have hsign (σ : Equiv.Perm I) :
      Equiv.Perm.sign τ * Equiv.Perm.sign (σ * τ) = Equiv.Perm.sign σ := by
    rw [Equiv.Perm.sign_mul, mul_left_comm]
    simp
  rw [← h, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [smul_smul, hsign]
  rfl

lemma signedPermSum_swap_invariant {I V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module ℚ W] (F : (I → V) → W) (v : I → V)
    (i j : I) (hij : i ≠ j) (hF : ∀ x, F (x ∘ Equiv.swap i j) = F x) :
    signedPermSum F v = 0 := by
  have h := signedPermSum_comp F v (Equiv.swap i j)
  simp only [hF, Equiv.Perm.sign_swap hij, Units.neg_smul, one_smul] at h
  have h2 : (2 : ℚ) • signedPermSum F v = 0 := by
    rw [two_smul]
    exact (congrArg (fun x => x + signedPermSum F v) h).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma contractNth_swap {V : Type*} {n : ℕ}
    (op : V → V → V) (hcomm : ∀ a b, op a b = op b a)
    (j : Fin n) (v : Fin (n + 1) → V) :
    Fin.contractNth j.castSucc op (v ∘ Equiv.swap j.castSucc j.succ) =
      Fin.contractNth j.castSucc op v := by
  ext k
  rcases lt_trichotomy (k : ℕ) (j : ℕ) with h | h | h
  · simp only [Fin.contractNth_apply_of_lt j.castSucc _ _ k h, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by intro heq; have hh := congrArg Fin.val heq; simp only [Fin.val_castSucc] at hh; omega)
      (by intro heq; have hh := congrArg Fin.val heq; simp only [Fin.val_castSucc, Fin.val_succ] at hh; omega)]
  · have hkj : k = j := Fin.ext h
    subst k
    simp only [Fin.contractNth_apply_of_eq j.castSucc _ _ j rfl, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hcomm _ _
  · simp only [Fin.contractNth_apply_of_gt j.castSucc _ _ k h, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by intro heq; have hh := congrArg Fin.val heq; simp only [Fin.val_castSucc, Fin.val_succ] at hh; omega)
      (by intro heq; have hh := congrArg Fin.val heq; simp only [Fin.val_succ] at hh; omega)]

lemma contractNth_last {V : Type*} {n : ℕ} (op : V → V → V)
    (v : Fin (n + 1) → V) : Fin.contractNth (Fin.last n) op v = Fin.init v := by
  ext k
  exact Fin.contractNth_apply_of_lt _ _ _ _ k.isLt

lemma init_comp_finRotate {V : Type*} {n : ℕ} (v : Fin (n + 1) → V) :
    Fin.init (v ∘ finRotate (n + 1)) = Fin.tail v := by
  ext k
  change v (finRotate (n + 1) k.castSucc) = v k.succ
  congr 1
  exact finRotate_of_lt k.isLt

lemma signedPermSum_map {I V W W' : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup W] [AddCommGroup W'] (F : (I → V) → W) (v : I → V)
    (f : W →+ W') :
    f (signedPermSum F v) = signedPermSum (fun x => f (F x)) v := by
  classical
  simp [signedPermSum, Units.smul_def]

lemma signedPermSum_add {I V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup W] (F G : (I → V) → W) (v : I → V) :
    signedPermSum (fun x => F x + G x) v = signedPermSum F v + signedPermSum G v := by
  classical
  simp [signedPermSum, smul_add, Finset.sum_add_distrib]

lemma signedPermSum_sum {I V W J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [AddCommGroup W] (F : J → (I → V) → W) (v : I → V) :
    signedPermSum (fun x => ∑ j, F j x) v = ∑ j, signedPermSum (F j) v := by
  classical
  simp only [signedPermSum, Finset.smul_sum]
  exact Finset.sum_comm

lemma signedPermSum_smul {I V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module ℚ W] (a : ℚ) (F : (I → V) → W) (v : I → V) :
    signedPermSum (fun x => a • F x) v = a • signedPermSum F v := by
  let f : W →+ W :=
    { toFun := fun x => a • x
      map_zero' := smul_zero a
      map_add' := smul_add a }
  exact (signedPermSum_map F v f).symm

lemma signedPermSum_units_smul {I V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup W] (a : ℤˣ) (F : (I → V) → W) (v : I → V) :
    signedPermSum (fun x => a • F x) v = a • signedPermSum F v := by
  classical
  unfold signedPermSum
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact smul_comm _ _ _

lemma pow_neg_one_smul {W : Type*} [AddCommGroup W] [Module ℚ W]
    (n : ℕ) (x : W) : (-1 : ℚ)^n • x = ((-1 : ℤˣ)^n) • x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, mul_smul, neg_one_smul, Units.neg_smul, one_smul]
    exact ih (-x)

/-- The antisymmetrized bar chain on a finite family of commuting elements. -/
noncomputable def antisymBar {G : Type} (n : ℕ) (g : Fin n → G) :
    (Fin n → G) →₀ ℚ :=
  signedPermSum (fun x => Finsupp.single x 1) g

lemma antisymBar_cycle {G : Type} [CommGroup G] (n : ℕ) (g : Fin (n + 1) → G) :
    (groupHomology.inhomogeneousChains.d (Rep.trivial ℚ G ℚ) n).hom (antisymBar (n + 1) g) =
      0 := by
  classical
  have hd (x : Fin (n + 1) → G) :
      (groupHomology.inhomogeneousChains.d (Rep.trivial ℚ G ℚ) n).hom (Finsupp.single x 1) =
        Finsupp.single (Fin.tail x) 1 +
          ∑ j : Fin (n + 1), ((-1 : ℤˣ)^(j.val + 1)) •
            Finsupp.single (Fin.contractNth j (· * ·) x) 1 := by
    simp [groupHomology.inhomogeneousChains.d, Representation.trivial, pow_neg_one_smul]
    rfl
  change ((groupHomology.inhomogeneousChains.d (Rep.trivial ℚ G ℚ) n).hom.toAddMonoidHom)
    (signedPermSum (fun x => Finsupp.single x 1) g) = 0
  rw [signedPermSum_map]
  change signedPermSum
    (fun x => (groupHomology.inhomogeneousChains.d (Rep.trivial ℚ G ℚ) n).hom
      (Finsupp.single x 1)) g = 0
  simp_rw [hd, signedPermSum_add, signedPermSum_sum, signedPermSum_units_smul]
  have hint (j : Fin n) : signedPermSum
      (fun x => Finsupp.single (Fin.contractNth j.castSucc (· * ·) x) (1 : ℚ)) g = 0 := by
    apply signedPermSum_swap_invariant _ g j.castSucc j.succ (by
      intro h; have hh := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at hh
      omega)
    intro x
    rw [contractNth_swap (· * ·) mul_comm j x]
  rw [Fin.sum_univ_castSucc]
  simp only [hint, smul_zero, Finset.sum_const_zero, zero_add, Fin.val_last,
    contractNth_last]
  have hrot := signedPermSum_comp
    (fun x : Fin (n + 1) → G => Finsupp.single (Fin.init x) (1 : ℚ)) g (finRotate (n + 1))
  simp only [init_comp_finRotate, sign_finRotate, Nat.add_sub_cancel] at hrot
  rw [hrot, pow_succ, mul_smul, Units.neg_smul, one_smul, smul_neg]
  exact add_neg_cancel _

end Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar.Cycles

namespace Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar.Cycles

private lemma down_next_pred (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n with
  | zero => exact (ComplexShape.down ℕ).next_eq_self' 0 (by intro k; simp)
  | succ n => exact (ComplexShape.down ℕ).next_eq' (by simp)

lemma antisymBar_isCycle {G : Type} [CommGroup G] (n : ℕ) (g : Fin n → G) :
    ((groupHomology.inhomogeneousChains (Rep.trivial ℚ G ℚ)).d n (n - 1)).hom
      (antisymBar n g) = 0 := by
  cases n with
  | zero =>
    rw [(groupHomology.inhomogeneousChains (Rep.trivial ℚ G ℚ)).shape 0 0 (by simp)]
    rfl
  | succ n =>
    change ((groupHomology.inhomogeneousChains (Rep.trivial ℚ G ℚ)).d (n + 1) n).hom _ = 0
    rw [groupHomology.inhomogeneousChains.d_def]
    exact antisymBar_cycle n g

/-- The antisymmetrized chain, bundled as a rational group-homology cycle. -/
noncomputable def antisymBarCycles {G : Type} [CommGroup G] (n : ℕ) (g : Fin n → G) :
    (groupHomology.inhomogeneousChains (Rep.trivial ℚ G ℚ)).cycles n :=
  (groupHomology.inhomogeneousChains (Rep.trivial ℚ G ℚ)).cyclesMk (antisymBar n g) (n - 1)
    (down_next_pred n) (antisymBar_isCycle n g)

@[simp]
lemma iCycles_antisymBarCycles {G : Type} [CommGroup G] (n : ℕ) (g : Fin n → G) :
    ((groupHomology.inhomogeneousChains (Rep.trivial ℚ G ℚ)).iCycles n).hom
      (antisymBarCycles n g) = antisymBar n g := by
  have h := (groupHomology.inhomogeneousChains (Rep.trivial ℚ G ℚ)).i_cyclesMk
    (antisymBar n g) (n - 1) (down_next_pred n) (antisymBar_isCycle n g)
  exact h

/-- Wedge evaluation of the antisymmetrized bar cycle. -/
lemma wedgeEvaluation_antisymBar {V : Type} [AddCommGroup V] [Module ℚ V]
    (n : ℕ) (v : Fin n → V) :
    (Finsupp.linearCombination ℚ
      (fun g : Fin n → Multiplicative V => exteriorPower.ιMulti ℚ n (Multiplicative.toAdd ∘ g)))
        (antisymBar n (Multiplicative.ofAdd ∘ v)) = n.factorial • exteriorPower.ιMulti ℚ n v := by
  classical
  change ((Finsupp.linearCombination ℚ
    (fun g : Fin n → Multiplicative V => exteriorPower.ιMulti ℚ n (Multiplicative.toAdd ∘ g))).toAddMonoidHom)
      (signedPermSum (fun x => Finsupp.single x 1) (Multiplicative.ofAdd ∘ v)) = _
  rw [signedPermSum_map]
  change (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
    (Finsupp.linearCombination ℚ
      (fun g : Fin n → Multiplicative V => exteriorPower.ιMulti ℚ n (Multiplicative.toAdd ∘ g)))
        (Finsupp.single ((Multiplicative.ofAdd ∘ v) ∘ σ) 1)) = _
  simp_rw [Finsupp.linearCombination_single, one_smul]
  change (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
    exteriorPower.ιMulti ℚ n (v ∘ σ)) = _
  simp_rw [(exteriorPower.ιMulti ℚ n (M := V)).map_perm, smul_smul,
    Int.units_mul_self, one_smul]
  simp [Fintype.card_perm]

/-- Any homology map agreeing with wedge evaluation on cycles is surjective. -/
lemma homologyMap_surjective_of_wedgeEvaluation {V : Type} [AddCommGroup V] [Module ℚ V]
    (n : ℕ)
    (l : (groupHomology.inhomogeneousChains (Rep.trivial ℚ (Multiplicative V) ℚ)).homology n →ₗ[ℚ]
      (⋀[ℚ]^n V))
    (hl : (groupHomology.inhomogeneousChains (Rep.trivial ℚ (Multiplicative V) ℚ)).homologyπ n ≫
        ModuleCat.ofHom l =
      (groupHomology.inhomogeneousChains (Rep.trivial ℚ (Multiplicative V) ℚ)).iCycles n ≫
        ModuleCat.ofHom (Finsupp.linearCombination ℚ
          (fun g : Fin n → Multiplicative V => exteriorPower.ιMulti ℚ n (Multiplicative.toAdd ∘ g)))) :
    Function.Surjective l := by
  classical
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← exteriorPower.ιMulti_span ℚ n V]
  apply Submodule.span_le.mpr
  rintro y ⟨v, rfl⟩
  let K := groupHomology.inhomogeneousChains (Rep.trivial ℚ (Multiplicative V) ℚ)
  let z := antisymBarCycles n (Multiplicative.ofAdd ∘ v)
  have h := ConcreteCategory.congr_hom hl z
  change l ((K.homologyπ n).hom z) =
    (Finsupp.linearCombination ℚ
      (fun g : Fin n → Multiplicative V => exteriorPower.ιMulti ℚ n (Multiplicative.toAdd ∘ g)))
        ((K.iCycles n).hom z) at h
  rw [iCycles_antisymBarCycles, wedgeEvaluation_antisymBar] at h
  refine ⟨(n.factorial : ℚ)⁻¹ • (K.homologyπ n).hom z, ?_⟩
  rw [map_smul, h]
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simpa only [Nat.cast_smul_eq_nsmul] using inv_smul_smul₀ hn (exteriorPower.ιMulti ℚ n v)

end Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar.Cycles
