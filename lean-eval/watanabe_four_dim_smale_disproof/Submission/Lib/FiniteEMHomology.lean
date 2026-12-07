-- Adapted from: here:o008
import Mathlib

/-! # Integral homology of finite simplicial abelian groups and Eilenberg–Mac Lane spaces -/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial BigOperators

namespace Submission.Lib.FiniteEMHomology

noncomputable section

/-!
A finite abelian homotopy group in a Postnikov tower gives a simplicial abelian
fiber which is finite in every degree. To bound the homology of such fibers, lift
a simplex along its zeroth face in all possible ways and sum the lifts. In positive
degree every other face of a lift ranges uniformly over the lifts of the
corresponding face.
-/

private theorem sum_translate {A V : Type*} [Fintype A] [AddCommGroup A] [AddCommMonoid V]
    (h : A → V) (b : A) : ∑ a, h (a + b) = ∑ a, h a :=
  Equiv.sum_comp (Equiv.addRight b) h

/-- An affine translate of a surjective homomorphism of finite groups has uniform fibers. -/
private theorem sum_affine {A B V : Type*} [Fintype A] [AddCommGroup A] [Fintype B]
    [AddCommGroup B] [AddCommMonoid V] (q : A →+ B) (hq : Function.Surjective q)
    (b : B) (h : B → V) :
    Fintype.card B • ∑ a, h (q a + b) = Fintype.card A • ∑ k, h k := by
  classical
  have hs (k : B) : ∑ a, h (q a + b + k) = ∑ a, h (q a + b) := by
    obtain ⟨e, rfl⟩ := hq k
    simpa only [map_add, add_right_comm] using sum_translate (fun a ↦ h (q a + b)) e
  calc
    _ = ∑ k : B, ∑ a, h (q a + b + k) := by simp only [hs, Finset.sum_const, Finset.card_univ]
    _ = ∑ a : A, ∑ k, h (k + (q a + b)) := by
      rw [Finset.sum_comm]
      ac_rfl
    _ = _ := by simp only [sum_translate, Finset.sum_const, Finset.card_univ]

variable (G : SimplicialObject Ab.{0})

/-- Translation group of a fiber of the zeroth face in degree n+1. -/
abbrev faceKernel (n : ℕ) := (G.δ (0 : Fin (n + 2))).hom.ker

private lemma face_zero_degenerate {n : ℕ} (x : G _⦋n⦌) :
    G.δ (0 : Fin (n + 2)) (G.σ 0 x) = x := by
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (G.δ_comp_σ_self (i := (0 : Fin (n + 1))))) x

private lemma face_succ_face_zero {n : ℕ} (i : Fin (n + 2)) (x : G _⦋n + 2⦌) :
    G.δ (0 : Fin (n + 2)) (G.δ i.succ x) = G.δ i (G.δ 0 x) :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (G.δ_comp_δ (i := 0) (j := i)
    (Fin.zero_le _))) x

private def kernelFace {n : ℕ} (i : Fin (n + 2)) : faceKernel G (n + 1) →+ faceKernel G n :=
  ((G.δ i.succ).hom.comp (faceKernel G (n + 1)).subtype).codRestrict _ fun x ↦ by
    change G.δ (0 : Fin (n + 2)) (G.δ i.succ x.val) = 0
    rw [face_succ_face_zero, show G.δ (0 : Fin (n + 3)) x.val = 0 from x.prop, map_zero]

private lemma degenerate_mem_kernel {n : ℕ} (i : Fin (n + 2)) (hi : i ≠ 0)
    (x : faceKernel G n) : G.σ i x.val ∈ faceKernel G (n + 1) := by
  let j := i.pred hi
  have he : j.succ = i := Fin.succ_pred _ _
  change G.δ (0 : Fin (n + 3)) (G.σ i x.val) = 0
  rw [← he]
  have h := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (G.δ_comp_σ_of_le (i := (0 : Fin (n + 2))) (j := j) (Fin.zero_le _))) x.val
  exact h.trans (by change G.σ j (G.δ 0 x.val) = 0; rw [show G.δ 0 x.val = 0 from x.prop, map_zero])

private theorem kernelFace_surjective {n : ℕ} (i : Fin (n + 2)) :
    Function.Surjective (kernelFace G i) := by
  intro x
  by_cases hi : i = 0
  · subst i
    let j := (0 : Fin (n + 1)).succ
    refine ⟨⟨_, degenerate_mem_kernel G j (Fin.succ_ne_zero _) x⟩, Subtype.ext ?_⟩
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (G.δ_comp_σ_self (i := j))) x.val
  · refine ⟨⟨_, degenerate_mem_kernel G i hi x⟩, Subtype.ext ?_⟩
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (G.δ_comp_σ_succ (i := i))) x.val

private def liftSimplex {n : ℕ} (x : G _⦋n⦌) (k : faceKernel G n) : G _⦋n + 1⦌ :=
  k.val + G.σ 0 x

private lemma face_zero_lift {n : ℕ} (x : G _⦋n⦌) (k : faceKernel G n) :
    G.δ (0 : Fin (n + 2)) (liftSimplex G x k) = x := by
  simp [liftSimplex, face_zero_degenerate, show G.δ 0 k.val = 0 from k.prop]

private def offset {n : ℕ} (i : Fin (n + 2)) (x : G _⦋n + 1⦌) : faceKernel G n :=
  ⟨G.δ i.succ (G.σ 0 x) - G.σ 0 (G.δ i x), by
    change G.δ (0 : Fin (n + 2)) _ = 0
    rw [map_sub, face_succ_face_zero, face_zero_degenerate, face_zero_degenerate, sub_self]⟩

private lemma face_succ_lift {n : ℕ} (i : Fin (n + 2)) (x : G _⦋n + 1⦌)
    (k : faceKernel G (n + 1)) :
    G.δ i.succ (liftSimplex G x k) =
      liftSimplex G (G.δ i x) (kernelFace G i k + offset G i x) := by
  change G.δ i.succ (k.val + G.σ 0 x) =
    (G.δ i.succ k.val + (G.δ i.succ (G.σ 0 x) - G.σ 0 (G.δ i x))) + G.σ 0 (G.δ i x)
  rw [map_add]
  abel

/-- Integral simplicial chains on the underlying simplicial set. -/
abbrev chains := SSet.chainComplex (G ⋙ forget Ab) (ModuleCat.of ℤ ℤ)

private abbrev simplex {n : ℕ} (x : G _⦋n⦌) : ModuleCat.of ℤ ℤ ⟶ (chains G).X n :=
  SSet.ιChainComplex (G ⋙ forget Ab) x

variable [∀ n : ℕ, Finite (G _⦋n⦌)]

private noncomputable local instance (n : ℕ) : Fintype (faceKernel G n) :=
  Fintype.ofFinite _

private abbrev kcard (n : ℕ) := Fintype.card (faceKernel G n)

/-- Sum all lifts under the zeroth face. -/
private def liftChain (n : ℕ) : (chains G).X n ⟶ (chains G).X (n + 1) :=
  Sigma.desc fun x ↦ ∑ k, simplex G (liftSimplex G x k)

private theorem simplex_liftChain {n : ℕ} (x : G _⦋n⦌) :
    simplex G x ≫ liftChain G n = ∑ k, simplex G (liftSimplex G x k) :=
  Sigma.ι_comp_desc _ x

omit [∀ n : ℕ, Finite (G _⦋n⦌)] in
private theorem simplex_boundary {n : ℕ} (x : G _⦋n + 1⦌) :
    simplex G x ≫ (chains G).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • simplex G (G.δ i x) :=
  SSet.ιChainComplex_d (G ⋙ forget Ab) _ x

private theorem sum_face_succ {n : ℕ} (i : Fin (n + 2)) (x : G _⦋n + 1⦌) :
    kcard G n • ∑ k, simplex G (G.δ i.succ (liftSimplex G x k)) =
    kcard G (n + 1) • ∑ t, simplex G (liftSimplex G (G.δ i x) t) := by
  simpa only [face_succ_lift] using sum_affine (kernelFace G i)
    (kernelFace_surjective G i) (offset G i x)
      (fun k ↦ simplex G (liftSimplex G (G.δ i x) k))

private theorem contraction (n : ℕ) :
    kcard G n • (liftChain G (n + 1) ≫ (chains G).d (n + 2) (n + 1)) +
        kcard G (n + 1) • ((chains G).d (n + 1) n ≫ liftChain G n) =
      (kcard G n * kcard G (n + 1)) • 𝟙 ((chains G).X (n + 1)) := by
  apply SSet.chainComplex_hom_ext
  intro x
  change simplex G x ≫ _ = _
  simp only [Preadditive.comp_add, Preadditive.comp_nsmul, ← Category.assoc,
    simplex_liftChain, simplex_boundary, Preadditive.sum_comp, Preadditive.zsmul_comp,
    Category.comp_id]
  simp only [Fin.sum_univ_succ (n := n + 2), Fin.val_zero, pow_zero, one_smul,
    face_zero_lift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_add, smul_smul]
  rw [Finset.sum_comm (γ := faceKernel G (n + 1))]
  simp only [← Finset.smul_sum, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, smul_neg]
  rw [Finset.smul_sum, Finset.smul_sum]
  simp_rw [smul_comm (kcard G n) ((_ : ℤ) ^ _), sum_face_succ]
  simp only [smul_comm (kcard G (n + 1)) ((_ : ℤ) ^ _)]
  abel

private theorem finite_chains (n : ℕ) : Module.Finite ℤ ((chains G).X n) := by
  let f := fun _ : G _⦋n⦌ ↦ ModuleCat.of ℤ ℤ
  let e := (ModuleCat.biproductIsoPi f).symm ≪≫ biproduct.isoCoproduct f
  exact Module.Finite.of_surjective e.hom.hom ((ModuleCat.epi_iff_surjective e.hom).mp inferInstance)

private theorem finite_of_torsion {A : Type*} [AddCommGroup A] [M : Module ℤ A]
    [fg : Module.Finite ℤ A] (h : IsAddTorsion A) : Finite A := by
  have he : M = AddCommGroup.toIntModule A := Subsingleton.elim ..
  subst M
  exact Module.finite_of_fg_torsion A (isAddTorsion_iff_isTorsion_int.mp h)

attribute [-instance] AddCommGroup.toIntModule in
/-- The positive-dimensional integral homology of a degreewise finite simplicial
abelian group, viewed as a simplicial set, is finite. -/
theorem finite_homology_succ (n : ℕ) : Finite ((chains G).homology (n + 1)) := by
  let C := chains G
  let S := C.sc' (n + 2) (n + 1) n
  let e := C.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp) ≪≫ S.moduleCatHomologyIso
  let : Module.Finite ℤ S.X₂ := finite_chains G (n + 1)
  let : Module.Finite ℤ (LinearMap.ker S.g.hom) := Module.Finite.of_fg (IsNoetherian.noetherian _)
  let : Module.Finite ℤ (S.g.hom.ker ⧸ S.moduleCatToCycles.range) := inferInstance
  suffices Finite (S.g.hom.ker ⧸ S.moduleCatToCycles.range) by
    let : Finite S.moduleCatLeftHomologyData.H := this
    exact Finite.of_injective e.hom ((ModuleCat.mono_iff_injective e.hom).mp inferInstance)
  apply finite_of_torsion
  intro u
  refine Submodule.Quotient.induction_on _ u fun z ↦ ?_
  let k := kcard G n * kcard G (n + 1)
  have hk : k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, Nat.pos_of_ne_zero hk, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine ⟨kcard G n • (liftChain G (n + 1)) z.val, Subtype.ext ?_⟩
  have h := CategoryTheory.congr_fun (contraction G n) z.val
  have hz : ((chains G).d (n + 1) n) z.val = 0 := z.prop
  change (C.d (n + 2) (n + 1)) (kcard G n • liftChain G (n + 1) z.val) = k • z.val
  simpa [ModuleCat.comp_apply, hz, C, k, mul_smul] using h

open AlgebraicTopology.DoldKan

/-- Dold–Kan denormalization preserves degreewise finiteness. -/
theorem finite_doldKan_level (C : ChainComplex Ab ℕ) [h : ∀ j, Finite (C.X j)] (m : ℕ) :
    Finite ((Γ₀.obj C) _⦋m⦌) := by
  let f := Γ₀.Obj.summand C (Opposite.op ⦋m⦌)
  have (j : SimplicialObject.Splitting.IndexSet (Opposite.op ⦋m⦌)) : Finite (f j) := h _
  let e := (biproduct.isoCoproduct f).symm ≪≫ AddCommGrpCat.biproductIsoPi f
  exact Finite.of_injective e.hom ((AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance)

/-- The simplicial Eilenberg–Mac Lane object obtained by denormalizing a one-term complex. -/
abbrev em (A : Ab) (k : ℕ) : SimplicialObject Ab :=
  Γ₀.obj ((HomologicalComplex.single Ab (ComplexShape.down ℕ) k).obj A)

/-- For a finite coefficient group, the integral homology of the simplicial
Eilenberg–Mac Lane space is finite in all positive degrees. -/
theorem finite_em_homology_succ (A : Ab) [Finite A] (k n : ℕ) :
    Finite ((chains (em A k)).homology (n + 1)) := by
  let C := (HomologicalComplex.single Ab (ComplexShape.down ℕ) k).obj A
  have (j : ℕ) : Finite (C.X j) := by
    by_cases hj : j = k
    · subst j
      simpa [C] using (inferInstance : Finite A)
    · have := AddCommGrpCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) k A j hj)
      infer_instance
  have (m : ℕ) : Finite ((em A k) _⦋m⦌) := finite_doldKan_level C m
  exact finite_homology_succ _ _

end
end Submission.Lib.FiniteEMHomology
