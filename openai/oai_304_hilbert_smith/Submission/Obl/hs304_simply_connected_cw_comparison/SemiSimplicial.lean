import Mathlib

/-!
# Chain maps and chain homotopies from face-compatible families

The simplicial chain complex `K.chainComplex R` of a simplicial set only uses the face
maps. So a family of maps `K _⦋n⦌ → L _⦋n⦌` commuting with faces (a map of the
underlying semi-simplicial sets, `SemiMap`) induces a chain map, and a family
`h i : K _⦋n⦌ → L _⦋n+1⦌` satisfying the face identities of a combinatorial simplicial
homotopy (`SemiHomotopy`, no degeneracy identities) induces a chain homotopy.

The chain homotopy computation is adapted from Mathlib's
`Mathlib/AlgebraicTopology/SimplicialObject/ChainHomotopy.lean`
(`CategoryTheory.SimplicialObject.Homotopy.ToChainHomotopy.comm_succ`), whose proof only
uses the face identities.
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open CategoryTheory Limits Opposite
open scoped Simplicial

universe w v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]

section ChainLift

variable {K L M : SSet.{w}} (R : C)

/-- The morphism of chain groups induced by a function on simplices. -/
noncomputable def chainLift {n m : ℕ} (a : K _⦋n⦌ → L _⦋m⦌) :
    (K.chainComplex R).X n ⟶ (L.chainComplex R).X m :=
  (K.isColimitChainComplexXCofan R n).desc (Cofan.mk _ fun x => L.ιChainComplex (a x))

@[reassoc (attr := simp)]
theorem ι_chainLift {n m : ℕ} (a : K _⦋n⦌ → L _⦋m⦌) (x : K _⦋n⦌) :
    K.ιChainComplex x ≫ chainLift R a = L.ιChainComplex (R := R) (a x) :=
  (K.isColimitChainComplexXCofan R n).fac _ ⟨x⟩

@[reassoc]
theorem chainLift_comp {n m p : ℕ} (a : K _⦋n⦌ → L _⦋m⦌) (b : L _⦋m⦌ → M _⦋p⦌) :
    chainLift R a ≫ chainLift R b = chainLift R (b ∘ a) := by
  ext x; simp

theorem chainLift_congr {n m : ℕ} {a b : K _⦋n⦌ → L _⦋m⦌} (h : ∀ x, a x = b x) :
    chainLift R a = chainLift R b := by
  rw [funext h]

theorem chainLift_id {n : ℕ} : chainLift R (id : K _⦋n⦌ → K _⦋n⦌) = 𝟙 _ := by
  ext x; simp

theorem chainComplex_d_eq (n : ℕ) :
    (K.chainComplex R).d (n + 1) n =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • chainLift R (K.δ i) := by
  ext x
  simp [Preadditive.comp_sum, Preadditive.comp_zsmul]

end ChainLift

/-- A map of the underlying semi-simplicial sets: a family of maps on simplices commuting
with the face maps (but not necessarily with degeneracies). -/
structure SemiMap (K L : SSet.{w}) where
  app : ∀ n : ℕ, K _⦋n⦌ → L _⦋n⦌
  comm : ∀ (n : ℕ) (i : Fin (n + 2)) (x : K _⦋n + 1⦌), app n (K.δ i x) = L.δ i (app (n + 1) x)

namespace SemiMap

variable {K L M : SSet.{w}}

/-- The identity. -/
def id (K : SSet.{w}) : SemiMap K K := ⟨fun _ x => x, fun _ _ _ => rfl⟩

/-- Composition. -/
def comp (φ : SemiMap K L) (ψ : SemiMap L M) : SemiMap K M :=
  ⟨fun n x => ψ.app n (φ.app n x), fun n i x => by rw [φ.comm, ψ.comm]⟩

/-- A morphism of simplicial sets as a semi-simplicial map. -/
def ofHom (g : K ⟶ L) : SemiMap K L :=
  ⟨fun _ x => g.app _ x, fun n i x => by
    have := congrArg (fun m => m x) (g.naturality (SimplexCategory.δ i).op)
    simp [SimplicialObject.δ]⟩

variable (R : C)

/-- The chain map induced by a semi-simplicial map. -/
noncomputable def chainMap (φ : SemiMap K L) : K.chainComplex R ⟶ L.chainComplex R where
  f n := chainLift R (φ.app n)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [chainComplex_d_eq, chainComplex_d_eq, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, chainLift_comp, chainLift_comp]
    congr 1
    exact chainLift_congr R fun x => (φ.comm j k x).symm

@[reassoc (attr := simp)]
theorem ι_chainMap_f (φ : SemiMap K L) {n : ℕ} (x : K _⦋n⦌) :
    K.ιChainComplex x ≫ (φ.chainMap R).f n = L.ιChainComplex (R := R) (φ.app n x) :=
  ι_chainLift R _ x

theorem chainMap_comp (φ : SemiMap K L) (ψ : SemiMap L M) :
    (φ.comp ψ).chainMap R = φ.chainMap R ≫ ψ.chainMap R := by
  ext n x
  simp [comp]

theorem chainMap_id : (SemiMap.id K).chainMap R = 𝟙 _ := by
  ext n x
  simp [SemiMap.id]

theorem chainMap_ofHom (g : K ⟶ L) : (ofHom g).chainMap R = SSet.chainComplexMap g R := by
  ext n x
  simp [ofHom]

end SemiMap

/-- The face identities of a combinatorial simplicial homotopy from `φ` to `ψ`
(Mathlib's `SimplicialObject.Homotopy` without its degeneracy identities). -/
structure SemiHomotopy {K L : SSet.{w}} (φ ψ : SemiMap K L) where
  h : ∀ {n : ℕ} (_ : Fin (n + 1)), K _⦋n⦌ → L _⦋n + 1⦌
  h_zero_comp_δ_zero : ∀ (n : ℕ) (x : K _⦋n⦌), L.δ 0 (h (n := n) 0 x) = ψ.app n x
  h_last_comp_δ_last : ∀ (n : ℕ) (x : K _⦋n⦌),
    L.δ (Fin.last (n + 1)) (h (Fin.last n) x) = φ.app n x
  h_succ_comp_δ_castSucc_of_lt : ∀ {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)),
    i ≤ j.castSucc → ∀ x : K _⦋n + 1⦌, L.δ i.castSucc (h j.succ x) = h j (K.δ i x)
  h_succ_comp_δ_castSucc_succ : ∀ {n : ℕ} (j : Fin (n + 1)) (x : K _⦋n + 1⦌),
    L.δ j.castSucc.succ (h j.succ x) = L.δ j.castSucc.succ (h j.castSucc x)
  h_castSucc_comp_δ_succ_of_lt : ∀ {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)),
    j.castSucc < i → ∀ x : K _⦋n + 1⦌, L.δ i.succ (h j.castSucc x) = h j (K.δ i x)

namespace SemiHomotopy

variable {K L : SSet.{w}} {φ ψ : SemiMap K L} (H : SemiHomotopy φ ψ) (R : C)

/-- The components of the induced chain homotopy. -/
noncomputable def hom (p q : ℕ) : (K.chainComplex R).X p ⟶ (L.chainComplex R).X q :=
  if hpq : p + 1 = q then
    (-∑ k : Fin (p + 1), ((-1 : ℤ) ^ (k : ℕ)) • chainLift R (H.h k)) ≫
      eqToHom (by subst hpq; rfl)
  else 0

theorem hom_eq (p : ℕ) :
    hom H R p (p + 1) = -∑ k : Fin (p + 1), ((-1 : ℤ) ^ (k : ℕ)) • chainLift R (H.h k) := by
  simp [hom]

theorem hom_eq_zero (p q : ℕ) (hpq : p + 1 ≠ q) : hom H R p q = 0 :=
  dite_eq_right hpq

theorem m_zero (n : ℕ) :
    chainLift R (H.h (n := n) 0) ≫ chainLift R (L.δ 0) = (ψ.chainMap R).f n := by
  rw [chainLift_comp]; exact chainLift_congr R fun x => H.h_zero_comp_δ_zero n x

theorem m_last (n : ℕ) :
    chainLift R (H.h (Fin.last n)) ≫ chainLift R (L.δ (Fin.last (n + 1))) =
      (φ.chainMap R).f n := by
  rw [chainLift_comp]; exact chainLift_congr R fun x => H.h_last_comp_δ_last n x

theorem m_succ_comp_δ_castSucc_of_lt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (hij : i ≤ j.castSucc) :
    chainLift R (H.h j.succ) ≫ chainLift R (L.δ i.castSucc) =
      chainLift R (K.δ i) ≫ chainLift R (H.h j) := by
  rw [chainLift_comp, chainLift_comp]
  exact chainLift_congr R fun x => H.h_succ_comp_δ_castSucc_of_lt i j hij x

theorem m_succ_comp_δ_castSucc_succ {n : ℕ} (j : Fin (n + 1)) :
    chainLift R (H.h j.succ) ≫ chainLift R (L.δ j.castSucc.succ) =
      chainLift R (H.h j.castSucc) ≫ chainLift R (L.δ j.castSucc.succ) := by
  rw [chainLift_comp, chainLift_comp]
  exact chainLift_congr R fun x => H.h_succ_comp_δ_castSucc_succ j x

theorem m_castSucc_comp_δ_succ_of_lt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (hji : j.castSucc < i) :
    chainLift R (H.h j.castSucc) ≫ chainLift R (L.δ i.succ) =
      chainLift R (K.δ i) ≫ chainLift R (H.h j) := by
  rw [chainLift_comp, chainLift_comp]
  exact chainLift_congr R fun x => H.h_castSucc_comp_δ_succ_of_lt i j hji x

private theorem comm_zero :
    (φ.chainMap R).f 0 = hom H R 0 1 ≫ (L.chainComplex R).d 1 0 + (ψ.chainMap R).f 0 := by
  have e1 := m_last H R 0
  have e0 := m_zero H R 0
  have h1 : (Fin.last (0 + 1) : Fin 2) = 1 := rfl
  have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
  rw [h1, h0] at e1
  rw [hom_eq, chainComplex_d_eq, ← e1, ← e0]
  rw [Fin.sum_univ_two, Fin.sum_univ_one, Preadditive.neg_comp, Preadditive.comp_add]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Preadditive.comp_neg]
  abel

-- Adapted from Mathlib's `SimplicialObject.Homotopy.ToChainHomotopy.comm_succ`.
private theorem comm_succ (n : ℕ) :
    (φ.chainMap R).f (n + 1) =
      (K.chainComplex R).d (n + 1) n ≫ hom H R n (n + 1) +
        hom H R (n + 1) (n + 2) ≫ (L.chainComplex R).d (n + 2) (n + 1) +
          (ψ.chainMap R).f (n + 1) := by
  rw [← m_zero H R, ← m_last H R]
  simp only [chainComplex_d_eq, hom_eq,
    Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_sum,
    Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    smul_neg, Finset.sum_neg_distrib, ← Finset.sum_zsmul, smul_smul, ← pow_add]
  let α (x : Fin (n + 1) × Fin (n + 2)) :=
    (-1 : ℤ) ^ ((x.1 + x.2 : ℕ)) • chainLift R (K.δ x.2) ≫ chainLift R (H.h x.1)
  let β (x : Fin (n + 3) × Fin (n + 2)) :=
    (-1 : ℤ) ^ ((x.1 + x.2 : ℕ)) • chainLift R (H.h x.2) ≫ chainLift R (L.δ x.1)
  rw [← Finset.sum_product .univ .univ α, ← Finset.sum_product .univ .univ β,
    Finset.univ_product_univ, Finset.univ_product_univ]
  let S : Finset (Fin (n + 1) × Fin (n + 2)) := { x | x.1.castSucc < x.2 }
  let γ₁ (x : Fin (n + 1) × Fin (n + 2)) := (x.2.castSucc, x.1.succ)
  let γ₂ (x : Fin (n + 1) × Fin (n + 2)) := (x.2.succ, x.1.castSucc)
  let γ₃ (i : Fin (n + 1)) := (i.castSucc.succ, i.succ)
  let γ₄ (i : Fin (n + 1)) := (i.castSucc.succ, i.castSucc)
  have hγ₁ : Function.Injective γ₁ := fun _ _ ↦ by aesop
  have hγ₂ : Function.Injective γ₂ := fun _ _ ↦ by aesop
  have hγ₃ : Function.Injective γ₃ := fun _ _ ↦ by aesop
  have hγ₄ : Function.Injective γ₄ := fun _ _ ↦ by aesop
  have eq₁ : chainLift R (H.h (n := n + 1) 0) ≫ chainLift R (L.δ 0) = β ⟨0, 0⟩ := by simp [β]
  have eq₂ : chainLift R (H.h (Fin.last (n + 1))) ≫ chainLift R (L.δ (Fin.last (n + 2))) =
      - β ⟨Fin.last _, Fin.last _⟩ := by
    dsimp [β]
    simp only [pow_add, even_two, Even.neg_pow, one_pow, mul_one,
      pow_one, mul_neg, neg_smul, neg_neg]
    rw [← pow_add, (Even.add_self n).neg_one_pow, one_smul]
  have eq₃ : ∑ x ∈ Sᶜ, α x = - ∑ y ∈ Finset.image γ₁ Sᶜ, β y := by
    rw [← Finset.sum_neg_distrib, Finset.sum_image hγ₁.injOn]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    dsimp [α, β, γ₁]
    rw [m_succ_comp_δ_castSucc_of_lt H R x.2 x.1 (by simpa [S] using hx)]
    simp only [pow_add, pow_one, mul_neg, mul_one, neg_smul, neg_neg]
    rw [mul_comm]
  have eq₄ : ∑ x ∈ S, α x = - ∑ y ∈ Finset.image γ₂ S, β y := by
    rw [← Finset.sum_neg_distrib, Finset.sum_image hγ₂.injOn]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    dsimp [α, β, γ₂]
    rw [m_castSucc_comp_δ_succ_of_lt H R x.2 x.1 (by simpa [S] using hx)]
    simp only [pow_add, pow_one, mul_neg, mul_one, neg_mul, neg_smul, neg_neg]
    rw [mul_comm]
  have eq₅ : ∑ x, β (γ₄ x) = - ∑ x, β (γ₃ x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    dsimp [β, γ₃, γ₄]
    rw [m_succ_comp_δ_castSucc_succ H R x]
    simp only [Fin.val_succ, Fin.val_castSucc, pow_add, pow_one, mul_neg, mul_one, neg_smul,
      neg_neg]
  have h₁ : Disjoint (Finset.image γ₁ Sᶜ) (Finset.image γ₂ S) := by
    rw [Finset.disjoint_iff_ne]
    grind [Finset.mem_compl]
  have h₂ : Disjoint (Finset.image γ₃ .univ) (Finset.image γ₄ .univ) := by
    rw [Finset.disjoint_iff_ne]
    grind
  have h₃ : Disjoint (Finset.disjUnion _ _ h₂) {(0, 0), (Fin.last _, Fin.last _)} := by
    rw [Finset.disjoint_iff_ne]
    simp only [Finset.mem_insert, forall_eq_or_imp, Prod.forall]
    rintro ⟨a, _⟩ ⟨b, _⟩
    simp
    grind
  have h₄ : Disjoint (Finset.disjUnion _ _ h₁) (Finset.disjUnion _ _ h₃) := by
    rw [Finset.disjoint_iff_ne]
    simp only [Finset.compl_filter, not_lt, Finset.disjUnion_eq_union, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists, ne_eq,
      Finset.mem_insert, Finset.mem_singleton, Prod.forall, Prod.mk.injEq, not_and,
      S, γ₁, γ₂, γ₃, γ₄]
    rintro ⟨a, _⟩ ⟨b, _⟩ (⟨⟨j, _⟩, ⟨k, _⟩, h₁, h₂, h₃⟩ | ⟨⟨j, _⟩, ⟨k, _⟩, h₁, h₂, h₃⟩) _ _
      ((⟨⟨i, _⟩, h₄, h₅⟩ | ⟨⟨i, _⟩, h₄, h₅⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
        simp [Fin.ext_iff] at h₁ h₂ h₃ ⊢ <;> grind
  have HH : (Finset.disjUnion _ _ h₁)ᶜ = Finset.disjUnion _ _ h₃ :=
    Finset.compl_eq_of_disjoint_of_card_add_eq h₄ (by
      rw [Finset.card_disjUnion, Finset.card_disjUnion, Finset.card_disjUnion,
        Finset.card_image_of_injective _ hγ₁, Finset.card_image_of_injective _ hγ₂,
        Finset.card_image_of_injective _ hγ₃, Finset.card_image_of_injective _ hγ₄]
      simp
      lia)
  rw [eq₁, eq₂, ← S.sum_add_sum_compl, eq₃, eq₄,
    neg_add_rev, neg_neg, neg_neg, ← Finset.sum_disjUnion h₁,
    ← (Finset.disjUnion _ _ h₁).sum_add_sum_compl, neg_add,
    ← add_assoc, add_neg_cancel, zero_add, HH,
    Finset.sum_disjUnion, Finset.sum_disjUnion,
    Finset.sum_image hγ₃.injOn, Finset.sum_image hγ₄.injOn,
    Finset.sum_insert (by simp), Finset.sum_singleton,
    neg_add_rev, neg_add_rev, neg_add_rev, eq₅]
  simp

/-- The chain homotopy induced by a semi-simplicial homotopy. -/
noncomputable def toChainHomotopy : Homotopy (φ.chainMap R) (ψ.chainMap R) where
  hom := hom H R
  zero i j hij := hom_eq_zero H R _ _ hij
  comm n := by
    cases n with
    | zero =>
      rw [prevD_eq (j' := 1) (w := by simp), dNext_eq_zero _ _ (by simp), zero_add]
      exact comm_zero H R
    | succ n =>
      rw [dNext_eq (i' := n) (w := by simp), prevD_eq (j' := n + 2) (w := by simp)]
      exact comm_succ H R n

end SemiHomotopy

end Submission.Obl.hs304_simply_connected_cw_comparison
