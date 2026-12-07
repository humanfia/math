-- Adapted from this LOT tree, o168, session x0894, commit
-- 53c63a566d0223a1d46dc30d44fe7edb6d4e2282,
-- Submission/Obl/hs304_normalized_reflexive_verdier/Contravariant/Transpose.lean.
-- Original source credits are retained below.
-- Continued from session x0625, o168, commit 9e1aa16 (native contravariant derived functors).
-- Adapted from: here:o168
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone

/-!
# Contravariant functors on cochain complexes and transposed cochains

An additive functor `F : Cᵒᵖ ⥤ D` induces a functor
`(CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex D ℤ` whose degree `p` term is
`F (op K^{-p})`. A cochain `c` of degree `n` from `K` to `L` transposes to a
cochain of the same degree from the image of `L` to the image of `K`; the
differential of the transpose is `(-1)^(n+1)` times the transpose of the
differential.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Contravariant

open CategoryTheory Category Limits Opposite CochainComplex HomComplex

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : Cᵒᵖ ⥤ D) [F.Additive]

/-- The image of a complex: degree `p` is `F (op K^{-p})`. It is reducible, so that its
terms are syntactically the values of `F`. -/
abbrev obj (K : CochainComplex C ℤ) : CochainComplex D ℤ where
  X p := F.obj (op (K.X (-p)))
  d p q := F.map (K.d (-q) (-p)).op
  shape p q hpq := by
    rw [K.shape (-q) (-p) (by simp only [ComplexShape.up_Rel] at hpq ⊢; omega), op_zero,
      F.map_zero]
  d_comp_d' p q r _ _ := by rw [← F.map_comp, ← op_comp, K.d_comp_d, op_zero, F.map_zero]

/-- The image of a morphism of complexes. -/
abbrev map {K L : CochainComplex C ℤ} (φ : K ⟶ L) : obj F L ⟶ obj F K where
  f p := F.map (φ.f (-p)).op
  comm' p q _ := by
    dsimp only
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, φ.comm]

/-- The contravariant functor induced on cochain complexes. -/
def complexFunctor : (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex D ℤ where
  obj K := obj F K.unop
  map φ := map F φ.unop
  map_id K := by ext p; simp
  map_comp φ ψ := by ext p; simp

@[simp]
lemma complexFunctor_obj (K : (CochainComplex C ℤ)ᵒᵖ) : (complexFunctor F).obj K = obj F K.unop :=
  rfl

@[simp]
lemma complexFunctor_map {K L : (CochainComplex C ℤ)ᵒᵖ} (φ : K ⟶ L) :
    (complexFunctor F).map φ = map F φ.unop := rfl

lemma obj_X (K : CochainComplex C ℤ) (p : ℤ) : (obj F K).X p = F.obj (op (K.X (-p))) := rfl

lemma obj_d (K : CochainComplex C ℤ) (p q : ℤ) : (obj F K).d p q = F.map (K.d (-q) (-p)).op :=
  rfl

lemma map_f {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p : ℤ) :
    (map F φ).f p = F.map (φ.f (-p)).op := rfl

@[simp]
lemma map_id (K : CochainComplex C ℤ) : map F (𝟙 K) = 𝟙 _ := by ext p; simp

@[simp]
lemma map_comp {K L M : CochainComplex C ℤ} (φ : K ⟶ L) (ψ : L ⟶ M) :
    map F (φ ≫ ψ) = map F ψ ≫ map F φ := by ext p; simp

variable {F}

/-- The transpose of a cochain. -/
def transpose {K L : CochainComplex C ℤ} {n : ℤ} (c : Cochain K L n) :
    Cochain (obj F L) (obj F K) n :=
  Cochain.mk (fun p q hpq => F.map (c.v (-q) (-p) (by omega)).op)

lemma transpose_v {K L : CochainComplex C ℤ} {n : ℤ} (c : Cochain K L n) (p q : ℤ)
    (hpq : p + n = q) (p' q' : ℤ) (hp : p' = -p) (hq : q' = -q) :
    (transpose c).v p q hpq =
      (F.map ((L.XIsoOfEq hp).hom).op) ≫ F.map (c.v q' p' (by omega)).op ≫
        F.map ((K.XIsoOfEq hq).inv).op := by
  subst hp hq
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv, op_id,
    F.map_id, id_comp, comp_id]
  rfl

@[simp]
lemma transpose_v' {K L : CochainComplex C ℤ} {n : ℤ} (c : Cochain K L n) (p q : ℤ)
    (hpq : p + n = q) :
    (transpose c).v p q hpq = F.map (c.v (-q) (-p) (by omega)).op := rfl

@[simp]
lemma transpose_zero {K L : CochainComplex C ℤ} {n : ℤ} :
    transpose (F := F) (0 : Cochain K L n) = 0 := by
  ext p q hpq
  simp only [transpose_v', Cochain.zero_v, op_zero, F.map_zero]

@[simp]
lemma transpose_add {K L : CochainComplex C ℤ} {n : ℤ} (c₁ c₂ : Cochain K L n) :
    transpose (F := F) (c₁ + c₂) = transpose c₁ + transpose c₂ := by
  ext p q hpq
  simp only [transpose_v', Cochain.add_v, op_add, F.map_add]

@[simp]
lemma transpose_neg {K L : CochainComplex C ℤ} {n : ℤ} (c : Cochain K L n) :
    transpose (F := F) (-c) = -transpose c := by
  ext p q hpq
  simp only [transpose_v', Cochain.neg_v, op_neg, F.map_neg]

@[simp]
lemma transpose_sub {K L : CochainComplex C ℤ} {n : ℤ} (c₁ c₂ : Cochain K L n) :
    transpose (F := F) (c₁ - c₂) = transpose c₁ - transpose c₂ := by
  ext p q hpq
  simp only [transpose_v', Cochain.sub_v, op_sub, F.map_sub]

@[simp]
lemma transpose_zsmul {K L : CochainComplex C ℤ} {n : ℤ} (k : ℤ) (c : Cochain K L n) :
    transpose (F := F) (k • c) = k • transpose c := by
  ext p q hpq
  simp only [transpose_v', Cochain.smul_v, op_zsmul, F.map_zsmul]

@[simp]
lemma transpose_units_smul {K L : CochainComplex C ℤ} {n : ℤ} (k : ℤˣ) (c : Cochain K L n) :
    transpose (F := F) (k • c) = k • transpose c := by
  ext p q hpq
  rw [Units.smul_def, Units.smul_def, transpose_zsmul]

lemma transpose_comp {K L M : CochainComplex C ℤ} {n₁ n₂ n₁₂ : ℤ} (c₁ : Cochain K L n₁)
    (c₂ : Cochain L M n₂) (h : n₁ + n₂ = n₁₂) :
    transpose (F := F) (c₁.comp c₂ h) =
      (transpose c₂).comp (transpose c₁) (by omega) := by
  ext p q hpq
  rw [Cochain.comp_v _ _ _ p (p + n₂) q rfl (by omega), transpose_v', transpose_v',
    transpose_v', Cochain.comp_v _ _ h (-q) (-(p + n₂)) (-p) (by omega) (by omega),
    op_comp, F.map_comp]

@[simp]
lemma transpose_ofHom {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    transpose (F := F) (Cochain.ofHom φ) = Cochain.ofHom (map F φ) := by
  ext p
  simp only [transpose_v', Cochain.ofHom_v]

private lemma units_smul_aux {A : Type*} [AddCommGroup A] (u : ℤˣ) (x y : A) :
    (u : ℤ) • x + y = u • (x + (u : ℤ) • y) := by
  rw [Units.smul_def, smul_add, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_smul]

lemma δ_transpose {K L : CochainComplex C ℤ} {n m : ℤ} (c : Cochain K L n) :
    δ n m (transpose (F := F) c) = m.negOnePow • transpose (δ n m c) := by
  by_cases hnm : n + 1 = m
  · ext p q hpq
    have h₁ := δ_v n m hnm (transpose (F := F) c) p q hpq (q - 1) (p + 1) rfl rfl
    have h₂ := δ_v n m hnm c (-q) (-p) (by omega) (-(p + 1)) (-(q - 1)) (by omega) (by omega)
    rw [h₁, Cochain.units_smul_v, transpose_v' (δ n m c), h₂, transpose_v', transpose_v',
      obj_d, obj_d]
    simp only [op_add, op_comp, F.map_add, F.map_comp, Units.smul_def, op_zsmul, F.map_zsmul]
    rw [add_comm]
    exact units_smul_aux _ _ _
  · simp [δ_shape _ _ hnm]

end

end Submission.Obl.hs304_local_verdier_theory_exists.Contravariant
