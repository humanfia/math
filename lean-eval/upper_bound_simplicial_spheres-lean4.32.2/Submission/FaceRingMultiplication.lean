import Submission.FaceRingKoszulBigraded

open BigOperators

namespace Submission.Helpers.FaceRing

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V ι : Type*} [Fintype V] [LinearOrder V]
  [Fintype ι] [LinearOrder ι]

local instance faceRingMultiplicationDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
local instance faceRingMultiplicationDecidableEqV : DecidableEq V :=
  Classical.decEq V

/-!
### Homogeneous multiplication in the face ring

The earlier files only needed multiplication by a vertex or a linear form.
For the Koszul mapping-cone argument it is useful to let an arbitrary
homogeneous element act on a chain.  The following is the same
Stanley--Reisner multiplication, still expressed entirely in the finite
monomial bases used by `Piece`.
-/

/-- Transport a homogeneous monomial across an equality of degrees. -/
def regradeSym {q r : ℕ} (h : q = r) : Sym V q ≃ Sym V r := by
  subst r
  exact Equiv.refl _

@[simp]
lemma regradeSym_rfl {q : ℕ} (s : Sym V q) :
    regradeSym (V := V) rfl s = s :=
  rfl

@[simp]
lemma regradeSym_coe {q r : ℕ} (h : q = r) (s : Sym V q) :
    (regradeSym (V := V) h s : Multiset V) = (s : Multiset V) := by
  subst r
  rfl

/-- Transport a face monomial across an equality of degrees. -/
def regradeFaceMonomial
    (K : PreAbstractSimplicialComplex V) {q r : ℕ}
    (h : q = r) : FaceMonomial K q ≃ FaceMonomial K r := by
  subst r
  exact Equiv.refl _

@[simp]
lemma regradeFaceMonomial_rfl
    (K : PreAbstractSimplicialComplex V) {q : ℕ}
    (s : FaceMonomial K q) :
    regradeFaceMonomial K rfl s = s :=
  rfl

@[simp]
lemma regradeFaceMonomial_coe
    (K : PreAbstractSimplicialComplex V) {q r : ℕ}
    (h : q = r) (s : FaceMonomial K q) :
    (regradeFaceMonomial K h s).1 =
      regradeSym (V := V) h s.1 := by
  subst r
  rfl

/-- Transport a homogeneous face-ring piece across an equality of
degrees. -/
noncomputable def regradePiece
    (K : PreAbstractSimplicialComplex V) {q r : ℕ}
    (h : q = r) : Piece K q ≃ₗ[ℚ] Piece K r := by
  subst r
  exact LinearEquiv.refl ℚ _

@[simp]
lemma regradePiece_rfl
    (K : PreAbstractSimplicialComplex V) {q : ℕ}
    (x : Piece K q) :
    regradePiece K rfl x = x :=
  rfl

@[simp]
lemma regradePiece_single
    (K : PreAbstractSimplicialComplex V) {q r : ℕ}
    (h : q = r) (s : FaceMonomial K q) (a : ℚ) :
    regradePiece K h (Finsupp.single s a) =
      Finsupp.single (regradeFaceMonomial K h s) a := by
  subst r
  rfl

def addSym {q r : ℕ} (s : Sym V q) (t : Sym V r) : Sym V (q + r) :=
  ⟨(s : Multiset V) + (t : Multiset V), by
    rw [Multiset.card_add, Sym.card_coe, Sym.card_coe]⟩

@[simp]
lemma addSym_coe {q r : ℕ} (s : Sym V q) (t : Sym V r) :
    (addSym s t : Multiset V) =
      (s : Multiset V) + (t : Multiset V) :=
  rfl

@[simp]
lemma monomialSupport_addSym {q r : ℕ}
    (s : Sym V q) (t : Sym V r) :
    monomialSupport (addSym s t) =
      monomialSupport s ∪ monomialSupport t := by
  ext v
  simp [addSym, monomialSupport]

lemma monomialSupport_nonempty_of_pos {q : ℕ}
    (s : Sym V q) (hq : 0 < q) :
    (monomialSupport s).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hs
  have hs0 : (s : Multiset V) = 0 := by
    apply Multiset.toFinset_eq_empty.mp
    simpa [monomialSupport] using hs
  have hcard : (s : Multiset V).card = q :=
    s.property
  rw [hs0] at hcard
  have hq0 : q = 0 := by
    simpa using hcard.symm
  omega

@[simp]
lemma monomialSupport_consMonomial
    {K : PreAbstractSimplicialComplex V} {q : ℕ}
    (v : V) (s : FaceMonomial K q)
    (hface : insert v (monomialSupport s.1) ∈ K.faces) :
    monomialSupport (consMonomial v s hface).1 =
      insert v (monomialSupport s.1) := by
  change monomialSupport (v ::ₛ s.1) =
    insert v (monomialSupport s.1)
  exact monomialSupport_cons v s.1

def mulFaceMonomial
    (K : PreAbstractSimplicialComplex V) {q r : ℕ}
    (s : FaceMonomial K q) (t : FaceMonomial K r)
    (hface :
      q + r = 0 ∨ monomialSupport (addSym s.1 t.1) ∈ K.faces) :
    FaceMonomial K (q + r) :=
  ⟨addSym s.1 t.1, hface⟩

@[simp]
lemma mulFaceMonomial_coe
    (K : PreAbstractSimplicialComplex V) {q r : ℕ}
    (s : FaceMonomial K q) (t : FaceMonomial K r)
    (hface :
      q + r = 0 ∨ monomialSupport (addSym s.1 t.1) ∈ K.faces) :
    (mulFaceMonomial K s t hface).1 = addSym s.1 t.1 :=
  rfl

/-- Multiplication by one homogeneous basis monomial. -/
noncomputable def mulFaceMonomialLinear
    (K : PreAbstractSimplicialComplex V) {q : ℕ}
    (s : FaceMonomial K q) (r : ℕ) :
    Piece K r →ₗ[ℚ] Piece K (q + r) :=
  Finsupp.lift _ _ _ fun t =>
    if hface :
        q + r = 0 ∨
          monomialSupport (addSym s.1 t.1) ∈ K.faces then
      Finsupp.single (mulFaceMonomial K s t hface) 1
    else 0

lemma mulFaceMonomialLinear_single
    (K : PreAbstractSimplicialComplex V) {q r : ℕ}
    (s : FaceMonomial K q) (t : FaceMonomial K r) :
    mulFaceMonomialLinear K s r (Finsupp.single t 1) =
      if hface :
          q + r = 0 ∨
            monomialSupport (addSym s.1 t.1) ∈ K.faces then
        Finsupp.single (mulFaceMonomial K s t hface) 1
      else 0 := by
  simp [mulFaceMonomialLinear]

/-- Bilinear homogeneous multiplication, curried as a linear map into
linear maps. -/
noncomputable def pieceMul
    (K : PreAbstractSimplicialComplex V) (q r : ℕ) :
    Piece K q →ₗ[ℚ] Piece K r →ₗ[ℚ] Piece K (q + r) :=
  Finsupp.lift _ _ _ fun s => mulFaceMonomialLinear K s r

lemma pieceMul_single_left
    (K : PreAbstractSimplicialComplex V) {q r : ℕ}
    (s : FaceMonomial K q) (x : Piece K r) :
    pieceMul K q r (Finsupp.single s 1) x =
      mulFaceMonomialLinear K s r x := by
  simp [pieceMul]

lemma pieceMul_single_single
    (K : PreAbstractSimplicialComplex V) {q r : ℕ}
    (s : FaceMonomial K q) (t : FaceMonomial K r) :
    pieceMul K q r (Finsupp.single s 1) (Finsupp.single t 1) =
      if hface :
          q + r = 0 ∨
            monomialSupport (addSym s.1 t.1) ∈ K.faces then
        Finsupp.single (mulFaceMonomial K s t hface) 1
      else 0 := by
  rw [pieceMul_single_left, mulFaceMonomialLinear_single]

lemma pieceMul_zero_left
    (K : PreAbstractSimplicialComplex V) (q r : ℕ)
    (x : Piece K r) :
    pieceMul K q r 0 x = 0 := by
  simp

lemma pieceMul_add_left
    (K : PreAbstractSimplicialComplex V) (q r : ℕ)
    (x y : Piece K q) (z : Piece K r) :
    pieceMul K q r (x + y) z =
      pieceMul K q r x z + pieceMul K q r y z := by
  simpa only [LinearMap.add_apply] using
    congrArg (fun f : Piece K r →ₗ[ℚ] Piece K (q + r) => f z)
      (map_add (pieceMul K q r) x y)

lemma pieceMul_smul_left
    (K : PreAbstractSimplicialComplex V) (q r : ℕ)
    (a : ℚ) (x : Piece K q) (z : Piece K r) :
    pieceMul K q r (a • x) z =
      a • pieceMul K q r x z := by
  simpa only [LinearMap.smul_apply] using
    congrArg (fun f : Piece K r →ₗ[ℚ] Piece K (q + r) => f z)
      (map_smul (pieceMul K q r) a x)

lemma pieceMul_zero_right
    (K : PreAbstractSimplicialComplex V) (q r : ℕ)
    (x : Piece K q) :
    pieceMul K q r x 0 = 0 := by
  exact map_zero _

lemma pieceMul_add_right
    (K : PreAbstractSimplicialComplex V) (q r : ℕ)
    (x : Piece K q) (y z : Piece K r) :
    pieceMul K q r x (y + z) =
      pieceMul K q r x y + pieceMul K q r x z := by
  exact map_add _ _ _

lemma pieceMul_smul_right
    (K : PreAbstractSimplicialComplex V) (q r : ℕ)
    (a : ℚ) (x : Piece K q) (z : Piece K r) :
    pieceMul K q r x (a • z) =
      a • pieceMul K q r x z := by
  exact map_smul _ _ _

lemma monomialSupport_mem_faces_of_pos
    (K : PreAbstractSimplicialComplex V) {q : ℕ}
    (s : FaceMonomial K q) (hq : 0 < q) :
    monomialSupport s.1 ∈ K.faces :=
  s.2.resolve_left (Nat.ne_of_gt hq)

/-- Multiplication by a vertex commutes with multiplication by a
positive-degree basis monomial. -/
lemma regrade_pieceMul_mulVertex_left_single
    (K : PreAbstractSimplicialComplex V)
    {q r : ℕ} (hq : 0 < q) (v : V)
    (s : FaceMonomial K q) (t : FaceMonomial K r) :
    regradePiece K (show (q + 1) + r = (q + r) + 1 by omega)
        (pieceMul K (q + 1) r
          (mulVertex K v q (Finsupp.single s 1))
          (Finsupp.single t 1)) =
      mulVertex K v (q + r)
        (pieceMul K q r
          (Finsupp.single s 1) (Finsupp.single t 1)) := by
  let S := monomialSupport s.1
  let T := monomialSupport t.1
  by_cases hfinal : insert v (S ∪ T) ∈ K.faces
  · have hvS : insert v S ∈ K.faces := by
      apply (K.isRelLowerSet_faces hfinal).2
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_union] at hw ⊢
        exact hw.elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Finset.insert_nonempty _ _
    have hST : S ∪ T ∈ K.faces := by
      apply (K.isRelLowerSet_faces hfinal).2
      · exact Finset.subset_insert v (S ∪ T)
      · exact
          (monomialSupport_nonempty_of_pos s.1 hq).mono
            Finset.subset_union_left
    have hleft :
        monomialSupport
            (addSym (consMonomial v s hvS).1 t.1) ∈ K.faces := by
      rw [monomialSupport_addSym, monomialSupport_consMonomial]
      simpa [S, T, Finset.insert_union] using hfinal
    have hright :
        insert v (monomialSupport (addSym s.1 t.1)) ∈ K.faces := by
      simpa [S, T] using hfinal
    have hbase :
        q + r = 0 ∨
          monomialSupport (addSym s.1 t.1) ∈ K.faces := by
      exact Or.inr (by
        rw [monomialSupport_addSym]
        simpa [S, T] using hST)
    have hrightProduct :
        insert v
            (monomialSupport (mulFaceMonomial K s t hbase).1) ∈
          K.faces := by
      simpa only [mulFaceMonomial_coe] using hright
    rw [mulVertex_single, dif_pos hvS,
      pieceMul_single_single, dif_pos (Or.inr hleft),
      pieceMul_single_single, dif_pos hbase,
      mulVertex_single, dif_pos hrightProduct,
      regradePiece_single]
    congr 1
    apply Subtype.ext
    apply Sym.ext
    simp only [regradeFaceMonomial_coe, regradeSym_coe,
      mulFaceMonomial_coe]
    change
      (v ::ₘ (s.1 : Multiset V)) + (t.1 : Multiset V) =
        v ::ₘ ((s.1 : Multiset V) + (t.1 : Multiset V))
    exact Multiset.cons_add v (s.1 : Multiset V) (t.1 : Multiset V)
  · by_cases hvS : insert v S ∈ K.faces
    · have hleft :
          ¬((q + 1) + r = 0 ∨
            monomialSupport
              (addSym (consMonomial v s hvS).1 t.1) ∈ K.faces) := by
        intro h
        rcases h with hdegree | hface
        · omega
        · apply hfinal
          rw [monomialSupport_addSym,
            monomialSupport_consMonomial] at hface
          simpa [S, T, Finset.insert_union] using hface
      rw [mulVertex_single, dif_pos hvS,
        pieceMul_single_single, dif_neg hleft]
      simp only [map_zero]
      by_cases hbase :
          q + r = 0 ∨ monomialSupport (addSym s.1 t.1) ∈ K.faces
      · rw [pieceMul_single_single, dif_pos hbase,
          mulVertex_single]
        have hright :
            ¬insert v
              (monomialSupport
                (mulFaceMonomial K s t hbase).1) ∈ K.faces := by
          intro hface
          apply hfinal
          simpa [S, T] using hface
        rw [dif_neg hright]
      · rw [pieceMul_single_single, dif_neg hbase, map_zero]
    · rw [mulVertex_single, dif_neg hvS, pieceMul_zero_left]
      by_cases hbase :
          q + r = 0 ∨ monomialSupport (addSym s.1 t.1) ∈ K.faces
      · rw [pieceMul_single_single, dif_pos hbase,
          mulVertex_single]
        have hright :
            ¬insert v
              (monomialSupport
                (mulFaceMonomial K s t hbase).1) ∈ K.faces := by
          intro hface
          apply hfinal
          simpa [S, T] using hface
        rw [dif_neg hright]
        simp
      · rw [pieceMul_single_single, dif_neg hbase, map_zero]
        simp

/-- Multiplication by a vertex commutes with multiplication by any
positive-degree homogeneous element. -/
lemma regrade_pieceMul_mulVertex_left
    (K : PreAbstractSimplicialComplex V)
    {q r : ℕ} (hq : 0 < q) (v : V)
    (x : Piece K q) (y : Piece K r) :
    regradePiece K (show (q + 1) + r = (q + r) + 1 by omega)
        (pieceMul K (q + 1) r (mulVertex K v q x) y) =
      mulVertex K v (q + r) (pieceMul K q r x y) := by
  refine Finsupp.induction_linear
    (motive := fun x : Piece K q =>
      regradePiece K (show (q + 1) + r = (q + r) + 1 by omega)
          (pieceMul K (q + 1) r (mulVertex K v q x) y) =
        mulVertex K v (q + r) (pieceMul K q r x y))
    x ?_ ?_ ?_
  · simp [pieceMul_zero_left]
  · intro x₁ x₂ hx₁ hx₂
    simp only [map_add, pieceMul_add_left, LinearMap.add_apply]
    rw [hx₁, hx₂]
  · intro s a
    rw [show Finsupp.single s a =
      a • Finsupp.single s 1 by simp]
    simp only [map_smul, pieceMul_smul_left,
      LinearMap.smul_apply]
    congr 1
    refine Finsupp.induction_linear
      (motive := fun y : Piece K r =>
        regradePiece K
            (show (q + 1) + r = (q + r) + 1 by omega)
            (pieceMul K (q + 1) r
              (mulVertex K v q (Finsupp.single s 1)) y) =
          mulVertex K v (q + r)
            (pieceMul K q r (Finsupp.single s 1) y))
      y ?_ ?_ ?_
    · simp [pieceMul_zero_right]
    · intro y₁ y₂ hy₁ hy₂
      simp only [pieceMul_add_right, map_add,
        LinearMap.add_apply]
      rw [hy₁, hy₂]
    · intro t b
      rw [show Finsupp.single t b =
        b • Finsupp.single t 1 by simp]
      simp only [pieceMul_smul_right, map_smul]
      congr 1
      exact regrade_pieceMul_mulVertex_left_single K hq v s t

/-- The preceding identity, summed over the vertices, applies to every
linear form. -/
lemma regrade_pieceMul_mulLinear_left
    (K : PreAbstractSimplicialComplex V)
    {q r : ℕ} (hq : 0 < q) (c : V → ℚ)
    (x : Piece K q) (y : Piece K r) :
    regradePiece K (show (q + 1) + r = (q + r) + 1 by omega)
        (pieceMul K (q + 1) r (mulLinear K c q x) y) =
      mulLinear K c (q + r) (pieceMul K q r x y) := by
  rw [mulLinear, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, pieceMul_smul_left, map_smul,
    Finset.sum_apply]
  rw [LinearMap.sum_apply, map_sum]
  rw [mulLinear, LinearMap.sum_apply]
  simp only [Finset.sum_apply, map_smul, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro v _hv
  exact congrArg (fun z => c v • z)
    (regrade_pieceMul_mulVertex_left K hq v x y)

/-- The analogous identity when the vertex is multiplied into the right
factor. -/
lemma regrade_pieceMul_mulVertex_right_single
    (K : PreAbstractSimplicialComplex V)
    {q r : ℕ} (hq : 0 < q) (v : V)
    (s : FaceMonomial K q) (t : FaceMonomial K r) :
    regradePiece K (show q + (r + 1) = (q + r) + 1 by omega)
        (pieceMul K q (r + 1)
          (Finsupp.single s 1)
          (mulVertex K v r (Finsupp.single t 1))) =
      mulVertex K v (q + r)
        (pieceMul K q r
          (Finsupp.single s 1) (Finsupp.single t 1)) := by
  let S := monomialSupport s.1
  let T := monomialSupport t.1
  by_cases hfinal : insert v (S ∪ T) ∈ K.faces
  · have hvT : insert v T ∈ K.faces := by
      apply (K.isRelLowerSet_faces hfinal).2
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_union] at hw ⊢
        exact hw.elim Or.inl (fun h => Or.inr (Or.inr h))
      · exact Finset.insert_nonempty _ _
    have hST : S ∪ T ∈ K.faces := by
      apply (K.isRelLowerSet_faces hfinal).2
      · exact Finset.subset_insert v (S ∪ T)
      · exact
          (monomialSupport_nonempty_of_pos s.1 hq).mono
            Finset.subset_union_left
    have hleft :
        monomialSupport
            (addSym s.1 (consMonomial v t hvT).1) ∈ K.faces := by
      rw [monomialSupport_addSym, monomialSupport_consMonomial]
      simpa [S, T, Finset.union_insert, Finset.insert_union,
        Finset.union_assoc, Finset.union_comm, Finset.union_left_comm]
        using hfinal
    have hright :
        insert v (monomialSupport (addSym s.1 t.1)) ∈ K.faces := by
      simpa [S, T] using hfinal
    have hbase :
        q + r = 0 ∨
          monomialSupport (addSym s.1 t.1) ∈ K.faces := by
      exact Or.inr (by
        rw [monomialSupport_addSym]
        simpa [S, T] using hST)
    have hrightProduct :
        insert v
            (monomialSupport (mulFaceMonomial K s t hbase).1) ∈
          K.faces := by
      simpa only [mulFaceMonomial_coe] using hright
    rw [mulVertex_single, dif_pos hvT,
      pieceMul_single_single, dif_pos (Or.inr hleft),
      pieceMul_single_single, dif_pos hbase,
      mulVertex_single, dif_pos hrightProduct,
      regradePiece_single]
    congr 1
    apply Subtype.ext
    apply Sym.ext
    simp only [regradeFaceMonomial_coe, regradeSym_coe,
      mulFaceMonomial_coe]
    change
      (s.1 : Multiset V) + (v ::ₘ (t.1 : Multiset V)) =
        v ::ₘ ((s.1 : Multiset V) + (t.1 : Multiset V))
    exact Multiset.add_cons v
      (s.1 : Multiset V) (t.1 : Multiset V)
  · by_cases hvT : insert v T ∈ K.faces
    · have hleft :
          ¬(q + (r + 1) = 0 ∨
            monomialSupport
              (addSym s.1 (consMonomial v t hvT).1) ∈ K.faces) := by
        intro h
        rcases h with hdegree | hface
        · omega
        · apply hfinal
          rw [monomialSupport_addSym,
            monomialSupport_consMonomial] at hface
          simpa [S, T, Finset.union_insert, Finset.insert_union,
            Finset.union_assoc, Finset.union_comm,
            Finset.union_left_comm] using hface
      rw [mulVertex_single, dif_pos hvT,
        pieceMul_single_single, dif_neg hleft]
      simp only [map_zero]
      by_cases hbase :
          q + r = 0 ∨ monomialSupport (addSym s.1 t.1) ∈ K.faces
      · rw [pieceMul_single_single, dif_pos hbase,
          mulVertex_single]
        have hright :
            ¬insert v
              (monomialSupport
                (mulFaceMonomial K s t hbase).1) ∈ K.faces := by
          intro hface
          apply hfinal
          simpa [S, T] using hface
        rw [dif_neg hright]
      · rw [pieceMul_single_single, dif_neg hbase, map_zero]
    · rw [mulVertex_single, dif_neg hvT, pieceMul_zero_right]
      by_cases hbase :
          q + r = 0 ∨ monomialSupport (addSym s.1 t.1) ∈ K.faces
      · rw [pieceMul_single_single, dif_pos hbase,
          mulVertex_single]
        have hright :
            ¬insert v
              (monomialSupport
                (mulFaceMonomial K s t hbase).1) ∈ K.faces := by
          intro hface
          apply hfinal
          simpa [S, T] using hface
        rw [dif_neg hright]
        simp
      · rw [pieceMul_single_single, dif_neg hbase, map_zero]
        simp

lemma regrade_pieceMul_mulVertex_right
    (K : PreAbstractSimplicialComplex V)
    {q r : ℕ} (hq : 0 < q) (v : V)
    (x : Piece K q) (y : Piece K r) :
    regradePiece K (show q + (r + 1) = (q + r) + 1 by omega)
        (pieceMul K q (r + 1) x (mulVertex K v r y)) =
      mulVertex K v (q + r) (pieceMul K q r x y) := by
  refine Finsupp.induction_linear
    (motive := fun x : Piece K q =>
      regradePiece K (show q + (r + 1) = (q + r) + 1 by omega)
          (pieceMul K q (r + 1) x (mulVertex K v r y)) =
        mulVertex K v (q + r) (pieceMul K q r x y))
    x ?_ ?_ ?_
  · simp [pieceMul_zero_left]
  · intro x₁ x₂ hx₁ hx₂
    simp only [pieceMul_add_left, map_add,
      LinearMap.add_apply]
    rw [hx₁, hx₂]
  · intro s a
    rw [show Finsupp.single s a =
      a • Finsupp.single s 1 by simp]
    simp only [pieceMul_smul_left, map_smul,
      LinearMap.smul_apply]
    congr 1
    refine Finsupp.induction_linear
      (motive := fun y : Piece K r =>
        regradePiece K
            (show q + (r + 1) = (q + r) + 1 by omega)
            (pieceMul K q (r + 1) (Finsupp.single s 1)
              (mulVertex K v r y)) =
          mulVertex K v (q + r)
            (pieceMul K q r (Finsupp.single s 1) y))
      y ?_ ?_ ?_
    · simp [pieceMul_zero_right]
    · intro y₁ y₂ hy₁ hy₂
      simp only [map_add, pieceMul_add_right,
        LinearMap.add_apply]
      rw [hy₁, hy₂]
    · intro t b
      rw [show Finsupp.single t b =
        b • Finsupp.single t 1 by simp]
      simp only [map_smul, pieceMul_smul_right]
      congr 1
      exact regrade_pieceMul_mulVertex_right_single K hq v s t

lemma regrade_pieceMul_mulLinear_right
    (K : PreAbstractSimplicialComplex V)
    {q r : ℕ} (hq : 0 < q) (c : V → ℚ)
    (x : Piece K q) (y : Piece K r) :
    regradePiece K (show q + (r + 1) = (q + r) + 1 by omega)
        (pieceMul K q (r + 1) x (mulLinear K c r y)) =
      mulLinear K c (q + r) (pieceMul K q r x y) := by
  rw [mulLinear, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, pieceMul_smul_right, map_smul,
    Finset.sum_apply]
  rw [map_sum]
  rw [mulLinear, LinearMap.sum_apply]
  simp only [Finset.sum_apply, map_smul, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro v _hv
  exact congrArg (fun z => c v • z)
    (regrade_pieceMul_mulVertex_right K hq v x y)

/-- Multiplication by the degree-one vertex basis monomial is the existing
`mulVertex` operation. -/
lemma regrade_pieceMul_vertexMonomial_left
    (K : PreAbstractSimplicialComplex V)
    (v : V) (hv : ({v} : Finset V) ∈ K.faces)
    {r : ℕ} (y : Piece K r) :
    regradePiece K (show 1 + r = r + 1 by omega)
        (pieceMul K 1 r
          (Finsupp.single (vertexMonomial K v hv) 1) y) =
      mulVertex K v r y := by
  refine Finsupp.induction_linear
    (motive := fun y : Piece K r =>
      regradePiece K (show 1 + r = r + 1 by omega)
          (pieceMul K 1 r
            (Finsupp.single (vertexMonomial K v hv) 1) y) =
        mulVertex K v r y)
    y ?_ ?_ ?_
  · simp [pieceMul_zero_right]
  · intro y₁ y₂ hy₁ hy₂
    simp only [pieceMul_add_right, map_add]
    rw [hy₁, hy₂]
  · intro t a
    rw [show Finsupp.single t a =
      a • Finsupp.single t 1 by simp]
    simp only [pieceMul_smul_right, map_smul]
    congr 1
    by_cases hface :
        insert v (monomialSupport t.1) ∈ K.faces
    · have hproduct :
          monomialSupport
              (addSym (vertexMonomial K v hv).1 t.1) ∈ K.faces := by
        simpa [Finset.singleton_union] using hface
      rw [pieceMul_single_single, dif_pos (Or.inr hproduct),
        mulVertex_single, dif_pos hface, regradePiece_single]
      congr 1
      apply Subtype.ext
      apply Sym.ext
      simp only [regradeFaceMonomial_coe, regradeSym_coe,
        mulFaceMonomial_coe]
      change
        (v ::ₘ (0 : Multiset V)) + (t.1 : Multiset V) =
          v ::ₘ (t.1 : Multiset V)
      simp
    · have hproduct :
          ¬(1 + r = 0 ∨
            monomialSupport
              (addSym (vertexMonomial K v hv).1 t.1) ∈ K.faces) := by
        intro h
        rcases h with hdegree | hprod
        · omega
        · apply hface
          simpa [Finset.singleton_union] using hprod
      rw [pieceMul_single_single, dif_neg hproduct,
        mulVertex_single, dif_neg hface]
      simp

end

end Submission.Helpers.FaceRing
