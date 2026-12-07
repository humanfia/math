import ChallengeDeps
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Vector

namespace Submission.Helpers.FaceRing

noncomputable section

variable {V : Type*} [LinearOrder V]

local instance faceRingDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The support of a homogeneous commutative monomial. -/
def monomialSupport {q : ℕ} (s : Sym V q) : Finset V :=
  (s : Multiset V).toFinset

omit [LinearOrder V] in
@[simp]
lemma mem_monomialSupport {q : ℕ} {s : Sym V q} {v : V} :
    v ∈ monomialSupport s ↔ v ∈ s := by
  simp [monomialSupport]

omit [LinearOrder V] in
@[simp]
lemma monomialSupport_nil :
    monomialSupport (Sym.nil : Sym V 0) = ∅ := by
  simp [monomialSupport]

omit [LinearOrder V] in
@[simp]
lemma monomialSupport_cons {q : ℕ} (v : V) (s : Sym V q) :
    monomialSupport (v ::ₛ s) = insert v (monomialSupport s) := by
  ext w
  simp [monomialSupport]

/-- Degree-`q` monomials whose support is a face of `K`.  Degree zero
contains the unit even though `PreAbstractSimplicialComplex.faces` stores
only nonempty faces. -/
def FaceMonomial (K : PreAbstractSimplicialComplex V) (q : ℕ) :=
  {s : Sym V q // q = 0 ∨ monomialSupport s ∈ K.faces}

noncomputable instance [Fintype V]
    (K : PreAbstractSimplicialComplex V) (q : ℕ) :
    Fintype (FaceMonomial K q) := by
  letI : Fintype (Sym V q) := Sym.instFintype
  exact Fintype.subtype
    (Finset.univ.filter fun s : Sym V q =>
      q = 0 ∨ monomialSupport s ∈ K.faces)
    (by simp)

abbrev Piece (K : PreAbstractSimplicialComplex V) (q : ℕ) :=
  FaceMonomial K q →₀ ℚ

omit [LinearOrder V] in
@[simp]
lemma finrank_piece [Fintype V]
    (K : PreAbstractSimplicialComplex V) (q : ℕ) :
    Module.finrank ℚ (Piece K q) = Fintype.card (FaceMonomial K q) := by
  rw [Module.finrank_finsupp_self]

def unitMonomial (K : PreAbstractSimplicialComplex V) :
    FaceMonomial K 0 :=
  ⟨Sym.nil, Or.inl rfl⟩

omit [LinearOrder V] in
@[simp]
lemma monomialSupport_unitMonomial
    (K : PreAbstractSimplicialComplex V) :
    monomialSupport (unitMonomial K).1 = ∅ := by
  change monomialSupport (Sym.nil : Sym V 0) = ∅
  exact monomialSupport_nil

omit [LinearOrder V] in
lemma faceMonomial_zero_eq (K : PreAbstractSimplicialComplex V)
    (s : FaceMonomial K 0) :
    s = unitMonomial K := by
  apply Subtype.ext
  exact Sym.eq_nil_of_card_zero s.1

noncomputable instance (K : PreAbstractSimplicialComplex V) :
    Unique (FaceMonomial K 0) where
  default := unitMonomial K
  uniq := faceMonomial_zero_eq K

omit [LinearOrder V] in
@[simp]
lemma finrank_piece_zero [Fintype V] (K : PreAbstractSimplicialComplex V) :
    Module.finrank ℚ (Piece K 0) = 1 := by
  rw [Module.finrank_finsupp_self, Fintype.card_unique]

/-- Insert a variable when the enlarged support is still a face. -/
def consMonomial {K : PreAbstractSimplicialComplex V} {q : ℕ}
    (v : V) (s : FaceMonomial K q)
    (hface : insert v (monomialSupport s.1) ∈ K.faces) :
    FaceMonomial K (q + 1) :=
  ⟨v ::ₛ s.1, Or.inr (by simpa using hface)⟩

/-- The degree-one monomial belonging to an active vertex. -/
def vertexMonomial (K : PreAbstractSimplicialComplex V)
    (v : V) (hv : ({v} : Finset V) ∈ K.faces) :
    FaceMonomial K 1 :=
  consMonomial v (unitMonomial K) (by simpa using hv)

omit [LinearOrder V] in
@[simp]
lemma monomialSupport_vertexMonomial
    (K : PreAbstractSimplicialComplex V)
    (v : V) (hv : ({v} : Finset V) ∈ K.faces) :
    monomialSupport (vertexMonomial K v hv).1 = {v} := by
  change monomialSupport (v ::ₛ (Sym.nil : Sym V 0)) = {v}
  simp

/-- Multiplication by one vertex variable on the degreewise face ring.
Nonfaces are sent to zero. -/
noncomputable def mulVertex (K : PreAbstractSimplicialComplex V)
    (v : V) (q : ℕ) :
    Piece K q →ₗ[ℚ] Piece K (q + 1) :=
  Finsupp.lift _ _ _ fun s =>
    if h : insert v (monomialSupport s.1) ∈ K.faces then
      Finsupp.single (consMonomial v s h) 1
    else 0

omit [LinearOrder V] in
lemma mulVertex_single (K : PreAbstractSimplicialComplex V)
    (v : V) {q : ℕ} (s : FaceMonomial K q) :
    mulVertex K v q (Finsupp.single s 1) =
      if h : insert v (monomialSupport s.1) ∈ K.faces then
        Finsupp.single (consMonomial v s h) 1
      else 0 := by
  simp [mulVertex]

omit [LinearOrder V] in
lemma mulVertex_unit_coeff [Fintype V]
    (K : PreAbstractSimplicialComplex V)
    (w v : V) (hv : ({v} : Finset V) ∈ K.faces) :
    mulVertex K w 0 (Finsupp.single (unitMonomial K) 1)
        (vertexMonomial K v hv) =
      if w = v then 1 else 0 := by
  rw [mulVertex_single]
  by_cases hw : ({w} : Finset V) ∈ K.faces
  · rw [dif_pos (by simpa using hw)]
    by_cases hwv : w = v
    · subst w
      simp [vertexMonomial]
    · have hmonomial :
          consMonomial w (unitMonomial K) (by simpa using hw) ≠
            vertexMonomial K v hv := by
        intro h
        apply hwv
        have hs := congrArg
          (fun m : FaceMonomial K 1 => monomialSupport m.1) h
        change monomialSupport (w ::ₛ (Sym.nil : Sym V 0)) =
          monomialSupport (v ::ₛ (Sym.nil : Sym V 0)) at hs
        simpa using hs
      simp [hwv, hmonomial]
  · rw [dif_neg (by simpa using hw)]
    have hwv : w ≠ v := by
      intro h
      exact hw (h.symm ▸ hv)
    simp [hwv]

omit [LinearOrder V] in
/-- The face-ring vertex multiplications commute. -/
lemma mulVertex_comm (K : PreAbstractSimplicialComplex V)
    (v w : V) (q : ℕ) :
    (mulVertex K v (q + 1)).comp (mulVertex K w q) =
      (mulVertex K w (q + 1)).comp (mulVertex K v q) := by
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hfinal :
      insert v (insert w (monomialSupport s.1)) ∈ K.faces
  · have hw : insert w (monomialSupport s.1) ∈ K.faces := by
      apply (K.isRelLowerSet_faces hfinal).2
      · exact Finset.subset_insert _ _
      · exact Finset.insert_nonempty _ _
    have hv : insert v (monomialSupport s.1) ∈ K.faces := by
      apply (K.isRelLowerSet_faces hfinal).2
      · intro x hx
        simp only [Finset.mem_insert] at hx ⊢
        exact hx.elim Or.inl (fun hx' => Or.inr (Or.inr hx'))
      · exact Finset.insert_nonempty _ _
    have hvw : insert v (monomialSupport (consMonomial w s hw).1) ∈ K.faces := by
      change insert v (monomialSupport (w ::ₛ s.1)) ∈ K.faces
      simpa [Finset.insert_comm] using hfinal
    have hwv : insert w (monomialSupport (consMonomial v s hv).1) ∈ K.faces := by
      change insert w (monomialSupport (v ::ₛ s.1)) ∈ K.faces
      simpa [Finset.insert_comm] using hfinal
    rw [mulVertex_single K w s, dif_pos hw,
      mulVertex_single K v (consMonomial w s hw), dif_pos hvw,
      mulVertex_single K v s, dif_pos hv,
      mulVertex_single K w (consMonomial v s hv), dif_pos hwv]
    congr 1
    apply Subtype.ext
    exact Sym.cons_swap v w s.1
  · have hleft :
        ¬insert v (monomialSupport (w ::ₛ s.1)) ∈ K.faces := by
      simpa [Finset.insert_comm] using hfinal
    have hright :
        ¬insert w (monomialSupport (v ::ₛ s.1)) ∈ K.faces := by
      simpa [Finset.insert_comm] using hfinal
    by_cases hw : insert w (monomialSupport s.1) ∈ K.faces
    · have hleft' :
          ¬insert v (monomialSupport (consMonomial w s hw).1) ∈ K.faces :=
        hleft
      rw [mulVertex_single K w s, dif_pos hw,
        mulVertex_single K v (consMonomial w s hw), dif_neg hleft']
      by_cases hv : insert v (monomialSupport s.1) ∈ K.faces
      · have hright' :
            ¬insert w (monomialSupport (consMonomial v s hv).1) ∈ K.faces :=
          hright
        rw [mulVertex_single K v s, dif_pos hv,
          mulVertex_single K w (consMonomial v s hv), dif_neg hright']
      · rw [mulVertex_single K v s, dif_neg hv, map_zero]
    · by_cases hv : insert v (monomialSupport s.1) ∈ K.faces
      · have hright' :
            ¬insert w (monomialSupport (consMonomial v s hv).1) ∈ K.faces :=
          hright
        rw [mulVertex_single K w s, dif_neg hw, map_zero,
          mulVertex_single K v s, dif_pos hv,
          mulVertex_single K w (consMonomial v s hv), dif_neg hright']
      · rw [mulVertex_single K w s, dif_neg hw, map_zero,
          mulVertex_single K v s, dif_neg hv, map_zero]

end

end Submission.Helpers.FaceRing
