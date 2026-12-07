import Submission.ReisnerDeletion
import Submission.FaceRingKoszul
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Submission.Helpers.FaceRing

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

local instance coordinateKoszulPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Exactness of a finite-dimensional chain segment is preserved by
dualization, with the arrows reversed. -/
lemma range_dualMap_eq_ker_dualMap_of_exact
    {A B C : Type*}
    [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C]
    [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    [FiniteDimensional ℚ C]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C)
    (hexact : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range g.dualMap = LinearMap.ker f.dualMap := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range, hexact]

omit [Fintype V] in
/-- Vanishing augmented homology says precisely that every augmented cycle
is an augmented boundary. -/
lemma range_boundary_eq_augCycles_of_subsingleton
    (K : PreAbstractSimplicialComplex V) (n : ℕ)
    (hzero : Subsingleton
      (DehnSommerville.FinitePolyhedron.AugHomology K n)) :
    LinearMap.range
        (CarrierProto.boundary K n) =
      DehnSommerville.FinitePolyhedron.augCycles K n := by
  apply le_antisymm
  · exact
      DehnSommerville.FinitePolyhedron.augBoundaries_le_cycles K n
  · intro x hx
    exact
      DehnSommerville.FinitePolyhedron.exists_boundary_of_augHomology_eq_zero
        n x hx (fun z => hzero.elim z 0)

omit [Fintype V] in
/-- In positive augmented degree, the preceding statement is ordinary
exactness of consecutive boundary maps. -/
lemma range_boundary_eq_ker_boundary_of_subsingleton
    (K : PreAbstractSimplicialComplex V) (n : ℕ)
    (hzero : Subsingleton
      (DehnSommerville.FinitePolyhedron.AugHomology K (n + 1))) :
    LinearMap.range
        (CarrierProto.boundary K (n + 1)) =
      LinearMap.ker
        (CarrierProto.boundary K n) := by
  simpa [DehnSommerville.FinitePolyhedron.augCycles] using
    range_boundary_eq_augCycles_of_subsingleton K (n + 1) hzero

/-- The full family of coordinate linear forms, indexed by the vertices. -/
def coordinateCoefficients : V → V → ℚ :=
  fun i v => if i = v then 1 else 0

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma coordinateCoefficients_apply (i v : V) :
    coordinateCoefficients i v = if i = v then 1 else 0 :=
  rfl

omit [LinearOrder V] in
/-- A coordinate linear form acts by multiplication with its corresponding
vertex variable. -/
lemma mulLinear_coordinateCoefficients
    (K : PreAbstractSimplicialComplex V) (i : V) (q : ℕ) :
    mulLinear K (coordinateCoefficients i) q =
      mulVertex K i q := by
  rw [mulLinear]
  classical
  rw [Finset.sum_eq_single i]
  · simp [coordinateCoefficients]
  · intro j _hj hji
    have hij : i ≠ j := hji.symm
    simp [coordinateCoefficients, hij]
  · simp

omit [Fintype V] [LinearOrder V] in
/-- Coefficient formula for multiplication by one vertex.  A target
monomial has a unique predecessor, obtained by erasing one occurrence of
that vertex. -/
lemma mulVertex_apply
    (K : PreAbstractSimplicialComplex V) (v : V) (q : ℕ)
    (x : Piece K q) (t : FaceMonomial K (q + 1)) :
    mulVertex K v q x t =
      if hv : v ∈ t.1 then
        x (eraseFaceMonomial K t v hv)
      else 0 := by
  refine Finsupp.induction_linear
    (motive := fun x : Piece K q =>
      mulVertex K v q x t =
        if hv : v ∈ t.1 then
          x (eraseFaceMonomial K t v hv)
        else 0) x ?_ ?_ ?_
  · simp
  · intro y z hy hz
    rw [map_add, Finsupp.add_apply, hy, hz]
    split_ifs <;> simp
  · intro s a
    rw [show Finsupp.single s a =
      a • Finsupp.single s 1 by simp, map_smul,
      Finsupp.smul_apply, mulVertex_single]
    by_cases ht : v ∈ t.1
    · rw [dif_pos ht]
      by_cases hs :
          insert v (monomialSupport s.1) ∈ K.faces
      · rw [dif_pos hs]
        let u : FaceMonomial K (q + 1) :=
          consMonomial v s hs
        have heq :
            u = t ↔ s = eraseFaceMonomial K t v ht := by
          constructor
          · intro hut
            apply Subtype.ext
            have hsym := congrArg
              (fun m : FaceMonomial K (q + 1) => m.1) hut
            change v ::ₛ s.1 = t.1 at hsym
            apply Sym.ext
            apply (Multiset.cons_inj_right v).mp
            exact congrArg
              (fun z : Sym V (q + 1) => (z : Multiset V))
              (hsym.trans (Sym.cons_erase ht).symm)
          · intro hst
            subst s
            apply Subtype.ext
            exact Sym.cons_erase ht
        simp only [Finsupp.smul_apply, Finsupp.single_apply]
        by_cases hut : u = t
        · rw [if_pos hut, if_pos (heq.mp hut)]
        · rw [if_neg hut, if_neg (fun h => hut (heq.mpr h))]
      · rw [dif_neg hs]
        have hne : s ≠ eraseFaceMonomial K t v ht := by
          intro h
          apply hs
          subst s
          have htface : monomialSupport t.1 ∈ K.faces :=
            t.2.resolve_left (by omega)
          have hsupp :
              insert v
                  (monomialSupport
                    (eraseFaceMonomial K t v ht).1) =
                monomialSupport t.1 := by
            calc
              insert v
                  (monomialSupport
                    (eraseFaceMonomial K t v ht).1) =
                  monomialSupport
                    (v ::ₛ (eraseFaceMonomial K t v ht).1) := by
                rw [monomialSupport_cons]
              _ = monomialSupport t.1 := by
                apply congrArg monomialSupport
                exact Sym.cons_erase ht
          rw [hsupp]
          exact htface
        simp only [Finsupp.smul_apply, Finsupp.zero_apply, smul_zero,
          Finsupp.single_apply, if_neg hne]
    · rw [dif_neg ht]
      by_cases hs :
          insert v (monomialSupport s.1) ∈ K.faces
      · rw [dif_pos hs]
        have hne : consMonomial v s hs ≠ t := by
          intro h
          apply ht
          have hsym :
              v ::ₛ s.1 = t.1 :=
            congrArg Subtype.val h
          rw [← hsym]
          exact Sym.mem_cons_self v s.1
        simp [hne]
      · rw [dif_neg hs]
        simp only [Finsupp.zero_apply, smul_zero]

omit [Fintype V] [LinearOrder V] in
/-- Regard a wedge index as the squarefree symmetric monomial formed by
its vertices. -/
def wedgeSym {p : ℕ} (I : Set.powersetCard V p) : Sym V p :=
  ⟨(I : Finset V).1, by
    change (I : Finset V).card = p
    exact I.2⟩

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma wedgeSym_coe {p : ℕ} (I : Set.powersetCard V p) :
    (wedgeSym I : Multiset V) = (I : Finset V).1 :=
  rfl

/-- The multidegree of a Koszul basis coordinate is the sum of its ring
monomial and the squarefree monomial represented by its wedge index. -/
def koszulMultidegree
    {K : PreAbstractSimplicialComplex V}
    {q p : ℕ} (hpq : p ≤ q)
    (I : Set.powersetCard V p)
    (m : FaceMonomial K (q - p)) : Sym V q :=
  ⟨(wedgeSym I : Multiset V) + (m.1 : Multiset V), by
    rw [Multiset.card_add, Sym.card_coe, Sym.card_coe]
    omega⟩

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma koszulMultidegree_coe {q p : ℕ} (hpq : p ≤ q)
    {K : PreAbstractSimplicialComplex V}
    (I : Set.powersetCard V p)
    (m : FaceMonomial K (q - p)) :
    (koszulMultidegree hpq I m : Multiset V) =
      (I : Finset V).1 + (m.1 : Multiset V) :=
  rfl

omit [Fintype V] [LinearOrder V] in
lemma faceMonomial_transport_coe
    {K : PreAbstractSimplicialComplex V} {n m : ℕ}
    (h : n = m) (x : FaceMonomial K n) :
    ((h ▸ x : FaceMonomial K m).1 : Multiset V) =
      (x.1 : Multiset V) := by
  subst m
  rfl

omit [Fintype V] in
lemma wedgeSym_insertWedgeIndex {p : ℕ}
    (J : Set.powersetCard V p) (i : V)
    (hi : i ∉ (J : Finset V)) :
    (wedgeSym (insertWedgeIndex J i hi) : Multiset V) =
      i ::ₘ (wedgeSym J : Multiset V) := by
  have hfin :
      (insertWedgeIndex J i hi : Finset V) =
        insert i (J : Finset V) := by
    ext w
    simp [insertWedgeIndex]
  change (insertWedgeIndex J i hi : Finset V).1 =
    i ::ₘ (J : Finset V).1
  rw [hfin, Finset.insert_val_of_notMem hi]

omit [Fintype V] in
/-- Coordinate Koszul multiplication preserves the combined multidegree:
moving `i` out of the wedge and multiplying the ring monomial by `i`
leaves the total multiset unchanged. -/
lemma koszulMultidegree_cons_eraseWedge
    {K : PreAbstractSimplicialComplex V}
    {q p : ℕ} (hpq : p + 1 ≤ q)
    (J : Set.powersetCard V p) (i : V)
    (hi : i ∉ (J : Finset V))
    (m : FaceMonomial K (q - (p + 1)))
    (hface : insert i (monomialSupport m.1) ∈ K.faces) :
    koszulMultidegree (K := K) (by omega) J
        ((show q - (p + 1) + 1 = q - p by omega) ▸
          consMonomial i m hface) =
      koszulMultidegree (K := K) hpq
        (insertWedgeIndex J i hi) m := by
  apply Sym.ext
  rw [koszulMultidegree_coe, koszulMultidegree_coe,
    faceMonomial_transport_coe]
  change
    (wedgeSym J : Multiset V) +
        (i ::ₘ (m.1 : Multiset V)) =
      (wedgeSym (insertWedgeIndex J i hi) : Multiset V) +
        (m.1 : Multiset V)
  rw [wedgeSym_insertWedgeIndex]
  exact (Multiset.add_cons i _ _).trans
    (Multiset.cons_add i _ _).symm

/-- Project one degreewise Koszul term to a fixed combined multidegree. -/
def koszulMultidegreeProjection
    (K : PreAbstractSimplicialComplex V) (q p : ℕ)
    (hpq : p ≤ q) (α : Sym V q) :
    KoszulTerm (ι := V) K q p →ₗ[ℚ]
      KoszulTerm (ι := V) K q p where
  toFun x I :=
    (x I).filter (fun m => koszulMultidegree hpq I m = α)
  map_add' x y := by
    funext I
    exact Finsupp.filter_add
  map_smul' a x := by
    funext I
    ext m
    simp only [Finsupp.filter_apply, Pi.smul_apply,
      Finsupp.smul_apply]
    split_ifs <;> simp

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma koszulMultidegreeProjection_apply
    (K : PreAbstractSimplicialComplex V) (q p : ℕ)
    (hpq : p ≤ q) (α : Sym V q)
    (x : KoszulTerm (ι := V) K q p)
    (I : Set.powersetCard V p)
    (m : FaceMonomial K (q - p)) :
    koszulMultidegreeProjection K q p hpq α x I m =
      if koszulMultidegree hpq I m = α then x I m else 0 :=
  rfl

omit [LinearOrder V] in
/-- Every degreewise Koszul term is the finite sum of its multidegree
components. -/
lemma sum_koszulMultidegreeProjection
    (K : PreAbstractSimplicialComplex V) (q p : ℕ)
    (hpq : p ≤ q) (x : KoszulTerm (ι := V) K q p) :
    (∑ α : Sym V q,
        koszulMultidegreeProjection K q p hpq α x) = x := by
  funext I
  ext m
  simp [koszulMultidegreeProjection_apply]

end

end Submission.Helpers.FaceRing
