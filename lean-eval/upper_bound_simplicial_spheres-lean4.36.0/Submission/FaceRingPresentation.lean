import Submission.FaceRingQuotient
import Mathlib.Data.Finsupp.Multiset

namespace Submission.Helpers.FaceRing

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

local instance faceRingPresentationDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Vertices outside a distinguished finite face. -/
abbrev ResidualVertex (F : Finset V) := {v : V // v ∉ F}

/-- Monomials which use no vertex of the distinguished face. -/
def ResidualSym (F : Finset V) (q : ℕ) :=
  {s : Sym V q // ∀ v ∈ s, v ∉ F}

/-- Regard a monomial in the residual vertices as a monomial in all
vertices. -/
def residualSymForward (F : Finset V) {q : ℕ}
    (s : Sym (ResidualVertex F) q) : ResidualSym F q := by
  refine ⟨Sym.map Subtype.val s, ?_⟩
  intro v hv
  obtain ⟨w, _hw, rfl⟩ := Sym.mem_map.mp hv
  exact w.property

/-- Restrict a monomial known to avoid `F` to the residual vertex type. -/
def residualSymBackward (F : Finset V) {q : ℕ}
    (s : ResidualSym F q) : Sym (ResidualVertex F) q := by
  let t : Multiset (ResidualVertex F) :=
    Multiset.pmap (fun v hv => ⟨v, hv⟩) (s.1 : Multiset V)
      (fun v hv => s.2 v (Sym.mem_coe.1 hv))
  exact ⟨t, by simp [t]⟩

omit [Fintype V] [LinearOrder V] in
lemma residualSymForward_backward (F : Finset V) {q : ℕ}
    (s : ResidualSym F q) :
    residualSymForward F (residualSymBackward F s) = s := by
  apply Subtype.ext
  apply Sym.ext
  simp [residualSymForward, residualSymBackward, Multiset.map_pmap,
    Multiset.pmap_eq_map]

omit [Fintype V] [LinearOrder V] in
lemma residualSymBackward_forward (F : Finset V) {q : ℕ}
    (s : Sym (ResidualVertex F) q) :
    residualSymBackward F (residualSymForward F s) = s := by
  apply Sym.ext
  apply Multiset.map_injective Subtype.val_injective
  exact congrArg
    (fun t : ResidualSym F q => t.1.1)
    (residualSymForward_backward F (residualSymForward F s))

/-- Residual monomials can equivalently be represented in the original
vertex type together with the proof that they avoid the distinguished
face. -/
def residualSymEquiv (F : Finset V) (q : ℕ) :
    Sym (ResidualVertex F) q ≃ ResidualSym F q where
  toFun := residualSymForward F
  invFun := residualSymBackward F
  left_inv := residualSymBackward_forward F
  right_inv := residualSymForward_backward F

noncomputable instance (F : Finset V) (q : ℕ) :
    Fintype (ResidualSym F q) :=
  Fintype.ofEquiv (Sym (ResidualVertex F) q)
    (residualSymEquiv F q)

omit [LinearOrder V] in
lemma card_residualSym (F : Finset V) (q : ℕ) :
    Fintype.card (ResidualSym F q) =
      (Fintype.card (ResidualVertex F)).multichoose q := by
  calc
    Fintype.card (ResidualSym F q) =
        Fintype.card (Sym (ResidualVertex F) q) :=
      Fintype.card_congr (residualSymEquiv F q).symm
    _ = (Fintype.card (ResidualVertex F)).multichoose q :=
      Sym.card_sym_eq_multichoose (ResidualVertex F) q

/-- Coefficients of linear forms normalized on a distinguished face:
the columns on `F` form the identity matrix, while `a` specifies the
remaining columns. -/
def normalizedCoefficients (F : Finset V)
    (a : F → ResidualVertex F → ℚ) : F → V → ℚ :=
  fun i v =>
    if _hvi : v = i.1 then 1
    else if hvF : v ∈ F then 0
    else a i ⟨v, hvF⟩

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma normalizedCoefficients_pivot (F : Finset V)
    (a : F → ResidualVertex F → ℚ) (i r : F) :
    normalizedCoefficients F a i r =
      if r = i then 1 else 0 := by
  by_cases hri : r = i
  · subst r
    simp [normalizedCoefficients]
  · have hval : (r : V) ≠ i := by
      intro h
      exact hri (Subtype.ext h)
    simp [normalizedCoefficients, hval, r.property, hri]

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma normalizedCoefficients_residual (F : Finset V)
    (a : F → ResidualVertex F → ℚ) (i : F) (v : ResidualVertex F) :
    normalizedCoefficients F a i v = a i v := by
  have hne : (v : V) ≠ i := by
    intro h
    exact v.property (h.symm ▸ i.property)
  simp [normalizedCoefficients, hne, v.property]

/-- Send a residual monomial to the corresponding face-ring monomial,
or to zero when its support is a nonface. -/
noncomputable def residualPieceMap (K : PreAbstractSimplicialComplex V)
    (F : Finset V) (q : ℕ) :
    (Sym (ResidualVertex F) q →₀ ℚ) →ₗ[ℚ] Piece K q :=
  Finsupp.lift _ _ _ fun s =>
    let t : Sym V q := (residualSymForward F s).1
    if h : q = 0 ∨ monomialSupport t ∈ K.faces then
      Finsupp.single (⟨t, h⟩ : FaceMonomial K q) 1
    else 0

omit [Fintype V] [LinearOrder V] in
lemma residualPieceMap_single (K : PreAbstractSimplicialComplex V)
    (F : Finset V) {q : ℕ} (s : Sym (ResidualVertex F) q) :
    residualPieceMap K F q (Finsupp.single s 1) =
      let t : Sym V q := (residualSymForward F s).1
      if h : q = 0 ∨ monomialSupport t ∈ K.faces then
        Finsupp.single (⟨t, h⟩ : FaceMonomial K q) 1
      else 0 := by
  rw [residualPieceMap, Finsupp.lift_apply]
  simp only [Finsupp.sum_single_index, zero_smul, one_smul]
  by_cases h : q = 0 ∨
      monomialSupport (residualSymForward F s).1 ∈ K.faces
  · simp only [dif_pos h]
    apply congrArg (fun z : FaceMonomial K q => Finsupp.single z 1)
    apply Subtype.ext
    rfl
  · simp only [dif_neg h]
    rfl

/-- The degree-`q + 1` presentation of the normalized Artinian quotient
by monomials in the residual vertices. -/
noncomputable def normalizedQuotientPresentation
    (K : PreAbstractSimplicialComplex V) (F : Finset V)
    (a : F → ResidualVertex F → ℚ) (q : ℕ) :
    (Sym (ResidualVertex F) (q + 1) →₀ ℚ) →ₗ[ℚ]
      ArtinianPiece K (normalizedCoefficients F a) q :=
  (Submodule.mkQ (linearRelations K (normalizedCoefficients F a) q)).comp
    (residualPieceMap K F (q + 1))

/-- Number of occurrences of distinguished-face vertices in a monomial. -/
def pivotCount (F : Finset V) {q : ℕ} (s : Sym V q) : ℕ :=
  ((s : Multiset V).filter (· ∈ F)).card

omit [Fintype V] [LinearOrder V] in
lemma exists_pivot_of_pivotCount_pos (F : Finset V) {q : ℕ}
    (s : Sym V q) (hpos : 0 < pivotCount F s) :
    ∃ i : F, (i : V) ∈ s := by
  obtain ⟨v, hv⟩ :=
    Multiset.card_pos_iff_exists_mem.mp hpos
  have hv' := Multiset.mem_filter.mp hv
  exact ⟨⟨v, hv'.2⟩, hv'.1⟩

omit [Fintype V] [LinearOrder V] in
lemma pivotCount_cons_pivot (F : Finset V) (i : F)
    {q : ℕ} (s : Sym V q) :
    pivotCount F ((i : V) ::ₛ s) = pivotCount F s + 1 := by
  change
    ((Multiset.cons (i : V) (s : Multiset V)).filter (· ∈ F)).card =
      ((s : Multiset V).filter (· ∈ F)).card + 1
  rw [Multiset.filter_cons_of_pos _ i.property]
  simp

omit [Fintype V] [LinearOrder V] in
lemma pivotCount_cons_residual (F : Finset V) (v : ResidualVertex F)
    {q : ℕ} (s : Sym V q) :
    pivotCount F ((v : V) ::ₛ s) = pivotCount F s := by
  change
    ((Multiset.cons (v : V) (s : Multiset V)).filter (· ∈ F)).card =
      ((s : Multiset V).filter (· ∈ F)).card
  rw [Multiset.filter_cons_of_neg _ v.property]

omit [Fintype V] [LinearOrder V] in
lemma pivotCount_erase_add_one (F : Finset V) (i : F)
    {q : ℕ} (s : Sym V (q + 1)) (hi : (i : V) ∈ s) :
    pivotCount F (s.erase i hi) + 1 = pivotCount F s := by
  have hs := congrArg (pivotCount F) (Sym.cons_erase hi)
  rw [pivotCount_cons_pivot] at hs
  exact hs

/-- Erasing one vertex from a positive-degree face monomial again gives
a face monomial (or the unit in degree zero). -/
def eraseFaceMonomial
    (K : PreAbstractSimplicialComplex V) {q : ℕ}
    (s : FaceMonomial K (q + 1)) (v : V) (hv : v ∈ s.1) :
    FaceMonomial K q := by
  let t : Sym V q := s.1.erase v hv
  refine ⟨t, ?_⟩
  by_cases hq : q = 0
  · exact Or.inl hq
  · right
    have hsface : monomialSupport s.1 ∈ K.faces :=
      s.2.resolve_left (by omega)
    apply (K.isRelLowerSet_faces hsface).2
    · intro w hw
      apply mem_monomialSupport.mpr
      exact Multiset.mem_of_mem_erase
        (mem_monomialSupport.mp hw)
    · rw [Finset.nonempty_iff_ne_empty]
      intro ht
      have hcard : (t : Multiset V).card = q := t.property
      have : (t : Multiset V) = 0 := by
        rw [← Multiset.toFinset_eq_empty]
        exact ht
      rw [this] at hcard
      exact hq hcard.symm

omit [LinearOrder V] in
lemma mulLinear_normalized_single
    (K : PreAbstractSimplicialComplex V) (F : Finset V)
    (a : F → ResidualVertex F → ℚ) (i : F) (q : ℕ)
    (s : FaceMonomial K q) :
    mulLinear K (normalizedCoefficients F a i) q
        (Finsupp.single s 1) =
      mulVertex K i q (Finsupp.single s 1) +
        ∑ v : ResidualVertex F,
          a i v • mulVertex K v q (Finsupp.single s 1) := by
  rw [mulLinear]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : V => v ∈ F)]
  congr 1
  · simp only [normalizedCoefficients_pivot]
    simp
  · simp only [normalizedCoefficients_residual]

omit [LinearOrder V] in
lemma mkQ_single_eq_neg_residual_sum
    (K : PreAbstractSimplicialComplex V) (F : Finset V)
    (a : F → ResidualVertex F → ℚ) (q : ℕ)
    (s : FaceMonomial K (q + 1)) (i : F) (hi : (i : V) ∈ s.1) :
    Submodule.mkQ (linearRelations K (normalizedCoefficients F a) q)
        (Finsupp.single s 1) =
      -∑ v : ResidualVertex F,
        a i v •
          Submodule.mkQ (linearRelations K (normalizedCoefficients F a) q)
            (mulVertex K v q
              (Finsupp.single (eraseFaceMonomial K s i hi) 1)) := by
  let p : FaceMonomial K q := eraseFaceMonomial K s i hi
  have hsface : monomialSupport s.1 ∈ K.faces :=
    s.2.resolve_left (by omega)
  have hface :
      insert (i : V) (monomialSupport p.1) ∈ K.faces := by
    have hsym : (i : V) ::ₛ p.1 = s.1 := by
      exact Sym.cons_erase hi
    rw [← hsym] at hsface
    simpa only [monomialSupport_cons] using hsface
  have hpivot :
      mulVertex K i q (Finsupp.single p 1) =
        Finsupp.single s 1 := by
    rw [mulVertex_single, dif_pos hface]
    congr 1
    apply Subtype.ext
    exact Sym.cons_erase hi
  have hrel :=
    mkQ_mulLinear K (normalizedCoefficients F a) q i
      (Finsupp.single p 1)
  rw [mulLinear_normalized_single, map_add, hpivot, map_sum] at hrel
  simp only [map_smul] at hrel
  rw [eq_neg_iff_add_eq_zero]
  simpa only [p] using hrel

omit [LinearOrder V] in
/-- Every face-ring monomial class in a normalized quotient is represented
by a linear combination of monomials in the residual vertices. -/
lemma mkQ_single_mem_range_normalizedQuotientPresentation
    (K : PreAbstractSimplicialComplex V) (F : Finset V)
    (a : F → ResidualVertex F → ℚ) (q : ℕ)
    (s : FaceMonomial K (q + 1)) :
    Submodule.mkQ (linearRelations K (normalizedCoefficients F a) q)
        (Finsupp.single s 1) ∈
      LinearMap.range (normalizedQuotientPresentation K F a q) := by
  let P := fun s : FaceMonomial K (q + 1) =>
    Submodule.mkQ (linearRelations K (normalizedCoefficients F a) q)
        (Finsupp.single s 1) ∈
      LinearMap.range (normalizedQuotientPresentation K F a q)
  have hmain :
      ∀ n : ℕ, ∀ s : FaceMonomial K (q + 1),
        pivotCount F s.1 = n → P s := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro s hs
        by_cases hn : n = 0
        · have hpivot : pivotCount F s.1 = 0 := hs.trans hn
          have hfilter :
              ((s.1 : Multiset V).filter (· ∈ F)) = 0 := by
            apply Multiset.card_eq_zero.mp
            exact hpivot
          have havoid : ∀ v ∈ s.1, v ∉ F := by
            exact Multiset.filter_eq_nil.mp hfilter
          let sr : ResidualSym F (q + 1) := ⟨s.1, havoid⟩
          let t : Sym (ResidualVertex F) (q + 1) :=
            residualSymBackward F sr
          refine ⟨Finsupp.single t 1, ?_⟩
          rw [normalizedQuotientPresentation, LinearMap.comp_apply,
            residualPieceMap_single]
          have ht : (residualSymForward F t).1 = s.1 := by
            exact congrArg Subtype.val (residualSymForward_backward F sr)
          dsimp only
          rw [dif_pos]
          · congr 2
            apply Subtype.ext
            exact ht
          · rw [ht]
            exact s.2
        · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
          obtain ⟨i, hi⟩ :=
            exists_pivot_of_pivotCount_pos F s.1 (hs.symm ▸ hnpos)
          let p : FaceMonomial K q := eraseFaceMonomial K s i hi
          have hpivot :
              pivotCount F p.1 + 1 = pivotCount F s.1 :=
            pivotCount_erase_add_one F i s.1 hi
          dsimp only [P]
          rw [mkQ_single_eq_neg_residual_sum K F a q s i hi]
          apply Submodule.neg_mem
          apply Submodule.sum_mem
          intro v _
          apply Submodule.smul_mem
          rw [mulVertex_single]
          by_cases hface :
              insert (v : V) (monomialSupport p.1) ∈ K.faces
          · rw [dif_pos hface]
            let t : FaceMonomial K (q + 1) := consMonomial v p hface
            change P t
            apply ih (pivotCount F t.1)
            · have htcount :
                  pivotCount F t.1 = pivotCount F p.1 :=
                pivotCount_cons_residual F v p.1
              have hp_lt : pivotCount F p.1 < n := by
                rw [hs] at hpivot
                omega
              exact htcount.trans_lt hp_lt
            · rfl
          · rw [dif_neg hface]
            exact Submodule.zero_mem _
  exact hmain (pivotCount F s.1) s rfl

omit [LinearOrder V] in
/-- The normalized quotient is generated in each positive degree by the
monomials in the residual vertices. -/
lemma normalizedQuotientPresentation_surjective
    (K : PreAbstractSimplicialComplex V) (F : Finset V)
    (a : F → ResidualVertex F → ℚ) (q : ℕ) :
    Function.Surjective (normalizedQuotientPresentation K F a q) := by
  intro z
  obtain ⟨x, rfl⟩ :=
    Submodule.mkQ_surjective
      (linearRelations K (normalizedCoefficients F a) q) z
  refine Finsupp.induction_linear
    (motive := fun x : Piece K (q + 1) =>
      ∃ y, normalizedQuotientPresentation K F a q y =
        Submodule.mkQ
          (linearRelations K (normalizedCoefficients F a) q) x)
    x ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · rintro x y ⟨x', hx'⟩ ⟨y', hy'⟩
    exact ⟨x' + y', by simp [hx', hy']⟩
  · intro s r
    obtain ⟨y, hy⟩ :=
      mkQ_single_mem_range_normalizedQuotientPresentation K F a q s
    refine ⟨r • y, ?_⟩
    calc
      normalizedQuotientPresentation K F a q (r • y) =
          r • normalizedQuotientPresentation K F a q y := by
        rw [map_smul]
      _ = r • Submodule.mkQ
          (linearRelations K (normalizedCoefficients F a) q)
          (Finsupp.single s 1) := congrArg (r • ·) hy
      _ = Submodule.mkQ
          (linearRelations K (normalizedCoefficients F a) q)
          (r • Finsupp.single s 1) := by rw [map_smul]
      _ = Submodule.mkQ
          (linearRelations K (normalizedCoefficients F a) q)
          (Finsupp.single s r) := by simp

omit [LinearOrder V] in
/-- Dimension bound supplied by the residual-monomial presentation. -/
lemma finrank_artinianPiece_le_residual_multichoose
    (K : PreAbstractSimplicialComplex V) (F : Finset V)
    (a : F → ResidualVertex F → ℚ) (q : ℕ) :
    Module.finrank ℚ
        (ArtinianPiece K (normalizedCoefficients F a) q) ≤
      (Fintype.card (ResidualVertex F)).multichoose (q + 1) := by
  calc
    Module.finrank ℚ
        (ArtinianPiece K (normalizedCoefficients F a) q) ≤
        Module.finrank ℚ
          (Sym (ResidualVertex F) (q + 1) →₀ ℚ) :=
      LinearMap.finrank_le_finrank_of_surjective
        (normalizedQuotientPresentation_surjective K F a q)
    _ = Fintype.card (Sym (ResidualVertex F) (q + 1)) := by
      rw [Module.finrank_finsupp_self]
    _ = (Fintype.card (ResidualVertex F)).multichoose (q + 1) :=
      Sym.card_sym_eq_multichoose (ResidualVertex F) (q + 1)

omit [LinearOrder V] in
lemma card_residualVertex (F : Finset V) :
    Fintype.card (ResidualVertex F) = Fintype.card V - F.card := by
  simp

end

end Submission.Helpers.FaceRing
