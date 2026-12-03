import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_finite_signature

noncomputable section

open LinearMap

variable {V W L : Type*}
  [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
  [AddCommGroup L] [Module ℝ L]

/-- The integer signature of the quadratic form of an ordinary real pairing. -/
def realSignature (B : LinearMap.BilinForm ℝ V) : ℤ :=
  (sigPos B.toQuadraticMap : ℤ) - (sigNeg B.toQuadraticMap : ℤ)

theorem realSignature_isometry
    {B : LinearMap.BilinForm ℝ V} {C : LinearMap.BilinForm ℝ W}
    (e : V ≃ₗ[ℝ] W) (he : ∀ x y, C (e x) (e y) = B x y) :
    realSignature B = realSignature C := by
  let q : QuadraticMap.IsometryEquiv B.toQuadraticMap C.toQuadraticMap :=
    { e with map_app' := fun x => he x x }
  have hq : QuadraticMap.Equivalent B.toQuadraticMap C.toQuadraticMap := ⟨q⟩
  unfold realSignature
  rw [hq.sigPos_eq, hq.sigNeg_eq]

theorem realSignature_neg (B : LinearMap.BilinForm ℝ V) :
    realSignature (-B) = -realSignature B := by
  have hq : (-B).toQuadraticMap = -B.toQuadraticMap := by ext; rfl
  unfold realSignature
  rw [hq, sigPos_neg, sigNeg_neg]
  omega

theorem pairing_radical_eq_bot
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (hn : B.Nondegenerate) :
    B.toQuadraticMap.radical = ⊥ := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  rw [QuadraticMap.radical_eq_ker_associated,
    QuadraticMap.associated_left_inverse ℝ hB.eq]
  exact hn.ker_eq_bot

theorem pairing_indices_add [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (hn : B.Nondegenerate) :
    sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = Module.finrank ℝ V := by
  have hr := pairing_radical_eq_bot B hB hn
  have hd := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toQuadraticMap)
  rw [hr, finrank_bot, add_zero] at hd
  exact hd

/-- No positivity convention on the specified orientation form is needed:
a nonsingular symmetric form on a real line has signature one or minus one. -/
theorem realSignature_eq_one_or_neg_one [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (hn : B.Nondegenerate)
    (hd : Module.finrank ℝ V = 1) : realSignature B = 1 ∨ realSignature B = -1 := by
  have hi := pairing_indices_add B hB hn
  unfold realSignature
  omega

/-- The ordinary block pairing, with zero cross terms. -/
def pairingProd (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W) :
    LinearMap.BilinForm ℝ (V × W) :=
  B.compl₁₂ (LinearMap.fst ℝ V W) (LinearMap.fst ℝ V W) +
    C.compl₁₂ (LinearMap.snd ℝ V W) (LinearMap.snd ℝ V W)

theorem pairingProd_apply (B : LinearMap.BilinForm ℝ V)
    (C : LinearMap.BilinForm ℝ W) (x y : V × W) :
    pairingProd B C x y = B x.1 y.1 + C x.2 y.2 := rfl

theorem pairingProd_symmetric
    {B : LinearMap.BilinForm ℝ V} {C : LinearMap.BilinForm ℝ W}
    (hB : B.IsSymm) (hC : C.IsSymm) : (pairingProd B C).IsSymm := by
  constructor
  intro x y
  simp only [pairingProd_apply, hB.eq x.1 y.1, hC.eq x.2 y.2]

theorem pairingProd_nondegenerate
    {B : LinearMap.BilinForm ℝ V} {C : LinearMap.BilinForm ℝ W}
    (hB : B.Nondegenerate) (hC : C.Nondegenerate) :
    (pairingProd B C).Nondegenerate := by
  constructor
  · intro x hx
    apply Prod.ext
    · exact hB.1 x.1 (fun v => by simpa [pairingProd_apply] using hx (v, 0))
    · exact hC.1 x.2 (fun w => by simpa [pairingProd_apply] using hx (0, w))
  · intro x hx
    apply Prod.ext
    · exact hB.2 x.1 (fun v => by simpa [pairingProd_apply] using hx (v, 0))
    · exact hC.2 x.2 (fun w => by simpa [pairingProd_apply] using hx (0, w))

theorem sigPos_prod_ge [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ V) (R : QuadraticForm ℝ W) :
    sigPos Q + sigPos R ≤ sigPos (Q.prod R) := by
  obtain ⟨P, hP, hposP⟩ := exists_finrank_eq_sigPos_and_posDef Q
  obtain ⟨S, hS, hposS⟩ := exists_finrank_eq_sigPos_and_posDef R
  have hpos : ((Q.prod R).restrict (P.prod S)).PosDef := by
    intro x hx
    have hne : (P.prodEquiv S) x ≠ 0 := by
      intro hz
      apply hx
      apply (P.prodEquiv S).injective
      simpa only [map_zero] using hz
    exact hposP.prod hposS ((P.prodEquiv S) x) hne
  have hd : Module.finrank ℝ (P.prod S) = sigPos Q + sigPos R := by
    rw [(P.prodEquiv S).finrank_eq, Module.finrank_prod, hP, hS]
  rw [← hd]
  exact le_sigPos_of_posDef (Q.prod R) hpos

/-- Additivity follows directly from maximal definite subspaces and the
dimension formula for nonsingular forms. -/
theorem realSignature_pairingProd [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W)
    (hsB : B.IsSymm) (hnB : B.Nondegenerate)
    (hsC : C.IsSymm) (hnC : C.Nondegenerate) :
    realSignature (pairingProd B C) = realSignature B + realSignature C := by
  have hq : (pairingProd B C).toQuadraticMap =
      B.toQuadraticMap.prod C.toQuadraticMap := by ext; rfl
  have hqneg : (-B.toQuadraticMap).prod (-C.toQuadraticMap) =
      -(pairingProd B C).toQuadraticMap := by
    ext x
    simp only [QuadraticMap.prod_apply, _root_.neg_apply,
      LinearMap.BilinMap.toQuadraticMap_apply, pairingProd_apply, neg_add]
  have hp := sigPos_prod_ge B.toQuadraticMap C.toQuadraticMap
  rw [← hq] at hp
  have hn := sigPos_prod_ge (-B.toQuadraticMap) (-C.toQuadraticMap)
  rw [hqneg] at hn
  have hiB := pairing_indices_add B hsB hnB
  have hiC := pairing_indices_add C hsC hnC
  have hiBC := pairing_indices_add (pairingProd B C)
    (pairingProd_symmetric hsB hsC) (pairingProd_nondegenerate hnB hnC)
  rw [Module.finrank_prod] at hiBC
  change sigNeg B.toQuadraticMap + sigNeg C.toQuadraticMap ≤
    sigNeg (pairingProd B C).toQuadraticMap at hn
  unfold realSignature
  omega

theorem realSignature_opposite
    {B : LinearMap.BilinForm ℝ V} {C : LinearMap.BilinForm ℝ W}
    (e : V ≃ₗ[ℝ] W) (he : ∀ x y, C (e x) (e y) = -B x y) :
    realSignature B + realSignature C = 0 := by
  have hi := realSignature_isometry (B := -B) (C := C) e he
  rw [realSignature_neg] at hi
  omega

/-- A self-orthogonal subspace of a nonsingular symmetric real space has
half the dimension. -/
theorem finrank_self_orthogonal [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (P : Submodule ℝ V) (hP : P = B.orthogonal P) :
    Module.finrank ℝ V = 2 * Module.finrank ℝ P := by
  have hd := B.finrank_add_finrank_orthogonal' P
  rw [hB.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero, ← hP] at hd
  omega

/-- The positive and negative indices coincide when a real nonsingular
symmetric pairing has a subspace equal to its orthogonal complement. -/
theorem realSignature_eq_zero_of_self_orthogonal [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (hn : B.Nondegenerate)
    (P : Submodule ℝ V) (hP : P = B.orthogonal P) :
    realSignature B = 0 := by
  have hpzero (x : V) (hx : x ∈ P) : B.toQuadraticMap x = 0 := by
    have ho : x ∈ B.orthogonal P := hP ▸ hx
    exact ho x hx
  have hpos := QuadraticForm.sigPos_add_finrank_le_of_nonpos
    (Q := B.toQuadraticMap) (V := P) (fun x hx => (hpzero x hx).le)
  have hneg := QuadraticForm.sigPos_add_finrank_le_of_nonpos
    (Q := -B.toQuadraticMap) (V := P) (by
      intro x hx
      simp only [_root_.neg_apply, hpzero x hx, neg_zero, le_refl])
  have hsum := pairing_indices_add B hB hn
  have hdim := finrank_self_orthogonal B hn P hP
  change sigNeg B.toQuadraticMap + Module.finrank ℝ P ≤ Module.finrank ℝ V at hneg
  unfold realSignature
  omega

/-- The map in the middle-cohomology row obtained from a pairing and a
lagrangian inclusion. -/
def pairingAdjoint (B : LinearMap.BilinForm ℝ V) (i : L →ₗ[ℝ] V) :
    V →ₗ[ℝ] Module.Dual ℝ L := i.dualMap.comp B

theorem pairingAdjoint_apply (B : LinearMap.BilinForm ℝ V) (i : L →ₗ[ℝ] V)
    (v : V) (l : L) : pairingAdjoint B i v l = B v (i l) := rfl

/-- Exactness is enough; the inclusion need not be injective on middle
cohomology. -/
theorem range_eq_orthogonal_of_exact_pairingAdjoint
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (i : L →ₗ[ℝ] V)
    (he : Function.Exact i (pairingAdjoint B i)) :
    LinearMap.range i = B.orthogonal (LinearMap.range i) := by
  calc
    LinearMap.range i = LinearMap.ker (pairingAdjoint B i) :=
      (LinearMap.exact_iff.mp he).symm
    _ = B.orthogonal (LinearMap.range i) := ?_
  ext v
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    pairingAdjoint_apply, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_range]
  constructor
  · intro hv w hw
    obtain ⟨l, rfl⟩ := hw
    rw [hB.eq]
    exact hv l
  · intro hv l
    rw [hB.eq]
    exact hv (i l) ⟨l, rfl⟩

/-- The ordinary middle signature of a lagrangian triangle vanishes as
soon as its middle row has the actual adjoint form. -/
theorem realSignature_eq_zero_of_exact_pairingAdjoint [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (hn : B.Nondegenerate)
    (i : L →ₗ[ℝ] V) (he : Function.Exact i (pairingAdjoint B i)) :
    realSignature B = 0 :=
  realSignature_eq_zero_of_self_orthogonal B hB hn _
    (range_eq_orthogonal_of_exact_pairingAdjoint B hB i he)

/-- A common nonzero sign or scalar in the triangle convention does not
affect the middle exactness argument. -/
theorem realSignature_eq_zero_of_exact_scaled_pairingAdjoint [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (hn : B.Nondegenerate)
    (i : L →ₗ[ℝ] V) (s : ℝ) (hs : s ≠ 0)
    (he : Function.Exact i (s • pairingAdjoint B i)) : realSignature B = 0 := by
  apply realSignature_eq_zero_of_exact_pairingAdjoint B hB hn i
  change ∀ v, pairingAdjoint B i v = 0 ↔ ∃ l, i l = v
  intro v
  simpa only [LinearMap.smul_apply, smul_eq_zero, hs, false_or, Set.mem_range] using he v

end

end Submission.Obl.hs304_semialgebraic_finite_signature
