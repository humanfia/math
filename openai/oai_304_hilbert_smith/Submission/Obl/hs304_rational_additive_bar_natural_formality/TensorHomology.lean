import Mathlib
import Submission.Obl.hs304_rational_bicomplex_zero_vertical_homology
import Submission.Obl.hs304_rational_bicomplex_total_quasiIso

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace Submission.Obl.hs304_rational_additive_bar_natural_formality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The commuting bicomplex underlying the tensor product of rational complexes. -/
abbrev tensorBicomplex (K L : ChainComplex (ModuleCat.{0} ℚ) ℕ) :
    HomologicalComplex₂ (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (((curriedTensor (ModuleCat ℚ)).mapBifunctorHomologicalComplex
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)).obj K).obj L

/-- Tensoring rational complexes preserves quasi-isomorphisms in the second
factor, by the columnwise comparison for first-quadrant totals. -/
lemma tensor_quasiIso_right (K : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    {L M : ChainComplex (ModuleCat.{0} ℚ) ℕ} (f : L ⟶ M) [QuasiIso f] :
    QuasiIso (𝟙 K ⊗ₘ f) := by
  let F := ((curriedTensor (ModuleCat ℚ)).mapBifunctorHomologicalComplex
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)).obj K
  have hcol : ∀ r, QuasiIso ((F.map f).f r) := by
    intro r
    change QuasiIso (((tensorLeft (K.X r)).mapHomologicalComplex
      (ComplexShape.down ℕ)).map f)
    infer_instance
  have htotal := Submission.hs304_rational_bicomplex_total_quasiIso
    (F.obj L) (F.obj M) (F.map f) hcol
  change QuasiIso (HomologicalComplex.mapBifunctorMap (𝟙 K) f
    (curriedTensor (ModuleCat ℚ)) (ComplexShape.down ℕ))
  simpa only [HomologicalComplex.mapBifunctorMap, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp] using htotal

/-- A horizontal row of the tensor bicomplex is tensoring the first complex
with the corresponding term of the second. -/
def tensorBicomplexRowIso (K L : ChainComplex (ModuleCat.{0} ℚ) ℕ) (p : ℕ) :
    ((tensorBicomplex K L).flip.X p) ≅
      ((tensorRight (L.X p)).mapHomologicalComplex (ComplexShape.down ℕ)).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j h
    simp)

/-- Flat tensoring commutes with rational homology. -/
def tensorRightHomologyIso (K : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (M : ModuleCat.{0} ℚ) (n : ℕ) :
    (((tensorRight M).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology n ≅
      K.homology n ⊗ M :=
  (K.sc n).mapHomologyIso (tensorRight M)

/-- Tensoring with a complex whose differential vanishes splits homology into
the finitely many tensor products on each total degree. -/
def tensorZeroHomologyEquiv (K L : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (hL : ∀ i j, L.d i j = 0) (q : ℕ) :
    (K ⊗ L).homology q ≃ₗ[ℚ]
      (∀ p : Fin (q + 1), (K.homology (q - p.val)) ⊗[ℚ] (L.X p.val)) := by
  let h := (Submission.hs304_rational_bicomplex_zero_vertical_homology
    (tensorBicomplex K L) (by
      intro r i j
      simp [hL]) q).some
  refine h.trans (LinearEquiv.piCongrRight fun p => ?_)
  exact ((HomologicalComplex.homologyFunctor _ _ (q - p.val)).mapIso
    (tensorBicomplexRowIso K L p.val) ≪≫
      tensorRightHomologyIso K (L.X p.val) (q - p.val)).toLinearEquiv

/-- Finiteness of the factors on one total degree suffices for finiteness of
that degree's homology. -/
lemma tensorZeroHomology_finite (K L : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (hL : ∀ i j, L.d i j = 0) (q : ℕ)
    [∀ p : Fin (q + 1), Module.Finite ℚ (K.homology (q - p.val))]
    [∀ p : Fin (q + 1), Module.Finite ℚ (L.X p.val)] :
    Module.Finite ℚ ((K ⊗ L).homology q) :=
  Module.Finite.equiv (tensorZeroHomologyEquiv K L hL q).symm

/-- The finite convolution formula for tensor homology when the second
differential is zero. -/
lemma tensorZeroHomology_finrank (K L : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (hL : ∀ i j, L.d i j = 0) (q : ℕ)
    [∀ p : Fin (q + 1), Module.Finite ℚ (K.homology (q - p.val))]
    [∀ p : Fin (q + 1), Module.Finite ℚ (L.X p.val)] :
    Module.finrank ℚ ((K ⊗ L).homology q) =
      ∑ p : Fin (q + 1), Module.finrank ℚ (K.homology (q - p.val)) *
        Module.finrank ℚ (L.X p.val) := by
  rw [(tensorZeroHomologyEquiv K L hL q).finrank_eq,
    Module.finrank_pi_fintype]
  simp only [Module.finrank_tensorProduct]

/-- Vandermonde's identity in the indexing used by total complexes. -/
lemma binomialConvolution (r s q : ℕ) :
    (∑ p : Fin (q + 1), r.choose (q - p.val) * s.choose p.val) =
      (r + s).choose q := by
  calc
    _ = ∑ i ∈ Finset.range (q + 1), r.choose (q - i) * s.choose i :=
      Fin.sum_univ_eq_sum_range (fun i => r.choose (q - i) * s.choose i) (q + 1)
    _ = (r + s).choose q := by
      rw [Nat.add_comm r s, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _

/-- Binomial homology dimensions multiply according to addition of ranks. -/
lemma tensorZeroHomology_choose (K L : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (hL : ∀ i j, L.d i j = 0) (r s q : ℕ)
    [∀ p : Fin (q + 1), Module.Finite ℚ (K.homology (q - p.val))]
    [∀ p : Fin (q + 1), Module.Finite ℚ (L.X p.val)]
    (hK : ∀ n, Module.finrank ℚ (K.homology n) = r.choose n)
    (hLrank : ∀ n, Module.finrank ℚ (L.X n) = s.choose n) :
    Module.finrank ℚ ((K ⊗ L).homology q) = (r + s).choose q := by
  rw [tensorZeroHomology_finrank K L hL q]
  simp_rw [hK, hLrank]
  exact binomialConvolution r s q

end Submission.Obl.hs304_rational_additive_bar_natural_formality
