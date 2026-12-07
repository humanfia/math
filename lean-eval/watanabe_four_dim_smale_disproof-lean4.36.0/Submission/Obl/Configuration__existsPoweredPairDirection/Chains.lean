import Submission.Lib.SingularCocycles

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive AlgebraicTopology
open scoped Simplicial DoldKan
open Submission.Lib.SingularCocycles

namespace Submission.Obl.Configuration__existsPoweredPairDirection

noncomputable section

variable (X : SSet.{0})

/-- Read the coefficients of a chain in the simplex basis. -/
def chainCoeffs (n : ℕ) :
    (X.chainComplex integerCoefficients).X n ⟶ ModuleCat.of ℤ (X _⦋n⦌ →₀ ℤ) :=
  Sigma.desc fun x ↦ ModuleCat.ofHom (Finsupp.lsingle x)

theorem chainCoeffs_gen {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex (R := integerCoefficients) x ≫ chainCoeffs X n =
      ModuleCat.ofHom (Finsupp.lsingle x) := by
  simp [SSet.ιChainComplex, chainCoeffs]

theorem gen_face {n : ℕ} (x : X _⦋n+1⦌) (i : Fin (n+2)) :
    X.ιChainComplex (R := integerCoefficients) x ≫ (linearization X).δ i =
      X.ιChainComplex (X.δ i x) := by
  change Sigma.ι (fun _ : X _⦋n+1⦌ ↦ integerCoefficients) x ≫
    (sigmaConst.obj integerCoefficients).map (X.δ i) =
    Sigma.ι (fun _ : X _⦋n⦌ ↦ integerCoefficients) (X.δ i x)
  simp

theorem chainCoeffs_face {n : ℕ} (i : Fin (n+2)) :
    (linearization X).δ i ≫ chainCoeffs X n =
      chainCoeffs X (n+1) ≫ ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (X.δ i)) := by
  apply SSet.chainComplex_hom_ext (X := X) (R := integerCoefficients)
  intro x
  rw [← Category.assoc, gen_face, chainCoeffs_gen, ← Category.assoc, chainCoeffs_gen]
  apply ConcreteCategory.hom_ext
  intro z
  change Finsupp.single _ z = Finsupp.mapDomain _ (Finsupp.single _ z)
  simp

/-- Normalize an integral boundary in positive degree, leaving only its zeroth face. -/
theorem normalized_filler {n : ℕ}
    (x y : X _⦋n+1⦌) (hxy : ∀ i, X.δ i x = X.δ i y)
    (hz : Subsingleton ↥((X.chainComplex integerCoefficients).homology (n+1))) :
    ∃ B : X _⦋n+2⦌ →₀ ℤ,
      Finsupp.mapDomain (X.δ 0) B = Finsupp.single x 1 - Finsupp.single y 1 ∧
      ∀ i : Fin (n+2), Finsupp.mapDomain (X.δ i.succ) B = 0 := by
  classical
  let C := X.chainComplex integerCoefficients
  let A := linearization X
  let φ : integerCoefficients ⟶ A _⦋n+1⦌ :=
    X.ιChainComplex (R := integerCoefficients) x - X.ιChainComplex y
  have hφ (i : Fin (n+2)) : φ ≫ A.δ i = 0 := by
    simp only [φ,A,sub_comp,gen_face,hxy,sub_self]
  have hφd : φ ≫ C.d (n+1) n = 0 := by
    change φ ≫ (AlternatingFaceMapComplex.obj A).d (n+1) n = 0
    simp [AlternatingFaceMapComplex.obj_d_eq, comp_sum, hφ]
  have hex := (C.exactAt_iff_isZero_homology (n+1)).mpr
    (ModuleCat.isZero_iff_subsingleton.mpr hz)
  rw [C.exactAt_iff' (n+2) (n+1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨w, hw⟩ := hex (φ 1) (CategoryTheory.congr_fun hφd 1)
  change (C.d (n+2) (n+1)) w = φ 1 at hw
  let P : C ⟶ C := DoldKan.P (X := A) (n+2)
  have hfix : φ ≫ P.f (n+1) = φ :=
    DoldKan.HigherFacesVanish.comp_P_eq_self (X := A) (fun j _ ↦ hφ j.succ)
  have hbd : (C.d (n+2) (n+1)) ((P.f (n+2)) w) = φ 1 := by
    calc
      _ = (P.f (n+1)) ((C.d (n+2) (n+1)) w) := CategoryTheory.congr_fun (P.comm _ _) w
      _ = _ := by rw [hw]; exact CategoryTheory.congr_fun hfix 1
  have hpf (j : Fin (n+2)) : P.f (n+2) ≫ A.δ j.succ = 0 :=
    DoldKan.HigherFacesVanish.of_P (X := A) (n+2) (n+1) j (by omega)
  have hzero : P.f (n+2) ≫ C.d (n+2) (n+1) = P.f (n+2) ≫ A.δ 0 := by
    change P.f (n+2) ≫ (AlternatingFaceMapComplex.obj A).d (n+2) (n+1) = _
    rw [AlternatingFaceMapComplex.obj_d_eq,comp_sum,Fin.sum_univ_succ]
    simp only [comp_zsmul, hpf, smul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_smul]
  let b := (P.f (n+2)) w
  have hb0 : (A.δ 0) b = φ 1 := (CategoryTheory.congr_fun hzero w).symm.trans hbd
  have hbi (j : Fin (n+2)) : (A.δ j.succ) b = 0 := CategoryTheory.congr_fun (hpf j) w
  have readFace (i : Fin (n+3)) : Finsupp.mapDomain (X.δ i) ((chainCoeffs X _) b) =
      (chainCoeffs X _) ((A.δ i) b) := (CategoryTheory.congr_fun (chainCoeffs_face X i) b).symm
  refine ⟨(chainCoeffs X _) b, ?_, ?_⟩
  · rw [readFace, hb0]
    have hgen (z : X _⦋n+1⦌) : (chainCoeffs X _) ((X.ιChainComplex (R := integerCoefficients) z) 1) = Finsupp.single z 1 :=
      CategoryTheory.congr_fun (chainCoeffs_gen X z) 1
    change (chainCoeffs X _) ((X.ιChainComplex (R := integerCoefficients) x) 1 - (X.ιChainComplex (R := integerCoefficients) y) 1) = _
    rw [map_sub, hgen, hgen]
  · intro j
    rw [readFace, hbi, map_zero]

end
end Submission.Obl.Configuration__existsPoweredPairDirection
