import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.TensorConnectivity
import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.TensorAcyclic
import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.Decalage

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial MonoidalCategory

namespace Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso

/-- Tensoring `r` reduced simplicial rational modules with any simplicial module
has no alternating-face homology below degree `r`. -/
theorem tensorPower_with_homology_isZero
    (V W : SimplicialObject (ModuleCat.{0} ℚ))
    (hV : IsZero (V.obj (Opposite.op ⦋0⦌))) (r q : ℕ) (hqr : q < r) :
    IsZero ((rationalAF.obj (W ⊗ tensorPower V r)).homology q) := by
  haveI := Decalage.toOriginal_epi V
  apply tensorPower_homology_isZero_of_acyclic_cover V (Decalage.obj V)
    (Decalage.toOriginal V) hV _ r W q hqr
  intro U j
  exact tensor_homology_isZero_of_contraction U (Decalage.obj V)
    (Decalage.contraction V hV) j

/-- The `r`-fold tensor power of a reduced simplicial rational module is
homologically concentrated in degrees at least `r`. -/
theorem tensorPower_homology_isZero
    (V : SimplicialObject (ModuleCat.{0} ℚ))
    (hV : IsZero (V.obj (Opposite.op ⦋0⦌))) (r q : ℕ) (hqr : q < r) :
    IsZero ((rationalAF.obj (tensorPower V r)).homology q) := by
  apply IsZero.of_iso (tensorPower_with_homology_isZero V (𝟙_ _) hV r q hqr)
  exact ((HomologicalComplex.homologyFunctor _ _ q).mapIso
    (rationalAF.mapIso (λ_ (tensorPower V r)))).symm

end Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
