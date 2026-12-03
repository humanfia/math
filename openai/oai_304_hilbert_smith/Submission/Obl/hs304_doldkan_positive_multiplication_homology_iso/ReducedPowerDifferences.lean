import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.FreeChains
import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.GroupRing
import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.PowerMaps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso

/-- The higher differences of the rational homology power operations vanish
for every simplicial abelian group with one vertex. -/
theorem reduced_homology_power_differences
    (A : SimplicialObject AddCommGrpCat.{0})
    [Subsingleton (A.obj (Opposite.op ⦋0⦌))] (q r : ℕ) (hqr : q < r) :
    ∑ i ∈ Finset.range (r + 1),
      ((-1 : ℤ) ^ (r - i) * r.choose i) • homologyPower A q i = 0 := by
  have h := FreeChains.sum_homologyMap_eq_zero_of_free_relation
    (A ⋙ forget AddCommGrpCat.{0}) q (Finset.range (r + 1))
    (fun i => (-1 : ℤ) ^ (r - i) * r.choose i)
    (fun i => Functor.whiskerRight (i • 𝟙 A) (forget AddCommGrpCat.{0}))
    (GroupRing.crossEffect_homology_eq_zero A r q hqr)
  have h' := congrArg ModuleCat.Hom.hom h
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, ModuleCat.hom_zero] at h'
  exact h'

theorem integralModel_homology_power_differences
    (n : ℕ) (hn : 0 < n) (q r : ℕ) (hqr : q < r) :
    ∑ i ∈ Finset.range (r + 1),
      ((-1 : ℤ) ^ (r - i) * r.choose i) • homologyPower (integralModel n) q i = 0 := by
  have : Subsingleton ((integralModel n).obj (Opposite.op ⦋0⦌)) :=
    integralModelSet_zero_subsingleton n hn
  exact reduced_homology_power_differences (integralModel n) q r hqr

end Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
