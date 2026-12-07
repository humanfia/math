import Mathlib.RingTheory.PicardGroup
import Mathlib.Algebra.Group.Pi.Units
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
open CommRing TensorProduct
noncomputable section
/-- Choosing a local generator from a finite set in each factor and patching the
choices by orthogonal idempotents gives a single generator on a product of local rings. -/
theorem product_picard_trivial {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    [∀ i, IsLocalRing (A i)] : Subsingleton (Pic (∀ i, A i)) := by
  classical
  let R := ∀ i, A i
  apply Pic.subsingleton_iffₛ.mpr
  intro M _ _ _
  obtain ⟨S,hS⟩ := ((Module.Invertible.linearEquiv R M).symm 1).exists_finset
  have hsum : 1 = ∑ v ∈ S, v.1 v.2 := by
    simpa [LinearEquiv.symm_apply_eq,Module.Invertible.linearEquiv] using hS
  have exists_unit (i : ι) : ∃ v : ↥S, IsUnit ((v.val.1 v.val.2) i) := by
    have hi : (1:A i) = ∑ v ∈ S, (v.1 v.2) i := by
      simpa only [map_one,map_sum,Pi.evalRingHom_apply] using congrArg (Pi.evalRingHom A i) hsum
    obtain ⟨v,hv,hu⟩ := IsLocalRing.exists_of_isUnit_sum (hi ▸ isUnit_one)
    exact ⟨⟨v,hv⟩,hu⟩
  choose j hu using exists_unit
  let e (v : ↥S) : R := fun i ↦ if j i = v then 1 else 0
  let m := ∑ v : ↥S, e v • v.val.2
  let f := ∑ v : ↥S, e v • v.val.1
  have hfm : IsUnit (f m) := by
    apply Pi.isUnit_iff.mpr
    intro i
    let atI := Pi.evalRingHom A i
    have he (v : ↥S) : atI (e v) = if j i = v then 1 else 0 := rfl
    change IsUnit (atI (f m))
    simp only [f,m,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_eq_mul,map_mul,he]
    simpa [ite_mul,atI,Pi.evalRingHom_apply] using hu i
  have hs : Function.Surjective f := LinearMap.range_eq_top.mp <|
    Ideal.eq_top_of_isUnit_mem _ ⟨m,rfl⟩ hfm
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f
    (Module.Invertible.bijective_of_surjective hs)).symm
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
