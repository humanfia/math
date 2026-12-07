import Mathlib
/-! Adapted from the merged o035 branch x0178, LocalInertia.lean.
 The tame-character bound on the actual inertia group of a prime ideal. -/
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
open IsLocalRing
noncomputable section
variable {R G : Type*} [CommRing R] [IsDomain R] [Group G] [MulSemiringAction G R]
/-- Action of inertia on the local ring at its prime. -/
def localInertiaMap (P : Ideal R) [P.IsPrime] (g : P.inertia G) :
    Localization.AtPrime P →+* Localization.AtPrime P :=
  Localization.localRingHom P P (MulSemiringAction.toRingHom G R g.val) (by
    ext x
    change x ∈ P ↔ g.val • x ∈ P
    have hg := g.prop x
    exact ⟨fun hx => (sub_add_cancel (g.val • x) x) ▸ P.add_mem hg hx,
      fun hx => (sub_sub_cancel (g.val • x) x) ▸ P.sub_mem hx hg⟩)
omit [IsDomain R] in
theorem localInertiaMap_algebraMap (P : Ideal R) [P.IsPrime] (g : P.inertia G) (x : R) :
    localInertiaMap P g (algebraMap R _ x) = algebraMap R _ (g.val • x) :=
  Localization.localRingHom_to_map ..
omit [IsDomain R] in
/-- Each inertia element induces the identity on the residue field. -/
theorem residue_localInertiaMap (P : Ideal R) [P.IsPrime] (g : P.inertia G) :
    (residue (Localization.AtPrime P)).comp (localInertiaMap P g) = residue (Localization.AtPrime P) := by
  let A := Localization.AtPrime P
  apply IsLocalization.ringHom_ext P.primeCompl
  apply RingHom.ext
  intro y
  refine (congrArg (residue A) (localInertiaMap_algebraMap P g y)).trans ?_
  simp only [RingHom.comp_apply]
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub, residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff A P]
  exact g.prop y
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
