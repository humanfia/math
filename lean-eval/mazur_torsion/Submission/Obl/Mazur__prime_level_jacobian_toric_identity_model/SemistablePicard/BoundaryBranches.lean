import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BranchCharts
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ExcisionGluing
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
noncomputable section
universe u
variable {X : Scheme.{u}} {B : Bool → Scheme.{u}} (b : ∀ s, B s ⟶ X)
    [∀ s, IsClosedImmersion (b s)] [∀ s, IrreducibleSpace (B s)]
    (cover : ∀ x : X, ∃ s, x ∈ Set.range (b s))
    (distinct : ∀ s, ¬ Set.range (b s) ⊆ Set.range (b (!s)))
    (U : X.Opens) (localIntegral : ∀ x, x ∉ U → ∃ V : X.Opens, x ∈ V ∧ IsIntegral V.toScheme)
def singleBranch (s : Bool) : X.Opens :=
  ⟨(Set.range (b (!s)))ᶜ,(b (!s)).isClosedMap.isClosed_range.isOpen_compl⟩
include cover distinct localIntegral in
theorem outside_singleBranch (s : Bool) (z : B s) (hz : b s z ∉ U) : b s z ∈ singleBranch b s := by
  intro other
  obtain ⟨w,hw⟩ := other
  obtain ⟨V,hV,hirr⟩ := localIntegral _ hz
  obtain ⟨t,j,hj⟩ := lift_to_branch b cover V.ι
  have subset (i : Bool) (y : B i) (hy : b i y ∈ V) : Set.range (b i) ⊆ Set.range (b t) := by
    have closed := (b t).isClosedMap.isClosed_range.preimage (b i).continuous
    have sub : ((b i ⁻¹ᵁ V) : Set (B i)) ⊆ b i ⁻¹' Set.range (b t) := by
      intro v hv
      exact ⟨j ⟨b i v,hv⟩,congrArg (fun f : V.toScheme ⟶ X ↦ f ⟨b i v,hv⟩) hj⟩
    rintro _ ⟨v,rfl⟩
    exact closure_minimal sub closed ((b i ⁻¹ᵁ V).isOpen.dense ⟨y,hy⟩ v)
  cases s <;> cases t
  · exact distinct true (subset true w (hw.symm ▸ hV))
  · exact distinct false (subset false z hV)
  · exact distinct true (subset true z hV)
  · exact distinct false (subset false w (hw.symm ▸ hV))
include cover in
omit [∀ s, IrreducibleSpace (B s)] in
theorem singleBranch_inside (s : Bool) (x : X) (hx : x ∈ singleBranch b s) : x ∈ Set.range (b s) := by
  obtain ⟨i,hi⟩ := cover x
  cases s <;> cases i <;> first | exact hi | exact (hx hi).elim
/-- The complement of the opposite closed component is the required open
neighborhood. Its base changes continue to be branch neighborhoods. -/
def of_two_branches [IsReduced X] : Neighborhoods U b := by
  choose j hj using fun s ↦ lift_closed (b s) (singleBranch b s).ι
    (by rintro _ ⟨z,rfl⟩; exact singleBranch_inside b cover s _ z.prop)
  refine ⟨singleBranch b,j,hj,?_,?_⟩
  · intro x hx
    obtain ⟨s,z,rfl⟩ := cover x
    exact ⟨s,outside_singleBranch b cover distinct U localIntegral s z hx⟩
  · intro s t x _ hs ht
    cases s <;> cases t
    · rfl
    · exact (ht (singleBranch_inside b cover _ x hs)).elim
    · exact (ht (singleBranch_inside b cover _ x hs)).elim
    · rfl
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
