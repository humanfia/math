import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DeckSections
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard Picard FrameSections
universe u
noncomputable section
namespace DeckAction
variable {X Y : Scheme.{u}} {G : Type*} [Group G] [Fintype G] {q : Y ⟶ X}
    (A : DeckAction q G) (D : FrameDescent.ActionFrames A.hom)
/-- Values of a global coefficient on the inverse image of an open. -/
def scalar (U : X.Opens) : Γ(Y,⊤) →+* Values (q ⁻¹ᵁ U) :=
  (germs _).comp (Y.presheaf.map (homOfLE le_top).op).hom
theorem scalar_apply (U : X.Opens) (t : Γ(Y,⊤)) (y : q ⁻¹ᵁ U) :
    scalar (q := q) U t y = Y.presheaf.germ ⊤ y.val trivial t :=
  Y.presheaf.germ_res_apply (homOfLE le_top) y.val y.prop t
omit [Fintype G] in
theorem pull_scalar (g : G) (U : X.Opens) (t : Γ(Y,⊤)) :
    A.pull g U (scalar U t) = scalar U ((A.hom g).appTop t) := by
  funext y
  change (A.hom g).stalkMap y.val (scalar U t ⟨_,_⟩) = _
  rw [scalar_apply, scalar_apply]
  exact (A.hom g).germ_stalkMap_apply ⊤ y.val trivial t
def orbitSum (U : X.Opens) (s : Values (q ⁻¹ᵁ U)) : Values (q ⁻¹ᵁ U) :=
  ∑ g : G, A.act D g U s
theorem invariant_orbitSum (g : G) (U : X.Opens) (s : Values (q ⁻¹ᵁ U)) :
    A.act D g U (A.orbitSum D U s) = A.orbitSum D U s := by
  simp only [orbitSum, map_sum, A.act_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun k => A.act D k U s)
theorem orbitSum_mem (U : X.Opens) {s : Values (q ⁻¹ᵁ U)}
    (hs : s ∈ sections D.equations (q ⁻¹ᵁ U)) :
    A.orbitSum D U s ∈ sections D.equations (q ⁻¹ᵁ U) :=
  Submodule.sum_mem _ (fun g _ => A.act_mem D g U hs)
variable {ι : Type*} [Fintype ι]
/-- The tensor corresponding to the characteristic function of the identity
sheet of the cover. -/
def SplitsDiagonal (a b : ι → Γ(Y,⊤)) : Prop :=
  ∀ g, ∑ i, a i * (A.hom g).appTop (b i) = (open Classical in if g = 1 then 1 else 0)
variable {a b : ι → Γ(Y,⊤)} (split : A.SplitsDiagonal a b)
include split in
theorem orbitSum_spans (U : X.Opens) (s : Values (q ⁻¹ᵁ U)) :
    ∑ i, scalar U (a i) * A.orbitSum D U (scalar U (b i) * s) = s := by
  classical
  simp only [orbitSum, Finset.mul_sum, act_smul, pull_scalar, ← mul_assoc]
  rw [Finset.sum_comm]
  unfold SplitsDiagonal at split
  simp [← Finset.sum_mul, ← map_mul, ← map_sum, split, apply_ite, ite_mul, act_one]
include split in
/-- At any prescribed point there is an invariant section generating the
line there, provided a section generates it before descent. -/
theorem exists_invariant_unit (U : X.Opens) (y : q ⁻¹ᵁ U)
    (h : ∃ s : sections D.equations (q ⁻¹ᵁ U), IsUnit (s.val y)) :
    ∃ s : sections D.equations (q ⁻¹ᵁ U), IsUnit (s.val y) ∧
      ∀ g, A.act D g U s.val = s.val := by
  obtain ⟨s, hs⟩ := h
  let v (i : ι) := A.orbitSum D U (scalar U (b i) * s.val)
  have eq := congrFun (A.orbitSum_spans D split U s.val) y
  simp only [Finset.sum_apply, Pi.mul_apply] at eq
  obtain ⟨i, _, hv⟩ := IsLocalRing.exists_of_isUnit_sum (eq.symm ▸ hs)
  have hm : scalar U (b i) * s.val ∈ sections D.equations (q ⁻¹ᵁ U) :=
    (sections D.equations _).smul_mem (Y.presheaf.map (homOfLE le_top).op (b i)) s.prop
  exact ⟨⟨v i, A.orbitSum_mem D U hm⟩, isUnit_of_mul_isUnit_right hv,
    fun g => A.invariant_orbitSum D g U _⟩
omit [Fintype G] in
/-- A generator at one point generates along the entire deck orbit. -/
theorem isUnit_orbit (U : X.Opens) (s : Values (q ⁻¹ᵁ U)) (hs : ∀ g, A.act D g U s = s)
    {y : q ⁻¹ᵁ U} (hy : IsUnit (s y)) (g : G) :
    IsUnit (s ⟨A.hom g y.val, A.stays g U y.prop⟩) := by
  rw [← hs g] at hy
  apply isUnit_of_map_unit (A.hom g |>.stalkMap y.val).hom
  exact isUnit_of_mul_isUnit_right hy
end DeckAction
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
