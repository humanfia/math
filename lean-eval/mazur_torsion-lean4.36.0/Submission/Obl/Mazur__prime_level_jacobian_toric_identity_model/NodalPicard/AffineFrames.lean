import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.InvariantFrames
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.StalkProduct
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.AffineFrames
open AlgebraicGeometry CategoryTheory Filter Topology
open Submission.Lib.CurvePicard Picard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
variable {X : Scheme.{u}}
abbrev V (X : Scheme.{u}) := Values (⊤ : X.Opens)
abbrev U (X : Scheme.{u}) := (Submodule Γ(X,⊤) (V X))ˣ
/-- Extend the unit values of a family of germs to a family of units on every point. -/
def asUnits (s : V X) : Families X := fun x ↦
  open Classical in if h : IsUnit (s ⟨x,trivial⟩) then h.unit else 1
theorem asUnits_val (s : V X) (x : X) (h : IsUnit (s ⟨x,trivial⟩)) :
    (asUnits s x).val = s ⟨x,trivial⟩ := by classical simp [asUnits,h]
private theorem mem_one_regular {s : V X} (h : s ∈ (1 : Submodule Γ(X,⊤) (V X))) (x : X) :
    Regular s ⟨x,trivial⟩ := by
  obtain ⟨b,rfl⟩ := Submodule.mem_one.mp h
  exact regular_germs b _
private theorem unit_neighborhood {s : V X} (h : s ∈ (1 : Submodule Γ(X,⊤) (V X))) (x : X)
    (hu : IsUnit (s ⟨x,trivial⟩)) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ y ∈ W, IsUnit (s ⟨y,trivial⟩) := by
  obtain ⟨b,rfl⟩ := Submodule.mem_one.mp h
  exact ⟨X.basicOpen b,(X.mem_basicOpen b x trivial).mpr hu,
    fun y hy ↦ (X.mem_basicOpen b y trivial).mp hy⟩
private theorem units_regularAt {s : V X} (hs : s ∈ (1 : Submodule Γ(X,⊤) (V X))) (x : X)
    (hu : IsUnit (s ⟨x,trivial⟩)) : asUnits s ∈ regularAt X x := by
  obtain ⟨W,hw,hh⟩ := unit_neighborhood hs x hu
  apply regularAt_of_regular (U := ⊤) (x := ⟨x,trivial⟩)
  exact regular_congr _ W hw (fun y hy ↦ (asUnits_val s y (hh y hy)).symm) (mem_one_regular hs x)
/-- An element of an invertible submodule is regular in any frame whose
pairing with a dual section is a unit at the point. -/
private theorem divide_frame (I : U X) (a b : I.val) (c : I.inv) (x : X)
    (hu : IsUnit (b.val ⟨x,trivial⟩ * c.val ⟨x,trivial⟩)) :
    Regular (a.val * unitValues ⊤ (asUnits b.val)⁻¹) ⟨x,trivial⟩ := by
  have prod (z : I.val) : z.val*c.val ∈ (1 : Submodule Γ(X,⊤) (V X)) :=
    I.val_inv ▸ Submodule.mul_mem_mul z.property c.property
  obtain ⟨W,hw,hW⟩ := unit_neighborhood (prod b) x hu
  have hbc := units_regularAt (prod b) x hu
  apply regular_congr (s := a.val*c.val * unitValues ⊤ (asUnits (b.val*c.val))⁻¹) _ W hw
  · intro z hz
    have hmul : IsUnit (b.val z * c.val z) := hW z hz
    have hb := isUnit_of_mul_isUnit_left hmul
    have eq : asUnits (b.val*c.val) z = asUnits b.val z * asUnits c.val z :=
      Units.ext (by rw [asUnits_val _ _ hmul,Units.val_mul,asUnits_val _ _ hb,
        asUnits_val _ _ (isUnit_of_mul_isUnit_right hmul)]; rfl)
    change (a.val z * c.val z) * ((asUnits (b.val*c.val) z)⁻¹).val = a.val z * ((asUnits b.val z)⁻¹).val
    rw [eq,← asUnits_val c.val z (isUnit_of_mul_isUnit_right hmul)]
    simp [mul_assoc]
  · exact (regularRing _).mul_mem (mem_one_regular (prod a) x)
      (regular_unitValues ((regularAt X x).inv_mem hbc))
private theorem exists_pair (I : U X) (x : X) :
    ∃ (b : I.val) (c : I.inv), IsUnit (b.val ⟨x,trivial⟩ * c.val ⟨x,trivial⟩) := by
  classical
  by_contra! h
  let m := IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  have H {v : V X} (hv : v ∈ I.val * I.inv) : v ⟨x,trivial⟩ ∈ m := by
    refine Submodule.mul_induction_on (C := fun v ↦ v ⟨x,trivial⟩ ∈ m) hv ?_ ?_
    · intro b hb c hc
      exact h ⟨b,hb⟩ ⟨c,hc⟩
    · intro a b ha hb
      exact m.add_mem ha hb
  exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) (H (v := 1)
    (by rw [I.val_inv]; exact Submodule.one_le.mp le_rfl))
private theorem realization (I : U X) :
    ∃ e : Frames X, I.val ≤ sections e ⊤ ∧
      ∀ x : X, ∃ s : I.val, IsUnit (s.val ⟨x,trivial⟩) := by
  classical
  choose b c hu using exists_pair I
  let d (x : X) := asUnits (b x).val
  have prod (x : X) : (b x).val * (c x).val ∈ (1 : Submodule Γ(X,⊤) (V X)) :=
    I.val_inv ▸ Submodule.mul_mem_mul (b x).property (c x).property
  choose W hW hpair using fun x ↦ unit_neighborhood (prod x) x (hu x)
  have hb (x y : X) (hy : y ∈ W x) : IsUnit ((b x).val ⟨y,trivial⟩) :=
    isUnit_of_mul_isUnit_left (show IsUnit ((b x).val ⟨y,trivial⟩ * (c x).val ⟨y,trivial⟩) from hpair x y hy)
  have trans (x : X) : ∀ᶠ y in 𝓝 x, d y / d x ∈ regularAt X y := by
    filter_upwards [(W x).isOpen.mem_nhds (hW x)] with y hy
    apply regularAt_of_regular (U := ⊤) (x := ⟨y,trivial⟩)
    apply regular_congr _ (W y) (hW y) _ (divide_frame I (b y) (b x) (c x) y (hpair x y hy))
    intro z hz
    change (b y).val z * ((d x z.val)⁻¹).val = (d y z.val / d x z.val).val
    rw [div_eq_mul_inv,Units.val_mul,show (d y z.val).val = _ from asUnits_val _ _ (hb _ _ hz)]
  refine ⟨⟨d,trans⟩, ?_, fun x ↦ ⟨b x,hb x x (hW x)⟩⟩
  intro a ha x
  exact divide_frame I ⟨a,ha⟩ (b x.val) (c x.val) x.val (hu x.val)
/-- On an affine scheme, every invertible submodule in the product of the
stalks is exactly the module of sections of a system of local frames. -/
theorem exists_sections [IsAffine X] (I : U X) : ∃ e : Frames X, sections e ⊤ = I.val := by
  obtain ⟨e,he,hgen⟩ := realization I
  exact ⟨e,(eq_sections_on_affine e (isAffineOpen_top X) I.val he (fun x ↦ hgen x.val)).symm⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.AffineFrames
