import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
import Mathlib.RingTheory.PicardGroup
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Submission.Lib.CurvePicard
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {X : Scheme.{u}}
/-- The natural product of sections in mutually inverse frames is an ordinary function. -/
theorem product_regular (e : Frames X) {U : X.Opens} {s t : Values U}
    (hs : s ∈ sections e U) (ht : t ∈ sections e⁻¹ U) :
    ∃ a : Γ(X,U), germs U a = s * t := by
  apply regular_iff_germs.mp
  intro x
  have hr := (regularRing x).mul_mem (hs x) (ht x)
  have eq : s * unitValues U (e.val x.val)⁻¹ * (t * unitValues U ((e⁻¹).val x.val)⁻¹) =
      s * t := by
    funext y
    change (s y * ↑((e.val x.val y.val)⁻¹)) * (t y * ↑(((e.val x.val y.val)⁻¹)⁻¹)) = s y * t y
    rw [mul_mul_mul_comm, inv_inv, Units.inv_mul, mul_one]
  exact eq ▸ hr
/-- Quasicoherence lets a local frame on a basic open extend after
multiplication by a power of its defining element. -/
theorem exists_section_unit {R : CommRingCat.{u}} (e : Frames (Spec R)) (x : Spec R) :
    ∃ s : sections e ⊤, IsUnit (s.val ⟨x,trivial⟩) := by
  obtain ⟨U,hxU,hU⟩ := exists_frame_neighborhood e x
  obtain ⟨_, ⟨_, ⟨g,rfl⟩, rfl⟩, hx, hg⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxU U.isOpen
  let V := PrimeSpectrum.basicOpen g
  let b := frameEquiv e V (e.val x) (fun y => hU ⟨y.val, hg y.prop⟩) 1
  let M := sheaf e
  have : M.IsQuasicoherent := quasicoherent e
  let ρ := ((modulesSpecToSheaf.obj M).obj.map V.leTop.op).hom
  have : IsLocalizedModule.Away g ρ :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance g
  obtain ⟨n,s,hs⟩ := IsLocalizedModule.Away.surj ρ g (b : Γ(M,V))
  refine ⟨s, ?_⟩
  have eq := congrArg (fun v : sections e V => v.val ⟨x,hx⟩) hs
  have hscalar : IsUnit (germs (⊤ : (Spec R).Opens) ((Scheme.ΓSpecIso R).inv g) ⟨x,trivial⟩) := by
    apply ((Spec R).mem_basicOpen _ x trivial).mp
    rwa [basicOpen_eq_of_affine]
  have eq' : (germs (⊤ : (Spec R).Opens) ((Scheme.ΓSpecIso R).inv g) ⟨x,trivial⟩) ^ n *
      (e.val x x).val = s.val ⟨x,trivial⟩ := by
    change germs V ((Spec R).presheaf.map V.leTop.op ((Scheme.ΓSpecIso R).inv (g^n))) ⟨x,hx⟩ *
      (germs V 1 ⟨x,hx⟩ * (e.val x x).val) = s.val ⟨x,trivial⟩ at eq
    rw [show germs V ((Spec R).presheaf.map V.leTop.op ((Scheme.ΓSpecIso R).inv (g^n))) ⟨x,hx⟩ =
        germs (⊤ : (Spec R).Opens) ((Scheme.ΓSpecIso R).inv (g^n)) ⟨x,trivial⟩ from
      (Spec R).presheaf.germ_res_apply V.leTop x hx _] at eq
    simpa only [map_pow, map_one, Pi.pow_apply, Pi.one_apply, one_mul] using eq
  exact eq' ▸ (hscalar.pow n).mul (e.val x x).isUnit
/-- Global sections generating each fiber evaluate against the dual line onto the unit ideal. -/
theorem product_eq_one_of_generators (e : Frames X) {U : X.Opens} (hU : IsAffineOpen U)
    (P : Submodule Γ(X,U) (Values U)) (hP : P ≤ sections e U)
    (gen : ∀ x : U, ∃ s : P, IsUnit (s.val x))
    (dual : ∀ x : U, ∃ s : sections e⁻¹ U, IsUnit (s.val x)) :
    P * sections e⁻¹ U = 1 := by
  let L := P * sections e⁻¹ U
  have hL : L ≤ 1 := Submodule.mul_le.mpr fun s hs t ht =>
    Submodule.mem_one.mpr (product_regular e (hP hs) ht)
  apply le_antisymm hL
  let I : Ideal Γ(X,U) := L.comap (Algebra.linearMap _ _)
  have hcov : (⨆ a : I, X.basicOpen a.val) = U := by
    refine le_antisymm (iSup_le fun a => X.basicOpen_le a.val) ?_
    intro x hx
    obtain ⟨s,hs⟩ := gen ⟨x,hx⟩
    obtain ⟨t,ht⟩ := dual ⟨x,hx⟩
    obtain ⟨a,ha⟩ := product_regular e (hP s.prop) t.prop
    have hi : a ∈ I := by
      change germs U a ∈ L
      rw [ha]
      exact Submodule.mul_mem_mul s.prop t.prop
    refine Opens.mem_iSup.mpr ⟨⟨a,hi⟩, (X.mem_basicOpen a x hx).mpr ?_⟩
    change IsUnit (germs U a ⟨x,hx⟩)
    rw [ha]
    exact hs.mul ht
  have htop := hU.iSup_basicOpen_eq_self_iff.mp hcov
  rw [Ideal.span_eq] at htop
  have h1 : (1 : Γ(X,U)) ∈ I := (Ideal.eq_top_iff_one I).mp htop
  apply Submodule.one_le.mpr
  change germs U 1 ∈ L at h1
  rwa [map_one] at h1
theorem invertible_of_product (e : Frames X) (U : X.Opens) (h : sections e U * sections e⁻¹ U = 1) :
    Module.Invertible Γ(X,U) (sections e U) := by
  let I : (Submodule Γ(X,U) (Values U))ˣ := Units.mkOfMulEqOne _ _ h
  have : FaithfulSMul Γ(X,U) (Values U) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (germs_injective _)
  exact inferInstanceAs (Module.Invertible Γ(X,U) I)
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
