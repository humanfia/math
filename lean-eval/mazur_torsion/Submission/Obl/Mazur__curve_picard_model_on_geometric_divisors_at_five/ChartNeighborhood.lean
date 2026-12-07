import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.NonspecialParameters
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TopologicalSpace
open FrameSections Submission.Lib.FiniteProjectiveLineFiber
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R A T U k : Type u} [CommRing R] [CommRing A] [CommRing T] [CommRing U] [Field k]
    [Algebra R A] [Algebra R T] [Algebra R U] [Algebra R k]
    {C Y : Over (Spec (.of R))}
theorem affine_neighborhood (b : affineTest R k ⟶ Y) (V : Y.left.Opens)
    (hx : b.left (IsLocalRing.closedPoint k) ∈ V) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B)
      (i : affineTest R B ⟶ Y) (_ : IsOpenImmersion i.left)
      (v : affineTest R k ⟶ affineTest R B), v ≫ i = b ∧ Set.range i.left ⊆ V := by
  obtain ⟨O,hO,hy,hOV⟩ := exists_isAffineOpen_mem_and_subset hx
  let B := Γ(Y.left,O)
  let := openScalars Y.hom O
  let i : affineTest R B ⟶ Y := Over.homMk hO.fromSpec (fromSpec_over_base Y.hom hO)
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion hO.fromSpec)
  have eq : i.left.opensRange = O := hO.opensRange_fromSpec
  have h : Set.range b.left ⊆ Set.range i.left := by
    rintro _ ⟨z,rfl⟩
    have : Subsingleton (affineTest R k).left := inferInstanceAs (Subsingleton (Spec (.of k)))
    rw [Subsingleton.elim z (IsLocalRing.closedPoint k)]
    exact (show b.left _ ∈ i.left.opensRange from eq.symm ▸ hy)
  exact ⟨B,inferInstance,inferInstance,i,inferInstance,PicardDescent.lift i b h,
    PicardDescent.lift_fac ..,show i.left.opensRange ≤ V from eq.symm ▸ hOV⟩
namespace AffineOpen
variable (W : AffineOpen C A)
theorem range_intoCurve :
    Set.range (W.intoCurve T) = (pullback.fst C.hom (affineTest R T).hom) ⁻¹' Set.range W.j := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨affineToOpen R A T z,congr($((W.intoCurve_fst (T := T)).symm) z)⟩
  · rintro ⟨z,hz⟩
    obtain ⟨w,hw,-⟩ := Scheme.exists_preimage_of_isPullback (W.curve_square (T := T)) x z hz.symm
    exact ⟨w,hw⟩
theorem range_intoCurve_preimage (g : affineTest R U ⟶ affineTest R T) :
    Set.range (W.intoCurve U) = (C ◁ g).left ⁻¹' Set.range (W.intoCurve T) := by
  rw [W.range_intoCurve,W.range_intoCurve,Set.preimage_preimage]
  exact congrArg (fun f : (C ⊗ affineTest R U).left ⟶ C.left => f ⁻¹' Set.range W.j)
    (Over.whiskerLeft_left_fst g).symm
variable [IsProper C.hom]
def supportOpen (I : (C ⊗ affineTest R T).left.IdealSheafData) : (Spec (.of T)).Opens :=
  letI := W.open_intoCurve (T := T)
  let p := pullback.snd C.hom (affineTest R T).hom
  ⟨(p '' ((I.support : Set (C ⊗ affineTest R T).left) ∩ (Set.range (W.intoCurve T))ᶜ))ᶜ,
    (p.isClosedMap _ (I.support.isClosed.inter (W.intoCurve T).isOpenMap.isOpen_range.isClosed_compl)).isOpen_compl⟩
theorem supportOpen_mem (I : (C ⊗ affineTest R T).left.IdealSheafData)
    (b : affineTest R k ⟶ affineTest R T)
    (h : ((I.comap (C ◁ b).left).support : Set _) ⊆ Set.range (W.intoCurve k)) :
    b.left (IsLocalRing.closedPoint k) ∈ W.supportOpen I := by
  rintro ⟨x,⟨hx,hout⟩,he⟩
  obtain ⟨z,hz,-⟩ := Scheme.exists_preimage_of_isPullback (PicardDescent.whisker_square C b).flip
    x (IsLocalRing.closedPoint k) he
  have hzI : z ∈ (I.comap (C ◁ b).left).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change (C ◁ b).left z ∈ I.support
    rw [hz]
    exact hx
  have hzW := h hzI
  rw [W.range_intoCurve_preimage b] at hzW
  exact hout (hz ▸ hzW)
theorem support_over_open (I : (C ⊗ affineTest R T).left.IdealSheafData)
    (g : affineTest R U ⟶ affineTest R T) (h : Set.range g.left ⊆ (W.supportOpen I : Set (Spec (.of T)))) :
    ((I.comap (C ◁ g).left).support : Set _) ⊆ Set.range (W.intoCurve U) := by
  rw [Scheme.IdealSheafData.support_comap,W.range_intoCurve_preimage g]
  intro x hx
  by_contra hn
  have hp := h (Set.mem_range_self ((PicardDescent.proj C (affineTest R U)) x))
  apply hp
  exact ⟨(C ◁ g).left x,⟨hx,hn⟩, congr($((PicardDescent.whisker_square C g).w.symm) x)⟩
end AffineOpen
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
