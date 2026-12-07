import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.SectionZeros
-- Adapted from this tree, o097/x0223, SemistablePicard/BranchSections.lean at e3ce46c.
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Submission.Lib.CurvePicard CurveDivisors Submission.Lib.AbelFiberDegree
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
/-- On a reduced scheme a line-bundle section which vanishes in every residue
field is zero. This applies on arbitrary open sets. -/
theorem eq_zero_of_vanishes {X : Scheme.{u}} [AlgebraicGeometry.IsReduced X] {U : X.Opens}
    {e : Frames X} (s : sections e U) (h : ∀ x : U, ¬ IsUnit (s.val x)) : s = 0 := by
  apply Subtype.ext
  funext x
  obtain ⟨V,hx,i,t,ht⟩ := s.prop x
  have h₀ : X.basicOpen t = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    have hyV := X.basicOpen_le t hy
    have hu : IsUnit (germs V t ⟨y,hyV⟩) := (X.mem_basicOpen t y hyV).mp hy
    rw [← ht ⟨y,hyV⟩] at hu
    exact (h ⟨y,i hyV⟩ (isUnit_of_mul_isUnit_left hu)).elim
  have hg := ht ⟨x.val,hx⟩
  rw [(basicOpen_eq_bot_iff t).mp h₀, map_zero] at hg
  change s.val x * ↑((e.val x.val x.val)⁻¹) = 0 at hg
  exact ((e.val x.val x.val)⁻¹.isUnit.mul_left_inj).mp (hg.trans (zero_mul _).symm)
/-- Pullback on global sections over a common field. -/
def branchMap {k : Type u} [Field k] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (q : Y ⟶ Spec (.of k)) (b : Y ⟶ X) (w : b ≫ p = q) (e : Frames X) :
    overSections p e ⊤ →ₗ[k] overSections q (pullFrames b e) ⊤ := by
  have h : b ≫ p = q ≫ baseMap k k := by
    rw [w]
    change q = q ≫ Spec.map (𝟙 _)
    rw [Spec.map_id, Category.comp_id]
  exact sectionMapOver p q b h e ⊤
private theorem nonunit_of_pull_zero {X Z : Scheme.{u}} {e : Frames X} (s : sections e ⊤)
    (c : Z ⟶ X) (hc : pullSections c e ⊤ s = 0) (y : Z) :
    ¬ IsUnit (s.val ⟨c y,trivial⟩) := by
  intro h
  have hz : (c.stalkMap y).hom (s.val ⟨c y,trivial⟩) = 0 :=
    congrArg (fun t : sections (pullFrames c e) (c ⁻¹ᵁ ⊤) => t.val ⟨y,trivial⟩) hc
  exact not_isUnit_zero (hz ▸ h.map (c.stalkMap y).hom)
/-- A trivial line over a scheme with only scalar global functions has a
one-dimensional space of sections. -/
def trivialSectionsEquiv {k : Type u} [Field k] {Z : Scheme.{u}} (r : Z ⟶ Spec (.of k))
    [IsIso r.appTop] (e : Frames Z) (he : (QuotientGroup.mk e : Picard.Group Z) = 1) :
    k ≃ₗ[k] overSections r e ⊤ := by
  have H : ∃ a, ∀ z, e.val z / a ∈ Picard.regularAt Z z := (QuotientGroup.eq_one_iff e).mp he
  let a := H.choose
  have ha := H.choose_spec
  let := Submission.Lib.FiniteProjectiveLineFiber.openScalars r (⊤ : Z.Opens)
  let := sectionScalars r e ⊤
  let A := Γ(Z,⊤)
  let f := (Scheme.ΓSpecIso (.of k)).inv ≫ r.appTop ≫ Z.presheaf.map (𝟙 _)
  have hbij : Function.Bijective (algebraMap k A) := ConcreteCategory.bijective_of_isIso f
  let l := LinearEquiv.ofBijective (Algebra.linearMap k A) hbij
  let g := frameEquiv e ⊤ a (fun x => ha x.val)
  have : IsScalarTower k A (sections e ⊤) := IsScalarTower.of_compHom ..
  exact l.trans (g.restrictScalars k)
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z : Scheme.{u}} [AlgebraicGeometry.IsReduced X]
  [IsIntegral Y] [NoetherianSpace Y] [IsLocallyNoetherian Y]
  {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} [SmoothOfRelativeDimension 1 q]
  {r : Z ⟶ Spec (.of k)} (b : Y ⟶ X) (c : Z ⟶ X) (wc : c ≫ p = r)
  (P : PencilCover q) (hd : ∀ x : Point Y, IsDiscreteValuationRing (Y.presheaf.stalk x.val))
include P in
/-- If the two components meet at more points than the degree of the line on
the first component, then its sections are determined on the second. -/
theorem restriction_injective (hcover : ∀ x : X, x ∈ Set.range b ∨ x ∈ Set.range c)
    (e : Frames X) (D : Point Y →₀ ℤ)
    (he : Picard.pull b (QuotientGroup.mk e) = lineClass hd (.ofAdd D))
    (S : Finset (Point Y)) (hcard : -OrderedDivisor.degree D < (S.card : ℤ))
    (hnodes : ∀ x ∈ S, b x.val ∈ Set.range c) : Function.Injective (branchMap p r c wc e) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  apply LinearMap.ker_eq_bot'.mpr
  intro s hs
  have hc : pullSections c e ⊤ s = 0 := hs
  have hb : pullSections b e ⊤ s = 0 := by
    apply eq_zero_of_too_many_zeros q P hd D he _ S hcard
    intro x hx hu
    have h : IsUnit (s.val ⟨b x.val,trivial⟩) := isUnit_of_map_unit (b.stalkMap x.val).hom _ hu
    obtain ⟨z,hz⟩ := hnodes x hx
    rw [← hz] at h
    exact nonunit_of_pull_zero s c hc z h
  apply eq_zero_of_vanishes s
  intro x
  obtain ⟨x,hx⟩ := x
  rcases hcover x with ⟨y,rfl⟩ | ⟨z,rfl⟩
  · exact nonunit_of_pull_zero s b hb y
  · exact nonunit_of_pull_zero s c hc z
include P wc in
/-- If the line on the other branch is trivial, the total space of sections
has dimension at most one. -/
theorem finrank_le_one_of_branches [IsIso r.appTop]
    (hcover : ∀ x : X, x ∈ Set.range b ∨ x ∈ Set.range c)
    (e : Frames X) (D : Point Y →₀ ℤ)
    (he : Picard.pull b (QuotientGroup.mk e) = lineClass hd (.ofAdd D))
    (hc : Picard.pull c (QuotientGroup.mk e) = 1)
    (S : Finset (Point Y)) (hcard : -OrderedDivisor.degree D < (S.card : ℤ))
    (hnodes : ∀ x ∈ S, b x.val ∈ Set.range c) :
    Module.finrank k (overSections p e ⊤) ≤ 1 := by
  let l := trivialSectionsEquiv r (pullFrames c e) hc
  let f := l.symm.toLinearMap.comp (branchMap p r c wc e)
  have hf : Function.Injective f :=
    l.symm.injective.comp (restriction_injective b c wc P hd hcover e D he S hcard hnodes)
  simpa using LinearMap.finrank_le_finrank_of_injective hf
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
