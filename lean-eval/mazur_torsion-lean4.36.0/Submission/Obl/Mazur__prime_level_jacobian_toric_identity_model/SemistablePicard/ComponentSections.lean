import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BalancedSeparation
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BalancedSeparation
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections
noncomputable section
universe u
variable {Z : Scheme.{u}}
/-- On a reduced scheme a nonzero section of a line generates at some point. -/
theorem nonempty_unitOpen [IsReduced Z] {e : Frames Z} {s : sections e ⊤} (hs : s ≠ 0) :
    ((unitOpen s : Z.Opens) : Set Z).Nonempty := by
  by_contra! h
  apply hs
  apply Subtype.ext
  funext x
  obtain ⟨V,hx,i,t,ht⟩ := s.prop x
  have he (y : V) : s.val ⟨y.val,i y.prop⟩ * ((e.val x.val y.val)⁻¹).val = germs V t y := ht y
  have hz : Z.basicOpen t = ⊥ := by
    apply le_bot_iff.mp
    intro y hy
    have hy' := Z.basicOpen_le t hy
    have hu : IsUnit (germs V t ⟨y,hy'⟩) := (Z.mem_basicOpen t y hy').mp hy
    rw [← he] at hu
    exact Set.notMem_empty y (h ▸ (show y ∈ (unitOpen s : Set Z) from ⟨i hy',isUnit_of_mul_isUnit_left hu⟩))
  have ht₀ := eq_zero_of_basicOpen_eq_bot t hz
  have h₀ := he ⟨x.val,hx⟩
  rw [ht₀, map_zero] at h₀
  exact ((e.val x.val x.val)⁻¹).isUnit.mul_left_eq_zero.mp h₀
variable {ι : Type*} [Finite ι] (B : ι → Scheme.{u}) (f : ∀ i, B i ⟶ Z)
  (closed : ∀ i, IsClosed (Set.range (f i))) (cover : ∀ z : Z, ∃ i, z ∈ Set.range (f i))
include closed cover
/-- Nonzero generation on each member of a finite closed cover descends to a
reduced connected scheme. This applies to the two marked projective branches. -/
theorem NonzeroGenerates.of_cover [IsReduced Z] [PreconnectedSpace Z] {L : Picard.Group Z}
    (hL : ∀ i, NonzeroGenerates (Picard.pull (f i) L)) : NonzeroGenerates L := by
  classical
  intro e he s hs
  let O : Z.Opens := unitOpen s
  have inside (i : ι) {y : B i} (hy : f i y ∈ O) : Set.range (f i) ⊆ (O : Set Z) := by
    let a := pullSections (f i) e ⊤ s
    have hunit {z : B i} : IsUnit (a.val ⟨z,trivial⟩) ↔ IsUnit (s.val ⟨f i z,trivial⟩) :=
      isUnit_map_iff ((f i).stalkMap z).hom _
    obtain ⟨_,hy'⟩ := hy
    have ha : a ≠ 0 := fun hz ↦ (hunit.mpr hy').ne_zero (congrArg (fun w ↦
      (w : sections (pullFrames (f i) e) ⊤).val ⟨y,trivial⟩) hz)
    have hgen := hL i (pullFrames (f i) e) (congrArg (Picard.pull (f i)) he) a ha
    rintro _ ⟨z,rfl⟩
    exact ⟨trivial,hunit.mp (hgen ⟨z,trivial⟩)⟩
  let J := {i : ι // Set.range (f i) ⊆ (O : Set Z)}
  have hO : (O : Set Z) = ⋃ j : J, Set.range (f j.val) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,y,rfl⟩ := cover z
      exact Set.mem_iUnion.mpr ⟨⟨i,inside i hz⟩,⟨y,rfl⟩⟩
    · rintro hz
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
      exact j.prop hj
  have hc : IsClosed (O : Set Z) := hO ▸ isClosed_iUnion_of_finite (fun j : J ↦ closed j.val)
  have hall := (isClopen_iff.mp ⟨hc,O.isOpen⟩).resolve_left (nonempty_unitOpen hs).ne_empty
  intro x
  have hx : x.val ∈ (O : Set Z) := by rw [hall]; trivial
  exact hx.choose_spec
/-- Trivial restrictions to scalar projective components give the nonvanishing
criterion used in separated_of_generates, over arbitrary algebraically closed residue fields. -/
theorem NonzeroGenerates.of_trivial_components [IsReduced Z] [PreconnectedSpace Z]
    {k : Type u} [Field k] (q : ∀ i, B i ⟶ Spec (.of k)) [∀ i, IsReduced (B i)]
    [∀ i, IsIso (q i).appTop] {L : Picard.Group Z} (hL : ∀ i, Picard.pull (f i) L = 1) :
    NonzeroGenerates L :=
  NonzeroGenerates.of_cover B f closed cover fun i ↦ NonzeroGenerates.of_torsion (q i) (by
    rw [hL]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BalancedSeparation
