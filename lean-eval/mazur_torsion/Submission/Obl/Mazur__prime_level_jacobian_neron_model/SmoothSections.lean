import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SmoothTrait
import Submission.Lib.ValuativeHomExtension
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory Limits IsLocalRing MonoidalCategory
open Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev genericPointMap (R K : Type u) [CommRing R] [Field K] [Algebra R K] :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))
variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
theorem generic_or_special (s : Spec (.of R)) :
    s ∈ Set.range (genericPointMap R K) ∨ s = closedPoint R := by
  by_cases h : s.asIdeal = ⊥
  · left
    exact ⟨⟨⊥, inferInstance⟩, PrimeSpectrum.ext <| h ▸
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)⟩
  · right
    exact PrimeSpectrum.ext <|
      ((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime R).mp inferInstance).2.unique
        ⟨h, s.isPrime⟩ ⟨IsDiscreteValuationRing.not_a_field R, (maximalIdeal.isMaximal R).isPrime⟩
variable [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
/-- In a Jacobson space every inhabited constructible set contains a closed point. -/
theorem constructible_closed_point {T : Type*} [TopologicalSpace T] [JacobsonSpace T]
    (C : Set T) (hC : Topology.IsConstructible C) :
    C.Nonempty → (C ∩ closedPoints T).Nonempty := by
  induction C, hC using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun s hs t ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun s hs t ht ↦ ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    exact fun hn ↦ nonempty_inter_closedPoints hn
      (hU.1.isLocallyClosed.inter hV.1.isClosed_compl.isLocallyClosed)
  | sup s _ t _ hs ht =>
    rintro ⟨x, (hx | hx)⟩
    · obtain ⟨y, hy, hc⟩ := hs ⟨x, hx⟩
      exact ⟨y, Or.inl hy, hc⟩
    · obtain ⟨y, hy, hc⟩ := ht ⟨x, hx⟩
      exact ⟨y, Or.inr hy, hc⟩
private theorem eq_univ_of_sections (W : Over (Spec (.of R))) [Smooth W.hom] (U : Set W.left)
    (hgen : Set.range (pullback.fst W.hom (genericPointMap R K)) ⊆ U)
    (hsec : ∀ s : 𝟙_ (Over (Spec (.of R))) ⟶ W, s.left (closedPoint R) ∈ U)
    (hclosed : let v := pullback.fst W.hom (Spec.map (CommRingCat.ofHom (residue R)))
               (v ⁻¹' U)ᶜ.Nonempty → ((v ⁻¹' U)ᶜ ∩ closedPoints _).Nonempty) :
    U = Set.univ := by
  let k := ResidueField R
  let j := Spec.map (CommRingCat.ofHom (residue R))
  let v := pullback.fst W.hom j
  let p := pullback.snd W.hom j
  have hj (z : Spec (.of k)) : j z = closedPoint R := PrimeSpectrum.comap_residue R z
  have hsp (z : (pullback W.hom j : Scheme.{u})) : v z ∈ U := by
    by_contra hn
    obtain ⟨y, hy, hc⟩ := hclosed ⟨z, hn⟩
    let a := pointOfClosedPoint p y hc
    have ha : (a ≫ v) ≫ W.hom = j := by
      rw [Category.assoc, pullback.condition, ← Category.assoc,
        show a ≫ p = 𝟙 _ from pointOfClosedPoint_comp .., Category.id_comp]
    obtain ⟨s, hs, hs'⟩ := lift_smooth_residue_section R W.hom (a ≫ v) ha
    let b : 𝟙_ (Over (Spec (.of R))) ⟶ W := Over.homMk s hs
    have h := hsec b
    change s (closedPoint R) ∈ U at h
    rw [← hj (closedPoint k), ← Scheme.Hom.comp_apply, show j ≫ s = a ≫ v from hs',
      Scheme.Hom.comp_apply, show a (closedPoint k) = y from pointOfClosedPoint_apply ..] at h
    exact hy h
  apply Set.eq_univ_of_forall
  intro x
  rcases generic_or_special R K (W.hom x) with hg | hs
  · apply hgen
    rw [Scheme.Pullback.range_fst]; exact hg
  · obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := j) x
      (closedPoint k) (hs.trans (hj _).symm)
    exact hz ▸ hsp z
/-- An open containing the generic fiber and the centers of all sections of a
smooth scheme over a complete DVR with algebraically closed residue field is the whole scheme. -/
theorem opens_eq_top_of_sections (W : Over (Spec (.of R))) [Smooth W.hom] (U : W.left.Opens)
    (hgen : Set.range (pullback.fst W.hom (genericPointMap R K)) ⊆ U)
    (hsec : ∀ s : 𝟙_ (Over (Spec (.of R))) ⟶ W, s.left (closedPoint R) ∈ U) :
    U = ⊤ := by
  let j := Spec.map (CommRingCat.ofHom (residue R))
  have : JacobsonSpace (pullback W.hom j : Scheme.{u}) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd W.hom j)
  apply SetLike.coe_injective
  exact eq_univ_of_sections R K W U hgen hsec fun h ↦ nonempty_inter_closedPoints h
    (U.isOpen.preimage (pullback.fst W.hom j).continuous).isClosed_compl.isLocallyClosed
/-- Constructible subsets on smooth tests are also detected by generic points and
integral sections. This applies in particular to finite-type images. -/
theorem constructible_eq_univ_of_sections (W : Over (Spec (.of R))) [Smooth W.hom]
    (U : Set W.left) (hU : Topology.IsConstructible U)
    (hgen : Set.range (pullback.fst W.hom (genericPointMap R K)) ⊆ U)
    (hsec : ∀ s : 𝟙_ (Over (Spec (.of R))) ⟶ W, s.left (closedPoint R) ∈ U) :
    U = Set.univ := by
  let j := Spec.map (CommRingCat.ofHom (residue R))
  have : JacobsonSpace (pullback W.hom j : Scheme.{u}) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd W.hom j)
  apply eq_univ_of_sections R K W U hgen hsec
  exact constructible_closed_point _ ((pullback.fst W.hom j).isConstructible_preimage hU).compl
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
