import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DeckBaseChange
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace DeckAction
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard Picard FrameDescent
universe u
noncomputable section
variable {X Y : Scheme.{u}} {q : Y ⟶ X} {G : Type*} [Group G] (A : DeckAction q G)
theorem principal_of_invariant (units : A.DescendsUnits) [Flat q] [Surjective q]
    (E : LocalEquations.equations (regularAt X)) (d : Families Y)
    (triv : ∀ y, pullFamilies q (E.val (q y)) / d ∈ regularAt Y y)
    (fixed : ∀ g, pullFamilies (A.hom g) d = d) : (QuotientGroup.mk E : Picard.Group X) = 1 := by
  choose U hx hU using FrameSections.exists_frame_neighborhood E
  have unitsOn (x : X) : ∃ s : Families X, (∀ z ∈ U x, s ∈ regularAt X z) ∧
      ∀ y ∈ q ⁻¹ᵁ U x, pullFamilies q s y = (pullFamilies q (E.val x) / d) y := by
    apply units (U x) (pullFamilies q (E.val x) / d)
    · intro y hy
      have h := regular_pull q y _ (hU x ⟨q y,hy⟩)
      rw [map_div] at h
      convert (regularAt Y y).div_mem (triv y) h using 1
      apply Additive.ofMul.injective
      simp
    · intro g y _
      rw [map_div, RegularFamilies.pull_comp, A.over, fixed]
  choose b reg hb using unitsOn
  let v : Families X := fun z => E.val z z / b z z
  have hv (y : Y) : pullFamilies q v y = d y := by
    change (Units.map (q.stalkMap y).hom.toMonoidHom) (E.val (q y) (q y) / b (q y) (q y)) = _
    rw [map_div]
    change pullFamilies q (E.val (q y)) y / pullFamilies q (b (q y)) y = _
    rw [hb (q y) y (hx (q y))]
    simp
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨v, fun x => RegularFamilies.regular_of_eventuallyEq (b := b x) ?_ (reg x x (hx x))⟩
  filter_upwards [(U x).isOpen.mem_nhds (hx x)] with z hz
  obtain ⟨y,rfl⟩ := q.surjective z
  apply Units.ext
  apply injective_stalk q y
  change (pullFamilies q (E.val x / v) y).val = (pullFamilies q (b x) y).val
  rw [map_div, hb x y hz]
  change (pullFamilies q (E.val x) y / pullFamilies q v y).val = _
  rw [hv]
  rfl
variable {T B : Scheme.{u}} {p : X ⟶ T} {m : T ⟶ X} {p' : Y ⟶ B} {m' : B ⟶ Y} {t : B ⟶ T}
theorem eq_one_of_marked_pull [Fintype G] (hA : A.FiniteTorsor) (cm : m ≫ p = 𝟙 _)
    (cm' : m' ≫ p' = 𝟙 _) (w : m' ≫ q = t ≫ m) (τ : G → (B ⟶ B))
    (equiv : ∀ g, m' ≫ A.hom g = τ g ≫ m')
    (hp' : Mazur__abelian_hom_connected_finite_factor.IsoOnSections p')
    (L : Picard.Group X) (hm : Picard.pull m L = 1) (hL : Picard.pull q L = 1) : L = 1 := by
  obtain ⟨E, marked, he⟩ := exists_marked p m cm L hm
  let e := pullFrames q E.val
  have markE : IsMarked m' e := by
    intro y
    change pullFamilies m' (pullFamilies q (E.val (q (m' y)))) = 1
    rw [RegularFamilies.pull_comp, w, ← RegularFamilies.pull_comp,
      show q (m' y) = m (t y) from congr($(w) y), marked, map_one]
  have r : Represents (𝟙 Y) e (Picard.pull q L) := by
    apply Represents.pullFrames
    rw [Category.id_comp, ← he]
    exact pull_represents q E
  have r' := mk_represents (1 : LocalEquations.equations (regularAt Y))
  obtain ⟨b, hb⟩ := (identifies_iff_eq _ r r').mpr hL
  have h := unique_marked_change p' m' cm' hp' markE (f := 1) (fun y => map_one _)
    ⟨b,fun y _ => hb y ⟨y,rfl⟩⟩
  obtain ⟨d,⟨hd,hdm⟩,uni⟩ := h
  have := hA.finite
  have := hA.etale
  have := hA.surjective
  rw [← he]
  apply A.principal_of_invariant (A.descendsUnits hA.transitive) E d
  · intro y
    change e y / d ∈ regularAt Y y
    simpa only [Pi.one_apply, div_one] using hd y trivial
  · intro g
    apply uni
    have z := hd.pull (A.hom g)
    change Identifies _ (pullFrames (A.hom g) (pullFrames q E.val)) _ _ at z
    rw [pullFrames_comp, A.over, map_one] at z
    refine ⟨fun y _ => z y trivial, ?_⟩
    rw [RegularFamilies.pull_comp, equiv, ← RegularFamilies.pull_comp, hdm, map_one]
end
end DeckAction
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
