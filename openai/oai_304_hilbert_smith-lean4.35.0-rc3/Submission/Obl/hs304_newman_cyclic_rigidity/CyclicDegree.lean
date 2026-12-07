import Submission.Obl.hs304_newman_cyclic_rigidity.CoverDegree
import Submission.Seed.HSPort.hs_newman.Cyclic.GermActions

/-! The free cyclic covering argument of the seed `CyclicDegree` module,
with its Euclidean dimension made explicit. -/

open Submission.Seed.HSPort.hs_newman

set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology

noncomputable section

namespace Submission.Obl.hs304_newman_cyclic_rigidity

variable {X : Type} [TopologicalSpace X] [T2Space X] [RegularSpace X]
variable [LocallyCompactSpace X] [Nonempty X]

/-- A free prime-order symmetry preserving the source orientation forces the
local degree to be a multiple of that prime. -/
theorem cyclic_dvd_localDegree (k : ℕ)
    {W : Set (EuclideanSpace ℝ (Fin (k + 2)))} {f : C(closure W, EuclideanSpace ℝ (Fin (k + 2)))}
    {y : EuclideanSpace ℝ (Fin (k + 2))} (D : CompactifiedLocalMap W f y)
    (i : C(X, EuclideanSpace ℝ (Fin (k + 2)))) (hi : IsOpenEmbedding i)
    (g : X ≃ₜ X) {p : ℕ} (hp : Nat.Prime p)
    (hperiod : (g : X → X)^[p] = id) (hfree : ∀ x, g x ≠ x)
    (hg : Cyclic.Relative.pushLocalFamily g
      (fun x => (Relative.embeddedEuclideanCoordinate k i hi x).symm 1) =
        fun x => (Relative.embeddedEuclideanCoordinate k i hi x).symm 1)
    (F : C(X, EuclideanSpace ℝ (Fin (k + 2)))) (hFg : ∀ x, F (g x) = F x)
    (hK : IsCompact (F ⁻¹' {y}))
    (hD : MapsTo D.map (OnePoint.some '' (i '' (F ⁻¹' {y})))ᶜ
      ({((0 : EuclideanSpace ℝ (Fin (k + 2))) : OnePoint _)}ᶜ))
    (hmap : ∀ x, D.map (OnePoint.some (i x)) = ballCollapse y D.radius (F x)) :
    (p : ℤ) ∣ D.degree (Relative.orientedEuclideanCoordinate k) := by
  classical
  let G := Subgroup.zpowers g
  letI : Finite G := Cyclic.finite_cyclic_group g hp.pos hperiod
  letI : Fintype G := Fintype.ofFinite G
  letI : ContinuousConstSMul G X := ⟨fun a => a.val.continuous⟩
  let Q := Quotient (MulAction.orbitRel G X)
  let π : C(X, Q) := ⟨Quotient.mk _, continuous_quot_mk⟩
  letI : T2Space Q := inferInstance
  have hπ : IsQuotientCoveringMap π G := Cyclic.cyclic_quotient_covering g hp hperiod hfree
  let Fbar : C(Q, EuclideanSpace ℝ (Fin (k + 2))) := Cyclic.quotientMap g hp.pos hperiod F hFg
  let L : Set Q := Fbar ⁻¹' {y}
  have hL : IsCompact L := by
    have hLeq : L = π '' (F ⁻¹' {y}) := by
      ext b
      obtain ⟨x, rfl⟩ := hπ.surjective b
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x', hx', heq⟩
        exact (congrArg Fbar heq).symm.trans hx'
    rw [hLeq]
    exact hK.image π.continuous
  have hsym : ∀ x x', π x = π x' → ∃ a : X ≃ₜ X,
      (∀ z, π (a z) = π z) ∧ a x = x' ∧
        Cyclic.Relative.pushLocalFamily a
          (fun x => (Relative.embeddedEuclideanCoordinate k i hi x).symm 1) =
          fun x => (Relative.embeddedEuclideanCoordinate k i hi x).symm 1 := by
    intro x x' hxx
    obtain ⟨a, ha⟩ := hπ.apply_eq_iff_mem_orbit.mp hxx.symm
    refine ⟨Homeomorph.smul a, fun z => hπ.map_smul a, ha, ?_⟩
    have heq : Homeomorph.smul a = a.val := by ext z; rfl
    rw [heq]
    exact Cyclic.Relative.pushLocalFamily_cyclic _ g hg hp.pos hperiod a
  let q : C(Q, OnePoint (EuclideanSpace ℝ (Fin (k + 2)))) := (ballCollapse y D.radius).comp Fbar
  have hq : MapsTo q Lᶜ ({((0 : EuclideanSpace ℝ (Fin (k + 2))) : OnePoint _)}ᶜ) := by
    intro b hb hzero
    apply hb
    exact (ballCollapse_eq_zero_iff y (Fbar b) D.radius D.radius_pos.ne').mp hzero
  have heq : D.map.comp (Relative.finiteInclusion.comp i) = q.comp π := by
    ext x
    exact hmap x
  have hd := covering_dvd_localDegree k D i hi π
    (IsQuotientCoveringMap.isCoveringMap π G hπ) hπ.surjective
    (Cyclic.nonempty_quotient_coverChart π hπ) hsym L hL hK hD q hq heq
  have hc : Fintype.card G = p := by
    rw [← Nat.card_eq_fintype_card]
    exact Cyclic.card_cyclic_group g hp hperiod hfree
  rwa [hc] at hd

end Submission.Obl.hs304_newman_cyclic_rigidity
