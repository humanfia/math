-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/CyclicDegree.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.CoverDegree
public import Submission.Seed.HSPort.hs_newman.Cyclic.GermActions

/-!
# Divisibility of local degree under a free cyclic symmetry

The source can be any open subspace embedded in Euclidean three-space.
-/

public section

set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology

noncomputable section

namespace Submission.Seed.HSPort.hs_newman

variable {X : Type} [TopologicalSpace X] [T2Space X] [RegularSpace X]
variable [LocallyCompactSpace X] [Nonempty X]

/-- A free prime-order symmetry preserving the source orientation forces the
local degree to be a multiple of that prime. -/
theorem cyclic_dvd_localDegree
    {W : Set (EuclideanSpace ℝ (Fin 3))} {f : C(closure W, EuclideanSpace ℝ (Fin 3))}
    {y : EuclideanSpace ℝ (Fin 3)} (D : CompactifiedLocalMap W f y)
    (i : C(X, EuclideanSpace ℝ (Fin 3))) (hi : IsOpenEmbedding i)
    (g : X ≃ₜ X) {p : ℕ} (hp : Nat.Prime p)
    (hperiod : (g : X → X)^[p] = id) (hfree : ∀ x, g x ≠ x)
    (hg : Cyclic.Relative.pushLocalFamily g
      (fun x => (Relative.embeddedEuclideanCoordinate 1 i hi x).symm 1) =
        fun x => (Relative.embeddedEuclideanCoordinate 1 i hi x).symm 1)
    (F : C(X, EuclideanSpace ℝ (Fin 3))) (hFg : ∀ x, F (g x) = F x)
    (hK : IsCompact (F ⁻¹' {y}))
    (hD : MapsTo D.map (OnePoint.some '' (i '' (F ⁻¹' {y})))ᶜ
      ({((0 : EuclideanSpace ℝ (Fin 3)) : OnePoint _)}ᶜ))
    (hmap : ∀ x, D.map (OnePoint.some (i x)) = ballCollapse y D.radius (F x)) :
    (p : ℤ) ∣ D.degree (Relative.orientedEuclideanCoordinate 1) := by
  classical
  let G := Subgroup.zpowers g
  letI : Finite G := Cyclic.finite_cyclic_group g hp.pos hperiod
  letI : Fintype G := Fintype.ofFinite G
  letI : ContinuousConstSMul G X := ⟨fun a => a.val.continuous⟩
  let Q := Quotient (MulAction.orbitRel G X)
  let π : C(X, Q) := ⟨Quotient.mk _, continuous_quot_mk⟩
  letI : T2Space Q := inferInstance
  have hπ : IsQuotientCoveringMap π G := Cyclic.cyclic_quotient_covering g hp hperiod hfree
  let Fbar : C(Q, EuclideanSpace ℝ (Fin 3)) := Cyclic.quotientMap g hp.pos hperiod F hFg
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
          (fun x => (Relative.embeddedEuclideanCoordinate 1 i hi x).symm 1) =
          fun x => (Relative.embeddedEuclideanCoordinate 1 i hi x).symm 1 := by
    intro x x' hxx
    obtain ⟨a, ha⟩ := hπ.apply_eq_iff_mem_orbit.mp hxx.symm
    refine ⟨Homeomorph.smul a, fun z => hπ.map_smul a, ha, ?_⟩
    have heq : Homeomorph.smul a = a.val := by ext z; rfl
    rw [heq]
    exact Cyclic.Relative.pushLocalFamily_cyclic _ g hg hp.pos hperiod a
  let q : C(Q, OnePoint (EuclideanSpace ℝ (Fin 3))) := (ballCollapse y D.radius).comp Fbar
  have hq : MapsTo q Lᶜ ({((0 : EuclideanSpace ℝ (Fin 3)) : OnePoint _)}ᶜ) := by
    intro b hb hzero
    apply hb
    exact (ballCollapse_eq_zero_iff y (Fbar b) D.radius D.radius_pos.ne').mp hzero
  have heq : D.map.comp (Relative.finiteInclusion.comp i) = q.comp π := by
    ext x
    exact hmap x
  have hd := covering_dvd_localDegree D i hi π
    (IsQuotientCoveringMap.isCoveringMap π G hπ) hπ.surjective
    (Cyclic.nonempty_quotient_coverChart π hπ) hsym L hL hK hD q hq heq
  have hc : Fintype.card G = p := by
    rw [← Nat.card_eq_fintype_card]
    exact Cyclic.card_cyclic_group g hp hperiod hfree
  rwa [hc] at hd

end Submission.Seed.HSPort.hs_newman
