-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/EarlierQueries.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricEarlier
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.CoefficientClasses
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.RootClassEarlier
import Submission.Obl.br3_forced_root_gap_rate_improvement.IsotropicTest

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

noncomputable def earlierSite (j : GeometricIndex S r bstar) (i : Fin (F.roots j).n) :
    Fin (Fintype.card F.EarlierIndex) :=
  (Fintype.equivFin F.EarlierIndex) ⟨j, i⟩

theorem earlierSite_injective (j : GeometricIndex S r bstar) :
    Function.Injective (F.earlierSite j) := by
  intro i l h
  have h' := (Fintype.equivFin F.EarlierIndex).injective h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h').2

@[simp] theorem earlierRoot_earlierSite (j : GeometricIndex S r bstar)
    (i : Fin (F.roots j).n) : F.earlierRoot (F.earlierSite j i) = ⟨j, i⟩ :=
  (Fintype.equivFin F.EarlierIndex).symm_apply_apply _

/-- The literal part of the joined earlier physical observations belonging
to one geometric cell. The original synthesis is unchanged. -/
noncomputable abbrev earlierCellSystem
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (j : GeometricIndex S r bstar) :
    PacketSystem :=
  { F.earlierSystem color with
    m := (F.roots j).n
    c := fun i => (F.earlierSystem color).c (F.earlierSite j i)
    W := fun i => (F.earlierSystem color).W (F.earlierSite j i)
    Y := fun i => (F.earlierSystem color).Y (F.earlierSite j i)
    ψ := fun i => (F.earlierSystem color).ψ (F.earlierSite j i)
    scol := fun i => (F.earlierSystem color).scol (F.earlierSite j i) }

theorem earlierCellSystem_inClass
    {color : Fin (Fintype.card F.EarlierIndex) → ℕ} {Bₑ : ClassBounds}
    (hearlier : (F.earlierSystem color).InClass Bₑ) (j : GeometricIndex S r bstar) :
    (F.earlierCellSystem color j).InClass Bₑ :=
  PacketSystem.restrictObservations_inClass hearlier _ (F.earlierSite_injective j)

theorem earlierCellSystem_canonical (hS : S.InClass B)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (j : GeometricIndex S r bstar)
    (i : Fin (F.roots j).n) :
    (F.roots j).co i = (C : ℂ) * (F.earlierCellSystem color j).pairing i
      (F.earlierCellSystem color j).input := by
  have hh := F.earlierSystem_canonical hS color (F.earlierSite j i)
  rw [F.earlierRoot_earlierSite] at hh
  exact hh

theorem earlierCellSystem_mass (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (j : GeometricIndex S r bstar)
    (i : Fin (F.roots j).n) :
    ‖(F.roots j).co i‖ ^ 2 = C ^ 2 * (F.earlierCellSystem color j).mass i := by
  rw [F.earlierCellSystem_canonical hS color j i, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hC, mul_pow]
  rfl

theorem earlierCellSystem_log_mass (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (j : GeometricIndex S r bstar)
    (i : Fin (F.roots j).n) {mk ξ : ℝ} (hmk : 0 < mk)
    (hlo : mk * Real.exp (-(ξ * S.ℓ)) < ‖(F.roots j).co i‖ ^ 2) :
    0 < (F.earlierCellSystem color j).mass i ∧
      Real.log mk - ξ * S.ℓ - 2 * Real.log C ≤
        Real.log ((F.earlierCellSystem color j).mass i) := by
  have hpos : 0 < ‖(F.roots j).co i‖ ^ 2 :=
    (mul_pos hmk (Real.exp_pos _)).trans hlo
  have heq := F.earlierCellSystem_mass hS hC color j i
  have hm : 0 < (F.earlierCellSystem color j).mass i := by
    rw [heq] at hpos
    exact pos_of_mul_pos_right hpos (sq_nonneg C)
  have hl := Real.log_lt_log (mul_pos hmk (Real.exp_pos _)) hlo
  rw [Real.log_mul hmk.ne' (Real.exp_ne_zero _), Real.log_exp, heq,
    Real.log_mul (pow_ne_zero 2 hC.ne') hm.ne', Real.log_pow] at hl
  norm_num at hl
  exact ⟨hm, by linarith⟩

/-- The retained earlier law is constructed on the actual canonical
observations of one cell. Its entropy certificate uses the WHOLE greedy
assignment fibers even when the retained subset cuts across those fibers. -/
theorem exists_retained_earlier_cell (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (j : GeometricIndex S r bstar)
    {γ ξ : ℝ} {nm ng : ℕ} (hξ : 0 < ξ) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (hH : 0 ≤ (S.HP - r - 2 * bstar) / 2)
    (M : FiniteCut.GreedyCoefficientClasses (F.roots j).V (F.roots j).X
      (F.roots j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : Fin nm × Fin ng) (ret : Finset (Fin (F.roots j).n))
    (hret : ret ⊆ M.whole tag) (hne : ret.Nonempty) :
    ∃ (N : ℕ) (p : Fin (F.roots j).n → Fin N → ℝ) (D : Fin N → Aperture),
      (∀ i, (∑ a, p i a) = if i ∈ ret then 1 / (ret.card : ℝ) else 0) ∧
      (F.earlierCellSystem color j).EndpointLaw p D ∧
      Real.log (M.whole tag).card + (3 / 2 : ℝ) * Real.log (M.mass tag.1) +
        (1 / 2 : ℝ) * ((tag.2.val : ℝ) * ξ) * S.ℓ -
          (3 / 2 : ℝ) * Real.log (((M.whole tag).card : ℝ) / ret.card) + bstar * S.ℓ ≤
        (F.earlierCellSystem color j).scoreNat γ p D + 2 * ξ * S.ℓ +
          3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 := by
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hc : ∀ i : Fin (F.roots j).n,
      (F.earlierCellSystem color j).c i = geometricAnchor S r bstar j := by
    intro i
    change geometricAnchor S r bstar (F.earlierRoot (F.earlierSite j i)).1 = _
    rw [F.earlierRoot_earlierSite]
  have hV : ∀ i : Fin (F.roots j).n, (F.earlierCellSystem color j).W i =
      localVelocity (S.ε ^ bstar) (geometricVelocity S r bstar j) ((F.roots j).V i) := by
    intro i
    change localVelocity _ (geometricVelocity S r bstar (F.earlierRoot (F.earlierSite j i)).1)
      ((F.roots (F.earlierRoot (F.earlierSite j i)).1).V (F.earlierRoot (F.earlierSite j i)).2) = _
    rw [F.earlierRoot_earlierSite]
  have hX : ∀ i : Fin (F.roots j).n, (F.earlierCellSystem color j).Y i =
      localVelocity (S.ε ^ r * S.ε ^ bstar) (geometricPosition S r bstar j) ((F.roots j).X i) := by
    intro i
    change localVelocity _ (geometricPosition S r bstar (F.earlierRoot (F.earlierSite j i)).1)
      ((F.roots (F.earlierRoot (F.earlierSite j i)).1).X (F.earlierRoot (F.earlierSite j i)).2) = _
    rw [F.earlierRoot_earlierSite]
  have hanchor : geometricAnchor S r bstar j ∈ Set.Icc (0 : ℝ) 1 := by
    have hh : geometricAnchor S r bstar j ∈
        Set.Icc (S.ε ^ r / 2) (1 - S.ε ^ r / 2) :=
      (geometric_fiber_geometry hS r bstar hr hb j).2.1
    have he : 0 < S.ε ^ r := Real.rpow_pos_of_pos hS.1 r
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  apply FiniteCut.exists_retained_class_earlier_endpoint (F.earlierCellSystem color j)
    hS.1 hell r (geometricAnchor S r bstar j) bstar
    (geometricVelocity S r bstar j) (geometricPosition S r bstar j)
    (F.roots j).V (F.roots j).X rfl hc hanchor hV hX hb hH hC
    (F.roots j).co (F.earlierCellSystem_canonical hS color j) hξ
    (M.source tag) (M.whole tag) ret (by
      intro (i : Fin (F.roots j).n) hi
      exact (Finset.mem_filter.mp hi).1) hret hne
    (M.assignment tag.1)
  · intro (i : Fin (F.roots j).n) hi
    have hmem : i ∈ M.source tag :=
      (Finset.mem_filter.mp hi).1
    have hh := M.menu tag.1 i hmem
    change _ ∈ FiniteCut.meshMenu (F.roots j).V (F.roots j).X (M.source tag)
      S.ε ξ ((S.HP - r - 2 * bstar) / 2) ∧ _
    change _ ∈ FiniteCut.meshMenu (F.roots j).V (F.roots j).X (M.source tag)
      S.ε ξ ((F.localSystem j).HP / 2) ∧ _ at hh
    simpa only [FiniteCut.GreedyCoefficientClasses.source, F.localSystem_HP hS j] using hh
  · exact M.fiber tag.1 tag.2
  · exact M.mass_pos tag.1
  · intro (i : Fin (F.roots j).n) hi
    exact (M.whole_mass_bounds tag i (hret hi)).1

/-- Exact natural-width isotropic replacement on any retained physical
class. It uses the original input and the same canonical observations. -/
theorem exists_isotropic_earlier_cell (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (j : GeometricIndex S r bstar)
    {γ ξ : ℝ} {nm ng : ℕ} (hrt : r ≤ S.HP)
    (M : FiniteCut.GreedyCoefficientClasses (F.roots j).V (F.roots j).X
      (F.roots j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : Fin nm × Fin ng) (ret : Finset (Fin (F.roots j).n))
    (hret : ret ⊆ M.whole tag) (hne : ret.Nonempty) :
    ∃ (p : Fin (F.roots j).n → Fin (F.roots j).n → ℝ)
      (D : Fin (F.roots j).n → Aperture),
      (F.earlierCellSystem color j).EndpointLaw p D ∧
      (∀ i, (∑ a, p i a) = if i ∈ ret then 1 / (ret.card : ℝ) else 0) ∧
      (∀ a, (D a).b = (S.HP - r) / 2 ∧ (D a).a = (S.HP - r) / 2) ∧
      Real.log ret.card + (3 / 2 : ℝ) *
        (Real.log (M.mass tag.1) - ξ * S.ℓ - 2 * Real.log C) +
          ((S.HP - r) / 2) * S.ℓ ≤ (F.earlierCellSystem color j).scoreNat γ p D := by
  exact exists_uniform_isotropic_endpoint (F.earlierCellSystem color j) hne hS.1 hrt γ _
    (fun i hi => F.earlierCellSystem_log_mass hS hC color j i (M.mass_pos tag.1)
      (M.whole_mass_bounds tag i (hret hi)).1)

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
