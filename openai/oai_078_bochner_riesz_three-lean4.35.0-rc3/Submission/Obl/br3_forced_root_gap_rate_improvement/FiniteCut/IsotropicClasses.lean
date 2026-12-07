-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/IsotropicClasses.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.ClassRootSystems
import Submission.Obl.br3_forced_root_gap_rate_improvement.NearIsotropicRoot
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Basic

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators

namespace GreedyCoefficientClasses

/-- A nonempty greedy class meets the natural isotropic cap. Its
rounded cap maximum therefore lies above the isotropic weight, up to
the two mesh errors in the actual cap-count estimate. -/
theorem isotropic_lower {n nm ng : ℕ} {V X : Fin n → E2} {co : Fin n → ℂ}
    {pop : Finset (Fin n)} {ε ℓ γ H ξ : ℝ}
    (M : GreedyCoefficientClasses V X co pop ε ℓ γ H ξ nm ng)
    (hε : 0 < ε) (hε1 : ε < 1) (hℓ : 0 < ℓ) (hH : 0 ≤ H) (hξ : 0 < ξ)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (tag : Fin nm × Fin ng)
    (hne : (M.whole tag).Nonempty) :
    2 * H - 2 * ξ ≤ (tag.2.val : ℝ) * ξ := by
  have hh := isotropic_weight_le_cap_parameter V X (M.whole tag) hne hε hℓ hH
    (M.cap_count hε hε1 hξ hγ hγ1 hℓ tag)
  linarith

/-- The near-isotropic root bound for a literal retained subset. Width
conditions are needed only on occupied aperture labels, just as in
`RootTest.WidthsGe`; no condition is imposed on unused labels. -/
theorem retained_rootTest_near_isotropic {S : PacketSystem} {B : ClassBounds}
    {γ ξ : ℝ} {nm ng : ℕ}
    (M : GreedyCoefficientClasses S.V S.X S.co Finset.univ S.ε S.ℓ γ (S.HP / 2) ξ nm ng)
    (hB : B.Valid) (hS : S.InClass B) (hγ : 0 ≤ γ)
    (tag : Fin nm × Fin ng) (ret : Finset (Fin S.n))
    (hret : ret ⊆ M.whole tag) (hne : ret.Nonempty)
    (Q : RootTest (Cut.PacketSystem.restrictRoots S ret)) (hQ : Q.Valid)
    {α : ℝ} (hα : 0 ≤ α) (hwide : Q.WidthsGe (S.HP / 2 - α)) :
    Q.score γ ≤ Real.log ret.card + (3 / 2 : ℝ) * Real.log (M.mass tag.1) +
      (S.HP / 2) * S.ℓ + 2 * α * S.ℓ +
        (1 / 2 : ℝ) * Real.log (18 ^ 4 * (B.J : ℝ)) := by
  classical
  let T := Cut.PacketSystem.restrictRoots S ret
  let color : Fin S.n → Fin B.J := fun i => ⟨S.col i, hS.2.2.2.2.2.2.2.2.1 i⟩
  have hmem (i : Fin S.n) (hi : 0 < ∑ j, Q.q i j) : i ∈ ret := by
    obtain ⟨j, _, hij⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun j _ => hQ.1 i j)).mp hi
    have hco := (hQ.2.2.2 i j hij).1
    by_contra hn
    apply hco
    simp [Cut.PacketSystem.restrictRoots, hn]
  have hsep (i l : Fin S.n) (hil : i ≠ l) (hc : color i = color l) :
      S.ε ^ (S.HP / 2) ≤ ‖S.V i - S.V l‖ ∨
        S.ε ^ (S.HP / 2) ≤ ‖S.X i - S.X l‖ := by
    have hh := hS.2.2.2.2.2.2.2.2.2.1 i l hil (congrArg Fin.val hc)
    simpa only [PacketSystem.ρ0_eq_rpow_HP_half S hS.1 hS.2.1
      (by linarith [hS.2.2.1] : 0 < S.lam)] using hh
  apply rootScoreNat_near_isotropic Q.q T.co γ S.ε (S.HP / 2) α Q.b Q.a
    ret.card (18 ^ 4 * (B.J : ℝ)) (M.mass tag.1) hQ.1 hQ.2.1 hS.1 hS.2.1 hγ
    (Nat.cast_pos.mpr hne.card_pos) (by have := hB.2.2.2.2.2.1; positivity)
    (M.mass_pos tag.1)
  · exact_mod_cast Finset.card_le_card (show
        Finset.univ.filter (fun i : Fin S.n => 0 < ∑ j, Q.q i j) ⊆ ret from
      fun i hi => hmem i (Finset.mem_filter.mp hi).2)
  · intro j hj
    obtain ⟨i, _, hij⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun i _ => hQ.1 i j)).mp hj
    apply near_isotropic_root_count
      (Finset.univ.filter (fun i : Fin S.n => 0 < Q.q i j)) S.V S.X color
      hS.1 hS.2.1 hα (hwide i j hij) (hQ.2.2.1 j).2.1
      (fun i _ l _ hil hc => hsep i l hil hc) (Q.U j) (Q.z j) (Q.w j)
    · intro i hi
      exact (hQ.2.2.2 i j (Finset.mem_filter.mp hi).2).2.1
    · intro i hi
      exact (hQ.2.2.2 i j (Finset.mem_filter.mp hi).2).2.2
  · intro i hi
    have hir := hmem i hi
    have hco := M.whole_mass_bounds tag i (hret hir)
    dsimp only [T, Cut.PacketSystem.restrictRoots]
    simp only [if_pos hir]
    exact ⟨(mul_pos (M.mass_pos tag.1) (Real.exp_pos _)).trans hco.1, hco.2⟩
  · intro j
    exact (hQ.2.2.1 j).2

end GreedyCoefficientClasses

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
