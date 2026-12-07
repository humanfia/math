import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.EarlierQueries
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.MergedMixture
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.AssignedGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Fixed.RetainedEarlierMetadata

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

/-- Literal earlier coordinates in one nominal geometric cell. -/
theorem earlierCellSystem_coordinates (hS : S.InClass B) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (j : GeometricIndex S r bstar) :
    (∀ i, (F.earlierCellSystem color j).c i = geometricAnchor S r bstar j) ∧
    (∀ i, (F.earlierCellSystem color j).W i =
      FiniteCut.localVelocity (S.ε ^ bstar) (geometricVelocity S r bstar j) ((F.roots j).V i)) ∧
    (∀ i, (F.earlierCellSystem color j).Y i =
      FiniteCut.localVelocity (S.ε ^ r * S.ε ^ bstar) (geometricPosition S r bstar j)
        ((F.roots j).X i)) ∧
    geometricAnchor S r bstar j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    change geometricAnchor S r bstar (F.earlierRoot (F.earlierSite j i)).1 = _
    rw [F.earlierRoot_earlierSite]
  · intro i
    change FiniteCut.localVelocity _
      (geometricVelocity S r bstar (F.earlierRoot (F.earlierSite j i)).1)
      ((F.roots (F.earlierRoot (F.earlierSite j i)).1).V
        (F.earlierRoot (F.earlierSite j i)).2) = _
    rw [F.earlierRoot_earlierSite]
  · intro i
    change FiniteCut.localVelocity _
      (geometricPosition S r bstar (F.earlierRoot (F.earlierSite j i)).1)
      ((F.roots (F.earlierRoot (F.earlierSite j i)).1).X
        (F.earlierRoot (F.earlierSite j i)).2) = _
    rw [F.earlierRoot_earlierSite]
  · have hh : geometricAnchor S r bstar j ∈
        Set.Icc (S.ε ^ r / 2) (1 - S.ε ^ r / 2) :=
      (geometric_fiber_geometry hS r bstar hr hb j).2.1
    have he : 0 < S.ε ^ r := Real.rpow_pos_of_pos hS.1 r
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

/-- The actual retained earlier law uses the prechosen assignments.
Every positive row exposes precisely its assigned frame and its two
assigned depths, shifted only by the common nominal depth bstar. -/
theorem exists_assigned_retained_earlier_cell (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (j : GeometricIndex S r bstar)
    {γ ξ : ℝ} {nm ng : ℕ} (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (M : FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (G : M.AssignedGeometry) (tag : Fin nm × Fin ng)
    (ret : Finset (Fin (F.roots j).n)) (hret : ret ⊆ M.whole tag) (hne : ret.Nonempty) :
    ∃ (N : ℕ) (p : Fin (F.roots j).n → Fin N → ℝ) (D : Fin N → Aperture),
      (∀ i, (∑ a, p i a) = if i ∈ ret then 1 / (ret.card : ℝ) else 0) ∧
      (F.earlierCellSystem color j).EndpointLaw p D ∧
      (∀ i a, 0 < p i a → i ∈ ret ∧
        (D a).U = (G.aperture (G.assignment i)).U ∧
        (D a).b = bstar + (G.aperture (G.assignment i)).b ∧
        (D a).a = bstar + (G.aperture (G.assignment i)).a) ∧
      Real.log (M.whole tag).card + (3 / 2 : ℝ) * Real.log (M.mass tag.1) +
        (1 / 2 : ℝ) * ((tag.2.val : ℝ) * ξ) * S.ℓ -
          (3 / 2 : ℝ) * Real.log (((M.whole tag).card : ℝ) / ret.card) + bstar * S.ℓ ≤
        (F.earlierCellSystem color j).scoreNat γ p D + 2 * ξ * S.ℓ +
          3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 := by
  obtain ⟨hc, hV, hX, hanchor⟩ := F.earlierCellSystem_coordinates hS hr hb color j
  have hell : 0 < S.ℓ := PacketSystem.logPrecision_pos hS
  apply FiniteCut.Fixed.retained_earlier_endpoint_of_assignment (F.earlierCellSystem color j)
    hS.1 hell r (geometricAnchor S r bstar j) bstar
    (geometricVelocity S r bstar j) (geometricPosition S r bstar j)
    (F.roots j).V (F.roots j).X rfl hc hanchor hV hX hb hC
    (F.roots j).co (F.earlierCellSystem_canonical hS color j)
    (M.whole tag) (M.whole tag) ret (Finset.Subset.refl _) hret hne G.assignment G.aperture
  · intro a
    change 0 ≤ (G.aperture a).b ∧ (G.aperture a).b ≤ (G.aperture a).a ∧
      (G.aperture a).a ≤ (S.HP - r - 2 * bstar) / 2
    simpa only [F.localSystem_HP hS j] using G.shape a
  · intro (i : Fin (F.roots j).n) hi
    exact G.geometry i
  · intro (i : Fin (F.roots j).n) hi
    refine ⟨Finset.filter_subset _ _, ?_⟩
    convert G.fiber_profile tag i hi using 1
    apply congrArg₂ (fun (pop : Finset (Fin (F.roots j).n)) (ell : ℝ) =>
      Real.log (pop.card : ℝ) / ell)
    · exact @Finset.filter_congr_decidable (Fin (F.roots j).n) (M.whole tag)
        (fun y => G.assignment y = G.assignment i)
        (fun y => Classical.propDecidable _) (fun y => instDecidableEqFin _ _ _)
    · rfl
  · exact M.mass_pos tag.1
  · intro (i : Fin (F.roots j).n) hi
    exact (M.whole_mass_bounds tag i (hret hi)).1

/-- Merge all retained auxiliary classes on the SAME canonical earlier
physical rows, retaining their exact assigned aperture metadata. No copy
of a physical observation is introduced by the finite class alphabet. -/
theorem exists_assigned_mixture_cell (hS : S.InClass B) (hC : 0 < C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) (j : GeometricIndex S r bstar)
    {γ ξ : ℝ} {nm ng : ℕ} (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (M : FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (G : M.AssignedGeometry) {I : Type*} [Fintype I] [Nonempty I]
    (α : I → ℝ) (hα : ∀ a, 0 ≤ α a) (hαsum : (∑ a, α a) = 1)
    (tag : I → Fin nm × Fin ng) (ret : I → Finset (Fin (F.roots j).n))
    (hret : ∀ a, ret a ⊆ M.whole (tag a))
    (hne : ∀ a, α a ≠ 0 → (ret a).Nonempty) :
    ∃ (N : ℕ) (p : Fin (F.roots j).n → Fin N → ℝ) (D : Fin N → Aperture),
      (F.earlierCellSystem color j).EndpointLaw p D ∧
      (∀ i, (∑ a, p i a) = ∑ z, α z * (if i ∈ ret z then 1 / ((ret z).card : ℝ) else 0)) ∧
      (∀ i a, 0 < p i a → (∃ z, α z ≠ 0 ∧ i ∈ ret z) ∧
        (D a).U = (G.aperture (G.assignment i)).U ∧
        (D a).b = bstar + (G.aperture (G.assignment i)).b ∧
        (D a).a = bstar + (G.aperture (G.assignment i)).a) ∧
      (∑ z, Real.negMulLog (α z)) +
        (∑ z, α z * (Real.log (M.whole (tag z)).card +
          (3 / 2 : ℝ) * Real.log (M.mass (tag z).1) +
          (1 / 2 : ℝ) * (((tag z).2.val : ℝ) * ξ) * S.ℓ -
          (3 / 2 : ℝ) * Real.log (((M.whole (tag z)).card : ℝ) / (ret z).card) + bstar * S.ℓ)) ≤
        (F.earlierCellSystem color j).scoreNat γ p D +
          (2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4) +
          (3 / 2 : ℝ) * Real.log (Fintype.card I) := by
  let L (z : I) := Real.log (M.whole (tag z)).card +
    (3 / 2 : ℝ) * Real.log (M.mass (tag z).1) +
    (1 / 2 : ℝ) * (((tag z).2.val : ℝ) * ξ) * S.ℓ -
    (3 / 2 : ℝ) * Real.log (((M.whole (tag z)).card : ℝ) / (ret z).card) + bstar * S.ℓ
  let err := 2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4
  have hchoose (z : I) :
      ∃ (N : ℕ) (p : Fin (F.roots j).n → Fin N → ℝ) (D : Fin N → Aperture),
        (∀ i a, 0 ≤ p i a) ∧ (α z ≠ 0 →
          (F.earlierCellSystem color j).EndpointLaw p D ∧
          (∀ i, (∑ a, p i a) = if i ∈ ret z then 1 / ((ret z).card : ℝ) else 0) ∧
          (∀ i a, 0 < p i a → i ∈ ret z ∧
            (D a).U = (G.aperture (G.assignment i)).U ∧
            (D a).b = bstar + (G.aperture (G.assignment i)).b ∧
            (D a).a = bstar + (G.aperture (G.assignment i)).a) ∧
          L z ≤ (F.earlierCellSystem color j).scoreNat γ p D + err) := by
    by_cases hz : α z = 0
    · exact ⟨0, fun _ a => Fin.elim0 a, fun a => Fin.elim0 a,
        fun _ a => Fin.elim0 a, fun hn => (hn hz).elim⟩
    · obtain ⟨N, p, D, hrow, hlaw, hmeta, hscore⟩ :=
        F.exists_assigned_retained_earlier_cell hS hC color j hr hb M G (tag z) (ret z)
          (hret z) (hne z hz)
      exact ⟨N, p, D, hlaw.1, fun _ => ⟨hlaw, hrow, hmeta, by
        dsimp only [L, err]
        linarith only [hscore]⟩⟩
  choose n q ap hq hpack using hchoose
  have hell : 0 ≤ (F.earlierCellSystem color j).ℓ := (PacketSystem.logPrecision_pos hS).le
  obtain ⟨N, p, D, hlaw, hrow, hprov, hscore⟩ :=
    FiniteCut.PacketSystem.exists_merged_class_mixture (F.earlierCellSystem color j)
      n α q ap γ hα hαsum hq (fun z hz => (hpack z hz).1) hell
  refine ⟨N, p, D, hlaw, ?_, ?_, ?_⟩
  · intro i
    rw [hrow]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : α z = 0
    · simp [hz]
    · rw [(hpack z hz).2.1 i]
  · intro i a hia
    obtain ⟨z, b, hz, hb, hD⟩ := hprov i a hia
    obtain ⟨hret, hU, hbd, had⟩ := (hpack z hz).2.2.1 i b hb
    exact ⟨⟨z, hz, hret⟩, hD ▸ hU, hD ▸ hbd, hD ▸ had⟩
  · have hmean : (∑ z, α z * L z) ≤
        (∑ z, α z * (F.earlierCellSystem color j).scoreNat γ (q z) (ap z)) + err := by
      have hpoint (z : I) : α z * L z ≤ α z *
          (F.earlierCellSystem color j).scoreNat γ (q z) (ap z) + α z * err := by
        by_cases hz : α z = 0
        · simp [hz]
        · have h := mul_le_mul_of_nonneg_left (hpack z hz).2.2.2 (hα z)
          linarith
      have hs := Finset.sum_le_sum (s := Finset.univ) fun z _ => hpoint z
      rwa [Finset.sum_add_distrib, ← Finset.sum_mul, hαsum, one_mul] at hs
    change (∑ z, Real.negMulLog (α z)) + (∑ z, α z * L z) ≤
      (F.earlierCellSystem color j).scoreNat γ p D + err + _
    linarith only [hscore, hmean]

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
