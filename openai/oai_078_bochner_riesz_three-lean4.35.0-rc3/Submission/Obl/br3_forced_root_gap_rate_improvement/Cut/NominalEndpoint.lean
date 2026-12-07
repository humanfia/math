-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalEndpoint.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit ea120450f9e27651f62b72ef22b3371b5123e35f, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalEndpoint.lean.
The underlying packet model is imported from accepted o110 through aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalApertures
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ScoreRefinement

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

/-- A pointwise logarithmic mass loss is averaged against the ACTUAL law.
Only positive entries require a comparison. -/
theorem tablePacketScore_le_of_log_mass {I D : Type*} [Fintype I] [Fintype D]
    (p : I → D → ℝ) (mass mass' : I → ℝ) (wt : D → ℝ) (ell κ : ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : (∑ i, ∑ j, p i j) = 1)
    (hm : ∀ i j, 0 < p i j → Real.log (mass i) ≤ Real.log (mass' i) + κ) :
    tablePacketScore p mass wt ell ≤ tablePacketScore p mass' wt ell + (3 / 2 : ℝ) * κ := by
  have h : (∑ i, ∑ j, p i j * Real.log (mass i)) ≤
      (∑ i, ∑ j, p i j * Real.log (mass' i)) + κ := by
    calc
      _ ≤ ∑ i, ∑ j, p i j * (Real.log (mass' i) + κ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases hz : p i j = 0
        · simp only [hz, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hm i j (lt_of_le_of_ne (hp i j) (Ne.symm hz))) (hp i j)
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hsum, one_mul]
  unfold tablePacketScore
  linarith only [h]

theorem tablePacketScore_sub_weight {I D : Type*} [Fintype I] [Fintype D]
    (p : I → D → ℝ) (mass : I → ℝ) (wt : D → ℝ) (ell c : ℝ)
    (hsum : (∑ i, ∑ j, p i j) = 1) :
    tablePacketScore p mass (fun j => wt j - c) ell =
      tablePacketScore p mass wt ell - ell / 2 * c := by
  have h : (∑ i, ∑ j, p i j * (wt j - c)) = (∑ i, ∑ j, p i j * wt j) - c := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsum, one_mul]
  unfold tablePacketScore
  rw [h]
  ring

theorem log_sq_le_of_norm_le {z z' : ℂ} {L : ℝ} (hL : 0 < L)
    (hz : 0 < ‖z‖ ^ 2) (hamp : ‖z‖ ≤ L * ‖z'‖) :
    0 < ‖z'‖ ^ 2 ∧ Real.log (‖z‖ ^ 2) ≤ Real.log (‖z'‖ ^ 2) + 2 * Real.log L := by
  have hnz : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm (sq_pos_iff.mp hz))
  have hnz' : 0 < ‖z'‖ := by
    by_contra h
    have heq := le_antisymm (le_of_not_gt h) (norm_nonneg z')
    rw [heq, mul_zero] at hamp
    exact (not_le_of_gt hnz) hamp
  have hs : ‖z‖ ^ 2 ≤ L ^ 2 * ‖z'‖ ^ 2 := by
    calc
      _ ≤ (L * ‖z'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hamp 2
      _ = _ := mul_pow _ _ _
  refine ⟨sq_pos_of_pos hnz', ?_⟩
  have hh := Real.log_le_log hz hs
  have hlog : Real.log (L ^ 2) = 2 * Real.log L := by simp only [Real.log_pow, Nat.cast_ofNat]
  rw [Real.log_mul (pow_pos hL 2).ne' (sq_pos_of_pos hnz').ne', hlog] at hh
  linarith only [hh]

/-- Transfer an actual endpoint law to the EXACT nominal localized
system. The new finite law retains EVERY observation marginal. The
amplitude comparison is the explicit output needed from a cut error bound;
no analytic coherence or time-box identity is assumed here. -/
theorem PacketSystem.endpointLaw_nominalLocalize_refinement (S : PacketSystem)
    (r bstar Cr : ℝ) (V X : E2) (R : NominalRootData) (scol : Fin S.m → ℕ)
    (he : 0 < S.ε) (he1 : S.ε < 1) (hlam : 0 < S.lam) (hd : 0 ≤ S.t - r)
    (hc : ∀ O, S.c O ∈ Set.Icc (0 : ℝ) 1)
    (hcloc : ∀ O, nominalLocalTime (S.ε ^ r) Cr (S.c O) ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
    (hπ : S.EndpointLaw π D) (hbase : ∀ O j, 0 < π O j → bstar ≤ (D j).b)
    (L γ : ℝ) (hL : 0 < L)
    (hamp : ∀ O j, 0 < π O j → ‖S.pairing O S.input‖ ≤
      L * ‖((PacketSystem.nominalLocalize S) r bstar Cr V X id R scol).pairing O
        ((PacketSystem.nominalLocalize S) r bstar Cr V X id R scol).input‖) :
    let T := (PacketSystem.nominalLocalize S) r bstar Cr V X id R scol
    ∃ (N : ℕ) (p : Fin S.m → Fin N → ℝ) (E : Fin N → Aperture),
      (∀ O, (∑ l, p O l) = ∑ j, π O j) ∧ T.EndpointLaw p E ∧
      S.scoreNat γ π D ≤ T.scoreNat γ p E + bstar * S.ℓ +
        3 * Real.log L + (1 / 2 : ℝ) * Real.log 16 ∧
      ∃ (e : Fin N ≃ (Fin k × (Fin 4 × (Bool × Bool))))
        (tag : Fin S.m → Fin k → Fin 4 × (Bool × Bool)),
        (∀ O l, p O l = Submission.Lib.BR3Transport.refineTable π tag O (e l)) ∧
        (∀ l, (E l).b = (D (e l).1).b - bstar ∧
          (E l).a = (D (e l).1).a - bstar ∧ (E l).U = (D (e l).1).U) := by
  classical
  let T := (PacketSystem.nominalLocalize S) r bstar Cr V X id R scol
  let Tag := Fin 4 × (Bool × Bool)
  let Ds : Fin k → Tag → Aperture := fun j => Classical.choose
    (exists_nominal_aperture_cover_with_frame he he1.le hd bstar Cr V X (D j))
  have hDs (j : Fin k) := Classical.choose_spec
    (exists_nominal_aperture_cover_with_frame he he1.le hd bstar Cr V X (D j))
  have hHP : T.HP = S.HP - r - 2 * bstar :=
    (PacketSystem.nominalLocalize_HP S) r bstar Cr V X id R scol he he1 hlam
  have hcover (O : Fin S.m) (j : Fin k) (hOj : 0 < π O j) :
      ∃ tag, T.Admissible (Ds j tag) ∧ T.Compat O (Ds j tag) := by
    obtain ⟨hadm, hcompat, _⟩ := hπ.2.2 O j hOj
    obtain ⟨hbox, hv, hp⟩ := hcompat
    have hpos : InRect (D j).U (D j).w (S.ε ^ ((D j).b + S.t))
        (S.ε ^ ((D j).a + S.t))
        (S.Y O + (TimeBoxes.center (TimeBoxes.exponent S.ε S.t) (D j).k - S.c O) • S.W O) := by
      change InRect _ _ _ _ (S.Y O + (S.boxCenter (D j).k - S.c O) • S.W O)
      simpa only [PacketSystem.refPos, hbox] using hp
    obtain ⟨tag, htime, hvel, href⟩ := (hDs j).2.2 (S.c O) (S.W O) (S.Y O)
      (hc O) (hcloc O) hbox hv hpos
    refine ⟨tag, ?_, ?_⟩
    · change 0 ≤ (Ds j tag).b ∧ (Ds j tag).b ≤ (Ds j tag).a ∧
        (Ds j tag).a ≤ (T.HP - (S.t - r)) / 2
      rw [(hDs j).1 tag |>.1, (hDs j).1 tag |>.2, hHP]
      exact local_aperture_admissible (hbase O j hOj) hadm.2.1 hadm.2.2
    · exact ⟨htime, hvel, href⟩
  let tag : Fin S.m → Fin k → Tag := fun O j =>
    if h : 0 < π O j then Classical.choose (hcover O j h) else Classical.arbitrary Tag
  have htag (O : Fin S.m) (j : Fin k) (hOj : 0 < π O j) :
      T.Admissible (Ds j (tag O j)) ∧ T.Compat O (Ds j (tag O j)) := by
    simp only [tag, dite_eq_left hOj]
    exact Classical.choose_spec (hcover O j hOj)
  let e := Fintype.equivFin (Fin k × Tag)
  let refined := Submission.Lib.BR3Transport.refineTable π tag
  let p : Fin S.m → Fin (Fintype.card (Fin k × Tag)) → ℝ := fun O l => refined O (e.symm l)
  let E : Fin (Fintype.card (Fin k × Tag)) → Aperture := fun l => Ds (e.symm l).1 (e.symm l).2
  let wt : Fin k → ℝ := fun j => apWeight γ (D j).b (D j).a
  let wt' : Fin (Fintype.card (Fin k × Tag)) → ℝ := fun l => wt (e.symm l).1
  have hp : ∀ O l, 0 ≤ p O l := fun O l =>
    Submission.Lib.BR3Transport.refineTable_nonneg π tag hπ.1 O (e.symm l)
  have hrow (O : Fin S.m) : (∑ l, p O l) = ∑ j, π O j := by
    change (∑ l, refined O (e.symm l)) = _
    rw [e.symm.sum_comp]
    exact Submission.Lib.BR3Transport.sum_refineTable_row π tag O
  have hpsum : (∑ O, ∑ l, p O l) = 1 := by simp_rw [hrow]; exact hπ.2.1
  have hpos (O : Fin S.m) (l : Fin (Fintype.card (Fin k × Tag))) (hOl : 0 < p O l) :
      0 < π O (e.symm l).1 ∧ tag O (e.symm l).1 = (e.symm l).2 := by
    dsimp [p, refined, Submission.Lib.BR3Transport.refineTable] at hOl
    split_ifs at hOl with ht
    · exact ⟨hOl, ht⟩
    · exact absurd hOl (lt_irrefl 0)
  have hmass (O : Fin S.m) (l : Fin (Fintype.card (Fin k × Tag))) (hOl : 0 < p O l) :
      0 < T.mass O ∧ Real.log (S.mass O) ≤ Real.log (T.mass O) + 2 * Real.log L := by
    have hOj := (hpos O l hOl).1
    exact log_sq_le_of_norm_le hL (hπ.2.2 O _ hOj).2.2 (hamp O _ hOj)
  have hlaw : T.EndpointLaw p E := by
    refine ⟨hp, hpsum, ?_⟩
    intro O l hOl
    obtain ⟨hOj, ht⟩ := hpos O l hOl
    have hs := htag O _ hOj
    rw [ht] at hs
    exact ⟨hs.1, hs.2, (hmass O l hOl).1⟩
  have hrefine := tablePacketScore_le_refineTable π tag S.mass wt S.ℓ hπ.1 hπ.2.1
  have hreindex : tablePacketScore p S.mass wt' S.ℓ =
      tablePacketScore refined S.mass (fun jt => wt jt.1) S.ℓ :=
    tablePacketScore_reindex e refined S.mass (fun jt => wt jt.1) S.ℓ
  have hmassscore := tablePacketScore_le_of_log_mass p S.mass T.mass wt' S.ℓ
    (2 * Real.log L) hp hpsum (fun O l hOl => (hmass O l hOl).2)
  have hwt : (fun l => apWeight γ (E l).b (E l).a) = fun l => wt' l - 2 * bstar := by
    funext l
    dsimp only [E, wt', wt]
    rw [(hDs (e.symm l).1).1 (e.symm l).2 |>.1,
      (hDs (e.symm l).1).1 (e.symm l).2 |>.2, apWeight_sub_isotropic]
  have hlocal : tablePacketScore p T.mass wt' S.ℓ = T.scoreNat γ p E + bstar * S.ℓ := by
    have hh := tablePacketScore_sub_weight p T.mass wt' S.ℓ (2 * bstar) hpsum
    calc
      _ = tablePacketScore p T.mass (fun l => wt' l - 2 * bstar) S.ℓ + bstar * S.ℓ := by
        linarith only [hh]
      _ = _ := congrArg (fun w => tablePacketScore p T.mass w S.ℓ + bstar * S.ℓ) hwt.symm
  have hcard : Fintype.card Tag = 16 := by dsimp only [Tag]; norm_num
  rw [hcard, ← hreindex] at hrefine
  change S.scoreNat γ π D ≤ _ at hrefine
  refine ⟨_, p, E, hrow, hlaw, ?_, e.symm, tag, fun _ _ => rfl, ?_⟩
  · linarith only [hrefine, hmassscore, hlocal]
  · intro l
    exact ⟨(hDs (e.symm l).1).1 (e.symm l).2 |>.1,
      (hDs (e.symm l).1).1 (e.symm l).2 |>.2,
      (hDs (e.symm l).1).2.1 (e.symm l).2⟩

theorem PacketSystem.endpointLaw_nominalLocalize (S : PacketSystem)
    (r bstar Cr : ℝ) (V X : E2) (R : NominalRootData) (scol : Fin S.m → ℕ)
    (he : 0 < S.ε) (he1 : S.ε < 1) (hlam : 0 < S.lam) (hd : 0 ≤ S.t - r)
    (hc : ∀ O, S.c O ∈ Set.Icc (0 : ℝ) 1)
    (hcloc : ∀ O, nominalLocalTime (S.ε ^ r) Cr (S.c O) ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
    (hπ : S.EndpointLaw π D) (hbase : ∀ O j, 0 < π O j → bstar ≤ (D j).b)
    (L γ : ℝ) (hL : 0 < L)
    (hamp : ∀ O j, 0 < π O j → ‖S.pairing O S.input‖ ≤
      L * ‖((PacketSystem.nominalLocalize S) r bstar Cr V X id R scol).pairing O
        ((PacketSystem.nominalLocalize S) r bstar Cr V X id R scol).input‖) :
    let T := (PacketSystem.nominalLocalize S) r bstar Cr V X id R scol
    ∃ (N : ℕ) (p : Fin S.m → Fin N → ℝ) (E : Fin N → Aperture),
      (∀ O, (∑ l, p O l) = ∑ j, π O j) ∧ T.EndpointLaw p E ∧
      S.scoreNat γ π D ≤ T.scoreNat γ p E + bstar * S.ℓ +
        3 * Real.log L + (1 / 2 : ℝ) * Real.log 16 := by
  obtain ⟨N, p, E, hrow, hlaw, hscore, -⟩ :=
    PacketSystem.endpointLaw_nominalLocalize_refinement S r bstar Cr V X R scol
      he he1 hlam hd hc hcloc π D hπ hbase L γ hL hamp
  exact ⟨N, p, E, hrow, hlaw, hscore⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
