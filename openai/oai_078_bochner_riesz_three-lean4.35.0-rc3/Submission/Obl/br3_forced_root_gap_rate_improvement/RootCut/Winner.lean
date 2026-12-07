import Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.Cells
import Submission.Obl.br3_packet_preliminary_rate.Smallness

/-!
# The winning root localizer of a site

For a site above the output floor `θ Σ |co|²`, the pairing with the root synthesis is
carried, up to half of it, by the localizers of its potential contributors (the other atoms
pair with it at most `C (ρ₀/ρ_t)^(K+1)`, accepted o110).  Choosing the localizer whose
sub-synthesis has the largest pairing loses at most a factor `4 (2N+1)^8` in mass, where
`(2N+1)^4` bounds the number of contributor localizers; they all lie near the root centers
of any compatible aperture.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

variable {S : PacketSystem} {B : ClassBounds}

/-- The root atoms of the localizer `κ` at mesh `h`. -/
noncomputable def cellAtoms (S : PacketSystem) (h : ℝ) (κ : Key) : Finset (Fin S.n) :=
  Finset.univ.filter (fun i => atomKey S h i = κ)

theorem mem_cellAtoms {h : ℝ} {κ : Key} {i : Fin S.n} :
    i ∈ cellAtoms S h κ ↔ atomKey S h i = κ := by
  simp [cellAtoms]

/-- The localizers of the potential contributors of a site. -/
noncomputable def contribKeys (S : PacketSystem) (R h : ℝ) (O : Fin S.m) : Finset Key :=
  (S.contrib (2 * R + 1) (S.coarse O)).image (atomKey S h)

open Classical in
/-- The winning localizer of a site: a contributor localizer whose sub-synthesis has the
largest pairing with the site. -/
noncomputable def winnerKey (S : PacketSystem) (R h : ℝ) (O : Fin S.m) : Key :=
  if hne : (contribKeys S R h O).Nonempty then
    Classical.choose ((contribKeys S R h O).exists_max_image
      (fun κ => ‖subPairing S (cellAtoms S h κ) O‖) hne)
  else ((0, 0), (0, 0))

theorem winnerKey_spec {R h : ℝ} {O : Fin S.m} (hne : (contribKeys S R h O).Nonempty) :
    winnerKey S R h O ∈ contribKeys S R h O ∧
      ∀ κ ∈ contribKeys S R h O, ‖subPairing S (cellAtoms S h κ) O‖ ≤
        ‖subPairing S (cellAtoms S h (winnerKey S R h O)) O‖ := by
  classical
  have hspec := Classical.choose_spec ((contribKeys S R h O).exists_max_image
      (fun κ => ‖subPairing S (cellAtoms S h κ) O‖) hne)
  simp only [winnerKey, dif_pos hne]
  exact hspec

/-- The sub-synthesis over a union of localizers splits over the localizers. -/
theorem subPairing_union (S : PacketSystem) (h : ℝ) (K : Finset Key) (O : Fin S.m) :
    subPairing S (Finset.univ.filter (fun i => atomKey S h i ∈ K)) O =
      ∑ κ ∈ K, subPairing S (cellAtoms S h κ) O := by
  classical
  unfold subPairing
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun i => atomKey S h i ∈ K))
    (t := K) (g := atomKey S h) (fun i hi => (Finset.mem_filter.mp hi).2)]
  apply Finset.sum_congr rfl
  intro κ hκ
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cellAtoms]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨h ▸ hκ, h⟩

/-- Contributor localizers are occupied by an atom with nonzero coefficient. -/
theorem exists_atom_of_mem_contribKeys {R h : ℝ} {O : Fin S.m} {κ : Key}
    (hκ : κ ∈ contribKeys S R h O) : ∃ i, S.co i ≠ 0 ∧ atomKey S h i = κ := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hκ
  exact ⟨i, (S.mem_contrib.mp hi).1, rfl⟩

/-- **Winner mass comparison.** Fix a decay order `K` with its non-contributor constant
`C_d` (accepted o110). If the tail bound `C_d² (ρ₀/ρ_t)^(2K+2) n ≤ θ/4` holds, and a site of
positive mass above the floor `θ Σ |co|²` is compatible with an admissible aperture of
smaller depth at least `b*`, then its winning localizer (mesh `ε^b*`) is near the root
centers of that aperture and carries the site mass up to the factor `4 (2N+1)^8`. -/
theorem winner_mass_bound (hB : B.Valid) {K : ℕ} {Cd : ℝ}
    (hdec : ∀ S : PacketSystem, S.InClass B → 2 ≤ S.lam → ∀ (O : Fin S.m) (i : Fin S.n),
      ¬ (NearCell S.ρt (2 * B.R + 1) (S.coarse O).2.1 (S.V i) ∧
          NearCell S.ρt (2 * B.R + 1 + 2) (S.coarse O).2.2 (S.X i)) →
      ‖S.pairing O (S.atom i)‖ ≤ Cd * (S.ρ0 / S.ρt) ^ (K + 1))
    (hCd : 0 ≤ Cd) (hS : S.InClass B) (hlam : 2 ≤ S.lam) {θ : ℝ}
    (htail : Cd ^ 2 * (S.ρ0 / S.ρt) ^ (2 * (K + 1)) * S.n ≤ θ / 4)
    {bstar : ℝ} {O : Fin S.m} {D : Aperture} (hadm : S.Admissible D) (hcomp : S.Compat O D)
    (hb : bstar ≤ D.b) (hmass : 0 < S.mass O)
    (hfloor : θ * ∑ i, ‖S.co i‖ ^ 2 ≤ S.mass O) :
    winnerKey S B.R (S.ε ^ bstar) O ∈ contribKeys S B.R (S.ε ^ bstar) O ∧
      winnerKey S B.R (S.ε ^ bstar) O ∈
        closeKeys (apertureSpread B.R) (apKey S (S.ε ^ bstar) D) ∧
      S.mass O ≤ 4 * ((2 * apertureSpread B.R + 1 : ℕ) : ℝ) ^ 8 *
        ‖subPairing S (cellAtoms S (S.ε ^ bstar) (winnerKey S B.R (S.ε ^ bstar) O)) O‖ ^ 2 := by
  classical
  set h := S.ε ^ bstar with hhdef
  set cK := contribKeys S B.R h O with hcKdef
  set N := apertureSpread B.R with hNdef
  have hsub : cK ⊆ closeKeys N (apKey S h D) := by
    intro κ hκ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hκ
    exact contrib_atomKey_mem_closeKeys hS hB hadm hcomp hb hi
  have hcard : (cK.card : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) ^ 4 := by
    have := Finset.card_le_card hsub
    rw [card_closeKeys] at this
    exact_mod_cast this
  set T := Finset.univ.filter (fun i => atomKey S h i ∈ cK) with hTdef
  set δ := Cd * (S.ρ0 / S.ρt) ^ (K + 1) with hδdef
  have hq0 : 0 ≤ S.ρ0 / S.ρt :=
    div_nonneg (PacketSystem.rho0_pos hS).le (PacketSystem.rhot_pos hS).le
  have hδ : 0 ≤ δ := by positivity
  have hfar : ∀ i, i ∉ T → S.co i ≠ 0 → ‖S.pairing O (S.atom i)‖ ≤ δ := by
    intro i hiT hco
    apply hdec S hS hlam O i
    intro hnear
    apply hiT
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ ?_⟩
    rw [PacketSystem.mem_contrib]
    exact ⟨hco, hnear⟩
  have htail' := PacketSystem.norm_pairing_input_sub_le hS O T hδ hfar
  set E := ∑ i, ‖S.co i‖ ^ 2 with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nonneg _
  set x := S.pairing O S.input with hxdef
  set y := S.pairing O (S.superpos T S.co) with hydef
  have hmx : S.mass O = ‖x‖ ^ 2 := rfl
  have herr2 : ‖x - y‖ ^ 2 ≤ ‖x‖ ^ 2 / 4 := by
    have h1 : ‖x - y‖ ^ 2 ≤ δ ^ 2 * (∑ i, ‖S.co i‖) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) htail' 2
    have h2 : δ ^ 2 * (∑ i, ‖S.co i‖) ^ 2 ≤ δ ^ 2 * ((S.n : ℝ) * E) :=
      mul_le_mul_of_nonneg_left (PacketSystem.sq_sum_norm_le S) (sq_nonneg δ)
    have h3 : δ ^ 2 * ((S.n : ℝ) * E) ≤ θ / 4 * E := by
      have : δ ^ 2 * (S.n : ℝ) = Cd ^ 2 * (S.ρ0 / S.ρt) ^ (2 * (K + 1)) * S.n := by
        rw [hδdef, mul_pow, ← pow_mul, mul_comm (K + 1) 2]
      rw [← mul_assoc, this]
      exact mul_le_mul_of_nonneg_right htail hE0
    rw [← hmx]
    nlinarith
  have hxy : ‖x‖ ≤ 2 * ‖y‖ := by
    have he : ‖x - y‖ ≤ ‖x‖ / 2 := by
      have h0 : 0 ≤ ‖x‖ / 2 := by positivity
      nlinarith [norm_nonneg (x - y)]
    have := norm_sub_norm_le x y
    linarith [norm_sub_le_norm_sub_add_norm_sub x y 0, norm_le_insert' x y]
  have hy : y = ∑ κ ∈ cK, subPairing S (cellAtoms S h κ) O := by
    rw [hydef, pairing_superpos_eq_subPairing hS O T, hTdef, subPairing_union]
  have hxpos : 0 < ‖x‖ := by
    have h2 : 0 < ‖x‖ ^ 2 := by rw [← hmx]; exact hmass
    rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0] at h2; norm_num at h2
    · exact h0
  have hne : cK.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hy
    rw [hy, norm_zero] at hxy
    linarith
  obtain ⟨hwin, hmax⟩ := winnerKey_spec hne
  set w := subPairing S (cellAtoms S h (winnerKey S B.R h O)) O with hwdef
  have hyw : ‖y‖ ≤ (cK.card : ℝ) * ‖w‖ := by
    rw [hy]
    calc ‖∑ κ ∈ cK, subPairing S (cellAtoms S h κ) O‖
        ≤ ∑ κ ∈ cK, ‖subPairing S (cellAtoms S h κ) O‖ := norm_sum_le _ _
      _ ≤ ∑ κ ∈ cK, ‖w‖ := Finset.sum_le_sum hmax
      _ = (cK.card : ℝ) * ‖w‖ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hwin, hsub hwin, ?_⟩
  have hc0 : (0 : ℝ) ≤ cK.card := Nat.cast_nonneg _
  have hfin : ‖x‖ ≤ 2 * (cK.card : ℝ) * ‖w‖ := by nlinarith [norm_nonneg w]
  have hsq : ‖x‖ ^ 2 ≤ 4 * (cK.card : ℝ) ^ 2 * ‖w‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg x) hfin 2
    nlinarith [this]
  have hcard2 : (cK.card : ℝ) ^ 2 ≤ ((2 * N + 1 : ℕ) : ℝ) ^ 8 := by
    have := pow_le_pow_left₀ hc0 hcard 2
    rw [← pow_mul] at this
    exact this
  rw [hmx]
  nlinarith [sq_nonneg ‖w‖]

end Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut
