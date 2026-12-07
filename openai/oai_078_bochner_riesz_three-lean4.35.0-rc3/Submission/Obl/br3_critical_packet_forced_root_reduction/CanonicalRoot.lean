/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/CanonicalRoot.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/CanonicalRoot.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.RootBounds
import Submission.Obl.br3_critical_packet_forced_root_reduction.Saturation

/-!
The least coefficient-root certificate, including the norm option.
Its finiteness uses only the finite coefficient family and the bounded root
depth interval; it imposes no analytic estimate on synthesis masses.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace PacketSystem

/-- Every finite coefficient system has a root certificate when its log
precision is positive. The label alphabet of a root test is unrestricted. -/
theorem exists_rootBoundedS (S : PacketSystem) {γ : ℝ}
    (hγ : 0 ≤ γ) (hell : 0 < S.ℓ) : ∃ K : ℝ, S.RootBoundedS γ K := by
  classical
  let E : ℝ := ∑ i, ‖S.co i‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nonneg _
  let m : ℝ := E + 1
  have hm : 0 < m := by dsimp only [m]; linarith
  let N : ℝ := (S.n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  let C : ℝ := Real.log N + (1 / 2 : ℝ) * Real.log N +
    (3 / 2 : ℝ) * Real.log m + (S.ℓ / 2) * S.HP
  let K : ℝ := max (C / S.ℓ) (((3 / 2 : ℝ) * Real.log E) / S.ℓ)
  have hC : C ≤ K * S.ℓ := (div_le_iff₀ hell).mp (le_max_left _ _)
  have hnorm : (3 / 2 : ℝ) * Real.log E ≤ K * S.ℓ :=
    (div_le_iff₀ hell).mp (le_max_right _ _)
  have hcard (s : Finset (Fin S.n)) : (s.card : ℝ) ≤ N := by
    have hsn : s.card ≤ S.n := by simpa only [Fintype.card_fin] using s.card_le_univ
    have hs : (s.card : ℝ) ≤ S.n := by exact_mod_cast hsn
    dsimp only [N]
    linarith
  refine ⟨K, ?_, hnorm⟩
  intro k q U z w b a hq hprob hshape hsupp
  have hco (i : Fin S.n) (hi : 0 < ∑ j, q i j) :
      0 < ‖S.co i‖ ^ 2 ∧ ‖S.co i‖ ^ 2 ≤ m := by
    obtain ⟨j, hj, hpos⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun j _ => hq i j)).mp hi
    have hnonzero := (hsupp i j hpos).1
    have hsingle : ‖S.co i‖ ^ 2 ≤ E :=
      Finset.single_le_sum (fun l _ => sq_nonneg ‖S.co l‖) (Finset.mem_univ i)
    refine ⟨sq_pos_of_pos (norm_pos_iff.mpr hnonzero), ?_⟩
    dsimp only [m]
    linarith
  have hw (j : Fin k) : apWeight γ (b j) (a j) ≤ S.HP := by
    have h := mul_le_mul_of_nonneg_left (hshape j).2.1 (show 0 ≤ 1 + γ by linarith)
    dsimp only [apWeight]
    linarith [(hshape j).2.2]
  have hscore := rootScoreNat_le_of_support_counts q S.co γ S.ℓ b a N N m S.HP
    hq hprob hell.le hN hN hm (hcard _)
    (fun j _ => hcard _) hco hw
  exact hscore.trans hC

/-- The set of root certificates is bounded below by the included norm
option, even when all coefficients vanish. -/
theorem rootBounds_bddBelow (S : PacketSystem) (γ : ℝ) (hell : 0 < S.ℓ) :
    BddBelow {K : ℝ | S.RootBoundedS γ K} := by
  refine ⟨((3 / 2 : ℝ) * Real.log (∑ i, ‖S.co i‖ ^ 2)) / S.ℓ, ?_⟩
  intro K hK
  exact (div_le_iff₀ hell).mpr hK.2

/-- The canonical root level is the least bound for all coefficient-root
tests together with the norm option. -/
noncomputable def rootLevel (S : PacketSystem) (γ : ℝ) : ℝ :=
  sInf {K : ℝ | S.RootBoundedS γ K}

theorem rootLevel_bounded (S : PacketSystem) {γ : ℝ}
    (hγ : 0 ≤ γ) (hell : 0 < S.ℓ) : S.RootBoundedS γ ((PacketSystem.rootLevel S) γ) := by
  have hne : Set.Nonempty {K : ℝ | S.RootBoundedS γ K} := exists_rootBoundedS S hγ hell
  constructor
  · intro k q U z w b a hq hprob hshape hsupp
    apply (div_le_iff₀ hell).mp
    apply le_csInf hne
    intro K hK
    exact (div_le_iff₀ hell).mpr (hK.1 k q U z w b a hq hprob hshape hsupp)
  · apply (div_le_iff₀ hell).mp
    apply le_csInf hne
    intro K hK
    exact (div_le_iff₀ hell).mpr hK.2

theorem rootLevel_le {S : PacketSystem} {γ K : ℝ} (hell : 0 < S.ℓ)
    (hK : S.RootBoundedS γ K) : (PacketSystem.rootLevel S) γ ≤ K :=
  csInf_le (rootBounds_bddBelow S γ hell) hK

end PacketSystem

namespace ScoreTest

/-- Keep the physical test and replace its bound by the least coefficient
root certificate. -/
noncomputable abbrev canonicalRoot (T : ScoreTest) (γ : ℝ) : ScoreTest :=
  { T with rootBound := (PacketSystem.rootLevel T.system) γ }

theorem valid_canonicalRoot {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hγ : 0 ≤ γ) (hT : T.Valid B γ) : (T.canonicalRoot γ).Valid B γ :=
  ⟨hT.1, PacketSystem.rootLevel_bounded T.system hγ
    (PacketSystem.ℓ_pos_of_inClass hT.1), hT.2.2⟩

theorem canonicalRoot_le {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : T.Valid B γ) : (T.canonicalRoot γ).rootBound ≤ T.rootBound :=
  PacketSystem.rootLevel_le (PacketSystem.ℓ_pos_of_inClass hT.1) hT.2.1

theorem score_canonicalRoot (T : ScoreTest) (γ : ℝ) :
    (T.canonicalRoot γ).score γ = T.score γ := rfl

end ScoreTest

end Submission.Obl.br3_critical_packet_forced_root_reduction
