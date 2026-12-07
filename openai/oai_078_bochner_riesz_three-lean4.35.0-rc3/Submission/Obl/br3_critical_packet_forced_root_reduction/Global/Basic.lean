/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/Basic.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o133, session x0476, branch x0476
at af0f2896985e6bdce002d543f8a78aa79a492903, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/Global/Basic.lean.
The model is imported from accepted o110; these are the inherited finite
composition and selection calculations. The physical contracts are not asserted.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Helpers
import Submission.Obl.br3_critical_packet_forced_root_reduction.Metrics
import Submission.Lib.BR3PacketScore

/-!
# Global layer: basic objects

Objects used by the saturation-level argument of Sections 10-11:

* `PacketSystem.withSites`: the same root synthesis observed at other sites and
  another duration (earlier tests of a cut use the original input);
* `RootTest`: a coefficient-root test, i.e. a table of input atoms against root
  apertures, exactly as in `RootBoundedS`;
* normalized scores `ScoreTest.nscore` and deficits `ScoreTest.deficit` relative
  to a rate `β` (all in units of `ℓ = log (1/ε)`);
* `ScoreTest.condition`: the conditional endpoint law on an event of sites and
  labels, with the two-part split inequality of Section 10.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace PacketSystem

/-- The same root synthesis and precision, observed at other sites with another
duration. -/
abbrev withSites (S : PacketSystem) (t : ℝ) (m : ℕ) (c : Fin m → ℝ) (W Y : Fin m → E2)
    (ψ : Fin m → E2 → ℂ) (scol : Fin m → ℕ) : PacketSystem :=
  { S with t := t, m := m, c := c, W := W, Y := Y, ψ := ψ, scol := scol }

/-- `S'` has the root synthesis and precision of `S`. -/
def SameInput (S S' : PacketSystem) : Prop :=
  ∃ (t : ℝ) (m : ℕ) (c : Fin m → ℝ) (W Y : Fin m → E2) (ψ : Fin m → E2 → ℂ)
    (scol : Fin m → ℕ), S' = (PacketSystem.withSites S) t m c W Y ψ scol

theorem sameInput_refl (S : PacketSystem) : SameInput S S :=
  ⟨S.t, S.m, S.c, S.W, S.Y, S.ψ, S.scol, rfl⟩

theorem sameInput_trans {S S' S'' : PacketSystem} (h₁ : SameInput S S')
    (h₂ : SameInput S' S'') : SameInput S S'' := by
  obtain ⟨t, m, c, W, Y, ψ, scol, rfl⟩ := h₁
  obtain ⟨t', m', c', W', Y', ψ', scol', rfl⟩ := h₂
  exact ⟨t', m', c', W', Y', ψ', scol', rfl⟩

theorem rootBoundedS_withSites (S : PacketSystem) {γ K : ℝ} (t : ℝ) (m : ℕ)
    (c : Fin m → ℝ) (W Y : Fin m → E2) (ψ : Fin m → E2 → ℂ) (scol : Fin m → ℕ) :
    ((PacketSystem.withSites S) t m c W Y ψ scol).RootBoundedS γ K ↔ S.RootBoundedS γ K := Iff.rfl

theorem rootBoundedS_of_sameInput {S S' : PacketSystem} (h : SameInput S S') {γ K : ℝ} :
    S'.RootBoundedS γ K ↔ S.RootBoundedS γ K := by
  obtain ⟨t, m, c, W, Y, ψ, scol, rfl⟩ := h
  exact Iff.rfl

theorem rootLevel_of_sameInput {S S' : PacketSystem} (h : SameInput S S') (γ : ℝ) :
    (PacketSystem.rootLevel S') γ = (PacketSystem.rootLevel S) γ := by
  obtain ⟨t, m, c, W, Y, ψ, scol, rfl⟩ := h
  rfl

theorem ℓ_of_sameInput {S S' : PacketSystem} (h : SameInput S S') : S'.ℓ = S.ℓ := by
  obtain ⟨t, m, c, W, Y, ψ, scol, rfl⟩ := h
  rfl

theorem HP_of_sameInput {S S' : PacketSystem} (h : SameInput S S') : S'.HP = S.HP := by
  obtain ⟨t, m, c, W, Y, ψ, scol, rfl⟩ := h
  rfl

theorem ε_of_sameInput {S S' : PacketSystem} (h : SameInput S S') : S'.ε = S.ε := by
  obtain ⟨t, m, c, W, Y, ψ, scol, rfl⟩ := h
  rfl

end PacketSystem

/-- A coefficient-root test of a system: a finite table of input atoms against
root apertures (oriented velocity and position rectangles of widths
`ε^b, ε^a`, `0 ≤ b ≤ a ≤ H_P/2`), exactly the tests bounded by `RootBoundedS`. -/
structure RootTest (S : PacketSystem) where
  /-- number of labels -/
  k : ℕ
  /-- the table -/
  q : Fin S.n → Fin k → ℝ
  /-- orientations -/
  U : Fin k → (E2 →ₗᵢ[ℝ] E2)
  /-- velocity centers -/
  z : Fin k → E2
  /-- position centers -/
  w : Fin k → E2
  /-- smaller depths -/
  b : Fin k → ℝ
  /-- larger depths -/
  a : Fin k → ℝ

namespace RootTest

variable {S : PacketSystem}

/-- The premises of a root test in `RootBoundedS`. -/
def Valid (Q : RootTest S) : Prop :=
  (∀ i j, 0 ≤ Q.q i j) ∧ (∑ i, ∑ j, Q.q i j) = 1 ∧
    (∀ j, 0 ≤ Q.b j ∧ Q.b j ≤ Q.a j ∧ Q.a j ≤ S.HP / 2) ∧
    (∀ i j, 0 < Q.q i j → S.co i ≠ 0 ∧
      InRect (Q.U j) (Q.z j) (S.ε ^ Q.b j) (S.ε ^ Q.a j) (S.V i) ∧
      InRect (Q.U j) (Q.w j) (S.ε ^ Q.b j) (S.ε ^ Q.a j) (S.X i))

/-- Its score in natural units. -/
noncomputable def score (Q : RootTest S) (γ : ℝ) : ℝ :=
  rootScoreNat Q.q S.co γ S.ℓ Q.b Q.a

/-- Its smaller depths are at least `b₀` on the labels it uses. -/
def WidthsGe (Q : RootTest S) (b₀ : ℝ) : Prop :=
  ∀ i j, 0 < Q.q i j → b₀ ≤ Q.b j

theorem score_le_of_rootBounded {Q : RootTest S} (hQ : Q.Valid) {γ K : ℝ}
    (hK : S.RootBoundedS γ K) : Q.score γ ≤ K * S.ℓ :=
  hK.1 Q.k Q.q Q.U Q.z Q.w Q.b Q.a hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2

end RootTest

/-- The root gap of the paper's forced alternative, in exact coefficient-root
form: every root test using only nearly isotropic apertures (smaller depth at
least `H_P/2 - ν`) scores at most `(K - κ) ℓ`, where `K` is the least root level. -/
def PacketSystem.RootGap (S : PacketSystem) (γ ν κ : ℝ) : Prop :=
  ∀ Q : RootTest S, Q.Valid → Q.WidthsGe (S.HP / 2 - ν) →
    Q.score γ ≤ ((PacketSystem.rootLevel S) γ - κ) * S.ℓ


end Submission.Obl.br3_critical_packet_forced_root_reduction

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open Submission.Lib.BR3PacketScore

namespace PacketSystem

theorem scoreNat_eq_packetScoreNat (S : PacketSystem) (γ : ℝ) {k : ℕ}
    (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) (hπ : ∀ O j, 0 ≤ π O j) :
    S.scoreNat γ π D =
      packetScoreNat π S.mass (fun j => apWeight γ (D j).b (D j).a) S.ℓ := by
  rw [packetScoreNat_eq_frozen π hπ]
  rfl

end PacketSystem

namespace ScoreTest

/-- The conditional endpoint law of a test given the value `j` of a finite tag
of (site, label) pairs. The system and the root bound are unchanged. -/
noncomputable abbrev condTag (T : ScoreTest) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin T.system.m → Fin T.labels → ι) (j : ι) : ScoreTest :=
  { T with law := tagTable T.law B j }

/-- The probability of the tag value `j`. -/
noncomputable abbrev tagProb (T : ScoreTest) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin T.system.m → Fin T.labels → ι) (j : ι) : ℝ :=
  tagMass T.law B j

theorem tagProb_nonneg {T : ScoreTest} {B' : ClassBounds} {γ : ℝ} (hT : T.Valid B' γ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Fin T.system.m → Fin T.labels → ι) (j : ι) :
    0 ≤ T.tagProb B j :=
  tagMass_nonneg hT.2.2.1 j

theorem sum_tagProb {T : ScoreTest} {B' : ClassBounds} {γ : ℝ} (hT : T.Valid B' γ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Fin T.system.m → Fin T.labels → ι) :
    ∑ j, T.tagProb B j = 1 := by
  rw [sum_tagMass]
  exact hT.2.2.2.1

/-- A conditional law of positive probability is again a valid test of the same
class. -/
theorem valid_condTag {T : ScoreTest} {B' : ClassBounds} {γ : ℝ} (hT : T.Valid B' γ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Fin T.system.m → Fin T.labels → ι) {j : ι}
    (hj : 0 < T.tagProb B j) : (T.condTag B j).Valid B' γ := by
  refine ⟨hT.1, hT.2.1, ?_, ?_, ?_⟩
  · intro O l
    show 0 ≤ tagTable T.law B j O l
    unfold tagTable
    split_ifs
    · exact div_nonneg (hT.2.2.1 O l) hj.le
    · exact le_refl 0
  · change (∑ O, ∑ l, tagTable T.law B j O l) = 1
    have h := sum_tagMass (p := T.law) (B := B)
    unfold tagTable
    have : (∑ O, ∑ l, if B O l = j then T.law O l / tagMass T.law B j else 0) =
        (∑ O, ∑ l, if B O l = j then T.law O l else 0) / tagMass T.law B j := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro O _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      split_ifs <;> simp
    rw [this]
    exact div_self hj.ne'
  · intro O l hpos
    have hpos' : 0 < T.law O l := by
      change 0 < tagTable T.law B j O l at hpos
      unfold tagTable at hpos
      split_ifs at hpos with h
      · exact (div_pos_iff_of_pos_right hj).mp hpos
      · exact absurd hpos (lt_irrefl 0)
    exact hT.2.2.2.2 O l hpos'

/-- **Split along a finite tag** (Section 10): the averaged conditional deficits
exceed the deficit by at most `(3/2) H(tag) / ℓ`. -/
theorem sum_tagProb_deficit_le {T : ScoreTest} {B' : ClassBounds} {γ β : ℝ}
    (hT : T.Valid B' γ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin T.system.m → Fin T.labels → ι) :
    ∑ j, T.tagProb B j * (T.condTag B j).deficit γ β ≤
      T.deficit γ β + (3 / 2 : ℝ) * tagEntropy T.law B / T.system.ℓ := by
  have hℓ := PacketSystem.ℓ_pos_of_inClass hT.1
  have hp := hT.2.2.1
  have hsplit := packetScoreNat_le_tag_split (B := B) hp hT.2.2.2.1 T.system.mass
    (fun j => apWeight γ (T.aperture j).b (T.aperture j).a) T.system.ℓ
  have hscore : T.score γ = packetScoreNat T.law T.system.mass
      (fun j => apWeight γ (T.aperture j).b (T.aperture j).a) T.system.ℓ :=
    PacketSystem.scoreNat_eq_packetScoreNat _ _ _ _ hp
  have hscore' (j : ι) : (T.condTag B j).score γ = packetScoreNat (tagTable T.law B j)
      T.system.mass (fun j => apWeight γ (T.aperture j).b (T.aperture j).a) T.system.ℓ := by
    apply PacketSystem.scoreNat_eq_packetScoreNat
    intro O l
    show 0 ≤ tagTable T.law B j O l
    unfold tagTable
    split_ifs
    · exact div_nonneg (hp O l) (tagMass_nonneg hp _)
    · exact le_refl 0
  have hsum := sum_tagProb hT B
  unfold deficit nscore
  simp only [condTag] at hscore' ⊢
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
  have h2 : ∑ j, T.tagProb B j * ((T.condTag B j).score γ / T.system.ℓ) =
      (∑ j, T.tagProb B j * (T.condTag B j).score γ) / T.system.ℓ := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [condTag] at h2
  rw [h2]
  simp_rw [hscore'] at ⊢
  rw [hscore] at ⊢
  have hdiv : packetScoreNat T.law T.system.mass
      (fun j => apWeight γ (T.aperture j).b (T.aperture j).a) T.system.ℓ / T.system.ℓ ≤
      (3 / 2 : ℝ) * tagEntropy T.law B / T.system.ℓ +
      (∑ j, tagMass T.law B j * packetScoreNat (tagTable T.law B j) T.system.mass
        (fun j => apWeight γ (T.aperture j).b (T.aperture j).a) T.system.ℓ) / T.system.ℓ := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hsplit hℓ.le
  linarith

end ScoreTest

end Submission.Obl.br3_critical_packet_forced_root_reduction
