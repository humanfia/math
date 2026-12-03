import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.SourceFineCoding
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.EarlierWinnerRows
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.OutgoingState

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily

open scoped Classical

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

set_option backward.isDefEq.respectTransparency false in
/-- A physical source's key is exactly the buffered key of the earlier
observation representing it, including the true dyadic clock. -/
theorem physicalSourceKey_earlierRoot (hS : S.InClass B) (hr : 0 ≤ r)
    (Cb u : ℝ) (jout : Fin 16)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ)
    (O : Fin (Fintype.card F.EarlierIndex)) :
    F.physicalSourceKey Cb u jout (F.earlierRoot O).1 (F.earlierRoot O).2 =
      PacketSystem.bufferedKey (F.earlierSystem color) Cb r u jout
        ((F.earlierSystem color).c O) ((F.earlierSystem color).W O)
        ((F.earlierSystem color).Y O) := by
  have ht := geometricAnchor_earlierCenter hS hr (F.earlierRoot O).1
  exact congrArg (fun d : ℝ => (d,
    Submission.Lib.BR3PacketCut.complexColumnGrid
      (Submission.Lib.BR3PacketCut.transportBufferWidth S.ε Cb r u) jout
      (planeComplex ((F.earlierSystem color).W O))
      (planeComplex ((F.earlierSystem color).Y O +
        (d - (F.earlierSystem color).c O) • (F.earlierSystem color).W O)))) ht.symm

set_option backward.isDefEq.respectTransparency false in
theorem physicalSourceKey_earlierSite (hS : S.InClass B) (hr : 0 ≤ r)
    (Cb u : ℝ) (jout : Fin 16)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ)
    (geo : GeometricIndex S r bstar) (i : Fin (F.localSystem geo).n) :
    F.physicalSourceKey Cb u jout geo i =
      PacketSystem.bufferedKey (F.earlierSystem color) Cb r u jout
        ((F.earlierSystem color).c (F.earlierSite geo i))
        ((F.earlierSystem color).W (F.earlierSite geo i))
        ((F.earlierSystem color).Y (F.earlierSite geo i)) := by
  have he := congrArg (fun z : F.EarlierIndex => F.physicalSourceKey Cb u jout z.1 z.2)
    (F.earlierRoot_earlierSite geo i)
  exact he.symm.trans (F.physicalSourceKey_earlierRoot hS hr Cb u jout color _)

set_option backward.isDefEq.respectTransparency false in
/-- The native prepared fine label is exactly the physical earlier row's
normal bin, on the same key and natural earlier velocity scale. -/
theorem physicalSourceFine_earlierRoot (hS : S.InClass B) (hr : 0 ≤ r)
    (Cb u : ℝ) (jout : Fin 16) (predict : ℝ × (Fin 4 → ℤ) → ℂ)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ)
    (O : Fin (Fintype.card F.EarlierIndex)) :
    F.physicalSourceFine Cb u jout predict (F.earlierRoot O).1 (F.earlierRoot O).2 =
      Chain.normalBin
        (predict (PacketSystem.bufferedKey (F.earlierSystem color) Cb r u jout
          ((F.earlierSystem color).c O) ((F.earlierSystem color).W O)
          ((F.earlierSystem color).Y O)))
        ((F.earlierSystem color).ε ^ (((F.earlierSystem color).HP - r) / 2))
        ((F.earlierSystem color).W O) := by
  unfold physicalSourceFine
  rw [F.physicalSourceKey_earlierRoot hS hr Cb u jout color O]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem physicalSourceFine_earlierSite (hS : S.InClass B) (hr : 0 ≤ r)
    (Cb u : ℝ) (jout : Fin 16) (predict : ℝ × (Fin 4 → ℤ) → ℂ)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ)
    (geo : GeometricIndex S r bstar) (i : Fin (F.localSystem geo).n) :
    F.physicalSourceFine Cb u jout predict geo i =
      Chain.normalBin
        (predict (PacketSystem.bufferedKey (F.earlierSystem color) Cb r u jout
          ((F.earlierSystem color).c (F.earlierSite geo i))
          ((F.earlierSystem color).W (F.earlierSite geo i))
          ((F.earlierSystem color).Y (F.earlierSite geo i))))
        ((F.earlierSystem color).ε ^ (((F.earlierSystem color).HP - r) / 2))
        ((F.earlierSystem color).W (F.earlierSite geo i)) := by
  have he := congrArg (fun z : F.EarlierIndex => F.physicalSourceFine Cb u jout predict z.1 z.2)
    (F.earlierRoot_earlierSite geo i)
  exact he.symm.trans (F.physicalSourceFine_earlierRoot hS hr Cb u jout predict color _)

set_option backward.isDefEq.respectTransparency false in
theorem physicalSourceKey_siteKey (hS : S.InClass B) (hr : 0 ≤ r)
    {h : ℝ} (ht : S.t = r + 2 * h) (Cb : ℝ) (jout : Fin 16)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ)
    (geo : GeometricIndex S r bstar) (i : Fin (F.localSystem geo).n) :
    F.physicalSourceKey Cb ((S.HP - S.t) / 2) jout geo i =
      Chain.siteKey (F.earlierSystem color) Cb h jout (F.earlierSite geo i) := by
  rw [F.physicalSourceKey_earlierSite hS hr Cb _ jout color geo i]
  have hu : (S.HP - S.t) / 2 = (S.HP - r) / 2 - h := by linarith only [ht]
  rw [hu]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem physicalSourceFine_siteKey (hS : S.InClass B) (hr : 0 ≤ r)
    {h : ℝ} (ht : S.t = r + 2 * h) (Cb : ℝ) (jout : Fin 16)
    (predict : ℝ × (Fin 4 → ℤ) → ℂ)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ)
    (geo : GeometricIndex S r bstar) (i : Fin (F.localSystem geo).n) :
    F.physicalSourceFine Cb ((S.HP - S.t) / 2) jout predict geo i =
      Chain.normalBin
        (predict (Chain.siteKey (F.earlierSystem color) Cb h jout (F.earlierSite geo i)))
        ((F.earlierSystem color).ε ^
          (((F.earlierSystem color).HP - (F.earlierSystem color).t) / 2))
        ((F.earlierSystem color).W (F.earlierSite geo i)) := by
  have hf := F.physicalSourceFine_earlierSite hS hr Cb ((S.HP - S.t) / 2)
    jout predict color geo i
  have hu : (S.HP - S.t) / 2 = (S.HP - r) / 2 - h := by linarith only [ht]
  rw [hu] at hf
  rw [hu]
  exact hf

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily
