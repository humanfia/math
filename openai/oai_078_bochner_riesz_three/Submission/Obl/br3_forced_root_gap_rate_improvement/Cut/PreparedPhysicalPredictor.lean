import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.SourceGridCoding
import Submission.Obl.br3_forced_root_gap_rate_improvement.BufferedPredictor

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedBaseFamilies

open scoped Classical
open Submission.Lib.BR3PacketCut

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy γ ξ η : ℝ} {H : ℕ → ℝ}
  (L : PreparedBaseFamilies S B B' r floorPower C Q E Kenergy γ ξ η H)

set_option backward.isDefEq.respectTransparency false in
theorem physicalSourceKey_eq_source_point (Cb u : ℝ) (jout : Fin 16)
    (n : PreparedBaseBin S η) (geo : GeometricIndex S r ((n.val : ℝ) * η))
    (i : Fin ((L n).family.localSystem geo).n) :
    (L n).family.physicalSourceKey Cb u jout geo i =
      (L.sourceTime ⟨n, geo, i⟩,
        complexColumnGrid (transportBufferWidth S.ε Cb r u) jout
          (planeComplex (L.sourceVelocity ⟨n, geo, i⟩))
          (planeComplex (L.sourcePosition ⟨n, geo, i⟩))) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The one pre-winner physical buffer identifies the key of EVERY
actual native candidate with the observed current key. -/
theorem candidate_source_key_eq (hS : S.InClass B)
    {h θ R' Cb : ℝ} (hθ : 0 ≤ θ) (hR' : 0 ≤ R')
    (hCb : 256 * (2 * R' + 1) ≤ Cb) (ht : S.t = r + 2 * h) (hh : 0 ≤ h)
    (jout : Fin 16)
    (Mbuf : BufferedMenu S L.sourceTime L.sourceVelocity L.sourcePosition
      Cb r ((S.HP - S.t) / 2) jout)
    (O : Fin S.m)
    (hbuffer : ∀ z, L.Possible Cb ((S.HP - S.t) / 2) h θ O z →
      Mbuf.source z = Mbuf.output O)
    (n : PreparedBaseBin S η) (geo : GeometricIndex S r ((n.val : ℝ) * η))
    (hgeo : geometricTag S r ((n.val : ℝ) * η) O = geo)
    (jnom : Fin 16) (off : Fin 4 → ℝ)
    (ret : Finset (Fin ((L n).family.localSystem geo).n))
    (i : Fin ((L n).family.localSystem geo).n)
    (hi : i ∈ LocalStrip.candidates ((L n).family.localSystem geo)
      (64 * (2 * R' + 1) * ((L n).family.localSystem geo).ρt) jnom off
      ((S.ε ^ (-θ) + 2 * R' + 1) * ((L n).family.localSystem geo).ρ0) ret
      (LocalStrip.query ((L n).family.localSystem geo)
        (64 * (2 * R' + 1) * ((L n).family.localSystem geo).ρt) jnom off
        (geometricSite S r ((n.val : ℝ) * η) geo O))) :
    (L n).family.physicalSourceKey Cb ((S.HP - S.t) / 2) jout geo i =
      PacketSystem.bufferedKey S Cb r ((S.HP - S.t) / 2) jout (S.c O) (S.W O) (S.Y O) := by
  have hp := L.candidate_possible hS hθ hR' hCb ht hh n geo jnom off ret
    (geometricSite S r ((n.val : ℝ) * η) geo O) i hi
  rw [geometricSite_recover S r ((n.val : ℝ) * η) geo O hgeo] at hp
  have hkey := congrArg Mbuf.decode (hbuffer ⟨n, geo, i⟩ hp)
  rw [Mbuf.source_decode, Mbuf.output_decode] at hkey
  exact (L.physicalSourceKey_eq_source_point Cb _ jout n geo i).trans hkey

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedBaseFamilies
