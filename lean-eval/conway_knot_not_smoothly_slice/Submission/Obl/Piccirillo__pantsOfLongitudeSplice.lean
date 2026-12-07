import Mathlib
import ChallengeDeps
import Submission.Lib.KirbyBands
import Submission.Lib.KirbyPictures
import Submission.Lib.KirbySplice
import Submission.Lib.SpliceCollar
import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.Straight
import Submission.Obl.Piccirillo__correctCollarFramingOnReturn
import Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
import Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

/-! Realize the splice with the outgoing polygon itself as the outer cuff. -/

open Submission.Lib.KirbyBands Submission.Lib.KirbyPictures Submission.Lib.KirbySplice
open Submission.Lib.SpliceCollar Submission.Obl.Piccirillo__pantsOfLongitudeSplice

namespace Submission.Obl.Piccirillo__pantsOfLongitudeSplice

open Set

private theorem cuff_separation {r s k q : Loop} (h : PantsMap r s k q) :
    Disjoint (locus s) (locus k) ∧ Disjoint (locus s) (locus q) := by
  obtain ⟨f, _, _, _, hinj, _, hs, hk, hq⟩ := h
  rw [← hs, ← hk, ← hq]
  have sep {a b : Set Plane} (ha : a ⊆ pants) (hb : b ⊆ pants) (hd : Disjoint a b) :
      Disjoint (f '' a) (f '' b) := by
    apply disjoint_image_image
    intro x hx y hy he
    obtain rfl := hinj (ha hx) (hb hy) he
    exact disjoint_left.mp hd hx hy
  constructor <;> apply sep
  all_goals
    simp only [subset_def, disjoint_left, rim, pants, rectangle, inside, mem_sdiff, mem_union,
      mem_prod, mem_Icc, mem_Ioo]
    grind

end Submission.Obl.Piccirillo__pantsOfLongitudeSplice

theorem Submission.Piccirillo.pantsOfLongitudeSplice : ∀ (r k p q : Submission.Lib.KirbyBands.Loop), Submission.Lib.KirbyBands.Diagram.Valid ⟨r,p,k⟩ → Submission.Lib.KirbyBands.Diagram.Valid ⟨r,q,k⟩ → Submission.Lib.KirbySplice.Detour r k p q → ∃ s t : Submission.Lib.KirbyBands.Loop, Submission.Lib.KirbySplice.Adjust r k p s ∧ Submission.Lib.KirbyPictures.PantsMap r s k t ∧ Submission.Lib.KirbyPictures.BalancedCone s k ∧ Submission.Lib.KirbyPictures.BalancedCone s t ∧ Submission.Lib.KirbyPictures.BalancedCone k t ∧ Submission.Lib.KirbyBands.Diagram.Valid ⟨r,t,k⟩ ∧ Submission.Lib.KirbySplice.Adjust r k t q := by
  intro r k p q hp hq hd
  have hkq := detour_balanced_stationary hq hd
  obtain ⟨v, x, y, a, b, back, he, hr, hc, hab, hat, hbt, lh, lp, lq, _, hpk⟩ := hd
  let D : Site r k p q := ⟨v, x, y, a, b, back, he, hr, hc, hab, hat, hbt, lh, lp, lq⟩
  obtain ⟨ts, hboundary, hclear⟩ :=
    Submission.Piccirillo.zeroLinkOfBalancedCone k p (balancedCone_swap hpk)
  obtain ⟨w, _, hinj, clear, seam, _, avoids⟩ :=
    straight_collar hp D.embedded D.returnContact D.farRim D.oldRim ts (fun T hT => (hclear T hT).symm)
  obtain ⟨s, C, fits, misses, hsq⟩ := Submission.Piccirillo.correctCollarFramingOnReturn
    r k p q D w ts hp.2.1 hq.2.1 hinj ⟨clear, seam.subset⟩ (fun T hT => (avoids T hT).symm)
  have pants := Submission.Piccirillo.sewCollarToLongitudeStrip r k p q s D C hp.2.2.1 hp.2.1 fits
  have move := Submission.Piccirillo.adjustAcrossPolygonCollar r k p s C hp fits.1
  obtain ⟨hsk, hsq'⟩ := cuff_separation pants
  have hks : ZeroLink k s := ⟨ts, hboundary, misses⟩
  exact ⟨s, q, move, pants, balancedCone_of_reverse_zeroLink hp.2.2.1 C.simple hsk.symm hks,
    balancedCone_of_zeroLink C.simple hq.2.1 hsq' hsq, hkq, hq, .refl⟩
