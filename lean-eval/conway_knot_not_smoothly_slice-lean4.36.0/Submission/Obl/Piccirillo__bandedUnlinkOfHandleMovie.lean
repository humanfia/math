import Mathlib
import ChallengeDeps
import Submission.Lib.BandedUnlink
import Submission.Lib.RibbonBoundary
import Submission.Lib.RibbonSurface
import Submission.Lib.BranchedCoverSheets.SheetCharts
import Submission.Lib.RibbonImmersion
import Submission.Obl.Piccirillo__bandedUnlinkOfHandleMovie.Descent
import Submission.Obl.Piccirillo__bandedUnlinkOfHandleMovie.Rims
import Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab
import Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Set Function LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.RibbonImmersion
open Submission.Obl.Piccirillo__bandedUnlinkOfHandleMovie

namespace Submission.Obl.Piccirillo__bandedUnlinkOfHandleMovie

private theorem above_range {d : ℕ} {F : Plane → R3 × ℝ} {b : ℝ}
    (upper : ∀ x ∈ domain d, (F x).2 < b) : RealizedAbove d F b := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · refine ⟨contDiff_const, fun x hx => ((upper x hx.1).not_ge hx.2).elim, 0,
      fun _ i => i.elim0, fun _ i => i.elim0, fun _ i => i.elim0, ?_,
      fun _ i => i.elim0, fun x hx => ((upper x hx.1).not_ge hx.2).elim⟩
    intro u
    exact u.1.2.elim0
  · intro x hx
    exact ((upper x hx.1).ne hx.2).elim

end Submission.Obl.Piccirillo__bandedUnlinkOfHandleMovie

theorem Submission.Piccirillo.bandedUnlinkOfHandleMovie : ∀ (d : ℕ) (F : Submission.Lib.RibbonSurface.Plane → LeanEval.KnotTheory.R3 × ℝ), ContDiff ℝ (⊤ : ℕ∞) F → Set.InjOn F (Submission.Lib.RibbonSurface.domain d) → (∀ x ∈ Submission.Lib.RibbonSurface.domain d, Function.Injective (fderiv ℝ F x)) → Submission.Lib.BandedUnlink.HasMovieCharts d (Prod.snd ∘ F) → ∃ B : Submission.Lib.BandedUnlink.Presentation d, Submission.Lib.BandedUnlink.LinkMotion (Submission.Lib.RibbonBoundary.rims d (Prod.fst ∘ F) false) (Submission.Lib.RibbonBoundary.rims d (Submission.Lib.BandedUnlink.Presentation.spatial B) false) := by
  classical
  intro d F smooth emb imm movie
  obtain ⟨floor, rimRegular, finite, levels, charts⟩ := movie
  let h : Plane → ℝ := Prod.snd ∘ F
  let critical := {x ∈ domain d | fderiv ℝ h x = 0}
  have fin : critical.Finite := finite
  let heights := (fin.image h).toFinset
  have mem_height (c : ℝ) : c ∈ heights ↔ ∃ p ∈ critical, h p = c :=
    (fin.image h).mem_toFinset
  have pos {p : Plane} (hp : p ∈ critical) : 0 < h p :=
    lt_of_le_of_ne (floor p hp.1).1
      (fun eq => rimRegular p ((floor p hp.1).2.mp eq.symm) hp.2)
  obtain ⟨M, hM⟩ := ((Submission.Lib.BranchedCoverSheets.domain_compact d).image
    (show Continuous h from (contDiff_snd.comp smooth).continuous)).bddAbove
  let top := max 0 M + 1
  have top_pos : 0 < top := by dsimp [top]; linarith [le_max_left (0 : ℝ) M]
  have upper (x : Plane) (hx : x ∈ domain d) : h x < top :=
    (le_trans (hM (mem_image_of_mem h hx)) (le_max_right 0 M)).trans_lt
      (lt_add_one (max 0 M))
  have drawn : RealizedAbove d F 0 := by
    refine descend_finite (P := RealizedAbove d F) heights top_pos ?_ ?_ ?_ (above_range upper)
    · intro c hc
      obtain ⟨p, hp, rfl⟩ := (mem_height c).mp hc
      exact ⟨pos hp, upper p hp.1⟩
    · intro a b ha _ hab gap
      apply Submission.Piccirillo.transportRibbonImmersionOnSlab d F smooth emb imm floor a b ha hab
      intro x hx habx dh
      exact gap (h x) ((mem_height _).mpr ⟨x,⟨hx,dh⟩,rfl⟩) habx
    · intro c hc
      obtain ⟨p, hp, rfl⟩ := (mem_height c).mp hc
      have unique : ∀ x ∈ domain d, (F x).2 = (F p).2 → fderiv ℝ h x = 0 → x = p :=
        fun x hx eq dh => levels ⟨hx,dh⟩ hp eq
      obtain ⟨φ, s, sign, center, sm, jac, form⟩ := charts p hp
      rcases sign with rfl | rfl
      · apply Submission.Piccirillo.crossSaddleWithRibbonImmersion d F smooth emb imm floor
          p hp.1 (pos hp) unique φ center sm jac
        simpa only [Function.comp_apply, one_mul] using form
      · apply Submission.Piccirillo.crossBirthWithRibbonImmersion d F smooth emb imm floor
          p hp.1 (pos hp) unique φ center sm jac
        simpa only [Function.comp_apply, neg_one_mul, sub_eq_add_neg] using form
  obtain ⟨g, ribbon, agree⟩ := drawn
  have whole : {x ∈ domain d | 0 ≤ (F x).2} = domain d :=
    Set.ext fun x => ⟨And.left, fun hx => ⟨hx, (floor x hx).1⟩⟩
  rw [whole] at ribbon
  obtain ⟨B, spatial⟩ := Submission.Piccirillo.cutRibbonImmersionIntoDisksAndBands d g ribbon
  refine ⟨B, ?_⟩
  rw [spatial]
  exact stationary_rims emb ribbon.1 ribbon.2.1 (fun x hx => (floor x hx).2.mpr) agree
