import Mathlib
import ChallengeDeps
import Submission.Lib.RibbonImmersion
import Submission.Lib.RibbonSurface
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.Prepare
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.Attach
set_option linter.unusedVariables false

/-!
# `Submission.Piccirillo.crossSaddleWithRibbonImmersion`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Piccirillo__crossSaddleWithRibbonImmersion/`
belong to this obligation.
-/

open Submission.Lib.RibbonSurface Submission.Lib.RibbonImmersion
open Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
open Set Function

theorem Submission.Piccirillo.crossSaddleWithRibbonImmersion : ∀ (d : ℕ) (F : Submission.Lib.RibbonSurface.Plane → LeanEval.KnotTheory.R3 × ℝ), ContDiff ℝ (⊤ : ℕ∞) F → Set.InjOn F (Submission.Lib.RibbonSurface.domain d) → (∀ x ∈ Submission.Lib.RibbonSurface.domain d, Function.Injective (fderiv ℝ F x)) → (∀ x ∈ Submission.Lib.RibbonSurface.domain d, 0 ≤ (F x).2 ∧ ((F x).2 = 0 ↔ x ∈ Submission.Lib.RibbonSurface.rim d)) → ∀ (p : Submission.Lib.RibbonSurface.Plane), p ∈ Submission.Lib.RibbonSurface.domain d → 0 < (F p).2 → (∀ x ∈ Submission.Lib.RibbonSurface.domain d, (F x).2 = (F p).2 → fderiv ℝ (Prod.snd ∘ F) x = 0 → x = p) → ∀ φ : Submission.Lib.RibbonSurface.Plane → Submission.Lib.RibbonSurface.Plane, φ p = 0 → ContDiffAt ℝ (⊤ : ℕ∞) φ p → Function.Bijective (fderiv ℝ φ p) → Filter.Eventually (fun x => (F x).2 = (F p).2 - (φ x).1 ^ 2 + (φ x).2 ^ 2) (nhds p) → ∀ ε : ℝ, 0 < ε → ∃ r ∈ Set.Ioo (0 : ℝ) ε, Submission.Lib.RibbonImmersion.RealizedAbove d F ((F p).2 + r) → Submission.Lib.RibbonImmersion.RealizedAbove d F ((F p).2 - r) := by
  intro d F sF inj imm floor p hp pos only φ center smooth rank form ε hε
  obtain ⟨B⟩ := prepare_saddle sF inj imm floor hp pos center smooth rank form
  have extent : 0 < B.size/4 := by linarith [B.size_pos]
  have limit := lt_min hε (lt_min (by positivity : 0 < (B.size/4)^2/4)
    (half_pos B.patch.pos))
  obtain ⟨r,hr,lower,crit⟩ := isolating_slab (h := Prod.snd ∘ F) sF.snd pos only
    center smooth rank form limit
  obtain ⟨eps,dist,space⟩ := (lt_min_iff.mp hr.2).imp_right lt_min_iff.mp
  let a := Real.sqrt r
  have ha : 0 < a := Real.sqrt_pos.mpr hr.1
  have sq : a^2 = r := Real.sq_sqrt hr.1.le
  have small : a < B.size/4 := by nlinarith
  have fits : 3*a^2 < (B.size/4)^2 := by nlinarith
  have separation : 2*a^2 < B.patch.radius := by linarith
  have upperReg (x : Plane) (hx : x ∈ levelMark (domain d) F ((F p).2+a^2)) :
      fderiv ℝ (Prod.snd ∘ F) x ≠ 0 := by
    intro zero
    have eq := hx.2
    rw [sq] at eq
    have e := (crit x hx.1 (show (F x).2 ∈ Icc ((F p).2-r) ((F p).2+r) from
      ⟨by linarith [hr.1],eq.le⟩)).mp zero
    rw [e] at eq
    linarith [hr.1]
  refine ⟨r,⟨hr.1,eps⟩,?_⟩
  intro old
  obtain ⟨k,hk,f,feet⟩ := B.choose_feet ha small sF inj upperReg (by simpa only [sq] using old)
  let C := B.tilt k hk
  have room : 3*a^2 < C.size^2 := fits
  have proj : 2*a^2 < C.patch.radius := separation
  obtain ⟨t,ht,width,newUpper⟩ := C.realize_raised_band sF (fun x hx => (floor x hx).2)
    ha room (by linarith [sq_nonneg a]) (by linarith [sq_nonneg a]) upperReg feet
  have newLower := C.descend sF inj imm floor (sq_pos_of_pos ha) ht (sq_pos_of_pos ht) width
    (by linarith [sq_nonneg t]) room proj (by simpa only [sq,Function.comp_apply] using lower.le)
    (fun x hx h => (crit x hx (by simpa only [sq,Function.comp_apply] using h)).mp) newUpper
  simpa only [sq] using newLower
