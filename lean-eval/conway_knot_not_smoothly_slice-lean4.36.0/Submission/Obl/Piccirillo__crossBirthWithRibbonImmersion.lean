import Mathlib
import ChallengeDeps
import Submission.Lib.RibbonImmersion
import Submission.Lib.RibbonSurface
import Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion.Window
import Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion.ClearBall
import Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion.AdjoinCap
set_option linter.unusedVariables false

/-!
# `Submission.Piccirillo.crossBirthWithRibbonImmersion`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Piccirillo__crossBirthWithRibbonImmersion/`
belong to this obligation.
-/

open Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion
open Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab (realization_of_superlevel_match)
open Submission.Lib.RibbonSurface Submission.Lib.RibbonImmersion
open Set Metric

theorem Submission.Piccirillo.crossBirthWithRibbonImmersion : ∀ (d : ℕ) (F : Submission.Lib.RibbonSurface.Plane → LeanEval.KnotTheory.R3 × ℝ), ContDiff ℝ (⊤ : ℕ∞) F → Set.InjOn F (Submission.Lib.RibbonSurface.domain d) → (∀ x ∈ Submission.Lib.RibbonSurface.domain d, Function.Injective (fderiv ℝ F x)) → (∀ x ∈ Submission.Lib.RibbonSurface.domain d, 0 ≤ (F x).2 ∧ ((F x).2 = 0 ↔ x ∈ Submission.Lib.RibbonSurface.rim d)) → ∀ (p : Submission.Lib.RibbonSurface.Plane), p ∈ Submission.Lib.RibbonSurface.domain d → 0 < (F p).2 → (∀ x ∈ Submission.Lib.RibbonSurface.domain d, (F x).2 = (F p).2 → fderiv ℝ (Prod.snd ∘ F) x = 0 → x = p) → ∀ φ : Submission.Lib.RibbonSurface.Plane → Submission.Lib.RibbonSurface.Plane, φ p = 0 → ContDiffAt ℝ (⊤ : ℕ∞) φ p → Function.Bijective (fderiv ℝ φ p) → Filter.Eventually (fun x => (F x).2 = (F p).2 - (φ x).1 ^ 2 - (φ x).2 ^ 2) (nhds p) → ∀ ε : ℝ, 0 < ε → ∃ r ∈ Set.Ioo (0 : ℝ) ε, Submission.Lib.RibbonImmersion.RealizedAbove d F ((F p).2 + r) → Submission.Lib.RibbonImmersion.RealizedAbove d F ((F p).2 - r) := by
  intro d F sF jF imF floor p hp pos unique φ φp sφ iφ form ε hε
  obtain ⟨ρ,hρ,inj,regular⟩ := spatial_cap_germ sF (imF p hp) φp sφ iφ.1 form
  have side (x : Plane) (hx : x ∈ domain d) (h : 0 < (F x).2) : domain d ∈ nhds x :=
    Submission.Lib.BranchedCoverSheets.interior_nhds hx (fun hr => h.ne' ((floor x hx).2.mpr hr))
  obtain ⟨r,hr,⟨W⟩⟩ := exists_birth_window (Submission.Lib.BranchedCoverSheets.domain_compact d)
    sF jF imF side hp pos unique hρ inj regular hε
  refine ⟨r,hr,?_⟩
  rintro ⟨g,hg,mark⟩
  rw [W.upper] at hg
  have upper_mark : EqOn g (Prod.fst ∘ F) {x ∈ W.exterior | (F x).2 = (F p).2 + r} :=
    fun _ hx => mark ⟨W.exterior_sub hx.1,hx.2⟩
  obtain ⟨old,hOld,old_mark⟩ := realization_of_superlevel_match W.transport ⟨g,hg,upper_mark⟩
  let A := {x ∈ W.exterior | (F p).2 - r ≤ (F x).2}
  have cA : IsCompact A := W.compact_exterior.inter_right
    (isClosed_le continuous_const sF.snd.continuous)
  obtain ⟨m,hm,fixed,cleared⟩ := clear_inner_ball cA hOld (F p).1 W.radius_pos
  have sep : Disjoint A W.cap := W.separate.mono_left (fun _ hx => hx.1)
  have space : Disjoint (m '' A) ((Prod.fst ∘ F) '' W.cap) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact cleared x hx (eq ▸ W.small_cap hy)
  obtain ⟨G,hG,gA,gB⟩ := adjoin_cap cA W.compact_cap sep hm sF.fst W.inj_cap W.imm_cap space
  refine ⟨G,?_,?_⟩
  · rwa [W.lower]
  · intro x hx
    have mem : x ∈ A ∪ W.cap := by
      rw [← W.lower]
      exact ⟨hx.1,hx.2.ge⟩
    rcases mem with xa | xb
    · have eq := old_mark (show x ∈ {x ∈ W.exterior | (F x).2 = (F p).2 - r} from ⟨xa.1,hx.2⟩)
      have out : old x ∉ ball (F p).1 W.radius := eq ▸ W.clear_level x xa.1 hx.2
      exact (gA xa).trans ((fixed out).trans eq)
    · exact gB xb
