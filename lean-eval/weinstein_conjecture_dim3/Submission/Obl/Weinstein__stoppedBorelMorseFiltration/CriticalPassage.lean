-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, CriticalPassage.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.UpperDescent

/-! Between successive critical actions only the central levels with one
orbit restored at a time need to be marked in the finite filtration. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.StoppedFlow

open Set Topology MorseFiltration
open Submission.Lib.FiniteMorseApproximation (Parameter)
open Submission.Lib.IsolatedRampIndex.ExitQuotient
open Submission.Lib.IsolatedRampIndex.FiniteIsolation

variable {X : Type*} [TopologicalSpace X] (S : CappedSystem X) (p : Parameter)

theorem center_level {c : ℝ} {v : S.Space p} (hc : v ∈ center S p c) (u : ℝ) :
    v ∈ level S p u ↔ c ≤ u := by
  obtain ⟨x,rfl,hr,hc'⟩ := hc
  have live := resting_live S p hr
  change (_ → action _ _ _ (S.action p) (includePoint _ x) ≤ u) ↔ _
  rw [action_include _ _ live,hc']
  exact ⟨fun h => h (fun he => live (include_eq_point_iff.mp he)),fun h _ => h⟩

theorem level_punctured {l c : ℝ} (h : l < c) : level S p l ⊆ punctured S p c :=
  fun _ hx => ⟨(S.filtration p).sublevel_mono h.le hx,fun he => h.not_ge ((center_level S p he l).mp hx)⟩

theorem no_center {c : ℝ} (h : ∀ x ∈ S.block, Rest S p x → S.action p x ≠ c) :
    center S p c = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ ⟨x,_,hr,he⟩ => h x.val (carrier_mem S p x) hr he)

theorem exit_level : ∃ a : ℝ, ∀ r ≤ a, level S p r = {indexPoint S p} := by
  obtain ⟨b,hb⟩ := (S.compact.image (S.action p).continuous).bddBelow
  refine ⟨b-1,fun r hr => Subset.antisymm ?_ ((S.filtration p).exit_subset r)⟩
  intro v hv
  by_contra hn
  obtain ⟨x,hl,rfl⟩ := exists_representative (show v ≠ indexPoint S p from hn)
  have hu := hv hn
  change action _ _ _ (S.action p) _ ≤ r at hu
  rw [action_include _ _ hl] at hu
  linarith [show b ≤ S.action p x.val from hb (mem_image_of_mem _ (carrier_mem S p x))]

theorem upper_exact {c : ℝ} (strict : Strict S p) (clip : Clip S p c (center S p c)) :
    ∃ ε > 0, ∀ r ∈ Icc c (c+ε), ∀ n : ℕ, ExactPair (level S p r) (level S p c) (n+1) := by
  obtain ⟨ε,hε,f,H,hf,hH⟩ := upper_deformation S p strict clip
  refine ⟨ε,hε,?_⟩
  intro r hr n
  apply exact_of_compact_deformation
  exact fun _ hA _ => ⟨f,H,(fun t x => hH t r hr.1 x),(fun t x => hH t c le_rfl x),
    fun _ hx => hf ((S.filtration p).sublevel_mono hr.2 (hA hx))⟩

theorem passage_exact [T2Space X] {l v : ℝ} (hlv : l < v) (strict : Strict S p)
    (gap : ∀ x ∈ S.block, Rest S p x → S.action p x ∉ Ioo l v)
    (clip : Clip S p l (center S p l)) (n : ℕ) : ExactPair (punctured S p v) (level S p l) (n+1) := by
  obtain ⟨ε,hε,hu⟩ := upper_exact S p strict clip
  let m := min ((l+v)/2) (l+ε)
  have h₁ : l < m := lt_min (by linarith) (by linarith)
  have h₂ : m < v := (min_le_left ..).trans_lt (by linarith)
  apply attach ((S.filtration p).sublevel_mono h₁.le) (level_punctured S p h₂) _ (hu m ⟨h₁.le,min_le_right ..⟩ n)
  apply punctured_exact S p strict
  exact fun x hx hr he => gap x hx hr ⟨h₁.trans_le he.1,he.2⟩

theorem bottom_exact [T2Space X] {v : ℝ} (strict : Strict S p)
    (gap : ∀ x ∈ S.block, Rest S p x → v ≤ S.action p x) (n : ℕ) :
    ExactPair (punctured S p v) {indexPoint S p} (n+1) := by
  obtain ⟨a,ha⟩ := exit_level S p
  rw [← ha a le_rfl]
  exact punctured_exact S p strict (fun x hx hr he => he.2.not_ge (gap x hx hr)) n

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.StoppedFlow
