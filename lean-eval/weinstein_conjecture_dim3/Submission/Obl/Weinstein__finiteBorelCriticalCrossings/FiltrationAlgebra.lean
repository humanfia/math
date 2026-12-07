import Submission.Lib.FiniteBorelFiltration
import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.RelativeRank

/-! Consequences of a finite filtration for any action band, including a
band with a single contributing fixed point. -/

noncomputable section

namespace Submission.Obl.Weinstein__finiteBorelCriticalCrossings

open Set MorseFiltration
open Submission.Lib.FiniteBorelFiltration Submission.Lib.FiniteMorseApproximation
open Submission.Lib.ModTwoRectangleHomology.BoxShell
open Submission.Lib.ModTwoRectangleHomology.ReducedChains (carrier_mono)

namespace Band

variable {b c N : ℕ} {Y : Type*} [TopologicalSpace Y] {B : Presentation b c N Y}
  {f : State b c → ℝ} {K : Set (State b c)} {ψ : Flow ℝ Y} {T : ℝ} {a : Y → ℝ}
  {lo : Option ℝ} {v : ℝ}

local notation "sub" => stoppedSublevel ψ (B.liftSet K) T a

/-- Vanishing in an entire band follows from vanishing at all its marks. -/
theorem exact_band (F : Filtration B f K ψ T a lo v) {n : ℕ} (hn : 0 < n)
    (h : ∀ x ∈ K, critical f x → inBand lo v (f x) → B.localExact f x n) :
    ExactPair (sub (some v)) (sub lo) n := by
  rw [← F.first,← F.last]
  by_contra bad
  obtain ⟨j,_,hj,hbad⟩ := exists_layer F.stage F.mono (Nat.zero_le _) bad
  apply hbad
  apply (F.exact_step j hj n hn).mpr
  intro x hx
  obtain ⟨hK,hc,hi⟩ := F.eligible j hj x hx
  exact h x hK hc hi

private theorem eq_of_fixed {x y : State b c} (hx : x.2 = 0) (hy : y ∈ orbit x) : y = x := by
  obtain ⟨z,_,rfl⟩ := hy
  exact Prod.ext rfl (by simp [rotate,hx])

/-- A fixed orbit contributing one class, with all other stages silent in
the three adjacent degrees, gives rank one for the whole band. -/
theorem distinguished (F : Filtration B f K ψ T a lo v) {k : ℕ} {x : State b c}
    (hK : x ∈ K) (hc : critical f x) (hi : inBand lo v (f x)) (hfixed : x.2 = 0)
    (hnon : ¬ B.localExact f x (k+2)) (hrank : B.localRankAtMostOne f x (k+2))
    (away : ∀ y ∈ K, critical f y → inBand lo v (f y) → y ≠ x →
      ∀ n : ℕ, k+1 ≤ n → n ≤ k+3 → B.localExact f y n) :
    (¬ ExactPair (sub (some v)) (sub lo) (k+2)) ∧ RankPair (sub (some v)) (sub lo) (k+2) := by
  obtain ⟨j,⟨y,hy,hrot⟩,unique⟩ := F.covers x hK hc hi
  have hj : F.mark j.val = some x := (eq_of_fixed hfixed hrot) ▸ hy
  have other (l : ℕ) (hl : l < F.length) (hne : l ≠ j.val) (n : ℕ)
      (hlo : k+1 ≤ n) (hhi : n ≤ k+3) : ExactPair (F.stage (l+1)) (F.stage l) n := by
    apply (F.exact_step l hl n (by omega)).mpr
    intro z hz
    obtain ⟨hzK,hzc,hzi⟩ := F.eligible l hl z hz
    apply away z hzK hzc hzi _ n hlo hhi
    intro he
    have hself : x ∈ orbit x := ⟨1,norm_one,Prod.ext rfl (by simp [rotate])⟩
    exact hne (congrArg Fin.val (unique ⟨l,hl⟩ ⟨x,hz.trans (congrArg some he),hself⟩))
  have hs : ¬ExactPair (F.stage (j.val+1)) (F.stage j.val) (k+2) :=
    fun h => hnon ((F.exact_step j.val j.isLt (k+2) (by omega)).mp h x hj)
  have hr : RankPair (F.stage (j.val+1)) (F.stage j.val) (k+2) := by
    apply F.rank_step j.val j.isLt (k+2) (by omega)
    intro z hz
    exact (Option.some.inj (hj.symm.trans hz)) ▸ hrank
  rw [← F.first,← F.last]
  constructor
  · obtain ⟨z,hz,hb⟩ := surviving_cycle F.stage F.mono (k := k+1) j.isLt
      (fun l hl => other l (hl.trans j.isLt) hl.ne _ le_rfl (by omega)) hs
      (fun l hl hm => other l hm hl.ne' _ (by omega) le_rfl)
    exact fun h => hb (h ⟨carrier_mono (F.mono j.isLt) _ hz.1,hz.2⟩)
  · exact rank_filtration F.stage F.mono j.isLt hr
      (fun l hl hne => other l hl hne _ (by omega) (by omega))

theorem finite_values (F : Filtration B f K ψ T a none v)
    (hinv : ∀ z : ℂ, ‖z‖ = 1 → ∀ y, f (rotate z y) = f y) :
    (f '' {x | x ∈ K ∧ critical f x ∧ f x ≤ v}).Finite := by
  let value (j : Fin F.length) := (F.mark j.val).elim 0 f
  apply (Set.finite_range value).subset
  rintro _ ⟨x,⟨hx,hc,hv⟩,rfl⟩
  obtain ⟨j,⟨_,hy,⟨z,hz,rfl⟩⟩,_⟩ := F.covers x hx hc ⟨by simp,hv⟩
  exact ⟨j,by simp [value,hy,hinv z hz x]⟩

end Band
end Submission.Obl.Weinstein__finiteBorelCriticalCrossings
