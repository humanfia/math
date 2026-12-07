-- Adapted from: here:o060
import Submission.Lib.IsolatedRampIndex.IndexAction
import Submission.Lib.IsolatedRampIndex.RelativeMinmax

/-! # An entire finite-dimensional trajectory across transported minmax levels -/

noncomputable section

namespace Submission.Lib.IsolatedRampIndex.FiniteIsolation

open Set Topology ExitQuotient
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open scoped NNReal

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
  {φ ψ : Flow ℝ X} {N : Set X} {T W : ℝ}

/-- Descent requires only the portion of the autonomous trajectory in the block. -/
def Descends (φ : Flow ℝ X) (N : Set X) (a : X → ℝ) : Prop :=
  ∀ x t, 0 ≤ t → x ∈ staying φ N (Icc 0 t) → a (φ t x) ≤ a x

namespace RampProcess

variable (R : RampProcess P φ ψ W) (p : P)

private theorem descent_on_interval {f : Flow ℝ X} {a : X → ℝ} (hd : Descends f N a)
    {u v : ℝ} (huv : u ≤ v) {y : X}
    (auto : ∀ t ∈ Icc u v, ∀ x, R.evolve p u t x = f (t-u) x)
    (stay : ∀ t ∈ Icc u v, R.evolve p 0 t y ∈ N) :
    a (R.evolve p 0 v y) ≤ a (R.evolve p 0 u y) := by
  have track t (ht : t ∈ Icc u v) :
      f (t-u) (R.evolve p 0 u y) = R.evolve p 0 t y :=
    (auto t ht _).symm.trans (R.trans p 0 u t y)
  rw [← track v ⟨huv,le_rfl⟩]
  apply hd _ _ (sub_nonneg.mpr huv)
  intro s hs
  have hts : u+s ∈ Icc u v := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hh := stay _ hts
  rw [← track _ hts] at hh
  simpa using hh

/-- A relation proved on a single capped map produces a whole orbit of the
specified physical process. The orbit crosses the two relative minmax levels
on the constant ends and stays in the compact block for all real times. -/
theorem entire_crossing (hc : IsCompact N) (hN : IsClosed N) (hW : 0 ≤ W) (hT : 0 ≤ T)
    (h : R.Window N T) (a b : C(X,ℝ)) (ha : Descends φ N a) (hb : Descends ψ N b)
    {k : ℕ} (z : Chains (PointedIndex φ N T) (k+1)) (w : Chains (PointedIndex ψ N T) (k+1))
    (hz : bd _ k z ∈ carried (live φ N T)ᶜ k)
    (hw : w ∉ relBoundaries (live ψ N T) (k+1))
    (rel : inducedChain ((R.capped hW hT h p).mapAt hT hN 0) (k+1) z - w ∈
      relBoundaries (live ψ N T) (k+1)) :
    ∃ y : X, (∀ t, R.evolve p 0 t y ∈ N) ∧
      (∀ t ≤ 0, a (R.evolve p 0 t y) ≤ RelativeMinmax.value (live φ N T) (action φ N T a) z) ∧
      ∀ t ≥ W, RelativeMinmax.value (live ψ N T) (action ψ N T b) w ≤ b (R.evolve p 0 t y) := by
  let S := R.capped hW hT h p
  let f (n : ℕ) := S.mapAt hT hN n
  let A (n : ℕ) : ℝ := capLeft T n
  let B (n : ℕ) : ℝ := capRight W T n
  let u (t : ℝ) (x : X) := R.evolve p 0 t x
  let C (n : ℕ) := staying u N (Icc (A n) (B n))
  have reachL n : A n = -T-(n:ℝ) := by simp [A,capLeft]
  have reachR n : B n = W+T+(n:ℝ) := by simp [B,capRight]
  have negA n : A n ≤ 0 := by rw [reachL]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have posB n : W ≤ B n := by rw [reachR]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have decA : Antitone A := fun m n hmn => by
    rw [reachL,reachL]; linarith [show (m:ℝ) ≤ n by exact_mod_cast hmn]
  have incB : Monotone B := fun m n hmn => by
    rw [reachR,reachR]; linarith [show (m:ℝ) ≤ n by exact_mod_cast hmn]
  have cont t : Continuous (u t) := R.continuous.comp
    (f := fun x : X => ((p,0),t,x)) (by fun_prop)
  have closedC n : IsClosed (C n) := staying_closed hN _ (fun t _ => cont t)
  have compC : IsCompact (C 0) := by
    apply hc.of_isClosed_subset (closedC 0)
    intro x hx
    simpa [u,R.refl] using hx 0 ⟨negA _, hW.trans (posB _)⟩
  have ord (m n : ℕ) (hmn : m ≤ n) (y : X) (hy : y ∈ C n) :
      a (u (A m) y) ≤ a (u (A n) y) ∧ b (u (B n) y) ≤ b (u (B m) y) := by
    constructor
    · apply R.descent_on_interval p ha (decA hmn)
      · exact fun t ht x => R.left p _ t x (negA _) (ht.2.trans (negA _))
      · exact fun t ht => hy t ⟨ht.1,ht.2.trans ((negA _).trans (hW.trans (posB _)))⟩
    · apply R.descent_on_interval p hb (incB hmn)
      · exact fun t ht x => R.right p _ t x (posB _) ((posB _).trans ht.1)
      · exact fun t ht => hy t ⟨(negA _).trans (hW.trans ((posB _).trans ht.1)),ht.2⟩
  have track n v (hv : v ∈ live φ N T) (hv' : f n v ∈ live ψ N T) :
      ∃ y ∈ C n, a (u (A n) y) = action φ N T a v ∧ b (u (B n) y) = action ψ N T b (f n v) := by
    obtain ⟨x,hx,rfl,hend,_⟩ := S.track hT hN (show S.timeMap hT hN (n,v) ≠ point _ from hv')
    let y := R.evolve p (A n) 0 x
    have traj t : u t y = R.evolve p (A n) t x := R.trans _ _ _ _ _
    refine ⟨y, fun t ht => ?_, ?_, ?_⟩
    · rw [traj]
      have mem : t-A n ∈ Icc 0 (S.length n) :=
        ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 _⟩
      have ht' := hx _ mem
      change R.evolve p (A n) (A n+(t-A n)) x.val ∈ N at ht'
      simpa using ht'
    · rw [traj,R.refl,action_include a x (fun he => hv (include_of_exit he))]
    · change f n (includePoint _ x) = _ at hend
      have he : S.endpoint hT ⟨(n,x),hx⟩ ∉ exit ψ N T := fun e => hv' (hend.trans (include_of_exit e))
      rw [traj,hend,action_include b _ he]
      change b (R.evolve p (A n) (B n) x.val) = b (R.evolve p (A n) (A n + (B n - A n)) x.val)
      rw [add_sub_cancel]
  obtain ⟨y,hy⟩ := RelativeMinmax.exists_entire_crossing (z := z) (w := w) f
    (fun _ _ hv => by
      obtain rfl : _ = point _ := Classical.not_not.mp hv
      exact not_not.mpr rfl)
    (fun n => R.class_for_caps hW hT h p hN hz rel n)
    (RelativeMinmax.levels_nonempty z ((hc.image a.continuous).bddAbove.mono (action_image hT a)))
    (RelativeMinmax.levels_bddBelow hw ((hc.image b.continuous).bddBelow.mono (action_image hT b)))
    C (fun _ _ hmn _ hy t ht => hy t (Icc_subset_Icc (decA hmn) (incB hmn) ht))
    compC closedC (fun n y => a (u (A n) y)) (fun n y => b (u (B n) y))
    (fun _ => (a.continuous.comp (cont _)).continuousOn) (fun _ => (b.continuous.comp (cont _)).continuousOn)
    ord track
  have cover t : ∃ n, t ∈ Icc (A n) (B n) := by
    obtain ⟨n,hn⟩ := exists_nat_ge |t|
    exact ⟨n, by rw [reachL,reachR]; constructor <;> linarith [neg_abs_le t,le_abs_self t]⟩
  have inside t : u t y ∈ N := by
    obtain ⟨n,hn⟩ := cover t
    exact (hy n).1 t hn
  refine ⟨y,inside,?_,?_⟩
  · intro t ht
    obtain ⟨n,hn⟩ := cover t
    refine le_trans (R.descent_on_interval p ha hn.1 (y := y) ?_ (fun s _ => inside s)) (hy n).2.1
    exact fun s hs x => R.left _ _ _ _ (negA _) (hs.2.trans ht)
  · intro t ht
    obtain ⟨n,hn⟩ := cover t
    refine le_trans (hy n).2.2 (R.descent_on_interval p hb hn.2 (y := y) ?_ (fun s _ => inside s))
    exact fun s hs x => R.right _ _ _ _ ht (ht.trans hs.1)

end RampProcess
end Submission.Lib.IsolatedRampIndex.FiniteIsolation
