-- Adapted from: here:o060
import Submission.Lib.IsolatedRampIndex.CappedContinuation

/-! # Uniform isolation for translations of an entire continuation -/

noncomputable section

namespace Submission.Lib.IsolatedRampIndex.FiniteIsolation

open Set Topology

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
variable {φ ψ : Flow ℝ X} {N : Set X} {T W : ℝ}

/-- An autonomous field isolates a block if whole orbits in it lie in its interior. -/
def Isolates (φ : Flow ℝ X) (N : Set X) : Prop :=
  ∀ x, (∀ t, φ t x ∈ N) → x ∈ interior N

/-- A family of time-dependent evolutions which are autonomous off [0,W].
The arguments of `evolve` are the starting time and the ending time. -/
structure RampProcess (P : Type*) [TopologicalSpace P] (φ ψ : Flow ℝ X) (W : ℝ) where
  evolve : P → ℝ → ℝ → X → X
  continuous : Continuous (fun z : (P × ℝ) × (ℝ × X) => evolve z.1.1 z.1.2 z.2.1 z.2.2)
  refl : ∀ p a x, evolve p a a x = x
  trans : ∀ p a b c x, evolve p b c (evolve p a b x) = evolve p a c x
  left : ∀ p a b x, a ≤ 0 → b ≤ 0 → evolve p a b x = φ (b-a) x
  right : ∀ p a b x, W ≤ a → W ≤ b → evolve p a b x = ψ (b-a) x

namespace RampProcess

variable (R : RampProcess P φ ψ W)

def Window (N : Set X) (T : ℝ) : Prop :=
  ∀ p c x, (∀ t ∈ Icc (c-T) (c+T), R.evolve p c t x ∈ N) → x ∈ interior N

theorem Window.mono {R : RampProcess P φ ψ W} (h : R.Window N T) {S : ℝ} (hs : T ≤ S) :
    R.Window N S :=
  fun p c x hseg => h p c x fun t ht => hseg t ⟨by linarith [ht.1],by linarith [ht.2]⟩

/-- Checking whole trajectories for each ramp and both autonomous limit flows
gives a uniform window at every real time, including unbounded translates. -/
theorem window_of_isolation [CompactSpace P] (hc : IsCompact N) (hN : IsClosed N)
    (hp : Isolates φ N) (hq : Isolates ψ N)
    (hr : ∀ p c x, (∀ t, R.evolve p c t x ∈ N) → x ∈ interior N) :
    ∃ T : ℝ, 0 ≤ T ∧ R.Window N T := by
  have end_time (f : Flow ℝ X) (h : Isolates f N) :
      ∃ n : ℕ, ∀ x, x ∈ staying f N (Icc (-(n:ℝ)) n) → x ∈ interior N := by
    obtain ⟨n,hn⟩ := uniform_time (P := Unit) hc hN (fun _ => f.toFun)
      (fun _ => f.continuous continuous_const continuous_snd) (fun _ _ => f.map_zero_apply _)
      (fun _ => h)
    exact ⟨n,hn ()⟩
  obtain ⟨a,ha⟩ := end_time φ hp
  obtain ⟨b,hb⟩ := end_time ψ hq
  let lo : ℝ := -(a:ℝ)
  let hi : ℝ := W + b
  let C := ↥(Icc lo hi)
  let u (k : P × C) (s : ℝ) (x : X) := R.evolve k.1 k.2 (k.2+s) x
  have cont s : Continuous (fun z : (P × C) × X => u z.1 s z.2) := by
    exact R.continuous.comp (f := fun z : (P × C) × X =>
      ((z.1.1,(z.1.2:ℝ)),(z.1.2:ℝ)+s,z.2)) (by dsimp only [C]; fun_prop)
  have hz (k : P × C) (x : X) : u k 0 x = x := by simp [u,R.refl]
  have hall (k : P × C) (x : X) (hk : ∀ s, u k s x ∈ N) : x ∈ interior N := by
    apply hr k.1 k.2 x
    intro t
    simpa [u] using hk (t-k.2)
  obtain ⟨n,hn⟩ := uniform_time hc hN u cont hz hall
  let T : ℝ := a + (b:ℝ) + n
  have hTa : (a:ℝ) ≤ T := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b,Nat.cast_nonneg (α := ℝ) n]
  have hTb : (b:ℝ) ≤ T := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) n]
  have hTn : (n:ℝ) ≤ T := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b,Nat.cast_nonneg (α := ℝ) n]
  refine ⟨T, (Nat.cast_nonneg a).trans hTa, ?_⟩
  intro p c x hstay
  by_cases hleft : c ≤ lo
  · apply ha x
    intro s hs
    have hc0 : c ≤ 0 := by dsimp [lo] at hleft; linarith [Nat.cast_nonneg (α := ℝ) a]
    have hc1 : c+s ≤ 0 := by dsimp [lo] at hleft; linarith [hs.2]
    have hh := hstay (c+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
    simpa [R.left p c (c+s) x hc0 hc1] using hh
  by_cases hright : hi ≤ c
  · apply hb x
    intro s hs
    have hc0 : W ≤ c := by dsimp [hi] at hright; linarith [Nat.cast_nonneg (α := ℝ) b]
    have hc1 : W ≤ c+s := by dsimp [hi] at hright; linarith [hs.1]
    have hh := hstay (c+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
    simpa [R.right p c (c+s) x hc0 hc1] using hh
  let k : P × C := (p, ⟨c, le_of_not_ge hleft, le_of_not_ge hright⟩)
  apply hn k x
  intro s hs
  exact hstay (c+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩

/-- Cut the same profile at any pair of sufficiently long autonomous ends.
The resulting pointed index spaces depend only on the fixed window T. -/
def segment (hW : 0 ≤ W) (hT : 0 ≤ T) (h : R.Window N T)
    (a b : C(P,ℝ)) (ha : ∀ p, a p + T ≤ 0) (hb : ∀ p, W + T ≤ b p) :
    Segment P φ ψ N T where
  length := b - a
  nonneg := fun p => by change 0 ≤ b p-a p; linarith [ha p,hb p]
  path p t x := R.evolve p (a p) (a p+t) x
  continuous := R.continuous.comp (f := fun z : ℝ × (P × X) =>
    ((z.2.1,a z.2.1),a z.2.1+z.1,z.2.2)) (by fun_prop)
  start p t x ht := by
    rw [R.left p (a p) (a p+t) x (by linarith [ha p]) (by linarith [ha p,ht.2])]
    simp
  finish p t x ht := by
    change R.evolve p (a p) (a p + (b p - a p + t)) x = ψ t (R.evolve p (a p) (a p + (b p-a p)) x)
    rw [show a p+(b p-a p+t) = b p+t by ring, add_sub_cancel]
    rw [← R.trans p (a p) (b p) (b p+t) x,R.right _ _ _ _ (by linarith [hb p]) (by linarith [hb p,ht.1])]
    simp
  interior_of_window p t x _ hseg := by
    apply h p (a p+t) _
    intro s hs
    rw [R.trans]
    have hs' : s-a p ∈ Icc (t-T) (t+T) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    simpa using hseg (s-a p) hs'

end RampProcess
end Submission.Lib.IsolatedRampIndex.FiniteIsolation
