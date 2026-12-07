-- Adapted from: here:o060
import Submission.Lib.ModTwoCompactSupports.Excision
import Submission.Lib.ModTwoRectangleHomology.RelativeBox

/-! # Relative singular minmax and entire continuation trajectories -/

noncomputable section

namespace Submission.Lib.IsolatedRampIndex.RelativeMinmax

open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open Submission.Lib.ModTwoCompactSupports (map_carried bd_of_relBoundary)
open Submission.Lib.ModTwoRectangleHomology.BoxShell (pairCycles pairBounds)
open Set Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

/-- Filtration levels supporting a representative of the given relative class.
The exit is the complement of K; points in the exit impose no action condition. -/
def levels (K : Set X) (a : X → ℝ) (z : Chains X k) : Set ℝ :=
  {r | ∃ w, w-z ∈ relBoundaries K k ∧ w ∈ carried {x | x ∈ K → a x ≤ r} k}

def value (K : Set X) (a : X → ℝ) (z : Chains X k) : ℝ := sInf (levels K a z)

theorem levels_nonempty {K : Set X} {a : X → ℝ} (z : Chains X k)
    (ha : BddAbove (a '' K)) : (levels K a z).Nonempty := by
  obtain ⟨c,hc⟩ := ha
  exact ⟨c,z,by simp, fun σ _ t h => hc (mem_image_of_mem a h)⟩

theorem levels_bddBelow {K : Set X} {a : X → ℝ} {z : Chains X k}
    (hz : z ∉ relBoundaries K k) (ha : BddBelow (a '' K)) : BddBelow (levels K a z) := by
  obtain ⟨c,hc⟩ := ha
  refine ⟨c, ?_⟩
  rintro r ⟨w,hw,hsub⟩
  by_contra! hr
  have hwe : w ∈ carried Kᶜ k := by
    intro σ hσ t ht
    exact (not_le_of_gt hr) ((hc (mem_image_of_mem a ht)).trans (hsub hσ t ht))
  have hw₀ : w ∈ relBoundaries K k := (le_sup_right : carried Kᶜ k ≤ relBoundaries K k) hwe
  exact hz (by simpa using (relBoundaries K k).sub_mem hw₀ hw)

/-- The relative homology of two nearby sublevels cannot vanish in the degree
of the class whose minimax they enclose. This tests the ordinary Morse index
after passing to a finite-dimensional equivariant approximation. -/
theorem nonzero_sublevel_pair {n : ℕ} {K : Set X} {a : X → ℝ} {z : Chains X (n+1)}
    (hcycle : bd X n z ∈ carried Kᶜ n)
    (ha : (levels K a z).Nonempty) (hb : BddBelow (levels K a z))
    {u v : ℝ} (hu : u < value K a z) (hv : value K a z < v) :
    let U := {x | x ∈ K → a x ≤ v}
    let A := {x | x ∈ K → a x ≤ u}
    ∃ w ∈ pairCycles U A (n+1), w ∉ pairBounds U A (n+1) := by
  obtain ⟨r,⟨w,hw,hcar⟩,hr⟩ := exists_lt_of_csInf_lt ha hv
  have hbd := (carried Kᶜ n).add_mem (bd_of_relBoundary hw) hcycle
  rw [map_sub, sub_add_cancel] at hbd
  refine ⟨w, ⟨fun σ hσ t hx => (hcar hσ t hx).trans hr.le,
    fun σ hσ t hx => False.elim (hbd hσ t hx)⟩, ?_⟩
  rintro h
  obtain ⟨_,⟨b,_,rfl⟩,c,hc,he⟩ := Submodule.mem_sup.mp h
  have hbc : bd X (n+1) b + c = w := he
  rw [← hbc] at hw
  have hd : bd X (n+1) b ∈ relBoundaries K (n+1) :=
    (le_sup_left : (bd X (n+1)).range ≤ relBoundaries K (n+1)) ⟨b,rfl⟩
  have hcz : c-z ∈ relBoundaries K (n+1) := by
    convert (relBoundaries K (n+1)).sub_mem hw hd using 1
    abel
  exact hu.not_ge (csInf_le hb ⟨c,hcz,hc⟩)

theorem map_relBoundaries (f : C(X,Y)) {K : Set X} {L : Set Y} (he : MapsTo f Kᶜ Lᶜ)
    {z : Chains X k} (hz : z ∈ relBoundaries K k) : inducedChain f k z ∈ relBoundaries L k := by
  obtain ⟨b,hb⟩ := mem_relBoundaries.mp hz
  refine mem_relBoundaries.mpr ⟨inducedChain f (k+1) b, ?_⟩
  simpa only [map_sub, inducedChain_boundary] using map_carried f he hb

/-- A map preserving a nonzero relative class has a surviving input point
below any strict upper approximation to the source minmax, which ends above
any strict lower approximation to the target minmax. -/
theorem exists_crossing (f : C(X,Y)) {K : Set X} {L : Set Y} {a : X → ℝ} {b : Y → ℝ}
    {z : Chains X k} {w : Chains Y k} (he : MapsTo f Kᶜ Lᶜ)
    (hzw : inducedChain f k z - w ∈ relBoundaries L k)
    (ha : (levels K a z).Nonempty) (hb : BddBelow (levels L b w))
    {u v : ℝ} (hu : value K a z < u) (hv : v < value L b w) :
    ∃ x ∈ K, a x < u ∧ f x ∈ L ∧ v < b (f x) := by
  obtain ⟨r,⟨c,hcz,hc⟩,hr⟩ := exists_lt_of_csInf_lt ha hu
  have hm : inducedChain f k c - w ∈ relBoundaries L k := by
    have h := (relBoundaries L k).add_mem (map_relBoundaries f he hcz) hzw
    simpa only [map_sub, sub_add_sub_cancel] using h
  by_contra hn
  have hmap : MapsTo f {x | x ∈ K → a x ≤ r} {y | y ∈ L → b y ≤ v} := by
    intro x hx hfx
    have hxK : x ∈ K := by by_contra h; exact he h hfx
    exact le_of_not_gt fun h => hn ⟨x,hxK,(hx hxK).trans_lt hr,hfx,h⟩
  exact hv.not_ge (csInf_le hb ⟨inducedChain f k c,hm,map_carried f hmap hc⟩)

/-- Long finite continuations preserving a relative class give a single
entire continuation across the two minmax levels. The set N n consists of
middle points whose trajectories stay in the chosen blocks for n time units
on both ends. Descent on the ends orders their past and future action tests. -/
theorem exists_entire_crossing {Z : Type*} [TopologicalSpace Z]
    {K : Set X} {L : Set Y} {a : X → ℝ} {b : Y → ℝ} {z : Chains X k} {w : Chains Y k}
    (f : ℕ → C(X,Y)) (he : ∀ n, MapsTo (f n) Kᶜ Lᶜ)
    (hzw : ∀ n, inducedChain (f n) k z - w ∈ relBoundaries L k)
    (ha : (levels K a z).Nonempty) (hb : BddBelow (levels L b w))
    (N : ℕ → Set Z) (hn : Antitone N) (hc : IsCompact (N 0)) (hcl : ∀ n, IsClosed (N n))
    (past future : ℕ → Z → ℝ)
    (hp : ∀ n, ContinuousOn (past n) (N n)) (hq : ∀ n, ContinuousOn (future n) (N n))
    (hord : ∀ m n, m ≤ n → ∀ y ∈ N n, past m y ≤ past n y ∧ future n y ≤ future m y)
    (htrack : ∀ n x, x ∈ K → f n x ∈ L →
      ∃ y ∈ N n, past n y = a x ∧ future n y = b (f n x)) :
    ∃ y, ∀ n, y ∈ N n ∧ past n y ≤ value K a z ∧ value L b w ≤ future n y := by
  let P := value K a z
  let Q := value L b w
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hmono : Antitone ε := fun n m h => inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  have hlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))
  let S (n : ℕ) := {y ∈ N n | past n y ≤ P + ε n} ∩ {y ∈ N n | Q - ε n ≤ future n y}
  have hclosed (n : ℕ) : IsClosed (S n) :=
    ((hcl n).isClosed_le (hp n) continuousOn_const).inter ((hcl n).isClosed_le continuousOn_const (hq n))
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun n y hy => by
      have h := hord n (n+1) (Nat.le_succ _) y hy.1.1
      have hyt := hn (Nat.le_succ _) hy.1.1
      have hε' := hmono (Nat.le_succ n)
      exact ⟨⟨hyt,h.1.trans (hy.1.2.trans (by linarith))⟩,
        hyt, (show Q - ε n ≤ Q - ε (n+1) by linarith).trans (hy.2.2.trans h.2)⟩)
    (fun n => by
      obtain ⟨x,hx,hp',hfx,hq'⟩ := exists_crossing (f n) (he n) (hzw n) ha hb
        (show P < P + ε n by linarith [hε n]) (show Q - ε n < Q by linarith [hε n])
      obtain ⟨y,hy,hyP,hyQ⟩ := htrack n x hx hfx
      exact ⟨y,⟨hy,hyP ▸ hp'.le⟩,hy,hyQ ▸ hq'.le⟩)
    (hc.of_isClosed_subset (hclosed 0) (fun _ h => h.1.1)) hclosed
  have hall : ∀ n, y ∈ S n := mem_iInter.mp hy
  refine ⟨y, fun n => ⟨(hall n).1.1, ?_, ?_⟩⟩
  · apply ge_of_tendsto (show Tendsto (fun m => P + ε m) atTop (𝓝 P) by simpa using hlim.const_add P)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hord n m hm y (hall m).1.1).1.trans (hall m).1.2
  · apply le_of_tendsto (show Tendsto (fun m => Q - ε m) atTop (𝓝 Q) by simpa using hlim.const_sub Q)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hall m).2.2.trans (hord n m hm y (hall m).1.1).2

end Submission.Lib.IsolatedRampIndex.RelativeMinmax
