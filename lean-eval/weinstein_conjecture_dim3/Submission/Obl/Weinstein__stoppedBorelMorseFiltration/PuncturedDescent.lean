-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, PuncturedDescent.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.StoppedFlow

/-! Compact subsets of a punctured critical sublevel descend uniformly under
stopped forward flow whenever the lower half-band contains no rest value. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.StoppedFlow

open Set Topology Function
open Submission.Lib.FiniteMorseApproximation (Parameter)
open Submission.Lib.IsolatedRampIndex.ExitQuotient
open Submission.Lib.IsolatedRampIndex.FiniteIsolation
open scoped NNReal

variable {X : Type*} [TopologicalSpace X] (S : CappedSystem X) (p : Parameter)

abbrev survivors (u : ℝ) := staying (S.flow p) S.block (Icc 0 u)

def Strict : Prop := ∀ x ∈ survivors S p 1,
  S.action p (S.flow p 1 x) = S.action p x → Rest S p x

theorem survivors_closed (u : ℝ) : IsClosed (survivors S p u) :=
  staying_closed S.closed _ (fun _ _ => (S.flow p).continuous continuous_const continuous_id)

theorem initial_mem {u : ℝ} (hu : 0 ≤ u) {x : X} (hx : x ∈ survivors S p u) : x ∈ S.block := by
  simpa only [Flow.map_zero_apply] using hx 0 ⟨le_rfl,hu⟩

theorem survivors_compact {u : ℝ} (hu : 0 ≤ u) : IsCompact (survivors S p u) :=
  S.compact.of_isClosed_subset (survivors_closed S p u) (fun _ => initial_mem S p hu)

theorem long_live (x : Carrier S p) (hx : x.val ∈ survivors S p (2*S.T)) : x ∉ Exit S p := by
  change ¬ ¬ _
  apply not_not.mpr
  intro t ht
  apply S.segments.isolates_midpoint p
  intro s hs
  rw [← Flow.map_add]
  by_cases h : 0 ≤ s+t
  · exact hx _ ⟨h,by linarith [hs.2,ht.2]⟩
  · exact x.property _ ⟨by linarith [hs.1,ht.1],le_of_not_ge h⟩

theorem unit_iterate (n : ℕ) (x : X) : (S.flow p 1)^[n] x = S.flow p (n:ℝ) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,← Flow.map_add,Nat.cast_succ,add_comm]

theorem compact_down [T2Space X] {l c : ℝ} (strict : Strict S p)
    (gap : ∀ x ∈ S.block, Rest S p x → S.action p x ∉ Ico l c)
    {A : Set (S.Space p)} (hA : A ⊆ punctured S p c) (compact : IsCompact A) :
    ∃ d : ℝ≥0, MapsTo (forward S p d) A (level S p l) := by
  let : T2Space (S.Space p) := IndexTopology.indexHausdorff S p
  let : CompactSpace (Carrier S p) := isCompact_iff_compactSpace.mp
    (carrier_compact _ _ _ S.closed S.compact S.time_nonneg)
  let b := 2*S.T+1
  have hb : 1 ≤ b := by dsimp [b]; linarith [S.time_nonneg]
  let K := (includeState S p) ⁻¹' A ∩ (Subtype.val : Carrier S p → X) ⁻¹' survivors S p b
  have hK : IsClosed K := (compact.isClosed.preimage (continuous_include _)).inter
    ((survivors_closed S p b).preimage continuous_subtype_val)
  let U := Subtype.val '' K
  let f : C(X,X) := ⟨S.flow p 1,(S.flow p).continuous continuous_const continuous_id⟩
  have hloss (x : X) (hx : x ∈ U) : S.action p (f x) < c := by
    obtain ⟨y,hy,rfl⟩ := hx
    have hy' := hA hy.1
    have hstay : y.val ∈ survivors S p 1 := fun t ht => hy.2 t ⟨ht.1,ht.2.trans hb⟩
    have hlive := long_live S p y (fun t ht => hy.2 t ⟨ht.1,by dsimp [b]; linarith [ht.2]⟩)
    have hv := hy'.1 (show includeState S p y ≠ indexPoint S p from fun he => hlive (include_eq_point_iff.mp he))
    change action _ _ _ (S.action p) (includePoint _ y) ≤ c at hv
    rw [action_include _ _ hlive] at hv
    have hdesc := S.descends p y.val 1 zero_le_one hstay
    change S.action p (S.flow p 1 y.val) < c
    apply lt_of_le_of_ne (hdesc.trans hv)
    intro he
    have eqn := le_antisymm hdesc (hv.trans he.ge)
    exact hy'.2 ⟨y,rfl,strict y hstay eqn,eqn.symm.trans he⟩
  have monotone (x : X) (hx : x ∈ survivors S p 1) : S.action p (f x) ≤ S.action p x :=
    S.descends p x 1 zero_le_one hx
  have dec (x : X) (hx : x ∈ survivors S p 1) (hl : l ≤ S.action p (f x)) (hc : S.action p x < c) :
      S.action p (f x) < S.action p x := by
    refine lt_of_le_of_ne (monotone x hx) (fun he => ?_)
    exact gap x (initial_mem S p zero_le_one hx) (strict x hx he) ⟨hl.trans (monotone x hx),hc⟩
  obtain ⟨n,hn⟩ := MorseFiltration.compact_escape (S.action p) f (survivors_compact S p zero_le_one)
    (hK.isCompact.image continuous_subtype_val) hloss monotone dec
  let d : ℝ≥0 := ⟨b+(n:ℝ)+1,by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  refine ⟨d,?_⟩
  intro v hv he
  obtain ⟨x,y,hx,hy,_,hy',heq,hs⟩ := track S p he
  have hd : (d:ℝ) = b+(n:ℝ)+1 := rfl
  have hxU : x.val ∈ U := ⟨x,⟨show includeState S p x ∈ A from hx.symm ▸ hv,fun t ht => hs t ⟨ht.1,by rw [hd]; linarith [ht.2,Nat.cast_nonneg (α := ℝ) n]⟩⟩,rfl⟩
  have ht := hn x hxU (by
    intro j hj
    change (S.flow p 1)^[j] x.val ∈ survivors S p 1
    rw [unit_iterate]
    intro t hu
    rw [← Flow.map_add]
    have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
    exact hs _ ⟨add_nonneg hu.1 (Nat.cast_nonneg _),by rw [hd]; linarith [hu.2]⟩)
  change S.action p ((S.flow p 1)^[n+1] x.val) < l at ht
  rw [unit_iterate,Nat.cast_succ] at ht
  change action _ _ _ (S.action p) _ ≤ l
  rw [← hy,action_include _ _ hy',heq]
  apply le_trans _ ht.le
  have dt : 0 ≤ (d:ℝ)-((n:ℝ)+1) := by rw [hd]; linarith
  have later := S.descends p (S.flow p ((n:ℝ)+1) x.val) _ dt (fun t hh => by
    rw [← Flow.map_add]
    exact hs _ ⟨by linarith [hh.1,Nat.cast_nonneg (α := ℝ) n],by linarith [hh.2]⟩)
  simpa only [← Flow.map_add,sub_add_cancel] using later

theorem punctured_exact [T2Space X] {l c : ℝ} (strict : Strict S p)
    (gap : ∀ x ∈ S.block, Rest S p x → S.action p x ∉ Ico l c) (n : ℕ) :
    MorseFiltration.ExactPair (punctured S p c) (level S p l) (n+1) := by
  apply MorseFiltration.exact_of_compact_deformation
  intro A ha hc
  obtain ⟨d,hd⟩ := compact_down S p strict gap ha hc
  exact ⟨_,homotopy S p d,fun t _ hx => forward_punctured S p (shrink t d) c hx,
    fun t _ hx => forward_level S p (shrink t d) l hx,hd⟩

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.StoppedFlow
