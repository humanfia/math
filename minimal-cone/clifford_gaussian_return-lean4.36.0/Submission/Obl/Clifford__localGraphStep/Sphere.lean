import Submission.Obl.Clifford__localGraphStep.Finite
import Submission.Obl.Clifford__roundProjection
import Submission.Obl.Clifford__roundEnergy
import Submission.Obl.Clifford__roundCompactness

/-! # Passing from the polynomial equations to a sphere solution

The two limits have different parameter regimes. To exclude obstructions
we let the amplitude tend to zero and the degree tend to infinity. For
solvability we then fix the amplitude and let the degree tend to infinity.
-/

open Set Filter Submission.Lib.CliffordRound
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__localGraphStep

variable {k : ℕ} {Q : Operator k}

/-- A degree can be chosen arbitrarily large at each bad amplitude.
An edge or kernel test surviving this diagonal choice would give
an actual kernel element at the center. -/
theorem exclude_tests (hk : 2 ≤ k) (hQ : Regular Q)
    (hinj : ∀ v : Fn k, Edge v → ¬ ∀ p ∈ shell k, linear Q 0 0 v p = 0)
    (M : ℕ → ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ¬ ∃ b : ℝ, |b| ≤ a ∧
      ∃ u v : Fn k, Projected Q a b n u ∧ Test Q a b n u v ∧ Energy M u ∧ Energy M v := by
  by_contra h
  obtain ⟨a,ha,hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp h)
  have sel (i : ℕ) : ∃ n ≥ i, ∃ b : ℝ, |b| ≤ a i ∧ ∃ u v : Fn k,
      Projected Q (a i) b n u ∧ Test Q (a i) b n u v ∧ Energy M u ∧ Energy M v := by
    obtain ⟨n,hn,hex⟩ := frequently_atTop.mp (not_eventually.mp (hbad i)) i
    exact ⟨n, hn, not_not.mp hex⟩
  choose n hn b hb u v hu hv hEu hEv using sel
  obtain ⟨w,hw,hker⟩ := (Submission.Clifford.roundCompactness k hk Q hQ).2 M a b n u v
    ha (tendsto_atTop_mono hn tendsto_id) (fun i => ⟨hb i,hu i,hv i,hEu i,hEv i⟩)
  exact hinj w hw hker

/-- Solve for every small amplitude and every forcing increment a*b
with |b| ≤ a, assuming only an exclusion in the exact linearization. -/
theorem solve_round (hk : 2 ≤ k) (hQ : Regular Q)
    (hinj : ∀ v : Fn k, Edge v → ¬ ∀ p ∈ shell k, linear Q 0 0 v p = 0) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ b : ℝ, |b| ≤ a →
      ∃ u : Fn k, UnitBall u ∧ ∀ p ∈ shell k, applyOp Q (a*b) (a • u) p = 0 := by
  obtain ⟨M,hM⟩ := Submission.Clifford.roundEnergy k hk Q hQ
  filter_upwards [self_mem_nhdsWithin, hM, exclude_tests hk hQ hinj M,
    Submission.Clifford.roundProjection k hk Q hQ,
    (Submission.Clifford.roundCompactness k hk Q hQ).1] with a ha he hno hproj hlim
  intro b hb
  apply hlim b hb M
  filter_upwards [hno] with n hn
  obtain ⟨D,inst,space,fd,F,hzero,hdiff,hread⟩ := hproj n
  have hreg : ∀ c : ℝ, |c| ≤ a → ∀ x : D, ‖x‖ ≤ 1 → F (c,x) = 0 → ¬ Obstruction F c x := by
    intro c hc x hx hf ho
    obtain ⟨u,hu,hv⟩ := hread c hc x hx hf
    obtain ⟨v,ht⟩ := hv ho
    obtain ⟨hEu,hEv⟩ := he c hc n u hu
    exact hn ⟨c,hc,u,v,hu,ht,hEu,hEv v ht⟩
  obtain ⟨x,hx,hf⟩ := finite_continuation (show 0 < a from ha).le hdiff hzero hreg b hb
  obtain ⟨u,hu,_⟩ := hread b hb x hx hf
  exact ⟨u,hu,(he b hb n u hu).1⟩

end Submission.Obl.Clifford__localGraphStep
