import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.FamilyIndex
import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.CappedSelectors
import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.SelectorSlope
import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.FamilySelection

/-! Reduction of the finite selection to critical groups in a single Borel
fiber at a time. Neither class compatibility nor differentiability of a
selector is required in the localization hypothesis. -/

noncomputable section

namespace Submission.Obl.Weinstein__finiteBorelCriticalCrossings

open Set MeasureTheory
open Submission.Lib.FiniteMorseApproximation
open CappedSystem FamilyIndex

variable {Q : Type*} [Fintype Q] (P : Family Q)
  {L C : ℝ} (iso : P.Isolated L C) (D : Collars P L C)

structure Localization (H V : ℝ) (d : ℤ) (N k : ℕ) : Prop where
  reference : ∀ t ∈ P.good, Nonempty ((system P iso D N).Reference (t,0) (H+1) V k)
  sample : ∀ t ∈ P.good, ∀ q c, |c| ≤ H+C+1 →
    Detected ((system P iso D N).filtration (t,P.sample q)) k c →
    ∃ x, P.FreePoint L d t q x ∧ c = P.action L (t,P.sample q) x

theorem selected_of_localization {H τ : ℝ} {J N k : ℕ} {e i : ℤ}
    (hL : 0 < L) (hJ : 0 < J) (hH : 0 ≤ H) (hc : 1 ≤ C)
    (budget : (Fintype.card Q:ℝ)*(2*(H+C+1))/J + (Fintype.card Q:ℝ)*(2*(H+C+1))/L < τ)
    (test : P.IndexTests L (reserve (H+1) C J) H e i)
    (loc : Localization P iso D H (reserve (H+1) C J) (grading e i) N k) :
    P.Selected L H C (grading e i) τ := by
  let S := system P iso D N
  obtain ⟨A⟩ := S.selector_array P.sample P.good hc (by linarith : 0 ≤ H+1)
    (costs P iso D N (by linarith)) test.full_measure J k (fun t ht => (loc.reference t ht).some)
  apply FamilySelection.selected P hL hJ budget iso.height_nonneg A.level
  · exact fun j hj q => (A.mono j hj q).monotoneOn _
  · intro j hj q
    linarith [(A.bound j hj q 0).1]
  · intro j hj q
    linarith [(A.bound j hj q 1).2]
  · exact fun j hj q t _ => A.order j hj q t
  · intro j hj
    have hdiff := ae_all_iff.mpr fun q =>
      SelectorSlope.orbit_ae P iso test q (A.level j q) (A.mono j hj.le q)
    filter_upwards [test.full_measure,hdiff] with r hr hd ht
    let t : unitInterval := ⟨r,ht⟩
    have hg : t ∈ P.good := hr ht
    refine ⟨hg,fun q => ?_⟩
    have hval : |A.level j q r| ≤ H+C+1 := by
      have hb := A.bound j hj.le q r
      rw [abs_le]
      constructor <;> linarith [hb.1,hb.2]
    obtain ⟨x,hx,he⟩ := loc.sample t hg q _ hval (A.detected j hj t hg q)
    refine ⟨x,hx,he.symm,hd q ht hg x ⟨hx.1,hx.2.2.1,?_⟩ hx.2.1 he⟩
    rw [← he]
    dsimp [reserve,ceiling]
    nlinarith [(abs_le.mp hval).2,mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (zero_le_one.trans hc)]
  · exact fun j hj t ht p q => physical P iso D N (A.crosses j hj t ht p q)

end Submission.Obl.Weinstein__finiteBorelCriticalCrossings
