import Submission.Obl.k4_conditional_common_affine_field.Geometry
import Submission.Obl.k4_conditional_common_affine_field.ChartMenus
import Submission.Lib.K4ScalarCoreTools.Finalization.PolynomialBinSampling

namespace Submission.Obl.k4_conditional_common_affine_field

open Set
open Submission.Lib.K4ScalarCoreTools.Finalization

/-- A fine-state witness in one fixed velocity bin supplies a predictor from the
finite menu belonging to the corresponding Cartesian fiber. -/
theorem grid_fiber_has_predictor {α : Type*}
    (b v : α → ℝ) (v₀ δ e χb χv ω K ur uc x y : ℝ)
    (f : α × ℝ → Fin 2 → ℝ) (L : ℤ × ℤ → Finset (Fin 3 → ℝ))
    (hδ : 0 < δ) (he : 0 < e) (hχb : 0 < χb) (hχv : 0 < χv)
    (hK : 1 ≤ K) (hδω : δ ≤ ω) (hωe : ω ≤ e)
    (hchartb : 7*K*ω ≤ χb) (hchartv : δ ≤ χv) (hur : |ur| ≤ K)
    {p q : α × ℝ} (htq : q.2 ∈ Icc (0 : ℝ) 1)
    (hpq : fineState b v v₀ δ e f q = fineState b v v₀ δ e f p)
    (hvelocity : |v q.1-(ur+v₀)| ≤ δ)
    (htime : |p.2-(x+y)| ≤ 2*ω)
    (hspace : |base b v v₀ p 1-(ur*x+uc*y)| ≤ 2*K*ω)
    (hcoeff : ∀ q, ∀ a ∈ L q, ∀ i, |a i| ≤ K)
    (hfit : ∃ a ∈ L (⌊b q.1/χb⌋,⌊v q.1/χv⌋),
      |f q 0-a 0-a 1*q.2| ≤ K*e ∧ |f q 1-a 2| ≤ K*e) :
    ∃ a ∈ chartMenu L χb χv ((uc-ur)*y) (ur+v₀),
      |f p 0-a 0-a 1*(x+y)| ≤ 5*K*e ∧ |f p 1-a 2| ≤ 5*K*e := by
  obtain ⟨a, ha, hfit₀, hfit₁⟩ := hfit
  obtain ⟨hbase, hvalue⟩ := equal_fineState_bounds b v v₀ δ e f hδ he hpq
  have htime' : |q.2-(x+y)| ≤ 3*ω := by
    have h := (abs_sub_le q.2 p.2 (x+y)).trans (add_le_add (hbase 0) htime)
    change |q.2-(x+y)| ≤ δ+2*ω at h
    linarith
  have hFG (i) : |f p i-f q i| ≤ e := by
    simpa only [abs_sub_comm] using hvalue i
  have htq' : |q.2| ≤ 1 := by rw [abs_of_nonneg htq.1]; exact htq.2
  obtain ⟨hb, hfirst, hsecond⟩ := witness_chart_and_fit
    (b q.1) (v q.1) v₀ q.2 (base b v v₀ p 1) ur uc x y δ ω e K a (f q) (f p)
    hK hδ.le hδω hωe hur htq' hvelocity (hbase 1) htime' hspace hFG
    (hcoeff _ a ha) hfit₀ hfit₁
  refine ⟨a, mem_chartMenu L hχb hχv (hb.trans hchartb)
    (hvelocity.trans hchartv) ha, hfirst, ?_⟩
  exact hsecond.trans (by nlinarith [mul_nonneg (show 0 ≤ K by linarith) he.le])

end Submission.Obl.k4_conditional_common_affine_field
