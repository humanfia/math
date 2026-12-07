import Mathlib.Analysis.SpecialFunctions.Log.Summable

set_option warningAsError false

noncomputable section

open Filter
open scoped BigOperators Topology

namespace InfiniteProductBound

variable {R ι : Type*} [NormedCommRing R] [NormOneClass R] [CompleteSpace R]

theorem norm_tprod_one_add_sub_one_le_exp_tsum
    (f : ι → R) (hf : Summable (fun i ↦ ‖f i‖)) :
    ‖(∏' i, (1 + f i)) - 1‖ ≤ Real.exp (∑' i, ‖f i‖) - 1 := by
  have hm : Multipliable (fun i ↦ 1 + f i) :=
    multipliable_one_add_of_summable hf
  have hp : Tendsto
      (fun s : Finset ι ↦ ∏ i ∈ s, (1 + f i)) atTop
      (nhds (∏' i, (1 + f i))) := hm.hasProd
  have hlim : Tendsto
      (fun s : Finset ι ↦ ‖(∏ i ∈ s, (1 + f i)) - 1‖) atTop
      (nhds ‖(∏' i, (1 + f i)) - 1‖) :=
    (hp.sub tendsto_const_nhds).norm
  apply le_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro s
  exact (s.norm_prod_one_add_sub_one_le f).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr
      (hf.sum_le_tsum s (fun _ _ ↦ norm_nonneg _))) 1)

end InfiniteProductBound
