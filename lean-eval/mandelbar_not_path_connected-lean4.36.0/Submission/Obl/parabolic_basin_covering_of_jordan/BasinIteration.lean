import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.Basin

open Set Filter Topology Function Metric

namespace Submission.Obl.parabolic_basin_covering_of_jordan

open parabolic_characteristic_component_properties

lemma tendsto_of_residue_subsequences {s : ℕ → ℂ} {z : ℂ} {q : ℕ}
    (hq : 0 < q)
    (ht : ∀ j : Fin q, Tendsto (fun n : ℕ => s (q * n + j.val)) atTop (𝓝 z)) :
    Tendsto s atTop (𝓝 z) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hN : ∀ j : Fin q, ∃ N : ℕ, ∀ n ≥ N, dist (s (q * n + j.val)) z < ε :=
    fun j => Metric.tendsto_atTop.mp (ht j) ε hε
  choose N hN using hN
  let M := Finset.univ.sup N
  refine ⟨q * M, fun n hn => ?_⟩
  let j : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
  have hNM : N j ≤ M := Finset.le_sup (Finset.mem_univ j)
  have hMn : M ≤ n / q := (Nat.le_div_iff_mul_le hq).mpr (by simpa only [Nat.mul_comm] using hn)
  have hh := hN j (n / q) (hNM.trans hMn)
  have he : q * (n / q) + j.val = n := by
    change q * (n / q) + n % q = n
    simpa only [Nat.mul_comm] using Nat.div_add_mod' n q
  simpa only [he] using hh

lemma basin_iterate_eq {F : ℂ → ℂ} {z : ℂ} {q : ℕ}
    (hF : Continuous F) (hfix : F z = z) (hq : 0 < q) :
    basin (F^[q]) z = basin F z := by
  ext w
  constructor
  · intro hw
    apply tendsto_of_residue_subsequences hq
    intro j
    have hh := ((hF.iterate j.val).tendsto z).comp hw
    rw [IsFixedPt.iterate hfix j.val] at hh
    apply hh.congr
    intro n
    change F^[j.val] ((F^[q])^[n] w) = F^[q * n + j.val] w
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.add_comm]
  · intro hw
    change Tendsto (fun n : ℕ => (F^[q])^[n] w) atTop (𝓝 z)
    have hqtop : Tendsto (fun n : ℕ => q * n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hq) tendsto_id
    simpa only [Function.comp_def, Function.iterate_mul] using hw.comp hqtop

end Submission.Obl.parabolic_basin_covering_of_jordan
