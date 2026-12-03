import Submission.Seed.HSPort.HilbertSmith.Padic

namespace Submission.Obl.hs304_padic_finite_labels

open Set Filter Topology

/-- Reduction modulo a power of `p` is locally constant. -/
theorem locallyConstant_toZModPow {p : ℕ} [Fact p.Prime] (k : ℕ) :
    IsLocallyConstant (PadicInt.toZModPow (p := p) k) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro a
  have hn : {b : PadicInt p | b - a ∈
      (Ideal.span {(p : PadicInt p) ^ k} : Ideal (PadicInt p))} ∈ 𝓝 a := by
    have hc : Continuous (fun b : PadicInt p => b - a) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by
      simpa using Submission.Seed.HSPort.HilbertSmith.span_pow_mem_nhds_zero (p := p) k)
  filter_upwards [hn] with b hb
  apply sub_eq_zero.mp
  rw [← map_sub]
  change b - a ∈ RingHom.ker (PadicInt.toZModPow k)
  rwa [PadicInt.ker_toZModPow]

end Submission.Obl.hs304_padic_finite_labels
