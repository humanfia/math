import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreADefs
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE1a
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE1b
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAC1a
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAC1b

/-!
# Group C2 — comparison of chart Sobolev norms and energies

Group C2 of the §4 toolkit (assembled in `Sys/CoreA.lean`); `d`-dimensional version of o071's
`An/CoreAC2.lean`. The only dimension-dependent constants are those of `hs2` (there are `d ^ r`
words of length `r`), bounded by `(d + 1) ^ m` in `c2_sum_chain` (`c2_dpow_le`).

The main tool is the change of chart `c2_chart_change`: a continuous function `G` on `M`
supported in `(ch i).source ∩ (ch l).source` has the same density-weighted integral in charts `i`
and `l` (two applications of `integral_eq_chart`).  Functions on `Rn d` are read on `M` through a
chart with `c2_lift` (extension by zero outside the source).  The chain-rule bound
`chain_bound` is turned into a bound on sums of `hs2` in `c2_sum_chain`.

* `c2_chart_int_sum_le_energy`: the unweighted chart integral of `∑_{r ≤ j} hs2 r (hat i f)` over
  a compact subset of the target is bounded by the energy (cutoff `ψ`, partition `∑ σ_l² = 1`,
  change of chart to `l`, where the integrand is `≤ wt l · ∑_{r ≤ j} hs2 r (hat l f)`).
* `chart_int_le_energy`, `Nm_cutoff_le_energy` follow from it (the latter with `hs2_mul_le`).
* `energy_le_Nm`: in chart `i` the integrand of the energy is bounded by the chart-`i` reading of
  `G x = σ_i x² · ψ (ch l x) · V (ch l x)` (with `V = ∑_{r ≤ m} hs2 r H`, `ψ = 1` on `ch l '' L`);
  change to chart `l`, where the integrand is `≤ max D 0 · V`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ}
namespace CA

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

/-! ### Generic helpers -/

theorem c2_continuous_of_local {X : Type*} [TopologicalSpace X] {W S : Set X} (hW : IsOpen W)
    (hS : IsClosed S) (hSW : S ⊆ W) {g : X → ℝ} (hg : ContinuousOn g W)
    (h0 : ∀ x ∉ S, g x = 0) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ W
  · exact hg.continuousAt (hW.mem_nhds hx)
  · have hxS : x ∉ S := fun h => hx (hSW h)
    have hev : (fun _ => (0:ℝ)) =ᶠ[𝓝 x] g := by
      filter_upwards [hS.isOpen_compl.mem_nhds hxS] with y hy using (h0 y hy).symm
    exact continuousAt_const.congr hev

theorem c2_integrable_of_local {W K : Set (Rn d)} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {g : Rn d → ℝ} (hg : ContinuousOn g W) (h0 : ∀ z ∉ K, g z = 0) : Integrable g :=
  (c2_continuous_of_local hW hK.isClosed hKW hg h0).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK h0)

theorem c2_integrable_indicator {U K : Set (Rn d)} (hK : IsCompact K) (hKU : K ⊆ U)
    {g : Rn d → ℝ} (hg : ContinuousOn g U) : Integrable (K.indicator g) :=
  (integrable_indicator_iff hK.measurableSet).2 ((hg.mono hKU).integrableOn_compact hK)

theorem c2_tsupport_subset {X : Type*} [TopologicalSpace X] {g : X → ℝ} {S : Set X}
    (hS : IsClosed S) (h0 : ∀ x ∉ S, g x = 0) : tsupport g ⊆ S :=
  closure_minimal (fun x hx => by_contra fun h => hx (h0 x h)) hS

theorem c2_hs2_eq_zero (r : ℕ) {g : Rn d → ℝ} {z : Rn d} (h : g =ᶠ[𝓝 z] 0) : hs2 r g z = 0 := by
  rw [hs2_congr r h]
  simp [hs2]

/-! ### Extension by zero and lifts to `M` -/

omit [CompactSpace M] [T2Space M] in
theorem c2_ext0_of_mem (i : A.ι) (g : Rn d → ℝ) {z : Rn d} (hz : z ∈ (A.ch i).target) :
    A.ext0 i g z = g z := Set.indicator_of_mem hz g

omit [CompactSpace M] [T2Space M] in
theorem c2_ext0_of_not_mem (i : A.ι) (g : Rn d → ℝ) {z : Rn d} (hz : z ∉ (A.ch i).target) :
    A.ext0 i g z = 0 := Set.indicator_of_notMem hz g

omit [CompactSpace M] [T2Space M] in
theorem c2_ext0_continuousOn (i : A.ι) {g : Rn d → ℝ} (hg : ContinuousOn g (A.ch i).target) :
    ContinuousOn (A.ext0 i g) (A.ch i).target :=
  hg.congr (fun _ hz => c2_ext0_of_mem A i g hz)

omit [CompactSpace M] [T2Space M] in
theorem c2_ext0_zero (i : A.ι) {g : Rn d → ℝ} {K : Set (Rn d)}
    (h0 : ∀ z ∈ (A.ch i).target, z ∉ K → g z = 0) : ∀ z ∉ K, A.ext0 i g z = 0 := by
  intro z hz
  by_cases ht : z ∈ (A.ch i).target
  · rw [c2_ext0_of_mem A i g ht, h0 z ht hz]
  · exact c2_ext0_of_not_mem A i g ht

omit [CompactSpace M] [T2Space M] in
theorem c2_integrable_ext0 (i : A.ι) {g : Rn d → ℝ} (hg : ContinuousOn g (A.ch i).target)
    {K : Set (Rn d)} (hK : IsCompact K) (hKt : K ⊆ (A.ch i).target)
    (h0 : ∀ z ∈ (A.ch i).target, z ∉ K → g z = 0) : Integrable (A.ext0 i g) :=
  c2_integrable_of_local (A.ch i).open_target hK hKt (c2_ext0_continuousOn A i hg)
    (c2_ext0_zero A i h0)

omit [CompactSpace M] [T2Space M] in
theorem c2_ext0_nonneg (i : A.ι) {g : Rn d → ℝ} (hg : ∀ z ∈ (A.ch i).target, 0 ≤ g z) (z : Rn d) :
    0 ≤ A.ext0 i g z := by
  by_cases ht : z ∈ (A.ch i).target
  · rw [c2_ext0_of_mem A i g ht]; exact hg z ht
  · rw [c2_ext0_of_not_mem A i g ht]

omit [CompactSpace M] [T2Space M] in
open Classical in
/-- A function on `Rn d` read on `M` through chart `l`, extended by zero outside the source. -/
noncomputable def c2_lift (l : A.ι) (u : Rn d → ℝ) (x : M) : ℝ :=
  if x ∈ (A.ch l).source then u (A.ch l x) else 0

omit [CompactSpace M] [T2Space M] in
theorem c2_lift_of_mem {l : A.ι} (u : Rn d → ℝ) {x : M} (hx : x ∈ (A.ch l).source) :
    c2_lift A l u x = u (A.ch l x) := by simp [c2_lift, hx]

omit [CompactSpace M] [T2Space M] in
theorem c2_lift_symm {l : A.ι} (u : Rn d → ℝ) {y : Rn d} (hy : y ∈ (A.ch l).target) :
    c2_lift A l u ((A.ch l).symm y) = u y := by
  rw [c2_lift_of_mem A u ((A.ch l).map_target hy), (A.ch l).right_inv hy]

omit [CompactSpace M] [T2Space M] in
theorem c2_lift_nonneg {l : A.ι} {u : Rn d → ℝ} (hu : ∀ y, 0 ≤ u y) (x : M) :
    0 ≤ c2_lift A l u x := by
  unfold c2_lift; split_ifs
  · exact hu _
  · exact le_rfl

omit [CompactSpace M] [T2Space M] in
theorem c2_lift_le_one {l : A.ι} {u : Rn d → ℝ} (hu : ∀ y, u y ≤ 1) (x : M) :
    c2_lift A l u x ≤ 1 := by
  unfold c2_lift; split_ifs
  · exact hu _
  · exact zero_le_one

omit [CompactSpace M] [T2Space M] in
theorem c2_lift_continuousOn {l : A.ι} {u : Rn d → ℝ} (hu : ContinuousOn u (A.ch l).target) :
    ContinuousOn (c2_lift A l u) (A.ch l).source := by
  have : ContinuousOn (u ∘ A.ch l) (A.ch l).source :=
    hu.comp (A.ch l).continuousOn (fun x hx => (A.ch l).map_source hx)
  exact this.congr (fun x hx => c2_lift_of_mem A u hx)

omit [CompactSpace M] [T2Space M] in
theorem c2_lift_eq_zero {l : A.ι} {u : Rn d → ℝ} {x : M}
    (hx : x ∉ (A.ch l).symm '' tsupport u) : c2_lift A l u x = 0 := by
  unfold c2_lift
  split_ifs with h
  · by_contra hne
    exact hx ⟨A.ch l x, subset_tsupport u hne, (A.ch l).left_inv h⟩
  · rfl

omit [CompactSpace M] [T2Space M] in
theorem c2_isCompact_symm_image (l : A.ι) {K : Set (Rn d)} (hK : IsCompact K)
    (hKt : K ⊆ (A.ch l).target) : IsCompact ((A.ch l).symm '' K) :=
  hK.image_of_continuousOn ((A.ch l).continuousOn_symm.mono hKt)

omit [CompactSpace M] [T2Space M] in
theorem c2_symm_image_subset (l : A.ι) {K : Set (Rn d)} (hKt : K ⊆ (A.ch l).target) :
    (A.ch l).symm '' K ⊆ (A.ch l).source := by
  rintro _ ⟨y, hy, rfl⟩
  exact (A.ch l).map_target (hKt hy)

omit [CompactSpace M] in
theorem c2_lift_continuous {l : A.ι} {ψ : Rn d → ℝ} (hψ : Continuous ψ)
    (hK : IsCompact (tsupport ψ)) (hKt : tsupport ψ ⊆ (A.ch l).target) :
    Continuous (c2_lift A l ψ) :=
  c2_continuous_of_local (A.ch l).open_source (c2_isCompact_symm_image A l hK hKt).isClosed
    (c2_symm_image_subset A l hKt) (c2_lift_continuousOn A hψ.continuousOn)
    (fun _ hx => c2_lift_eq_zero A hx)

omit [CompactSpace M] [T2Space M] in
theorem c2_continuous_mul_lift {l : A.ι} {φ : M → ℝ} (hφ : Continuous φ) {S : Set M}
    (hS : IsClosed S) (hSs : S ⊆ (A.ch l).source) (hφ0 : ∀ x ∉ S, φ x = 0)
    {u : Rn d → ℝ} (hu : ContinuousOn u (A.ch l).target) :
    Continuous (fun x => φ x * c2_lift A l u x) :=
  c2_continuous_of_local (A.ch l).open_source hS hSs
    (hφ.continuousOn.mul (c2_lift_continuousOn A hu)) (fun x hx => by simp [hφ0 x hx])

/-! ### Change of chart and the chain-rule bound -/

/-- Change of chart for a continuous function supported in the intersection of two sources. -/
theorem c2_chart_change (i l : A.ι) (G : M → ℝ) (hG : Continuous G)
    (hGi : tsupport G ⊆ (A.ch i).source) (hGl : tsupport G ⊆ (A.ch l).source) :
    ∫ z, A.ext0 i (fun z => G ((A.ch i).symm z) * A.dens i z) z =
      ∫ y, A.ext0 l (fun y => G ((A.ch l).symm y) * A.dens l y) y := by
  rw [← integral_eq_chart A i G hG hGi, ← integral_eq_chart A l G hG hGl]

omit [CompactSpace M] [T2Space M] in
/-- `d ^ r ≤ (d + 1) ^ m` for `r ≤ m` (the dimension constants of `hs2`). -/
theorem c2_dpow_le {r m : ℕ} (h : r ≤ m) : (d : ℝ) ^ r ≤ ((d : ℝ) + 1) ^ m :=
  (pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) r).trans
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) h)

/-- `chain_bound`, summed: the `hs2` of orders `≤ m` in chart `i` are controlled by those in
chart `l`, uniformly on a compact subset of the overlap. -/
theorem c2_sum_chain (i l : A.ι) {L : Set M} (hL : IsCompact L)
    (hLs : L ⊆ (A.ch i).source ∩ (A.ch l).source) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : M → ℝ, ContDiffOn ℝ ∞ (A.hat l g) (A.ch l).target → ∀ x ∈ L,
      ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat i g) (A.ch i x) ≤
        C * ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat l g) (A.ch l x) := by
  choose C hC0 hC using fun r => chain_bound A i l hL hLs r
  set Cs := ∑ r ∈ Finset.range (m + 1), C r with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg (fun r _ => hC0 r)
  set D : ℝ := ((d : ℝ) + 1) ^ m with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨(m + 1) * (D * (Cs ^ 2 * ((m + 1) * D))), by positivity, ?_⟩
  intro g hg x hx
  set N := ∑ r ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ r (A.hat l g) (A.ch l x)‖ with hN
  set S := ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat l g) (A.ch l x) with hS
  have hN0 : 0 ≤ N := Finset.sum_nonneg (fun r _ => norm_nonneg _)
  have hN2 : N ^ 2 ≤ (m + 1) * (D * S) := by
    calc N ^ 2 ≤ ((Finset.range (m + 1)).card : ℝ) *
          ∑ r ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ r (A.hat l g) (A.ch l x)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (m + 1) * ∑ r ∈ Finset.range (m + 1), D * hs2 r (A.hat l g) (A.ch l x) := by
          rw [Finset.card_range]; push_cast
          gcongr with r hr
          calc ‖iteratedFDeriv ℝ r (A.hat l g) (A.ch l x)‖ ^ 2
              ≤ (d : ℝ) ^ r * hs2 r (A.hat l g) (A.ch l x) := norm_sq_le_hs2 r _ _
            _ ≤ D * hs2 r (A.hat l g) (A.ch l x) :=
              mul_le_mul_of_nonneg_right
                (c2_dpow_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) (hs2_nonneg _ _ _)
      _ = (m + 1) * (D * S) := by congr 1; rw [hS, Finset.mul_sum]
  have key : ∀ r ∈ Finset.range (m + 1), hs2 r (A.hat i g) (A.ch i x) ≤
      D * (Cs ^ 2 * ((m + 1) * (D * S))) := by
    intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 : ‖iteratedFDeriv ℝ r (A.hat i g) (A.ch i x)‖ ≤ Cs * N := by
      calc ‖iteratedFDeriv ℝ r (A.hat i g) (A.ch i x)‖
          ≤ C r * ∑ r' ∈ Finset.range (r + 1),
              ‖iteratedFDeriv ℝ r' (A.hat l g) (A.ch l x)‖ := hC r g hg x hx
        _ ≤ Cs * N := by
          gcongr
          · exact Finset.single_le_sum (fun r _ => hC0 r) hr
          · exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_subset_range.mpr (by omega)) (fun _ _ _ => norm_nonneg _)
    calc hs2 r (A.hat i g) (A.ch i x)
        ≤ (d : ℝ) ^ r * ‖iteratedFDeriv ℝ r (A.hat i g) (A.ch i x)‖ ^ 2 := hs2_le_norm_sq r _ _
      _ ≤ D * (Cs * N) ^ 2 := by
          gcongr
          exact c2_dpow_le hrm
      _ = D * (Cs ^ 2 * N ^ 2) := by ring
      _ ≤ D * (Cs ^ 2 * ((m + 1) * (D * S))) := by gcongr
  calc ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat i g) (A.ch i x)
      ≤ ∑ r ∈ Finset.range (m + 1), D * (Cs ^ 2 * ((m + 1) * (D * S))) :=
        Finset.sum_le_sum key
    _ = (m + 1) * (D * (Cs ^ 2 * ((m + 1) * D))) * S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Unweighted chart integrals of `∑_{r ≤ j} hs2 r (hat i f)` over a compact subset of the
target are controlled by the energy. -/
theorem c2_chart_int_sum_le_energy (i : A.ι) {K : Set (Rn d)} (hK : IsCompact K)
    (hKt : K ⊆ (A.ch i).target) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ, A.Smooth f →
      ∫ z, K.indicator (fun z => ∑ r ∈ Finset.range (j + 1), hs2 r (A.hat i f) z) z ≤
        C * A.energy j f := by
  obtain ⟨ψ, hψ, hψt, hψ01, V, -, hKV, hψ1⟩ := exists_cutoff (A.ch i).open_target hK hKt
  have hK' : IsCompact (tsupport ψ) := hψ.2
  obtain ⟨c, D, hc, hcD⟩ := dens_bounds A i hK' hψt
  have hKic : IsCompact ((A.ch i).symm '' tsupport ψ) := c2_isCompact_symm_image A i hK' hψt
  have hKis : (A.ch i).symm '' tsupport ψ ⊆ (A.ch i).source := c2_symm_image_subset A i hψt
  have hLc : ∀ l, IsCompact ((A.ch i).symm '' tsupport ψ ∩ tsupport (A.σ l)) :=
    fun l => hKic.inter_right (isClosed_tsupport _)
  have hLs : ∀ l, (A.ch i).symm '' tsupport ψ ∩ tsupport (A.σ l) ⊆
      (A.ch i).source ∩ (A.ch l).source :=
    fun l x hx => ⟨hKis hx.1, A.σ_supp l hx.2⟩
  choose C hC0 hC using fun l => c2_sum_chain A i l (hLc l) (hLs l) j
  refine ⟨∑ l, C l / c, Finset.sum_nonneg (fun l _ => div_nonneg (hC0 l) hc.le), ?_⟩
  intro f hf
  let S : A.ι → Rn d → ℝ := fun l z => ∑ r ∈ Finset.range (j + 1), hs2 r (A.hat l f) z
  have hS0 : ∀ l y, 0 ≤ S l y := fun l y => Finset.sum_nonneg (fun r _ => hs2_nonneg _ _ _)
  have hSc : ∀ l, ContinuousOn (S l) (A.ch l).target := fun l =>
    continuousOn_finsetSum _ (fun r _ => continuousOn_hs2 r (A.ch l).open_target (hf l))
  let G : A.ι → M → ℝ := fun l x => A.σ l x ^ 2 * c2_lift A i ψ x * c2_lift A l (S l) x
  have hG0 : ∀ l x, 0 ≤ G l x := fun l x =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (c2_lift_nonneg A (l := i) (fun y => (hψ01 y).1) x))
      (c2_lift_nonneg A (hS0 l) x)
  have hGc : ∀ l, Continuous (G l) := by
    intro l
    have h1 : Continuous (fun x => A.σ l x * c2_lift A l (S l) x) :=
      c2_continuous_mul_lift A (σ_continuous A l) (isClosed_tsupport _) (A.σ_supp l)
        (fun x hx => image_eq_zero_of_notMem_tsupport hx) (hSc l)
    have h2 : Continuous (fun x => A.σ l x * c2_lift A i ψ x) :=
      (σ_continuous A l).mul (c2_lift_continuous A hψ.continuous hK' hψt)
    exact (h1.mul h2).congr (fun x => by simp only [G, Pi.mul_apply]; ring)
  have hGs : ∀ l, tsupport (G l) ⊆ (A.ch i).symm '' tsupport ψ ∩ tsupport (A.σ l) := by
    intro l
    apply c2_tsupport_subset (hKic.isClosed.inter (isClosed_tsupport _))
    intro x hx
    simp only [G]
    rcases not_and_or.mp hx with h | h
    · rw [c2_lift_eq_zero A h]; ring
    · rw [image_eq_zero_of_notMem_tsupport h]; ring
  have hGsi : ∀ l, tsupport (G l) ⊆ (A.ch i).source :=
    fun l => (hGs l).trans (fun x hx => (hLs l hx).1)
  have hGsl : ∀ l, tsupport (G l) ⊆ (A.ch l).source :=
    fun l => (hGs l).trans (fun x hx => (hLs l hx).2)
  have hint_i : ∀ l, Integrable (A.ext0 i (fun z => G l ((A.ch i).symm z) * A.dens i z)) := by
    intro l
    refine c2_integrable_ext0 A i ?_ hK' hψt ?_
    · exact ((hGc l).comp_continuousOn (A.ch i).continuousOn_symm).mul
        (dens_smooth A i).continuousOn
    · intro z hz hzψ
      simp only [G]
      rw [c2_lift_symm A ψ hz, image_eq_zero_of_notMem_tsupport hzψ]; ring
  have hpt : ∀ z ∈ K, ∑ r ∈ Finset.range (j + 1), hs2 r (A.hat i f) z ≤
      ∑ l, C l / c * A.ext0 i (fun z => G l ((A.ch i).symm z) * A.dens i z) z := by
    intro z hzK
    have hzt : z ∈ (A.ch i).target := hKt hzK
    have hψz : ψ z = 1 := hψ1 z (hKV hzK)
    have hzψ : z ∈ tsupport ψ :=
      subset_tsupport ψ (by rw [Function.mem_support, hψz]; exact one_ne_zero)
    have hcz : c ≤ A.dens i z := (hcD z hzψ).1
    have hxz : A.ch i ((A.ch i).symm z) = z := (A.ch i).right_inv hzt
    calc ∑ r ∈ Finset.range (j + 1), hs2 r (A.hat i f) z
        = ∑ l, A.σ l ((A.ch i).symm z) ^ 2 * S i z := by
          rw [← Finset.sum_mul, A.σ_sum, one_mul]
      _ ≤ ∑ l, C l / c * A.ext0 i (fun z => G l ((A.ch i).symm z) * A.dens i z) z := by
        apply Finset.sum_le_sum
        intro l _
        rw [c2_ext0_of_mem A i _ hzt]
        by_cases hσ : A.σ l ((A.ch i).symm z) = 0
        · rw [hσ]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
          exact mul_nonneg (div_nonneg (hC0 l) hc.le) (mul_nonneg (hG0 l _) (dens_nonneg A i z))
        · have hxL : (A.ch i).symm z ∈ (A.ch i).symm '' tsupport ψ ∩ tsupport (A.σ l) :=
            ⟨⟨z, hzψ, rfl⟩, subset_tsupport _ hσ⟩
          have hxl : (A.ch i).symm z ∈ (A.ch l).source := (hLs l hxL).2
          have hb := hC l f (hf l) _ hxL
          rw [hxz] at hb
          have hGx : G l ((A.ch i).symm z) =
              A.σ l ((A.ch i).symm z) ^ 2 * S l (A.ch l ((A.ch i).symm z)) := by
            simp only [G]
            rw [c2_lift_symm A ψ hzt, hψz, c2_lift_of_mem A _ hxl]; ring
          rw [hGx]
          have hS1 : 0 ≤ S l (A.ch l ((A.ch i).symm z)) := hS0 l _
          have hσ2 : 0 ≤ A.σ l ((A.ch i).symm z) ^ 2 := sq_nonneg _
          calc A.σ l ((A.ch i).symm z) ^ 2 * S i z
              ≤ A.σ l ((A.ch i).symm z) ^ 2 * (C l * S l (A.ch l ((A.ch i).symm z))) :=
                mul_le_mul_of_nonneg_left hb hσ2
            _ = C l / c * (A.σ l ((A.ch i).symm z) ^ 2 * S l (A.ch l ((A.ch i).symm z)) * c) := by
                field_simp
            _ ≤ C l / c * (A.σ l ((A.ch i).symm z) ^ 2 * S l (A.ch l ((A.ch i).symm z)) *
                  A.dens i z) := by
                have := div_nonneg (hC0 l) hc.le
                gcongr
  have hRint : Integrable (fun z => ∑ l, C l / c *
      A.ext0 i (fun z => G l ((A.ch i).symm z) * A.dens i z) z) :=
    MeasureTheory.integrable_finsetSum _ (fun l _ => (hint_i l).const_mul _)
  have step1 : ∫ z, K.indicator (fun z => ∑ r ∈ Finset.range (j + 1), hs2 r (A.hat i f) z) z ≤
      ∫ z, ∑ l, C l / c * A.ext0 i (fun z => G l ((A.ch i).symm z) * A.dens i z) z := by
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall (fun z => Set.indicator_nonneg (fun z _ => hS0 i z) z)
    · exact hRint
    · refine Eventually.of_forall (fun z => ?_)
      by_cases hz : z ∈ K
      · rw [Set.indicator_of_mem hz]; exact hpt z hz
      · rw [Set.indicator_of_notMem hz]
        exact Finset.sum_nonneg (fun l _ => mul_nonneg (div_nonneg (hC0 l) hc.le)
          (c2_ext0_nonneg A i (fun z _ => mul_nonneg (hG0 l _) (dens_nonneg A i z)) z))
  have step2 : ∫ z, ∑ l, C l / c * A.ext0 i (fun z => G l ((A.ch i).symm z) * A.dens i z) z =
      ∑ l, C l / c * ∫ y, A.ext0 l (fun y => G l ((A.ch l).symm y) * A.dens l y) y := by
    rw [MeasureTheory.integral_finsetSum _ (fun l _ => (hint_i l).const_mul _)]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [integral_const_mul, c2_chart_change A i l (G l) (hGc l) (hGsi l) (hGsl l)]
  have step3 : ∀ l, ∫ y, A.ext0 l (fun y => G l ((A.ch l).symm y) * A.dens l y) y ≤
      ∫ y, A.wt l y * S l y := by
    intro l
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall
        (c2_ext0_nonneg A l (fun y _ => mul_nonneg (hG0 l _) (dens_nonneg A l y)))
    · refine c2_integrable_of_local (A.ch l).open_target
        (isCompact_image_chart A l (isCompact_tsupport_σ A l) (A.σ_supp l))
        (image_chart_subset_target A l (A.σ_supp l)) ?_ ?_
      · exact (wt_SC A l).continuous.continuousOn.mul (hSc l)
      · intro y hy; rw [wt_eq_zero A l hy, zero_mul]
    · refine Eventually.of_forall (fun y => ?_)
      by_cases hy : y ∈ (A.ch l).target
      · rw [c2_ext0_of_mem A l _ hy]
        have hwt : A.wt l y = A.σ l ((A.ch l).symm y) ^ 2 * A.dens l y :=
          c2_ext0_of_mem A l _ hy
        show G l ((A.ch l).symm y) * A.dens l y ≤ A.wt l y * S l y
        rw [hwt]
        simp only [G]
        rw [c2_lift_symm A (S l) hy]
        have h1 := c2_lift_le_one A (l := i) (fun y => (hψ01 y).2) ((A.ch l).symm y)
        have h0 := c2_lift_nonneg A (l := i) (fun y => (hψ01 y).1) ((A.ch l).symm y)
        have := mul_nonneg (mul_nonneg (sq_nonneg (A.σ l ((A.ch l).symm y))) (hS0 l y))
          (dens_nonneg A l y)
        nlinarith
      · rw [c2_ext0_of_not_mem A l _ hy]
        exact mul_nonneg (wt_nonneg A l y) (hS0 l y)
  have step4 : ∀ l, ∫ y, A.wt l y * S l y ≤ A.energy j f := by
    intro l
    unfold Atlas.energy
    exact Finset.single_le_sum (f := fun l => ∫ y, A.wt l y *
        ∑ r ∈ Finset.range (j + 1), hs2 r (A.hat l f) y)
      (fun l _ => MeasureTheory.integral_nonneg (fun y => mul_nonneg (wt_nonneg A l y) (hS0 l y)))
      (Finset.mem_univ l)
  calc _ ≤ _ := step1
    _ = _ := step2
    _ ≤ ∑ l, C l / c * A.energy j f := by
      apply Finset.sum_le_sum; intro l _
      exact mul_le_mul_of_nonneg_left ((step3 l).trans (step4 l)) (div_nonneg (hC0 l) hc.le)
    _ = (∑ l, C l / c) * A.energy j f := by rw [Finset.sum_mul]

/-! ### The three statements of the spec -/

/-- Unweighted chart `L²` norms of derivatives on any compact subset of a chart target are
controlled by the energy. -/
theorem chart_int_le_energy (i : A.ι) {K : Set (Rn d)} (hK : IsCompact K)
    (hKt : K ⊆ (A.ch i).target) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ, A.Smooth f →
      ∫ z, Set.indicator K (fun z => hs2 j (A.hat i f) z) z ≤ C * A.energy j f := by
  obtain ⟨C, hC0, hC⟩ := c2_chart_int_sum_le_energy A i hK hKt j
  refine ⟨C, hC0, fun f hf => le_trans ?_ (hC f hf)⟩
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall (fun z => Set.indicator_nonneg (fun z _ => hs2_nonneg _ _ _) z)
  · exact c2_integrable_indicator hK hKt (continuousOn_finsetSum _
      (fun r _ => continuousOn_hs2 r (A.ch i).open_target (hf i)))
  · refine Eventually.of_forall (fun z => ?_)
    apply Set.indicator_le_indicator
    exact Finset.single_le_sum (f := fun r => hs2 r (A.hat i f) z)
      (fun r _ => hs2_nonneg _ _ _) (Finset.self_mem_range_succ j)

/-- The Euclidean Sobolev norm of a cut-off chart representation is controlled by the energy. -/
theorem Nm_cutoff_le_energy (i : A.ι) {χ : Rn d → ℝ} (hχ : SC χ)
    (hχt : tsupport χ ⊆ (A.ch i).target) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ, A.Smooth f →
      Nm m (A.ext0 i (fun z => χ z * A.hat i f z)) ≤ C * A.energy m f := by
  obtain ⟨C1, hC10, hC1⟩ := c2_chart_int_sum_le_energy A i hχ.2 hχt m
  choose Cm hCm0 hCm using fun r => hs2_mul_le r
  choose B hB using fun r => SC.deriv_bounded hχ r
  set Bχ := ∑ r ∈ Finset.range (m + 1), B r ^ 2 with hBχ
  set Cs := ∑ r ∈ Finset.range (m + 1), Cm r with hCs
  have hBχ0 : 0 ≤ Bχ := Finset.sum_nonneg (fun r _ => sq_nonneg _)
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg (fun r _ => hCm0 r)
  refine ⟨Cs * Bχ * C1, by positivity, ?_⟩
  intro f hf
  set F := A.ext0 i (fun z => χ z * A.hat i f z) with hF
  have hFSC : SC F := SC_ext0_cutoff A i hχ hχt (hat_contDiffOn A hf i)
  have hpt : ∀ z, ∑ r ∈ Finset.range (m + 1), hs2 r F z ≤
      Cs * Bχ * (tsupport χ).indicator
        (fun z => ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat i f) z) z := by
    intro z
    by_cases hz : z ∈ tsupport χ
    · have hzt : z ∈ (A.ch i).target := hχt hz
      rw [Set.indicator_of_mem hz]
      have hr : ∀ r ∈ Finset.range (m + 1), hs2 r F z ≤
          Cm r * Bχ * ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat i f) z := by
        intro r hr
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [hF, hs2_congr r (ext0_eventuallyEq A i _ hzt)]
        calc hs2 r (fun y => χ y * A.hat i f y) z
            ≤ Cm r * (∑ r' ∈ Finset.range (r + 1), ‖iteratedFDeriv ℝ r' χ z‖ ^ 2) *
                ∑ r' ∈ Finset.range (r + 1), hs2 r' (A.hat i f) z :=
              hCm r (A.ch i).open_target hχ.1.contDiffOn (hat_contDiffOn A hf i) z hzt
          _ ≤ Cm r * Bχ * ∑ r' ∈ Finset.range (m + 1), hs2 r' (A.hat i f) z := by
              have hsub : Finset.range (r + 1) ⊆ Finset.range (m + 1) :=
                Finset.range_subset_range.mpr (by omega)
              have hχb : ∑ r' ∈ Finset.range (r + 1), ‖iteratedFDeriv ℝ r' χ z‖ ^ 2 ≤ Bχ :=
                calc ∑ r' ∈ Finset.range (r + 1), ‖iteratedFDeriv ℝ r' χ z‖ ^ 2
                    ≤ ∑ r' ∈ Finset.range (r + 1), B r' ^ 2 :=
                      Finset.sum_le_sum
                        (fun r' _ => pow_le_pow_left₀ (norm_nonneg _) (hB r' z) 2)
                  _ ≤ Bχ := Finset.sum_le_sum_of_subset_of_nonneg hsub
                      (fun _ _ _ => sq_nonneg _)
              have hsb : ∑ r' ∈ Finset.range (r + 1), hs2 r' (A.hat i f) z ≤
                  ∑ r' ∈ Finset.range (m + 1), hs2 r' (A.hat i f) z :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hs2_nonneg _ _ _)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hχb (hCm0 r)) hsb
                (Finset.sum_nonneg (fun _ _ => hs2_nonneg _ _ _)) (mul_nonneg (hCm0 r) hBχ0)
      calc ∑ r ∈ Finset.range (m + 1), hs2 r F z
          ≤ ∑ r ∈ Finset.range (m + 1),
              Cm r * Bχ * ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat i f) z :=
            Finset.sum_le_sum hr
        _ = Cs * Bχ * ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat i f) z := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
    · rw [Set.indicator_of_notMem hz, mul_zero]
      have hev : F =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
        simp [hF, Atlas.ext0, image_eq_zero_of_notMem_tsupport hy]
      exact le_of_eq (Finset.sum_eq_zero (fun r _ => c2_hs2_eq_zero r hev))
  have hInd : Integrable ((tsupport χ).indicator
      (fun z => ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat i f) z)) :=
    c2_integrable_indicator hχ.2 hχt (continuousOn_finsetSum _
      (fun r _ => continuousOn_hs2 r (A.ch i).open_target (hf i)))
  calc Nm m F = ∫ z, ∑ r ∈ Finset.range (m + 1), hs2 r F z := by
        rw [Nm, MeasureTheory.integral_finsetSum _ (fun r _ => SC.hs2_integrable hFSC r)]
    _ ≤ ∫ z, Cs * Bχ * (tsupport χ).indicator
          (fun z => ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat i f) z) z := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall
            (fun z => Finset.sum_nonneg (fun r _ => hs2_nonneg _ _ _))
        · exact hInd.const_mul _
        · exact Eventually.of_forall hpt
    _ = Cs * Bχ * ∫ z, (tsupport χ).indicator
          (fun z => ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat i f) z) z :=
        integral_const_mul _ _
    _ ≤ Cs * Bχ * (C1 * A.energy m f) :=
        mul_le_mul_of_nonneg_left (hC1 f hf) (by positivity)
    _ = Cs * Bχ * C1 * A.energy m f := by ring

/-- The energy of a function supported in a compact subset of a chart is controlled by the
Euclidean Sobolev norm of its (extended) chart representation. -/
theorem energy_le_Nm (l : A.ι) {L : Set M} (hL : IsCompact L) (hLs : L ⊆ (A.ch l).source)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : M → ℝ, (∀ x ∉ L, g x = 0) → ContDiff ℝ ∞ (A.ext0 l (A.hat l g)) →
      A.energy m g ≤ C * Nm m (A.ext0 l (A.hat l g)) := by
  have hKL : IsCompact ((A.ch l) '' L) := isCompact_image_chart A l hL hLs
  have hKLt : (A.ch l) '' L ⊆ (A.ch l).target := image_chart_subset_target A l hLs
  obtain ⟨ψ, hψ, hψt, hψ01, W, -, hKW, hψ1⟩ := exists_cutoff (A.ch l).open_target hKL hKLt
  have hK' : IsCompact (tsupport ψ) := hψ.2
  obtain ⟨c, D, hc, hcD⟩ := dens_bounds A l hK' hψt
  have hKlc : IsCompact ((A.ch l).symm '' tsupport ψ) := c2_isCompact_symm_image A l hK' hψt
  have hKls : (A.ch l).symm '' tsupport ψ ⊆ (A.ch l).source := c2_symm_image_subset A l hψt
  have hLc : ∀ i, IsCompact (L ∩ tsupport (A.σ i)) :=
    fun i => hL.inter_right (isClosed_tsupport _)
  have hLis : ∀ i, L ∩ tsupport (A.σ i) ⊆ (A.ch i).source ∩ (A.ch l).source :=
    fun i x hx => ⟨A.σ_supp i hx.2, hLs hx.1⟩
  choose C hC0 hC using fun i => c2_sum_chain A i l (hLc i) (hLis i) m
  set D' := max D 0 with hD'
  have hD'0 : 0 ≤ D' := le_max_right _ _
  refine ⟨∑ i, C i * D', Finset.sum_nonneg (fun i _ => mul_nonneg (hC0 i) hD'0), ?_⟩
  intro g hg0 hgs
  have hgsm : A.Smooth g := smooth_of_ext0 A l hL hLs hg0 hgs
  set H := A.ext0 l (A.hat l g) with hH
  have hHSC : SC H := SC_ext0_hat A l hL hLs hg0 hgs
  let V : Rn d → ℝ := fun y => ∑ r ∈ Finset.range (m + 1), hs2 r H y
  have hV0 : ∀ y, 0 ≤ V y := fun y => Finset.sum_nonneg (fun r _ => hs2_nonneg _ _ _)
  have hVc : Continuous V := continuous_finsetSum _ (fun r _ => continuous_hs2 r hgs)
  have hVint : Integrable V :=
    MeasureTheory.integrable_finsetSum _ (fun r _ => SC.hs2_integrable hHSC r)
  have hVN : ∫ y, V y = Nm m H := by
    rw [Nm, ← MeasureTheory.integral_finsetSum _ (fun r _ => SC.hs2_integrable hHSC r)]
  let G : A.ι → M → ℝ := fun i x => A.σ i x ^ 2 * (c2_lift A l ψ x * c2_lift A l V x)
  have hG0 : ∀ i x, 0 ≤ G i x := fun i x =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (c2_lift_nonneg A (fun y => (hψ01 y).1) x)
      (c2_lift_nonneg A hV0 x))
  have hGc : ∀ i, Continuous (G i) := by
    intro i
    have h1 : Continuous (fun x => c2_lift A l ψ x * c2_lift A l V x) :=
      c2_continuous_mul_lift A (c2_lift_continuous A hψ.continuous hK' hψt) hKlc.isClosed hKls
        (fun x hx => c2_lift_eq_zero A hx) hVc.continuousOn
    exact ((σ_continuous A i).pow 2).mul h1
  have hGs : ∀ i, tsupport (G i) ⊆ tsupport (A.σ i) ∩ (A.ch l).symm '' tsupport ψ := by
    intro i
    apply c2_tsupport_subset ((isClosed_tsupport _).inter hKlc.isClosed)
    intro x hx
    simp only [G]
    rcases not_and_or.mp hx with h | h
    · rw [image_eq_zero_of_notMem_tsupport h]; ring
    · rw [c2_lift_eq_zero A h]; ring
  have hGsi : ∀ i, tsupport (G i) ⊆ (A.ch i).source :=
    fun i => (hGs i).trans (fun x hx => A.σ_supp i hx.1)
  have hGsl : ∀ i, tsupport (G i) ⊆ (A.ch l).source :=
    fun i => (hGs i).trans (fun x hx => hKls hx.2)
  have hint_i : ∀ i, Integrable (A.ext0 i (fun z => G i ((A.ch i).symm z) * A.dens i z)) := by
    intro i
    refine c2_integrable_ext0 A i ?_
      (isCompact_image_chart A i (isCompact_tsupport_σ A i) (A.σ_supp i))
      (image_chart_subset_target A i (A.σ_supp i)) ?_
    · exact ((hGc i).comp_continuousOn (A.ch i).continuousOn_symm).mul
        (dens_smooth A i).continuousOn
    · intro z hz hzK
      have h0 : A.σ i ((A.ch i).symm z) = 0 := by
        by_contra h
        exact hzK ⟨_, subset_tsupport _ h, (A.ch i).right_inv hz⟩
      simp only [G, h0]; ring
  have hpt : ∀ i z, A.wt i z * ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat i g) z ≤
      C i * A.ext0 i (fun z => G i ((A.ch i).symm z) * A.dens i z) z := by
    intro i z
    by_cases hzt : z ∈ (A.ch i).target
    · rw [c2_ext0_of_mem A i _ hzt]
      have hwt : A.wt i z = A.σ i ((A.ch i).symm z) ^ 2 * A.dens i z :=
        c2_ext0_of_mem A i _ hzt
      rw [hwt]
      have hxz : A.ch i ((A.ch i).symm z) = z := (A.ch i).right_inv hzt
      have hxs : (A.ch i).symm z ∈ (A.ch i).source := (A.ch i).map_target hzt
      by_cases hxL : (A.ch i).symm z ∈ L
      · by_cases hσ : A.σ i ((A.ch i).symm z) = 0
        · rw [hσ]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
          exact mul_nonneg (hC0 i) (mul_nonneg (hG0 i _) (dens_nonneg A i z))
        · have hxLi : (A.ch i).symm z ∈ L ∩ tsupport (A.σ i) := ⟨hxL, subset_tsupport _ hσ⟩
          have hxl : (A.ch i).symm z ∈ (A.ch l).source := hLs hxL
          have hb := hC i g (hat_contDiffOn A hgsm l) _ hxLi
          rw [hxz] at hb
          have hHV : ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat l g) (A.ch l ((A.ch i).symm z)) =
              V (A.ch l ((A.ch i).symm z)) := by
            apply Finset.sum_congr rfl
            intro r _
            exact (hs2_congr r (ext0_eventuallyEq A l (A.hat l g)
              ((A.ch l).map_source hxl))).symm
          rw [hHV] at hb
          have hGx : G i ((A.ch i).symm z) =
              A.σ i ((A.ch i).symm z) ^ 2 * V (A.ch l ((A.ch i).symm z)) := by
            simp only [G]
            rw [c2_lift_of_mem A ψ hxl, hψ1 _ (hKW ⟨_, hxL, rfl⟩), c2_lift_of_mem A V hxl]
            ring
          rw [hGx]
          have hσ2 : 0 ≤ A.σ i ((A.ch i).symm z) ^ 2 := sq_nonneg _
          have hd : 0 ≤ A.dens i z := dens_nonneg A i z
          calc A.σ i ((A.ch i).symm z) ^ 2 * A.dens i z *
                ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat i g) z
              ≤ A.σ i ((A.ch i).symm z) ^ 2 * A.dens i z *
                  (C i * V (A.ch l ((A.ch i).symm z))) :=
                mul_le_mul_of_nonneg_left hb (mul_nonneg hσ2 hd)
            _ = C i * (A.σ i ((A.ch i).symm z) ^ 2 * V (A.ch l ((A.ch i).symm z)) *
                  A.dens i z) := by ring
      · have hev : g =ᶠ[𝓝 ((A.ch i).symm z)] 0 := by
          filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hxL] with y hy using hg0 y hy
        have hev' := hat_eventually_zero A hxs hev
        rw [hxz] at hev'
        have h0 : ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat i g) z = 0 :=
          Finset.sum_eq_zero (fun r _ => c2_hs2_eq_zero r hev')
        rw [h0, mul_zero]
        exact mul_nonneg (hC0 i) (mul_nonneg (hG0 i _) (dens_nonneg A i z))
    · have h0 : A.wt i z = 0 := c2_ext0_of_not_mem A i _ hzt
      rw [h0, zero_mul, c2_ext0_of_not_mem A i _ hzt, mul_zero]
  have hpt_l : ∀ i y, A.ext0 l (fun y => G i ((A.ch l).symm y) * A.dens l y) y ≤ D' * V y := by
    intro i y
    by_cases hy : y ∈ (A.ch l).target
    · rw [c2_ext0_of_mem A l _ hy]
      simp only [G]
      rw [c2_lift_symm A ψ hy, c2_lift_symm A V hy]
      have hσ1 : A.σ i ((A.ch l).symm y) ^ 2 ≤ 1 := σ_sq_le_one A i _
      have hσ0 : 0 ≤ A.σ i ((A.ch l).symm y) ^ 2 := sq_nonneg _
      have hd : 0 ≤ A.dens l y := dens_nonneg A l y
      by_cases hψy : ψ y = 0
      · rw [hψy]
        simp only [zero_mul, mul_zero]
        exact mul_nonneg hD'0 (hV0 y)
      · have hyψ : y ∈ tsupport ψ := subset_tsupport _ hψy
        have hdD : A.dens l y ≤ D' := (hcD y hyψ).2.trans (le_max_left _ _)
        calc A.σ i ((A.ch l).symm y) ^ 2 * (ψ y * V y) * A.dens l y
            ≤ 1 * (1 * V y) * D' := by
              have hV := hV0 y
              exact mul_le_mul (mul_le_mul hσ1 (mul_le_mul_of_nonneg_right (hψ01 y).2 hV)
                (mul_nonneg (hψ01 y).1 hV) zero_le_one) hdD hd (by positivity)
          _ = D' * V y := by ring
    · rw [c2_ext0_of_not_mem A l _ hy]; exact mul_nonneg hD'0 (hV0 y)
  calc A.energy m g = ∑ i, ∫ z, A.wt i z * ∑ r ∈ Finset.range (m + 1), hs2 r (A.hat i g) z := rfl
    _ ≤ ∑ i, C i * ∫ z, A.ext0 i (fun z => G i ((A.ch i).symm z) * A.dens i z) z := by
      apply Finset.sum_le_sum
      intro i _
      rw [← integral_const_mul]
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall (fun z => mul_nonneg (wt_nonneg A i z)
          (Finset.sum_nonneg (fun r _ => hs2_nonneg _ _ _)))
      · exact (hint_i i).const_mul _
      · exact Eventually.of_forall (hpt i)
    _ = ∑ i, C i * ∫ y, A.ext0 l (fun y => G i ((A.ch l).symm y) * A.dens l y) y := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [c2_chart_change A i l (G i) (hGc i) (hGsi i) (hGsl i)]
    _ ≤ ∑ i, C i * (D' * ∫ y, V y) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hC0 i)
      rw [← integral_const_mul]
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall
          (c2_ext0_nonneg A l (fun y _ => mul_nonneg (hG0 i _) (dens_nonneg A l y)))
      · exact hVint.const_mul _
      · exact Eventually.of_forall (hpt_l i)
    _ = (∑ i, C i * D') * Nm m H := by
      rw [hVN, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring

end CA
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
