import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1Defs
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1M

/-!
# Energy inequality, part 1: chart representations, the commutator identity, the tame energy
bound of the operator (layer B1E)

Vector and `d`-dimensional port of o071's `An/CoreB1E1.lean` (helpers of `energy_ineq`, namespace
`Sys.B1E`):

* `integral_dpart_mul`, `integral_c_dpart`: the reference integral of products of localized
  derivatives, read in a chart;
* `denergy_split`, `denergy_eq`: the derivative of the energy as a sum of such integrals;
* `jcomm_identity`: moving the mollifier `J` from one factor to the other;
* `energy_le_vlin` and `F_energy_tame`: `energy (n-1) (P.op V α) ≤ C (1 + venergy (n+1) V)`
  under a low-order bound `∑ β, energy m₀ (V β) ≤ R` (`s₀ + d ≤ m₀`, `n ≤ 2 s₀`).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
namespace B1E

open B1

variable {d : ℕ}

theorem hs2_continuousOn {T : Set (Rn d)} (hT : IsOpen T) {g : Rn d → ℝ}
    (hg : ContDiffOn ℝ ∞ g T) (j : ℕ) : ContinuousOn (fun z => hs2 j g z) T := by
  unfold hs2
  exact continuousOn_finsetSum _ fun wd _ => ((dw_contDiffOn hT hg wd).continuousOn.pow 2)

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

theorem ind_integrable (i : A.ι) {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g (A.ch i).target)
    (j : ℕ) : Integrable (fun z => (Kc A i).indicator (fun z => hs2 j g z) z) := by
  apply IntegrableOn.integrable_indicator _ (Kc_compact A i).isClosed.measurableSet
  exact ContinuousOn.integrableOn_compact (Kc_compact A i)
    ((hs2_continuousOn (A.ch i).open_target hg j).mono (Kc_sub A i))

theorem wt_zero_of_not_target {i : A.ι} {z : Rn d} (hz : z ∉ (A.ch i).target) :
    A.wt i z = 0 := by
  rw [wt_eq_wgt]; simp [wgt, Set.indicator_of_notMem hz]

/-- The weight times a function continuous on the chart target is integrable. -/
theorem wt_mul_integrable (i : A.ι) {F : Rn d → ℝ} (hF : ContinuousOn F (A.ch i).target) :
    Integrable (fun z => A.wt i z * F z) :=
  integrable_of_on (A.ch i).open_target (Kc_compact A i) (Kc_sub A i)
    ((wt_cont A i).continuousOn.mul hF) (fun z hz => by rw [wt_zero' A i hz, zero_mul])

/-- KEY lemma applied to products of localized derivatives. -/
theorem integral_dpart_mul {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) (i : A.ι) {j : ℕ}
    (wd : Fin j → Fin d) :
    A.integral (fun x => A.dpart i wd f x * A.dpart i wd g x) =
      ∫ z, A.wt i z * (dw wd (A.hat i f) z * dw wd (A.hat i g) z) := by
  have hc : Continuous (fun x => A.dpart i wd f x * A.dpart i wd g x) :=
    (dpart_cont A hf i wd).mul (dpart_cont A hg i wd)
  have hs : tsupport (fun x => A.dpart i wd f x * A.dpart i wd g x) ⊆ (A.ch i).source :=
    (tsupport_mul_subset_left.trans (tsupport_dpart A i wd f)).trans (A.σ_supp i)
  rw [integral_eq_chart A i _ hc hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (A.ch i).target
  · simp only [Atlas.ext0, Set.indicator_of_mem hz]
    rw [dpart_hat A wd f hz, dpart_hat A wd g hz, wt_eq' A hz]
    ring
  · simp only [Atlas.ext0, Set.indicator_of_notMem hz, wt_zero_of_not_target A hz, zero_mul]

/-- KEY lemma applied to `c * dpart g`. -/
theorem integral_c_dpart {c g : M → ℝ} (hc : Continuous c) (hg : A.Smooth g) (i : A.ι) {j : ℕ}
    (wd : Fin j → Fin d) :
    A.integral (fun x => c x * A.dpart i wd g x) =
      ∫ z, (A.ch i).target.indicator
        (fun z => c ((A.ch i).symm z) * sh A i z * A.dens i z) z * dw wd (A.hat i g) z := by
  have hcc : Continuous (fun x => c x * A.dpart i wd g x) := hc.mul (dpart_cont A hg i wd)
  have hs : tsupport (fun x => c x * A.dpart i wd g x) ⊆ (A.ch i).source :=
    (tsupport_mul_subset_right.trans (tsupport_dpart A i wd g)).trans (A.σ_supp i)
  rw [integral_eq_chart A i _ hcc hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (A.ch i).target
  · simp only [Atlas.ext0, Set.indicator_of_mem hz]
    rw [dpart_hat A wd g hz]
    ring
  · simp only [Atlas.ext0, Set.indicator_of_notMem hz, zero_mul]

theorem wt_dw_integrable {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) (i : A.ι) {j : ℕ}
    (wd : Fin j → Fin d) :
    Integrable (fun z => A.wt i z * (dw wd (A.hat i f) z * dw wd (A.hat i g) z)) :=
  wt_mul_integrable A i ((dw_contDiffOn (A.ch i).open_target (hf i) wd).continuousOn.mul
    (dw_contDiffOn (A.ch i).open_target (hg i) wd).continuousOn)

/-- The derivative of the energy as a sum over charts, orders and words. -/
theorem denergy_split (n : ℕ) {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) :
    (∑ i, ∫ z, A.wt i z * ∑ j ∈ Finset.range (n + 1),
      2 * ∑ wd : Fin j → Fin d, dw wd (A.hat i f) z * dw wd (A.hat i g) z) =
    ∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin d,
      2 * A.integral (fun x => A.dpart i wd f x * A.dpart i wd g x) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun z => A.wt i z * ∑ j ∈ Finset.range (n + 1),
      2 * ∑ wd : Fin j → Fin d, dw wd (A.hat i f) z * dw wd (A.hat i g) z) =
      fun z => ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin d,
        2 * (A.wt i z * (dw wd (A.hat i f) z * dw wd (A.hat i g) z)) := by
    funext z
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun wd _ => ?_
    ring
  rw [e, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun wd _ =>
    (wt_dw_integrable A hf hg i wd).const_mul 2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun wd _ => (wt_dw_integrable A hf hg i wd).const_mul 2]
  refine Finset.sum_congr rfl fun wd _ => ?_
  rw [integral_const_mul, integral_dpart_mul A hf hg i wd]

/-- The derivative of the energy (`Atlas.denergy`) as a sum of integrals of products of localized
derivatives. -/
theorem denergy_eq (n : ℕ) {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) :
    A.denergy n f g = ∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin d,
      2 * A.integral (fun x => A.dpart i wd f x * A.dpart i wd g x) :=
  denergy_split A n hf hg

/-- The commutator identity: moving `J` from one factor to the other. -/
theorem jcomm_identity {ε : ℝ} (hε : 0 < ε) {f h : M → ℝ} (hf : A.Smooth f) (hh : A.Smooth h)
    (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) :
    A.integral (fun x => A.dpart i wd f x * A.dpart i wd (A.J ε h) x) =
      A.integral (fun x => A.dpart i wd (A.J ε f) x * A.dpart i wd h x) -
      A.integral (fun x => (A.dpart i wd (A.J ε f) x - A.J ε (A.dpart i wd f) x) *
        A.dpart i wd h x) +
      A.integral (fun x => A.dpart i wd f x *
        (A.dpart i wd (A.J ε h) x - A.J ε (A.dpart i wd h) x)) := by
  have hfc := smooth_cont A hf
  have hhc := smooth_cont A hh
  have hJf := J_smooth A hε f hfc
  have hJh := J_smooth A hε h hhc
  have ca := dpart_cont A hf i wd
  have cb := dpart_cont A hh i wd
  have cu := dpart_cont A hJf i wd
  have cg := dpart_cont A hJh i wd
  have cJa := J_continuous A hε _ ca
  have cJb := J_continuous A hε _ cb
  have e1 : A.integral (fun x => A.dpart i wd f x * A.dpart i wd (A.J ε h) x) =
      A.integral (fun x => A.dpart i wd f x * A.J ε (A.dpart i wd h) x) +
      A.integral (fun x => A.dpart i wd f x *
        (A.dpart i wd (A.J ε h) x - A.J ε (A.dpart i wd h) x)) := by
    have := int_add' A (fun x => A.dpart i wd f x * A.J ε (A.dpart i wd h) x)
      (fun x => A.dpart i wd f x * (A.dpart i wd (A.J ε h) x - A.J ε (A.dpart i wd h) x))
      (ca.mul cJb) (ca.mul (cg.sub cJb))
    rw [← this]
    congr 1; funext x; ring
  have e2 : A.integral (fun x => A.dpart i wd f x * A.J ε (A.dpart i wd h) x) =
      A.integral (fun x => A.J ε (A.dpart i wd f) x * A.dpart i wd h x) :=
    (J_symm A hε _ _ ca cb).symm
  have e3 : A.integral (fun x => A.J ε (A.dpart i wd f) x * A.dpart i wd h x) =
      A.integral (fun x => A.dpart i wd (A.J ε f) x * A.dpart i wd h x) -
      A.integral (fun x => (A.dpart i wd (A.J ε f) x - A.J ε (A.dpart i wd f) x) *
        A.dpart i wd h x) := by
    have := int_sub' A (fun x => A.dpart i wd (A.J ε f) x * A.dpart i wd h x)
      (fun x => (A.dpart i wd (A.J ε f) x - A.J ε (A.dpart i wd f) x) * A.dpart i wd h x)
      (cu.mul cb) ((cu.sub cJa).mul cb)
    rw [← this]
    congr 1; funext x; ring
  rw [e1, e2, e3]

theorem wt_hs2_integrable {w : M → ℝ} (hw : A.Smooth w) (i : A.ι) (k : ℕ) :
    Integrable (fun z => A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i w) z) :=
  wt_mul_integrable A i (continuousOn_finsetSum _ fun j _ =>
    hs2_continuousOn (A.ch i).open_target (hw i) j)

/-- The energy of a tuple as one chart integral per chart. -/
theorem venergy_eq_charts {N : ℕ} {V : Fin N → M → ℝ} (hV : ∀ β, A.Smooth (V β)) (k : ℕ) :
    A.venergy k V = ∑ i, ∫ z, A.wt i z * ∑ β, ∑ j ∈ Finset.range (k + 1),
      hs2 j (A.hat i (V β)) z := by
  unfold Atlas.venergy Atlas.energy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_finsetSum _ fun β _ => wt_hs2_integrable A (hV β) i k]
  congr 1
  funext z
  rw [Finset.mul_sum]

theorem venergy_nonneg {N : ℕ} (k : ℕ) (V : Fin N → M → ℝ) : 0 ≤ A.venergy k V :=
  Finset.sum_nonneg fun β _ => energy_nonneg A k (V β)

theorem venergy_mono {N : ℕ} {k k' : ℕ} (h : k ≤ k') {V : Fin N → M → ℝ}
    (hV : ∀ β, A.Smooth (V β)) : A.venergy k V ≤ A.venergy k' V :=
  Finset.sum_le_sum fun β _ => energy_mono A h (V β) (hV β)

/-- A pointwise linear comparison of the integrands with those of a tuple gives a comparison of
energies. -/
theorem energy_le_vlin {N : ℕ} {h : M → ℝ} {V : Fin N → M → ℝ} (hV : ∀ β, A.Smooth (V β))
    {k k' : ℕ} {D : ℝ}
    (hpt : ∀ i, ∀ z ∈ Kc A i, ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i h) z ≤
      D * (1 + ∑ β, ∑ j ∈ Finset.range (k' + 1), hs2 j (A.hat i (V β)) z)) :
    A.energy k h ≤ D * ((∑ i, ∫ z, A.wt i z) + A.venergy k' V) := by
  rw [venergy_eq_charts A hV k']
  unfold Atlas.energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have i1 := wt_integrable A i
  have i2 : Integrable (fun z => A.wt i z * ∑ β, ∑ j ∈ Finset.range (k' + 1),
      hs2 j (A.hat i (V β)) z) :=
    wt_mul_integrable A i (continuousOn_finsetSum _ fun β _ => continuousOn_finsetSum _
      fun j _ => hs2_continuousOn (A.ch i).open_target (hV β i) j)
  have e : D * ((∫ z, A.wt i z) + ∫ z, A.wt i z * ∑ β, ∑ j ∈ Finset.range (k' + 1),
      hs2 j (A.hat i (V β)) z) = ∫ z, D * (A.wt i z + A.wt i z * ∑ β,
        ∑ j ∈ Finset.range (k' + 1), hs2 j (A.hat i (V β)) z) := by
    rw [integral_const_mul, MeasureTheory.integral_add i1 i2]
  rw [e]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_)
    ((i1.add i2).const_mul D) (Filter.Eventually.of_forall fun z => ?_)
  · exact mul_nonneg (wt_nonneg' A i z) (Finset.sum_nonneg fun j _ => hs2_nonneg _ _ _)
  · show A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i h) z ≤
      D * (A.wt i z + A.wt i z * ∑ β, ∑ j ∈ Finset.range (k' + 1), hs2 j (A.hat i (V β)) z)
    by_cases hz : z ∈ Kc A i
    · have := mul_le_mul_of_nonneg_left (hpt i z hz) (wt_nonneg' A i z)
      calc A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i h) z
          ≤ A.wt i z * (D * (1 + ∑ β, ∑ j ∈ Finset.range (k' + 1),
            hs2 j (A.hat i (V β)) z)) := this
        _ = D * (A.wt i z + A.wt i z * ∑ β, ∑ j ∈ Finset.range (k' + 1),
            hs2 j (A.hat i (V β)) z) := by ring
    · simp [wt_zero' A i hz]

/-- **The tame energy bound for the operator.** -/
theorem F_energy_tame (hd : 0 < d) {N : ℕ} (P : QOp A N) (hP : P.Compatible)
    (n s₀ m₀ : ℕ) (hs : s₀ + d ≤ m₀) (hn : n ≤ 2 * s₀) (hn1 : 1 ≤ n) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ V : Fin N → M → ℝ, (∀ β, A.Smooth (V β)) → ∑ β, A.energy m₀ (V β) ≤ R →
      ∀ α, A.energy (n - 1) (P.op V α) ≤ C * (1 + A.venergy (n + 1) V) := by
  obtain ⟨L, hL0, hL⟩ := vlow_bound A hd s₀ m₀ hs R
  obtain ⟨CF, hCF, hF⟩ := F_bound_chart A P s₀ L
  set c : ℝ := 2 * ((Fintype.card (Fin N) : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1) *
    ((d : ℝ) + 1) ^ (n + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  set D := ((n : ℝ) + 1) * (((d : ℝ) + 1) ^ n * (CF ^ 2 * c)) with hD
  have hD0 : 0 ≤ D := by positivity
  set W := ∑ i, ∫ z, A.wt i z with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ =>
    MeasureTheory.integral_nonneg fun z => wt_nonneg' A i z
  refine ⟨D * (W + 1), by positivity, ?_⟩
  intro V hV hR α
  have key := energy_le_vlin A hV (h := P.op V α) (k := n - 1) (k' := n + 1) (D := D) ?_
  · have hE := venergy_nonneg A (n + 1) V
    calc A.energy (n - 1) (P.op V α) ≤ D * (W + A.venergy (n + 1) V) := key
      _ ≤ D * (W + 1) * (1 + A.venergy (n + 1) V) := by
          have : W + A.venergy (n + 1) V ≤ (W + 1) * (1 + A.venergy (n + 1) V) := by nlinarith
          calc D * (W + A.venergy (n + 1) V) ≤ D * ((W + 1) * (1 + A.venergy (n + 1) V)) :=
                mul_le_mul_of_nonneg_left this hD0
            _ = _ := by ring
  intro i z hz
  have hzT := Kc_sub A i hz
  set Vh : Fin N → Rn d → ℝ := fun β => A.hat i (V β) with hVh
  have hVhs : ∀ β, ContDiffOn ℝ ∞ (Vh β) (A.ch i).target := fun β => hV β i
  have e := op_chart_ev A P hP hV i α hzT
  have hlow : ∑ β, Sd s₀ (Vh β) z ≤ L := hL V hV hR i z hz
  have hS := one_add_SdV_sq_le (n + 1) Vh z
  set Q := 1 + ∑ β, ∑ j ∈ Finset.range (n + 1 + 1), hs2 j (Vh β) z with hQ
  have hQ0 : 0 ≤ Q := by
    have := Finset.sum_nonneg fun β (_ : β ∈ (Finset.univ : Finset (Fin N))) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.range (n + 1 + 1)) => hs2_nonneg j (Vh β) z
    linarith
  have hSn := SdV_nonneg (n + 1) Vh z
  have hj : ∀ j ∈ Finset.range (n - 1 + 1), hs2 j (A.hat i (P.op V α)) z ≤
      ((d : ℝ) + 1) ^ n * (CF ^ 2 * c) * Q := by
    intro j hj
    have hj' : j ≤ n - 1 := by simp at hj; omega
    rw [hs2_congr e]
    have h1 := hF i Vh hVhs z hz hlow α j (by omega)
    have h2 : ∑ β, Sd (j + 2) (Vh β) z ≤ ∑ β, Sd (n + 1) (Vh β) z :=
      SdV_mono (by omega) Vh z
    have h3 : nD j (Ff (P.a i) (P.b i) Vh α) z ≤ CF * (1 + ∑ β, Sd (n + 1) (Vh β) z) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCF)
    have h4 := hs2_le_norm j (Ff (P.a i) (P.b i) Vh α) z
    have h5 : (d : ℝ) ^ j ≤ ((d : ℝ) + 1) ^ n :=
      (pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) j).trans
        (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (by omega))
    have h6 : nD j (Ff (P.a i) (P.b i) Vh α) z ^ 2 ≤
        CF ^ 2 * (1 + ∑ β, Sd (n + 1) (Vh β) z) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (nD_nonneg _ _ _) h3 2
    have h7 : CF ^ 2 * (1 + ∑ β, Sd (n + 1) (Vh β) z) ^ 2 ≤ CF ^ 2 * (c * Q) :=
      mul_le_mul_of_nonneg_left hS (sq_nonneg _)
    calc hs2 j (Ff (P.a i) (P.b i) Vh α) z
        ≤ (d : ℝ) ^ j * ‖iteratedFDeriv ℝ j (Ff (P.a i) (P.b i) Vh α) z‖ ^ 2 := h4
      _ ≤ ((d : ℝ) + 1) ^ n * (CF ^ 2 * (c * Q)) :=
          mul_le_mul h5 (h6.trans h7) (sq_nonneg _) (by positivity)
      _ = ((d : ℝ) + 1) ^ n * (CF ^ 2 * c) * Q := by ring
  calc ∑ j ∈ Finset.range (n - 1 + 1), hs2 j (A.hat i (P.op V α)) z
      ≤ ∑ _j ∈ Finset.range (n - 1 + 1), ((d : ℝ) + 1) ^ n * (CF ^ 2 * c) * Q :=
        Finset.sum_le_sum hj
    _ = ((n - 1 + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) ^ n * (CF ^ 2 * c) * Q) := by simp
    _ ≤ ((n : ℝ) + 1) * (((d : ℝ) + 1) ^ n * (CF ^ 2 * c) * Q) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : n - 1 + 1 ≤ n + 1 := by omega
        exact_mod_cast this
    _ = D * Q := by rw [hD]; ring

end B1E
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
