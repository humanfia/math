import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B2Man
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1M

/-!
# The vector operator `QOp` for `CoreB2`: bounds, difference bounds, jets

Operator-specific part of o071's `An/CoreB2Man.lean`, for the quasilinear vector operator `QOp`.
Since `QOp` is nonlinear, o071's linearity lemmas `loc_sub`, `op_sub` are replaced by a
Lipschitz-type bound `op_sub_le`.

* `JetBd A u L`: the chart derivatives of order `≤ 2` of the components of the tuple `u` are
  bounded by `L` on the supports of the partition functions; `jetBd_venergy` gives such a bound
  from the energy of order `2 + d`.
* `op_eq_Ff`: the glued operator on the source of chart `i` is the chart expression `B1.Ff`.
* `op_bound`: `|P.op u α x| ≤ C` for `JetBd A u L`.
* `op_sub_le`: `|P.op u α x - P.op v α x| ≤ C * η` for `JetBd A u L`, `JetBd A v L` and
  `JetBd A (u - v) η`.
* `op_continuousOn_param`: continuity of `r ↦ P.op (u r) α x` from the continuity in `r` of the
  chart derivatives of order `≤ 2`.
* `jetF P i`: the chart expression as a smooth function of the point and the 2-jet of a
  vector-valued function (`jetF_smooth`), and `jetF_eq` relating it to `B1.Ff`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

namespace CoreB2

section JetBd

variable {d : ℕ} {M : Type*} [TopologicalSpace M] (A : Atlas d M) {N : ℕ}

/-- Bounds on the chart derivatives of order `≤ 2` of the components of a tuple, at the points of
the supports of the partition functions. -/
def JetBd (u : Fin N → M → ℝ) (L : ℝ) : Prop :=
  ∀ i, ∀ x ∈ tsupport (A.σ i), ∀ β, ∀ j ≤ 2,
    ‖iteratedFDeriv ℝ j (A.hat i (u β)) (A.ch i x)‖ ≤ L

variable {A}

lemma JetBd.mono {u : Fin N → M → ℝ} {L L' : ℝ} (h : JetBd A u L) (hL : L ≤ L') :
    JetBd A u L' :=
  fun i x hx β j hj => (h i x hx β j hj).trans hL

lemma JetBd.sum_Sd_le {u : Fin N → M → ℝ} {L : ℝ} (h : JetBd A u L) {i : A.ι} {x : M}
    (hx : x ∈ tsupport (A.σ i)) :
    ∑ β, B1.Sd 2 (A.hat i (u β)) (A.ch i x) ≤ N * (3 * L) := by
  calc ∑ β, B1.Sd 2 (A.hat i (u β)) (A.ch i x) ≤ ∑ _β : Fin N, (3 * L) := by
        refine Finset.sum_le_sum fun β _ => ?_
        have := B1.Sd_le_of_low (s := 2) le_rfl (A.hat i (u β)) (A.ch i x)
          (fun j hj => h i x hx β j hj)
        norm_num at this
        exact this
    _ = N * (3 * L) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end JetBd

section Op

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas d M}
  {N : ℕ}

/-- A bound on the chart derivatives of order `≤ 2` from the energy of order `2 + d`. -/
lemma jetBd_venergy (A : Atlas d M) (hd : 0 < d) : ∃ C, 0 ≤ C ∧ ∀ u : Fin N → M → ℝ,
    (∀ β, A.Smooth (u β)) → JetBd A u (C * Real.sqrt (A.venergy (2 + d) u)) := by
  choose C hC0 hC using fun j => vderiv_le_venergy A hd (N := N) j
  have h0 := hC0 0
  have h1 := hC0 1
  have h2 := hC0 2
  refine ⟨C 0 + C 1 + C 2, by positivity, fun u hu i x hx β j hj => ?_⟩
  have e1 := hC j u hu β i x hx
  have e2 : Real.sqrt (A.venergy (j + d) u) ≤ Real.sqrt (A.venergy (2 + d) u) :=
    Real.sqrt_le_sqrt (venergy_mono A (by omega) u hu)
  have e3 : C j ≤ C 0 + C 1 + C 2 := by
    interval_cases j <;> linarith
  calc _ ≤ C j * Real.sqrt (A.venergy (j + d) u) := e1
    _ ≤ (C 0 + C 1 + C 2) * Real.sqrt (A.venergy (2 + d) u) :=
        mul_le_mul e3 e2 (Real.sqrt_nonneg _) (by positivity)

/-- The glued operator on the source of chart `i`, as the chart expression `Ff`. -/
lemma op_eq_Ff (P : QOp A N) (hP : P.Compatible) {u : Fin N → M → ℝ}
    (hu : ∀ β, A.Smooth (u β)) {i : A.ι} {x : M} (hx : x ∈ (A.ch i).source) (α : Fin N) :
    P.op u α x = B1.Ff (P.a i) (P.b i) (fun β => A.hat i (u β)) α (A.ch i x) := by
  rw [B1.op_eq_loc A P hP hu i α hx, B1.loc_eq_Ff A P i u α hx]

/-- A bound for the operator, from bounds on the chart derivatives of order `≤ 2`. -/
lemma op_bound (P : QOp A N) (hP : P.Compatible) (L : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ u : Fin N → M → ℝ, (∀ β, A.Smooth (u β)) → JetBd A u L → ∀ α x, |P.op u α x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := B1.F_bound_chart A P 1 (N * (3 * |L|))
  refine ⟨C * (1 + N * (3 * |L|)), by positivity, fun u hu hL α x => ?_⟩
  obtain ⟨i, hi⟩ := exists_sigma_ne A x
  have hxt := mem_tsupport_of_ne A hi
  have hxs := mem_source_of_tsupport A hxt
  have hS : ∑ β, B1.Sd 2 (A.hat i (u β)) (A.ch i x) ≤ N * (3 * |L|) :=
    (hL.sum_Sd_le hxt).trans (by gcongr; exact le_abs_self L)
  have hS1 : ∑ β, B1.Sd 1 (A.hat i (u β)) (A.ch i x) ≤ N * (3 * |L|) :=
    (B1.SdV_mono (by norm_num) _ _).trans hS
  have h := hC i (fun β => A.hat i (u β)) (fun β => hu β i) (A.ch i x) ⟨x, hxt, rfl⟩ hS1 α 0
    (by norm_num)
  rw [B1.nD_zero] at h
  rw [op_eq_Ff P hP hu hxs]
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left (by simpa using hS) hC0

/-- A Lipschitz-type bound for the operator: the difference at two tuples is bounded by the
chart derivatives of order `≤ 2` of their difference. -/
lemma op_sub_le (P : QOp A N) (hP : P.Compatible) (L : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ u v : Fin N → M → ℝ, (∀ β, A.Smooth (u β)) → (∀ β, A.Smooth (v β)) →
    JetBd A u L → JetBd A v L → ∀ η : ℝ, JetBd A (fun β => u β - v β) η →
    ∀ α x, |P.op u α x - P.op v α x| ≤ C * η := by
  obtain ⟨C, hC0, hC⟩ := B1.Fdiff_full_chart A P (N * (3 * L))
  refine ⟨C * (N * 3), by positivity, fun u v hu hv hLu hLv η hη α x => ?_⟩
  obtain ⟨i, hi⟩ := exists_sigma_ne A x
  have hxt := mem_tsupport_of_ne A hi
  have hxs := mem_source_of_tsupport A hxt
  rw [op_eq_Ff P hP hu hxs, op_eq_Ff P hP hv hxs]
  refine (hC i (fun β => A.hat i (u β)) (fun β => A.hat i (v β)) (fun β => hu β i)
    (fun β => hv β i) (A.ch i x) ⟨x, hxt, rfl⟩ (hLu.sum_Sd_le hxt) (hLv.sum_Sd_le hxt) α).trans ?_
  have h := hη.sum_Sd_le hxt
  calc C * ∑ β, B1.Sd 2 (fun y => A.hat i (u β) y - A.hat i (v β) y) (A.ch i x)
      ≤ C * (N * (3 * η)) := mul_le_mul_of_nonneg_left h hC0
    _ = C * (N * 3) * η := by ring

/-- Continuity of the operator along a family of tuples, from the continuity in the parameter of
the chart derivatives of order `≤ 2`. -/
lemma op_continuousOn_param (P : QOp A N) (hP : P.Compatible) {X : Type*} [TopologicalSpace X]
    {S : Set X} (u : X → Fin N → M → ℝ) (hu : ∀ r ∈ S, ∀ β, A.Smooth (u r β))
    (hc : ∀ i β, ∀ m ≤ 2, ∀ z ∈ (A.ch i).target,
      ContinuousOn (fun r => iteratedFDeriv ℝ m (A.hat i (u r β)) z) S)
    (α : Fin N) (x : M) : ContinuousOn (fun r => P.op (u r) α x) S := by
  obtain ⟨i, hi⟩ := exists_sigma_ne A x
  have hxs := mem_source_of_tsupport A (mem_tsupport_of_ne A hi)
  have hz : A.ch i x ∈ (A.ch i).target := (A.ch i).map_source hxs
  set z := A.ch i x with hzdef
  have h0 : ∀ β, ContinuousOn (fun r => A.hat i (u r β) z) S := by
    intro β
    have := (continuous_eval_const (fun _ : Fin 0 => (0 : Rn d))).comp_continuousOn
      (hc i β 0 (by norm_num) z hz)
    simp only [Function.comp_def, iteratedFDeriv_zero_apply] at this
    exact this
  have h1 : ∀ β c, ContinuousOn (fun r => fderiv ℝ (A.hat i (u r β)) z (eb c)) S := by
    intro β c
    have := (continuous_eval_const (![eb c] : Fin 1 → Rn d)).comp_continuousOn
      (hc i β 1 (by norm_num) z hz)
    simp only [Function.comp_def, iteratedFDeriv_one_apply, Matrix.cons_val_zero] at this
    exact this
  have h2 : ∀ c e, ContinuousOn
      (fun r => iteratedFDeriv ℝ 2 (A.hat i (u r α)) z ![eb c, eb e]) S := by
    intro c e
    have := (continuous_eval_const (![eb c, eb e] : Fin 2 → Rn d)).comp_continuousOn
      (hc i α 2 le_rfl z hz)
    simp only [Function.comp_def] at this
    exact this
  have hU : ContinuousOn (fun r => (fun β => A.hat i (u r β) z)) S := continuousOn_pi.2 h0
  have hPd : ContinuousOn (fun r => (fun β c => fderiv ℝ (A.hat i (u r β)) z (eb c))) S :=
    continuousOn_pi.2 fun β => continuousOn_pi.2 fun c => h1 β c
  have ha : ∀ c e, ContinuousOn (fun r => P.a i z (fun β => A.hat i (u r β) z) c e) S :=
    fun c e => (P.a_smooth i c e).continuousOn.comp (continuousOn_const.prodMk hU)
      (fun r _ => ⟨hz, mem_univ _⟩)
  have hb : ContinuousOn (fun r => P.b i z (fun β => A.hat i (u r β) z)
      (fun β c => fderiv ℝ (A.hat i (u r β)) z (eb c)) α) S :=
    (P.b_smooth i α).continuousOn.comp (continuousOn_const.prodMk (hU.prodMk hPd))
      (fun r _ => ⟨hz, mem_univ _⟩)
  have hG : ContinuousOn (fun r => ∑ c, ∑ e, P.a i z (fun β => A.hat i (u r β) z) c e *
      iteratedFDeriv ℝ 2 (A.hat i (u r α)) z ![eb c, eb e] +
      P.b i z (fun β => A.hat i (u r β) z) (fun β c => fderiv ℝ (A.hat i (u r β)) z (eb c)) α)
      S :=
    (continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun e _ =>
      (ha c e).mul (h2 c e)).add hb
  refine hG.congr fun r hr => ?_
  rw [op_eq_Ff P hP (hu r hr) hxs α, ← hzdef]
  have hcd : ContDiffAt ℝ 2 (A.hat i (u r α)) z := smooth_contDiffAt_nat A (hu r hr α) hz 2
  simp only [B1.Ff, fderiv_fderiv_apply hcd]

/-- The operator in chart `i` as a function of the point and of the 2-jet of a vector-valued
function. -/
noncomputable def jetF (P : QOp A N) (i : A.ι) (z : Rn d) (v : Fin N → ℝ)
    (p : Rn d →L[ℝ] (Fin N → ℝ)) (q : Rn d →L[ℝ] Rn d →L[ℝ] (Fin N → ℝ)) : Fin N → ℝ :=
  fun α => ∑ c, ∑ e, P.a i z v c e * q (eb c) (eb e) α + P.b i z v (fun β c => p (eb c) β) α

omit [CompactSpace M] [T2Space M] in
lemma jetF_smooth (P : QOp A N) (i : A.ι) :
    ContDiffOn ℝ ∞ (fun p : Rn d × (Fin N → ℝ) × (Rn d →L[ℝ] (Fin N → ℝ)) ×
        (Rn d →L[ℝ] Rn d →L[ℝ] (Fin N → ℝ)) => jetF P i p.1 p.2.1 p.2.2.1 p.2.2.2)
      ((A.ch i).target ×ˢ univ) := by
  rw [contDiffOn_pi]
  intro α
  have hmaps : MapsTo (fun p : Rn d × (Fin N → ℝ) × (Rn d →L[ℝ] (Fin N → ℝ)) ×
      (Rn d →L[ℝ] Rn d →L[ℝ] (Fin N → ℝ)) => (p.1, p.2.1))
      ((A.ch i).target ×ˢ univ) ((A.ch i).target ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
  have hmaps' : MapsTo (fun p : Rn d × (Fin N → ℝ) × (Rn d →L[ℝ] (Fin N → ℝ)) ×
      (Rn d →L[ℝ] Rn d →L[ℝ] (Fin N → ℝ)) =>
        (p.1, p.2.1, fun β c => p.2.2.1 (eb c) β))
      ((A.ch i).target ×ˢ univ) ((A.ch i).target ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
  have hlin : ContDiff ℝ ∞ (fun p : Rn d × (Fin N → ℝ) × (Rn d →L[ℝ] (Fin N → ℝ)) ×
      (Rn d →L[ℝ] Rn d →L[ℝ] (Fin N → ℝ)) => (p.1, p.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have hlin' : ContDiff ℝ ∞ (fun p : Rn d × (Fin N → ℝ) × (Rn d →L[ℝ] (Fin N → ℝ)) ×
      (Rn d →L[ℝ] Rn d →L[ℝ] (Fin N → ℝ)) =>
        (p.1, p.2.1, fun β c => p.2.2.1 (eb c) β)) := by
    refine contDiff_fst.prodMk (contDiff_snd.fst.prodMk ?_)
    refine contDiff_pi.2 fun β => contDiff_pi.2 fun c => ?_
    exact contDiff_pi.1 (contDiff_snd.snd.fst.clm_apply contDiff_const) β
  have ha : ∀ c e, ContDiffOn ℝ ∞ (fun p : Rn d × (Fin N → ℝ) × (Rn d →L[ℝ] (Fin N → ℝ)) ×
      (Rn d →L[ℝ] Rn d →L[ℝ] (Fin N → ℝ)) => P.a i p.1 p.2.1 c e) ((A.ch i).target ×ˢ univ) :=
    fun c e => (P.a_smooth i c e).comp hlin.contDiffOn hmaps
  have hb : ContDiffOn ℝ ∞ (fun p : Rn d × (Fin N → ℝ) × (Rn d →L[ℝ] (Fin N → ℝ)) ×
      (Rn d →L[ℝ] Rn d →L[ℝ] (Fin N → ℝ)) =>
        P.b i p.1 p.2.1 (fun β c => p.2.2.1 (eb c) β) α) ((A.ch i).target ×ˢ univ) :=
    (P.b_smooth i α).comp hlin'.contDiffOn hmaps'
  have hq : ∀ c e, ContDiff ℝ ∞ (fun p : Rn d × (Fin N → ℝ) × (Rn d →L[ℝ] (Fin N → ℝ)) ×
      (Rn d →L[ℝ] Rn d →L[ℝ] (Fin N → ℝ)) => p.2.2.2 (eb c) (eb e) α) := fun c e =>
    contDiff_pi.1 ((contDiff_snd.snd.snd.clm_apply contDiff_const).clm_apply contDiff_const) α
  exact (ContDiffOn.sum fun c _ => ContDiffOn.sum fun e _ =>
    (ha c e).mul (hq c e).contDiffOn).add hb

omit [CompactSpace M] [T2Space M] in
/-- The chart expression `Ff` as the jet function of the vector-valued chart representation. -/
lemma jetF_eq (P : QOp A N) (i : A.ι) {V : Fin N → Rn d → ℝ} {z : Rn d}
    (hV : ∀ β, ContDiffAt ℝ 2 (V β) z) (α : Fin N) :
    jetF P i z (fun β => V β z) (fderiv ℝ (fun y β => V β y) z)
      (fderiv ℝ (fderiv ℝ (fun y β => V β y)) z) α = B1.Ff (P.a i) (P.b i) V α z := by
  have hVv : ContDiffAt ℝ 2 (fun y β => V β y) z := contDiffAt_pi.2 hV
  have hdiff : ∀ β, DifferentiableAt ℝ (V β) z := fun β =>
    (hV β).differentiableAt (by norm_num)
  have e1 : ∀ c β, fderiv ℝ (fun y β => V β y) z (eb c) β = fderiv ℝ (V β) z (eb c) := by
    intro c β
    rw [fderiv_pi hdiff]
    rfl
  have e2 : ∀ c e, fderiv ℝ (fderiv ℝ (fun y β => V β y)) z (eb c) (eb e) α =
      fderiv ℝ (fun y => fderiv ℝ (V α) y (eb e)) z (eb c) := by
    intro c e
    rw [fderiv_fderiv_apply (hV α), ← iteratedFDeriv_pi_apply hVv, iteratedFDeriv_two_apply]
    rfl
  simp only [jetF, B1.Ff, e1, e2]

end Op

end CoreB2

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
