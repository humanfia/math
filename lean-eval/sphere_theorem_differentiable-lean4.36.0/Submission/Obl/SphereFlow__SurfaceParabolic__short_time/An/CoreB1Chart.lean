import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1Tame
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Integral
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreA

/-!
# Chart-level facts for the energy inequality (worker CoreB1)
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time
set_option linter.unusedSectionVars false

namespace B1

/-- A finite family of monotone bounds has a common bound. -/
theorem fin_bound {ι : Type*} [Fintype ι] (P : ι → ℝ → Prop)
    (hmono : ∀ i B B', B ≤ B' → P i B → P i B') (h : ∀ i, ∃ B, P i B) :
    ∃ B, 0 ≤ B ∧ ∀ i, P i B := by
  choose B hB using h
  refine ⟨∑ i, |B i|, Finset.sum_nonneg (fun i _ => abs_nonneg _), fun i => hmono i _ _ ?_ (hB i)⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i))

theorem nD_continuousOn {T : Set R2} (hT : IsOpen T) {g : R2 → ℝ} (hg : ContDiffOn ℝ ∞ g T)
    (m : ℕ) : ContinuousOn (fun z => nD m g z) T := by
  have h1 := hg.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top)
    hT.uniqueDiffOn
  have h2 : ContinuousOn (iteratedFDeriv ℝ m g) T :=
    h1.congr fun z hz => (iteratedFDerivWithin_of_isOpen m hT hz).symm
  exact h2.norm

theorem bound_on {T K : Set R2} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T) {g : R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ g T) (N : ℕ) : ∃ B, 0 ≤ B ∧ ∀ z ∈ K, ∀ m ≤ N, nD m g z ≤ B := by
  have hc : ContinuousOn (fun z => Sd N g z) K := by
    apply ContinuousOn.mono _ hKT
    unfold Sd
    exact continuousOn_finsetSum _ fun m _ => nD_continuousOn hT hg m
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun z hz m hm => ?_⟩
  have := hC z hz
  rw [Real.norm_eq_abs] at this
  exact (nD_le_Sd hm g z).trans ((le_abs_self _).trans (this.trans (le_max_left _ _)))

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

/-! ### Charts and partition functions -/

/-- The image in chart `i` of the support of `σ i`. -/
def Kc (i : A.ι) : Set R2 := (A.ch i) '' tsupport (A.σ i)

theorem Kc_sub (i : A.ι) : Kc A i ⊆ (A.ch i).target := by
  rintro _ ⟨x, hx, rfl⟩
  exact (A.ch i).map_source (A.σ_supp i hx)

theorem Kc_compact (i : A.ι) : IsCompact (Kc A i) :=
  ((isClosed_tsupport _).isCompact).image_of_continuousOn
    ((A.ch i).continuousOn.mono (A.σ_supp i))

theorem sig_zero_of {i : A.ι} {x : M} (hx : x ∉ tsupport (A.σ i)) : A.σ i x = 0 :=
  image_eq_zero_of_notMem_tsupport hx

theorem sig_hat_zero {i : A.ι} {z : R2} (hz : z ∈ (A.ch i).target) (hK : z ∉ Kc A i) :
    A.σ i ((A.ch i).symm z) = 0 := by
  apply sig_zero_of
  intro h
  exact hK ⟨_, h, (A.ch i).right_inv hz⟩

theorem mem_Kc {i : A.ι} {x : M} (hx : x ∈ tsupport (A.σ i)) : A.ch i x ∈ Kc A i := ⟨x, hx, rfl⟩

theorem exists_sig_ne (x : M) : ∃ i, A.σ i x ≠ 0 := by
  by_contra h
  push Not at h
  have := A.σ_sum x
  simp [h] at this

theorem mem_source_of (x : M) : ∃ i, x ∈ (A.ch i).source := by
  obtain ⟨i, hi⟩ := exists_sig_ne A x
  exact ⟨i, A.σ_supp i (subset_tsupport _ hi)⟩

theorem cont_of_chart {f : M → ℝ} {i : A.ι} {x : M} (hx : x ∈ (A.ch i).source)
    (hf : ContinuousOn (f ∘ (A.ch i).symm) (A.ch i).target) : ContinuousAt f x := by
  have h1 : ContinuousAt (f ∘ (A.ch i).symm) (A.ch i x) :=
    hf.continuousAt ((A.ch i).open_target.mem_nhds ((A.ch i).map_source hx))
  have h3 : (f ∘ (A.ch i).symm) ∘ (A.ch i) =ᶠ[𝓝 x] f := by
    filter_upwards [(A.ch i).open_source.mem_nhds hx] with y hy
    simp [(A.ch i).left_inv hy]
  exact (h1.comp ((A.ch i).continuousAt hx)).congr h3

theorem sig_cont (i : A.ι) : Continuous (A.σ i) := by
  apply ContinuousOn.continuous_of_tsupport_subset _ (A.ch i).open_source (A.σ_supp i)
  intro x hx
  exact (cont_of_chart A hx (A.σ_smooth i i).continuousOn).continuousWithinAt

theorem smooth_cont {f : M → ℝ} (hf : A.Smooth f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i, hi⟩ := mem_source_of A x
  exact cont_of_chart A hi (hf i).continuousOn

theorem smooth_sub {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) : A.Smooth (f - g) :=
  fun i => (hf i).sub (hg i)

theorem smooth_add {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) : A.Smooth (f + g) :=
  fun i => (hf i).add (hg i)

theorem hat_contDiffOn {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) :
    ContDiffOn ℝ ∞ (A.hat i f) (A.ch i).target := hf i

theorem hat_contDiffAt {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) {z : R2}
    (hz : z ∈ (A.ch i).target) : ContDiffAt ℝ ∞ (A.hat i f) z :=
  (hf i).contDiffAt ((A.ch i).open_target.mem_nhds hz)

/-- The partition function read in its own chart. -/
noncomputable def sh (i : A.ι) : R2 → ℝ := A.hat i (A.σ i)

theorem sh_smooth (i : A.ι) : ContDiffOn ℝ ∞ (sh A i) (A.ch i).target := A.σ_smooth i i

theorem sh_zero {i : A.ι} {z : R2} (hz : z ∈ (A.ch i).target) (hK : z ∉ Kc A i) :
    sh A i z = 0 := sig_hat_zero A hz hK

theorem sh_sq_le_one (i : A.ι) (z : R2) : sh A i z ^ 2 ≤ 1 := by
  have h := A.σ_sum ((A.ch i).symm z)
  have : A.σ i ((A.ch i).symm z) ^ 2 ≤ ∑ l, A.σ l ((A.ch i).symm z) ^ 2 :=
    Finset.single_le_sum (f := fun l => A.σ l ((A.ch i).symm z) ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ i)
  simp only [sh, Atlas.hat, Function.comp]
  linarith

/-- A function supported in the source of chart `i` and smooth in that chart is smooth. -/
theorem smooth_of_supp (i : A.ι) (h : M → ℝ) (hs : tsupport h ⊆ (A.ch i).source)
    (hh : ContDiffOn ℝ ∞ (A.hat i h) (A.ch i).target) : A.Smooth h := by
  intro l
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hzi : (A.ch l).symm z ∈ (A.ch i).source
  · -- transition
    have hO : IsOpen ((A.ch l).target ∩ (A.ch l).symm ⁻¹' (A.ch i).source) :=
      (A.ch l).isOpen_inter_preimage_symm (A.ch i).open_source
    have hzO : z ∈ (A.ch l).target ∩ (A.ch l).symm ⁻¹' (A.ch i).source := ⟨hz, hzi⟩
    have htr : ContDiffAt ℝ ∞ (A.ch i ∘ (A.ch l).symm) z :=
      (A.trans_smooth l i).contDiffAt (hO.mem_nhds hzO)
    have hhz : ContDiffAt ℝ ∞ (A.hat i h) ((A.ch i ∘ (A.ch l).symm) z) :=
      hh.contDiffAt ((A.ch i).open_target.mem_nhds ((A.ch i).map_source hzi))
    have e : A.hat i h ∘ (A.ch i ∘ (A.ch l).symm) =ᶠ[𝓝 z] h ∘ (A.ch l).symm := by
      filter_upwards [hO.mem_nhds hzO] with y hy
      simp [Atlas.hat, (A.ch i).left_inv hy.2]
    exact (hhz.comp z htr).congr_of_eventuallyEq e.symm
  · have hzt : (A.ch l).symm z ∉ tsupport h := fun h' => hzi (hs h')
    have hc : ContinuousAt (A.ch l).symm z := (A.ch l).continuousAt_symm hz
    have e : h ∘ (A.ch l).symm =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      have := hc.preimage_mem_nhds ((isClosed_tsupport h).isOpen_compl.mem_nhds hzt)
      filter_upwards [this] with y hy
      exact image_eq_zero_of_notMem_tsupport (f := h) hy
    exact contDiffAt_const.congr_of_eventuallyEq e

/-! ### Localized derivatives -/

theorem dpart_eq (i : A.ι) {j : ℕ} (wd : Fin j → Fin 2) (f : M → ℝ) (x : M) :
    A.dpart i wd f x = A.σ i x * dw wd (A.hat i f) (A.ch i x) := rfl

theorem dpart_zero_of {i : A.ι} {j : ℕ} (wd : Fin j → Fin 2) (f : M → ℝ) {x : M}
    (hx : x ∉ tsupport (A.σ i)) : A.dpart i wd f x = 0 := by
  rw [dpart_eq, sig_zero_of A hx, zero_mul]

theorem dpart_hat {i : A.ι} {j : ℕ} (wd : Fin j → Fin 2) (f : M → ℝ) {z : R2}
    (hz : z ∈ (A.ch i).target) :
    A.dpart i wd f ((A.ch i).symm z) = sh A i z * dw wd (A.hat i f) z := by
  rw [dpart_eq, (A.ch i).right_inv hz]; rfl

theorem tsupport_dpart (i : A.ι) {j : ℕ} (wd : Fin j → Fin 2) (f : M → ℝ) :
    tsupport (A.dpart i wd f) ⊆ tsupport (A.σ i) :=
  closure_minimal (fun x hx => subset_tsupport _ fun h => hx (by rw [dpart_eq, h, zero_mul]))
    (isClosed_tsupport _)

theorem dpart_cont {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) {j : ℕ} (wd : Fin j → Fin 2) :
    Continuous (A.dpart i wd f) := by
  apply ContinuousOn.continuous_of_tsupport_subset _ (A.ch i).open_source
    ((tsupport_dpart A i wd f).trans (A.σ_supp i))
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt (dw wd (A.hat i f)) (A.ch i x) :=
    ((dw_contDiffOn (A.ch i).open_target (hf i) wd).continuousOn).continuousAt
      ((A.ch i).open_target.mem_nhds ((A.ch i).map_source hx))
  exact (sig_cont A i).continuousAt.mul (h1.comp ((A.ch i).continuousAt hx))

theorem dpart_smooth {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) {j : ℕ} (wd : Fin j → Fin 2) :
    A.Smooth (A.dpart i wd f) := by
  apply smooth_of_supp A i _ ((tsupport_dpart A i wd f).trans (A.σ_supp i))
  have h : ContDiffOn ℝ ∞ (fun z => sh A i z * dw wd (A.hat i f) z) (A.ch i).target :=
    (sh_smooth A i).mul (dw_contDiffOn (A.ch i).open_target (hf i) wd)
  refine h.congr fun z hz => ?_
  simp only [Atlas.hat, Function.comp]
  exact dpart_hat A wd f hz

/-! ### The operator in a chart -/

/-- Second-order coefficients of `P` in chart `i`. -/
noncomputable def ca (P : EllOp A) (i : A.ι) : Fin 2 → Fin 2 → R2 → ℝ := fun j l z => P.a i z j l

/-- First-order coefficients of `P` in chart `i`. -/
noncomputable def cb (P : EllOp A) (i : A.ι) : Fin 2 → R2 → ℝ := fun j z => P.b i z j

theorem coef_ok (P : EllOp A) {K : M → ℝ} (hK : A.Smooth K) (i : A.ι) :
    CoefOK (A.ch i).target (ca A P i) (cb A P i) (A.hat i K) :=
  ⟨fun j l => P.a_smooth i j l, fun j => P.b_smooth i j, hK i⟩

theorem loc_chart (P : EllOp A) (i : A.ι) (u : M → ℝ) {z : R2} (hz : z ∈ (A.ch i).target) :
    P.loc i u ((A.ch i).symm z) =
      ∑ j, ∑ l, ca A P i j l z * pd (eb j) (pd (eb l) (A.hat i u)) z +
        ∑ j, cb A P i j z * pd (eb j) (A.hat i u) z := by
  simp only [EllOp.loc, (A.ch i).right_inv hz]
  rfl

theorem op_chart (P : EllOp A) (hP : P.Compatible) {u : M → ℝ} (hu : A.Smooth u) (i : A.ι)
    {z : R2} (hz : z ∈ (A.ch i).target) :
    P.op u ((A.ch i).symm z) = P.loc i u ((A.ch i).symm z) := by
  unfold EllOp.op
  have hx : (A.ch i).symm z ∈ (A.ch i).source := (A.ch i).map_target hz
  have key : ∀ l, A.σ l ((A.ch i).symm z) ^ 2 * P.loc l u ((A.ch i).symm z) =
      A.σ l ((A.ch i).symm z) ^ 2 * P.loc i u ((A.ch i).symm z) := by
    intro l
    by_cases hl : (A.ch i).symm z ∈ (A.ch l).source
    · rw [hP u hu l i _ ⟨hl, hx⟩]
    · have : A.σ l ((A.ch i).symm z) = 0 := sig_zero_of A (fun h => hl (A.σ_supp l h))
      simp [this]
  rw [Finset.sum_congr rfl (fun l _ => key l), ← Finset.sum_mul, A.σ_sum, one_mul]

theorem Fop_chart (P : EllOp A) (hP : P.Compatible) (K : M → ℝ) (k : ℝ) {u : M → ℝ}
    (hu : A.Smooth u) (i : A.ι) {z : R2} (hz : z ∈ (A.ch i).target) :
    A.hat i (fun x => k + Real.exp (-2 * u x) * (P.op u x - K x)) z =
      Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i u) z := by
  simp only [Atlas.hat, Function.comp]
  rw [op_chart A P hP hu i hz, loc_chart A P i u hz]
  rfl

theorem Fop_smooth (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k : ℝ)
    {u : M → ℝ} (hu : A.Smooth u) :
    A.Smooth (fun x => k + Real.exp (-2 * u x) * (P.op u x - K x)) := by
  intro i
  exact (Ff_contDiffOn (A.ch i).open_target k (coef_ok A P hK i) (hu i)).congr
    fun z hz => Fop_chart A P hP K k hu i hz

theorem Fop_cont (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k : ℝ)
    {u : M → ℝ} (hu : A.Smooth u) :
    Continuous (fun x => k + Real.exp (-2 * u x) * (P.op u x - K x)) :=
  smooth_cont A (Fop_smooth A P hP hK k hu)

theorem coef_bound (P : EllOp A) {K : M → ℝ} (hK : A.Smooth K) (N : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ i, ∀ z ∈ Kc A i, CoefBd (ca A P i) (cb A P i) (A.hat i K) z N B := by
  have hmono : ∀ i B B', B ≤ B' → (∀ z ∈ Kc A i, CoefBd (ca A P i) (cb A P i) (A.hat i K) z N B) →
      (∀ z ∈ Kc A i, CoefBd (ca A P i) (cb A P i) (A.hat i K) z N B') := by
    intro i B B' hBB h z hz m hm
    obtain ⟨h1, h2, h3⟩ := h z hz m hm
    exact ⟨fun j l => (h1 j l).trans hBB, fun j => (h2 j).trans hBB, h3.trans hBB⟩
  obtain ⟨B, hB0, hB⟩ := fin_bound _ hmono fun i => by
    have hT := (A.ch i).open_target
    obtain ⟨Ba, -, hBa⟩ := fin_bound (fun (p : Fin 2 × Fin 2) B => ∀ z ∈ Kc A i, ∀ m ≤ N,
        nD m (ca A P i p.1 p.2) z ≤ B)
      (fun p B B' hBB h z hz m hm => (h z hz m hm).trans hBB)
      (fun p => by
        obtain ⟨B, _, h⟩ := bound_on hT (Kc_compact A i) (Kc_sub A i) (P.a_smooth i p.1 p.2) N
        exact ⟨B, h⟩)
    obtain ⟨Bb, -, hBb⟩ := fin_bound (fun (j : Fin 2) B => ∀ z ∈ Kc A i, ∀ m ≤ N,
        nD m (cb A P i j) z ≤ B)
      (fun p B B' hBB h z hz m hm => (h z hz m hm).trans hBB)
      (fun j => by
        obtain ⟨B, _, h⟩ := bound_on hT (Kc_compact A i) (Kc_sub A i) (P.b_smooth i j) N
        exact ⟨B, h⟩)
    obtain ⟨BK, -, hBK⟩ := bound_on hT (Kc_compact A i) (Kc_sub A i) (hK i) N
    refine ⟨max (max Ba Bb) BK, fun z hz m hm => ⟨fun j l => ?_, fun j => ?_, ?_⟩⟩
    · exact (hBa (j, l) z hz m hm).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hBb j z hz m hm).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hBK z hz m hm).trans (le_max_right _ _)
  exact ⟨B, hB0, hB⟩

/-! ### Ellipticity -/

theorem quad_lower {a11 a12 a22 x y : ℝ} (h11 : 0 < a11) (h22 : 0 < a22) :
    (a11 * a22 - a12 ^ 2) / (a11 + a22) * (x ^ 2 + y ^ 2) ≤
      a11 * x * x + a12 * x * y + a12 * y * x + a22 * y * y := by
  have ht : 0 < a11 + a22 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ ht]
  nlinarith [sq_nonneg (a11 * x + a12 * y), sq_nonneg (a22 * y + a12 * x)]

theorem ellip (P : EllOp A) : ∃ lam > 0, ∀ i, ∀ z ∈ Kc A i, ∀ ξ : Fin 2 → ℝ,
    lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ ∑ j, ∑ l, P.a i z j l * ξ j * ξ l := by
  have per : ∀ i, ∃ lam > 0, ∀ z ∈ Kc A i, ∀ ξ : Fin 2 → ℝ,
      lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ ∑ j, ∑ l, P.a i z j l * ξ j * ξ l := by
    intro i
    have hT := (A.ch i).open_target
    have pos00 : ∀ z ∈ (A.ch i).target, 0 < P.a i z 0 0 := by
      intro z hz
      have := P.a_pos i z hz ![1, 0] (by intro h; have := congrFun h 0; simp at this)
      simpa [Fin.sum_univ_two] using this
    have pos11 : ∀ z ∈ (A.ch i).target, 0 < P.a i z 1 1 := by
      intro z hz
      have := P.a_pos i z hz ![0, 1] (by intro h; have := congrFun h 1; simp at this)
      simpa [Fin.sum_univ_two] using this
    have posdet : ∀ z ∈ (A.ch i).target,
        0 < P.a i z 0 0 * P.a i z 1 1 - P.a i z 0 1 ^ 2 := by
      intro z hz
      have h0 := pos00 z hz
      have := P.a_pos i z hz ![-(P.a i z 0 1), P.a i z 0 0]
        (by intro h; have := congrFun h 1; simp at this; linarith)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [P.a_symm i z 1 0] at this
      have : 0 < P.a i z 0 0 * (P.a i z 0 0 * P.a i z 1 1 - P.a i z 0 1 ^ 2) := by
        nlinarith
      exact pos_of_mul_pos_right this h0.le
    set c : R2 → ℝ := fun z => (P.a i z 0 0 * P.a i z 1 1 - P.a i z 0 1 ^ 2) /
      (P.a i z 0 0 + P.a i z 1 1) with hc
    have hcc : ContinuousOn c (Kc A i) := by
      have ha := fun j l => (P.a_smooth i j l).continuousOn.mono (Kc_sub A i)
      apply ContinuousOn.div₀
      · exact ((ha 0 0).fun_mul (ha 1 1)).fun_sub ((ha 0 1).pow 2)
      · exact (ha 0 0).fun_add (ha 1 1)
      · intro z hz
        have := pos00 z (Kc_sub A i hz); have := pos11 z (Kc_sub A i hz); linarith
    rcases (Kc A i).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by simp [he] at hz⟩
    obtain ⟨z₀, hz₀, hmin⟩ := (Kc_compact A i).exists_isMinOn hne hcc
    have hz₀T := Kc_sub A i hz₀
    refine ⟨c z₀, div_pos (posdet z₀ hz₀T) (by linarith [pos00 z₀ hz₀T, pos11 z₀ hz₀T]), ?_⟩
    intro z hz ξ
    have hzT := Kc_sub A i hz
    have h1 : c z₀ ≤ c z := hmin hz
    have h2 := quad_lower (a12 := P.a i z 0 1) (x := ξ 0) (y := ξ 1) (pos00 z hzT) (pos11 z hzT)
    simp only [Fin.sum_univ_two]
    rw [P.a_symm i z 1 0]
    have h3 : c z₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ c z * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
      gcongr
    calc c z₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ c z * (ξ 0 ^ 2 + ξ 1 ^ 2) := h3
      _ ≤ _ := by simp only [hc]; linarith
  choose lam hlam hl using per
  have hsum : 0 ≤ ∑ i, 1 / lam i := Finset.sum_nonneg fun i _ => (one_div_pos.2 (hlam i)).le
  have hpos : 0 < 1 + ∑ i, 1 / lam i := by linarith
  refine ⟨1 / (1 + ∑ i, 1 / lam i), one_div_pos.2 hpos, fun i z hz ξ => ?_⟩
  refine le_trans ?_ (hl i z hz ξ)
  have hξ : 0 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by positivity
  refine mul_le_mul_of_nonneg_right ?_ hξ
  have h' := hlam i
  have : 1 / lam i ≤ ∑ i, 1 / lam i := Finset.single_le_sum (f := fun i => 1 / lam i)
    (fun i _ => (one_div_pos.2 (hlam i)).le) (Finset.mem_univ i)
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ h'] at this
  nlinarith

/-! ### Weights -/

/-- The weight `σ_i² ρ` on the target of chart `i`, extended by zero. -/
noncomputable def wgt (i : A.ι) (ρ : R2 → ℝ) : R2 → ℝ :=
  (A.ch i).target.indicator (fun z => sh A i z ^ 2 * ρ z)

theorem wgt_eq {i : A.ι} (ρ : R2 → ℝ) {z : R2} (hz : z ∈ (A.ch i).target) :
    wgt A i ρ z = sh A i z ^ 2 * ρ z := by
  simp [wgt, Set.indicator_of_mem hz]

theorem wgt_zero {i : A.ι} (ρ : R2 → ℝ) {z : R2} (hz : z ∉ Kc A i) : wgt A i ρ z = 0 := by
  by_cases hT : z ∈ (A.ch i).target
  · rw [wgt_eq A ρ hT, sh_zero A hT hz]; ring
  · simp [wgt, Set.indicator_of_notMem hT]

theorem wgt_smooth {i : A.ι} {ρ : R2 → ℝ} (hρ : ContDiffOn ℝ ∞ ρ (A.ch i).target) :
    ContDiff ℝ ∞ (wgt A i ρ) := by
  apply contDiff_of_on (A.ch i).open_target (Kc_compact A i).isClosed (Kc_sub A i) _
    (fun z hz => wgt_zero A ρ hz)
  exact (((sh_smooth A i).pow 2).mul hρ).congr fun z hz => wgt_eq A ρ hz

theorem wgt_nonneg {i : A.ι} {ρ : R2 → ℝ} (hρ : ∀ z ∈ (A.ch i).target, 0 ≤ ρ z) (z : R2) :
    0 ≤ wgt A i ρ z := by
  by_cases hT : z ∈ (A.ch i).target
  · rw [wgt_eq A ρ hT]; exact mul_nonneg (sq_nonneg _) (hρ z hT)
  · simp [wgt, Set.indicator_of_notMem hT]

theorem wt_eq_wgt (i : A.ι) : A.wt i = wgt A i (A.dens i) := rfl

theorem integral_eq_wgt (h : M → ℝ) :
    A.integral h = ∑ i, ∫ z, wgt A i (fun _ => 1) z * A.hat i h z := by
  unfold Atlas.integral
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hT : z ∈ (A.ch i).target
  · simp only [Atlas.ext0, Set.indicator_of_mem hT, wgt_eq A _ hT]
    simp [sh, Atlas.hat]
  · simp [Atlas.ext0, wgt, Set.indicator_of_notMem hT]

/-! ### Low-order bounds from the energy -/

theorem low_bound (s m₀ : ℕ) (hs : s + 2 ≤ m₀) (R : ℝ) : ∃ L, 0 ≤ L ∧ ∀ u : M → ℝ,
    A.Smooth u → A.energy m₀ u ≤ R → ∀ i, ∀ z ∈ Kc A i, ∀ j ≤ s, nD j (A.hat i u) z ≤ L := by
  have hC := fun j => sup_deriv_le_energy A j
  choose C hC using hC
  refine ⟨∑ j ∈ Finset.range (s + 1), |C j| * Real.sqrt (max R 0), by positivity, ?_⟩
  intro u hu hR i z hz j hj
  obtain ⟨x, hx, rfl⟩ := hz
  have h1 := hC j u hu i x hx
  have h2 : A.energy (j + 2) u ≤ max R 0 :=
    ((energy_mono A (by omega) u hu).trans hR).trans (le_max_left _ _)
  have h3 : Real.sqrt (A.energy (j + 2) u) ≤ Real.sqrt (max R 0) := Real.sqrt_le_sqrt h2
  have h4 : nD j (A.hat i u) (A.ch i x) ≤ |C j| * Real.sqrt (max R 0) := by
    refine h1.trans ?_
    calc C j * Real.sqrt (A.energy (j + 2) u) ≤ |C j| * Real.sqrt (A.energy (j + 2) u) := by
          gcongr; exact le_abs_self _
      _ ≤ |C j| * Real.sqrt (max R 0) := by gcongr
  refine h4.trans ?_
  exact Finset.single_le_sum (f := fun j => |C j| * Real.sqrt (max R 0))
    (fun j _ => by positivity) (Finset.mem_range.2 (by omega))

/-! ### Simple pointwise calculus -/

theorem abs_pd_le (v : R2) (X : R2 → ℝ) (z : R2) : |pd v X z| ≤ ‖v‖ * nD 1 X z := by
  have h := (fderiv ℝ X z).le_opNorm v
  have e : ‖fderiv ℝ X z‖ = nD 1 X z := by
    rw [nD, ← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
  rw [e, mul_comm] at h
  simpa [pd, Real.norm_eq_abs] using h

theorem abs_pd_eb_le (j : Fin 2) (X : R2 → ℝ) (z : R2) : |pd (eb j) X z| ≤ nD 1 X z := by
  have := abs_pd_le (eb j) X z
  rwa [norm_eb, one_mul] at this

theorem pd_mul {f g : R2 → ℝ} {z : R2} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : R2) :
    pd v (fun y => f y * g y) z = pd v f z * g z + f z * pd v g z := by
  simp only [pd]
  rw [fderiv_fun_mul hf hg]
  simp [smul_eq_mul]
  ring

theorem pd_sub {f g : R2 → ℝ} {z : R2} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : R2) :
    pd v (fun y => f y - g y) z = pd v f z - pd v g z := by
  simp only [pd]
  rw [fderiv_fun_sub hf hg]
  simp

theorem pd_congr {f g : R2 → ℝ} {z : R2} (h : f =ᶠ[𝓝 z] g) (v : R2) : pd v f z = pd v g z := by
  simp only [pd]; rw [h.fderiv_eq]

theorem pd_zero_of_not_mem {K : Set R2} (hK : IsClosed K) {h : R2 → ℝ}
    (h0 : ∀ z, z ∉ K → h z = 0) {z : R2} (hz : z ∉ K) (v : R2) : pd v h z = 0 := by
  simp [pd, fderiv_zero_of_not_mem hK h0 hz]

theorem abs_exp_sub_exp_le {x y L : ℝ} (hx : |x| ≤ L) (hy : |y| ≤ L) :
    |Real.exp (-2 * x) - Real.exp (-2 * y)| ≤ 2 * Real.exp (2 * L) * |x - y| := by
  rcases le_total x y with h | h
  · -- exp(-2x) ≥ exp(-2y)
    have h1 : Real.exp (-2 * y) ≤ Real.exp (-2 * x) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have h2 : Real.exp (-2 * x) - Real.exp (-2 * y) ≤ Real.exp (-2 * x) * (2 * (y - x)) := by
      have := Real.add_one_le_exp (-2 * (y - x))
      have e : Real.exp (-2 * y) = Real.exp (-2 * x) * Real.exp (-2 * (y - x)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      have := Real.exp_pos (-2 * x)
      nlinarith
    have h3 : Real.exp (-2 * x) ≤ Real.exp (2 * L) := Real.exp_le_exp.2 (by
      have := neg_abs_le x; linarith)
    nlinarith
  · have h1 : Real.exp (-2 * x) ≤ Real.exp (-2 * y) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    have h2 : Real.exp (-2 * y) - Real.exp (-2 * x) ≤ Real.exp (-2 * y) * (2 * (x - y)) := by
      have := Real.add_one_le_exp (-2 * (x - y))
      have e : Real.exp (-2 * x) = Real.exp (-2 * y) * Real.exp (-2 * (x - y)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      have := Real.exp_pos (-2 * y)
      nlinarith
    have h3 : Real.exp (-2 * y) ≤ Real.exp (2 * L) := Real.exp_le_exp.2 (by
      have := neg_abs_le y; linarith)
    nlinarith

end B1
end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
