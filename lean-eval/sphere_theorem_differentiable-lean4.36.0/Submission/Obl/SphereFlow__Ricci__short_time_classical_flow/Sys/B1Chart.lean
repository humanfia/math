import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1Tame
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Interface
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Integral
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreA

/-!
# Chart-level facts for the energy inequality of systems (layer B1)

Port of o071's `An/CoreB1Chart.lean` to `Rn d` and to the vector operator `QOp`.

* Generic: `fin_bound` (a finite family of monotone bounds has a common bound), `bound_on`
  (derivatives of a smooth function are bounded on a compact set), `ellip_of` (uniform
  ellipticity on `K × {|U| ≤ L}` of a continuous, pointwise positive definite matrix function).
* Charts and partition functions: `Kc A i = ch i '' tsupport (σ i)` (compact, inside the chart
  target), `sig_zero_of`, `sh A i` (= `σ i` read in chart `i`), `smooth_cont`, `smooth_sub`,
  `smooth_of_supp`, the localized derivatives `dpart_eq`, `dpart_hat`, `dpart_cont`,
  `dpart_smooth`, `hat_sub`.
* The operator in a chart (`Ff` is defined in `B1Tame`):
  - `coef_ok P i : CoefOK (A.ch i).target (P.a i) (P.b i)`;
  - `loc_eq_Ff : x ∈ (A.ch i).source →
      P.loc i u α x = Ff (P.a i) (P.b i) (fun β => A.hat i (u β)) α (A.ch i x)` (bridging lemma),
    `loc_chart` (same at `x = (A.ch i).symm z`);
  - `op_eq_loc (hP : P.Compatible) (hu : ∀ β, A.Smooth (u β)) : x ∈ (A.ch i).source →
      P.op u α x = P.loc i u α x`;
  - `op_chart : z ∈ (A.ch i).target →
      A.hat i (P.op u α) z = Ff (P.a i) (P.b i) (fun β => A.hat i (u β)) α z`;
  - `op_chart_ev`: the same as an eventual equality near `z` (for `hs2_congr`, `dw_congr`);
  - `op_smooth : A.Smooth (P.op u α)`, `op_cont`.
* Chart-uniform versions of the bounds of `B1Tame` (constants independent of the chart `i`):
  `F_bound_chart`, `R_bound_chart`, `Fdiff_pt_chart`, `Fdiff_pt_nD_chart`, `Fdiff_full_chart`,
  `coef_tame_chart`, `coef_bd_chart`, all for `z ∈ Kc A i` and `V` smooth on `(A.ch i).target`.
  Typical use for a tuple `u` with `hu : ∀ β, A.Smooth (u β)`: take
  `V := fun β => A.hat i (u β)` (smooth by `fun β => hu β i`), get `∑ β, Sd s (V β) z ≤ L` from
  `vlow_bound`, and rewrite `A.hat i (P.op u α)` near `z` by `op_chart_ev` together with
  `nD_congr`, `dw_congr` or `hs2_congr`. For the integration by parts (`B1Ibp.ell_ibp`) use the
  coefficient `fun c e => Aco (P.a i) V c e` (smooth by `Aco_smooth (coef_ok A P i)`), whose
  derivatives are bounded by `coef_tame_chart`.
* `ellip P L : ∃ lam > 0, ∀ i, ∀ z ∈ Kc A i, ∀ U, (∀ β, |U β| ≤ L) → ∀ ξ : Fin d → ℝ,
    lam * ∑ c, ξ c ^ 2 ≤ ∑ c, ∑ e, P.a i z U c e * ξ c * ξ e`.
* Weights: `wgt A i ρ` (= `σ_i² ρ` on the target, `0` outside), `wgt_eq`, `wgt_zero`, `wgt_smooth`,
  `wgt_nonneg`, `wt_eq_wgt`, `integral_eq_wgt`; for `A.wt i = wgt A i (A.dens i)`: `wt_eq'`,
  `wt_smooth'`, `wt_cont`, `wt_nonneg'`, `wt_zero'` (outside `Kc A i`), `wt_integrable`, and
  `dens_lower : ∃ d₀ > 0, ∀ i, ∀ z ∈ Kc A i, d₀ ≤ A.dens i z`.
* Low-order bounds from the energy (`Sys/CoreA.sup_deriv_le_energy`):
  `low_bound hd s m₀ (hs : s + d ≤ m₀) R : ∃ L ≥ 0, ∀ u, A.Smooth u → A.energy m₀ u ≤ R →
    ∀ i, ∀ z ∈ Kc A i, ∀ j ≤ s, nD j (A.hat i u) z ≤ L`, and the vector version
  `vlow_bound`: `∑ β, A.energy m₀ (u β) ≤ R → ∑ β, Sd s (A.hat i (u β)) z ≤ L` on `Kc A i`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
set_option linter.unusedSectionVars false

namespace B1

variable {d : ℕ}

/-- A finite family of monotone bounds has a common bound. -/
theorem fin_bound {ι : Type*} [Fintype ι] (P : ι → ℝ → Prop)
    (hmono : ∀ i B B', B ≤ B' → P i B → P i B') (h : ∀ i, ∃ B, P i B) :
    ∃ B, 0 ≤ B ∧ ∀ i, P i B := by
  choose B hB using h
  refine ⟨∑ i, |B i|, Finset.sum_nonneg (fun i _ => abs_nonneg _),
    fun i => hmono i _ _ ?_ (hB i)⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i))

theorem nD_continuousOn {T : Set (Rn d)} (hT : IsOpen T) {g : Rn d → ℝ}
    (hg : ContDiffOn ℝ ∞ g T) (m : ℕ) : ContinuousOn (fun z => nD m g z) T := by
  have h1 := hg.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top)
    hT.uniqueDiffOn
  have h2 : ContinuousOn (iteratedFDeriv ℝ m g) T :=
    h1.congr fun z hz => (iteratedFDerivWithin_of_isOpen m hT hz).symm
  exact h2.norm

theorem bound_on {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g T) (N : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ z ∈ K, ∀ m ≤ N, nD m g z ≤ B := by
  have hc : ContinuousOn (fun z => Sd N g z) K := by
    apply ContinuousOn.mono _ hKT
    unfold Sd
    exact continuousOn_finsetSum _ fun m _ => nD_continuousOn hT hg m
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun z hz m hm => ?_⟩
  have := hC z hz
  rw [Real.norm_eq_abs] at this
  exact (nD_le_Sd hm g z).trans ((le_abs_self _).trans (this.trans (le_max_left _ _)))

/-! ### Ellipticity -/

theorem sum_sq_pos {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) : 0 < ∑ c, ξ c ^ 2 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hξ
  have hc' : ξ c ≠ 0 := hc
  exact lt_of_lt_of_le (by positivity : 0 < ξ c ^ 2)
    (Finset.single_le_sum (f := fun c => ξ c ^ 2) (fun c _ => sq_nonneg (ξ c)) (Finset.mem_univ c))

/-- Uniform ellipticity on `K × {|U| ≤ L}` of a continuous matrix function which is positive
definite at every point of `T ⊇ K`. -/
theorem ellip_of {N : ℕ} {T K : Set (Rn d)} (hK : IsCompact K) (hKT : K ⊆ T)
    {a : Rn d → (Fin N → ℝ) → Fin d → Fin d → ℝ}
    (ha : ∀ c e, ContinuousOn (fun p : Rn d × (Fin N → ℝ) => a p.1 p.2 c e) (T ×ˢ univ))
    (hpos : ∀ z ∈ T, ∀ (U : Fin N → ℝ) (ξ : Fin d → ℝ), ξ ≠ 0 →
      0 < ∑ c, ∑ e, a z U c e * ξ c * ξ e)
    (L : ℝ) :
    ∃ lam > 0, ∀ z ∈ K, ∀ U : Fin N → ℝ, (∀ β, |U β| ≤ L) → ∀ ξ : Fin d → ℝ,
      lam * ∑ c, ξ c ^ 2 ≤ ∑ c, ∑ e, a z U c e * ξ c * ξ e := by
  set S : Set (Fin d → ℝ) := {ξ | ∑ c, ξ c ^ 2 = 1} with hSdef
  have hS : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq (by fun_prop) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun ξ hξ => ?_⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro c
      have h1 : ξ c ^ 2 ≤ 1 := by
        have := Finset.single_le_sum (f := fun c => ξ c ^ 2) (fun c _ => sq_nonneg (ξ c))
          (Finset.mem_univ c)
        rw [show (∑ c, ξ c ^ 2) = 1 from hξ] at this
        exact this
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (ξ c), sq_abs (ξ c)]
  set Q : Set ((Rn d × (Fin N → ℝ)) × (Fin d → ℝ)) :=
    (K ×ˢ Metric.closedBall (0 : Fin N → ℝ) |L|) ×ˢ S with hQdef
  have hQ : IsCompact Q := (hK.prod (isCompact_closedBall _ _)).prod hS
  set f : (Rn d × (Fin N → ℝ)) × (Fin d → ℝ) → ℝ :=
    fun q => ∑ c, ∑ e, a q.1.1 q.1.2 c e * q.2 c * q.2 e with hfdef
  have hf : ContinuousOn f Q := by
    have hac : ∀ c e, ContinuousOn
        (fun q : (Rn d × (Fin N → ℝ)) × (Fin d → ℝ) => a q.1.1 q.1.2 c e) Q := fun c e =>
      (ha c e).comp continuousOn_fst (fun q hq => ⟨hKT hq.1.1, mem_univ _⟩)
    exact continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun e _ =>
      ((hac c e).mul ((continuous_apply c).comp continuous_snd).continuousOn).mul
        ((continuous_apply e).comp continuous_snd).continuousOn
  -- normalization of a nonzero vector
  have hnorm : ∀ z U (ξ : Fin d → ℝ), ξ ≠ 0 → ∃ η ∈ S, ∑ c, ∑ e, a z U c e * ξ c * ξ e =
      (∑ c, ξ c ^ 2) * ∑ c, ∑ e, a z U c e * η c * η e := by
    intro z U ξ hξ
    have hpos := sum_sq_pos hξ
    set r := Real.sqrt (∑ c, ξ c ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hpos
    have hr2 : r ^ 2 = ∑ c, ξ c ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨fun c => ξ c / r, ?_, ?_⟩
    · show ∑ c, (ξ c / r) ^ 2 = 1
      simp only [div_pow]
      rw [← Finset.sum_div, ← hr2]
      exact div_self (by positivity)
    · rw [← hr2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      field_simp
  rcases Q.eq_empty_or_nonempty with hQe | hQne
  · refine ⟨1, one_pos, fun z hz U hU ξ => ?_⟩
    by_cases hξ : ξ = 0
    · simp [hξ]
    · exfalso
      obtain ⟨η, hη, -⟩ := hnorm z U ξ hξ
      have hmem : ((z, U), η) ∈ Q := ⟨⟨hz, mem_closedBall_of_abs_le hU⟩, hη⟩
      rw [hQe] at hmem
      exact hmem
  · obtain ⟨q₀, hq₀, hmin⟩ := hQ.exists_isMinOn hQne hf
    have hq₀ne : q₀.2 ≠ 0 := by
      intro h
      have h1 : ∑ c, q₀.2 c ^ 2 = 1 := hq₀.2
      simp [h] at h1
    have hlam : 0 < f q₀ := hpos _ (hKT hq₀.1.1) _ _ hq₀ne
    refine ⟨f q₀, hlam, fun z hz U hU ξ => ?_⟩
    by_cases hξ : ξ = 0
    · simp [hξ]
    · obtain ⟨η, hη, heq⟩ := hnorm z U ξ hξ
      have hmem : ((z, U), η) ∈ Q := ⟨⟨hz, mem_closedBall_of_abs_le hU⟩, hη⟩
      have h1 : f q₀ ≤ f ((z, U), η) := hmin hmem
      rw [heq]
      have h2 : 0 ≤ ∑ c, ξ c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
      calc f q₀ * ∑ c, ξ c ^ 2 ≤ f ((z, U), η) * ∑ c, ξ c ^ 2 :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = (∑ c, ξ c ^ 2) * ∑ c, ∑ e, a z U c e * η c * η e := by rw [mul_comm]

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

/-! ### Charts and partition functions -/

/-- The image in chart `i` of the support of `σ i`. -/
def Kc (i : A.ι) : Set (Rn d) := (A.ch i) '' tsupport (A.σ i)

theorem Kc_sub (i : A.ι) : Kc A i ⊆ (A.ch i).target := by
  rintro _ ⟨x, hx, rfl⟩
  exact (A.ch i).map_source (A.σ_supp i hx)

theorem Kc_compact (i : A.ι) : IsCompact (Kc A i) :=
  ((isClosed_tsupport _).isCompact).image_of_continuousOn
    ((A.ch i).continuousOn.mono (A.σ_supp i))

theorem sig_zero_of {i : A.ι} {x : M} (hx : x ∉ tsupport (A.σ i)) : A.σ i x = 0 :=
  image_eq_zero_of_notMem_tsupport hx

theorem sig_hat_zero {i : A.ι} {z : Rn d} (hz : z ∈ (A.ch i).target) (hK : z ∉ Kc A i) :
    A.σ i ((A.ch i).symm z) = 0 := by
  apply sig_zero_of
  intro h
  exact hK ⟨_, h, (A.ch i).right_inv hz⟩

theorem mem_Kc {i : A.ι} {x : M} (hx : x ∈ tsupport (A.σ i)) : A.ch i x ∈ Kc A i :=
  ⟨x, hx, rfl⟩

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

theorem hat_contDiffAt {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) {z : Rn d}
    (hz : z ∈ (A.ch i).target) : ContDiffAt ℝ ∞ (A.hat i f) z :=
  (hf i).contDiffAt ((A.ch i).open_target.mem_nhds hz)

theorem hat_sub (i : A.ι) (u v : M → ℝ) :
    A.hat i (u - v) = fun y => A.hat i u y - A.hat i v y := rfl

/-- The partition function read in its own chart. -/
noncomputable def sh (i : A.ι) : Rn d → ℝ := A.hat i (A.σ i)

theorem sh_smooth (i : A.ι) : ContDiffOn ℝ ∞ (sh A i) (A.ch i).target := A.σ_smooth i i

theorem sh_zero {i : A.ι} {z : Rn d} (hz : z ∈ (A.ch i).target) (hK : z ∉ Kc A i) :
    sh A i z = 0 := sig_hat_zero A hz hK

theorem sh_sq_le_one (i : A.ι) (z : Rn d) : sh A i z ^ 2 ≤ 1 := by
  have h := A.σ_sum ((A.ch i).symm z)
  have : A.σ i ((A.ch i).symm z) ^ 2 ≤ ∑ l, A.σ l ((A.ch i).symm z) ^ 2 :=
    Finset.single_le_sum (f := fun l => A.σ l ((A.ch i).symm z) ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ i)
  simp only [sh, Atlas.hat, Function.comp]
  linarith

theorem sh_abs_le_one (i : A.ι) (z : Rn d) : |sh A i z| ≤ 1 := by
  have h := sh_sq_le_one A i z
  rw [← sq_abs] at h
  nlinarith [abs_nonneg (sh A i z)]

/-- A function supported in the source of chart `i` and smooth in that chart is smooth. -/
theorem smooth_of_supp (i : A.ι) (h : M → ℝ) (hs : tsupport h ⊆ (A.ch i).source)
    (hh : ContDiffOn ℝ ∞ (A.hat i h) (A.ch i).target) : A.Smooth h := by
  intro l z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hzi : (A.ch l).symm z ∈ (A.ch i).source
  · have hO : IsOpen ((A.ch l).target ∩ (A.ch l).symm ⁻¹' (A.ch i).source) :=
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

theorem dpart_eq (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) (f : M → ℝ) (x : M) :
    A.dpart i wd f x = A.σ i x * dw wd (A.hat i f) (A.ch i x) := rfl

theorem dpart_zero_of {i : A.ι} {j : ℕ} (wd : Fin j → Fin d) (f : M → ℝ) {x : M}
    (hx : x ∉ tsupport (A.σ i)) : A.dpart i wd f x = 0 := by
  rw [dpart_eq, sig_zero_of A hx, zero_mul]

theorem dpart_hat {i : A.ι} {j : ℕ} (wd : Fin j → Fin d) (f : M → ℝ) {z : Rn d}
    (hz : z ∈ (A.ch i).target) :
    A.dpart i wd f ((A.ch i).symm z) = sh A i z * dw wd (A.hat i f) z := by
  rw [dpart_eq, (A.ch i).right_inv hz]; rfl

theorem tsupport_dpart (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) (f : M → ℝ) :
    tsupport (A.dpart i wd f) ⊆ tsupport (A.σ i) :=
  closure_minimal (fun x hx => subset_tsupport _ fun h => hx (by rw [dpart_eq, h, zero_mul]))
    (isClosed_tsupport _)

theorem dpart_cont {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) :
    Continuous (A.dpart i wd f) := by
  apply ContinuousOn.continuous_of_tsupport_subset _ (A.ch i).open_source
    ((tsupport_dpart A i wd f).trans (A.σ_supp i))
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt (dw wd (A.hat i f)) (A.ch i x) :=
    ((dw_contDiffOn (A.ch i).open_target (hf i) wd).continuousOn).continuousAt
      ((A.ch i).open_target.mem_nhds ((A.ch i).map_source hx))
  exact (sig_cont A i).continuousAt.mul (h1.comp ((A.ch i).continuousAt hx))

theorem dpart_smooth {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) :
    A.Smooth (A.dpart i wd f) := by
  apply smooth_of_supp A i _ ((tsupport_dpart A i wd f).trans (A.σ_supp i))
  have h : ContDiffOn ℝ ∞ (fun z => sh A i z * dw wd (A.hat i f) z) (A.ch i).target :=
    (sh_smooth A i).mul (dw_contDiffOn (A.ch i).open_target (hf i) wd)
  refine h.congr fun z hz => ?_
  simp only [Atlas.hat, Function.comp]
  exact dpart_hat A wd f hz

/-! ### The operator in a chart -/

variable {N : ℕ}

theorem coef_ok (P : QOp A N) (i : A.ι) : CoefOK (A.ch i).target (P.a i) (P.b i) :=
  ⟨P.a_smooth i, P.b_smooth i⟩

/-- **Bridging lemma**: the chart expression `QOp.loc` is `Ff` of the chart representations. -/
theorem loc_eq_Ff (P : QOp A N) (i : A.ι) (u : Fin N → M → ℝ) (α : Fin N) {x : M}
    (hx : x ∈ (A.ch i).source) :
    P.loc i u α x = Ff (P.a i) (P.b i) (fun β => A.hat i (u β)) α (A.ch i x) := by
  have e : (fun β => u β x) = fun β => A.hat i (u β) (A.ch i x) := by
    funext β
    simp [Atlas.hat, (A.ch i).left_inv hx]
  simp only [QOp.loc, Ff]
  rw [e]

theorem loc_chart (P : QOp A N) (i : A.ι) (u : Fin N → M → ℝ) (α : Fin N) {z : Rn d}
    (hz : z ∈ (A.ch i).target) :
    P.loc i u α ((A.ch i).symm z) = Ff (P.a i) (P.b i) (fun β => A.hat i (u β)) α z := by
  rw [loc_eq_Ff A P i u α ((A.ch i).map_target hz), (A.ch i).right_inv hz]

/-- With compatible chart expressions, the glued operator agrees with every chart expression. -/
theorem op_eq_loc (P : QOp A N) (hP : P.Compatible) {u : Fin N → M → ℝ}
    (hu : ∀ β, A.Smooth (u β)) (i : A.ι) (α : Fin N) {x : M} (hx : x ∈ (A.ch i).source) :
    P.op u α x = P.loc i u α x := by
  unfold QOp.op
  have key : ∀ l, A.σ l x ^ 2 * P.loc l u α x = A.σ l x ^ 2 * P.loc i u α x := by
    intro l
    by_cases hl : x ∈ (A.ch l).source
    · rw [hP u hu l i x ⟨hl, hx⟩ α]
    · have : A.σ l x = 0 := sig_zero_of A (fun h => hl (A.σ_supp l h))
      simp [this]
  rw [Finset.sum_congr rfl (fun l _ => key l), ← Finset.sum_mul, A.σ_sum, one_mul]

/-- The glued operator read in a chart. -/
theorem op_chart (P : QOp A N) (hP : P.Compatible) {u : Fin N → M → ℝ}
    (hu : ∀ β, A.Smooth (u β)) (i : A.ι) (α : Fin N) {z : Rn d} (hz : z ∈ (A.ch i).target) :
    A.hat i (P.op u α) z = Ff (P.a i) (P.b i) (fun β => A.hat i (u β)) α z := by
  simp only [Atlas.hat, Function.comp]
  rw [op_eq_loc A P hP hu i α ((A.ch i).map_target hz)]
  exact loc_chart A P i u α hz

/-- The glued operator read in a chart, near a point of the target. -/
theorem op_chart_ev (P : QOp A N) (hP : P.Compatible) {u : Fin N → M → ℝ}
    (hu : ∀ β, A.Smooth (u β)) (i : A.ι) (α : Fin N) {z : Rn d} (hz : z ∈ (A.ch i).target) :
    A.hat i (P.op u α) =ᶠ[𝓝 z] Ff (P.a i) (P.b i) (fun β => A.hat i (u β)) α := by
  filter_upwards [(A.ch i).open_target.mem_nhds hz] with y hy
  exact op_chart A P hP hu i α hy

theorem op_smooth (P : QOp A N) (hP : P.Compatible) {u : Fin N → M → ℝ}
    (hu : ∀ β, A.Smooth (u β)) (α : Fin N) : A.Smooth (P.op u α) := by
  intro i
  exact (Ff_contDiffOn (A.ch i).open_target (coef_ok A P i) (fun β => hu β i) α).congr
    fun z hz => op_chart A P hP hu i α hz

theorem op_cont (P : QOp A N) (hP : P.Compatible) {u : Fin N → M → ℝ}
    (hu : ∀ β, A.Smooth (u β)) (α : Fin N) : Continuous (P.op u α) :=
  smooth_cont A (op_smooth A P hP hu α)

/-! ### Chart-uniform bounds -/

/-- `F_bound`, uniformly in the charts. -/
theorem F_bound_chart (P : QOp A N) (s : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ V : Fin N → Rn d → ℝ,
      (∀ β, ContDiffOn ℝ ∞ (V β) (A.ch i).target) →
      ∀ z ∈ Kc A i, ∑ β, Sd s (V β) z ≤ L → ∀ α m, m + 1 ≤ 2 * s →
      nD m (Ff (P.a i) (P.b i) V α) z ≤ C * (1 + ∑ β, Sd (m + 2) (V β) z) := by
  choose C hC0 hC using fun i =>
    F_bound (A.ch i).open_target (Kc_compact A i) (Kc_sub A i) (coef_ok A P i) s L
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i,
    fun i V hV z hz hlow α m hm => (hC i V hV z hz hlow α m hm).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i))
    (by have := SdV_nonneg (m + 2) V z; linarith)

/-- `R_bound`, uniformly in the charts. -/
theorem R_bound_chart (P : QOp A N) (s : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ V : Fin N → Rn d → ℝ,
      (∀ β, ContDiffOn ℝ ∞ (V β) (A.ch i).target) →
      ∀ z ∈ Kc A i, ∑ β, Sd s (V β) z ≤ L → ∀ α (n : ℕ) (w : Fin n → Fin d), n + 1 ≤ 2 * s →
      |dw w (Ff (P.a i) (P.b i) V α) z -
        ∑ c, ∑ e, P.a i z (fun β => V β z) c e * pd (eb c) (pd (eb e) (dw w (V α))) z| ≤
        C * (1 + ∑ β, Sd (n + 1) (V β) z) := by
  choose C hC0 hC using fun i =>
    R_bound (A.ch i).open_target (Kc_compact A i) (Kc_sub A i) (coef_ok A P i) s L
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i,
    fun i V hV z hz hlow α n w hn => (hC i V hV z hz hlow α n w hn).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i))
    (by have := SdV_nonneg (n + 1) V z; linarith)

/-- `Fdiff_pt`, uniformly in the charts. -/
theorem Fdiff_pt_chart (P : QOp A N) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ V W : Fin N → Rn d → ℝ,
      (∀ β, ContDiffOn ℝ ∞ (V β) (A.ch i).target) →
      (∀ β, ContDiffOn ℝ ∞ (W β) (A.ch i).target) → ∀ z ∈ Kc A i,
      ∑ β, Sd 2 (V β) z ≤ L → ∑ β, Sd 2 (W β) z ≤ L → ∀ α,
      |Ff (P.a i) (P.b i) V α z - Ff (P.a i) (P.b i) W α z -
        ∑ c, ∑ e, P.a i z (fun β => V β z) c e *
          pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z| ≤
        C * ∑ β, (|V β z - W β z| + ∑ c, |pd (eb c) (fun y => V β y - W β y) z|) := by
  choose C hC0 hC using fun i =>
    Fdiff_pt (A.ch i).open_target (Kc_compact A i) (Kc_sub A i) (coef_ok A P i) L
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i,
    fun i V W hV hW z hz hVl hWl α => (hC i V W hV hW z hz hVl hWl α).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i))
    (Finset.sum_nonneg fun β _ =>
      add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun c _ => abs_nonneg _))

/-- `Fdiff_pt_nD`, uniformly in the charts. -/
theorem Fdiff_pt_nD_chart (P : QOp A N) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ V W : Fin N → Rn d → ℝ,
      (∀ β, ContDiffOn ℝ ∞ (V β) (A.ch i).target) →
      (∀ β, ContDiffOn ℝ ∞ (W β) (A.ch i).target) → ∀ z ∈ Kc A i,
      ∑ β, Sd 2 (V β) z ≤ L → ∑ β, Sd 2 (W β) z ≤ L → ∀ α,
      |Ff (P.a i) (P.b i) V α z - Ff (P.a i) (P.b i) W α z -
        ∑ c, ∑ e, P.a i z (fun β => V β z) c e *
          pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z| ≤
        C * ∑ β, (|V β z - W β z| + nD 1 (fun y => V β y - W β y) z) := by
  choose C hC0 hC using fun i =>
    Fdiff_pt_nD (A.ch i).open_target (Kc_compact A i) (Kc_sub A i) (coef_ok A P i) L
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i,
    fun i V W hV hW z hz hVl hWl α => (hC i V W hV hW z hz hVl hWl α).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i))
    (Finset.sum_nonneg fun β _ => add_nonneg (abs_nonneg _) (nD_nonneg _ _ _))

/-- `Fdiff_full`, uniformly in the charts. -/
theorem Fdiff_full_chart (P : QOp A N) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ V W : Fin N → Rn d → ℝ,
      (∀ β, ContDiffOn ℝ ∞ (V β) (A.ch i).target) →
      (∀ β, ContDiffOn ℝ ∞ (W β) (A.ch i).target) → ∀ z ∈ Kc A i,
      ∑ β, Sd 2 (V β) z ≤ L → ∑ β, Sd 2 (W β) z ≤ L → ∀ α,
      |Ff (P.a i) (P.b i) V α z - Ff (P.a i) (P.b i) W α z| ≤
        C * ∑ β, Sd 2 (fun y => V β y - W β y) z := by
  choose C hC0 hC using fun i =>
    Fdiff_full (A.ch i).open_target (Kc_compact A i) (Kc_sub A i) (coef_ok A P i) L
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i,
    fun i V W hV hW z hz hVl hWl α => (hC i V W hV hW z hz hVl hWl α).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i))
    (SdV_nonneg 2 (fun β y => V β y - W β y) z)

/-- The tame bound for the principal coefficients, uniformly in the charts. -/
theorem coef_tame_chart (P : QOp A N) (s : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ V : Fin N → Rn d → ℝ,
      (∀ β, ContDiffOn ℝ ∞ (V β) (A.ch i).target) →
      ∀ z ∈ Kc A i, ∑ β, Sd s (V β) z ≤ L → ∀ n ≤ 2 * s + 1, ∀ c e,
      nD n (Aco (P.a i) V c e) z ≤ C * (1 + ∑ β, Sd n (V β) z) := by
  choose C hC0 hC using fun i =>
    coef_tame (b := P.b i) (A.ch i).open_target (Kc_compact A i) (Kc_sub A i) (coef_ok A P i) s L
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i,
    fun i V hV z hz hlow n hn c e => (hC i V hV z hz hlow n hn c e).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i))
    (by have := SdV_nonneg n V z; linarith)

/-- A bound for the principal coefficients on `Kc A i × {|U| ≤ L}`, uniformly in the charts. -/
theorem coef_bd_chart (P : QOp A N) (L : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ z ∈ Kc A i, ∀ U : Fin N → ℝ, (∀ β, |U β| ≤ L) → ∀ c e,
      |P.a i z U c e| ≤ B := by
  choose B hB0 hB using fun i =>
    coef_bd (b := P.b i) (Kc_compact A i) (Kc_sub A i) (coef_ok A P i) L
  refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ => hB0 i,
    fun i z hz U hU c e => (hB i z hz U hU c e).trans ?_⟩
  exact Finset.single_le_sum (fun i _ => hB0 i) (Finset.mem_univ i)

/-- **Uniform ellipticity** of the principal part on `Kc A i × {|U| ≤ L}`. -/
theorem ellip (P : QOp A N) (L : ℝ) : ∃ lam > 0, ∀ i, ∀ z ∈ Kc A i, ∀ U : Fin N → ℝ,
    (∀ β, |U β| ≤ L) → ∀ ξ : Fin d → ℝ,
      lam * ∑ c, ξ c ^ 2 ≤ ∑ c, ∑ e, P.a i z U c e * ξ c * ξ e := by
  have per : ∀ i, ∃ lam > 0, ∀ z ∈ Kc A i, ∀ U : Fin N → ℝ, (∀ β, |U β| ≤ L) →
      ∀ ξ : Fin d → ℝ, lam * ∑ c, ξ c ^ 2 ≤ ∑ c, ∑ e, P.a i z U c e * ξ c * ξ e :=
    fun i => ellip_of (Kc_compact A i) (Kc_sub A i)
      (fun c e => (P.a_smooth i c e).continuousOn) (P.a_pos i) L
  choose lam hlam hl using per
  have hsum : 0 ≤ ∑ i, 1 / lam i := Finset.sum_nonneg fun i _ => (one_div_pos.2 (hlam i)).le
  have hpos : 0 < 1 + ∑ i, 1 / lam i := by linarith
  refine ⟨1 / (1 + ∑ i, 1 / lam i), one_div_pos.2 hpos, fun i z hz U hU ξ => ?_⟩
  refine le_trans ?_ (hl i z hz U hU ξ)
  have hξ : 0 ≤ ∑ c, ξ c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ hξ
  have h' := hlam i
  have : 1 / lam i ≤ ∑ i, 1 / lam i := Finset.single_le_sum (f := fun i => 1 / lam i)
    (fun i _ => (one_div_pos.2 (hlam i)).le) (Finset.mem_univ i)
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ h'] at this
  nlinarith

/-! ### Weights -/

/-- The weight `σ_i² ρ` on the target of chart `i`, extended by zero. -/
noncomputable def wgt (i : A.ι) (ρ : Rn d → ℝ) : Rn d → ℝ :=
  (A.ch i).target.indicator (fun z => sh A i z ^ 2 * ρ z)

theorem wgt_eq {i : A.ι} (ρ : Rn d → ℝ) {z : Rn d} (hz : z ∈ (A.ch i).target) :
    wgt A i ρ z = sh A i z ^ 2 * ρ z := by
  simp [wgt, Set.indicator_of_mem hz]

theorem wgt_zero {i : A.ι} (ρ : Rn d → ℝ) {z : Rn d} (hz : z ∉ Kc A i) : wgt A i ρ z = 0 := by
  by_cases hT : z ∈ (A.ch i).target
  · rw [wgt_eq A ρ hT, sh_zero A hT hz]; ring
  · simp [wgt, Set.indicator_of_notMem hT]

theorem wgt_smooth {i : A.ι} {ρ : Rn d → ℝ} (hρ : ContDiffOn ℝ ∞ ρ (A.ch i).target) :
    ContDiff ℝ ∞ (wgt A i ρ) := by
  apply contDiff_of_on (A.ch i).open_target (Kc_compact A i).isClosed (Kc_sub A i) _
    (fun z hz => wgt_zero A ρ hz)
  exact (((sh_smooth A i).pow 2).mul hρ).congr fun z hz => wgt_eq A ρ hz

theorem wgt_nonneg {i : A.ι} {ρ : Rn d → ℝ} (hρ : ∀ z ∈ (A.ch i).target, 0 ≤ ρ z) (z : Rn d) :
    0 ≤ wgt A i ρ z := by
  by_cases hT : z ∈ (A.ch i).target
  · rw [wgt_eq A ρ hT]; exact mul_nonneg (sq_nonneg _) (hρ z hT)
  · simp [wgt, Set.indicator_of_notMem hT]

theorem wt_eq_wgt (i : A.ι) : A.wt i = wgt A i (A.dens i) := rfl

theorem integral_eq_wgt (h : M → ℝ) :
    A.integral h = ∑ i, ∫ z, wgt A i (fun _ => 1) z * A.hat i h z := by
  unfold Atlas.integral
  refine Finset.sum_congr rfl fun i _ =>
    integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hT : z ∈ (A.ch i).target
  · simp only [Atlas.ext0, Set.indicator_of_mem hT, wgt_eq A _ hT]
    simp [sh, Atlas.hat]
  · simp [Atlas.ext0, wgt, Set.indicator_of_notMem hT]

theorem wt_eq' {i : A.ι} {z : Rn d} (hz : z ∈ (A.ch i).target) :
    A.wt i z = sh A i z ^ 2 * A.dens i z := by
  rw [wt_eq_wgt, wgt_eq A _ hz]

theorem wt_smooth' (i : A.ι) : ContDiff ℝ ∞ (A.wt i) := by
  rw [wt_eq_wgt]; exact wgt_smooth A (dens_smooth A i)

theorem wt_cont (i : A.ι) : Continuous (A.wt i) := (wt_smooth' A i).continuous

theorem wt_nonneg' (i : A.ι) (z : Rn d) : 0 ≤ A.wt i z := by
  rw [wt_eq_wgt]; exact wgt_nonneg A (fun z hz => (dens_pos A i z hz).le) z

theorem wt_zero' (i : A.ι) {z : Rn d} (hz : z ∉ Kc A i) : A.wt i z = 0 := by
  rw [wt_eq_wgt]; exact wgt_zero A _ hz

theorem wt_integrable (i : A.ι) : Integrable (A.wt i) :=
  (wt_cont A i).integrable_of_hasCompactSupport
    (hasCompactSupport_of (Kc_compact A i) (fun _ hz => wt_zero' A i hz))

/-- The density is bounded below on the supports of the partition functions. -/
theorem dens_lower : ∃ d₀ > 0, ∀ i, ∀ z ∈ Kc A i, d₀ ≤ A.dens i z := by
  have per : ∀ i, ∃ d > 0, ∀ z ∈ Kc A i, d ≤ A.dens i z := by
    intro i
    rcases (Kc A i).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by simp [he] at hz⟩
    have hc : ContinuousOn (A.dens i) (Kc A i) :=
      (dens_smooth A i).continuousOn.mono (Kc_sub A i)
    obtain ⟨z₀, hz₀, hmin⟩ := (Kc_compact A i).exists_isMinOn hne hc
    exact ⟨A.dens i z₀, dens_pos A i z₀ (Kc_sub A i hz₀), fun z hz => hmin hz⟩
  choose d' hd hl using per
  have hsum : 0 ≤ ∑ i, 1 / d' i := Finset.sum_nonneg fun i _ => (one_div_pos.2 (hd i)).le
  have hpos : 0 < 1 + ∑ i, 1 / d' i := by linarith
  refine ⟨1 / (1 + ∑ i, 1 / d' i), one_div_pos.2 hpos, fun i z hz => le_trans ?_ (hl i z hz)⟩
  have h' := hd i
  have : 1 / d' i ≤ ∑ i, 1 / d' i := Finset.single_le_sum (f := fun i => 1 / d' i)
    (fun i _ => (one_div_pos.2 (hd i)).le) (Finset.mem_univ i)
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ h'] at this
  nlinarith

/-! ### Low-order bounds from the energy -/

theorem low_bound (hd : 0 < d) (s m₀ : ℕ) (hs : s + d ≤ m₀) (R : ℝ) : ∃ L, 0 ≤ L ∧
    ∀ u : M → ℝ, A.Smooth u → A.energy m₀ u ≤ R → ∀ i, ∀ z ∈ Kc A i, ∀ j ≤ s,
      nD j (A.hat i u) z ≤ L := by
  have hC := fun j => sup_deriv_le_energy A hd j
  choose C hC using hC
  refine ⟨∑ j ∈ Finset.range (s + 1), |C j| * Real.sqrt (max R 0), by positivity, ?_⟩
  intro u hu hR i z hz j hj
  obtain ⟨x, hx, rfl⟩ := hz
  have h1 := hC j u hu i x hx
  have h2 : A.energy (j + d) u ≤ max R 0 :=
    ((energy_mono A (by omega) u hu).trans hR).trans (le_max_left _ _)
  have h3 : Real.sqrt (A.energy (j + d) u) ≤ Real.sqrt (max R 0) := Real.sqrt_le_sqrt h2
  have h4 : nD j (A.hat i u) (A.ch i x) ≤ |C j| * Real.sqrt (max R 0) := by
    refine h1.trans ?_
    calc C j * Real.sqrt (A.energy (j + d) u) ≤ |C j| * Real.sqrt (A.energy (j + d) u) := by
          gcongr; exact le_abs_self _
      _ ≤ |C j| * Real.sqrt (max R 0) := by gcongr
  refine h4.trans ?_
  exact Finset.single_le_sum (f := fun j => |C j| * Real.sqrt (max R 0))
    (fun j _ => by positivity) (Finset.mem_range.2 (by omega))

/-- The low-order bound for a tuple, in the form used by the tame estimates. -/
theorem vlow_bound (hd : 0 < d) (s m₀ : ℕ) (hs : s + d ≤ m₀) (R : ℝ) : ∃ L, 0 ≤ L ∧
    ∀ u : Fin N → M → ℝ, (∀ β, A.Smooth (u β)) → ∑ β, A.energy m₀ (u β) ≤ R →
      ∀ i, ∀ z ∈ Kc A i, ∑ β, Sd s (A.hat i (u β)) z ≤ L := by
  obtain ⟨L, hL0, hL⟩ := low_bound A hd s m₀ hs R
  refine ⟨N * ((s + 1) * L), by positivity, ?_⟩
  intro u hu hR i z hz
  have hRβ : ∀ β, A.energy m₀ (u β) ≤ R := fun β =>
    (Finset.single_le_sum (f := fun β => A.energy m₀ (u β))
      (fun β _ => energy_nonneg A m₀ (u β)) (Finset.mem_univ β)).trans hR
  calc ∑ β, Sd s (A.hat i (u β)) z ≤ ∑ _β : Fin N, ((s : ℝ) + 1) * L :=
        Finset.sum_le_sum fun β _ =>
          Sd_le_of_low le_rfl _ z (hL (u β) (hu β) (hRβ β) i z hz)
    _ = N * ((s + 1) * L) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end B1
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
