import Submission.Obl.Clifford__roundCompactness.Extract

/-! Testing continuous limits against the polynomial algebra on the sphere. -/

open Set Filter MeasureTheory CliffordGaussianReturn
open Submission.Lib.CliffordRound Submission.Lib.CliffordSobolev
open Submission.Lib.CliffordRotations
open Submission.Lib.CliffordProfile (dot_left dot_right)
open scoped Topology ContDiff
noncomputable section

namespace Submission.Obl.Clifford__roundCompactness

variable {k : ℕ} {u : ℕ → Fn k} {f g : Fn k}

theorem Moving.bound (h : Moving u f) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ shell k, ‖u i p‖ ≤ C := by
  by_contra! hbad
  have he (j : ℕ) : ∃ i ≥ j, ∃ p ∈ shell k, (j : ℝ) < ‖u i p‖ :=
    frequently_atTop.mp (hbad j) j
  choose s hs x hx hx' using he
  obtain ⟨p,hp,t,ht,ht'⟩ := (shell_compact k).tendsto_subseq hx
  have hs' : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
  have hv := h (s ∘ t) (hs'.comp ht.tendsto_atTop) p hp (x ∘ t) (fun i => hx _) ht'
  obtain ⟨D,hD⟩ := hv.norm.bddAbove_range
  obtain ⟨j,hj⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    ht.tendsto_atTop |>.eventually (eventually_ge_atTop D)).exists
  exact (hj.trans_lt (hx' (t j))).not_ge (hD (mem_range_self j))

theorem projectedContinuous (hf : ContinuousOn f (shell k)) :
    ContinuousOn (f ∘ Angular.proj) (Angular.band (Index k)) := by
  apply hf.comp
  · exact fun x hx => (Angular.proj_smooth (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt
  exact fun _ hx => Angular.proj_mem (zero_lt_one.trans_le hx.1)

theorem Moving.tendstoAvg (h : Moving u f)
    (hu : ∀ᶠ i in atTop, ContinuousOn (u i) (shell k)) :
    Tendsto (fun i => avg (u i)) atTop (𝓝 (avg f)) := by
  obtain ⟨C,hC⟩ := h.bound
  have hk := Angular.band_compact (ι := Index k)
  unfold avg
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (continuousOn_const.integrableOn_compact hk) ?_
  · exact hu.mono fun i hi =>
      ((projectedContinuous hi).integrableOn_compact hk).aestronglyMeasurable
  · filter_upwards [hC] with i hi
    filter_upwards [ae_restrict_mem hk.measurableSet] with p hp
    exact hi _ (Angular.proj_mem (zero_lt_one.trans_le hp.1))
  · filter_upwards [ae_restrict_mem hk.measurableSet] with p hp
    exact h.atPoint _ (Angular.proj_mem (zero_lt_one.trans_le hp.1))

/-- Polynomial approximations may be evaluated at moving points. -/
theorem approximate (hf : ContinuousOn f (shell k)) :
    ∃ P : ℕ → MvPolynomial (Index k) ℝ, Moving (fun i => polynomial (P i)) f := by
  let : CompactSpace (shell k) := isCompact_iff_compactSpace.mp (shell_compact k)
  let X (j : Index k) : C(shell k,ℝ) :=
    ⟨fun p => p.val j, (continuous_apply j).comp continuous_subtype_val⟩
  let A : MvPolynomial (Index k) ℝ →ₐ[ℝ] C(shell k,ℝ) := MvPolynomial.aeval X
  have eval (P : MvPolynomial (Index k) ℝ) (x : shell k) : A P x = polynomial P x.val := by
    change ((ContinuousMap.evalAlgHom ℝ ℝ x).comp (MvPolynomial.aeval X)) P = _
    rw [MvPolynomial.comp_aeval, MvPolynomial.aeval_eq_eval]
    rfl
  have hsep : A.range.SeparatesPoints := by
    intro x y hne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (show x.val ≠ y.val from mt Subtype.ext hne)
    exact ⟨X j, ⟨X j, ⟨MvPolynomial.X j, MvPolynomial.aeval_X X j⟩, rfl⟩, hj⟩
  let F : C(shell k,ℝ) := ⟨fun p => f p.val, hf.domRestrict⟩
  have hd : F ∈ closure (A.range : Set C(shell k,ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A.range hsep F
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff_seq_limit.mp hd
  choose P hP using (show ∀ i, ∃ P, A P = q i from hq)
  refine ⟨P, fun s hs p hp x hx hx' => ?_⟩
  have ht : Tendsto (fun i => (⟨x i,hx i⟩ : shell k)) atTop (𝓝 ⟨p,hp⟩) :=
    tendsto_subtype_rng.mpr hx'
  apply ((hq'.comp hs).eval ht).congr'
  exact Eventually.of_forall fun i => by
    dsimp only [Function.comp_apply]
    rw [← hP, eval]

/-- Test zero energy in the interior of the band. Every direction is
represented there, so continuity gives pointwise vanishing. -/
theorem zeroOfSquare (hf : ContinuousOn f (shell k)) (hz : avg (f * f) = 0)
    (p : Pt k) (hp : p ∈ shell k) : f p = 0 := by
  let S := Angular.band (Index k)
  let F : Fn k := (f * f) ∘ Angular.proj
  have hc : ContinuousOn F S := projectedContinuous (hf.mul hf)
  have hi : IntegrableOn F S := hc.integrableOn_compact Angular.band_compact
  have hae : F =ᵐ[volume.restrict S] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _) hi).mp hz
  have he : EqOn F 0 (interior S) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset hae)
      isOpen_interior (hc.mono interior_subset) continuousOn_const
  let y := Real.sqrt (3/2) • p
  have hy : dot y y = 3/2 := by
    change dot p p = 1 at hp
    unfold y
    rw [dot_left,dot_right,hp,mul_one,← sq,Real.sq_sqrt (by norm_num)]
  have hym : y ∈ interior S := by
    apply mem_interior_iff_mem_nhds.mpr
    exact Angular.dotCont.continuous.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (by rw [hy]; norm_num) (by rw [hy]; norm_num))
  have hpy : Angular.proj y = p := by
    rw [Angular.proj,hy]
    exact inv_smul_smul₀ (by positivity) p
  have hv : f (Angular.proj y) * f (Angular.proj y) = 0 := he hym
  rwa [hpy, mul_self_eq_zero] at hv

theorem Moving.vanish {n : ℕ → ℕ} (h : Moving u f) (hf : ContinuousOn f (shell k))
    (hu : ∀ᶠ i in atTop, ContinuousOn (u i) (shell k))
    (hn : Tendsto n atTop atTop) (ho : ∀ᶠ i in atTop, Orthogonal (n i) (u i)) :
    ∀ p ∈ shell k, f p = 0 := by
  have tests (P : MvPolynomial (Index k) ℝ) : avg (polynomial P * f) = 0 := by
    have hc := (polynomial_diff P).continuous
    have hm : Moving (fun i => polynomial P * u i) (polynomial P * f) :=
      fun s hs p hp x hx hx' => ((hc.tendsto p).comp hx').mul (h s hs p hp x hx hx')
    have ht := hm.tendstoAvg (hu.mono fun i hi => hc.continuousOn.mul hi)
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards [ho, hn.eventually (eventually_ge_atTop P.totalDegree)] with i hi hd
    exact (hi _ ⟨P,hd,fun _ _ => rfl⟩).symm
  obtain ⟨P,hP⟩ := approximate hf
  have hm : Moving (fun i => polynomial (P i) * f) (f * f) := by
    intro s hs p hp x hx hx'
    have hx'' := tendsto_nhdsWithin_iff.mpr ⟨hx', Eventually.of_forall hx⟩
    exact (hP s hs p hp x hx hx').mul ((hf p hp).tendsto.comp hx'')
  have ht := hm.tendstoAvg (Eventually.of_forall fun i =>
    (polynomial_diff _).continuous.continuousOn.mul hf)
  apply zeroOfSquare hf
  exact tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (tests (P i)).symm))

end Submission.Obl.Clifford__roundCompactness
