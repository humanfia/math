import Submission.Obl.Clifford__gaussianProfile.Extract

/-! # Rigidity of normalized almost minimal graphs -/
open Filter Set Metric CliffordGaussianReturn
open scoped Topology ContDiff
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic Submission.Lib.CliffordJets
open Submission.Obl.Clifford__displacementSpatialBounds.Flow
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Regularity

open Curvature

theorem minimal_eq (f : Fun) (x : X) :
    minimal f x = 2 * denom f x * metric (grad f x) (dd f x) := by
  have h := symbol_eq f x (dd f x)
  rw [symbol,smul_apply,smul_eq_mul] at h
  exact h.symm

theorem cone {f : Fun} {x : X} (hf : Smooth f x) (hv : minimal f x = 0)
    (hn : ∀ w, dd f x w w ≤ 0) : dd f x = 0 := by
  have hm : metric (grad f x) (dd f x) = 0 := by
    rw [minimal_eq] at hv
    exact (mul_eq_zero.mp hv).resolve_left (mul_pos zero_lt_two (denom_pos' ..)).ne'
  have h := metric_squares (grad f x) (dd f x)
  rw [hm,mul_zero] at h
  have he : dd f x (grad f x) (grad f x) = 0 :=
    le_antisymm (hn _) (h.le.trans (add_le_of_nonpos_left
      (Finset.sum_nonpos fun i _ => hn (corrected (grad f x) i))))
  rw [metric_apply,he,zero_div,sub_zero] at hm
  have hh : lap f x = 0 := by unfold lap; linarith
  have hh' (i : Idx) : dd f x (axis i) (axis i) = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonpos (s := Finset.univ)
      (f := fun j => dd f x (axis j) (axis j)) (fun _ _ => hn _)).mp hh i (Finset.mem_univ _)
  have hp (i : Idx) : Principal f x (axis i) 0 :=
    principal hf (by simp [Curvature.J,hh']) (fun w => by simpa [Curvature.J] using hn w)
  ext v w
  rw [← axis_expand v,map_sum,sum_apply]
  exact Finset.sum_eq_zero (fun i _ => by rw [map_smul,smul_apply,hp i w]; simp)

theorem zero_height {f : Fun} (hf : ContDiff ℝ ∞ f)
    (hv : ∀ᶠ y in 𝓝 (0:X), minimal f y = 0)
    (hn : ∀ᶠ y in 𝓝 (0:X), ∀ w, dd f y w w ≤ 0) : height f 0 = 0 := by
  have hz : dd f =ᶠ[𝓝 (0:X)] fun _ => 0 :=
    (hv.and hn).mono fun _ h => cone (Eventually.of_forall fun _ => hf.contDiffAt) h.1 h.2
  rw [height,hz.self_of_nhds,(hz.iteratedFDeriv ℝ 1).self_of_nhds]
  simp only [iteratedFDeriv_const_of_ne one_ne_zero,Pi.zero_apply,norm_zero,Real.sqrt_zero]
  change max ‖(0:Hess X)‖ 0 = 0
  exact (congrArg (fun a : ℝ => max a 0) (show ‖(0:Hess X)‖ = 0 from @norm_zero (Hess X) _)).trans (max_self _)

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The two normalizations have limits zero and one respectively for the
upper bound on curvature. Neither limit is possible. -/
theorem obstruction (q : Model X T) (i : X) (C D : ℝ) {c : ℝ} (hc : c = 0 ∨ c = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t u, Solves q 1 t u →
      (∀ p ∈ box X 1, size u p ≤ D) →
      (∀ y ∈ closedBall (0:X) 1, |minimal (graph i u 0) y| ≤ ε) →
      (∀ y ∈ closedBall (0:X) 1, ∀ w, dd (graph i u 0) y w w ≤
        (c+ε) * width C (graph i u 0) y w) →
      (c = 0 → size u 0 = 1) →
      (c = 1 → power (graph i u 0) 0 ≤ C-1 ∧ ∃ w : X, ‖w‖ = 1 ∧
        width C (graph i u 0) 0 w ≤ dd (graph i u 0) 0 w w) → False := by
  by_contra! h
  let e : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  choose t u hs hb hr ha h0 h1 _ using fun n => h (e n) (by unfold e; positivity)
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have he : Tendsto e (l : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  obtain ⟨f,hf,hj⟩ := extract l i hs hb
  have hm : ∀ᶠ y in 𝓝 (0:X), minimal f y = 0 ∧
      ∀ w, dd f y w w ≤ c * width C f y w := by
    filter_upwards [hj,closedBall_mem_nhds (0:X) zero_lt_one] with y hy hball
    refine ⟨abs_nonpos_iff.mp (le_of_tendsto_of_tendsto (minimal_limit hy).abs he
      (Eventually.of_forall fun n => hr n y hball)),fun w => ?_⟩
    have he' : Tendsto (fun n => c + e n) (l : Filter ℕ) (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).add he
    exact le_of_tendsto_of_tendsto (curvature_limit hy tendsto_const_nhds)
      (he'.mul (width_limit hy C tendsto_const_nhds))
      (Eventually.of_forall fun n => ha n y hball w)
  have h0' := hj.self_of_nhds
  have hmin := hm.mono fun _ hy => hy.1
  rcases hc with rfl|rfl
  · have hz := zero_height hf hmin
      (hm.mono fun y hy w => by simpa using hy.2 w)
    have ht := height_limit h0'
    rw [hz] at ht
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
    change height (graph i (u n) 0) (0:Point).1 < 1 at hn
    rw [height_eq (hs n).sm,h0 n rfl] at hn
    exact lt_irrefl _ hn
  · have hd := le_of_tendsto (power_limit h0') (Eventually.of_forall fun n => (h1 n rfl).1)
    choose w hw hw' using fun n => (h1 n rfl).2
    have hw'' : Tendsto w (l : Filter ℕ) (𝓟 (sphere 0 1)) :=
      tendsto_principal.mpr (Eventually.of_forall fun n => by simpa [mem_sphere] using hw n)
    obtain ⟨v,hv,hv'⟩ := (isCompact_sphere (0:X) 1).ultrafilter_le_nhds (l.map w) hw''
    have hv' : Tendsto w (l : Filter ℕ) (𝓝 v) := hv'
    have hn : v ≠ 0 := by rintro rfl; norm_num [mem_sphere] at hv
    have hl := le_of_tendsto_of_tendsto (width_limit h0' C hv')
      (curvature_limit h0' hv') (Eventually.of_forall hw')
    have hup : ∀ᶠ y in 𝓝 (0:X), ∀ v, Curvature.J f y (C - 1 * power f y) v v ≤ 0 := by
      filter_upwards [hm] with y hy v
      simpa only [Curvature.J,sub_nonpos,width,one_mul] using hy.2 v
    refine no_peak (a := C) ⟨Eventually.of_forall fun _ => hf.contDiffAt,hmin⟩ hn
      zero_lt_one (by linarith) ?_ hup
    apply le_antisymm (hup.self_of_nhds _)
    simpa only [Curvature.J,sub_nonneg,width,one_mul] using hl

end Submission.Obl.Clifford__gaussianProfile.Regularity
