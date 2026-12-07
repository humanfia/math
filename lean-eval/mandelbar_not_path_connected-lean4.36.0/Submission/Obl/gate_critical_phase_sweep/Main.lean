import Submission.Port.RealIrreducible
import Submission.Obl.gate_critical_phase_sweep.Assembly

set_option maxHeartbeats 800000

open Filter Topology Set Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.gate_critical_phase_sweep

lemma sweep {c z : ℂ} {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ} {τ : ℂ → ℂ} {M : ℝ} {ζ : ℂ}
    (hfix : F c z = z)
    (htend : Tendsto (fun n : ℕ => (F c)^[n] c) atTop (𝓝 z))
    (hUopen : IsOpen U) (hmap : MapsTo (F c) U U)
    (hΦstep : ∀ w ∈ U, Φ (F c w) = Φ w + 1)
    (hΦdiff : DifferentiableOn ℂ Φ U)
    (hUtail : ∀ᶠ n : ℕ in atTop, (F c)^[n] c ∈ U)
    (hheight : ∀ᶠ n : ℕ in atTop, (Φ ((F c)^[n] c)).im = ζ.im)
    (hΨdiff : DifferentiableOn ℂ Ψ {w | w.re < -R})
    (hΨinj : InjOn Ψ {w | w.re < -R})
    (hΨstep : ∀ w : ℂ, w.re < -R - 1 → F c (Ψ w) = Ψ (w + 1))
    (hTP : Transit c z Φ Ψ U τ M)
    (hIm : ∀ ρ : ℝ, 0 < ρ → ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧
      ∀ a : ℂ, dist a c < δ → Gate z ρ a → |(τ a).im| < e)
    (hζ : ζ.re < -R) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval),
      γ t₀ = c → t₀ < 1 →
      (∀ t, t₀ < t → dist (γ t) c < r → Gate z ρ (γ t)) →
      ∃ t, t₀ < t ∧ dist (γ t) c < η ∧ ∃ n : ℕ,
        dist ((F (γ t))^[n] (γ t)) (Ψ ζ) < η := by
  classical
  have hζcont : ContinuousAt Ψ ζ :=
    (hΨdiff.continuousOn ζ hζ).continuousAt ((halfplane_open (-R)).mem_nhds hζ)
  have hζnb : ∀ᶠ w in 𝓝 ζ, w.re < -R ∧ dist (Ψ w) (Ψ ζ) < η / 2 :=
    Filter.Eventually.and ((halfplane_open (-R)).mem_nhds hζ)
      (Metric.tendsto_nhds.mp hζcont (η / 2) (by linarith))
  obtain ⟨q, hq, hqprop⟩ := Metric.eventually_nhds_iff.mp hζnb
  let e : ℝ := min (q / 16) (1 / 100)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he1 : e < 1 / 10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have heq : 8 * e < q := by have := min_le_left (q / 16) (1 / 100); dsimp [e]; linarith
  let H : ℝ := |ζ.im| + 1
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨X, hX⟩ := hTP ρ H e hρ hH he
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 5 (max (ζ.re + X) (ζ.re + R + 10)))
  have hJ5 : (5 : ℝ) ≤ J := le_of_lt ((le_max_left _ _).trans_lt hJ)
  have hJX : ζ.re + X < J := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hJ
  have hJR : ζ.re + R + 10 < J := (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hJ
  let xout : ℝ := ζ.re - J
  let L : ℝ := H + M + 1
  let K := rectangle xout (xout + 2) L
  have houtX : xout ≤ -X := by dsimp [xout]; linarith
  have houtR : xout + 2 ≤ -R - 4 := by dsimp [xout]; linarith
  have hKD : K ⊆ {w | w.re < -R} := by
    rintro w ⟨hw1, hw2, hw3⟩
    dsimp; linarith
  have hΨK : ContinuousOn Ψ K := hΨdiff.continuousOn.mono hKD
  have hΨopen : ∀ w ∈ K, ∀ V ∈ 𝓝 w, Ψ '' V ∈ 𝓝 (Ψ w) := by
    intro w hw V hV
    exact holomorphic_injective_open (halfplane_open (-R)) hΨdiff hΨinj (hKD hw) hV
  obtain ⟨N₀, hN₀⟩ := tail_avoids hΨdiff hΨinj hΨstep hfix htend L
  obtain ⟨N, hNge, hNU, hNX, hNh⟩ := incoming_choice hmap hΦstep hUtail hheight N₀ (X + 1)
  let w : ℂ → ℂ := fun a => (F a)^[N] a
  let A : ℂ → ℂ := fun a => Φ (w a)
  let xin : ℝ := (A c).re - 1 / 2
  have hxin : X ≤ xin := by dsimp only [xin, A, w]; linarith
  obtain ⟨δ₁, hδ₁, htrans⟩ := hX xin xout hxin houtX
  obtain ⟨δ₂, hδ₂, himag⟩ := hIm ρ hρ e he
  have hwcont : Continuous w := by
    have hp : Continuous (fun a : ℂ => (a, a)) := continuous_id.prodMk continuous_id
    have hh := (continuous_iterate N).comp hp
    exact hh
  have hAc : ContinuousAt A c := by
    have hp : ContinuousAt Φ (w c) :=
      (hΦdiff.continuousOn _ hNU).continuousAt (hUopen.mem_nhds hNU)
    have hh := hp.comp (hwcont.continuousAt (x := c))
    exact hh
  have huniform := uniform_iterates ((rectangle_compact _ _ _).image_of_continuousOn hΨK)
    (c := c) (J + 1) (show 0 < η / 2 by linarith)
  have hnb : ∀ᶠ a in 𝓝 c,
      dist a c < δ₁ ∧ dist a c < δ₂ ∧ dist a c < η ∧ w a ∈ U ∧
      ‖A a - A c‖ < e ∧ ∀ j ≤ J + 1, ∀ v ∈ Ψ '' K,
        dist ((F a)^[j] v) ((F c)^[j] v) < η / 2 := by
    have hu : ∀ᶠ a in 𝓝 c, w a ∈ U := hwcont.continuousAt.preimage_mem_nhds (hUopen.mem_nhds hNU)
    have ha : ∀ᶠ a in 𝓝 c, ‖A a - A c‖ < e := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hAc e he
    filter_upwards [Metric.ball_mem_nhds c hδ₁, Metric.ball_mem_nhds c hδ₂,
      Metric.ball_mem_nhds c hη, hu, ha, huniform] with a ha1 ha2 ha3 ha4 ha5 ha6
    exact ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩
  obtain ⟨d, hd, hdprop⟩ := Metric.eventually_nhds_iff.mp hnb
  let r := min ρ d
  have hr : 0 < r := lt_min hρ hd
  refine ⟨r, hr, min_le_left _ _, ?_⟩
  intro γ t₀ hγ₀ ht₀ hgate
  have hnear : ∀ᶠ t in 𝓝 t₀, dist (γ t) c < r := by
    have hγc : Tendsto γ (𝓝 t₀) (𝓝 c) := by
      rw [← hγ₀]
      exact γ.continuous.continuousAt
    exact hγc (Metric.ball_mem_nhds c hr)
  obtain ⟨b, hb, hb1, hbprop⟩ := right_segment ht₀ hnear
  let S : Set unitInterval := Ioc t₀ b
  let y : ℕ → unitInterval → ℂ := fun n t => (F (γ t))^[n] (w (γ t))
  let B : unitInterval → ℂ := fun t => A (γ t) + τ (γ t)
  have hc : ∀ n, Continuous (y n) := by
    intro n
    have hp := γ.continuous.prodMk (hwcont.comp γ.continuous)
    have hh := (continuous_iterate n).comp hp
    exact hh
  have hsdata (t : unitInterval) (ht : t ∈ S) :=
    hdprop ((hbprop t ⟨ht.1.le, ht.2⟩).trans_le (min_le_right ρ d))
  have hsgate (t : unitInterval) (ht : t ∈ S) : Gate z ρ (γ t) :=
    hgate t ht.1 (hbprop t ⟨ht.1.le, ht.2⟩)
  have hinput (t : unitInterval) (ht : t ∈ S) :
      xin ≤ (A (γ t)).re ∧ (A (γ t)).re ≤ xin + 1 ∧ |(A (γ t)).im| ≤ H ∧
        |(A (γ t)).im - ζ.im| < e := by
    have herr := (hsdata t ht).2.2.2.2.1
    have hre := abs_lt.mp (re_error herr)
    have him := im_error herr
    have hAcim : (A c).im = ζ.im := hNh
    rw [hAcim] at him
    refine ⟨?_, ?_, ?_, him⟩
    · dsimp only [xin]; linarith
    · dsimp only [xin]; linarith
    · have hh := abs_add_le ((A (γ t)).im - ζ.im) ζ.im
      rw [sub_add_cancel] at hh
      dsimp [H]; linarith
  have hland : ∀ t ∈ S, Nonempty (Landing Ψ (fun n => y n t) (B t) xout L e) := by
    intro t ht
    have hh := hsdata t ht
    have htr := htrans (γ t) hh.1 (hsgate t ht)
    have hin := hinput t ht
    exact landing_of_transit (by linarith) htr hh.2.2.2.1 hin.1 hin.2.1 hin.2.2.1
  have hBi : ∀ t ∈ S, |(B t).im - ζ.im| < 2 * e := by
    intro t ht
    have hi₁ := (hinput t ht).2.2.2
    have hi₂ := himag (γ t) (hsdata t ht).2.1 (hsgate t ht)
    have hh := abs_add_le ((A (γ t)).im - ζ.im) (τ (γ t)).im
    have heq : (B t).im - ζ.im = ((A (γ t)).im - ζ.im) + (τ (γ t)).im := by
      simp only [B, Complex.add_im]; ring
    rw [heq]
    linarith
  have havoid : ∀ n, y n t₀ ∉ Ψ '' K := by
    intro n
    rintro ⟨ξ, hξ, heq⟩
    have hneq := hN₀ (n + N) (by omega) ξ (le_trans hξ.2.1 houtR) hξ.2.2
    apply hneq
    simpa only [y, w, hγ₀, iterate_add_apply] using heq.symm
  have hcl : t₀ ∈ closure S := by
    rw [show S = Ioc t₀ b from rfl, closure_Ioc hb.ne]
    exact ⟨le_rfl, hb.le⟩
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  let land : ∀ t : S, Landing Ψ (fun n => y n t) (B t) xout L e :=
    fun t => Classical.choice (hland t t.2)
  have hlocal : ∀ t : S, ∀ᶠ s : S in 𝓝 t, |(B s).re - (B t).re| < 3 * e :=
    landings_locally_close he (by linarith) (fun n => (hc n).comp continuous_subtype_val)
      hΨK hΨopen land
  have hbS : b ∈ S := ⟨hb, le_rfl⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (ζ.re - (B b).re)
  have hhigh : ζ.re - k < (B b).re := by linarith
  obtain ⟨tlo, htlo, hlo⟩ := phase_unbounded_below hcl hc hΨK havoid hland (ζ.re - k)
  obtain ⟨t, hphase⟩ := approximate_ivt hlocal (x := ⟨tlo, htlo⟩) (y := ⟨b, hbS⟩) hlo hhigh
  obtain ⟨j, hj, hnj, htarget⟩ := landing_target hJ5 he he1 (land t) hphase (hBi t t.2)
  have hclose : dist ((land t).ξ + (j : ℂ)) ζ < q := by
    rw [dist_eq_norm]
    exact htarget.trans heq
  have hqfinal := hqprop hclose
  have hunif := (hsdata t t.2).2.2.2.2.2 j hj (Ψ (land t).ξ)
    ⟨(land t).ξ, ⟨(land t).lo, (land t).hi.le, (land t).height⟩, rfl⟩
  refine ⟨t, t.2.1, (hsdata t t.2).2.2.1, j + ((land t).n + N), ?_⟩
  have hhit : (F (γ t))^[(land t).n] ((F (γ t))^[N] (γ t)) = Ψ (land t).ξ :=
    (land t).hit
  rw [iterate_add_apply, iterate_add_apply, hhit]
  have htr := repelling_iterate hΨstep (land t).ξ j hqfinal.1
  have hdist := dist_triangle ((F (γ t))^[j] (Ψ (land t).ξ))
    ((F c)^[j] (Ψ (land t).ξ)) (Ψ ζ)
  rw [htr] at hdist hunif
  linarith [hqfinal.2]

end Submission.Obl.gate_critical_phase_sweep
