import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Sectors_Curve

/-!
# Winding of the sector curve (helper for `Sectors.lean`)

Full turns along equipotentials, the decomposition of the sector curve into its three pieces,
independence of the radius, and the values at escaping points.
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification.SectorsAux

open LeanEval.ComplexAnalysis

noncomputable section

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

theorem Bpt_add_one (ρ φ : ℝ) : Bpt b ρ (φ + 1) = Bpt b ρ φ := by
  have := Bpt_add_int (b := b) ρ φ 1; simpa using this

theorem rayPt_add_one (p : ℂ) (α : ℝ) : rayPt b p (α + 1) = rayPt b p α := by
  have := rayPt_add_int (b := b) p α 1; simpa using this

theorem rayS_add_one (p : ℂ) (α : ℝ) : rayS b p (α + 1) = rayS b p α := by
  have := rayS_add_int (b := b) p α 1; simpa using this

theorem ne_add_int_of_lt {θ φ : ℝ} (h1 : θ < φ) (h2 : φ < θ + 1) (n : ℤ) : θ ≠ φ + n := by
  intro h
  have := int_eq_zero_of_abs_lt_one (n := n) (by linarith) (by linarith)
  subst this; simp at h; linarith

theorem ne_add_int_of_lt' {θ φ : ℝ} (h1 : θ - 1 < φ) (h2 : φ < θ) (n : ℤ) : θ ≠ φ + n := by
  intro h
  have := int_eq_zero_of_abs_lt_one (n := n) (by linarith) (by linarith)
  subst this; simp at h; linarith

theorem Bpt_not_mem_rayS (hB : BoettcherHyp c b) {p : ℂ} (hp : p ∈ Kset c) {ρ φ θ : ℝ}
    (hρ : 0 < ρ) (h : ∀ n : ℤ, θ ≠ φ + n) : Bpt b ρ φ ∉ rayS b p θ := by
  rintro (h1 | ⟨ρ', hρ', h1⟩)
  · exact Bpt_ne_of_mem_Kset hB hρ φ hp h1
  · obtain ⟨-, n, hn⟩ := Bpt_inj hB hρ hρ' h1
    exact h n hn

/-! ### Continuous logarithms on polar rectangles -/

theorem exists_rect_log (hB : BoettcherHyp c b) {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') {w : ℂ}
    (hw : w ∉ potGe b r) :
    ∃ ℓ : ℝ × ℝ → ℂ, Continuous ℓ ∧ ∀ ρ ∈ Icc r r', ∀ φ, exp (ℓ (ρ, φ)) = Bpt b ρ φ - w := by
  have hGc : Continuous (fun q : ℝ × ℝ => Bpt b (max r (min r' q.1)) q.2 - w) := by
    refine Continuous.sub ?_ continuous_const
    exact (continuousOn_Bpt hB).comp_continuous (f := fun q : ℝ × ℝ => (max r (min r' q.1), q.2))
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
      (fun q => lt_of_lt_of_le hr (le_max_left _ _))
  have hG0 : ∀ q : ℝ × ℝ, Bpt b (max r (min r' q.1)) q.2 - w ≠ 0 := by
    intro q h
    rw [sub_eq_zero] at h
    exact hw ⟨_, _, le_max_left _ _, h.symm⟩
  obtain ⟨ℓ, hℓ, hℓG⟩ := exists_continuous_log hGc hG0
  refine ⟨ℓ, hℓ, fun ρ hρ φ => ?_⟩
  rw [hℓG]
  simp only [min_eq_right hρ.2, max_eq_right hρ.1]

/-! ### Full turns along equipotentials -/

theorem exists_norm_b_div (hB : BoettcherHyp c b) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℂ, M ≤ ‖u‖ → ‖b u / u - 1‖ < 1 / 4 := by
  have h := hB.2.2.2.2.2
  rw [← Metric.cobounded_eq_cocompact] at h
  have h2 := h.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0:ℝ) < 1 / 4))
  obtain ⟨M, -, hM⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp h2
  refine ⟨max M 1, by positivity, fun u hu => ?_⟩
  have := hM (le_trans (le_max_left _ _) hu)
  rwa [dist_eq_norm] at this

theorem argCh_equi_large (hB : BoettcherHyp c b) (w : ℂ) (r : ℝ) :
    ∃ R, r ≤ R ∧ 0 < R ∧
      ∀ θ, argCh (fun φ => Bpt b R φ - w) θ (θ + 1) = 2 * Real.pi * I := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_b_div hB
  obtain ⟨ρ₁, hρ₁, hρ₁M⟩ := norm_Bpt_ge hB M
  set R := max (max r ρ₁) (Real.log (2 * ‖w‖ + 1)) with hR
  have hRρ₁ : ρ₁ ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRpos : 0 < R := lt_of_lt_of_le hρ₁ hRρ₁
  have hexpR : 2 * ‖w‖ < Real.exp R := by
    have : Real.log (2 * ‖w‖ + 1) ≤ R := le_max_right _ _
    have h2 : 2 * ‖w‖ + 1 ≤ Real.exp R := by
      calc 2 * ‖w‖ + 1 = Real.exp (Real.log (2 * ‖w‖ + 1)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp R := Real.exp_le_exp.mpr this
    linarith
  refine ⟨R, le_trans (le_max_left _ _) (le_max_left _ _), hRpos, fun θ => ?_⟩
  set e : ℝ → ℂ := fun φ => Complex.exp ((R : ℂ) + 2 * (Real.pi : ℂ) * I * (φ : ℂ)) with he
  set q : ℝ → ℂ := fun φ => (Bpt b R φ - w) / e φ with hq
  have he0 : ∀ φ, e φ ≠ 0 := fun φ => Complex.exp_ne_zero _
  have hq1 : ∀ φ, ‖q φ - 1‖ < 1 := by
    intro φ
    have hu : M < ‖Bpt b R φ‖ := hρ₁M R φ hRρ₁
    have hbu : b (Bpt b R φ) = e φ := b_Bpt hB hRpos φ
    have hne : ‖e φ‖ = Real.exp R := norm_exp_pot R φ
    have hu0 : Bpt b R φ ≠ 0 := by intro h; rw [h, norm_zero] at hu; linarith
    have h1 := hM _ hu.le
    rw [hbu] at h1
    have h2 : ‖e φ - Bpt b R φ‖ < ‖Bpt b R φ‖ / 4 := by
      have : e φ / Bpt b R φ - 1 = (e φ - Bpt b R φ) / Bpt b R φ := by field_simp
      rw [this, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hu0)] at h1
      linarith
    have h3 : ‖Bpt b R φ‖ ≤ ‖e φ‖ + ‖e φ - Bpt b R φ‖ := by
      calc ‖Bpt b R φ‖ = ‖e φ - (e φ - Bpt b R φ)‖ := by ring_nf
        _ ≤ ‖e φ‖ + ‖e φ - Bpt b R φ‖ := norm_sub_le _ _
    have h4 : ‖Bpt b R φ - w - e φ‖ ≤ ‖e φ - Bpt b R φ‖ + ‖w‖ := by
      calc ‖Bpt b R φ - w - e φ‖ = ‖-(e φ - Bpt b R φ) - w‖ := by ring_nf
        _ ≤ ‖-(e φ - Bpt b R φ)‖ + ‖w‖ := norm_sub_le _ _
        _ = ‖e φ - Bpt b R φ‖ + ‖w‖ := by rw [norm_neg]
    have hepos : 0 < ‖e φ‖ := by rw [hne]; exact Real.exp_pos R
    have : q φ - 1 = (Bpt b R φ - w - e φ) / e φ := by
      simp only [hq]; field_simp [he0 φ]
    rw [this, norm_div, div_lt_one hepos]
    rw [hne] at h3 ⊢
    linarith
  have hec : Continuous e := by
    simp only [he]; fun_prop
  have hqc : Continuous q := ((continuous_Bpt_angle hB hRpos).sub continuous_const).div hec he0
  have hqs : ∀ φ, q φ ∈ slitPlane := fun φ => mem_slitPlane_of_norm_sub_one_lt (hq1 φ)
  have hq0 : ∀ φ, q φ ≠ 0 := fun φ => slitPlane_ne_zero (hqs φ)
  have hlin : Continuous fun φ : ℝ => (R : ℂ) + 2 * (Real.pi : ℂ) * I * (φ : ℂ) := by fun_prop
  rw [argCh_eq (L := fun φ => ((R : ℂ) + 2 * (Real.pi : ℂ) * I * (φ : ℂ)) + Complex.log (q φ))
    (hlin.add (hqc.clog hqs))
    (fun φ => by
      rw [exp_add, exp_log (hq0 φ)]
      simp only [hq, he]; field_simp [he0 φ])]
  have hqper : q (θ + 1) = q θ := by
    simp only [hq, he]
    rw [Bpt_add_one]
    congr 1
    rw [show ((R : ℂ) + 2 * (Real.pi : ℂ) * I * ((θ + 1 : ℝ) : ℂ)) =
        ((R : ℂ) + 2 * (Real.pi : ℂ) * I * (θ : ℂ)) + 2 * Real.pi * I by push_cast; ring]
    rw [exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [hqper]
  push_cast; ring

/-- A full counterclockwise turn of the equipotential of potential `r` winds once around every
point of potential `< r`. -/
theorem argCh_equi_full (hB : BoettcherHyp c b) {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : w ∉ potGe b r) (θ : ℝ) :
    argCh (fun φ => Bpt b r φ - w) θ (θ + 1) = 2 * Real.pi * I := by
  obtain ⟨R, hrR, hRpos, hR⟩ := argCh_equi_large hB w r
  obtain ⟨ℓ, hℓ, hℓe⟩ := exists_rect_log hB hr hrR hw
  have hrm : r ∈ Icc r R := ⟨le_rfl, hrR⟩
  have hRm : R ∈ Icc r R := ⟨hrR, le_rfl⟩
  have e1 : argCh (fun φ => Bpt b r φ - w) θ (θ + 1) = ℓ (r, θ + 1) - ℓ (r, θ) :=
    argCh_eq (L := fun φ => ℓ (r, φ)) (hℓ.comp (continuous_const.prodMk continuous_id))
      (fun φ => hℓe r hrm φ) _ _
  have e2 : argCh (fun φ => Bpt b R φ - w) θ (θ + 1) = ℓ (R, θ + 1) - ℓ (R, θ) :=
    argCh_eq (L := fun φ => ℓ (R, φ)) (hℓ.comp (continuous_const.prodMk continuous_id))
      (fun φ => hℓe R hRm φ) _ _
  have e3 : ℓ (R, θ + 1) - ℓ (r, θ + 1) = ℓ (R, θ) - ℓ (r, θ) :=
    log_sub_eq_of_exp_eq (S := Icc r R) isPreconnected_Icc
      (L₁ := fun ρ => ℓ (ρ, θ + 1)) (L₂ := fun ρ => ℓ (ρ, θ))
      (hℓ.comp (continuous_id.prodMk continuous_const)).continuousOn
      (hℓ.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun ρ hρ => by rw [hℓe ρ hρ, hℓe ρ hρ, Bpt_add_one]) hrm hRm
  have h4 := hR θ
  rw [e2] at h4
  rw [e1]
  linear_combination h4 - e3

/-! ### Decomposition of the sector curve -/

theorem rayPt_sub_ne {p : ℂ} {α : ℝ} {w : ℂ} (hw : w ∉ rayS b p α) (ρ : ℝ) :
    rayPt b p α ρ - w ≠ 0 := by
  intro h; rw [sub_eq_zero] at h; exact hw (h ▸ rayPt_mem_rayS _ _ _ _)

theorem Bpt_sub_ne {r : ℝ} {w : ℂ} (hw : w ∉ potGe b r) (φ : ℝ) : Bpt b r φ - w ≠ 0 := by
  intro h; rw [sub_eq_zero] at h; exact hw (h ▸ Bpt_mem_potGe le_rfl φ)

theorem argCh_secC (hB : BoettcherHyp c b) {p : ℂ} {α β r : ℝ} (hα : RayLands b α p)
    (hβ : RayLands b β p) (hr : 0 < r) {w : ℂ} (hw : w ∉ rayS b p α ∪ rayS b p β)
    (hwP : w ∉ potGe b r) :
    argCh (fun t => secC b p α β r t - w) 0 3 =
      - argCh (fun ρ => rayPt b p α ρ - w) 0 r + argCh (fun ρ => rayPt b p β ρ - w) 0 r
        - argCh (fun φ => Bpt b r φ - w) α β := by
  have hγ : Continuous (fun t => secC b p α β r t - w) :=
    (continuous_secC hB hα hβ hr).sub continuous_const
  have hγ0 : ∀ t, secC b p α β r t - w ≠ 0 := secC_ne hw hwP
  have hA : Continuous (fun ρ => rayPt b p α ρ - w) :=
    (continuous_rayPt hB hα).sub continuous_const
  have hA0 := rayPt_sub_ne (fun h => hw (Or.inl h))
  have hB1 : Continuous (fun ρ => rayPt b p β ρ - w) :=
    (continuous_rayPt hB hβ).sub continuous_const
  have hB0 := rayPt_sub_ne (fun h => hw (Or.inr h))
  have hE : Continuous (fun φ => Bpt b r φ - w) :=
    (continuous_Bpt_angle hB hr).sub continuous_const
  have hE0 := Bpt_sub_ne hwP
  rw [← argCh_add _ 0 1 3, ← argCh_add _ 1 2 3]
  have p1 : argCh (fun t => secC b p α β r t - w) 0 1 =
      - argCh (fun ρ => rayPt b p α ρ - w) 0 r := by
    rw [argCh_congr hγ hγ0 (g₂ := fun t => rayPt b p α (r * (1 - t)) - w)
      (hA.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      (fun t => hA0 _)]
    · rw [argCh_comp hA hA0 (φ := fun t => r * (1 - t))
        (continuous_const.mul (continuous_const.sub continuous_id))]
      rw [argCh_swap]; norm_num
    · intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [secC, clamp3_of_mem ⟨ht.1, by linarith [ht.2]⟩, secCurve, if_pos ht.2]
  have p2 : argCh (fun t => secC b p α β r t - w) 1 2 =
      argCh (fun ρ => rayPt b p β ρ - w) 0 r := by
    rw [argCh_congr hγ hγ0 (g₂ := fun t => rayPt b p β (r * (t - 1)) - w)
      (hB1.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      (fun t => hB0 _)]
    · rw [argCh_comp hB1 hB0 (φ := fun t => r * (t - 1))
        (continuous_const.mul (continuous_id.sub continuous_const))]
      norm_num
    · intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have hc : clamp3 t = t := clamp3_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [secC, hc, secCurve]
      split_ifs with h1 h2
      · have : t = 1 := le_antisymm h1 ht.1
        subst this
        rw [rayPt_of_nonpos (by norm_num), rayPt_of_nonpos (by norm_num)]
      · rfl
      · exact absurd ht.2 h2
  have p3 : argCh (fun t => secC b p α β r t - w) 2 3 =
      - argCh (fun φ => Bpt b r φ - w) α β := by
    rw [argCh_congr hγ hγ0 (g₂ := fun t => Bpt b r (β + (t - 2) * (α - β)) - w)
      (hE.comp (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)))
      (fun t => hE0 _)]
    · rw [argCh_comp hE hE0 (φ := fun t => β + (t - 2) * (α - β))
        (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const))]
      rw [argCh_swap]; norm_num
    · intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have hc : clamp3 t = t := clamp3_of_mem ⟨by linarith [ht.1], ht.2⟩
      simp only [secC, hc, secCurve]
      rw [if_neg (by linarith [ht.1])]
      split_ifs with h1
      · have : t = 2 := le_antisymm h1 ht.1
        subst this
        rw [rayPt_of_pos (by linarith)]
        congr 2 <;> ring
      · rfl
  rw [p1, p2, p3]
  ring

/-! ### Independence of the radius -/

theorem argCh_secC_mono (hB : BoettcherHyp c b) {p : ℂ} {α β : ℝ} (hα : RayLands b α p)
    (hβ : RayLands b β p) {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') {w : ℂ}
    (hw : w ∉ rayS b p α ∪ rayS b p β) (hwP : w ∉ potGe b r) :
    argCh (fun t => secC b p α β r' t - w) 0 3 = argCh (fun t => secC b p α β r t - w) 0 3 := by
  have hr' : 0 < r' := lt_of_lt_of_le hr hrr
  have hwP' : w ∉ potGe b r' := fun h => hwP (potGe_mono hrr h)
  rw [argCh_secC hB hα hβ hr hw hwP, argCh_secC hB hα hβ hr' hw hwP']
  obtain ⟨ℓ, hℓ, hℓe⟩ := exists_rect_log hB hr hrr hwP
  have hray : ∀ θ, RayLands b θ p → w ∉ rayS b p θ →
      argCh (fun ρ => rayPt b p θ ρ - w) r r' = ℓ (r', θ) - ℓ (r, θ) := by
    intro θ hθ hwθ
    refine argCh_eq_on (g := fun ρ => rayPt b p θ ρ - w)
      ((continuous_rayPt hB hθ).sub continuous_const) (rayPt_sub_ne hwθ)
      (ℓ := fun ρ => ℓ (ρ, θ)) (hℓ.comp (continuous_id.prodMk continuous_const)).continuousOn ?_
    intro ρ hρ
    rw [uIcc_of_le hrr] at hρ
    show exp (ℓ (ρ, θ)) = rayPt b p θ ρ - w
    rw [hℓe ρ hρ θ, rayPt_of_pos (lt_of_lt_of_le hr hρ.1)]
  have hequi : ∀ ρ ∈ Icc r r',
      argCh (fun φ => Bpt b ρ φ - w) α β = ℓ (ρ, β) - ℓ (ρ, α) := fun ρ hρ =>
    argCh_eq (L := fun φ => ℓ (ρ, φ)) (hℓ.comp (continuous_const.prodMk continuous_id))
      (fun φ => hℓe ρ hρ φ) _ _
  rw [← argCh_add (fun ρ => rayPt b p α ρ - w) 0 r r',
    ← argCh_add (fun ρ => rayPt b p β ρ - w) 0 r r', hray α hα (fun h => hw (Or.inl h)),
    hray β hβ (fun h => hw (Or.inr h)), hequi r ⟨le_rfl, hrr⟩, hequi r' ⟨hrr, le_rfl⟩]
  ring

theorem windN_secC_eq (hB : BoettcherHyp c b) {p : ℂ} {α β : ℝ} (hα : RayLands b α p)
    (hβ : RayLands b β p) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {w : ℂ}
    (hw : w ∉ rayS b p α ∪ rayS b p β) (hwP : w ∉ potGe b r) (hwP' : w ∉ potGe b r') :
    windN (fun t => secC b p α β r t - w) 0 3 = windN (fun t => secC b p α β r' t - w) 0 3 := by
  rcases le_total r r' with h | h
  · unfold windN; rw [argCh_secC_mono hB hα hβ hr h hw hwP]
  · unfold windN; rw [argCh_secC_mono hB hα hβ hr' h hw hwP']

/-! ### Points off the curve joined to infinity -/

theorem argCh_secC_eq_zero_of_ray (hB : BoettcherHyp c b) {p : ℂ} {α β r : ℝ}
    (hα : RayLands b α p) (hβ : RayLands b β p) (hr : 0 < r) {ρ₀ φ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (havoid : ∀ ρ, ρ₀ ≤ ρ → Bpt b ρ φ₀ ∉ range (secC b p α β r)) :
    argCh (fun t => secC b p α β r t - Bpt b ρ₀ φ₀) 0 3 = 0 := by
  have hγ : Continuous (secC b p α β r) := continuous_secC hB hα hβ hr
  have hK : IsCompact (range (secC b p α β r)) := isCompact_range_secC hB hα hβ hr
  have hab : secC b p α β r 0 = secC b p α β r 3 := secC_zero_eq_three hr
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, ‖secC b p α β r t‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    exact ⟨M, fun t => hM _ (mem_range_self t)⟩
  obtain ⟨ρ₁, hρ₁, hρ₁M⟩ := norm_Bpt_ge hB M
  set f : ℝ → ℤ := fun ρ => windN (fun t => secC b p α β r t - Bpt b ρ φ₀) 0 3 with hf
  have hcont : ContinuousOn f (Ici ρ₀) := by
    intro ρ hρ
    apply ContinuousAt.continuousWithinAt
    have hρpos : 0 < ρ := lt_of_lt_of_le hρ₀ hρ
    have hnot : Bpt b ρ φ₀ ∉ closure (range (secC b p α β r)) := by
      rw [hK.isClosed.closure_eq]; exact havoid ρ hρ
    have hev := argCh_sub_eventually hγ hnot hab
    have hev2 := (continuousAt_Bpt_pot hB hρpos φ₀).eventually hev
    refine ContinuousAt.congr (f := fun _ => f ρ) continuousAt_const ?_
    filter_upwards [hev2] with ρ' h
    simp only [hf, windN]
    rw [h]
  have hconst := isPreconnected_Ici.constant hcont (self_mem_Ici) (le_max_left ρ₀ ρ₁)
  have hfar : argCh (fun t => secC b p α β r t - Bpt b (max ρ₀ ρ₁) φ₀) 0 3 = 0 :=
    argCh_sub_eq_zero_of_far hγ hM (hρ₁M _ φ₀ (le_max_right _ _)) hab
  have hf2 : f (max ρ₀ ρ₁) = 0 := by
    simp only [hf, windN]; rw [hfar]; simp
  have hne : ∀ t, secC b p α β r t - Bpt b ρ₀ φ₀ ≠ 0 := by
    intro t h; rw [sub_eq_zero] at h
    exact havoid ρ₀ le_rfl ⟨t, h⟩
  rw [argCh_eq_windN (g := fun t => secC b p α β r t - Bpt b ρ₀ φ₀) (hγ.sub continuous_const)
    hne (by simp only [hab])]
  have : f ρ₀ = 0 := hconst.trans hf2
  simp only [hf] at this
  rw [this]; simp

/-! ### Values at escaping points -/

theorem argCh_secC_outside (hB : BoettcherHyp c b) {p : ℂ} {α β r : ℝ} (hα : RayLands b α p)
    (hβ : RayLands b β p) (hr : 0 < r) (hαβ : α ≤ β) {ρ₀ φ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (h1 : β < φ₀) (h2 : φ₀ < α + 1) :
    argCh (fun t => secC b p α β r t - Bpt b ρ₀ φ₀) 0 3 = 0 := by
  have hp : p ∈ Kset c := rayLands_mem_Kset hB hα
  apply argCh_secC_eq_zero_of_ray hB hα hβ hr hρ₀
  rintro ρ hρ ⟨t, ht⟩
  have hρpos : 0 < ρ := lt_of_lt_of_le hρ₀ hρ
  rcases secC_cases (b := b) (p := p) hr hαβ t with h | ⟨ρ', hρ', -, h | h⟩ | ⟨φ, hφ1, hφ2, h⟩
  · exact Bpt_ne_of_mem_Kset hB hρpos φ₀ hp (ht.symm.trans h)
  · obtain ⟨-, n, hn⟩ := Bpt_inj hB hρpos hρ' (ht.symm.trans h)
    exact ne_add_int_of_lt (by linarith) (by linarith) n hn
  · obtain ⟨-, n, hn⟩ := Bpt_inj hB hρpos hρ' (ht.symm.trans h)
    exact ne_add_int_of_lt (by linarith) (by linarith) n hn
  · obtain ⟨-, n, hn⟩ := Bpt_inj hB hρpos hr (ht.symm.trans h)
    have := int_eq_zero_of_abs_lt_one (n := n) (by linarith) (by linarith)
    subst this; simp at hn; linarith

theorem argCh_secC_high (hB : BoettcherHyp c b) {p : ℂ} {α β r : ℝ} (hα : RayLands b α p)
    (hβ : RayLands b β p) (hr : 0 < r) (hαβ : α ≤ β) {ρ₀ φ₀ : ℝ} (hρ₀ : r ≤ ρ₀)
    (hnot : Bpt b ρ₀ φ₀ ∉ range (secC b p α β r)) :
    argCh (fun t => secC b p α β r t - Bpt b ρ₀ φ₀) 0 3 = 0 := by
  have hp : p ∈ Kset c := rayLands_mem_Kset hB hα
  apply argCh_secC_eq_zero_of_ray hB hα hβ hr (lt_of_lt_of_le hr hρ₀)
  intro ρ hρ
  rcases eq_or_lt_of_le hρ with rfl | hlt
  · exact hnot
  rintro ⟨t, ht⟩
  have hρpos : 0 < ρ := by linarith
  rcases secC_cases (b := b) (p := p) hr hαβ t with h | ⟨ρ', hρ', hρ'r, h | h⟩ | ⟨φ, -, -, h⟩
  · exact Bpt_ne_of_mem_Kset hB hρpos φ₀ hp (ht.symm.trans h)
  · have := (Bpt_inj hB hρpos hρ' (ht.symm.trans h)).1; linarith
  · have := (Bpt_inj hB hρpos hρ' (ht.symm.trans h)).1; linarith
  · have := (Bpt_inj hB hρpos hr (ht.symm.trans h)).1; linarith

theorem argCh_secC_inside (hB : BoettcherHyp c b) {p : ℂ} {α β r : ℝ} (hα : RayLands b α p)
    (hβ : RayLands b β p) (hαβ : α < β) (hβα : β ≤ α + 1) (hr : 0 < r) {ρ₀ φ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρr : ρ₀ < r) (h1 : α < φ₀) (h2 : φ₀ < β) :
    argCh (fun t => secC b p α β r t - Bpt b ρ₀ φ₀) 0 3 = -(2 * Real.pi * I) := by
  have hp : p ∈ Kset c := rayLands_mem_Kset hB hα
  have hα1 : RayLands b (α + 1) p := by have := rayLands_add_int hα 1; simpa using this
  have hwα : Bpt b ρ₀ φ₀ ∉ rayS b p α :=
    Bpt_not_mem_rayS hB hp hρ₀ (ne_add_int_of_lt (by linarith) (by linarith))
  have hwβ : Bpt b ρ₀ φ₀ ∉ rayS b p β :=
    Bpt_not_mem_rayS hB hp hρ₀ (ne_add_int_of_lt' (by linarith) (by linarith))
  have hwP : Bpt b ρ₀ φ₀ ∉ potGe b r := not_mem_potGe_of_lt hB hρ₀ hρr φ₀
  have d1 := argCh_secC hB hα hβ hr (w := Bpt b ρ₀ φ₀) (by simp [hwα, hwβ]) hwP
  have d2 := argCh_secC hB hβ hα1 hr (w := Bpt b ρ₀ φ₀) (by rw [rayS_add_one]; simp [hwα, hwβ])
    hwP
  have z2 : argCh (fun t => secC b p β (α + 1) r t - Bpt b ρ₀ φ₀) 0 3 = 0 := by
    have := argCh_secC_outside hB hβ hα1 hr (by linarith) (ρ₀ := ρ₀) (φ₀ := φ₀ + 1) hρ₀
      (by linarith) (by linarith)
    rwa [Bpt_add_one] at this
  have ft := argCh_equi_full hB hr hwP α
  rw [d2, rayPt_add_one] at z2
  rw [d1]
  have hadd := argCh_add (fun φ => Bpt b r φ - Bpt b ρ₀ φ₀) α β (α + 1)
  linear_combination -z2 - hadd - ft

end

end Submission.Obl.root_essential_loop_component_classification.SectorsAux
