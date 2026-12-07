import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Barrier

open Set

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- A uniform derivative bound at spatial maxima bounds a function by an affine
barrier. The initial comparison is allowed to be non-strict. -/
lemma affine_bound_of_spatial_max_derivative
    (F : ℝ → M → ℝ) {a b B C : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (Icc a b ×ˢ univ))
    (h0 : ∀ x, F a x ≤ B)
    (hmax : ∀ t ∈ Ioc a b, ∀ x, (∀ y, F t y ≤ F t x) →
      ∃ d, HasDerivAt (fun s => F s x) d t ∧ d ≤ C) :
    ∀ t ∈ Icc a b, ∀ x, F t x ≤ B + C * (t - a) := by
  intro t ht x
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (b - a + 1)
  have hden : 0 < b - a + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  let ψ := fun s : ℝ => B + C * (s - a) + δ * (s - a + 1)
  have hψ (s : ℝ) : HasDerivAt ψ (C + δ) s := by
    convert (((hasDerivAt_id s).sub_const a).const_mul C).const_add B |>.add
      ((((hasDerivAt_id s).sub_const a).add_const 1).const_mul δ) using 1
    · rfl
    · simp
  have h0' : ∀ y, F a y < ψ a := by
    intro y
    have := h0 y
    dsimp [ψ]
    linarith
  have hbnd := upper_barrier F ψ (fun _ => C + δ) hab hF (fun s _ => hψ s) h0'
    (by
      intro s hs y hmaxy _
      obtain ⟨d, hd, hdc⟩ := hmax s hs y hmaxy
      exact ⟨d, hd, by linarith⟩) t ht x
  have hsmall : δ * (t - a + 1) ≤ ε := by
    calc
      δ * (t - a + 1) ≤ δ * (b - a + 1) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hδ.le
      _ = ε := by dsimp [δ]; field_simp
  dsimp [ψ] at hbnd
  linarith


/-- An affine barrier for a quantity whose derivative is bounded at every spatial maximum. -/
lemma affine_bound_on_half_open_interval (f : ℝ → M → ℝ) (a T B C : ℝ)
    (hc : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (Ico a T ×ˢ univ))
    (h0 : ∀ x, f a x ≤ B)
    (hd : ∀ t ∈ Ioo a T, ∀ x, (∀ y, f t y ≤ f t x) →
      ∃ d, HasDerivAt (fun s => f s x) d t ∧ d ≤ C) :
    ∀ t ∈ Ico a T, ∀ x, f t x ≤ B + C * (t - a) := by
  intro t ht x
  exact affine_bound_of_spatial_max_derivative f ht.1
    (hc.mono (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans_lt ht.2⟩,hp.2⟩)) h0
    (fun s hs y hy => hd s ⟨hs.1,hs.2.trans_lt ht.2⟩ y hy) t ⟨ht.1,le_rfl⟩ x

/-- The dissipative term in the lower energy controls the next energy without
using its initial bound. Sources may be present at both levels. -/
theorem bernstein_window
    (u v du dv Lu Lv : ℝ → M → ℝ) {a B C F G : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G)
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Ico a (a+2) ×ˢ univ))
    (hvc : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Ico a (a+2) ×ˢ univ))
    (hu : ∀ t ∈ Ico a (a+2), ∀ x, 0 ≤ u t x ∧ u t x ≤ B)
    (hv : ∀ t ∈ Ico a (a+2), ∀ x, 0 ≤ v t x)
    (hud : ∀ t ∈ Ioo a (a+2), ∀ x, HasDerivAt (fun s => u s x) (du t x) t)
    (hvd : ∀ t ∈ Ioo a (a+2), ∀ x, HasDerivAt (fun s => v s x) (dv t x) t)
    (hue : ∀ t ∈ Ioo a (a+2), ∀ x, du t x ≤ Lu t x - v t x + C*u t x + F)
    (hve : ∀ t ∈ Ioo a (a+2), ∀ x, dv t x ≤ Lv t x + C*v t x + G)
    (hL : ∀ t ∈ Ioo a (a+2), ∀ x,
      (∀ y, (t-a)*v t y + (1+2*C)*u t y ≤ (t-a)*v t x + (1+2*C)*u t x) →
      (t-a)*Lv t x + (1+2*C)*Lu t x ≤ 0) :
    ∀ x, v (a+1) x ≤ (1+2*C)*B*(1+C) + (1+2*C)*F + 2*G := by
  let A := 1+2*C
  have hA : 0 ≤ A := by dsimp [A]; linarith
  let W : ℝ → M → ℝ := fun t x => (t-a)*v t x + A*u t x
  have hWc : ContinuousOn (fun p : ℝ × M => W p.1 p.2) (Ico a (a+2) ×ˢ univ) :=
    ((continuous_fst.sub continuous_const).continuousOn.mul hvc).add
      (continuousOn_const.mul huc)
  have hW0 : ∀ x, W a x ≤ A*B := by
    intro x
    simpa [W] using mul_le_mul_of_nonneg_left (hu a ⟨le_rfl, by linarith⟩ x).2 hA
  have hWm : ∀ t ∈ Ioo a (a+2), ∀ x, (∀ y, W t y ≤ W t x) →
      ∃ d, HasDerivAt (fun s => W s x) d t ∧ d ≤ A*C*B + A*F + 2*G := by
    intro t ht x hx
    have ht' : t ∈ Ico a (a+2) := ⟨ht.1.le, ht.2⟩
    have hta : 0 ≤ t-a := by linarith [ht.1]
    refine ⟨v t x + (t-a)*dv t x + A*du t x, ?_, ?_⟩
    · convert (((hasDerivAt_id t).sub_const a).mul (hvd t ht x)).add
        ((hud t ht x).const_mul A) using 1
      · rfl
      · simp
    · have h1 := mul_le_mul_of_nonneg_left (hve t ht x) hta
      have h2 := mul_le_mul_of_nonneg_left (hue t ht x) hA
      have h3 := hL t ht x hx
      have h4 : (1+C*(t-a)-A)*v t x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by dsimp [A]; nlinarith [ht.2]) (hv t ht' x)
      have h5 := mul_le_mul_of_nonneg_left (hu t ht' x).2 (mul_nonneg hA hC)
      have h6 := mul_le_mul_of_nonneg_right (show t-a ≤ 2 by linarith [ht.2]) hG
      change (t-a)*Lv t x + A*Lu t x ≤ 0 at h3
      nlinarith
  have hb := affine_bound_on_half_open_interval W a (a+2) (A*B) (A*C*B+A*F+2*G)
    hWc hW0 hWm
  intro x
  have h := hb (a+1) ⟨by linarith, by linarith⟩ x
  have hn := mul_nonneg hA (hu (a+1) ⟨by linarith, by linarith⟩ x).1
  dsimp [W, A] at h hn
  nlinarith

/-- Sliding time windows transfer exponential decay to the next derivative,
including exponentially decaying source terms. -/
theorem bernstein_exponential_decay_with_source
    (u v du dv Lu Lv : ℝ → M → ℝ) {a₀ B C F G δ : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hF : 0 ≤ F) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Ici a₀ ×ˢ univ))
    (hvc : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Ici a₀ ×ˢ univ))
    (hu : ∀ t ≥ a₀, ∀ x, 0 ≤ u t x ∧ u t x ≤ B * Real.exp (-δ*t))
    (hv : ∀ t ≥ a₀, ∀ x, 0 ≤ v t x)
    (hud : ∀ t > a₀, ∀ x, HasDerivAt (fun s => u s x) (du t x) t)
    (hvd : ∀ t > a₀, ∀ x, HasDerivAt (fun s => v s x) (dv t x) t)
    (hue : ∀ t > a₀, ∀ x, du t x ≤ Lu t x - v t x + C*u t x + F*Real.exp (-δ*t))
    (hve : ∀ t > a₀, ∀ x, dv t x ≤ Lv t x + C*v t x + G*Real.exp (-δ*t))
    (hL : ∀ t > a₀, ∀ x, ∀ α β : ℝ,
      (∀ y, α*u t y + β*v t y ≤ α*u t x + β*v t x) → α*Lu t x + β*Lv t x ≤ 0) :
    ∀ t ≥ a₀+1, ∀ x, v t x ≤
      (((1+2*C)*B*(1+C)+(1+2*C)*F+2*G)*Real.exp δ)*Real.exp (-δ*t) := by
  intro t ht x
  have ha : a₀ ≤ t-1 := by linarith
  have hsub : Ico (t-1) (t-1+2) ×ˢ (univ : Set M) ⊆ Ici a₀ ×ˢ univ :=
    fun p hp => ⟨ha.trans hp.1.1, mem_univ _⟩
  have he (s : ℝ) (hs : t-1 ≤ s) : Real.exp (-δ*s) ≤ Real.exp (-δ*(t-1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hδ))
  have h := bernstein_window u v du dv Lu Lv (a := t-1)
    (B := B*Real.exp (-δ*(t-1))) (F := F*Real.exp (-δ*(t-1)))
    (G := G*Real.exp (-δ*(t-1))) hC (by positivity)
    (huc.mono hsub) (hvc.mono hsub)
    (fun s hs y => ⟨(hu s (ha.trans hs.1) y).1,
      (hu s (ha.trans hs.1) y).2.trans (mul_le_mul_of_nonneg_left (he s hs.1) hB)⟩)
    (fun s hs y => hv s (ha.trans hs.1) y)
    (fun s hs y => hud s (ha.trans_lt hs.1) y)
    (fun s hs y => hvd s (ha.trans_lt hs.1) y)
    (fun s hs y => (hue s (ha.trans_lt hs.1) y).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (he s hs.1.le) hF)))
    (fun s hs y => (hve s (ha.trans_lt hs.1) y).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (he s hs.1.le) hG)))
    (by
      intro s hs y hy
      simpa only [add_comm] using hL s (ha.trans_lt hs.1) y (1+2*C) (s-(t-1))
        (by simpa only [add_comm] using hy)) x
  have heq : Real.exp (-δ*(t-1)) = Real.exp δ * Real.exp (-δ*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [sub_add_cancel, heq] at h
  convert h using 1 <;> ring

/-- Joint continuity handles a compact initial interval when a decay estimate
has already been established for all sufficiently large times. -/
theorem global_decay_of_tail (v : ℝ → M → ℝ) {a δ K : ℝ} (_ha : 0 ≤ a)
    (hc : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Ici (0 : ℝ) ×ˢ univ))
    (htail : ∀ t ≥ a, ∀ x, v t x ≤ K*Real.exp (-δ*t)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ x, v t x ≤ B*Real.exp (-δ*t) := by
  have he : Continuous (fun p : ℝ × M => Real.exp (δ*p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hv : ContinuousOn (fun p : ℝ × M => Real.exp (δ*p.1)*v p.1 p.2)
      (Icc (0 : ℝ) a ×ˢ univ) :=
    he.continuousOn.mul (hc.mono (fun p hp => ⟨hp.1.1, hp.2⟩))
  obtain ⟨B₀,hB₀⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set M))).exists_bound_of_continuousOn hv
  refine ⟨max 0 (max B₀ K), le_max_left _ _, fun t ht x => ?_⟩
  by_cases hta : a ≤ t
  · exact (htail t hta x).trans (mul_le_mul_of_nonneg_right
      ((le_max_right B₀ K).trans (le_max_right 0 _)) (Real.exp_pos _).le)
  have hb := hB₀ (t,x) ⟨⟨ht, (not_le.mp hta).le⟩, mem_univ x⟩
  have hb' : Real.exp (δ*t)*v t x ≤ B₀ := (le_abs_self _).trans (by simpa using hb)
  have hn := mul_le_mul_of_nonneg_right hb' (Real.exp_pos (-δ*t)).le
  have hid : Real.exp (δ*t)*v t x*Real.exp (-δ*t) = v t x := by
    rw [mul_comm (Real.exp (δ*t)) (v t x), mul_assoc, ← Real.exp_add]
    simp
  rw [hid] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right
    ((le_max_left B₀ K).trans (le_max_right 0 _)) (Real.exp_pos _).le)

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
