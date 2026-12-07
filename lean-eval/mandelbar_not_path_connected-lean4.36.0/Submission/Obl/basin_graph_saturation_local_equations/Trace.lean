import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.FatouPreimages

/-!
# Push-forward of holomorphic functions by a polynomial: the trace

Let `p` be a nonconstant polynomial mapping a bounded open set `Z` onto an open set `W`, with
`p (frontier Z)` disjoint from `W`. For a bounded holomorphic `φ` on `Z`, the average of `φ`
over the fibres `p⁻¹(x) ∩ Z` is holomorphic on `W`: off the finitely many critical values the
fibre consists of the values of finitely many local inverse branches (a compactness argument
using that `p (frontier Z)` misses `W`), and at the critical values the singularities are
removable. If `φ` is constant on a fibre, the average takes that value.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric

/-- The critical values of a polynomial. -/
noncomputable def critVals (p : Polynomial ℂ) : Finset ℂ :=
  (Polynomial.derivative p).roots.toFinset.image (fun w => p.eval w)

/-- The fibre of `x` in `Z`. -/
noncomputable def fibre (p : Polynomial ℂ) (Z : Set ℂ) (x : ℂ) : Finset ℂ :=
  open Classical in ((p - Polynomial.C x).roots.toFinset).filter (· ∈ Z)

variable {p : Polynomial ℂ}

lemma derivative_ne_zero_of_natDegree_pos (hp : 0 < p.natDegree) : Polynomial.derivative p ≠ 0 := by
  intro h
  have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h
  omega

lemma mem_critVals_of (hp : 0 < p.natDegree) {w : ℂ}
    (hw : (Polynomial.derivative p).eval w = 0) : p.eval w ∈ critVals p :=
  Finset.mem_image.mpr ⟨w, Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (derivative_ne_zero_of_natDegree_pos hp)).mpr hw), rfl⟩

lemma mem_fibre (hp : 0 < p.natDegree) {Z : Set ℂ} {x w : ℂ} :
    w ∈ fibre p Z x ↔ w ∈ Z ∧ p.eval w = x := by
  classical
  have hne : p - Polynomial.C x ≠ 0 := by
    intro h
    have : (p - Polynomial.C x).natDegree = p.natDegree := by
      rw [Polynomial.natDegree_sub_C]
    rw [h, Polynomial.natDegree_zero] at this
    omega
  simp only [fibre, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hne,
    Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
  exact and_comm

/-- **Local structure of fibres** off the critical values. -/
lemma fibre_local (hp : 0 < p.natDegree) {Z W : Set ℂ} (hZo : IsOpen Z)
    (hZb : Bornology.IsBounded Z) (hbdry : ∀ w ∈ frontier Z, p.eval w ∉ W) {x₀ : ℂ}
    (hx₀W : x₀ ∈ W) (hx₀ : x₀ ∉ critVals p) :
    ∃ r > (0 : ℝ), ∃ g : ℂ → ℂ → ℂ, (∀ w ∈ fibre p Z x₀, DifferentiableOn ℂ (g w) (ball x₀ r) ∧
      MapsTo (g w) (ball x₀ r) Z) ∧
      ∀ x ∈ ball x₀ r, fibre p Z x = (fibre p Z x₀).image (fun w => g w x) ∧
        InjOn (fun w => g w x) (fibre p Z x₀) := by
  classical
  set P := fibre p Z x₀ with hP
  have hcrit_ne : ∀ w ∈ P, (Polynomial.derivative p).eval w ≠ 0 := by
    intro w hw h0
    have := mem_critVals_of hp h0
    rw [((mem_fibre hp).mp hw).2] at this
    exact hx₀ this
  -- a disc around `x₀` free of critical values
  obtain ⟨r₁, hr₁, hr₁le⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.finite_positive_common_bound (critVals p)
      (r := fun v => dist x₀ v) (fun v hv => dist_pos.mpr (fun h => hx₀ (h ▸ hv)))
  have hcritball : ∀ w : ℂ, p.eval w ∈ ball x₀ r₁ → (Polynomial.derivative p).eval w ≠ 0 := by
    intro w hw h0
    have := hr₁le _ (mem_critVals_of hp h0)
    rw [mem_ball, dist_comm] at hw
    linarith
  -- inverse branches
  have hbranch : ∀ w ∈ P, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball x₀ r₁) ∧ g x₀ = w ∧
      (∀ x ∈ ball x₀ r₁, p.eval (g x) = x) ∧ InjOn g (ball x₀ r₁) := fun w hw =>
    Submission.Obl.parabolic_basin_jordan_boundary.polynomial_inverse_on_ball_at p hr₁
      (mem_ball_self hr₁) ((mem_fibre hp).mp hw).2 hcritball
  choose! g hgd hgx₀ hgp hginj using hbranch
  -- injectivity radii, room inside `Z`, and separation of the fibre
  have hrad : ∀ w ∈ P, ∃ ε > (0 : ℝ), InjOn (fun u => p.eval u) (ball w ε) ∧ ball w ε ⊆ Z := by
    intro w hw
    obtain ⟨ε₁, hε₁, hinjp⟩ := exists_injOn_ball_of_deriv_ne_zero (Polynomial.differentiable p)
      (by rw [Polynomial.deriv]; exact hcrit_ne w hw)
    obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.mp hZo w ((mem_fibre hp).mp hw).1
    exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, hinjp.mono (ball_subset_ball (min_le_left _ _)),
      (ball_subset_ball (min_le_right _ _)).trans hball⟩
  choose! εw hεw hεinj hεZ using hrad
  obtain ⟨ε₁, hε₁, hε₁le⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.finite_positive_common_bound P (r := εw) hεw
  obtain ⟨ε₂, hε₂, hε₂le⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.finite_positive_common_bound P.offDiag
      (r := fun q => dist q.1 q.2 / 2) (fun q hq => by
        have := (Finset.mem_offDiag.mp hq).2.2
        have : 0 < dist q.1 q.2 := dist_pos.mpr this
        positivity)
  set ε := min ε₁ ε₂ with hε
  have hεpos : 0 < ε := lt_min hε₁ hε₂
  -- continuity of the branches at `x₀`
  have hcont : ∀ w ∈ P, ∃ r₂ > (0 : ℝ), ∀ x ∈ ball x₀ r₂, g w x ∈ ball w ε := by
    intro w hw
    have hc : ContinuousAt (g w) x₀ :=
      ((hgd w hw).differentiableAt (ball_mem_nhds x₀ hr₁)).continuousAt
    obtain ⟨r₂, hr₂, h⟩ := Metric.continuousAt_iff.mp hc ε hεpos
    refine ⟨r₂, hr₂, fun x hx => ?_⟩
    have := h (mem_ball.mp hx)
    rwa [hgx₀ w hw] at this
  choose! r₂ hr₂ hr₂g using hcont
  obtain ⟨r₃, hr₃, hr₃le⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.finite_positive_common_bound P (r := r₂) hr₂
  -- no other preimages near `x₀`: compactness of the rest of `closure Z`
  set C : Set ℂ := closure Z ∩ (⋃ w ∈ P, ball w ε)ᶜ with hC
  have hCc : IsCompact C :=
    hZb.isCompact_closure.inter_right (isOpen_biUnion fun _ _ => isOpen_ball).isClosed_compl
  have hx₀C : x₀ ∉ (fun u => p.eval u) '' C := by
    rintro ⟨y, ⟨hycl, hyU⟩, hyx⟩
    by_cases hyZ : y ∈ Z
    · apply hyU
      exact mem_iUnion₂.mpr ⟨y, (mem_fibre hp).mpr ⟨hyZ, hyx⟩, mem_ball_self hεpos⟩
    · have hyfr : y ∈ frontier Z := ⟨hycl, fun h => hyZ (interior_subset h)⟩
      have hyx' : p.eval y = x₀ := hyx
      exact hbdry y hyfr (by rw [hyx']; exact hx₀W)
  have hCimg : IsClosed ((fun u => p.eval u) '' C) :=
    (hCc.image (Polynomial.continuous p)).isClosed
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hCimg.isOpen_compl x₀ hx₀C
  refine ⟨min (min r₁ r₃) δ, lt_min (lt_min hr₁ hr₃) hδ, g, fun w hw => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · exact (hgd w hw).mono (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
  · intro x hx
    have hx' : x ∈ ball x₀ (r₂ w) := ball_subset_ball
      (((min_le_left _ _).trans (min_le_right _ _)).trans (hr₃le w hw)) hx
    exact hεZ w hw (ball_subset_ball ((min_le_left _ _).trans (hε₁le w hw)) (hr₂g w hw x hx'))
  · have hxr₁ : x ∈ ball x₀ r₁ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
    have hnear : ∀ w ∈ P, g w x ∈ ball w ε := fun w hw =>
      hr₂g w hw x (ball_subset_ball (((min_le_left _ _).trans (min_le_right _ _)).trans
        (hr₃le w hw)) hx)
    have hinjg : InjOn (fun w => g w x) P := by
      intro w hw w' hw' heq
      by_contra hne
      have h1 := mem_ball.mp (hnear w hw)
      have h2 := mem_ball.mp (hnear w' hw')
      simp only at heq
      rw [heq] at h1
      have h3 := hε₂le (w, w') (Finset.mem_offDiag.mpr ⟨hw, hw', hne⟩)
      have := dist_triangle w (g w' x) w'
      rw [dist_comm w (g w' x)] at this
      simp only at h3
      linarith [min_le_right ε₁ ε₂]
    refine ⟨?_, hinjg⟩
    ext u
    rw [Finset.mem_image, mem_fibre hp]
    constructor
    · rintro ⟨huZ, hux⟩
      -- `u` lies near some point of the fibre of `x₀`
      have huC : u ∉ C := by
        intro huC
        apply hδball (mem_ball.mpr ?_) ⟨u, huC, hux⟩
        rw [mem_ball] at hx
        exact lt_of_lt_of_le hx (min_le_right _ _)
      have hu : u ∈ ⋃ w ∈ P, ball w ε := by
        by_contra hu
        exact huC ⟨subset_closure huZ, hu⟩
      obtain ⟨w, hw, huw⟩ := mem_iUnion₂.mp hu
      refine ⟨w, hw, ?_⟩
      have h1 : g w x ∈ ball w (εw w) :=
        ball_subset_ball ((min_le_left _ _).trans (hε₁le w hw)) (hnear w hw)
      have h2 : u ∈ ball w (εw w) := ball_subset_ball ((min_le_left _ _).trans (hε₁le w hw)) huw
      exact hεinj w hw h1 h2 (by simp only; rw [hgp w hw x hxr₁, hux])
    · rintro ⟨w, hw, rfl⟩
      refine ⟨hεZ w hw (ball_subset_ball ((min_le_left _ _).trans (hε₁le w hw)) (hnear w hw)), ?_⟩
      exact hgp w hw x hxr₁

/-- **The trace.** -/
theorem exists_trace (hp : 0 < p.natDegree) {Z W : Set ℂ} (hZo : IsOpen Z)
    (hZb : Bornology.IsBounded Z) (hWo : IsOpen W)
    (hbdry : ∀ w ∈ frontier Z, p.eval w ∉ W) (hsurj : ∀ x ∈ W, ∃ w ∈ Z, p.eval w = x)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ Z) {M : ℝ} (hM : ∀ w ∈ Z, ‖φ w‖ ≤ M) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h W ∧ ∀ x ∈ W, x ∉ critVals p →
      ∀ v : ℂ, (∀ w ∈ Z, p.eval w = x → φ w = v) → h x = v := by
  classical
  let h₀ : ℂ → ℂ := fun x => (∑ w ∈ fibre p Z x, φ w) / (fibre p Z x).card
  have hcard : ∀ x ∈ W, 0 < (fibre p Z x).card := by
    intro x hx
    obtain ⟨w, hw, hwx⟩ := hsurj x hx
    exact Finset.card_pos.mpr ⟨w, (mem_fibre hp).mpr ⟨hw, hwx⟩⟩
  -- holomorphy of the average off the critical values
  have hdiff₀ : ∀ x₀ ∈ W, x₀ ∉ critVals p → DifferentiableAt ℂ h₀ x₀ := by
    intro x₀ hx₀W hx₀
    obtain ⟨r, hr, g, hg, hloc⟩ := fibre_local hp hZo hZb hbdry hx₀W hx₀
    have heq : h₀ =ᶠ[𝓝 x₀] fun x =>
        (∑ w ∈ fibre p Z x₀, φ (g w x)) / (fibre p Z x₀).card := by
      filter_upwards [ball_mem_nhds x₀ hr] with x hx
      obtain ⟨hfib, hinjg⟩ := hloc x hx
      simp only [h₀]
      rw [hfib, Finset.sum_image (fun w hw w' hw' h => hinjg hw hw' h),
        Finset.card_image_of_injOn hinjg]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    refine DifferentiableAt.div_const ?_ _
    refine DifferentiableAt.fun_sum fun w hw => ?_
    have hgw := ((hg w hw).1.differentiableAt (ball_mem_nhds x₀ hr))
    have hφw : DifferentiableAt ℂ φ (g w x₀) :=
      (hφ (g w x₀) ((hg w hw).2 (mem_ball_self hr))).differentiableAt
        (hZo.mem_nhds ((hg w hw).2 (mem_ball_self hr)))
    exact hφw.comp x₀ hgw
  -- boundedness
  have hbdd : ∀ x ∈ W, ‖h₀ x‖ ≤ M := by
    intro x hx
    have hc := hcard x hx
    simp only [h₀]
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hc)]
    calc ‖∑ w ∈ fibre p Z x, φ w‖ ≤ ∑ w ∈ fibre p Z x, ‖φ w‖ := norm_sum_le _ _
      _ ≤ ∑ _w ∈ fibre p Z x, M :=
          Finset.sum_le_sum fun w hw => hM w ((mem_fibre hp).mp hw).1
      _ = M * (fibre p Z x).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  let h : ℂ → ℂ := fun x => if x ∈ critVals p then limUnder (𝓝[≠] x) h₀ else h₀ x
  refine ⟨h, fun x₀ hx₀W => ?_, fun x hxW hx v hv => ?_⟩
  · by_cases hx₀ : x₀ ∈ critVals p
    · -- removable singularity at a critical value
      obtain ⟨ρ, hρ, hρle⟩ :=
        Submission.Obl.parabolic_basin_jordan_boundary.finite_positive_common_bound
          ((critVals p).erase x₀) (r := fun v => dist x₀ v)
          (fun v hv => dist_pos.mpr (Finset.ne_of_mem_erase hv).symm)
      obtain ⟨ρ', hρ', hρ'W⟩ := Metric.isOpen_iff.mp hWo x₀ hx₀W
      set s := ball x₀ (min ρ ρ') with hs
      have hsx : s ∈ 𝓝 x₀ := ball_mem_nhds x₀ (lt_min hρ hρ')
      have hsW : s ⊆ W := (ball_subset_ball (min_le_right _ _)).trans hρ'W
      have hcv : ∀ x ∈ s, x ≠ x₀ → x ∉ critVals p := by
        intro x hx hne hxc
        have := hρle x (Finset.mem_erase.mpr ⟨hne, hxc⟩)
        rw [mem_ball, dist_comm] at hx
        linarith [min_le_left ρ ρ']
      have hd : DifferentiableOn ℂ h₀ (s \ {x₀}) := fun x hx =>
        (hdiff₀ x (hsW hx.1) (hcv x hx.1 hx.2)).differentiableWithinAt
      have hb : BddAbove (norm ∘ h₀ '' (s \ {x₀})) :=
        ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hbdd x (hsW hx.1)⟩
      have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove hsx hd hb
      have heq : EqOn h (update h₀ x₀ (limUnder (𝓝[≠] x₀) h₀)) s := by
        intro x hx
        by_cases hxx : x = x₀
        · subst hxx; simp [h, hx₀]
        · simp only [h, if_neg (hcv x hx hxx), update_of_ne hxx]
      exact ((hupd.congr heq).differentiableAt hsx).differentiableWithinAt
    · have hopen : IsOpen ((critVals p : Set ℂ)ᶜ) := (critVals p).finite_toSet.isClosed.isOpen_compl
      have heq : h =ᶠ[𝓝 x₀] h₀ := by
        filter_upwards [hopen.mem_nhds hx₀] with x hx
        simp only [h, if_neg (show x ∉ critVals p from hx)]
      exact ((hdiff₀ x₀ hx₀W hx₀).congr_of_eventuallyEq heq).differentiableWithinAt
  · simp only [h, if_neg hx, h₀]
    have hc := hcard x hxW
    rw [Finset.sum_congr rfl (fun w hw => hv w ((mem_fibre hp).mp hw).1 ((mem_fibre hp).mp hw).2),
      Finset.sum_const, nsmul_eq_mul]
    have hc' : ((fibre p Z x).card : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp

end Submission.Obl.basin_graph_saturation_local_equations
