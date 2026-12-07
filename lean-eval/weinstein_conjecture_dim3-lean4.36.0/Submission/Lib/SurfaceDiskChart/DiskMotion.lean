import Mathlib

/-! # Smooth motions supported inside a surface chart -/

noncomputable section
namespace Submission.Lib.SurfaceDiskChart
namespace FiniteChart

open Set Metric Filter Complex
open scoped Topology Manifold ContDiff

/-- A rotation about `m` with angle prescribed as a function of squared radius. -/
def twist (m : ℂ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  m + Complex.exp ((f (normSq (z-m)) : ℂ) * I) * (z-m)

theorem twist_radius (m : ℂ) (f : ℝ → ℝ) (z : ℂ) :
    normSq (twist m f z-m) = normSq (z-m) := by
  simp [twist, normSq_eq_norm_sq]

theorem smooth_twist (m : ℂ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (twist m f) := by
  have hn : ContDiff ℝ ∞ (fun z : ℂ => normSq (z-m)) := by
    simp only [normSq_apply]
    have hr : ContDiff ℝ ∞ (fun z : ℂ => (z-m).re) := Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)
    have hi : ContDiff ℝ ∞ (fun z : ℂ => (z-m).im) := Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)
    exact (hr.mul hr).add (hi.mul hi)
  have hs := Complex.ofRealCLM.contDiff.comp (hf.comp hn)
  exact contDiff_const.add (((Complex.contDiff_exp (𝕜 := ℝ)).comp
    (hs.mul contDiff_const)).mul (contDiff_id.sub contDiff_const))

theorem twist_left (m : ℂ) (f : ℝ → ℝ) (z : ℂ) :
    twist m (fun r => -f r) (twist m f z) = z := by
  rw [twist, twist_radius]
  simp [twist,neg_mul,Complex.exp_neg]

/-- The inverse twist through the negative angle works at every radius. -/
def twistDiffeomorph (m : ℂ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ where
  toFun := twist m f
  invFun := twist m (fun r => -f r)
  left_inv := twist_left m f
  right_inv z := by simpa using twist_left m (fun r => -f r) z
  contMDiff_toFun := (smooth_twist m hf).contMDiff
  contMDiff_invFun := (smooth_twist m hf.neg).contMDiff

/-- A half-turn about the midpoint sends any sufficiently nearby point to its
partner. The angle vanishes before the boundary of the prescribed disk. -/
theorem local_twist (x : ℂ) {R : ℝ} (hR : 0 < R) {y : ℂ} (hy : y ∈ ball x (R/2)) :
    ∃ d : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ, d x = y ∧ ∀ z ∉ closedBall x R, d z = z := by
  let m : ℂ := (x+y)/2
  have hmid : dist x m < R/4 := by
    have he : x-m = (x-y)/2 := by dsimp [m]; ring
    rw [dist_eq_norm, he, norm_div]
    have hd := mem_ball.mp hy
    rw [dist_comm, dist_eq_norm] at hd
    norm_num
    linarith
  let φ : ContDiffBump (0 : ℝ) := ⟨(R/4)^2,(R/2)^2,by positivity,by nlinarith [sq_pos_of_pos hR]⟩
  let f (s : ℝ) := Real.pi * φ s
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul φ.contDiff
  refine ⟨twistDiffeomorph m f hf, ?_, ?_⟩
  · change m + Complex.exp ((Real.pi * φ (normSq (x-m)) : ℝ) * I) * (x-m) = y
    have hb : normSq (x-m) ∈ closedBall 0 φ.rIn := by
      rw [mem_closedBall_zero_iff,Real.norm_of_nonneg (normSq_nonneg _),normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt (by simpa [dist_eq_norm] using hmid)) _
    rw [φ.one_of_mem_closedBall hb, mul_one, exp_pi_mul_I]
    dsimp [m]
    ring
  · intro z hz
    have hdist : R < dist z x := lt_of_not_ge (fun h => hz (mem_closedBall.mpr h))
    have hbound : R/2 ≤ dist z m := by linarith [dist_triangle_right z x m]
    have hstep : φ.rOut ≤ dist (normSq (z-m)) 0 := by
      rw [Real.dist_0_eq_abs,abs_of_nonneg (normSq_nonneg _),normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (by positivity) (by simpa [dist_eq_norm] using hbound) _
    change m + Complex.exp ((Real.pi * φ (normSq (z-m)) : ℝ) * I) * (z-m) = z
    simp [φ.zero_of_le_dist hstep]

abbrev SurfaceModel := Fin 2 → ℝ

/-- Real surface charts, written with a single complex coordinate. -/
def complexChart {M : Type*} [TopologicalSpace M] [ChartedSpace SurfaceModel M]
    [IsManifold 𝓘(ℝ,SurfaceModel) ∞ M] (p : M) :
    PartialDiffeomorph 𝓘(ℝ,SurfaceModel) 𝓘(ℝ,ℂ) M ℂ ∞ :=
  let A : PartialDiffeomorph 𝓘(ℝ,SurfaceModel) 𝓘(ℝ,SurfaceModel) M SurfaceModel ∞ := {
    toPartialEquiv := (chartAt SurfaceModel p).toPartialEquiv
    open_source := (chartAt SurfaceModel p).open_source
    open_target := (chartAt SurfaceModel p).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }
  let L := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm
  A.trans L.toDiffeomorph.toPartialDiffeomorph

theorem mem_complexChart {M : Type*} [TopologicalSpace M] [ChartedSpace SurfaceModel M]
    [IsManifold 𝓘(ℝ,SurfaceModel) ∞ M] (p : M) : p ∈ (complexChart p).source :=
  ⟨mem_chart_source SurfaceModel p,Set.mem_univ _⟩

/-- Conjugate a plane diffeomorphism by a partial smooth chart and extend it by
the identity. A compact support strictly inside the chart makes the extension
smooth at all points of the chart boundary. -/
theorem transplant {M : Type*} [TopologicalSpace M] [ChartedSpace SurfaceModel M] [T2Space M]
    (e : PartialDiffeomorph 𝓘(ℝ,SurfaceModel) 𝓘(ℝ,ℂ) M ℂ ∞)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (d : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ) (hfix : ∀ z ∉ K, d z = z) :
    ∃ g : M ≃ₘ⟮𝓘(ℝ,SurfaceModel),𝓘(ℝ,SurfaceModel)⟯ M,
      (∀ x ∈ e.source, g x = e.symm (d (e x))) ∧ (∀ x ∉ e.symm '' K, g x = x) := by
  classical
  let q := e.toOpenPartialHomeomorph
  let F (d : ℂ → ℂ) (x : M) := if x ∈ q.source then q.symm (d (q x)) else x
  have hKi : IsCompact (q.symm '' K) := hK.image_of_continuousOn (q.symm.continuousOn.mono hKt)
  have hinv (z : ℂ) (hz : z ∉ K) : d.symm z = z := by
    calc
      d.symm z = d.symm (d z) := congrArg d.symm (hfix z hz).symm
      _ = z := d.symm_apply_apply _
  have hpres (g : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ) (hg : ∀ z ∉ K, g z = z) :
      MapsTo g q.target q.target := by
    intro z hz
    by_contra h
    exact h ((g.injective (hg (g z) (fun hh => h (hKt hh)))).symm ▸ hz)
  have hfid (g : ℂ → ℂ) (hg : ∀ z ∉ K, g z = z) (x : M) (hx : x ∉ q.symm '' K) : F g x = x := by
    by_cases hs : x ∈ q.source
    · have hq : q x ∉ K := fun h => hx ⟨q x,h,q.left_inv hs⟩
      simp [F,hs,hg _ hq,q.left_inv hs]
    · simp [F,hs]
  have hsm (g : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ) (hg : ∀ z ∉ K, g z = z) :
      ContMDiff 𝓘(ℝ,SurfaceModel) 𝓘(ℝ,SurfaceModel) ∞ (F g) := by
    intro x
    by_cases hx : x ∈ q.source
    · have h₁ : ContMDiffAt 𝓘(ℝ,SurfaceModel) 𝓘(ℝ,ℂ) ∞ q x :=
        e.contMDiffOn.contMDiffAt (q.open_source.mem_nhds hx)
      have h₂ : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceModel) ∞ q.symm (g (q x)) :=
        e.symm.contMDiffOn.contMDiffAt (q.open_target.mem_nhds (hpres g hg (q.map_source hx)))
      apply ((h₂.comp x (g.contMDiff.contMDiffAt.comp x h₁))).congr_of_eventuallyEq
      filter_upwards [q.open_source.mem_nhds hx] with y hy
      simp [F,hy]
    · have hxi : x ∉ q.symm '' K := by
        rintro ⟨z,hz,rfl⟩
        exact hx (q.map_target (hKt hz))
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [hKi.isClosed.isOpen_compl.mem_nhds hxi] with y hy
      exact hfid g hg y hy
  have hleft (g j : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ) (hg : ∀ z ∉ K, g z = z)
      (hj : Function.LeftInverse j g) : Function.LeftInverse (F j) (F g) := by
    intro x
    by_cases hx : x ∈ q.source
    · have ht := hpres g hg (q.map_source hx)
      simp [F,hx,q.map_target ht,q.right_inv ht,hj (q x),q.left_inv hx]
    · simp [F,hx]
  let g : M ≃ₘ⟮𝓘(ℝ,SurfaceModel),𝓘(ℝ,SurfaceModel)⟯ M := {
    toFun := F d, invFun := F d.symm,
    left_inv := hleft d d.symm hfix d.symm_apply_apply
    right_inv := hleft d.symm d hinv d.apply_symm_apply
    contMDiff_toFun := hsm d hfix, contMDiff_invFun := hsm d.symm hinv }
  exact ⟨g,fun x hx => ite_eq_left hx,hfid d hfix⟩

end FiniteChart
end Submission.Lib.SurfaceDiskChart
