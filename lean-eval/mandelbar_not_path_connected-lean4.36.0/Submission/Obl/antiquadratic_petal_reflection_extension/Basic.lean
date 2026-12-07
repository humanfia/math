import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.RiemannMappingTheorem.Etape2

-- v4.36 port: noncomputable section
noncomputable section


open Complex Set Metric Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.antiquadratic_petal_reflection_extension

abbrev D : Set ℂ := Metric.ball 0 1

lemma zero_mem_D : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one

lemma conj_mem_D {z : ℂ} (hz : z ∈ D) : conj z ∈ D := by
  simpa [mem_ball_zero_iff] using hz

lemma sq_mem_D {z : ℂ} (hz : z ∈ D) : z ^ 2 ∈ D := by
  simpa [mem_ball_zero_iff] using pow_lt_one₀ (norm_nonneg z)
    (mem_ball_zero_iff.mp hz) (by norm_num : (2 : ℕ) ≠ 0)

lemma mem_D_of_sq {z : ℂ} (hz : z ^ 2 ∈ D) : z ∈ D := by
  simpa [mem_ball_zero_iff] using hz

lemma analyticAt_reflected {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (conj z)) :
    AnalyticAt ℂ (fun w => conj (f (conj w))) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(Complex.continuous_conj.tendsto z).eventually
    (Complex.analyticAt_iff_eventually_differentiableAt.mp hf)] with w hw
  exact differentiableAt_conj_conj_iff.mpr hw

/-- A conformal chart with explicit source and target. -/
structure Bihol (P Q : Set ℂ) where
  f : ℂ → ℂ
  g : ℂ → ℂ
  open_source : IsOpen P
  open_target : IsOpen Q
  maps : MapsTo f P Q
  inv_maps : MapsTo g Q P
  left : ∀ z ∈ P, g (f z) = z
  right : ∀ z ∈ Q, f (g z) = z
  analytic : AnalyticOnNhd ℂ f P
  inv_analytic : AnalyticOnNhd ℂ g Q

namespace Bihol

variable {P Q R : Set ℂ}

lemma inj (e : Bihol P Q) : InjOn e.f P := by
  intro x hx y hy he
  rw [← e.left x hx, ← e.left y hy, he]

lemma inv_inj (e : Bihol P Q) : InjOn e.g Q := by
  intro x hx y hy he
  rw [← e.right x hx, ← e.right y hy, he]

lemma image (e : Bihol P Q) : e.f '' P = Q := by
  exact Subset.antisymm e.maps.image_subset (fun z hz => ⟨e.g z, e.inv_maps hz, e.right z hz⟩)

lemma inv_image (e : Bihol P Q) : e.g '' Q = P := by
  exact Subset.antisymm e.inv_maps.image_subset (fun z hz => ⟨e.f z, e.maps hz, e.left z hz⟩)

lemma preconnected (e : Bihol P D) : IsPreconnected P := by
  rw [← e.inv_image]
  exact (convex_ball (0 : ℂ) 1).isPreconnected.image e.g e.inv_analytic.continuousOn

def symm (e : Bihol P Q) : Bihol Q P where
  f := e.g
  g := e.f
  open_source := e.open_target
  open_target := e.open_source
  maps := e.inv_maps
  inv_maps := e.maps
  left := e.right
  right := e.left
  analytic := e.inv_analytic
  inv_analytic := e.analytic

def trans (e : Bihol P Q) (d : Bihol Q R) : Bihol P R where
  f := d.f ∘ e.f
  g := e.g ∘ d.g
  open_source := e.open_source
  open_target := d.open_target
  maps := d.maps.comp e.maps
  inv_maps := e.inv_maps.comp d.inv_maps
  left := by intro z hz; simp only [Function.comp_apply, d.left _ (e.maps hz), e.left _ hz]
  right := by intro z hz; simp only [Function.comp_apply, e.right _ (d.inv_maps hz), d.right _ hz]
  analytic := d.analytic.comp e.analytic e.maps
  inv_analytic := e.inv_analytic.comp d.inv_analytic d.inv_maps

noncomputable def ofOPH (e : OpenPartialHomeomorph ℂ ℂ)
    (hf : AnalyticOnNhd ℂ (fun z => e z) e.source)
    (hg : AnalyticOnNhd ℂ (fun z => e.symm z) e.target) : Bihol e.source e.target where
  f := e
  g := e.symm
  open_source := e.open_source
  open_target := e.open_target
  maps := e.mapsTo
  inv_maps := e.symm.mapsTo
  left := fun _ hz => e.left_inv hz
  right := fun _ hz => e.right_inv hz
  analytic := hf
  inv_analytic := hg

noncomputable def discAut (u : ℂ) (hu : u ∈ D) : Bihol D D where
  f := preΦ u
  g := preΦ (-u)
  open_source := isOpen_ball
  open_target := isOpen_ball
  maps := (φ hu).maps_to
  inv_maps := (φ (neg_in_𝔻 hu)).maps_to
  left := fun _ hz => pre_φ_inv hu hz
  right := by intro z hz; simpa using pre_φ_inv (neg_in_𝔻 hu) hz
  analytic := (φ hu).is_diff.analyticOnNhd isOpen_ball
  inv_analytic := (φ (neg_in_𝔻 hu)).is_diff.analyticOnNhd isOpen_ball

noncomputable def rotate (c : ℂ) (hc : ‖c‖ = 1) : Bihol D D where
  f := fun z => c * z
  g := fun z => c⁻¹ * z
  open_source := isOpen_ball
  open_target := isOpen_ball
  maps := by intro z hz; simpa [mem_ball_zero_iff, norm_mul, hc] using hz
  inv_maps := by intro z hz; simpa [mem_ball_zero_iff, norm_mul, norm_inv, hc] using hz
  left := by
    intro z hz
    have hcz : c ≠ 0 := by intro h; simp [h] at hc
    simp [hcz]
  right := by
    intro z hz
    have hcz : c ≠ 0 := by intro h; simp [h] at hc
    simp [hcz]
  analytic := fun _ _ => analyticAt_const.mul analyticAt_id
  inv_analytic := fun _ _ => analyticAt_const.mul analyticAt_id

end Bihol

/-- Continuous nonvanishing square roots of holomorphic functions are holomorphic. -/
lemma analytic_sqrt {P : Set ℂ} (hP : IsOpen P) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f P) (hg : ContinuousOn g P)
    (he : ∀ z ∈ P, g z ^ 2 = f z) (hne : ∀ z ∈ P, f z ≠ 0) :
    AnalyticOnNhd ℂ g P := by
  apply DifferentiableOn.analyticOnNhd _ hP
  intro z hz
  have hgz : g z ≠ 0 := by intro h; simpa [h] using he z hz |>.trans_ne (hne z hz)
  have hd := HasDerivAt.of_comp_left (hg.continuousAt (hP.mem_nhds hz))
    (hasDerivAt_pow 2 (g z)) (hf z hz).differentiableAt.hasDerivAt
    (by simpa using hgz) (hP.eventually_mem hz |>.mono fun w hw => he w hw)
  exact hd.differentiableAt.differentiableWithinAt

lemma exists_sqrt_disc {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D)
    (hne : ∀ z ∈ D, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g D ∧ ∀ z ∈ D, g z ^ 2 = f z := by
  have hD : IsSimplyConnected D := by
    let : ContractibleSpace D := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, zero_mem_D⟩
    change SimplyConnectedSpace D
    infer_instance
  obtain ⟨g, hg, he⟩ := Complex.exists_continuousOn_pow_eq hD isOpen_ball hf.continuousOn
    (by rintro ⟨z, hz, he⟩; exact hne z hz he) (by norm_num : (2 : ℕ) ≠ 0)
  exact ⟨g, analytic_sqrt isOpen_ball hf hg (fun z _ => he z) hne, fun z _ => he z⟩

lemma eqOn_of_sq_eq {P : Set ℂ} (hP : IsOpen P) (hc : IsPreconnected P)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f P) (hg : AnalyticOnNhd ℂ g P)
    (he : ∀ z ∈ P, f z ^ 2 = g z ^ 2) {v : ℂ} (hv : v ∈ P)
    (hne : f v ≠ 0) (hvfg : f v = g v) : EqOn f g P := by
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg hc hv
  have hsum : f v + g v ≠ 0 := by rw [← hvfg]; intro h; apply hne; linear_combination h / 2
  filter_upwards [hP.eventually_mem hv,
    ((hf v hv).continuousAt.add (hg v hv).continuousAt).eventually_ne hsum] with z hz hn
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (he z hz)).resolve_right (by
    intro h; apply hn; simp [h])

end Submission.Obl.antiquadratic_petal_reflection_extension
