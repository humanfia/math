import Mathlib

namespace Submission.Obl.Piccirillo__sliceOfTraceEmbedding

open Set Filter Function Metric
open scoped Topology ContDiff

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pointwise smoothness and injectivity of the derivative. -/
structure RegularAt (f : E → F) (x : E) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  inj : Injective (fderiv ℝ f x)

theorem RegularAt.comp {f : E → F} {g : F → G} {x : E}
    (hg : RegularAt g (f x)) (hf : RegularAt f x) : RegularAt (g ∘ f) x := by
  refine ⟨hg.smooth.comp x hf.smooth, ?_⟩
  rw [fderiv_comp _ (hg.smooth.differentiableAt (by simp)) (hf.smooth.differentiableAt (by simp))]
  exact hg.inj.comp hf.inj

theorem RegularAt.congr {f g : E → F} {x : E} (hf : RegularAt f x) (h : g =ᶠ[𝓝 x] f) :
    RegularAt g x := ⟨hf.smooth.congr_of_eventuallyEq h, h.fderiv_eq (𝕜 := ℝ) ▸ hf.inj⟩

theorem regularAt_id (x : E) : RegularAt id x := by
  exact ⟨contDiffAt_id, by simpa using (injective_id : Injective (id : E → E))⟩

theorem regularAt_of_leftInverse {f : E → F} {g : F → E} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : DifferentiableAt ℝ g (f x))
    (hinv : g ∘ f =ᶠ[𝓝 x] id) : RegularAt f x := by
  have eq := hinv.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hg (hf.differentiableAt (by simp)), fderiv_id] at eq
  exact ⟨hf, Injective.of_comp (f := fderiv ℝ g (f x)) (by
    change Injective ((fderiv ℝ g (f x)).comp (fderiv ℝ f x))
    rw [eq]
    exact injective_id)⟩

/-- Homothety of ratio t about c. -/
def dilate (c : E) (t : ℝ) (x : E) := c + t • (x - c)

theorem dilate_mul (c : E) (t u : ℝ) (x : E) :
    dilate c t (dilate c u x) = dilate c (t*u) x := by
  simp [dilate, smul_smul]

theorem regularAt_dilate (c : E) {t : ℝ} (ht : t ≠ 0) (x : E) :
    RegularAt (dilate c t) x := by
  apply regularAt_of_leftInverse (g := dilate c t⁻¹)
  · unfold dilate
    fun_prop
  · unfold dilate
    fun_prop
  · exact Eventually.of_forall (fun y => by simp [comp_apply, ht, dilate])

theorem injective_dilate (c : E) {t : ℝ} (ht : t ≠ 0) : Injective (dilate c t) :=
  (show LeftInverse (dilate c t⁻¹) (dilate c t) from fun x => by
    simp [ht, dilate]).injective

/-- A regular injective chart in its own dimension has an open image and a smooth inverse. -/
theorem inverse_chart [FiniteDimensional ℝ E] {U : Set E} (ho : IsOpen U) {b : E → E}
    (hi : InjOn b U) (hr : ∀ x ∈ U, RegularAt b x) :
    IsOpen (b '' U) ∧ ∀ y ∈ b '' U, RegularAt (invFunOn b U) y := by
  have localChart (x : E) (hx : x ∈ U) : ∃ V ∈ 𝓝 (b x), V ⊆ b '' U ∧
      RegularAt (invFunOn b U) (b x) := by
    let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ b x)
      (LinearMap.ker_eq_bot.mpr (hr x hx).inj)
      (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective
        (f := (fderiv ℝ b x).toLinearMap) (hr x hx).inj))
    have hd : HasFDerivAt b (L : E →L[ℝ] E) x := ((hr x hx).smooth.differentiableAt (by simp)).hasFDerivAt
    let s := (hr x hx).smooth
    let e := s.toOpenPartialHomeomorph b hd (by simp)
    have hx' : x ∈ e.source := s.mem_toOpenPartialHomeomorph_source hd (by simp)
    have hy : b x ∈ e.target := e.map_source hx'
    have hlog : e.symm (b x) = x := e.left_inv hx'
    have hV : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (b x) :=
      inter_mem (e.open_target.mem_nhds hy) ((e.symm.continuousAt hy).preimage_mem_nhds
        (by rw [hlog]; exact ho.mem_nhds hx))
    refine ⟨_, hV, ?_, ?_⟩
    · intro y hy'
      exact ⟨e.symm y, hy'.2, e.right_inv hy'.1⟩
    · have heq : invFunOn b U =ᶠ[𝓝 (b x)] e.symm := by
        filter_upwards [hV] with y hy'
        rw [← hi.leftInvOn_invFunOn hy'.2, show b (e.symm y) = y from e.right_inv hy'.1]
      have hs : ContDiffAt ℝ ∞ e.symm (b x) := s.to_localInverse hd (by simp)
      refine RegularAt.congr (f := e.symm) ?_ heq
      apply regularAt_of_leftInverse (g := b) hs
      · rw [hlog]
        exact s.differentiableAt (by simp)
      · filter_upwards [e.open_target.mem_nhds hy] with y hy'
        exact e.right_inv hy'
  constructor
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨V,hV,hsub,-⟩ := localChart x hx
    exact mem_of_superset hV hsub
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨V,hV,hsub,hreg⟩ := localChart x hx
    exact hreg

end Submission.Obl.Piccirillo__sliceOfTraceEmbedding
