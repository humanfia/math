import Submission.Lib.Brenier.CyclicPotential
import Submission.Obl.Root.MonotoneGradient

/-! A Lipschitz cyclic relation with dense source is the graph of a C1 convex gradient. -/

open Set Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.LipschitzSupport

section Extension
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace F]

/-- A relation that is Lipschitz in its first coordinate extends from a dense
source projection to a unique globally Lipschitz map. -/
theorem exists_lipschitz_extension {Γ : Set (E × F)} (hd : Dense (Prod.fst '' Γ))
    {K : NNReal} (hK : ∀ p ∈ Γ, ∀ q ∈ Γ, ‖p.2-q.2‖ ≤ (K:ℝ)*‖p.1-q.1‖) :
    ∃ T : E → F, LipschitzWith K T ∧ ∀ p ∈ Γ, T p.1 = p.2 := by
  have hex : ∀ x : Prod.fst '' Γ, ∃ y : F, (x.val,y) ∈ Γ := by
    rintro ⟨x,p,hp,rfl⟩
    exact ⟨p.2,hp⟩
  choose g hg using hex
  have hgK : LipschitzWith K g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Subtype.dist_eq, dist_eq_norm] using hK _ (hg x) _ (hg y)
  refine ⟨hd.extend g, hd.lipschitzWith_extend hgK, ?_⟩
  intro p hp
  let x : Prod.fst '' Γ := ⟨p.1, mem_image_of_mem Prod.fst hp⟩
  have he : g x = p.2 := by
    have hz : ‖g x-p.2‖ ≤ 0 := by simpa [x] using hK _ (hg x) p hp
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)
  exact (hd.extend_eq hgK.continuous x).trans he

end Extension

section Potential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A continuous field of supporting vectors is the derivative of its potential. -/
theorem hasFDerivAt_of_continuous_support {φ : E → ℝ} {T : E → E}
    (hT : Continuous T)
    (hs : ∀ x z, φ x + inner ℝ (T x) (z-x) ≤ φ z) (x : E) :
    HasFDerivAt φ (innerSL ℝ (T x)) x := by
  have hrem (y : E) : ‖φ y-φ x-inner ℝ (T x) (y-x)‖ ≤ ‖T y-T x‖*‖y-x‖ := by
    have hl := hs x y
    have hu := hs y x
    have hxy : inner ℝ (T y) (x-y) = -inner ℝ (T y) (y-x) := by
      rw [← inner_neg_right, neg_sub]
    rw [hxy] at hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hb := real_inner_le_norm (T y-T x) (y-x)
    rw [inner_sub_left] at hb
    linarith
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have ht : Tendsto (fun y => ‖T y-T x‖) (𝓝 x) (𝓝 0) := by
    have hh : ContinuousAt (fun y => ‖T y-T x‖) x :=
      (hT.continuousAt.sub continuousAt_const).norm
    simpa only [sub_self, norm_zero] using hh.tendsto
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with y hy
  exact (hrem y).trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))

/-- A finite continuous convex potential becomes C1 when its supporting relation
has a common Lipschitz bound and dense source projection. -/
theorem contDiff_of_lipschitz_support [CompleteSpace E]
    {Γ : Set (E × E)} (hd : Dense (Prod.fst '' Γ)) {K : NNReal}
    (hK : ∀ p ∈ Γ, ∀ q ∈ Γ, ‖p.2-q.2‖ ≤ (K:ℝ)*‖p.1-q.1‖)
    {φ : E → ℝ} (hφ : Continuous φ)
    (hs : ∀ p ∈ Γ, ∀ z, φ p.1 + inner ℝ p.2 (z-p.1) ≤ φ z) :
    ContDiff ℝ 1 φ ∧ LipschitzWith K (gradient φ) ∧
      ∀ p ∈ Γ, gradient φ p.1 = p.2 := by
  obtain ⟨T,hT,hΓ⟩ := exists_lipschitz_extension hd hK
  have hsupport (x z : E) : φ x + inner ℝ (T x) (z-x) ≤ φ z := by
    apply hd.induction (P := fun x => φ x + inner ℝ (T x) (z-x) ≤ φ z) ?_ ?_ x
    · rintro y ⟨p,hp,rfl⟩
      rw [hΓ p hp]
      exact hs p hp z
    · exact isClosed_le (hφ.add (hT.continuous.inner (continuous_const.sub continuous_id)))
        continuous_const
  have hderiv (x : E) := hasFDerivAt_of_continuous_support hT.continuous hsupport x
  have hgrad : gradient φ = T := by
    funext x
    rw [gradient, (hderiv x).fderiv]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply (T x)
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨fun x => innerSL ℝ (T x),
    (innerSL ℝ).continuous.comp hT.continuous, hderiv⟩, ?_, ?_⟩
  · rw [hgrad]
    exact hT
  · simpa only [hgrad] using hΓ

/-- Quantitative cyclic support yields a global C1 convex-gradient extension. -/
theorem exists_convex_lipschitz_gradient [FiniteDimensional ℝ E]
    {Γ : Set (E × E)} (hd : Dense (Prod.fst '' Γ)) {K : NNReal}
    (hK : ∀ p ∈ Γ, ∀ q ∈ Γ, ‖p.2-q.2‖ ≤ (K:ℝ)*‖p.1-q.1‖)
    (hcyc : Submission.Lib.Brenier.CyclicPotential.IsCyclicallyMonotone Γ) :
    ∃ φ : E → ℝ, ConvexOn ℝ univ φ ∧ ContDiff ℝ 1 φ ∧
      LipschitzWith K (gradient φ) ∧ ∀ p ∈ Γ, gradient φ p.1 = p.2 := by
  obtain ⟨φ,hconv,hcont,hs⟩ :=
    Submission.Lib.Brenier.CyclicPotential.exists_convex_potential hcyc hd
  obtain ⟨hc,hK,hΓ⟩ := contDiff_of_lipschitz_support hd hK hcont hs
  exact ⟨φ,hconv,hc,hK,hΓ⟩

/-- Strong monotonicity on a relation passes to a continuous extension. -/
theorem strongly_monotone_of_relation {Γ : Set (E × E)} (hd : Dense (Prod.fst '' Γ))
    {T : E → E} (hT : Continuous T) (hΓ : ∀ p ∈ Γ, T p.1 = p.2) {c : ℝ}
    (hc : ∀ p ∈ Γ, ∀ q ∈ Γ, c*‖p.1-q.1‖^2 ≤ inner ℝ (p.2-q.2) (p.1-q.1)) :
    ∀ x y, c*‖x-y‖^2 ≤ inner ℝ (T x-T y) (x-y) := by
  intro x y
  apply (hd.prod hd).induction
    (P := fun p : E × E => c*‖p.1-p.2‖^2 ≤ inner ℝ (T p.1-T p.2) (p.1-p.2)) ?_ ?_ (x,y)
  · rintro ⟨x,y⟩ ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩
    simpa only [hΓ p hp, hΓ q hq] using hc p hp q hq
  · exact isClosed_le (by fun_prop) (by fun_prop)

/-- Quantitative estimates on a cyclic relation give the regularity and bounds
needed by smooth approximation of its transport potential. -/
theorem exists_strongly_convex_lipschitz_gradient [FiniteDimensional ℝ E]
    {Γ : Set (E × E)} (hd : Dense (Prod.fst '' Γ)) {K : NNReal} {c : ℝ}
    (hK : ∀ p ∈ Γ, ∀ q ∈ Γ, ‖p.2-q.2‖ ≤ (K:ℝ)*‖p.1-q.1‖)
    (hc : ∀ p ∈ Γ, ∀ q ∈ Γ, c*‖p.1-q.1‖^2 ≤ inner ℝ (p.2-q.2) (p.1-q.1))
    (hcyc : Submission.Lib.Brenier.CyclicPotential.IsCyclicallyMonotone Γ) :
    ∃ φ : E → ℝ, ConvexOn ℝ univ φ ∧ StrongConvexOn univ c φ ∧ ContDiff ℝ 1 φ ∧
      LipschitzWith K (gradient φ) ∧
      (∀ x y, ‖fderiv ℝ φ x-fderiv ℝ φ y‖ ≤ (K:ℝ)*‖x-y‖) ∧
      ∀ p ∈ Γ, gradient φ p.1 = p.2 := by
  obtain ⟨φ,hconv,hC1,hLip,hΓ⟩ := exists_convex_lipschitz_gradient hd hK hcyc
  have hm := strongly_monotone_of_relation hd hLip.continuous hΓ hc
  refine ⟨φ,hconv,strongConvexOn_of_strongly_monotone_gradient
    (hC1.differentiable one_ne_zero) hm,hC1,hLip,?_,hΓ⟩
  intro x y
  rw [← toDual_gradient, ← toDual_gradient,
    ← map_sub, (InnerProductSpace.toDual ℝ E).norm_map]
  exact hLip.norm_sub_le x y

/-- A positive strong monotonicity constant gives the reciprocal inverse
Lipschitz estimate. -/
theorem antilipschitz_of_strongly_monotone {T : E → E} {c : ℝ} (hc : 0 < c)
    (hm : ∀ x y, c*‖x-y‖^2 ≤ inner ℝ (T x-T y) (x-y)) :
    AntilipschitzWith (Real.toNNReal c)⁻¹ T := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  simp only [dist_eq_norm, NNReal.coe_inv, Real.coe_toNNReal c hc.le]
  by_cases hxy : x = y
  · simp [hxy]
  have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hh := (hm x y).trans (real_inner_le_norm (T x-T y) (x-y))
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  apply (mul_le_mul_iff_left₀ hn).mp
  nlinarith [hh]

/-- A Lipschitz strongly monotone map with dense range is a homeomorphism,
with the reciprocal Lipschitz constant for its inverse. -/
theorem exists_homeomorph_of_dense_range [CompleteSpace E]
    {T : E → E} {K : NNReal} (hK : LipschitzWith K T) (hd : Dense (range T))
    {c : ℝ} (hc : 0 < c)
    (hm : ∀ x y, c*‖x-y‖^2 ≤ inner ℝ (T x-T y) (x-y)) :
    ∃ e : E ≃ₜ E, (e : E → E) = T ∧
      LipschitzWith K e ∧ LipschitzWith (Real.toNNReal c)⁻¹ e.symm := by
  have ha := antilipschitz_of_strongly_monotone hc hm
  have hr : range T = univ := by
    simpa only [(ha.isClosed_range hK.uniformContinuous).closure_eq] using hd.closure_eq
  have hs : Function.Surjective T := range_eq_univ.mp hr
  let e := (ha.isEmbedding hK.continuous).toHomeomorphOfSurjective hs
  have he : (e : E → E) = T := rfl
  refine ⟨e,he,?_,?_⟩
  · simpa only [he] using hK
  · intro x y
    have hh := ha (e.symm x) (e.symm y)
    rw [← he, e.apply_symm_apply, e.apply_symm_apply] at hh
    exact hh

/-- A cyclic relation with dense projections and two quantitative bounds has a
strongly convex C1 transport potential whose gradient is a Lipschitz homeomorphism. -/
theorem exists_strong_convex_gradient_homeomorph [FiniteDimensional ℝ E]
    {Γ : Set (E × E)} (hd : Dense (Prod.fst '' Γ)) (hr : Dense (Prod.snd '' Γ))
    {K : NNReal} {c : ℝ} (hc : 0 < c)
    (hK : ∀ p ∈ Γ, ∀ q ∈ Γ, ‖p.2-q.2‖ ≤ (K:ℝ)*‖p.1-q.1‖)
    (hmono : ∀ p ∈ Γ, ∀ q ∈ Γ, c*‖p.1-q.1‖^2 ≤ inner ℝ (p.2-q.2) (p.1-q.1))
    (hcyc : Submission.Lib.Brenier.CyclicPotential.IsCyclicallyMonotone Γ) :
    ∃ (φ : E → ℝ) (e : E ≃ₜ E), StrongConvexOn univ c φ ∧ ContDiff ℝ 1 φ ∧
      (e : E → E) = gradient φ ∧ LipschitzWith K e ∧
      LipschitzWith (Real.toNNReal c)⁻¹ e.symm ∧
      ∀ p ∈ Γ, e p.1 = p.2 := by
  obtain ⟨φ,_,hs,hC1,hLip,_,hΓ⟩ := exists_strongly_convex_lipschitz_gradient hd hK hmono hcyc
  have hdgrad : Dense (range (gradient φ)) := by
    apply hr.mono
    rintro y ⟨p,hp,rfl⟩
    exact ⟨p.1,hΓ p hp⟩
  obtain ⟨e,he,heLip,heInv⟩ := exists_homeomorph_of_dense_range hLip hdgrad hc
    (strongly_monotone_of_relation hd hLip.continuous hΓ hmono)
  exact ⟨φ,e,hs,hC1,he,heLip,heInv,by simpa only [he] using hΓ⟩

end Potential
end Submission.Obl.Root.LipschitzSupport
