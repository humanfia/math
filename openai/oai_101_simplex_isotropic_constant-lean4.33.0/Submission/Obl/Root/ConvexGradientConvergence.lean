import Submission.Obl.Root.FenchelBasic
import Submission.Lib.Brenier.ConvexGradientLaw

/-! Pointwise convergence of convex potentials gives gradient convergence
at the common differentiability points. -/

open MeasureTheory Set Filter
open scoped Topology

namespace Submission.Obl.Root.ConvexGradientConvergence

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {l : Filter ι} {f : ι → E → ℝ} {g : E → ℝ} {p : ι → E} {x : E}

private lemma eventually_inner_lt
    (hs : ∀ᶠ i in l, ∀ z, f i x + inner ℝ (p i) (z-x) ≤ f i z)
    (hf : ∀ z, Tendsto (fun i => f i z) l (𝓝 (g z))) (hg : DifferentiableAt ℝ g x)
    (v : E) {b : ℝ} (hb : inner ℝ (gradient g x) v < b) :
    ∀ᶠ i in l, inner ℝ (p i) v < b := by
  have hd : HasDerivAt (fun t : ℝ => g (x+t•v)) (inner ℝ (gradient g x) v) 0 := by
    rw [inner_gradient_left]
    have hline : HasDerivAt (fun t : ℝ => x+t•v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have hg' : HasFDerivAt g (fderiv ℝ g x) (x+(0:ℝ)•v) := by
      simpa only [zero_smul, add_zero] using hg.hasFDerivAt
    exact hg'.comp_hasDerivAt 0 hline
  have hq : Tendsto (fun t : ℝ => (g (x+t•v)-g x)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (inner ℝ (gradient g x) v)) := by
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using hd.tendsto_slope_zero_right
  have htpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hqt⟩ := (Filter.Eventually.and htpos
    (hq.eventually (gt_mem_nhds hb))).exists
  have hlim := ((hf (x+t•v)).sub (hf x)).div_const t
  filter_upwards [hlim.eventually (gt_mem_nhds hqt),hs] with i hi his
  apply lt_of_le_of_lt _ hi
  apply (le_div_iff₀ ht).mpr
  have hh := his (x+t•v)
  rw [add_sub_cancel_left, inner_smul_right] at hh
  linarith

/-- Supporting vectors converge to the gradient at every differentiability
point of a pointwise limit in finite dimension. -/
theorem supporting_vectors_tendsto_of_eventually [FiniteDimensional ℝ E]
    (hs : ∀ᶠ i in l, ∀ z, f i x + inner ℝ (p i) (z-x) ≤ f i z)
    (hf : ∀ z, Tendsto (fun i => f i z) l (𝓝 (g z))) (hg : DifferentiableAt ℝ g x) :
    Tendsto p l (𝓝 (gradient g x)) := by
  have hi (v : E) : Tendsto (fun i => inner ℝ (p i) v) l
      (𝓝 (inner ℝ (gradient g x) v)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have hh := eventually_inner_lt hs hf hg (-v)
        (b := -a) (by rw [inner_neg_right]; linarith)
      filter_upwards [hh] with i h
      rw [inner_neg_right] at h
      linarith
    · intro b hb
      exact eventually_inner_lt hs hf hg v hb
  let b := stdOrthonormalBasis ℝ E
  have hrepr : Tendsto (fun i => b.repr (p i)) l (𝓝 (b.repr (gradient g x))) := by
    have hh : Tendsto (fun i j => b.repr (p i) j) l
        (𝓝 (fun j => b.repr (gradient g x) j)) := by
      apply tendsto_pi_nhds.mpr
      intro j
      simpa only [b.repr_apply_apply, real_inner_comm (b j)] using hi (b j)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin (Module.finrank ℝ E) => ℝ)).tendsto _).comp hh
  simpa only [Function.comp_def, b.repr.symm_apply_apply] using
    (b.repr.symm.continuous.tendsto _).comp hrepr

/-- Supporting vectors at a fixed base point converge under pointwise
convergence of their potentials. -/
theorem supporting_vectors_tendsto [FiniteDimensional ℝ E]
    (hs : ∀ i z, f i x + inner ℝ (p i) (z-x) ≤ f i z)
    (hf : ∀ z, Tendsto (fun i => f i z) l (𝓝 (g z))) (hg : DifferentiableAt ℝ g x) :
    Tendsto p l (𝓝 (gradient g x)) :=
  supporting_vectors_tendsto_of_eventually (Eventually.of_forall hs) hf hg

/-- At a differentiability point, every nearby supporting vector converges to
the gradient, even when its base point varies. -/
theorem supporting_vectors_tendsto_of_base_tendsto [FiniteDimensional ℝ E]
    {a : ι → E} {φ : E → ℝ} (hφ : Continuous φ) (ha : Tendsto a l (𝓝 x))
    (hs : ∀ᶠ i in l, ∀ z, φ (a i) + inner ℝ (p i) (z-a i) ≤ φ z)
    (hd : DifferentiableAt ℝ φ x) : Tendsto p l (𝓝 (gradient φ x)) := by
  apply supporting_vectors_tendsto_of_eventually
    (f := fun i z => φ (z+(a i-x))) (g := φ) (x := x) ?_ ?_ hd
  · filter_upwards [hs] with i hi
    intro z
    convert hi (z+(a i-x)) using 1 <;> congr 1 <;> abel
  · intro z
    have ht : Tendsto (fun i => z+(a i-x)) l (𝓝 z) := by
      simpa using tendsto_const_nhds.add (ha.sub_const x)
    exact (hφ.tendsto z).comp ht

/-- The gradient of a finite convex potential is continuous within its set of
differentiability points at every point of that set. -/
theorem continuousWithinAt_gradient [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : Continuous φ) (hc : ConvexOn ℝ univ φ) (hx : DifferentiableAt ℝ φ x) :
    ContinuousWithinAt (gradient φ) {y | DifferentiableAt ℝ φ y} x := by
  apply supporting_vectors_tendsto_of_base_tendsto hφ
    (show Tendsto id (𝓝[{y | DifferentiableAt ℝ φ y}] x) (𝓝 x) from nhdsWithin_le_nhds)
    ?_ hx
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact convex_gradient_tangent hc hy

/-- Convex potentials need no derivative bounds for pointwise gradient convergence. -/
theorem gradient_tendsto [FiniteDimensional ℝ E]
    (hc : ∀ i, ConvexOn ℝ univ (f i))
    (hf : ∀ z, Tendsto (fun i => f i z) l (𝓝 (g z)))
    (hd : ∀ i, DifferentiableAt ℝ (f i) x) (hg : DifferentiableAt ℝ g x) :
    Tendsto (fun i => gradient (f i) x) l (𝓝 (gradient g x)) :=
  supporting_vectors_tendsto (fun i => convex_gradient_tangent (hc i) (hd i)) hf hg

/-- Countably many convex potentials and their convex limit have a common
conull differentiability set, on which their gradients converge. -/
theorem ae_gradient_tendsto [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : ℕ → E → ℝ} {g : E → ℝ} {μ : Measure E} (hμ : μ ≪ volume)
    (hc : ∀ n, ConvexOn ℝ univ (f n)) (hgc : ConvexOn ℝ univ g)
    (hf : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => gradient (f n) x) atTop (𝓝 (gradient g x)) := by
  have hd : ∀ᵐ x ∂μ, ∀ n, DifferentiableAt ℝ (f n) x := by
    rw [ae_all_iff]
    intro n
    exact hμ.ae_le (Submission.Lib.Brenier.ConvexGradientLaw.ae_differentiable_convex (hc n) volume)
  filter_upwards [hd, hμ.ae_le
    (Submission.Lib.Brenier.ConvexGradientLaw.ae_differentiable_convex hgc volume)] with x hx hg
  exact gradient_tendsto hc hf hx hg

section Laws
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Almost-everywhere convergence of measurable maps gives weak convergence of
their probability laws. -/
theorem map_tendsto_of_ae {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)
    {F : ℕ → X → E} {G : X → E} (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hlim : ∀ᵐ x ∂(μ : Measure X), Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Tendsto (fun n => μ.map (hF n).aemeasurable) atTop (𝓝 (μ.map hG.aemeasurable)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro k
  have hI (H : X → E) (hH : Measurable H) :
      (∫ y, k y ∂(μ.map hH.aemeasurable : Measure E)) =
        ∫ x, k (H x) ∂(μ : Measure X) := by
    exact integral_map hH.aemeasurable k.continuous.aestronglyMeasurable
  change Tendsto (fun n => ∫ y, k y ∂(μ.map (hF n).aemeasurable : Measure E)) atTop
    (𝓝 (∫ y, k y ∂(μ.map hG.aemeasurable : Measure E)))
  rw [hI G hG]
  have he : (fun n => ∫ y, k y ∂(μ.map (hF n).aemeasurable : Measure E)) =
      (fun n => ∫ x, k (F n x) ∂(μ : Measure X)) := funext fun n => hI (F n) (hF n)
  rw [he]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖k‖)
    (fun n => (k.continuous.measurable.comp (hF n)).aestronglyMeasurable)
    (integrable_const ‖k‖) (fun n => Eventually.of_forall (fun x => k.norm_coe_le_norm (F n x)))
  filter_upwards [hlim] with x hx
  exact (k.continuous.tendsto (G x)).comp hx

/-- Pointwise convergence of finite convex potentials implies weak convergence
of their gradient laws for an absolutely continuous source. -/
theorem gradient_law_tendsto {f : ℕ → E → ℝ} {g : E → ℝ}
    (μ : ProbabilityMeasure E) (hμ : (μ : Measure E) ≪ volume)
    (hc : ∀ n, ConvexOn ℝ univ (f n)) (hgc : ConvexOn ℝ univ g)
    (hf : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => μ.map
      (Submission.Lib.Brenier.ConvexGradientLaw.measurable_gradient (f n)).aemeasurable)
      atTop (𝓝 (μ.map (Submission.Lib.Brenier.ConvexGradientLaw.measurable_gradient g).aemeasurable)) :=
  map_tendsto_of_ae μ (fun n => Submission.Lib.Brenier.ConvexGradientLaw.measurable_gradient (f n))
    (Submission.Lib.Brenier.ConvexGradientLaw.measurable_gradient g)
    (ae_gradient_tendsto hμ hc hgc hf)

/-- A pointwise convex-potential limit transports to the weak limit of the
original target laws. -/
theorem gradient_map_eq_of_pointwise_limit {f : ℕ → E → ℝ} {g : E → ℝ}
    (μ : ProbabilityMeasure E) (hμ : (μ : Measure E) ≪ volume)
    (hc : ∀ n, ConvexOn ℝ univ (f n)) (hgc : ConvexOn ℝ univ g)
    (hf : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    {νs : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hlaw : ∀ n, Measure.map (gradient (f n)) (μ : Measure E) = (νs n : Measure E))
    (hν : Tendsto νs atTop (𝓝 ν)) :
    Measure.map (gradient g) (μ : Measure E) = (ν : Measure E) := by
  have hn (n) : μ.map
      (Submission.Lib.Brenier.ConvexGradientLaw.measurable_gradient (f n)).aemeasurable = νs n :=
    ProbabilityMeasure.toMeasure_injective (hlaw n)
  have hh := gradient_law_tendsto μ hμ hc hgc hf
  simp_rw [hn] at hh
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hh hν)

end Laws

end Submission.Obl.Root.ConvexGradientConvergence
