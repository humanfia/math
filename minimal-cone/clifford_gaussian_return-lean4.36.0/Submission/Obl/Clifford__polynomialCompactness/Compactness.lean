import Mathlib

/-!
# Compactness from derivative bounds

Extract a common subsequence in the product of the uniform topologies on all
orders of derivatives. The limit series gives the derivatives of its constant
term in the interior.
-/

open Set Filter
open scoped BoundedContinuousFunction ContDiff Topology NNReal

namespace Submission.Obl.Clifford__polynomialCompactness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For each order, bounds on that order and the next are needed only on a tail.
The same subsequence works for every order. -/
theorem extractJets [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    {P : ℕ → E → F} (hP : ∀ i, ContDiff ℝ ∞ (P i)) {M : ℕ → ℝ}
    (hM : ∀ j : ℕ, ∀ᶠ i in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (P i) x‖ ≤ M j) :
    ∃ (φ : ℕ → ℕ) (G : E → FormalMultilinearSeries ℝ E F), StrictMono φ ∧
      ∀ j, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ j (P (φ i))) (G · j) atTop K := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- Replace the finite initial segment separately in each coordinate.
  choose N hN using fun j => eventually_atTop.1 ((hM j).and (hM (j + 1)))
  let D : ℕ → ∀ j : ℕ, K →ᵇ (E [×j]→L[ℝ] F) := fun i j =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => iteratedFDeriv ℝ j (P (max i (N j))) x.val,
        ((hP _).continuous_iteratedFDeriv (by simp)).comp continuous_subtype_val⟩
  let A := fun j => range fun i => D i j
  have hc (j : ℕ) : IsCompact (closure (A j)) := by
    let : FiniteDimensional ℝ (E [×j]→L[ℝ] F) :=
      FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
        ContinuousMultilinearMap.toMultilinearMap_injective
    refine BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall 0 (M j)) _ ?_ ?_
    · rintro _ x ⟨i, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hN j _ (le_max_right i _)).1 x.val x.property
    · apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ (M (j + 1)).toNNReal
      rintro ⟨_, i, rfl⟩
      suffices LipschitzOnWith (M (j + 1)).toNNReal
          (iteratedFDeriv ℝ j (P (max i (N j)))) K from
        lipschitzOnWith_iff_restrict.mp this
      refine hconv.lipschitzOnWith_of_nnNorm_fderiv_le
        (𝕜 := ℝ) (fun x _ => (hP _).differentiable_iteratedFDeriv
          (mod_cast ENat.natCast_lt_top j) x) ?_
      intro x hx
      rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv]
      exact ((hN j _ (le_max_right i _)).2 x hx).trans (Real.le_coe_toNNReal _)
  obtain ⟨g, _, φ, hφ, hlim⟩ := (isCompact_univ_pi hc).tendsto_subseq
    (x := D) (fun i j _ => subset_closure (mem_range_self i))
  refine ⟨φ, fun x j => if hx : x ∈ K then g j ⟨x, hx⟩ else 0, hφ, ?_⟩
  intro j
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    (tendsto_pi_nhds.mp hlim j)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε,
    hφ.tendsto_atTop.eventually (eventually_ge_atTop (N j))] with i hi hni
  intro x hx
  rw [dite_eq_left hx]
  have h := hi ⟨x, hx⟩
  change dist (g j ⟨x, hx⟩) (iteratedFDeriv ℝ j (P (max (φ i) (N j))) x) < ε at h
  rwa [max_eq_left hni] at h

/-- On an open set, successive uniform limits are related by differentiation.
Thus they are all the derivatives of one smooth function. -/
theorem smoothLimit {U : Set E} (hU : IsOpen U) {P : ℕ → E → F}
    (hP : ∀ i, ContDiff ℝ ∞ (P i)) {G : E → FormalMultilinearSeries ℝ E F}
    (hG : ∀ j, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ j (P i)) (G · j) atTop U) :
    ∃ f : E → F, ContDiffOn ℝ ∞ f U ∧ ∀ j, EqOn (G · j) (iteratedFDeriv ℝ j f) U := by
  let f x := (G x 0).curry0
  have ht : HasFTaylorSeriesUpToOn ∞ f G U := by
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro j _ x hx
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
      have hd := e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hG (j + 1))
      refine (hasFDerivAt_of_tendstoUniformlyOn (f := fun i => iteratedFDeriv ℝ j (P i))
        hU hd ?_ (fun _ hy => (hG j).tendsto_at hy) hx).hasFDerivWithinAt
      intro i y _
      exact ((hP i).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top j) y).hasFDerivAt
    · intro j _
      apply (hG j).continuousOn
      exact (Eventually.of_forall fun i =>
        ((hP i).continuous_iteratedFDeriv (by simp)).continuousOn).frequently
  refine ⟨f, ht.contDiffOn, fun j x hx => ?_⟩
  exact (ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := j) (by simp)
    hU.uniqueDiffOn hx).trans (iteratedFDerivWithin_of_isOpen j hU hx)

open scoped Manifold in
/-- Cut off a function smooth on the interior of a compact set, leaving it
unchanged in a neighborhood of a prescribed closed subset of the interior. -/
theorem smoothCutoff [FiniteDimensional ℝ E] {K S : Set E} (hK : IsCompact K)
    (hS : IsClosed S) (hSK : S ⊆ interior K) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f (interior K)) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x ∈ S, f =ᶠ[𝓝 x] g := by
  obtain ⟨b, h0, h1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E)
    (n := ⊤) isOpen_interior.isClosed_compl hS
    (disjoint_right.mpr fun _ hx hn => hn (hSK hx))
  refine ⟨fun x => b x • f x, contDiff_iff_contDiffAt.mpr ?_, HasCompactSupport.intro hK ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ interior K
    · exact (contMDiff_iff_contDiff.mp b.contMDiff).contDiffAt.smul
        (hf.contDiffAt (isOpen_interior.mem_nhds hx))
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      rw [hy, zero_smul]
  · intro x hx
    rw [h0.self_of_nhdsSet x (fun hi => hx (interior_subset hi)), zero_smul]
  · intro x hx
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    rw [hy, one_smul]

end Submission.Obl.Clifford__polynomialCompactness
