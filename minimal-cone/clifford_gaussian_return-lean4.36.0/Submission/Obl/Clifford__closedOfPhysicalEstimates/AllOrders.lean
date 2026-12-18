import Submission.Obl.Clifford__closedOfPhysicalEstimates.Retract

/-! # Compactness of the sequence of physical derivatives at every order -/
open Set Filter Metric
open scoped ContDiff Topology NNReal BoundedContinuousFunction
open Submission.Lib.CliffordGraph
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
open Peak (triangle triangle_compact)

abbrev DSpace (j : ℕ) := Base [×j]→L[ℝ] ℝ
abbrev Series := ∀ j : ℕ, Base → DSpace j
def samples (g : Scalar) (c : Endpoints) (j : ℕ) :=
  iteratedFDeriv ℝ j g ∘ retract c

variable {G : ℕ → Scalar} {C : ℕ → Endpoints} {L : ℝ≥0} {M : ℕ → ℝ}
    {g : Scalar} {c : Endpoints} {P : Series}

def AllBounds (G : ℕ → Scalar) (M : ℕ → ℝ) :=
  ∀ (n j : ℕ), ∀ z ∈ domain (G n), ‖iteratedFDeriv ℝ j (G n) z‖ ≤ M j

def Uniform (G : ℕ → Scalar) (C : ℕ → Endpoints) (P : Series) :=
  ∀ j : ℕ, TendstoUniformlyOn (fun n => samples (G n) (C n) j) (P j) atTop triangle

theorem lip_samples {N : ℝ≥0} (h : Frame g c L) (hl : LipschitzOnWith N (retract c) triangle)
    (j : ℕ) {b : ℝ} (hb : ∀ z ∈ domain g, ‖iteratedFDeriv ℝ (j+1) g z‖ ≤ b) :
    LipschitzOnWith ((b.toNNReal+1)*N) (samples g c j) triangle := by
  refine compose_bound triangle_convex (retract_cont h.cont) hl
    (h.smooth.iteratedFDeriv_right (by simp)) ?_
  intro x hx
  apply lt_of_le_of_lt _ (lt_add_one _)
  rw [← NNReal.coe_le_coe,coe_nnNorm,norm_fderiv_iteratedFDeriv]
  exact (hb _ (h.retract_mem hx)).trans (Real.le_coe_toNNReal _)

/-- The retracted samples need not even be differentiable globally.
Apply Arzelà-Ascoli to their joint sequence in the countable product. -/
theorem extraction (hf : ∀ n, Frame (G n) (C n) L) (hb : AllBounds G M) :
    ∃ (k : ℕ → ℕ) (P : Series), StrictMono k ∧ Uniform (G ∘ k) (C ∘ k) P := by
  classical
  obtain ⟨N,hN⟩ := retract_lip L
  have hl (n j : ℕ) := lip_samples (hf n) (hN (hf n)) j (hb n (j+1))
  let : CompactSpace triangle := isCompact_iff_compactSpace.mp triangle_compact
  let F (n j : ℕ) : triangle →ᵇ DSpace j :=
    BoundedContinuousFunction.mkOfCompact
      ⟨triangle.domRestrict (samples (G n) (C n) j), (hl n j).continuousOn.domRestrict⟩
  let K (j : ℕ) := closure (range fun n => F n j)
  have hc (j : ℕ) : IsCompact (K j) := by
    let : FiniteDimensional ℝ (DSpace j) :=
      FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
        ContinuousMultilinearMap.toMultilinearMap_injective
    apply BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall 0 (M j))
    · rintro _ w ⟨n,rfl⟩
      rw [mem_closedBall,dist_zero_right]
      exact hb n j _ ((hf n).retract_mem w.property)
    · apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ (((M (j+1)).toNNReal+1)*N)
      rintro ⟨_,n,rfl⟩
      exact lipschitzOnWith_iff_restrict.mp (hl n j)
  obtain ⟨p,_,k,hk,hp⟩ := (isCompact_univ_pi hc).tendsto_subseq
    (x := F) (fun n j _ => subset_closure (mem_range_self n))
  refine ⟨k,fun j z => if h : z ∈ triangle then p j ⟨z,h⟩ else 0,hk,fun j V hV => ?_⟩
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    (tendsto_pi_nhds.mp hp j)
  filter_upwards [hu V hV] with n hn
  intro x hx
  rw [dite_eq_left hx]
  exact hn ⟨x,hx⟩

theorem Uniform.cont (hu : Uniform G C P) (hf : ∀ n, Frame (G n) (C n) L) (j : ℕ) :
    ContinuousOn (P j) triangle := by
  exact (hu j).continuousOn (Eventually.of_forall fun n =>
    (((hf n).smooth.continuous_iteratedFDeriv (m := j) (by simp)).comp
      (retract_cont (hf n).cont)).continuousOn).frequently

def curry (j : ℕ) : DSpace (j+1) ≃ₗᵢ[ℝ] (Base →L[ℝ] DSpace j) :=
  continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Base) ℝ

theorem curry_apply (j : ℕ) (g : Scalar) (x : Base) :
    curry j (iteratedFDeriv ℝ (j+1) g x) = fderiv ℝ (iteratedFDeriv ℝ j g) x := by
  rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,curry,
    LinearIsometryEquiv.apply_symm_apply]

theorem Uniform.remainder (hu : Uniform G C P) (hf : ∀ n, Frame (G n) (C n) L)
    (hb : AllBounds G M) (hc : Converging C c) (hsub : region c ⊆ triangle)
    (j : ℕ) : ∃ A : ℝ, ∀ x ∈ region c, ∀ y ∈ region c,
      ‖P j y - P j x - curry j (P (j+1) x) (y-x)‖ ≤ A * ‖y-x‖^2 := by
  obtain ⟨N,hN⟩ := retract_lip L
  let K := ((M (j+2)).toNNReal + 1) * N
  refine ⟨((K:ℝ)+1)*N,fun x hx y hy => ?_⟩
  have he : Continuous (fun q : (Base →L[ℝ] DSpace j) × Base => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have ht := ((curry j).continuous.tendsto _).comp ((hu (j+1)).tendsto_at (hsub hx))
  have hr := (retract_limit hc hy).sub (retract_limit hc hx)
  have hm := (he.tendsto (curry j (P (j+1) x),y-x)).comp (ht.prodMk_nhds hr)
  have hh := (((hu j).tendsto_at (hsub hy)).sub ((hu j).tendsto_at (hsub hx))).sub hm
  apply le_of_tendsto hh.norm
  filter_upwards with n
  have hl := lip_samples (hf n) (hN (hf n)) (j+1) (hb n (j+2))
  have hd : LipschitzOnWith K (fderiv ℝ (iteratedFDeriv ℝ j (G n)) ∘ retract (C n))
      triangle := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    have ht' := lipschitzOnWith_iff_dist_le_mul.mp hl v hv w hw
    rw [← (curry j).isometry.dist_eq] at ht'
    simpa only [samples,Function.comp_apply,curry_apply] using! ht'
  simpa only [Function.comp_apply,samples,curry_apply] using!
    Patch.remainder (retract_cont (hf n).cont) (hN (hf n))
      ((hf n).smooth.iteratedFDeriv_right (by simp)) hd (hsub hx) (hsub hy)

def Coherent (P : Series) (K : Set Base) : Prop :=
  ∀ (j : ℕ), ∀ x ∈ K, HasFDerivWithinAt (P j) (curry j (P (j+1) x)) K x

theorem Uniform.coherent (hu : Uniform G C P) (hf : ∀ n, Frame (G n) (C n) L)
    (hb : AllBounds G M) (hc : Converging C c) (hsub : region c ⊆ triangle) :
    Coherent P (region c) := by
  intro j x hx
  obtain ⟨A,hA⟩ := hu.remainder hf hb hc hsub j
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Continuous (fun y => A * ‖y-x‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  have hm : A * ‖x-x‖ < ε := by simpa
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ht.continuousAt (Iio_mem_nhds hm))] with y hy he
  have he' : A * ‖y-x‖ < ε := he
  refine (hA x hx y hy).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he'.le (norm_nonneg _)

variable {K : Set Base}

theorem Coherent.smooth (h : Coherent P K) (j : ℕ) : ContDiffOn ℝ ∞ (P j) K := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing j with
  | zero => exact contDiffOn_zero.mpr fun x hx => (h _ x hx).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro x hx
    refine ⟨K,by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin,by simp,
      curry j ∘ P (j+1),h j,?_⟩
    have hsm := LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := DSpace (j+1))
      (F := Base →L[ℝ] DSpace j) (n := (n:ℕ∞ω)) (curry j)
    exact hsm.comp_contDiffOn (ih (j+1))
