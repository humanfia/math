import Submission.Lib.CliffordMax.Level

/-! # A uniform barrier at the collapsed face -/

open CliffordGaussianReturn hiding disk
open Submission.Lib.CliffordProfile Filter Set
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordJets
open Submission.Lib.CliffordPolynomial
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordMax

/-- The degree-one function s/ρ. -/
def depth : Profile := timed id radius⁻¹

def outer (K : ℝ) : Profile := radius + (-K) • depth

theorem depth_smooth (y : X) : ContDiffAt ℝ ∞ depth (embed y) :=
  contDiffAt_snd.mul ((radius_smooth (pos_embed y)).inv
    (by rw [radius_embed]; exact one_ne_zero))

theorem outer_smooth (K : ℝ) (y : X) : ContDiffAt ℝ ∞ (outer K) (embed y) :=
  (radius_smooth (pos_embed y)).add ((depth_smooth y).const_smul (-K))

theorem outer_embed (K : ℝ) (y : X) :
    outer K (embed y) = 1 - K * (1 - dot y y) := by
  change radius (embed y) + -K * ((1 - dot y y) * (radius (embed y))⁻¹) = _
  rw [radius_embed, inv_one, mul_one, neg_mul]; ring

theorem outer_norm (K : ℝ) {q : Point} (hp : 0 < dot q.1 q.1 + q.2) :
    outer K q = radius q * (1 - K * (1 - dot (normalize q) (normalize q))) := by
  have h : radius q ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have he : (radius q) ^ 2 = dot q.1 q.1 + q.2 := Real.sq_sqrt hp.le
  change radius q + -K * (q.2 * (radius q)⁻¹) = _
  delta Submission.Lib.CliffordJets.normalize
  rw [dot_left,dot_right]
  field_simp
  linear_combination K * he

theorem corrected_depth (H : Profile) {y : X} (hy : (embed y).2 = 0) :
    corrected H depth (embed y) = 2 * Q H (embed y) ^ 2 := by
  have hd := (radius_smooth (pos_embed y)).inv
    (by rw [radius_embed]; exact one_ne_zero)
  delta corrected jacobi depth
  rw [linear_timed H hd contDiffAt_id (hasDerivAt_id _),
    timed_dir (hd.differentiableAt (by simp)) (hasDerivAt_id _)]
  delta timed
  simp only [id_eq, hy, Pi.inv_apply, radius_embed, inv_one]
  delta Q
  ring

variable {P : ℕ → X → ℝ} {F : X → ℝ}

theorem tendsto_corrected {A : ℕ → Profile} {B V : Profile} {z : ℕ → X} {y : X}
    (h : JetTendsto 3 atTop A B (embed ∘ z) (embed y))
    (ha : ∀ i, ∀ᶠ q in 𝓝 (embed (z i)), ContDiffAt ℝ ∞ (A i) q)
    (hb : ∀ᶠ q in 𝓝 (embed y), ContDiffAt ℝ ∞ B q)
    (hz : Tendsto z atTop (𝓝 y)) (hv : ∀ u, ContDiffAt ℝ ∞ V (embed u)) :
    Tendsto (fun i => corrected (A i) V (embed (z i))) atTop (𝓝 (corrected B V (embed y))) := by
  have v : JetTendsto 2 atTop (fun _ => V) V (embed ∘ z) (embed y) :=
    JetTendsto.fixed ((cont_embed.tendsto y).comp hz) (hv _) (Eventually.of_forall fun _ => hv _)
  have h' := h.mono (show 2 ≤ 3 by decide)
  have hd : Tendsto (fun i => dir (gx (A i) (embed (z i)),0) V (embed (z i)))
      atTop (𝓝 (dir (gx B (embed y),0) V (embed y))) := by
    simp only [dir,fderiv_dot]
    exact tendsto_dot (tendsto_gx h') (tendsto_gx v)
  exact (tendsto_jacobi h v (Eventually.of_forall ha) hb).sub
    ((hd.const_mul 3).mul (tendsto_equation h'))

theorem err_pos (n : ℕ) : 0 < error n := by delta error; positivity

theorem err_lim : Tendsto error atTop (𝓝 0) := by
  delta error
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- Size of the negative term needed to absorb the cost of the normal
derivative in the corrected operator. -/
def Cost (L : ℝ) (H : Profile) (p : Point) := 1 + 3 * (L * ‖gx H p‖)

def Collar (L K : ℝ) (P : X → ℝ) : Prop :=
  ∀ y ∈ disk, P y = 0 → K * (1 - dot y y) < 1/2 →
    Cost L (lift P) (embed y) ≤ -corrected (lift P) (outer K) (embed y)

/-- The barrier works along any sequence of narrowing collars. -/
theorem narrowing {δ : ℝ} (hδ : 0 < δ) (hp : ∀ i, ContDiff ℝ ∞ (P i))
    (hf : ContDiff ℝ ∞ F) (hj : JetLimit 3 P F)
    (hq : ∀ᶠ i in atTop, ∀ y ∈ disk, P i y = 0 → δ ≤ Q (lift (P i)) (embed y))
    (L : ℝ) {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) :
    ∃ i, Collar L (b i + 1) (P i) := by
  by_contra hn
  have hbad (i : ℕ) : ∃ y ∈ disk, P i y = 0 ∧
      (b i + 1 : ℝ) * (1 - dot y y) < 1/2 ∧
      -corrected (lift (P i)) (outer (b i + 1)) (embed y) < Cost L (lift (P i)) (embed y) := by
    by_contra! h
    exact hn ⟨i,h⟩
  choose z hz he hsmall hbig using hbad
  obtain ⟨y,hy,φ,hφ,ht⟩ := compact_disk.tendsto_subseq hz
  have hφ' := hφ.tendsto_atTop
  have ht' : Tendsto (z ∘ φ) atTop (𝓝[disk] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun i => hz (φ i)⟩
  have hjet : JetTendsto 3 atTop (P ∘ φ) F (z ∘ φ) y :=
    JetTendsto.of_uniform (Eventually.of_forall fun _ => (hp _).contDiffAt) hf.contDiffAt
      (fun j h => (hj j h).seq_tendstoUniformlyOn _ hφ') ht'
  let A := fun i => lift (P (φ i))
  let B := lift F
  let p := fun i => embed (z (φ i))
  have hj' : JetTendsto 3 atTop A B (embed ∘ (z ∘ φ)) (embed y) := lift_jets ht hjet
  have hA (i) := lift_near (hp (φ i)) (z (φ i))
  have hc {V : Profile} := tendsto_corrected (V := V) hj' hA (lift_near hf y) ht
  have hg := tendsto_gx (hj'.mono (show 2 ≤ 3 by decide))
  have hQ : δ ≤ Q B (embed y) :=
    ge_of_tendsto (tendsto_dot hg hg)
      ((hφ'.eventually hq).mono fun i hi => hi _ (hz _) (he _))
  have hcost : Tendsto (fun i => Cost L (A i) (p i)) atTop (𝓝 (Cost L B (embed y))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul hg.norm))
  have herr := err_lim.comp (hb.comp hφ')
  have hs : (embed y).2 = 0 := by
    have hb : (embed y).2 ≤ 0 := by
      apply le_of_tendsto_of_tendsto' ((continuous_snd.tendsto _).comp ((cont_embed.tendsto y).comp ht)) herr
      intro i
      change 1 - dot (z (φ i)) (z (φ i)) ≤ ((b (φ i) : ℝ) + 1)⁻¹
      rw [← one_div,le_div_iff₀ (by positivity)]
      linarith only [hsmall (φ i)]
    exact hb.antisymm (sub_nonneg.mpr hy)
  have hlim := (hcost.add (hc (fun w => radius_smooth (pos_embed w)))).mul herr
  rw [mul_zero] at hlim
  have hcontra : corrected B depth (embed y) ≤ 0 := by
    apply le_of_tendsto_of_tendsto' (hc depth_smooth) hlim
    intro i
    have h := hbig (φ i)
    rw [outer, corrected_add_smul _ (radius_smooth (pos_embed _)) (depth_smooth _)] at h
    change corrected (A i) depth (p i) ≤
      (Cost L (A i) (p i) + corrected (A i) radius (p i)) * ((b (φ i) : ℝ)+1)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    dsimp [A,p]
    linarith only [h]
  rw [corrected_depth _ hs] at hcontra
  exact (mul_pos (by norm_num) (sq_pos_of_pos (hδ.trans_le hQ))).not_ge hcontra

/-- A single collar works along a sequence with three converging jets.
The limit need not solve the equation or have any inverse estimates. -/
theorem uniform_collar {δ : ℝ} (hδ : 0 < δ) (hp : ∀ i, ContDiff ℝ ∞ (P i))
    (hf : ContDiff ℝ ∞ F) (hj : JetLimit 3 P F)
    (hq : ∀ᶠ i in atTop, ∀ y ∈ disk, P i y = 0 → δ ≤ Q (lift (P i)) (embed y))
    (L : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i in atTop, Collar L K (P i) := by
  by_contra hn
  have hbad (n : ℕ) : ∃ i ≥ n, ¬ Collar L (n+1) (P i) := by
    by_contra! h
    exact hn ⟨n+1,by simp,eventually_atTop.2 ⟨n,h⟩⟩
  choose u hu hno using hbad
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  have hj' : JetLimit 3 (P ∘ u) F := fun j h => (hj j h).seq_tendstoUniformlyOn u ht
  obtain ⟨i,hi⟩ := narrowing hδ (fun i => hp (u i)) hf hj' (ht.eventually hq) L tendsto_id
  exact hno i hi

end Submission.Lib.CliffordMax
