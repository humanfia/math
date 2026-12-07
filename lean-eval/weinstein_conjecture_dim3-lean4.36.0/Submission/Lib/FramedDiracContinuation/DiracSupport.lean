-- Adapted from: here:o008
import Submission.Lib.FramedDiracContinuation.DiracCollar
import Submission.Lib.FramedDiracContinuation.DiracLocalization

/-! # Propagation of zero across a noncharacteristic supporting level -/

noncomputable section

namespace Submission.Lib.FramedDiracContinuation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private theorem profile_le {k l s t : ℝ} (hk : 0 < k) (hst : s ≤ t) (ht : t ≤ l+(2*k)⁻¹) :
    profile k l t ≤ profile k l s := by
  have hc : k*((2*k)⁻¹) = 1/2 := by field_simp
  have hkt := mul_le_mul_of_nonneg_left (show t-l ≤ (2*k)⁻¹ by linarith) hk.le
  have hks := mul_le_mul_of_nonneg_left (show s-l ≤ (2*k)⁻¹ by linarith) hk.le
  rw [hc] at hkt hks
  have hn : k/2*((t-l)+(s-l))-1 ≤ 0 := by nlinarith only [hkt,hks]
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst) hn
  dsimp [profile]
  nlinarith only [h]

/-- The unbundled local Dirac equation depends only on the germ of its spinor. -/
theorem dirac_germ (f : Frame I M) (B : M → Fin 3 → ℝ) {u v : M → Spinor} {x : M}
    (h : u =ᶠ[𝓝 x] v) : f.dirac B u x = f.dirac B v x := by
  simp only [dirac_decomposition,diracPrincipal,spinCov,Frame.deriv,h.mfderiv_eq,h.self_of_nhds]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

omit [IsManifold I ∞ M] in
private theorem norm_scalar_mono (μ : Measure M) [IsFiniteMeasure μ] (u : Section I M)
    (a b : C^∞⟮I,M;ℝ⟯) (h : ∀ x, |a x| ≤ |b x|) :
    ‖toL2 μ (scalar a u)‖ ≤ ‖toL2 μ (scalar b u)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_l2,sq_l2]
  apply integral_mono (integrable_pair ..) (integrable_pair ..)
  intro x
  have hsq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (h x)
  simp only [sq_abs] at hsq
  simpa only [scalar_apply,map_smul,smul_apply,smul_eq_mul,pow_two,mul_assoc] using
    mul_le_mul_of_nonneg_right hsq (spinPair_nonneg (u x))

private theorem zero_of_weighted_bounds {n r T : ℝ}
    (h : ∀ τ : ℝ, 0 ≤ τ → T ≤ τ → τ*n^2 ≤ 2*r^2) : n = 0 := by
  by_contra h0
  have hpos : 0 < n^2 := sq_pos_of_ne_zero h0
  let τ := max (max 0 T) (2*r^2/n^2) + 1
  have ht : max 0 T ≤ τ := by dsimp [τ]; linarith only [le_max_left (max 0 T) (2*r^2/n^2)]
  have hlt : 2*r^2/n^2 < τ := by dsimp [τ]; linarith only [le_max_right (max 0 T) (2*r^2/n^2)]
  exact (not_lt_of_ge (h τ ((le_max_left ..).trans ht) ((le_max_right ..).trans ht))) ((div_lt_iff₀ hpos).mp hlt)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- If the spinor is harmonic near a regular level supporting it from below,
the support cannot meet that level. -/
theorem no_support_minimum [IsFiniteMeasure g.vol] [g.vol.IsOpenPosMeasure] (hdiv : DivergenceIdentity g) (B : Fin 3 → C^∞⟮I,M;ℝ⟯) (ρ : C^∞⟮I,M;ℝ⟯) (v : Section I M)
    {l m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hl : ∀ x ∈ tsupport ⇑v, l ≤ ρ x)
    (hc : ∀ x ∈ tsupport ⇑v, ρ x < l+δ → m^2 ≤ normSquare (grad g.frame ρ) x ∧
      g.frame.dirac (fun x i => B i x) v x = 0) : ∀ x ∈ tsupport ⇑v, l < ρ x := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨k,hk,T,estimate⟩ := collar_estimate B g hdiv ρ l hm
  let d := min δ ((2*k)⁻¹) / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have hsmall : 3*d < δ := by dsimp [d] at *; linarith only [min_le_left δ ((2*k)⁻¹),hd]
  have hwidth : 3*d ≤ (2*k)⁻¹ := by dsimp [d] at *; linarith only [min_le_right δ ((2*k)⁻¹),hd]
  have cut (s t : ℝ) (hst : s < t) : ∃ b : C^∞⟮I,M;ℝ⟯,
      (∀ᶠ x in 𝓝ˢ {x | ρ x ≤ s}, b x = 1) ∧ tsupport ⇑b ⊆ {x | ρ x < t} ∧ ∀ x, b x ∈ Icc 0 1 :=
    local_cutoff I (isClosed_le ρ.contMDiff.continuous continuous_const)
      (isOpen_lt ρ.contMDiff.continuous continuous_const) (fun _ hx => (show _ ≤ s from hx).trans_lt hst)
  obtain ⟨b,hb1,hbs,_⟩ := cut (l+2*d) (l+3*d) (by linarith)
  obtain ⟨a,ha1,has,ha⟩ := cut l (l+d) (by linarith)
  let u := scalar b v
  let z := scalar a u
  let p := grad g.frame ρ
  let N := normal g.frame B p
  have hu (x : M) (hx : x ∈ tsupport ⇑u) : x ∈ tsupport ⇑v ∧ ρ x < l+3*d :=
    ⟨tsupport_scalar b v hx,hbs (tsupport_scalar_left b v hx)⟩
  have hloc (x : M) (hx : ρ x ≤ l+2*d) : ⇑u =ᶠ[𝓝 x] ⇑v := by
    filter_upwards [hb1.filter_mono (nhds_le_nhdsSet (s := {x | ρ x ≤ l+2*d}) hx)] with y hy
    change b y • v y = v y
    rw [hy,one_smul]
  have hn (x : M) (hx : N u x ≠ 0) : l+2*d < ρ x ∧ ρ x < l+3*d := by
    have hD : dirac g.frame B u x ≠ 0 := by
      intro hz
      apply hx
      change -(symbol (fun i => p i x) (dirac g.frame B u x)) = 0
      rw [hz,map_zero,neg_zero]
    have hu' : x ∈ tsupport ⇑u := by by_contra h; exact hD (dirac_zero_off g.frame B h)
    obtain ⟨hv,hx'⟩ := hu x hu'
    refine ⟨lt_of_not_ge (fun h => ?_),hx'⟩
    apply hD
    rw [dirac_apply,dirac_germ g.frame _ (hloc x h)]
    exact (hc x hv (by linarith only [hx',hsmall])).2
  have hz : ‖toL2 g.vol z‖ = 0 := by
    apply zero_of_weighted_bounds (r := ‖toL2 g.vol (N u)‖) (T := T)
    intro τ hτ hT
    let γ := profile k l (l+d)
    let W := expo ρ k l γ τ
    have hs (x : M) : |a x| ≤ |W x| := by
      change |a x| ≤ |Real.exp (τ*(profile k l (ρ x)-γ))|
      rw [abs_of_pos (Real.exp_pos _)]
      by_cases hx : a x = 0
      · rw [hx,abs_zero]; exact (Real.exp_pos _).le
      · have hr : ρ x < l+d := has (subset_closure hx)
        have hw : 1 ≤ Real.exp (τ*(profile k l (ρ x)-γ)) := Real.one_le_exp_iff.mpr
          (mul_nonneg hτ (sub_nonneg.mpr (profile_le hk hr.le (by linarith))))
        rw [abs_of_nonneg (ha x).1]
        exact (ha x).2.trans hw
    have hnorm := norm_scalar_mono g.vol u a W hs
    have ht (x : M) (hx : N u x ≠ 0) : |W x| ≤ 1 := by
      obtain ⟨hlo,hhi⟩ := hn x hx
      change |Real.exp (τ*(profile k l (ρ x)-γ))| ≤ 1
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hτ (sub_nonpos.mpr (profile_le hk (by linarith) (by linarith)))
    have hout := scalar_norm g.vol W (N u) zero_le_one ht
    rw [one_mul] at hout
    have he := estimate τ hT γ u (fun x hx => by
      obtain ⟨hv,hi⟩ := hu x hx
      have lo := hl x hv
      exact ⟨by rw [abs_of_nonneg (sub_nonneg.mpr lo)]; linarith,
        (hc x hv (by linarith)).1⟩)
    exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm) hτ).trans
      (he.trans (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hout) (by norm_num)))
  have eqz : z = 0 := toL2_injective g.vol ((norm_eq_zero.mp hz).trans (map_zero _).symm)
  intro x hx
  by_contra! hle
  have hb := hloc x (by linarith)
  have ha' := ha1.filter_mono (nhds_le_nhdsSet (s := {x | ρ x ≤ l}) hle)
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [hb,ha'] with y hyb hya
  have := DFunLike.congr_fun eqz y
  change a y • u y = 0 at this
  rwa [hya,one_smul,hyb] at this

end Submission.Lib.FramedDiracContinuation
