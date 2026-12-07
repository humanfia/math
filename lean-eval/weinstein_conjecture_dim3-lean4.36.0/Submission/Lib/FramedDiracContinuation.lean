-- Adapted from: here:o008
import Submission.Lib.FramedDiracContinuation.DiracSupport

/-! # Weak unique continuation for the framed spin Dirac operator


A smooth harmonic spinor that vanishes near one point vanishes on a connected
smooth Euclidean chart. The proof uses Stokes' identity for the background volume,
a positive commutator estimate, and a closest point of the support in coordinates.
-/

noncomputable section

namespace Submission.Lib.FramedDiracContinuation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- A harmonic spinor vanishing in a nonempty open neighborhood vanishes on the domain. -/
def WeakContinuation (f : Frame I M) (B : M → Fin 3 → ℝ) (U : Set M) : Prop :=
  ∀ s : M → Spinor, (∀ x ∈ U, ContMDiffAt I 𝓘(ℝ,Spinor) ∞ s x ∧ f.dirac B s x = 0) →
    (∃ x ∈ U, s =ᶠ[𝓝 x] 0) → EqOn s 0 U

/-- The squared radius in Euclidean coordinates has nonzero frame gradient away from its center. -/
theorem radial_gradient (f : Frame I M) (ρ : C^∞⟮I,M;ℝ⟯) {e : P → M} {z t : P} (ht : t ≠ z)
    (he : ContMDiffAt 𝓘(ℝ,P) I ∞ e t) (hρ : ⇑ρ ∘ e =ᶠ[𝓝 t] fun y => ‖y-z‖^2) :
    0 < normSquare (grad f ρ) (e t) := by
  rw [normSquare_apply]
  by_contra! h
  have hzero (i : Fin 3) : grad f ρ i (e t) = 0 := by
    have hi := Finset.single_le_sum (s := Finset.univ) (fun j _ => sq_nonneg (grad f ρ j (e t))) (Finset.mem_univ i)
    nlinarith only [hi,h,sq_nonneg (grad f ρ i (e t))]
  have hm : mfderiv I 𝓘(ℝ) ρ (e t) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    rw [← f.expand (e t) w,map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul]; change f.covec i (e t) w * grad f ρ i (e t) = 0; rw [hzero,mul_zero]
  have hd := mfderiv_comp (I := 𝓘(ℝ,P)) (I' := I) (I'' := 𝓘(ℝ)) t
    (ρ.contMDiff.mdifferentiable (by simp) (e t)) (he.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, hρ.fderiv_eq, hm, ContinuousLinearMap.zero_comp] at hd
  have hr := (hasStrictFDerivAt_norm_sq (t-z)).hasFDerivAt.comp t ((hasFDerivAt_id t).sub_const z)
  have hv := DFunLike.congr_fun (hr.fderiv.symm.trans hd) (t-z)
  change (2:ℕ) • ⟪t-z,t-z⟫_ℝ = (0:ℝ) at hv
  rw [real_inner_self_eq_norm_sq,two_smul] at hv
  nlinarith only [hv,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ht))]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [FiniteDimensional ℝ E] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Propagate a neighborhood of vanishing through a connected Euclidean coordinate domain. -/
theorem weak_in_coordinates [ProperSpace P] [IsFiniteMeasure g.vol] [g.vol.IsOpenPosMeasure]
    (hdiv : DivergenceIdentity g) (B : Fin 3 → C^∞⟮I,M;ℝ⟯) (e : OpenPartialHomeomorph P M)
    {U : Set P} (hU : IsOpen U) (hconn : IsPreconnected U) (hsrc : U ⊆ e.source)
    (hsmooth : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ,P) I ∞ e x ∧ ContMDiffAt I 𝓘(ℝ,P) ∞ e.symm (e x)) :
    WeakContinuation g.frame (fun x i => B i x) (e '' U) := by
  intro s hs hex
  let Z := (tsupport s)ᶜ
  have him : IsPreconnected (e '' U) := hconn.image _ (e.continuousOn.mono hsrc)
  obtain ⟨v₀,hv₀,hzero⟩ := hex
  have hmeet : ((e '' U) ∩ Z).Nonempty := ⟨v₀,hv₀,notMem_tsupport_iff_eventuallyEq.mpr hzero⟩
  suffices hclosed : closure Z ∩ (e '' U) ⊆ Z by
    intro y hy
    exact image_eq_zero_of_notMem_tsupport ((him.subset_of_closure_inter_subset (isClosed_tsupport _).isOpen_compl hmeet hclosed) hy)
  rintro y ⟨hcl,x,hx,rfl⟩
  by_contra houtside
  have hxs : e x ∈ tsupport s := Classical.not_not.mp houtside
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU x hx
  let R := r/5
  have hR : 0 < R := by dsimp [R]; positivity
  have hRr : 3*R < r := by dsimp [R]; linarith
  have hbU {w : ℝ} (hw : w ≤ 3*R) : closedBall x w ⊆ U :=
    fun _ hy => hball (lt_of_le_of_lt hy (hw.trans_lt hRr))
  let K (w : ℝ) := e '' closedBall x w
  let O (w : ℝ) := e '' ball x w
  have hK {w : ℝ} (hw : w ≤ 3*R) : IsClosed (K w) :=
    ((isCompact_closedBall x w).image_of_continuousOn (e.continuousOn.mono ((hbU hw).trans hsrc))).isClosed
  have hO {w : ℝ} (hw : w ≤ 3*R) : IsOpen (O w) :=
    e.isOpen_image_of_subset_source isOpen_ball ((ball_subset_closedBall.trans (hbU hw)).trans hsrc)
  have hOR : e x ∈ O R := mem_image_of_mem _ (mem_ball_self hR)
  obtain ⟨w,⟨z,hz,rfl⟩,hzZero⟩ := (mem_closure_iff.mp hcl) _ (hO (by linarith : R ≤ 3*R)) hOR
  have hzdist : dist z x < R := hz
  have hxK : e x ∈ K (2*R) := mem_image_of_mem _ (mem_closedBall_self (by linarith))
  have hzK : e z ∈ K (2*R) := mem_image_of_mem _ (by change dist z x ≤ 2*R; linarith)
  have hOU : O (3*R) ⊆ e '' U := image_mono (ball_subset_closedBall.trans (hbU le_rfl))
  obtain ⟨v,hvEq,hvSup⟩ := extend_near (I := I) (hK (by linarith : 2*R ≤ 3*R)) (hO le_rfl)
    (image_mono (closedBall_subset_ball (by linarith : 2*R < 3*R))) s (fun y hy => (hs y (hOU hy)).1)
  have hxv : e x ∈ tsupport ⇑v := by
    by_contra h
    exact (notMem_tsupport_iff_eventuallyEq.mpr ((hvEq.filter_mono (nhds_le_nhdsSet hxK)).symm.trans
      (notMem_tsupport_iff_eventuallyEq.mp h))) hxs
  have hzv : e z ∉ tsupport ⇑v := notMem_tsupport_iff_eventuallyEq.mpr
    ((hvEq.filter_mono (nhds_le_nhdsSet hzK)).trans (notMem_tsupport_iff_eventuallyEq.mp hzZero))
  let D (y : M) := ‖e.symm y-z‖^2
  have hDs (y : M) (hy : y ∈ e '' U) : ContMDiffAt I 𝓘(ℝ) ∞ D y := by
    obtain ⟨t,ht,rfl⟩ := hy
    exact ((contDiff_norm_sq ℝ).contMDiff _).comp _ ((hsmooth t ht).2.sub contMDiffAt_const)
  obtain ⟨ρ,hρ,_⟩ := extend_near (I := I) (hK (w := 3*R) le_rfl)
    (e.isOpen_image_of_subset_source hU hsrc) (image_mono (hbU le_rfl)) D hDs
  have coord (t : P) (ht : t ∈ closedBall x (3*R)) : ρ (e t) = ‖t-z‖^2 := by
    have he := hρ.self_of_nhdsSet (mem_image_of_mem e ht)
    change ρ (e t) = ‖e.symm (e t)-z‖^2 at he
    rwa [e.left_inv (hsrc (hbU le_rfl ht))] at he
  have hgrad (y : M) (hy : y ∈ tsupport ⇑v) : 0 < normSquare (grad g.frame ρ) y := by
    obtain ⟨t,ht,rfl⟩ := hvSup hy
    have htu := hbU le_rfl (ball_subset_closedBall ht)
    apply radial_gradient g.frame ρ (e := e) (z := z) (t := t) (fun h => hzv (h ▸ hy)) (hsmooth t htu).1
    filter_upwards [isOpen_ball.mem_nhds ht] with w hw
    exact coord w (ball_subset_closedBall hw)
  have compactV : IsCompact (tsupport ⇑v) := (isClosed_tsupport _).isCompact
  obtain ⟨b,hb,hbound⟩ := compactV.exists_forall_le' (normSquare (grad g.frame ρ)).contMDiff.continuous.continuousOn hgrad
  obtain ⟨y,hy,hmin⟩ := compactV.exists_isMinOn ⟨_,hxv⟩ ρ.contMDiff.continuous.continuousOn
  have hl : ρ y < R^2 := by
    have hx' := coord x (mem_closedBall_self (by linarith))
    have hx2 : ‖x-z‖ < R := by rwa [← dist_eq_norm,dist_comm]
    exact (hmin hxv).trans_lt (hx' ▸ (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hx2)
  have hh := no_support_minimum g hdiv B ρ v (m := Real.sqrt b) (δ := R^2 - ρ y) (Real.sqrt_pos.mpr hb)
    (sub_pos.mpr hl) (fun w hw => hmin hw) (fun w hw hρw => ?_) y hy
  · exact (lt_irrefl _ hh)
  · refine ⟨(Real.sq_sqrt hb.le).le.trans (hbound w hw),?_⟩
    obtain ⟨t,ht,rfl⟩ := hvSup hw
    have hval := coord t (ball_subset_closedBall ht)
    have htz : dist t z < R := by
      rw [dist_eq_norm]
      apply (sq_lt_sq₀ (norm_nonneg _) hR.le).mp
      linarith only [hρw,hval]
    have htx : dist t x ≤ 2*R := by linarith only [dist_triangle t z x,hzdist,htz]
    have hvlocal := hvEq.filter_mono (nhds_le_nhdsSet (show e t ∈ K (2*R) from mem_image_of_mem e htx))
    exact (dirac_germ g.frame _ hvlocal).trans (hs _ (hOU ⟨t,ht,rfl⟩)).2

private theorem box_is_ball : box = ball (0 : BoxSpace) 1 := by
  rw [← Prod.mk_zero_zero (M := ℝ) (N := ℂ), ← ball_prod_same]
  change Set.Ioo (-1 : ℝ) 1 ×ˢ ball (0:ℂ) 1 = ball (0:ℝ) 1 ×ˢ ball (0:ℂ) 1
  simp [Real.ball_eq_Ioo]

/-- In particular, each of the actual unit Reeb boxes has weak continuation. -/
theorem weak_on_box [IsFiniteMeasure g.vol] [g.vol.IsOpenPosMeasure]
    (hdiv : DivergenceIdentity g) (B : Fin 3 → C^∞⟮I,M;ℝ⟯) (e : OpenPartialHomeomorph BoxSpace M)
    (he : SmoothChart I e) : WeakContinuation g.frame (fun x i => B i x) (e '' box) := by
  let P := WithLp 2 BoxSpace
  let L : P ≃L[ℝ] BoxSpace := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ
  let a := L.toHomeomorph.transOpenPartialHomeomorph e
  let U := L ⁻¹' box
  have hunit := box_is_ball
  have hbox : IsOpen box := hunit ▸ isOpen_ball
  have hclosed : box ⊆ closedBall (0 : BoxSpace) 2 := hunit ▸ ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hs : ∀ x ∈ U, L x ∈ box := fun _ h => h
  have hU : U = L.symm '' box := by
    ext v
    exact ⟨fun hv => ⟨L v,hv,L.symm_apply_apply v⟩, fun ⟨w,hw,hwv⟩ => hwv ▸ (by change L (L.symm w) ∈ box; simpa)⟩
  have hconn : IsPreconnected U := by
    rw [hU,hunit]
    exact (convex_ball (0 : BoxSpace) 1).isPreconnected.image _ L.symm.continuous.continuousOn
  have him : a '' U = e '' box := by
    ext z
    exact ⟨fun ⟨w,hw,heq⟩ => ⟨L w,hs w hw,heq⟩,fun ⟨w,hw,heq⟩ =>
      ⟨L.symm w,by change L (L.symm w) ∈ box; simpa, by change e (L (L.symm w)) = z; simpa using heq⟩⟩
  rw [← him]
  apply weak_in_coordinates g hdiv B a (hbox.preimage L.continuous) hconn
  · intro w hw
    exact (he _ (hclosed (hs w hw))).1
  · intro w hw
    obtain ⟨_,h₁,h₂⟩ := he _ (hclosed (hs w hw))
    exact ⟨h₁.comp w (L.contDiff.contMDiff _), (L.symm.contDiff.contMDiff _).comp (a w) h₂⟩

/-- A nonzero harmonic spinor on a connected manifold is nonzero on a dense set. -/
theorem dense_nonzero [PreconnectedSpace M] [IsFiniteMeasure g.vol] [g.vol.IsOpenPosMeasure]
    (hdiv : DivergenceIdentity g) (B : Fin 3 → C^∞⟮I,M;ℝ⟯) {s : M → Spinor}
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (hd : ∀ x, g.frame.dirac (fun y i => B i y) s x = 0)
    (hn : ∃ x, s x ≠ 0) : Dense {x | s x ≠ 0} := by
  let Z := interior {x | s x = 0}
  have hclosed : IsClosed Z := by
    apply closure_subset_iff_isClosed.mp
    intro x hx
    obtain ⟨i,hi⟩ := c.covers x
    have hopen : IsOpen (c.chart i '' box) := by
      apply (c.chart i).isOpen_image_of_subset_source (box_is_ball ▸ isOpen_ball)
      intro p hp
      exact (c.smooth i p ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2))) (box_is_ball ▸ hp))).1
    obtain ⟨y,hy,hyZ⟩ := (mem_closure_iff.mp hx) _ hopen hi
    have hyloc : s =ᶠ[𝓝 y] 0 := mem_interior_iff_mem_nhds.mp hyZ
    have hzero := weak_on_box g hdiv B _ (c.smooth i) s (fun p _ => ⟨hs p,hd p⟩) ⟨y,hy,hyloc⟩
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hopen.mem_nhds hi) (fun p hp => hzero hp))
  have hne : Z ≠ univ := by
    obtain ⟨x,hx⟩ := hn
    intro h
    exact hx (interior_subset (h.symm ▸ mem_univ x))
  have hZ : Z = ∅ := (isClopen_iff.mp ⟨hclosed,isOpen_interior⟩).resolve_right hne
  rw [dense_iff_closure_eq, ← compl_inj_iff, ← interior_compl]
  simpa only [compl_univ, mem_ofPred_eq, compl_ofPred, not_not] using hZ

end Submission.Lib.FramedDiracContinuation
