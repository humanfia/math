-- Adapted from this LOT tree, o008/x0033 at 46a7429, LocalPhase.lean.
import Submission.Obl.Weinstein__parametricIrreducibleTransversality.PerturbationKernel
import Submission.Lib.FramedDiracContinuation
import Submission.Lib.RadialGauge
import Submission.Obl.Weinstein__smallCurvaturePrimitive.ChartGauges

/-! # Local gauge primitives and continuation of the phase of a zero mode -/

noncomputable section

namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality.LocalPhase

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__smallCurvaturePrimitive
  (pullOne pullOne_smoothAt box_open box_ball box_in_double chart_inverse_derivatives chart_curvature)
open ContactSpinConnection Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge
open PerturbationKernel
open Set Filter
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]

/-- Integrate a closed one-form radially in the box and pull the primitive back
to the image of the box. -/
theorem primitive_of_curl_zero (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {b : M → Fin 3 → ℝ}
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun y => b y j)) (hcurl : f.curl b = 0) :
    ∃ p : M → ℝ, ∀ x ∈ e '' box, ContMDiffAt I 𝓘(ℝ) ∞ p x ∧
      ∀ j, f.deriv j p x = b x j := by
  let P := oneFormOfComponents f b hb
  let A := pullOne I e P
  have hP : f.components P = b := components_oneFormOfComponents ..
  have hA : ContDiffOn ℝ ∞ A box := fun y hy =>
    (pullOne_smoothAt P (he y (box_in_double hy)).2.1).contDiffWithinAt
  have hF := frameExterior_derivative f P
  have hzero (x : M) (v w : TangentSpace I x) : frameExterior f P x v w = 0 := by
    let coord (v : TangentSpace I x) (j : Fin 3) := f.covec j x v
    have hv (v : TangentSpace I x) : frameVector f x (coord v) = v := f.expand x v
    rw [← hv v, ← hv w, frame_twoForm_cross f hF]
    simp only [frame_magnetic_curl _ hF, hP, hcurl, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hflat (y) (hy : y ∈ box) (v w : BoxSpace) : curv A y v w = 0 :=
    (chart_curvature he hF hy v w).trans (hzero ..)
  have hconv : Convex ℝ box := box_ball ▸ convex_ball _ _
  obtain ⟨χ,hχ,_,hg⟩ := Submission.Lib.RadialGauge.exists_radialGauge box_open hconv hA
    (a := (0:BoxSpace)) (by rw [box_ball]; exact Metric.mem_ball_self zero_lt_one)
    (C := 0) le_rfl (fun y hy v w => by rw [hflat y hy v w]; simp)
  refine ⟨χ ∘ e.symm, ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨hsrc,hmap,hinv⟩ := he y (box_in_double hy)
  have hχ' := (hχ y hy).contDiffAt (box_open.mem_nhds hy)
  have hleft := e.left_inv hsrc
  have hχe : ContMDiffAt 𝓘(ℝ,BoxSpace) 𝓘(ℝ) ∞ χ (e.symm (e y)) := hleft.symm ▸ hχ'.contMDiffAt
  refine ⟨hχe.comp (e y) hinv, ?_⟩
  have hbound := (hg y hy).2.2
  change ‖A y - fderiv ℝ χ y‖ ≤ 0 * ‖y - 0‖ / 2 at hbound
  have hgrad := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hbound : ‖A y - fderiv ℝ χ y‖ ≤ 0))
  have hc := mfderiv_comp (I := I) (I' := 𝓘(ℝ,BoxSpace)) (I'' := 𝓘(ℝ)) (e y)
    (hχe.mdifferentiableAt (by simp)) (hinv.mdifferentiableAt (by simp))
  rw [hleft, mfderiv_eq_fderiv, ← hgrad] at hc
  have hids := (chart_inverse_derivatives hsrc hmap hinv).1
  change mfderiv I 𝓘(ℝ) _ (e y) = ((P (e y)).comp _).comp _ at hc
  intro j
  have hj := DFunLike.congr_fun hc (f.vec j (e y))
  have hi := DFunLike.congr_fun hids (f.vec j (e y))
  exact hj.trans ((congrArg (P (e y)) hi).trans (congrFun (congrFun hP (e y)) j))

/-- Weak unique continuation for the Dirac operator on one open set. -/
abbrev WeakContinuation (f : Frame I M) (B : M → Fin 3 → ℝ) (U : Set M) : Prop :=
  Submission.Lib.FramedDiracContinuation.WeakContinuation f B U

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- Local weak unique continuation on an open cover makes the nonzero locus of
a nontrivial harmonic spinor dense in the connected manifold. -/
theorem dense_nonzero [PreconnectedSpace M] (f : Frame I M) (B : M → Fin 3 → ℝ) {ι : Type*}
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (hu : ∀ i, WeakContinuation f B (U i)) {s : M → Spinor}
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (hd : ∀ x, f.dirac B s x = 0)
    (hn : ∃ x, s x ≠ 0) : Dense {x | s x ≠ 0} := by
  let Z := interior {x | s x = 0}
  have hclosed : IsClosed Z := by
    apply closure_subset_iff_isClosed.mp
    intro x hx
    obtain ⟨i,hi⟩ := hcover x
    obtain ⟨y,hy,hyZ⟩ := (mem_closure_iff.mp hx) _ (hU i) hi
    have hyloc : s =ᶠ[𝓝 y] 0 := mem_interior_iff_mem_nhds.mp hyZ
    have hzero := hu i s (fun p _ => ⟨hs p,hd p⟩) ⟨y,hy,hyloc⟩
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset ((hU i).mem_nhds hi) (fun y hy => hzero hy))
  have hne : Z ≠ univ := by
    obtain ⟨x,hx⟩ := hn
    intro h
    exact hx (interior_subset (h.symm ▸ mem_univ x))
  have hZ : Z = ∅ := (isClopen_iff.mp ⟨hclosed,isOpen_interior⟩).resolve_right hne
  rw [dense_iff_closure_eq, ← compl_inj_iff, ← interior_compl]
  simpa only [compl_univ, mem_ofPred_eq, compl_ofPred, not_not] using hZ

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- On an open set where all three frame derivatives vanish, a smooth function
agrees with its value at a point throughout a neighborhood. -/
theorem locally_const_on (c : BoxCover I M) (f : Frame I M) {U : Set M} (ho : IsOpen U)
    {q : M → ℝ} (hsm : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) ∞ q x)
    (hd : ∀ x ∈ U, ∀ j, f.deriv j q x = 0) {x : M} (hx : x ∈ U) :
    q =ᶠ[𝓝 x] (fun _ => q x) := by
  obtain ⟨i,p,hp,rfl⟩ := c.covers x
  let e := c.chart i
  have hchart {v : BoxSpace} (hv : v ∈ box) := c.smooth i v (box_in_double hv)
  have hn : e ⁻¹' U ∩ box ∈ 𝓝 p := inter_mem ((hchart hp).2.1.continuousAt (ho.mem_nhds hx))
    (box_open.mem_nhds hp)
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp hn
  let V := Metric.ball p ρ
  have hV : IsOpen (e '' V) := e.isOpen_image_of_subset_source Metric.isOpen_ball
    (fun v hv => (hchart (hsub hv).2).1)
  filter_upwards [hV.mem_nhds (Set.mem_image_of_mem e (Metric.mem_ball_self hρ))] with y hy
  obtain ⟨v,hv,rfl⟩ := hy
  have hder {w : BoxSpace} (hw : w ∈ V) : HasFDerivAt (q ∘ e) (0 : BoxSpace →L[ℝ] ℝ) w := by
    obtain ⟨h1,h2⟩ := hsub hw
    have hzero : mfderiv I 𝓘(ℝ) q (e w) = 0 := by
      ext a
      rw [← f.expand (e w) a, map_sum]
      have h := hd (e w) h1
      unfold Frame.deriv at h
      simp only [map_smul, h]
      change ∑ j, f.covec j (e w) a * (0 : ℝ) = 0
      simp
    have H := ((hsm (e w) h1).mdifferentiableAt (by simp)).hasMFDerivAt.comp w
      ((hchart h2).2.1.mdifferentiableAt (by simp)).hasMFDerivAt
    have H' := H.hasFDerivAt
    rw [hzero, ContinuousLinearMap.zero_comp] at H'
    exact H'
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p ρ).isPreconnected
    (fun _ hw => (hder hw).differentiableAt.differentiableWithinAt) (fun _ hw => (hder hw).fderiv)
    hv (Metric.mem_ball_self hρ)

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem dirac_add_at (f : Frame I M) (B : M → Fin 3 → ℝ) {v w : M → Spinor} {x : M}
    (hv : MDifferentiableAt I 𝓘(ℝ,Spinor) v x) (hw : MDifferentiableAt I 𝓘(ℝ,Spinor) w x) :
    f.dirac B (fun y => v y + w y) x = f.dirac B v x + f.dirac B w x := by
  have hh (j : Fin 3) : f.deriv j (fun y => v y + w y) x = f.deriv j v x + f.deriv j w x :=
    DFunLike.congr_fun (hv.hasMFDerivAt.add hw.hasMFDerivAt).mfderiv (f.vec j x)
  simp only [dirac_decomposition, diracPrincipal, spinCov, hh, smul_add, map_add]
  simp only [Finset.sum_add_distrib]
  abel

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem dirac_congr (f : Frame I M) (B : M → Fin 3 → ℝ) {v w : M → Spinor} {x : M}
    (h : v =ᶠ[𝓝 x] w) : f.dirac B v x = f.dirac B w x := by
  simp only [dirac_decomposition,diracPrincipal,spinCov,Frame.deriv,h.mfderiv_eq,h.self_of_nhds]
  rfl

private theorem cliff_symbol_injective {t : Spinor} (ht : t ≠ 0) {ξ : Fin 3 → ℝ}
    (h : ∑ j, ξ j • cliff j t = 0) : ξ = 0 := by
  by_contra hn
  let V : Variation := (0,t,0)
  have he : hessianSymbol ξ V = hessianSymbol ξ 0 := by
    have hc (j : Fin 3) : cliff j 0 = 0 := (cliffL_apply j 0).symm.trans (map_zero _)
    simp [hessianSymbol, V, h, hc]
  exact ht (congrArg (fun v : Variation => v.2.1) (hessianSymbol_injective hn he))

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- Pointwise real dependence of two harmonic spinors is constant throughout a
continuation domain if one of the spinors is nonzero somewhere in it. -/
theorem constant_multiple_on_patch (c : BoxCover I M) (f : Frame I M) (B : M → Fin 3 → ℝ)
    {U : Set M} (ho : IsOpen U) (huc : WeakContinuation f B U) {s t : M → Spinor}
    (hs : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ,Spinor) ∞ s x ∧ f.dirac B s x = 0)
    (ht : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ,Spinor) ∞ t x ∧ f.dirac B t x = 0)
    (hn : ∃ x ∈ U, t x ≠ 0)
    (hline : ∀ x ∈ U, t x ≠ 0 → ∃ k : ℝ, s x = k • t x) :
    ∃ k : ℝ, ∀ y ∈ U, s y = k • t y := by
  let V := U ∩ {y | t y ≠ 0}
  have hV : IsOpen V := (show ContinuousOn t U from fun x hx => (ht x hx).1.continuousAt.continuousWithinAt).isOpen_inter_preimage ho isOpen_compl_singleton
  let q (x : M) := spinPair (s x) (t x) / spinPair (t x) (t x)
  have hq (x : M) (hx : x ∈ V) : ContMDiffAt I 𝓘(ℝ) ∞ q x := by
    have bil {v w : M → Spinor} (hv : ContMDiffAt I 𝓘(ℝ,Spinor) ∞ v x)
        (hw : ContMDiffAt I 𝓘(ℝ,Spinor) ∞ w x) :
        ContMDiffAt I 𝓘(ℝ) ∞ (fun y => spinPair (v y) (w y)) x :=
      ((spinPair.contDiff.contMDiff _).comp x hv).clm_apply hw
    exact (bil (hs x hx.1).1 (ht x hx.1).1).div₀ (bil (ht x hx.1).1 (ht x hx.1).1)
      (spinPair_self_ne_zero hx.2)
  have he (x : M) (hx : x ∈ V) : s x = q x • t x := by
    obtain ⟨k,hk⟩ := hline x hx.1 hx.2
    have hqk : q x = k := by
      unfold q
      rw [hk, map_smul, smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (spinPair_self_ne_zero hx.2)]
    rw [hqk,hk]
  have hd (x : M) (hx : x ∈ V) (j : Fin 3) : f.deriv j q x = 0 := by
    have hloc : s =ᶠ[𝓝 x] (fun y => q y • t y) := Filter.mem_of_superset (hV.mem_nhds hx) (fun y hy => he y hy)
    have hh := dirac_congr f B hloc
    rw [(hs x hx.1).2, dirac_smul_at f B ((hq x hx).mdifferentiableAt (by simp))
      ((ht x hx.1).1.mdifferentiableAt (by simp)),(ht x hx.1).2,smul_zero,add_zero] at hh
    exact congrFun (cliff_symbol_injective hx.2 hh.symm) j
  obtain ⟨x,hx,hnx⟩ := hn
  let k := q x
  have hloc := locally_const_on c f hV hq hd (x := x) ⟨hx,hnx⟩
  let w (y : M) := s y + (-k) • t y
  have hw (y : M) (hy : y ∈ U) : ContMDiffAt I 𝓘(ℝ,Spinor) ∞ w y ∧ f.dirac B w y = 0 := by
    have hst : ContMDiffAt I 𝓘(ℝ,Spinor) ∞ (fun z => -k • t z) y :=
      (((-k) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff _).comp y (ht y hy).1
    refine ⟨(hs y hy).1.add hst, ?_⟩
    change f.dirac B (fun z => s z + (-k) • t z) y = 0
    rw [dirac_add_at f B ((hs y hy).1.mdifferentiableAt (by simp)) (hst.mdifferentiableAt (by simp)),
      (hs y hy).2, zero_add, dirac_smul_at f B (z := fun _ => -k) mdifferentiableAt_const
      ((ht y hy).1.mdifferentiableAt (by simp)), (ht y hy).2, smul_zero, add_zero]
    have hz (j : Fin 3) : f.deriv j (fun _ : M => -k) y = 0 := by simp only [Frame.deriv,mfderiv_const]; rfl
    simp only [hz,zero_smul,Finset.sum_const_zero]
  have hwloc : w =ᶠ[𝓝 x] 0 := by
    filter_upwards [hloc,hV.mem_nhds (show x ∈ V from ⟨hx,hnx⟩)] with y hy hyV
    change s y + (-k) • t y = 0
    rw [he y hyV, show q y = k from hy, neg_smul, add_neg_cancel]
  have hall := huc w hw ⟨x,hx,hwloc⟩
  refine ⟨k,fun y hy => ?_⟩
  exact sub_eq_zero.mp (by simpa only [w,neg_smul,← sub_eq_add_neg,Pi.zero_apply] using hall hy)

omit [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A dense nonzero locus makes the local smooth phase coefficients agree even
at zeros of the spinors. -/
theorem glue_coefficients {ι : Type*} (U : ι → Set M) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) {s t : M → Spinor} (hd : Dense {x | t x ≠ 0})
    (q : ι → M → ℝ) (hq : ∀ i x, x ∈ U i → ContMDiffAt I 𝓘(ℝ) ∞ (q i) x)
    (he : ∀ i x, x ∈ U i → s x = q i x • t x) :
    ∃ z : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ z ∧ ∀ x, s x = z x • t x := by
  choose idx hi using hc
  let z (x : M) := q (idx x) x
  have agree (i j : ι) : EqOn (q i) (q j) (U i ∩ U j) := by
    let W := U i ∩ U j
    have hW : EqOn (q i) (q j) (W ∩ {x | t x ≠ 0}) := by
      intro x hx
      exact (smul_left_injective ℝ hx.2) ((he i x hx.1.1).symm.trans (he j x hx.1.2))
    exact hW.of_subset_closure (fun x hx => (hq i x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hq j x hx.2).continuousAt.continuousWithinAt) inter_subset_left
      (hd.open_subset_closure_inter ((ho i).inter (ho j)))
  refine ⟨z, ?_, fun x => he (idx x) x (hi x)⟩
  intro x
  apply (hq (idx x) x (hi x)).congr_of_eventuallyEq
  filter_upwards [(ho _).mem_nhds (hi x)] with y hy
  exact agree (idx y) (idx x) ⟨hi y,hy⟩

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
  {a h : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Under local weak unique continuation for the spin Dirac operator, every
irreducible solution has trivial smooth cokernel for the Hessian augmented by
all exact curvature perturbations. Zeros of the critical spinor are allowed. -/
theorem annihilator_zero_of_weakContinuation {r : ℝ} (hr : 0 < r) {u : Configuration I M}
    (hu : Solves g h r u) (hirr : ∃ x, u.spinor x ≠ 0)
    (huc : ∀ i, WeakContinuation g.frame (g.frame.components u.potential) (c.chart i '' box))
    {v : M → Variation} (hv : Eigen g r u 1 0 v) (hk : KillsPerturbations g (fun y => (v y).1)) :
    v = 0 := by
  let U (i : Fin c.size) := c.chart i '' box
  let B := g.frame.components u.potential
  let b (x : M) := (v x).1
  let s (x : M) := (v x).2.1
  let Φ := scaledSpinor r u
  let t (x : M) := Complex.I • Φ x
  have ho (i) : IsOpen (U i) := (c.chart i).isOpen_image_of_subset_source box_open
    (fun p hp => (c.smooth i p (box_in_double hp)).1)
  have hd := dense_nonzero g.frame B U ho c.covers huc hu.1 hu.2.2.1 hirr
  have ht : ContMDiff I 𝓘(ℝ,Spinor) ∞ t :=
    ((Complex.I • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ).contDiff.contMDiff.comp
      (scaled_spinor_smooth g hu)
  have hdir (x) : g.frame.dirac B t x = 0 := imag_scaled_dirac_zero g hu x
  have hdt : Dense {x | t x ≠ 0} := hd.mono fun x hx =>
    smul_ne_zero Complex.I_ne_zero (smul_ne_zero (Real.sqrt_pos.mpr (mul_pos (by norm_num) hr)).ne' hx)
  let P := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let Q := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  have hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s := ((ContinuousLinearMap.fst ℝ Spinor ℝ).comp Q).contDiff.contMDiff.comp hv.1
  have hb (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y => b y j) :=
    ((ContinuousLinearMap.proj j).comp P).contDiff.contMDiff.comp hv.1
  have hc := (killsPerturbations_iff g hb).mp hk
  choose p hp using fun i => primitive_of_curl_zero g.frame (c.smooth i) hb hc
  have localPhase (i : Fin c.size) : ∃ k : ℝ, ∀ x ∈ U i, s x = (k - p i x) • t x := by
    let w (x : M) := s x + p i x • t x
    have hw (x : M) (hx : x ∈ U i) : ContMDiffAt I 𝓘(ℝ,Spinor) ∞ w x ∧ g.frame.dirac B w x = 0 := by
      obtain ⟨hp0,hp1⟩ := hp i x hx
      have hpT : ContMDiffAt I 𝓘(ℝ,Spinor) ∞ (fun y => p i y • t y) x := hp0.smul (ht x)
      refine ⟨(hs x).add hpT, ?_⟩
      change g.frame.dirac B (fun y => s y + p i y • t y) x = 0
      rw [dirac_add_at _ _ (hs.mdifferentiable (by simp) x) (hpT.mdifferentiableAt (by simp)),
        dirac_smul_at _ _ (hp0.mdifferentiableAt (by simp)) (ht.mdifferentiable (by simp) x),
        hdir,smul_zero,add_zero]
      have hcl (j : Fin 3) : cliff j (t x) = Complex.I • cliff j (Φ x) := by
        simpa only [t,cliffL_apply] using (cliffL j).map_smul Complex.I (Φ x)
      simp only [hp1,hcl]
      exact (kernel_rows g hr hu hirr hv hk x).2
    have hnU : (U i).Nonempty := Set.Nonempty.image _ ⟨0, by rw [box_ball]; exact Metric.mem_ball_self zero_lt_one⟩
    obtain ⟨x,hxt,hx⟩ := hdt.exists_mem_open (ho i) hnU
    obtain ⟨k,hk'⟩ := constant_multiple_on_patch c g.frame B (ho i) (huc i) hw
      (fun y _ => ⟨ht y,hdir y⟩) ⟨x,hx,hxt⟩ (fun y hy hyt => by
        have hΦ : Φ y ≠ 0 := fun h => hyt (by simp [t,h])
        have he := spinor_is_phase hΦ (kernel_rows g hr hu hirr hv hk y).1
        refine ⟨phaseRatio (Φ y) (s y) + p i y, ?_⟩
        change s y + p i y • t y = _
        rw [add_smul]
        exact congrArg (· + p i y • t y) he)
    refine ⟨k,fun y hy => ?_⟩
    rw [sub_smul, ← hk' y hy]
    exact (add_sub_cancel_right ..).symm
  choose k hloc using localPhase
  obtain ⟨z,hz,he⟩ := glue_coefficients U ho c.covers hdt (fun i y => k i - p i y)
    (fun i y hy => contMDiffAt_const.sub (hp i y hy).1) hloc
  exact kernel_zero_of_phase g hr hu hd hv hz he

end Submission.Obl.Weinstein__parametricIrreducibleTransversality.LocalPhase
