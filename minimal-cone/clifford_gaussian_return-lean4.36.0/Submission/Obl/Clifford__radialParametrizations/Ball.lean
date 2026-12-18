import Submission.Obl.Clifford__radialParametrizations.Stability

/-! Smooth maps of the ball and local C¹ dependence. -/
open CliffordGaussianReturn Filter Set Submission.Lib.CliffordProfile
  Submission.Lib.CliffordLift Submission.Lib.CliffordChart Submission.Lib.CliffordReturn
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__radialParametrizations

def ball (r : ℝ) := {x : X | dot x x ≤ r}

theorem ballGeom {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ball r) ∧ Convex ℝ (ball r) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) (Real.sqrt r)
  have h : ball r = e.symm ⁻¹' B := by
    ext x
    change dot x x ≤ r ↔ ‖WithLp.toLp 2 x - (0 : EuclideanSpace ℝ (Fin 5))‖ ≤ Real.sqrt r
    rw [sub_zero,Real.le_sqrt (norm_nonneg _) hr,norm_toLp_sq]
  rw [h]
  exact ⟨e.symm.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _),
    (convex_closedBall _ _).linear_preimage e.symm.toLinearEquiv.toLinearMap⟩

theorem dotSmooth {n : ℕ} : ContDiff ℝ ∞ (fun v : E (Fin n) => dot v v) := by
  unfold dot
  fun_prop

theorem ball_mem {r : ℝ} {x : X} (hx : dot x x < r) : ball r ∈ 𝓝 x :=
  (dotSmooth.continuous.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ h => le_of_lt h

/-- The maps and their local identities are defined across the boundary. -/
def Half (r : ℝ) (F G : X → X) : Prop :=
  ∀ x ∈ ball r, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y ∧ dot (F y) (F y) = dot y y ∧ G (F y) = y

def Pair (r : ℝ) (F G : X → X) := Half r F G ∧ Half r G F

variable {r : ℝ} {x : X} {F G U W : X → X}

theorem Half.smooth (h : Half r F G) (hx : x ∈ ball r) : ContDiffAt ℝ ∞ F x :=
  (h _ hx).self_of_nhds.1

theorem Half.rad (h : Half r F G) (hx : x ∈ ball r) : dot (F x) (F x) = dot x x :=
  (h _ hx).self_of_nhds.2.1

theorem Half.mem (h : Half r F G) (hx : x ∈ ball r) : F x ∈ ball r :=
  le_trans (h.rad hx).le hx

theorem Half.left (h : Half r F G) (hx : x ∈ ball r) : G (F x) = x :=
  (h _ hx).self_of_nhds.2.2

theorem Half.comp (hu : Half r U W) (hf : Half r F G) : Half r (U ∘ F) (G ∘ W) := by
  intro x hx
  filter_upwards [hf x hx,(hf.smooth hx).continuousAt.eventually
    (hu _ (hf.mem hx))] with y hy hz
  exact ⟨hz.1.comp _ hy.1, hz.2.1.trans hy.2.1, by simp only [Function.comp_apply,hz.2.2,hy.2.2]⟩

theorem Pair.comp (hu : Pair r U W) (hf : Pair r F G) : Pair r (U ∘ F) (G ∘ W) :=
  ⟨hu.1.comp hf.1, hf.2.comp hu.2⟩

theorem Pair.refl (r : ℝ) : Pair r id id := by
  have h : Half r id id := fun _ _ => Eventually.of_forall fun _ => ⟨contDiffAt_id,rfl,rfl⟩
  exact ⟨h,h⟩

theorem pairOfNear (hr : 0 ≤ r)
    (hs : ∀ᶠ x in 𝓝ˢ (ball r), ContDiffAt ℝ ∞ F x ∧ dot (F x) (F x) = dot x x)
    (hd : ∀ x ∈ ball r, (fderiv ℝ F x).IsInvertible ∧
      ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ X‖ ≤ 1/2) :
    ∃ G, Pair r F G := by
  obtain ⟨hc,hv⟩ := ballGeom hr
  have hf (x) (hx : x ∈ ball r) := (hs.self_of_nhdsSet x hx).1
  have hi : InjOn F (ball r) := by
    let f : X → X := fun x => F x - x
    have d (x) (hx : x ∈ ball r) : HasFDerivAt f (fderiv ℝ F x - .id ℝ X) x :=
      ((hf x hx).differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_id x)
    intro x hx y hy e
    have he := hv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (d z hz).differentiableAt)
      (fun z hz => by rw [(d z hz).fderiv]; exact (hd z hz).2) hx hy
    have eq : f y - f x = x-y := by dsimp [f]; rw [e]; abel
    rw [eq, norm_sub_rev] at he
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith : ‖y-x‖ ≤ 0))).symm
  have him : F '' ball r = ball r := by
    have hsub : F '' ball r ⊆ ball r := by
      rintro _ ⟨x,hx,rfl⟩
      exact le_trans (hs.self_of_nhdsSet x hx).2.le hx
    have hcl := (hc.image_of_continuousOn (f := F)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)).isClosed
    refine Subset.antisymm hsub ?_
    have h0 : (0 : X) ∈ ball r := by simpa [ball,dot_def] using hr
    have hy : F 0 ∈ F '' ball r := mem_image_of_mem _ h0
    apply along (P := fun y => y ∈ F '' ball r) hv.isPreconnected (hsub hy) hy
    intro y _
    by_cases h : y ∈ F '' ball r
    · obtain ⟨x,hx,rfl⟩ := h
      have he : ∀ᶠ z in 𝓝 (F x), z ∈ ball r → z ∈ F '' ball r := by
        rw [← openAt (hf x hx) (hd x hx).1, eventually_map]
        filter_upwards [hs.filter_mono (nhds_le_nhdsSet hx)] with w hw h
        exact ⟨w,le_trans hw.2.ge h,rfl⟩
      filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hm
      exact iff_of_true (hz hm) (mem_image_of_mem _ hx)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds h)] with z hz
      exact iff_of_false hz h
  obtain ⟨G,hl,hu⟩ := inverseCompact hc hi (hs.mono fun _ h => h.1) (fun x hx => (hd x hx).1)
  rw [him] at hu
  refine ⟨G, fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [hs.filter_mono (nhds_le_nhdsSet hx),
      hl.filter_mono (nhds_le_nhdsSet hx)] with y h h' using ⟨h.1,h.2,h'⟩
  · have hx' : x ∈ F '' ball r := him.symm ▸ hx
    obtain ⟨y,hy,rfl⟩ := hx'
    rw [← openAt (hf y hy) (hd y hy).1, eventually_map]
    have he := (hf y hy).continuousAt.eventually
      (hu.filter_mono (nhds_le_nhdsSet (show F y ∈ ball r from
        le_trans (hs.self_of_nhdsSet y hy).2.le hy)))
    filter_upwards [hs.filter_mono (nhds_le_nhdsSet hy), he,
      hl.filter_mono (nhds_le_nhdsSet hy)] with z hz hu' hz'
    exact ⟨hu'.2, by rw [hz',hz.2], hu'.1⟩


section
variable {I A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {l : Filter I} {a : A} {b : B} {P : I → A → B} {f : A → B}

/-- Local first derivative convergence, allowing the base point to vary. -/
structure Near (l : Filter I) (P : I → A → B) (f : A → B) (a : A) : Prop where
  smooth : ∀ᶠ p in l ×ˢ 𝓝 a, ContDiffAt ℝ ∞ (P p.1) p.2
  base : ContDiffAt ℝ ∞ f a
  val : Tendsto (fun p : I × A => P p.1 p.2) (l ×ˢ 𝓝 a) (𝓝 (f a))
  der : Tendsto (fun p : I × A => fderiv ℝ (P p.1) p.2) (l ×ˢ 𝓝 a) (𝓝 (fderiv ℝ f a))

theorem Near.const (l : Filter I) (hf : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x) :
    Near l (fun _ => f) f a :=
  ⟨tendsto_snd.eventually hf, hf.self_of_nhds,
    hf.self_of_nhds.continuousAt.tendsto.comp tendsto_snd,
    (deriv_smooth hf.self_of_nhds).continuousAt.tendsto.comp tendsto_snd⟩

theorem Near.fixed (l : Filter I) (hf : ContDiff ℝ ∞ f) (a : A) :
    Near l (fun _ => f) f a := Near.const l (Eventually.of_forall fun _ => hf.contDiffAt)

theorem Near.congr {g : A → B} (h : Near l P f a) (he : g =ᶠ[𝓝 a] f) : Near l P g a := by
  refine ⟨h.smooth,h.base.congr_of_eventuallyEq he,?_,?_⟩
  · rw [he.eq_of_nhds]; exact h.val
  · rw [he.fderiv_eq]; exact h.der

theorem Near.prod {Q : I → A → C} {g : A → C} (h : Near l P f a) (k : Near l Q g a) :
    Near l (fun i x => (P i x,Q i x)) (fun x => (f x,g x)) a := by
  refine ⟨(h.smooth.and k.smooth).mono fun _ e => e.1.prodMk e.2,
    h.base.prodMk k.base, h.val.prodMk_nhds k.val,?_⟩
  rw [(((h.base.differentiableAt (by simp)).hasFDerivAt).prodMk
    (k.base.differentiableAt (by simp)).hasFDerivAt).fderiv]
  have ht := ((ContinuousLinearMap.prodL (𝕜 := ℝ) (E := A) (F := B) (G := C) ℝ).continuous.tendsto
    (fderiv ℝ f a, fderiv ℝ g a)).comp (h.der.prodMk_nhds k.der)
  apply ht.congr'
  filter_upwards [h.smooth,k.smooth] with p hp hq
  exact ((hp.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hq.differentiableAt (by simp)).hasFDerivAt).fderiv.symm

theorem Near.comp {Q : I → B → C} {g : B → C} (k : Near l Q g (f a)) (h : Near l P f a) :
    Near l (fun i => Q i ∘ P i) (g ∘ f) a := by
  have ht := (tendsto_fst (f := l) (g := 𝓝 a)).prodMk h.val
  have hs := h.smooth.and (ht.eventually k.smooth)
  refine ⟨hs.mono fun p e => e.2.comp (f := P p.1) p.2 e.1, k.base.comp _ h.base, k.val.comp ht,?_⟩
  rw [fderiv_comp _ (k.base.differentiableAt (by simp)) (h.base.differentiableAt (by simp))]
  have hc : Continuous (fun p : (B →L[ℝ] C) × (A →L[ℝ] B) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  apply ((hc.tendsto _).comp ((k.der.comp ht).prodMk_nhds h.der)).congr'
  exact hs.mono fun p e => (fderiv_comp p.2 (e.2.differentiableAt (by simp))
    (e.1.differentiableAt (by simp))).symm

theorem Near.section {t : ℝ} {P : ℝ → A → B}
    (hf : ContDiff ℝ ∞ (fun p : ℝ × A => P p.1 p.2)) (a : A) :
    Near (𝓝 t) P (P t) a := by
  have hn : Near (𝓝 t) (fun i : ℝ => fun _ : A => i) (fun _ => t) a :=
    ⟨Eventually.of_forall fun _ => contDiffAt_const, contDiffAt_const,
      tendsto_fst, by simp⟩
  exact (Near.fixed (𝓝 t) hf (t,a)).comp (hn.prod (Near.fixed _ contDiff_id a))

end


variable {I : Type} {l : Filter I} {P Q : I → X → X}

theorem pairEventually (hr : 0 ≤ r)
    (hn : ∀ x ∈ ball r, Near l P id x)
    (he : ∀ x ∈ ball r, ∀ᶠ p in l ×ˢ 𝓝 x, dot (P p.1 p.2) (P p.1 p.2) = dot p.2 p.2) :
    ∀ᶠ i in l, ∃ G, Pair r (P i) G := by
  have hc := (ballGeom hr).1
  have hb : ∀ᶠ i in l, ∀ x ∈ ball r,
      (fderiv ℝ (P i) x).IsInvertible ∧ ‖fderiv ℝ (P i) x - ContinuousLinearMap.id ℝ X‖ ≤ 1/2 := by
    apply tube hc
    intro x hx
    have hd := (hn x hx).der
    rw [fderiv_id] at hd
    have hi : (ContinuousLinearMap.id ℝ X).IsInvertible := ⟨.refl ℝ X,rfl⟩
    filter_upwards [hd.eventually hi.eventually_nhds,
      hd.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))] with p hp hp'
    rw [dist_eq_norm] at hp'
    exact ⟨hp,hp'.le⟩
  have hs : ∀ᶠ i in l, ∀ x ∈ ball r, ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ (P i) y ∧ dot (P i y) (P i y) = dot y y := by
    apply tube hc
    intro x hx
    obtain ⟨s,hs,v,hv,hsv⟩ := mem_prod_iff.mp ((hn x hx).smooth.and (he x hx))
    filter_upwards [(eventually_mem_set.mpr hs).prod_mk (show ∀ᶠ y in 𝓝 x, y ∈ v from hv).eventually_nhds]
      with p hp
    exact hp.2.mono fun y hy => hsv (a := (p.1,y)) ⟨hp.1,hy⟩
  filter_upwards [hb,hs] with i hi hs' using
    pairOfNear hr (eventually_nhdsSet_iff_forall.mpr hs') hi

theorem nearInverse (hr : 0 ≤ r)
    (hn : ∀ x ∈ ball r, Near l P id x) (hp : ∀ᶠ i in l, Pair r (P i) (Q i))
    (hx : dot x x < r) : Near l Q id x := by
  have hv : ∀ᶠ p : I × X in l ×ˢ 𝓝 x, Pair r (P p.1) (Q p.1) ∧ p.2 ∈ ball r :=
    hp.prod_mk (ball_mem hx)
  have ht : Tendsto (fun p : I × X => Q p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hu : ∀ᶠ i in l, ∀ y ∈ ball r, dist (P i y) y < ε/2 := by
      apply tube (ballGeom hr).1
      intro y hy
      have h := (hn y hy).val.dist (tendsto_snd (f := l) (g := 𝓝 y))
      exact h.eventually (gt_mem_nhds (by simp [half_pos hε]))
    filter_upwards [hv, hu.prod_mk (show ∀ᶠ y in 𝓝 x, dist y x < ε/2 from
        Metric.ball_mem_nhds x (half_pos hε))] with p hp' he
    have h := he.1 _ (hp'.1.2.mem hp'.2)
    rw [hp'.1.2.left hp'.2,dist_comm] at h
    exact (dist_triangle _ p.2 _).trans_lt (by linarith [he.2])
  refine ⟨hv.mono fun _ h => h.1.2.smooth h.2, contDiffAt_id, ht, ?_⟩
  have hd := (hn x hx.le).der.comp (tendsto_fst.prodMk ht)
  rw [fderiv_id] at hd ⊢
  have hi : (ContinuousLinearMap.id ℝ X).IsInvertible := ⟨.refl ℝ X,rfl⟩
  have hi' := hi.contDiffAt_map_inverse (n := ∞) |>.continuousAt |>.tendsto
  rw [ContinuousLinearMap.inverse_id] at hi'
  apply (hi'.comp hd).congr'
  filter_upwards [hv,hd.eventually hi.eventually_nhds] with p hp' h'
  let z := Q p.1 p.2
  have hz : z ∈ ball r := hp'.1.2.mem hp'.2
  have he := (inverseAt (g := Q p.1) (hp'.1.1.smooth hz) h'
    ((hp'.1.1 z hz).mono fun _ h => h.2.2)).2
  rw [show P p.1 z = p.2 from hp'.1.2.left hp'.2] at he
  exact he.symm



theorem stable {f : X → ℝ} (hr : 0 ≤ r) (hf : Regular f (ball r))
    (hn : ∀ x ∈ ball r, Near l P (fun _ => 0) x) :
    ∃ U W : I → X → X, (∀ x, dot x x < r → Near l W id x) ∧
      ∀ᶠ i in l, Pair r (U i) (W i) ∧
        ∀ x ∈ ball r, (P i x = 0 → U i x = x) ∧
          (f (U i x) = 0 ↔ f x + dot x (P i x) = 0) := by
  have hc := (ballGeom hr).1
  obtain ⟨S,hS⟩ := correction hf hc
  let U (i : I) (x : X) := S (x,P i x)
  have hv (x) (hx : x ∈ ball r) : Near l U id x := by
    have hs := Near.const l (((hS x hx).2).mono fun _ h => h.1)
    exact (hs.comp (a := x) (f := fun y : X => (y,(0:X))) ((Near.fixed l contDiff_id x).prod (hn x hx))).congr
      ((hS x hx).1.mono fun _ h => h.symm)
  have he (x) (hx : x ∈ ball r) : ∀ᶠ p in l ×ˢ 𝓝 x,
      dot (U p.1 p.2) (U p.1 p.2) = dot p.2 p.2 ∧
      (f (U p.1 p.2) = 0 ↔ f p.2 + dot p.2 (P p.1 p.2) = 0) :=
    ((tendsto_snd.prodMk_nhds (hn x hx).val).eventually (hS x hx).2).mono fun _ h => h.2
  have hp := pairEventually hr hv (fun x hx => (he x hx).mono fun _ h => h.1)
  classical
  let W (i : I) := if h : ∃ G, Pair r (U i) G then h.choose else id
  have hw : ∀ᶠ i in l, Pair r (U i) (W i) := hp.mono fun i hi => by
    unfold W; rw [dite_eq_left hi]; exact hi.choose_spec
  refine ⟨U,W,fun _ => nearInverse hr hv hw,?_⟩
  have hg : ∀ᶠ i in l, ∀ x ∈ ball r, f (U i x) = 0 ↔ f x + dot x (P i x) = 0 :=
    tube hc (fun x hx => (he x hx).mono fun _ h => h.2)
  filter_upwards [hw,hg] with i hi hi'
  exact ⟨hi, fun x hx => ⟨fun h => by unfold U; rw [h]; exact (hS x hx).1.self_of_nhds,
    hi' x hx⟩⟩

end Submission.Obl.Clifford__radialParametrizations
