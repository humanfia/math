import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Coordinates

namespace Submission.Obl.Piccirillo__sliceOfTraceEmbedding

open Set Filter Function Metric
open scoped Topology ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem perturbation {v : E → E} {k : ℝ≥0} (hk : k < 1)
    (hl : LipschitzWith k v) (hs : ContDiff ℝ ∞ v) :
    Bijective (fun x => x + v x) ∧ ∀ x, RegularAt (fun x => x + v x) x := by
  have contract (y : E) : ContractingWith k (fun x => y - v x) := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    simpa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using hl.dist_le_mul p q
  constructor
  · constructor
    · intro x z hxz
      let y := x + v x
      have hx : IsFixedPt (fun p => y - v p) x := by simp [IsFixedPt, y]
      have hz : IsFixedPt (fun p => y - v p) z := by simp [IsFixedPt, y, hxz]
      exact ((contract y).fixedPoint_unique hx).trans ((contract y).fixedPoint_unique hz).symm
    · intro y
      obtain ⟨x, hx, -⟩ := (contract y).exists_fixedPoint 0 (by simp)
      exact ⟨x, (sub_eq_iff_eq_add.mp hx).symm⟩
  · intro x
    refine ⟨contDiffAt_id.add hs.contDiffAt, ?_⟩
    have hd := (hasFDerivAt_id x (𝕜 := ℝ)).add (hs.differentiable (by simp) x).hasFDerivAt
    rw [show fderiv ℝ (fun x => x + v x) x = _ from hd.fderiv]
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    change u + fderiv ℝ v x u = 0 at hu
    by_contra h
    have hb := (fderiv ℝ v x).le_opNorm u
    have hn := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hl
    have huv : fderiv ℝ v x u = -u := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hu
    rw [huv, norm_neg] at hb
    have := mul_le_mul_of_nonneg_right hn (norm_nonneg u)
    have hk' : (k : ℝ) < 1 := by exact_mod_cast hk
    nlinarith [mul_pos (sub_pos.mpr hk') (norm_pos_iff.mpr h)]

/-- A diffeomorphism equal to a small homothety on a compact convex set, with
all motion supported in the given open neighborhood. Iteration allows its
ratio to be arbitrarily small. -/
theorem compact_dilation {U K : Set E} (ho : IsOpen U) (hK : IsCompact K)
    (hcv : Convex ℝ K) (hKU : K ⊆ U) {c : E} (hc : c ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℝ) (f : E → E) (L : Set E), 0 < t ∧ t < ε ∧ Bijective f ∧
      (∀ x, RegularAt f x) ∧ EqOn f (dilate c t) K ∧ IsCompact L ∧ L ⊆ U ∧ EqOn f id Lᶜ := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK ho hKU
  obtain ⟨β, hβ, -, hsup, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hK.isClosed hKL
  let w (x : E) := β x • (c - x)
  have hw : ContDiff ℝ ∞ w := hβ.smul (contDiff_const.sub contDiff_id)
  have hsupp : HasCompactSupport β := by
    apply hL.of_isClosed_subset isClosed_closure
    exact closure_minimal (hsup ▸ interior_subset) hL.isClosed
  obtain ⟨k,hk⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (f := w)
    (hsupp.smul_right (f' := fun x => c - x)) hw (by simp)
  let δ : ℝ≥0 := (k + 2)⁻¹
  have hδ : 0 < (δ : ℝ) := by dsimp [δ]; positivity
  have hδk : (δ*k) < 1 := by
    dsimp [δ]
    rw [inv_mul_lt_iff₀ (by positivity : 0 < k + 2)]
    simp
  have hδ₁ : (δ : ℝ) < 1 := by
    simp only [δ, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_ofNat]
    rw [inv_lt_one₀ (by positivity)]
    linarith [k.coe_nonneg]
  let f (x : E) := x + (δ : ℝ) • w x
  have hv : LipschitzWith (δ*k) (fun x => (δ : ℝ) • w x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hδ.le,
      NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hk.dist_le_mul x y) hδ.le
  obtain ⟨hbij, hreg⟩ := perturbation hδk hv (hw.const_smul (δ : ℝ))
  let r := 1 - (δ : ℝ)
  have hr : 0 < r := sub_pos.mpr hδ₁
  have hr₁ : r < 1 := sub_lt_self _ hδ
  have hfix {x : E} (hx : x ∉ L) : f x = x := by
    have hn : x ∉ support β := by rw [hsup]; exact fun h => hx (interior_subset h)
    simp [f,w,notMem_support.mp hn]
  have hscale {x : E} (hx : x ∈ K) : f x = dilate c r x := by
    simp only [f,w,(hone _).mp hx,one_smul,dilate,r,sub_smul,one_smul,smul_sub]
    abel
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hr₁
  refine ⟨r^n, f^[n], L, pow_pos hr _, hn, hbij.iterate n, ?_, ?_, hL,hLU, ?_⟩
  · clear hn
    intro x
    induction n generalizing x with
    | zero => exact regularAt_id x
    | succ n ih => exact (ih (f x)).comp (hreg x)
  · intro x hx
    clear hn
    induction n with
    | zero => simp [dilate]
    | succ n ih =>
      rw [iterate_succ_apply', ih, hscale (x := dilate c (r^n) x) (hcv.add_smul_sub_mem hc hx
        ⟨(pow_pos hr n).le, pow_le_one₀ hr.le hr₁.le⟩), dilate_mul, pow_succ']
  · exact fun x hx => (show IsFixedPt f x from hfix hx).iterate n

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
private theorem mapsTo_of_fixed_outside {s : Set E} {f : E → E} (hi : Injective f)
    (hf : EqOn f id sᶜ) : MapsTo f s s := by
  intro x hx
  by_contra h
  exact h (by rw [hi (hf h)]; exact hx)

omit [FiniteDimensional ℝ E] in
private theorem small_dilate_into {P V : Set E} (hP : IsCompact P) {c : E} (hV : V ∈ 𝓝 c) :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, MapsTo (dilate c t) P V := by
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ P, dilate c t x ∈ V := by
    apply hP.eventually_forall_of_forall_eventually
    intro x _
    have h : Continuous (fun z : ℝ × E => dilate c z.1 z.2) := by unfold dilate; fun_prop
    apply h.continuousAt.preimage_mem_nhds (x := (0,x))
    simpa [dilate] using hV
  obtain ⟨ε,hε,ht⟩ := Metric.mem_nhds_iff.mp ev
  exact ⟨ε,hε, fun t ht' => ht (by simpa [Real.dist_eq, abs_of_pos ht'.1] using ht'.2)⟩

/-- Transport a compactly supported change of coordinates through an open chart. -/
private theorem chart_transport {U L : Set E} (hU : IsOpen U) {b : E → E}
    (bi : InjOn b U) (br : ∀ x ∈ U, RegularAt b x)
    {f : E → E} (fi : Injective f) (fr : ∀ x, RegularAt f x)
    (hL : IsCompact L) (hLU : L ⊆ U) (hf : EqOn f id Lᶜ) :
    ∃ A : E → E, Injective A ∧ (∀ y, RegularAt A y) ∧ ∀ x ∈ U, A (b x) = b (f x) := by
  classical
  let V := b '' U
  let g := invFunOn b U
  obtain ⟨hV, gr⟩ := inverse_chart hU bi br
  have gmem {y} (hy : y ∈ V) : g y ∈ U := invFunOn_mem hy
  have bg {y} (hy : y ∈ V) : b (g y) = y := invFunOn_eq hy
  have fm : MapsTo f U U := mapsTo_of_fixed_outside fi (hf.mono (compl_subset_compl.mpr hLU))
  let A (y : E) := if y ∈ V then b (f (g y)) else y
  have hb {x} (hx : x ∈ U) : A (b x) = b (f x) := by
    dsimp only [A]
    rw [ite_eq_left (mem_image_of_mem b hx : b x ∈ V), show g (b x) = x from bi.leftInvOn_invFunOn hx]
  have hAV : MapsTo A V V := by
    rintro _ ⟨x,hx,rfl⟩
    exact hb hx ▸ mem_image_of_mem b (fm hx)
  have hAi : InjOn A V := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ eq
    rw [hb hx,hb hz] at eq
    exact congrArg b (fi (bi (fm hx) (fm hz) eq))
  have hfix {y} (hy : y ∉ b '' L) : A y = y := by
    by_cases hyV : y ∈ V
    · have hout : g y ∉ L := fun h => hy ⟨g y,h,bg hyV⟩
      simpa only [A,ite_eq_left hyV,hf hout,id_eq] using bg hyV
    · simp [A, hyV]
  have hL' := hL.image_of_continuousOn (f := b)
    (fun x hx => (br x (hLU hx)).smooth.continuousAt.continuousWithinAt)
  refine ⟨A, ?_, ?_, fun _ hx => hb hx⟩
  · intro x y eq
    by_cases hx : x ∈ V <;> by_cases hy : y ∈ V
    · exact hAi hx hy eq
    · exact False.elim (hy (show y ∈ V by have := hAV hx; rwa [eq, show A y = y by simp [A,hy]] at this))
    · exact False.elim (hx (show x ∈ V by have := hAV hy; rwa [← eq, show A x = x by simp [A,hx]] at this))
    · simpa [A,hx,hy] using eq
  · intro y
    by_cases hy : y ∈ V
    · have hfg : RegularAt (f ∘ g) y := RegularAt.comp (f := g) (fr (g y)) (gr _ hy)
      apply RegularAt.congr (f := b ∘ f ∘ g) (RegularAt.comp (f := f ∘ g) (br _ (fm (gmem hy))) hfg)
      filter_upwards [hV.mem_nhds hy] with z hz
      exact ite_eq_left hz
    · apply (regularAt_id y).congr
      filter_upwards [hL'.isClosed.isOpen_compl.mem_nhds
        (show y ∉ b '' L from fun h => hy (image_mono hLU h))] with z hz
      exact hfix hz

/-- On any preassigned compact set we can fit ambient space inside an open
chart while fixing a closed ball in the chart. -/
private theorem compress_into {V : Set E} (hV : IsOpen V) (c : E) {r : ℝ} (hr : 0 < r)
    (hball : closedBall c r ⊆ V) {P : Set E} (hP : IsCompact P) :
    ∃ W : E → E, Injective W ∧ (∀ y, RegularAt W y) ∧ MapsTo W P V ∧ EqOn W id (closedBall c r) := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  obtain ⟨ε,hε,he⟩ := small_dilate_into hP (hV.mem_nhds (hball hc))
  obtain ⟨t,f,L,ht,htε,fb,fr,feq,-,hLU,hf⟩ := compact_dilation hV (isCompact_closedBall c r)
    (convex_closedBall c r) hball hc hε
  let g := invFunOn f univ
  have hrange : f '' univ = univ := by simp [fb.surjective.range_eq]
  have gr := (inverse_chart isOpen_univ fb.injective.injOn (fun x _ => fr x)).2
  rw [hrange] at gr
  have gf (x : E) : g (f x) = x := fb.injective.injOn.leftInvOn_invFunOn (mem_univ x)
  have fg (y : E) : f (g y) = y := invFunOn_eq (show y ∈ f '' univ by rw [hrange]; trivial)
  have gi : Injective g := (show LeftInverse f g from fg).injective
  have gm : MapsTo g V V := by
    apply mapsTo_of_fixed_outside gi
    intro y hy
    have hyf : f y = y := hf (mt (fun h => hLU h) hy)
    simpa only [hyf, id_eq] using gf y
  exact ⟨g ∘ dilate c t, gi.comp (injective_dilate c ht.ne'),
    fun y => (gr _ trivial).comp (regularAt_dilate c ht.ne' y), gm.comp (he t ⟨ht,htε⟩),
    fun y hy => by simp only [comp_apply, ← feq hy, gf, id_eq]⟩

/-- Straighten an open four-dimensional chart on a compact convex part of
its domain. Regularity and injectivity are needed only on a prescribed
compact set in the ambient space. -/
theorem straighten_chart {U K P : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hcv : Convex ℝ K) (hKU : K ⊆ U) {c : E} (hc : c ∈ K) (hP : IsCompact P)
    {b : E → E} (bi : InjOn b U) (br : ∀ x ∈ U, RegularAt b x) :
    ∃ (F : E → E) (O : Set E), IsOpen O ∧ P ⊆ O ∧ InjOn F O ∧
      (∀ y ∈ O, RegularAt F y) ∧ LeftInvOn F b K := by
  let V := b '' U
  obtain ⟨hV, gr⟩ := inverse_chart hU bi br
  have hbc : b c ∈ V := mem_image_of_mem b (hKU hc)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hbc)
  let r' := r/2
  have hr' : 0 < r' := half_pos hr
  have hball : closedBall (b c) r' ⊆ V := (closedBall_subset_ball (half_lt_self hr)).trans hrV
  have hnear : b ⁻¹' ball (b c) r' ∈ 𝓝 c :=
    (br c (hKU hc)).smooth.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr')
  obtain ⟨ε,hε,he⟩ := small_dilate_into hK hnear
  obtain ⟨t,f,L,ht,hte,fb,fr,feq,hL,hLU,hf⟩ := compact_dilation hU hK hcv hKU hc hε
  obtain ⟨A,Ai,Ar,Ab⟩ := chart_transport hU bi br fb.injective fr hL hLU hf
  have hAc : Continuous A := continuous_iff_continuousAt.mpr (fun y => (Ar y).smooth.continuousAt)
  obtain ⟨W,Wi,Wr,Wm,Weq⟩ := compress_into hV (b c) hr' hball (hP.image hAc)
  let g := invFunOn b U
  let F := dilate c t⁻¹ ∘ g ∘ W ∘ A
  have hm : MapsTo (W ∘ A) P V := fun y hy => Wm (mem_image_of_mem _ hy)
  let O := (W ∘ A) ⁻¹' V
  have hWc : Continuous W := continuous_iff_continuousAt.mpr (fun y => (Wr y).smooth.continuousAt)
  refine ⟨F, O, hV.preimage (hWc.comp hAc), hm, (injective_dilate c (inv_ne_zero ht.ne')).injOn.comp
    ((invFunOn_injOn_image b U).comp (Wi.comp Ai).injOn (mapsTo_preimage (W ∘ A) V)) (mapsTo_univ _ _), ?_, ?_⟩
  · intro y hy
    exact (regularAt_dilate c (inv_ne_zero ht.ne') _).comp
      ((gr _ hy).comp ((Wr _).comp (Ar y)))
  · intro x hx
    have htx : dilate c t x ∈ U := by
      have hfU := mapsTo_of_fixed_outside fb.injective (hf.mono (compl_subset_compl.mpr hLU))
      exact feq hx ▸ hfU (hKU hx)
    have hbball : b (dilate c t x) ∈ closedBall (b c) r' :=
      ball_subset_closedBall (he t ⟨ht,hte⟩ hx)
    change dilate c t⁻¹ (g (W (A (b x)))) = x
    rw [Ab _ (hKU hx),feq hx,Weq hbball,id_eq,show g (b (dilate c t x)) = _ from
      bi.leftInvOn_invFunOn htx,dilate_mul,inv_mul_cancel₀ ht.ne']
    simp [dilate]

end Submission.Obl.Piccirillo__sliceOfTraceEmbedding
