import Submission.Lib.KnotTrace
import Submission.Obl.Piccirillo__sliceOfTraceEmbedding

namespace Submission.Obl.Piccirillo__commonTraceAndLeeWitness

open Set Filter Function Topology LeanEval.KnotTheory Lib.KnotTrace
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped Topology ContDiff

noncomputable section

/-- Ambient local decoders which recover every preimage in the domain give an
embedding on that domain. Their derivatives also give local left inverses. -/
private theorem chart_of_decoders {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (ho : IsOpen U) {f : E → F}
    (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (decode : ∀ x ∈ U, ∃ g : F → E, ContDiffAt ℝ ∞ g (f x) ∧
      ∀ᶠ z in 𝓝 (f x), ∀ y ∈ U, f y = z → g z = y) :
    IsEmbedding (U.domRestrict f) ∧ ∀ x ∈ U, Injective (fderiv ℝ f x) := by
  have hj : InjOn f U := by
    intro x hx y hy h
    obtain ⟨g, _, hg⟩ := decode x hx
    exact (hg.self_of_nhds x hx rfl).symm.trans (hg.self_of_nhds y hy h.symm)
  have hsc : ContinuousOn f U := fun x hx => (hs x hx).continuousAt.continuousWithinAt
  have hic : ContinuousOn (invFunOn f U) (f '' U) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨g,hg,hl⟩ := decode x hx
    apply hg.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem _ (mem_image_of_mem f hx)
    filter_upwards [hl.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzm
    obtain ⟨y,hy,rfl⟩ := hzm
    exact (hj.leftInvOn_invFunOn hy).trans (hz y hy rfl).symm
  let f' : U → f '' U := fun x => ⟨f x, mem_image_of_mem f x.property⟩
  let g' : f '' U → U := fun y => ⟨invFunOn f U y, by
    obtain ⟨x,hx,hxy⟩ := y.property
    rw [← hxy, hj.leftInvOn_invFunOn hx]
    exact hx⟩
  have hi : LeftInverse g' f' := fun x => Subtype.ext (hj.leftInvOn_invFunOn x.property)
  refine ⟨IsEmbedding.subtypeVal.comp (hi.isEmbedding
    ((continuousOn_iff_continuous_domRestrict.mp hic).subtype_mk _) ((continuousOn_iff_continuous_domRestrict.mp hsc).subtype_mk _)), ?_⟩
  intro x hx
  obtain ⟨g,hg,hl⟩ := decode x hx
  apply (regularAt_of_leftInverse (g := g) (hs x hx) (hg.differentiableAt (by simp)) ?_).inj
  filter_upwards [(hs x hx).continuousAt.eventually hl, ho.mem_nhds hx] with y hy hyU
  exact hy y hyU rfl

private abbrev Core := Plane × Plane
private abbrev Nine := FourSpace × Core × ℝ
private abbrev Tube := Core → R3

private def collar : Set Core := {p ∈ twoHandle | 1 / 2 < radius p.1}

private theorem radius_cont : Continuous radius := by delta radius; fun_prop

private theorem core_open : IsOpen twoHandle :=
  (isOpen_lt (radius_cont.comp continuous_fst) continuous_const).inter
    (isOpen_lt (radius_cont.comp continuous_snd) continuous_const)

private theorem collar_open : IsOpen collar :=
  core_open.inter (isOpen_lt (continuous_const (y := (1/2 : ℝ))) (radius_cont.comp continuous_fst))

private theorem attachment_inverse {J : Knot} {tube : Tube} (zf : IsZeroFraming J tube) :
    IsOpen (attach tube '' collar) ∧ ∃ g : FourSpace → Core, LeftInvOn g (attach tube) collar ∧
      ∀ p ∈ collar, ContDiffAt ℝ ∞ g (attach tube p) := by
  let e : FourSpace ≃L[ℝ] Core := ContinuousLinearEquiv.ofFinrankEq (by
    norm_num [Core, FourSpace, R3, Plane, Module.finrank_prod, finrank_euclideanSpace_fin])
  let f := e ∘ attach tube
  let C : Set Core := {p | 1 / 2 < radius p.1 ∧ radius p.1 < 2 ∧ radius p.2 < 2}
  have sub : collar ⊆ C := fun p hp => ⟨hp.2, hp.1.1, hp.1.2.trans (by norm_num)⟩
  have hr (p : Core) (hp : p ∈ collar) : RegularAt f p := by
    have sm := (zf.1.mono sub).contDiffAt (collar_open.mem_nhds hp)
    exact RegularAt.comp ⟨e.contDiff.contDiffAt, by rw [e.fderiv]; exact e.injective⟩
      ⟨sm, zf.2.2.1 p (sub hp)⟩
  have hj : InjOn f collar := fun _ hx _ hy h => zf.2.1 (sub hx) (sub hy) (e.injective h)
  obtain ⟨hop,hinv⟩ := inverse_chart collar_open hj hr
  have heq : attach tube '' collar = e ⁻¹' (f '' collar) := by
    ext z
    exact ⟨fun ⟨p,hp,he⟩ => ⟨p,hp,congrArg e he⟩, fun ⟨p,hp,he⟩ => ⟨p,hp,e.injective he⟩⟩
  refine ⟨heq ▸ hop.preimage e.continuous, invFunOn f collar ∘ e, hj.leftInvOn_invFunOn, ?_⟩
  intro p hp
  have hs : ContDiffAt ℝ ∞ (invFunOn f collar) (e (attach tube p)) :=
    (hinv (f p) (mem_image_of_mem f hp)).smooth
  exact hs.comp (attach tube p) e.contDiff.contDiffAt

/-- The weight is zero on radius squared ≤ 1/2 and one on radius squared ≥ 1. -/
private def weight (p : Core) : ℝ :=
  Real.smoothTransition (2 * (p.1.1 ^ 2 + p.1.2 ^ 2) - 1)

private theorem weight_smooth : ContDiff ℝ ∞ weight :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem radius_sq (p : Plane) : radius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem weight_one {p : Core} (hr : 1 ≤ radius p.1) : weight p = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [← radius_sq]
  nlinarith

private theorem weight_zero {p : Core} (hr : radius p.1 < 2 / 3) : weight p = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [← radius_sq]
  nlinarith [Real.sqrt_nonneg (p.1.1 ^ 2 + p.1.2 ^ 2),
    sq_nonneg (radius p.1 - 2 / 3), mul_self_le_mul_self (show 0 ≤ radius p.1 from Real.sqrt_nonneg _)
      hr.le]

private def base (a : FourSpace) : Nine := (a, 0, 1)

private def handle (tube : Tube) (p : Core) : Nine :=
  (weight p • attach tube p, (1 - weight p) • p, weight p)

private theorem handle_smooth {J : Knot} {tube : Tube} (zf : IsZeroFraming J tube)
    (p : Core) (hp : p ∈ twoHandle) : ContDiffAt ℝ ∞ (handle tube) p := by
  have h : ContDiffAt ℝ ∞ (fun x : Core => weight x • attach tube x) p := by
    by_cases hr : 1 / 2 < radius p.1
    · have hc : ∀ q ∈ collar, 1 / 2 < radius q.1 ∧ radius q.1 < 2 ∧ radius q.2 < 2 :=
        fun q hq => ⟨hq.2, hq.1.1, hq.1.2.trans (by norm_num)⟩
      exact weight_smooth.contDiffAt.smul ((zf.1.mono hc).contDiffAt
        (collar_open.mem_nhds (show p ∈ collar from ⟨hp,hr⟩)))
    · apply (contDiffAt_const (c := (0 : FourSpace))).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt (radius_cont.comp continuous_fst) continuous_const).mem_nhds
        (show radius p.1 < 2 / 3 by linarith)] with q hq
      simp [weight_zero (p := q) hq]
  exact h.prodMk (((contDiffAt_const.sub weight_smooth.contDiffAt).smul contDiffAt_id).prodMk
    weight_smooth.contDiffAt)

private def coordinates : Nine ≃L[ℝ] TraceSpace := ContinuousLinearEquiv.ofFinrankEq (by
  norm_num [Nine, Core, FourSpace, Plane, TraceSpace, R3, Module.finrank_prod, finrank_euclideanSpace_fin])


private theorem collar_of_weight {p : Core} (hp : p ∈ twoHandle) (hw : weight p ≠ 0) :
    p ∈ collar :=
  ⟨hp, lt_of_not_ge fun h => hw (weight_zero (by linarith))⟩

private theorem lift_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (ho : IsOpen U) {f : E → Nine} (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (decode : ∀ x ∈ U, ∃ g : Nine → E, ContDiffAt ℝ ∞ g (f x) ∧
      ∀ᶠ z in 𝓝 (f x), ∀ y ∈ U, f y = z → g z = y) :
    IsChartOn U (coordinates ∘ f) := by
  obtain ⟨hem,hinj⟩ := chart_of_decoders ho hs decode
  refine ⟨fun x hx => (coordinates.contDiff.contDiffAt.comp x (hs x hx)).contDiffWithinAt,
    coordinates.toHomeomorph.isEmbedding.comp hem, fun x hx => ?_⟩
  rw [coordinates.comp_fderiv]
  exact coordinates.injective.comp (hinj x hx)

private theorem base_chart : IsChartOn zeroHandle (coordinates ∘ base) := by
  apply lift_chart (isOpen_lt continuous_snd continuous_const)
  · intro x hx
    unfold base
    fun_prop
  · intro x hx
    exact ⟨Prod.fst, contDiffAt_fst, Eventually.of_forall fun z y _ he => congrArg Prod.fst he.symm⟩

private theorem handle_chart {J : Knot} {tube : Tube} (zf : IsZeroFraming J tube) :
    IsChartOn twoHandle (coordinates ∘ handle tube) := by
  obtain ⟨_,g,hg,hgs⟩ := attachment_inverse zf
  apply lift_chart core_open (handle_smooth zf)
  intro p hp
  by_cases hw : weight p = 1
  · have h0 : weight p ≠ 0 := hw ▸ one_ne_zero
    let unscale := fun z : Nine => z.2.2⁻¹ • z.1
    have hU (y : Core) (h : weight y ≠ 0) : unscale (handle tube y) = attach tube y := by
      simp [unscale, handle, smul_smul, h]
    have smoothU : ContDiffAt ℝ ∞ unscale (handle tube p) := by
      have h : (handle tube p).2.2 ≠ 0 := h0
      unfold unscale
      fun_prop (disch := assumption)
    refine ⟨g ∘ unscale, ?_, ?_⟩
    · apply ContDiffAt.comp _ _ smoothU
      rw [hU p h0]
      exact hgs p (collar_of_weight hp h0)
    · have hn : ∀ᶠ z : Nine in 𝓝 (handle tube p), z.2.2 ≠ 0 :=
        (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const).mem_nhds h0
      filter_upwards [hn] with z hz
      rintro y hy rfl
      exact (congrArg g (hU y hz)).trans (hg (collar_of_weight hy hz))
  · let unscale := fun z : Nine => (1 - z.2.2)⁻¹ • z.2.1
    have h0 : 1 - (handle tube p).2.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
    refine ⟨unscale, ?_, ?_⟩
    · unfold unscale
      fun_prop (disch := assumption)
    · have hn : ∀ᶠ z : Nine in 𝓝 (handle tube p), 1 - z.2.2 ≠ 0 :=
        (isOpen_ne_fun (continuous_const.sub (continuous_snd.comp continuous_snd))
          continuous_const).mem_nhds h0
      filter_upwards [hn] with z hz
      rintro y hy rfl
      change 1 - weight y ≠ 0 at hz
      simp [unscale, handle, smul_smul, hz]

private theorem chart_match {tube : Tube} {a : FourSpace} (ha : a ∈ zeroHandle)
    {p : Core} (hp : p ∈ twoHandle) :
    base a = handle tube p ↔ p ∈ overlap ∧ a = attach tube p := by
  constructor
  · intro he
    have hw : weight p = 1 := (congrArg (fun z : Nine => z.2.2) he).symm
    have heq : a = attach tube p := by
      simpa only [base, handle, hw, one_smul] using congrArg Prod.fst he
    have hh : 1 - radius p.1 < 0 := (show attach tube p ∈ zeroHandle from heq ▸ ha)
    exact ⟨⟨hp,by linarith⟩,heq⟩
  · rintro ⟨hm,rfl⟩
    simp [base, handle, weight_one hm.2.le]

private theorem open_on_image {S W O : Set Nine} (hO : IsOpen O)
    (test : ∀ z ∈ S, z ∈ W ↔ z ∈ O) :
    IsOpen (Subtype.val ⁻¹' (coordinates '' W) : Set (coordinates '' S)) := by
  let f := fun z : coordinates '' S => coordinates.symm z.val
  have eqn : (Subtype.val ⁻¹' (coordinates '' W) : Set (coordinates '' S)) = f ⁻¹' O := by
    ext z
    obtain ⟨x,hx,he⟩ := z.property
    change z.val ∈ coordinates '' W ↔ coordinates.symm z.val ∈ O
    rw [← he, coordinates.symm_apply_apply, coordinates.injective.mem_set_image]
    exact test x hx
  rw [eqn]
  exact hO.preimage (coordinates.symm.continuous.comp continuous_subtype_val)

/-- A zero-framed tube gives the two open charts of its trace in dimension nine.
The last coordinate of the two-handle chart is the cutoff weight. Off the
attaching region one recovers the core coordinates from the other four extra
coordinates. Near the overlap one uses the attaching map's inverse. -/
theorem exists_trace_of_framing {J : Knot} {tube : Tube} (zf : IsZeroFraming J tube) :
    ∃ T : Set TraceSpace, IsZeroTrace J T := by
  let B := base '' zeroHandle
  let H := handle tube '' twoHandle
  let S := B ∪ H
  have hb : ∀ z ∈ S, z ∈ B ↔ z.1.2 < 0 := by
    intro z hz
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · intro hn
      rcases hz with hb | ⟨p,hp,rfl⟩
      · exact hb
      change weight p * (1 - radius p.1) < 0 at hn
      have hr : 1 < radius p.1 := lt_of_not_ge fun h =>
        hn.not_ge (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr h))
      have ha : attach tube p ∈ zeroHandle := show 1 - radius p.1 < 0 by linarith
      exact ⟨_,ha,(chart_match ha hp).mpr ⟨⟨hp,hr⟩,rfl⟩⟩
  have hh : ∀ z ∈ S, z ∈ H ↔ z.2.2 ≠ 1 ∨ z.1 ∈ attach tube '' collar := by
    intro z hz
    constructor
    · rintro ⟨p,hp,rfl⟩
      by_cases hw : weight p = 1
      · right
        change weight p • attach tube p ∈ _
        rw [hw,one_smul]
        exact mem_image_of_mem _ (collar_of_weight hp (hw ▸ one_ne_zero))
      · exact Or.inl hw
    · rcases hz with ⟨a,ha,rfl⟩ | hz
      · rintro (hne | ⟨p,hp,he⟩)
        · exact False.elim (hne rfl)
        · have heq : attach tube p = a := he
          have hn : 1 - radius p.1 < 0 := (show attach tube p ∈ zeroHandle from heq.symm ▸ ha)
          exact ⟨p,hp.1,((chart_match ha hp.1).mpr ⟨⟨hp.1,by linarith⟩,heq.symm⟩).symm⟩
      · exact fun _ => hz
  have hoB := open_on_image (S := S) (W := B)
    (isOpen_lt (continuous_snd.comp continuous_fst) continuous_const) hb
  have hoH := open_on_image (S := S) (W := H)
    ((isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const).union
      ((attachment_inverse zf).1.preimage continuous_fst)) hh
  refine ⟨coordinates '' S, tube, coordinates ∘ base, coordinates ∘ handle tube,
    zf, base_chart, handle_chart zf, ?_, ?_, ?_, ?_⟩
  · simp only [S, B, H, image_union, image_comp]
  · simpa only [image_comp] using hoB
  · simpa only [image_comp] using hoH
  · intro a ha p hp
    simpa only [comp_apply, coordinates.injective.eq_iff] using
      (chart_match (tube := tube) ha hp)

end
end Submission.Obl.Piccirillo__commonTraceAndLeeWitness
