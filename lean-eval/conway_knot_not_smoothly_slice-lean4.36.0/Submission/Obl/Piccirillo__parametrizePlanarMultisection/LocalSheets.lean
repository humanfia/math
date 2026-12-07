import Submission.Lib.BandWordCover

namespace Submission.Obl.Piccirillo__parametrizePlanarMultisection

open Submission.Lib.BandWordCover Submission.Lib.BraidedSurface Submission.Lib.RibbonSurface
open Set Function Filter Metric
open scoped Topology ContDiff

/-- Derivatives of two smooth extensions agreeing on a regular closed region
agree up to its boundary, by continuity from the open interior. -/
theorem fderiv_eq_at_closure_interior {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E} {x : E} {f g : E → F}
    (hx : x ∈ closure (interior D)) (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (he : f =ᶠ[𝓝[D] x] g) : fderiv ℝ f x = fderiv ℝ g x := by
  apply tendsto_nhds_unique_of_frequently_eq (hf.continuousAt_fderiv one_ne_zero)
    (hg.continuousAt_fderiv one_ne_zero)
  obtain ⟨U, ho, hu, heq⟩ := mem_nhdsWithin.mp he
  apply ((mem_closure_iff_frequently.mp hx).and_eventually (ho.mem_nhds hu)).mono
  intro y hy
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(ho.inter isOpen_interior).mem_nhds ⟨hy.2,hy.1⟩] with w hw
  exact heq ⟨hw.1,interior_subset hw.2⟩

variable {D : Set Plane} {p q : Plane → ℂ} {S : Set (ℂ × ℂ)} {n : ℕ} {x : Plane}

/-- A continuous parametrization in a regular fiber chart follows just one
of its graphs near each given parameter value, including on the boundary. -/
theorem follows_graph_on {X : Type*} [TopologicalSpace X] {D : Set X} {p q : X → ℂ} {x : X}
    (hg : GraphsAt n S (p x)) (pc : ContinuousWithinAt p D x) (qc : ContinuousWithinAt q D x)
    (hx : x ∈ D) (hd : ∀ y ∈ D, ‖p y‖ ≤ 1 ∧ (p y, q y) ∈ S) :
    ∃ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ p x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      q =ᶠ[𝓝[D] x] f ∘ p := by
  classical
  obtain ⟨U, f, ho, hu, hs, hf⟩ := hg
  obtain ⟨hi, hF⟩ := hf (p x) hu (hd x hx).1
  have mem : q x ∈ fiber S (p x) := (hd x hx).2
  rw [hF] at mem
  obtain ⟨j, hj⟩ := mem
  have sep : ∀ᶠ y in 𝓝[D] x, ∀ i : Fin n, i ≠ j → f i (p y) ≠ q y := by
    apply eventually_all.mpr
    intro i
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · have ne : f i (p x) ≠ q x := fun eq => h (hi (eq.trans hj.symm))
      have c : Tendsto (f i ∘ p) (𝓝[D] x) (𝓝 (f i (p x))) :=
        ((hs i).continuousOn.continuousAt (ho.mem_nhds hu)).tendsto.comp pc
      have avoid : ∀ᶠ y in 𝓝[D] x, f i (p y) ≠ q y :=
        (c.prodMk_nhds qc) (isClosed_diagonal.isOpen_compl.mem_nhds ne)
      exact avoid.mono (fun _ hen _ => hen)
  refine ⟨U, f j, ho, hu, hs j, ?_⟩
  filter_upwards [pc (ho.mem_nhds hu), sep, self_mem_nhdsWithin] with y hy hsep hD
  have hm : q y ∈ fiber S (p y) := (hd y hD).2
  rw [(hf (p y) hy (hd y hD).1).2] at hm
  obtain ⟨i, eq⟩ := hm
  obtain rfl : i = j := by_contra fun hij => hsep i hij eq
  exact eq.symm

theorem follows_graph (hg : GraphsAt n S (p x)) (pc : ContinuousAt p x) (qc : ContinuousAt q x)
    (hx : x ∈ D) (hd : ∀ y ∈ D, ‖p y‖ ≤ 1 ∧ (p y, q y) ∈ S) :
    ∃ f : ℂ → ℂ, ContDiffAt ℝ ∞ f (p x) ∧ q =ᶠ[𝓝[D] x] f ∘ p := by
  obtain ⟨U,f,ho,hu,hs,he⟩ := follows_graph_on hg pc.continuousWithinAt qc.continuousWithinAt hx hd
  exact ⟨f,hs.contDiffAt (ho.mem_nhds hu),he⟩

/-- An immersed graph chart forces the base differential to be bijective. -/
theorem graph_base_regular (hx : x ∈ closure (interior D)) (sp : ContDiffAt ℝ ∞ p x)
    (sq : ContDiffAt ℝ ∞ q x) (hi : Injective (fderiv ℝ (fun y => (p y, q y)) x))
    {f : ℂ → ℂ} (sf : ContDiffAt ℝ ∞ f (p x)) (he : q =ᶠ[𝓝[D] x] f ∘ p) :
    Bijective (fderiv ℝ p x) := by
  have dp := (sp.differentiableAt (by simp)).hasFDerivAt
  have dq := (sq.differentiableAt (by simp)).hasFDerivAt
  have eq := fderiv_eq_at_closure_interior hx (sq.of_le (by decide))
    ((sf.comp x sp).of_le (by decide)) he
  rw [fderiv_comp x (sf.differentiableAt (by simp)) dp.differentiableAt] at eq
  rw [(dp.prodMk dq).fderiv, eq] at hi
  have hp : Injective (fderiv ℝ p x) := fun u v huv => hi
    (Prod.ext huv (congrArg (fderiv ℝ f (p x)) huv))
  exact ⟨hp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ p x).toLinearMap) (by simp [Module.finrank_prod, Complex.finrank_real_complex])).mp hp⟩

/-- Shrink a square fiber chart along any parametrization into it. At a
constant sheet the fiber coordinate is locally constant. At the unique center
the signed square identity holds throughout the parameter neighborhood. -/
theorem follows_square {X : Type*} [TopologicalSpace X] {D : Set X} {p q : X → ℂ} {x : X}
    {a c : ℂ} {other : Finset ℂ} {ε : ℝ} {neg : Bool}
    (hε : 0 < ε) (sep : c ∉ other)
    (charts : ∀ z ∈ ball a ε, fiber S z = (other : Set ℂ) ∪
      {w | (w-c)^2 = if neg then star (z-a) else z-a})
    (hp : p x = a) (pc : ContinuousAt p x) (qc : ContinuousAt q x)
    (hd : ∀ y ∈ D, (p y,q y) ∈ S) :
    (q x ≠ c → q =ᶠ[𝓝[D] x] fun _ => q x) ∧
    (q x = c → ∀ᶠ y in 𝓝[D] x, (q y - c)^2 = if neg then star (p y-a) else p y-a) := by
  have disk : ∀ᶠ y in 𝓝 x, p y ∈ ball a ε := pc (hp ▸ ball_mem_nhds a hε)
  have either : ∀ᶠ y in 𝓝[D] x, q y ∈ other ∨
      (q y-c)^2 = if neg then star (p y-a) else p y-a := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [disk] with y hy hD
    have hm : q y ∈ fiber S (p y) := hd y hD
    rwa [charts _ hy] at hm
  constructor
  · intro hne
    have cts : ContinuousAt (fun y => if neg then star (p y-a) else p y-a) x := by
      cases neg
      · exact pc.sub continuousAt_const
      · exact (pc.sub continuousAt_const).star
    have sepEq : (q x - c)^2 ≠ (if neg then star (p x-a) else p x-a) := by
      simp [hp, sub_ne_zero.mpr hne]
    have ev := (((qc.sub (continuousAt_const (y := c))).pow 2).ne_iff_eventually_ne cts).mp sepEq
    have away : q x ∉ (other.erase (q x) : Set ℂ) := by simp
    have avoid : ∀ᶠ y in 𝓝 x, q y ∉ other.erase (q x) := qc ((other.erase (q x)).finite_toSet.isClosed.isOpen_compl.mem_nhds away)
    filter_upwards [either, ev.filter_mono nhdsWithin_le_nhds, avoid.filter_mono nhdsWithin_le_nhds]
      with y hy hne' herase
    exact by_contra fun hn => herase (Finset.mem_erase.mpr ⟨hn, hy.resolve_right hne'⟩)
  · intro hq
    have away : q x ∈ (other : Set ℂ)ᶜ := hq ▸ sep
    have avoid : ∀ᶠ y in 𝓝 x, q y ∉ other := qc (other.finite_toSet.isClosed.isOpen_compl.mem_nhds away)
    filter_upwards [either, avoid.filter_mono nhdsWithin_le_nhds] with y hy hy' using hy.resolve_left hy'

/-- The fiber displacement is a source coordinate at a square center.
Its differential is bijective by immersion since the base differential vanishes. -/
theorem square_center_simple {c : ℂ} {neg : Bool} (sp : ContDiffAt ℝ ∞ p x)
    (sq : ContDiffAt ℝ ∞ q x) (hi : Injective (fderiv ℝ (fun y => (p y, q y)) x))
    (hc : q x = c)
    (he : ∀ᶠ y in 𝓝 x, (q y-c)^2 = if neg then star (p y-p x) else p y-p x) :
    fderiv ℝ p x = 0 ∧ SimpleAt p x := by
  let u := fun y => q y-c
  have du := ((sq.differentiableAt (by simp)).hasFDerivAt).sub_const c
  have dp := (sp.differentiableAt (by simp)).hasFDerivAt
  have v0 : u x = 0 := sub_eq_zero.mpr hc
  have dsq : HasFDerivAt (fun y => (u y)^2) (0 : Plane →L[ℝ] ℂ) x := by
    apply (du.pow 2).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    simp [hc]
  let e : ℂ ≃L[ℝ] ℂ := if neg then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ
  let v := fun z => e (z-p x)
  have dv := e.hasFDerivAt.comp (p x) ((hasFDerivAt_id (p x)).sub_const (p x))
  have germ : v ∘ p =ᶠ[𝓝 x] fun y => (u y)^2 := by
    filter_upwards [he] with y hy
    cases neg <;> exact hy.symm
  have dz : fderiv ℝ p x = 0 := by
    have d := (e.hasFDerivAt.comp x (dp.sub_const (p x))).congr_of_eventuallyEq germ.symm
    have eq := d.unique dsq
    apply ContinuousLinearMap.ext
    intro z
    apply e.injective
    simpa using DFunLike.congr_fun eq z
  rw [(dp.prodMk (sq.differentiableAt (by simp)).hasFDerivAt).fderiv, dz] at hi
  have hq : Injective (fderiv ℝ q x) := fun y z eq => hi (Prod.ext rfl eq)
  have hqb : Bijective (fderiv ℝ q x) := ⟨hq,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ q x).toLinearMap) (by simp [Module.finrank_prod, Complex.finrank_real_complex])).mp hq⟩
  refine ⟨dz, u, v, (sq.sub contDiffAt_const).of_le (by decide), du.fderiv ▸ hqb,
    (e.contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)), ?_, v0, ?_, germ⟩
  · change Bijective (fderiv ℝ (⇑e ∘ (fun z => id z - p x)) (p x))
    rw [dv.fderiv]
    exact e.bijective
  · simp [v]

end Submission.Obl.Piccirillo__parametrizePlanarMultisection
