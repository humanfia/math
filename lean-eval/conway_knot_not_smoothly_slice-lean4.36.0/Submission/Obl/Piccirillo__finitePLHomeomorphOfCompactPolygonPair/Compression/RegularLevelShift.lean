-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/RegularLevelShift.lean.
import Submission.Lib.MarkedSuperlevels.Extension
import ChallengeDeps

/-! A smooth displacement shifting a regular scalar coordinate by a
prescribed small amount, uniformly along a compact set of regular points. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Filter Topology InnerProductSpace LeanEval.KnotTheory
open scoped ContDiff Topology

private theorem inverse_near_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {f : E → E} (smooth : ContDiff ℝ ∞ f)
    {S : Set E} (compact : IsCompact S) (inj : InjOn f S)
    (reg : ∀ x ∈ S, Injective (fderiv ℝ f x)) :
    ∃ (g : E → E) (V W : Set E), ContDiff ℝ ∞ g ∧ IsOpen V ∧ IsOpen W ∧
      S ⊆ V ∧ f '' S ⊆ W ∧ LeftInvOn g f V ∧ RightInvOn g f W := by
  let R := {x | Injective (fderiv ℝ f x)}
  have op : IsOpen R := ContinuousLinearMap.isOpen_injective.preimage (smooth.continuous_fderiv (by simp))
  have localHomeo : IsLocalHomeomorphOn f R := by
    intro x hx
    let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
      (LinearMap.ker_eq_bot.mpr hx) (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hx))
    have deriv : HasFDerivAt f (A : E →L[ℝ] E) x := (smooth.differentiable (by simp) x).hasFDerivAt
    exact ⟨smooth.contDiffAt.toOpenPartialHomeomorph f deriv (by simp),
      smooth.contDiffAt.mem_toOpenPartialHomeomorph_source deriv (by simp), rfl⟩
  obtain ⟨U,opened,inc,one⟩ := inj.exists_isOpen_superset compact (fun _ _ => smooth.continuous.continuousAt)
    (fun x hx => by
      obtain ⟨c,hc,eq⟩ := localHomeo x (reg x hx)
      exact ⟨c.source,c.open_source.mem_nhds hc,eq ▸ c.injOn⟩)
  obtain ⟨D,hD,inner,outer⟩ := exists_compact_between compact (opened.inter op)
    (fun x hx => ⟨inc hx,reg x hx⟩)
  obtain ⟨g,sg,gi⟩ := Submission.Lib.MarkedSuperlevels.compact_left_inverse smooth hD
    (one.mono (outer.trans inter_subset_left)) (fun x hx => (outer hx).2)
  refine ⟨g,interior D,interior (f '' D),sg,isOpen_interior,isOpen_interior,inner,?_,
    gi.mono interior_subset,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    rw [← localHomeo.map_nhds_eq (reg x hx)]
    change f ⁻¹' (f '' D) ∈ 𝓝 x
    exact mem_of_superset (mem_interior_iff_mem_nhds.mp (inner hx)) (fun y hy => mem_image_of_mem f hy)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := interior_subset hy
    exact congrArg f (gi hx)

/-- The shift is smooth on all of space and vanishes at time zero. Near
the compact regular set it adds the time parameter to the given function. -/
theorem smooth_regular_level_shift (ρ : R3 → ℝ) (smooth : ContDiff ℝ ∞ ρ)
    {S : Set R3} (compact : IsCompact S) (reg : ∀ x ∈ S, fderiv ℝ ρ x ≠ 0) :
    ∃ (shift : R3 × ℝ → R3) (U : Set (R3 × ℝ)), ContDiff ℝ ∞ shift ∧
      (∀ x, shift (x,0) = 0) ∧ IsOpen U ∧ S ×ˢ {0} ⊆ U ∧
      ∀ p ∈ U, ρ (p.1 + shift p) = ρ p.1 + p.2 := by
  let v (x : R3) := (toDual ℝ R3).symm (fderiv ℝ ρ x)
  have sv : ContDiff ℝ ∞ v := (toDual ℝ R3).symm.toContinuousLinearEquiv.contDiff.comp
    (smooth.fderiv_right (by simp))
  have nonzero {x : R3} (hx : x ∈ S) : fderiv ℝ ρ x (v x) ≠ 0 := by
    have eq : toDual ℝ R3 (v x) = fderiv ℝ ρ x := (toDual ℝ R3).apply_symm_apply _
    have ne : v x ≠ 0 := fun h => reg x hx (by rw [← eq,h,map_zero])
    rw [← eq, toDual_apply_apply]
    exact inner_self_ne_zero.mpr ne
  let move (p : R3 × ℝ) := p.1 + p.2 • v p.1
  let height (p : R3 × ℝ) := ρ (move p) - ρ p.1
  let F (p : R3 × ℝ) := (p.1,height p)
  have sm : ContDiff ℝ ∞ move := contDiff_fst.add (contDiff_snd.smul (sv.comp contDiff_fst))
  have sh : ContDiff ℝ ∞ height := (smooth.comp sm).sub (smooth.comp contDiff_fst)
  have sf : ContDiff ℝ ∞ F := contDiff_fst.prodMk sh
  have fix (x : R3) : F (x,0) = (x,0) := by simp [F,height,move]
  have axis (p : R3 × ℝ) (hp : p ∈ S ×ˢ ({0} : Set ℝ)) : F p = p := by
    obtain ⟨x,s⟩ := p
    obtain rfl : s = 0 := hp.2
    exact fix x
  have regular (p : R3 × ℝ) (hp : p ∈ S ×ˢ ({0} : Set ℝ)) : Injective (fderiv ℝ F p) := by
    obtain ⟨x,s⟩ := p
    obtain rfl : s = 0 := hp.2
    have dm (w : R3 × ℝ) : fderiv ℝ move (x,0) w = w.1 + w.2 • v x := by
      have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,(0:ℝ)))).add
        (hasFDerivAt_snd.smul ((sv.comp contDiff_fst).differentiable (by simp) (x,(0:ℝ))).hasFDerivAt)
      rw [show fderiv ℝ move (x,0) = _ from d.fderiv]
      simp
    have dh (w : R3 × ℝ) : fderiv ℝ height (x,0) w = w.2 * fderiv ℝ ρ x (v x) := by
      have d := (((smooth.differentiable (by simp) _).hasFDerivAt).comp (x,(0:ℝ))
        (sm.differentiable (by simp) _).hasFDerivAt).sub
          (((smooth.differentiable (by simp) x).hasFDerivAt).comp _ hasFDerivAt_fst)
      rw [show fderiv ℝ height (x,0) = _ from d.fderiv]
      simp [dm,move]
    have dF := (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,(0:ℝ)))).prodMk
      (sh.differentiable (by simp) _).hasFDerivAt
    intro u w eq
    rw [show fderiv ℝ F (x,0) = _ from dF.fderiv] at eq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
    change fderiv ℝ height (x,0) u = fderiv ℝ height (x,0) w at e₂
    rw [dh,dh] at e₂
    exact Prod.ext e₁ (mul_right_cancel₀ (nonzero hp.1) e₂)
  obtain ⟨L,V,W,sl,opV,opW,incV,incW,left,right⟩ := inverse_near_compact sf
    (compact.prod (isCompact_singleton (x := (0:ℝ))))
    (fun x hx y hy eq => (axis x hx).symm.trans (eq.trans (axis y hy))) regular
  let shift (p : R3 × ℝ) := ((L p).2 - (L (p.1,0)).2) • v p.1
  let U := W ∩ (fun p : R3 × ℝ => (p.1,(0:ℝ))) ⁻¹' V
  refine ⟨shift,U, (sl.snd.sub (sl.comp (contDiff_fst.prodMk contDiff_const)).snd).smul (sv.comp contDiff_fst),
    fun x => by simp [shift], opW.inter (opV.preimage (continuous_fst.prodMk continuous_const)),?_,?_⟩
  · rintro ⟨x,t⟩ hx
    obtain rfl : t = 0 := hx.2
    exact ⟨fix x ▸ incW (mem_image_of_mem F hx), incV hx⟩
  · intro p hp
    have at0 : L (p.1,0) = (p.1,0) := (congrArg L (fix _).symm).trans (left hp.2)
    have eq := right hp.1
    have first := congrArg (fun a : R3 × ℝ => a.1) eq
    have second := congrArg (fun a : R3 × ℝ => a.2) eq
    change (L p).1 = p.1 at first
    change ρ ((L p).1 + (L p).2 • v (L p).1) - ρ (L p).1 = p.2 at second
    rw [first] at second
    simpa only [shift,at0,sub_zero] using (sub_eq_iff_eq_add.mp second).trans (add_comm _ _)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
