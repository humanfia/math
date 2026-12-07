import Submission.Lib.BandWordCover
import Submission.Obl.Piccirillo__planarRamificationCount.Linear
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Holes

namespace Submission.Obl.Piccirillo__parametrizePlanarMultisection

open Submission.Lib.BandWordCover Submission.Lib.BraidedSurface Submission.Lib.RibbonSurface
open Submission.Lib.RibbonBoundary LeanEval.KnotTheory
open Set Function Filter Metric Topology
open scoped Topology ContDiff Real

theorem preconnected_punctured_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rank : 1 < Module.rank ℝ E) (a : E) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball a r \ {a}) := by
  let e := OpenPartialHomeomorph.univBall a r
  have src : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have tgt : e.target = ball a r := OpenPartialHomeomorph.univBall_target _ hr
  have hz : e 0 = a := OpenPartialHomeomorph.univBall_apply_zero _ _
  have heq : e '' ({0}ᶜ : Set E) = ball a r \ {a} := by
    have hi : Injective e := by simpa [src] using e.injOn
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨tgt ▸ e.map_source (src ▸ mem_univ y), fun h => hy (hi (h.trans hz.symm))⟩
    · intro hx
      have ht := tgt.symm ▸ hx.1
      exact ⟨e.symm x, fun he => hx.2 ((e.right_inv ht).symm.trans ((congrArg e he).trans hz)), e.right_inv ht⟩
  rw [← heq]
  exact (isConnected_compl_singleton_of_one_lt_rank rank 0).isPreconnected.image _
    (OpenPartialHomeomorph.continuous_univBall a r).continuousOn

private theorem remove_interior_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rank : 1 < Module.rank ℝ E) {D : Set E} (hD : IsPreconnected D)
    {x : E} (hx : D ∈ 𝓝 x) : IsPreconnected (D \ {x}) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hx
  let B := ball x r
  have hB : IsPreconnected (B \ {x}) := preconnected_punctured_ball rank x hr
  have lift_side {U V : Set E} (ou : IsOpen U) (ov : IsOpen V)
      (sub : D \ {x} ⊆ U ∪ V) (hitU : ((D \ {x}) ∩ U).Nonempty)
      (hitV : ((D \ {x}) ∩ V).Nonempty) (inU : B \ {x} ⊆ U) :
      ((D \ {x}) ∩ (U ∩ V)).Nonempty := by
    have cover : D ⊆ (U ∪ B) ∪ (V \ {x}) := by
      intro z hz
      by_cases eq : z = x
      · exact Or.inl (Or.inr (eq ▸ mem_ball_self hr))
      · exact (sub ⟨hz,eq⟩).elim (fun u => Or.inl (Or.inl u)) (fun v => Or.inr ⟨v,eq⟩)
    obtain ⟨z,hz,hs,hv⟩ := hD _ _ (ou.union isOpen_ball) (ov.sdiff isClosed_singleton) cover
      (hitU.imp (fun _ h => ⟨h.1.1,Or.inl h.2⟩)) (hitV.imp (fun _ h => ⟨h.1.1,h.2,h.1.2⟩))
    exact ⟨z,⟨hz,hv.2⟩, hs.elim id (fun hb => inU ⟨hb,hv.2⟩), hv.1⟩
  intro U V ou ov sub hu hv
  have subB : B \ {x} ⊆ D \ {x} := sdiff_subset_sdiff_left hball
  by_cases h₁ : ((B \ {x}) ∩ U).Nonempty
  · by_cases h₂ : ((B \ {x}) ∩ V).Nonempty
    · exact (hB _ _ ou ov (subB.trans sub) h₁ h₂).imp (fun _ h => ⟨subB h.1,h.2⟩)
    · apply lift_side ou ov sub hu hv
      exact fun z hz => (sub (subB hz)).resolve_right (fun h => h₂ ⟨z,hz,h⟩)
  · have side : B \ {x} ⊆ V := fun z hz => (sub (subB hz)).resolve_left (fun h => h₁ ⟨z,hz,h⟩)
    simpa [inter_comm V U] using lift_side ov ou (by rwa [union_comm]) hv hu side

/-- Removing finitely many interior points preserves preconnectedness of a
planar region, including its boundary. -/
theorem preconnected_sdiff_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rank : 1 < Module.rank ℝ E) {D : Set E} (hD : IsPreconnected D) (R : Finset E)
    (hin : ∀ x ∈ R, D ∈ 𝓝 x) : IsPreconnected (D \ (R : Set E)) := by
  classical
  induction R using Finset.induction_on with
  | empty => simpa using hD
  | insert x R hx ih =>
    have ho : (R : Set E)ᶜ ∈ 𝓝 x := R.finite_toSet.isClosed.isOpen_compl.mem_nhds hx
    have s := remove_interior_point rank (ih (fun y hy => hin y (Finset.mem_insert_of_mem hy)))
      (inter_mem (hin x (Finset.mem_insert_self _ _)) ho)
    convert s using 1
    ext z
    simp [and_assoc, and_comm]

theorem remove_interior_set {D : Set Plane} (hD : IsPreconnected D) (R : Finset Plane)
    (hin : ∀ x ∈ R, D ∈ 𝓝 x) : IsPreconnected (D \ (R : Set Plane)) := by
  have rank : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank]
    norm_cast
    norm_num [Module.finrank_prod]
  exact preconnected_sdiff_finite rank hD R hin

noncomputable def jacobian (p : Plane → ℂ) (x : Plane) : ℝ :=
  let A := fderiv ℝ p x
  (A (1,0)).re * (A (0,1)).im - (A (0,1)).re * (A (1,0)).im

theorem jacobian_ne {p : Plane → ℂ} {x : Plane} (hx : Bijective (fderiv ℝ p x)) :
    jacobian p x ≠ 0 := by
  let e := Complex.equivRealProdCLM
  let f := (fderiv ℝ p x).comp e.toContinuousLinearMap
  have h := Piccirillo__planarRamificationCount.jac_ne_of_bijective (A := f) (hx.comp e.bijective)
  exact h

/-- The orientation on the regular part is determined at any one regular point. -/
theorem positive_on_regular_set {D : Set Plane} (hD : IsPreconnected D) (R : Finset Plane)
    (hin : ∀ x ∈ R, D ∈ 𝓝 x) {p : Plane → ℂ} (sp : ContDiff ℝ ∞ p)
    (reg : ∀ x ∈ D, x ∉ R → Bijective (fderiv ℝ p x))
    (pos : ∃ x ∈ D \ (R : Set Plane), PositiveAt p x) :
    ∀ x ∈ D, x ∉ R → PositiveAt p x := by
  have cont : Continuous (jacobian p) := by
    have cd := sp.continuous_fderiv (by decide)
    unfold jacobian
    fun_prop
  exact fun x hx hn => (remove_interior_set hD R hin).lt_of_ne cont.continuousOn
    (fun y hy => jacobian_ne (reg y hy.1 hy.2)) pos ⟨hx,hn⟩

end Submission.Obl.Piccirillo__parametrizePlanarMultisection
