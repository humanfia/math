import Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy.Exponential
import Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy.Levels
import Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy.Orientation
import Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy.Zoom

open Function Set
open scoped OnePoint

noncomputable section
namespace Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy

/-- Pull an isotopy back through a fixed change of coordinates. -/
theorem pull_isotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : X ≃ₜ Y) (f : X ≃ₜ X) (g : Y ≃ₜ Y) (hfg : ∀ x, g (a x) = a (f x))
    (h : ContinuousMap.HomotopicWith (.id Y) (g : C(Y,Y)) (fun k => Bijective k)) :
    ContinuousMap.HomotopicWith (.id X) (f : C(X,X)) (fun k => Bijective k) := by
  have hconj : (a.trans g).trans a.symm = f := Homeomorph.ext fun x => by
    change a.symm (g (a x)) = f x
    rw [hfg, a.symm_apply_apply]
  rw [← hconj]
  exact (isotopic_conjugate a.symm (f := g) h.symm).symm

private def realChart (e : ℝ ≃o ℝ) : ℂ ≃ₜ ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.trans
    ((e.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).trans Complex.equivRealProdCLM.symm.toHomeomorph)

private theorem chart_period (e : ℝ ≃o ℝ) (y : ℝ) (z : ℂ) :
    realChart e (z + y * Complex.I) = realChart e z + y * Complex.I := by
  apply Complex.ext
  · change e (z + y * Complex.I).re = e z.re + (y * Complex.I).re
    simp
  · change (z + y * Complex.I).im = z.im + (y * Complex.I).im
    rfl

/-- Isotope the lifted map by squeezing coordinates on the logarithm plane. -/
theorem lift_isotopy (f F : ℂ ≃ₜ ℂ) (h0 : f 0 = 0)
    (hq : ∀ z, (F z).exp = f z.exp)
    (hshift : ∀ z, F (z + 2 * Real.pi * Complex.I) = F z + 2 * Real.pi * Complex.I) :
    ContinuousMap.HomotopicWith (.id (OnePoint ℂ)) (F.onePointCongr : C(_, _)) (fun k => Bijective k) := by
  have hqi (z : ℂ) : (F.symm z).exp = f.symm z.exp := by
    apply f.injective
    rw [← hq, F.apply_symm_apply, f.apply_symm_apply]
  have lohi := exponential_lift_preserves_real_ends f h0 F hq
  have lohi' := exponential_lift_preserves_real_ends f.symm
    (by rw [← h0, f.symm_apply_apply, h0]) F.symm hqi
  have ends (r : ℝ) : ∃ s, ∀ z : ℂ,
      ((s ≤ z.re → r ≤ (F z).re) ∧ (s ≤ (F z).re → r ≤ z.re)) ∧
      ((z.re ≤ -s → (F z).re ≤ -r) ∧ ((F z).re ≤ -s → z.re ≤ -r)) := by
    obtain ⟨a,ha⟩ := lohi r
    obtain ⟨b,hb⟩ := lohi' r
    refine ⟨max a b, fun z => ?_⟩
    have hx := hb (F z)
    rw [F.symm_apply_apply] at hx
    exact ⟨⟨fun h => (ha z).1 ((le_max_left _ _).trans h),
      fun h => hx.1 ((le_max_right _ _).trans h)⟩,
      ⟨fun h => (ha z).2 (h.trans (neg_le_neg (le_max_left _ _))),
      fun h => hx.2 (h.trans (neg_le_neg (le_max_right _ _)))⟩⟩
  obtain ⟨e,he⟩ := compress_ends (fun z : ℂ => z.re) (fun z => (F z).re)
    (fun r => ⟨(ends r).choose, fun z => ((ends r).choose_spec z).1⟩) (fun r => by
      obtain ⟨s,hs⟩ := ends (-r)
      exact ⟨-s, fun z => by simpa using (hs z).2⟩)
  let a := realChart e
  let g := a.symm.trans (F.trans a)
  have realBound (z : ℂ) : |(g z).re-z.re| ≤ 2 := by
    have h := he (a.symm z)
    change |e (F (a.symm z)).re - e (e.symm z.re)| ≤ 2 at h
    change |e (F (a.symm z)).re - z.re| ≤ 2
    simpa only [e.apply_symm_apply] using h
  let P : ℝ := 2*Real.pi
  have cp (z : ℂ) : a (z + P * Complex.I) = a z + P * Complex.I := chart_period e P z
  have ci (z : ℂ) : a.symm (z + P * Complex.I) = a.symm z + P * Complex.I :=
    chart_period e.symm P z
  have sh (z : ℂ) : F (z + P * Complex.I) = F z + P * Complex.I := by simpa [P] using hshift z
  have gp (z : ℂ) : g (z + P * Complex.I) = g z + P * Complex.I := by
    change a (F (a.symm (z + P * Complex.I))) = _
    rw [ci, sh, cp]
    rfl
  have gpi (z : ℂ) : g.symm (z + P * Complex.I) = g.symm z + P * Complex.I := by
    apply g.injective
    rw [g.apply_symm_apply, gp, g.apply_symm_apply]
  have hp : 0 < P := by dsimp [P]; positivity
  apply pull_isotopy a.onePointCongr F.onePointCongr g.onePointCongr
  · intro z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      apply congrArg OnePoint.some
      change a (F (a.symm (a z))) = a (F z)
      rw [a.symm_apply_apply]
  apply isotopy_of_strip_bounds g realBound
  intro r
  obtain ⟨c,_,hc⟩ := bounded_im_displacement_on_strip (g : C(ℂ,ℂ)) P hp gp r
  obtain ⟨d,_,hd⟩ := bounded_im_displacement_on_strip (g.symm : C(ℂ,ℂ)) P hp gpi r
  exact ⟨max c d, fun z hz => max_le_max (hc z hz) (hd z hz)⟩

/-- A normalized sphere map in planar coordinates has an isotopic-to-identity
lift through the complex exponential. -/
theorem exists_isotopic_lift (f : ℂ ≃ₜ ℂ) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hf : (f.onePointCongr : C(OnePoint ℂ, OnePoint ℂ)).Homotopic (.id _)) :
    ∃ F : ℂ ≃ₜ ℂ, F 0 = 0 ∧ (∀ z, (F z).exp = f z.exp) ∧
      ContinuousMap.HomotopicWith (.id (OnePoint ℂ)) (F.onePointCongr : C(_, _)) (fun k => Bijective k) := by
  obtain ⟨F, hF0, hq⟩ := centered_lift f h0 h1
  exact ⟨F, hF0, hq, lift_isotopy f F h0 hq (expLift_shift f h0 hf F hq)⟩

end Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy
