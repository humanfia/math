-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/ChosenLongitude.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.EssentialSubarc
import Submission.Obl.Piccirillo__matchProductTubesLocally.OpenPlaneArcs
import Submission.Obl.Piccirillo__matchProductTubesLocally.MarkedFraming

/-! Choose a longitude on a fixed source torus with image in a short normal
angle interval under a normalized change of tube charts. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set Function Metric Topology
open scoped unitInterval

def meridianProjection : C(AngularAnnulus,TubeTorus) := (ContinuousMap.id Circle).prodMap Circle.exp

/-- A separating level band contains a simple essential longitude. -/
theorem simple_longitude_in_band (f : C(AngularAnnulus,ℝ)) {r : ℝ} (hr : 0 < r)
    {lo hi : ℝ} (low : ∀ a, f (a,lo) < 0) (high : ∀ a, 0 < f (a,hi)) :
    ∃ γ : C(Circle,AngularAnnulus), Injective γ ∧ (∀ a, |f (γ a)| < r) ∧
      ¬ ∃ l : C(Circle,ℝ), ∀ a, Circle.exp (l a) = (γ a).1 := by
  obtain ⟨V,x,y,vo,vc,inc,hx,hy,eq,ne⟩ := band_has_longitude_crossing f hr low high
  obtain ⟨p,pi,pV⟩ := exists_simple_arc_in_open vo vc hx hy ne
  have hends : longitudeCover (p 0) = longitudeCover (p 1) := by rw [p.source,p.target,eq]
  obtain ⟨γ,gi,sub,ng⟩ := essential_circle_of_arc p.toContinuousMap pi hends
  refine ⟨γ,gi,fun a => ?_,ng⟩
  obtain ⟨v,⟨t,rfl⟩,e⟩ := sub (mem_range_self a)
  exact e ▸ inc _ (pV (mem_range_self t))

private theorem projected_injective_on_band (f : C(AngularAnnulus,ℝ)) (u : C(TubeTorus,ℝ))
    (form : ∀ p, f p = p.2+u (meridianProjection p)) {r : ℝ} (hr : r ≤ Real.pi) :
    InjOn meridianProjection {p | |f p| < r} := by
  intro x hx y hy he
  have ha := congrArg (Prod.fst : TubeTorus → Circle) he
  change x.1 = y.1 at ha
  have hm := congrArg (Prod.snd : TubeTorus → Circle) he
  change Circle.exp x.2 = Circle.exp y.2 at hm
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp hm
  have diff : f x - f y = k*(2*Real.pi) := by
    rw [form x,form y,he]
    linarith
  change |f x| < r at hx
  change |f y| < r at hy
  obtain ⟨lo₁,hi₁⟩ := abs_lt.mp hx
  obtain ⟨lo₂,hi₂⟩ := abs_lt.mp hy
  have zero : k = 0 := by
    rcases lt_trichotomy k 0 with h|e|h
    · have h' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [mul_nonneg (show 0 ≤ -(k:ℝ)-1 by linarith) Real.pi_pos.le]
    · exact e
    · have h' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr h') Real.pi_pos.le]
  exact Prod.ext ha (by simpa [zero] using hk)

/-- The source curve projects injectively to the actual flat level torus.
Its meridional image under the given normalized chart has an explicitly
bounded real argument on the whole curve. -/
theorem selected_torus_longitude (G : TubeCylinder ≃ₜ TubeCylinder) (u : C(TubeCylinder,ℝ))
    (action : ∀ p : TubeCylinder, (G p).2.2 = p.2.2 * Circle.exp (u p))
    (s : ℝ) {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi) :
    ∃ γ : C(Circle,AngularAnnulus), Injective (meridianProjection.comp γ) ∧
      (¬ ∃ l : C(Circle,ℝ), ∀ a, Circle.exp (l a) = (γ a).1) ∧
      ∀ a, ∃ t : ℝ, |t| < r ∧ (G (s,meridianProjection (γ a))).2.2 = Circle.exp t := by
  let v : C(TubeTorus,ℝ) := ⟨fun p => u (s,p),u.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f : C(AngularAnnulus,ℝ) := ContinuousMap.snd + v.comp meridianProjection
  have form (p : AngularAnnulus) : f p = p.2+v (meridianProjection p) := rfl
  obtain ⟨B,bd⟩ := isCompact_univ.exists_bound_of_continuousOn v.continuous.continuousOn
  have bound (p : TubeTorus) : -B ≤ v p ∧ v p ≤ B := abs_le.mp (bd p (mem_univ _))
  obtain ⟨γ,gi,fit,ng⟩ := simple_longitude_in_band f hr (lo := -B-1) (hi := B+1)
    (fun a => by rw [form]; linarith [(bound (meridianProjection (a,-B-1))).2])
    (fun a => by rw [form]; linarith [(bound (meridianProjection (a,B+1))).1])
  have inj := projected_injective_on_band f v form hrπ
  refine ⟨γ,fun x y e => gi (inj (fit x) (fit y) e),ng,fun a => ⟨f (γ a),fit a,?_⟩⟩
  rw [form,Circle.exp_add,action]
  rfl

end Submission.Obl.Piccirillo__matchProductTubesLocally
