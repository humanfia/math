-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FramedLevel.lean.
import Submission.Obl.Piccirillo__placeDrillOnMeridianFiber.Tubes

/-! Globally defined smooth equations for the positive concentric tori of
a framed smooth knot. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.MeridianModels (Tube)
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (tubeDomain tube_coordinates tube_continuousOn)
open Submission.Obl.Piccirillo__placeDrillOnMeridianFiber (fiber_smooth radiusDisk_compact)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk (radius_cont radius_nonneg radius_sq radius_smul circle_compact)
open scoped ContDiff

def framedLevel (t : Tube) (a : ℝ) : Set R3 := t '' (circle1 ×ˢ {v | radius v = a})

private theorem regular_on_framedLevel {K : Knot} {t : Tube} (ht : IsZeroFraming K t)
    {a : ℝ} (ha : 0 < a) (h1 : a < 1) {ρ : R3 → ℝ} (smooth : ContDiff ℝ ∞ ρ)
    (eval : ∀ u ∈ circle1, ∀ v, radius v ≤ 1 → ρ (t (u,v)) = radius v ^ 2 - a ^ 2)
    {u v : Plane} (hu : u ∈ circle1) (hv : radius v = a) : fderiv ℝ ρ (t (u,v)) ≠ 0 := by
  intro hz
  let ray (s : ℝ) := t (u,s • v)
  have rayAt : ray 1 = t (u,v) := by simp [ray]
  have along : (ρ ∘ ray) =ᶠ[𝓝 (1:ℝ)] (fun s => s^2 * a^2 - a^2) := by
    have inBall : ∀ᶠ s : ℝ in 𝓝 1, radius (s • v) < 1 :=
      (radius_cont.comp (continuous_id.smul continuous_const)).continuousAt.eventually_lt_const
        (by simpa [hv] using h1)
    filter_upwards [inBall] with s hs
    change ρ (t (u,s • v)) = _
    rw [eval u hu (s • v) hs.le,radius_smul,hv,mul_pow,sq_abs]
  have fsm : DifferentiableAt ℝ ray 1 := by
    have fs := fiber_smooth ht hu (hv.trans_lt (h1.trans (by norm_num : (1:ℝ) < 2)))
    have f : DifferentiableAt ℝ (fun w : Plane => t (u,w)) ((fun s : ℝ => s • v) 1) := by
      simpa only [one_smul] using fs.differentiableAt (by simp)
    have c : DifferentiableAt ℝ (fun s : ℝ => s • v) 1 := by fun_prop
    exact DifferentiableAt.comp (g := fun w : Plane => t (u,w)) (f := fun s : ℝ => s • v) 1 f c
  have dz := (smooth.differentiable (by simp) (ray 1)).hasFDerivAt.comp_hasDerivAt 1 fsm.hasDerivAt
  have vals : HasDerivAt (fun s : ℝ => s^2 * a^2 - a^2) (2*a^2) 1 := by
    convert (((hasDerivAt_id (1:ℝ)).pow 2).mul_const (a^2)).sub_const (a^2) using 1 <;> norm_num
  have dEq := dz.deriv.symm.trans ((along.deriv_eq).trans vals.deriv)
  rw [rayAt,hz] at dEq
  change (0:ℝ) = 2*a^2 at dEq
  nlinarith [sq_pos_of_pos ha]

/-- Each sufficiently small positive normal radius is a regular zero level of
a single smooth function on all of three-space. In the inner tube its value
is exactly the squared radial coordinate minus the squared level radius. -/
theorem framed_regular_level {K : Knot} {t : Tube} (ht : IsZeroFraming K t)
    {a : ℝ} (ha : 0 < a) (h1 : a < 1) :
    ∃ ρ : R3 → ℝ, ContDiff ℝ ∞ ρ ∧ {x | ρ x = 0} = framedLevel t a ∧
      (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) ∧
      ∀ u ∈ circle1, ∀ v, radius v ≤ 1 → ρ (t (u,v)) = radius v ^ 2 - a ^ 2 := by
  obtain ⟨openA,q,hq,inv⟩ := tube_coordinates ht
  let S := t '' (circle1 ×ˢ {v | radius v ≤ 1})
  have small : circle1 ×ˢ {v | radius v ≤ 1} ⊆ tubeDomain :=
    fun _ hp => ⟨hp.1,lt_of_le_of_lt hp.2 (by norm_num : (1:ℝ) < 2)⟩
  have compact : IsCompact S := (circle_compact.prod (radiusDisk_compact 1)).image_of_continuousOn
    ((tube_continuousOn ht).mono small)
  obtain ⟨C,cc,sc,cA⟩ := exists_compact_between compact openA (image_mono small)
  obtain ⟨β,hβ,bounds,support,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior compact.isClosed sc
  let E (x : R3) := (q x).2.1 ^ 2 + (q x).2.2 ^ 2
  let ρ (x : R3) := β x * (E x - a^2) + (1-β x)
  have off {x : R3} (hx : x ∉ C) : ρ x = 1 := by
    have hb : β x = 0 := notMem_support.mp fun h => hx (interior_subset (support ▸ h))
    simp [ρ,hb]
  have smooth : ContDiff ℝ ∞ ρ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ C
    · have eq : ContDiffAt ℝ ∞ E x :=
        ((hq x (cA hx)).snd.fst.pow 2).add ((hq x (cA hx)).snd.snd.pow 2)
      exact (hβ.contDiffAt.mul (eq.sub contDiffAt_const)).add (contDiffAt_const.sub hβ.contDiffAt)
    · exact (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
        (by filter_upwards [cc.isClosed.isOpen_compl.mem_nhds hx] with y hy; exact off hy)
  have eval {u v : Plane} (hu : u ∈ circle1) (hv : radius v ≤ 1) :
      ρ (t (u,v)) = radius v ^ 2 - a^2 := by
    have hs : t (u,v) ∈ S := ⟨(u,v),⟨hu,hv⟩,rfl⟩
    simp only [ρ,E,(one _).mp hs,inv (small (show (u,v) ∈ circle1 ×ˢ {w | radius w ≤ 1} from ⟨hu,hv⟩)),one_mul,sub_self,add_zero,radius_sq]
  have level : {x | ρ x = 0} = framedLevel t a := by
    ext x
    constructor
    · intro hx
      change ρ x = 0 at hx
      by_cases hc : x ∈ C
      · obtain ⟨⟨u,v⟩,hp,rfl⟩ := cA hc
        by_cases hv : radius v ≤ 1
        · refine ⟨(u,v),⟨hp.1,?_⟩,rfl⟩
          rw [eval hp.1 hv] at hx
          change radius v = a
          exact (sq_eq_sq₀ (radius_nonneg v) ha.le).mp (sub_eq_zero.mp hx)
        · have big : 0 < E (t (u,v)) - a^2 := by
            have ee : E (t (u,v)) = radius v ^ 2 := by simp [E,inv hp,radius_sq]
            rw [ee]
            nlinarith [show 0 < (radius v - a) * (radius v + a) from
              mul_pos (by linarith) (by linarith [radius_nonneg v])]
          have hb := bounds (mem_range_self (t (u,v)))
          change β _ * _ + (1-β _) = 0 at hx
          rcases hb.1.eq_or_lt with hb0|hb0
          · rw [← hb0] at hx
            norm_num at hx
          · linarith [mul_pos hb0 big,hb.2]
      · rw [off hc] at hx
        norm_num at hx
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      change radius v = a at hv
      change ρ (t (u,v)) = 0
      rw [eval hu (hv.trans_le h1.le),hv,sub_self]
  refine ⟨ρ,smooth,level,?_,fun u hu v hv => eval hu hv⟩
  intro x hx
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := (show x ∈ framedLevel t a from level ▸ hx)
  exact regular_on_framedLevel ht ha h1 smooth (fun u hu v hv => eval hu hv) hu hv

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
