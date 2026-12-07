-- Adapted from o046/x0235, commit e16d62d, Submission/Obl/Piccirillo__braidRibbonSurface/BandRectangles.lean.
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.PiercingCharts
import Submission.Lib.BandedUnlink

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Set Function Metric LeanEval.KnotTheory Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open scoped ContDiff

/-- Mixed double points between an old sheet and the interior of a band. The
closed unit squares use the parameter convention of `RibbonImmersion.IsRibbon`.
The second coordinate of the new strip is its signed transverse distance. -/
structure BandRectangles (K O : Set Plane) (J : Set ℝ) (g B : Plane → R3) (ε : ℝ) where
  count : ℕ
  chart : Bool → Fin count → Plane → Plane
  smooth : ∀ b i, ContDiff ℝ ∞ (chart b i)
  regular : ∀ b i, ∀ p ∈ strip, Injective (fderiv ℝ (chart b i) p)
  embedded : ∀ b, Injective (fun u : Fin count × ↥strip => chart b u.1 u.2)
  old_region : ∀ i, MapsTo (chart false i) strip (interior K ∩ O)
  band_region : ∀ i, ∀ p ∈ strip,
    (chart true i p).1 ∈ interior J ∧ (chart true i p).2 = ε * (2*p.2-1)
  collisions : ∀ x ∈ K, ∀ t ∈ J, ∀ s ∈ Icc (-ε) ε, g x = B (t,s) ↔
    ∃ i u, u ∈ Icc (0 : ℝ) 1 ∧ chart false i (1/2,u) = x ∧ chart true i (1/2,u) = (t,s)

/-- On every sufficiently narrow strip the paired local intersections give
unit-square charts, avoiding designated closed subsets of the old sheet. -/
theorem band_rectangles {K O : Set Plane} {J : Set ℝ}
    (hK : IsCompact K) (hJ : IsCompact J) (hO : IsOpen O)
    {f B : Plane → R3} (hf : ContDiff ℝ ∞ f) (hB : ContDiff ℝ ∞ B)
    (core : InjOn (fun t => B (t,0)) J)
    (single : ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ J, f x = B (t,0) → f y = B (t,0) → x = y)
    (reg : ∀ x ∈ K, ∀ t ∈ J, f x = B (t,0) →
      x ∈ interior K ∩ O ∧ t ∈ interior J ∧
      Bijective (fderiv ℝ (fun p : Plane × ℝ => f p.1 - B (p.2,0)) (x,t)) ∧
      Injective (fderiv ℝ B (t,0))) :
    ∃ δ > 0, ∀ ε ∈ Ioc 0 δ, Nonempty (BandRectangles K O J f B ε) := by
  obtain ⟨m,δ,Q,R,pos,sm,loc,inj,hits⟩ := paired_piercing_charts hK hJ hO hf hB core single reg
  refine ⟨δ,pos,?_⟩
  intro ε hε
  let z (t : ℝ) := ε * (2*t-1)
  let S (p : Plane) : Plane := (z p.1,z p.2)
  have sz : ContDiff ℝ ∞ z := by dsimp [z]; fun_prop
  have sS : ContDiff ℝ ∞ S := (sz.comp contDiff_fst).prodMk (sz.comp contDiff_snd)
  have dz (t) : HasDerivAt z (2*ε) t := by
    convert! (((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul ε using 1; simp [mul_comm]
  have zz : Injective z := by
    intro t s he
    have := mul_left_cancel₀ hε.1.ne' he
    linarith [this]
  have zi : Injective S := fun _ _ e => Prod.ext (zz (congrArg Prod.fst e)) (zz (congrArg Prod.snd e))
  have dr (p : Plane) : Injective (fderiv ℝ S p) := by
    have der := (((dz p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
      ((dz p.2).hasFDerivAt.comp p hasFDerivAt_snd)).fderiv
    rw [show fderiv ℝ S p = _ from der]
    intro u v h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    change u.1 * (2*ε) = v.1 * (2*ε) at a
    change u.2 * (2*ε) = v.2 * (2*ε) at b
    have nz : 2*ε ≠ 0 := mul_ne_zero (by norm_num) hε.1.ne'
    exact Prod.ext (mul_right_cancel₀ nz a) (mul_right_cancel₀ nz b)
  have bound {t : ℝ} (ht : t ∈ Icc 0 1) : z t ∈ Icc (-ε) ε := by
    have d := mul_le_mul_of_nonneg_left (show -1 ≤ 2*t-1 by linarith [ht.1]) hε.1.le
    have e := mul_le_mul_of_nonneg_left (show 2*t-1 ≤ 1 by linarith [ht.2]) hε.1.le
    simpa [z] using And.intro d e
  have inside {p : Plane} (hp : p ∈ strip) : S p ∈ closedBall 0 δ := by
    rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff]
    exact ⟨(abs_le.mpr (bound hp.1)).trans hε.2,(abs_le.mpr (bound hp.2)).trans hε.2⟩
  let A (b : Bool) i := (if b then R i else Q i) ∘ S
  have sd (b : Bool) i : ContDiff ℝ ∞ (A b i) := by
    cases b
    · exact (sm i).1.comp sS
    · exact (sm i).2.comp sS
  refine ⟨⟨m,A,sd,?_,?_,fun i p hp => (loc i _ (inside hp)).1,
    fun i p hp => ⟨(loc i _ (inside hp)).2.1,(loc i _ (inside hp)).2.2.1⟩,?_⟩⟩
  · intro b i p hp
    have l := loc i _ (inside hp)
    cases b
    · change Injective (fderiv ℝ (Q i ∘ S) p)
      rw [fderiv_comp p ((sm i).1.differentiable (by decide) _) (sS.differentiable (by decide) p)]
      exact l.2.2.2.1.comp (dr p)
    · change Injective (fderiv ℝ (R i ∘ S) p)
      rw [fderiv_comp p ((sm i).2.differentiable (by decide) _) (sS.differentiable (by decide) p)]
      exact l.2.2.2.2.comp (dr p)
  · rintro b ⟨i,p⟩ ⟨j,q⟩ h
    have lr : Q i (S p) = Q j (S q) ∨ R i (S p) = R j (S q) := by
      cases b
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨ij,pq⟩ := inj i j _ (inside p.2) _ (inside q.2) lr
    exact Prod.ext ij (Subtype.ext (zi pq))
  · intro x hx t ht s hs
    have sδ : s ∈ Icc (-δ) δ := ⟨(neg_le_neg hε.2).trans hs.1,hs.2.trans hε.2⟩
    have axis (u : ℝ) : S (1/2,u) = (0,z u) := by simp [S,z]
    rw [hits _ sδ x hx t ht]
    constructor
    · rintro ⟨i,hi,hi'⟩
      let u := (s/ε+1)/2
      have hu : u ∈ Icc (0 : ℝ) 1 := by
        have lo : -1 ≤ s/ε := (le_div_iff₀ hε.1).mpr (by simpa using hs.1)
        have hi : s/ε ≤ 1 := (div_le_iff₀ hε.1).mpr (by simpa using hs.2)
        change 0 ≤ (s/ε+1)/2 ∧ (s/ε+1)/2 ≤ 1
        constructor <;> linarith
      have eq : z u = s := by dsimp [u,z]; field_simp [hε.1.ne']; ring
      exact ⟨i,u,hu,by change Q i (S _) = _; rwa [axis,eq],
        by change R i (S _) = _; rwa [axis,eq]⟩
    · rintro ⟨i,u,hu,hq,hr⟩
      change Q i (S _) = _ at hq
      change R i (S _) = _ at hr
      rw [axis] at hq hr
      have mem : (1/2,u) ∈ strip := ⟨⟨by norm_num, by norm_num⟩,hu⟩
      have he := (loc i _ (inside mem)).2.2.1
      rw [axis] at he
      have eq : z u = s := he.symm.trans (congrArg Prod.snd hr)
      exact ⟨i,eq ▸ hq,eq ▸ hr⟩

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
