-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/EssentialSubarc.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.LongitudeSelection
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.FreeLoops

/-! Extract a simple essential circle from a simple planar arc crossing a
nonzero longitude deck translation. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set Function Metric Topology Filter
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
  (onCircle onCircle_apply phaseCircle phaseCircle_eq phaseCircle_continuous phaseCircle_surjective)
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary (lift_sub_eq_const)
open scoped unitInterval

private theorem full_turn {x y : ℝ × ℝ} (eq : longitudeCover x = longitudeCover y) (ne : x ≠ y) :
    2*Real.pi ≤ |x.1-y.1| := by
  have hs := congrArg (Prod.snd : AngularAnnulus → ℝ) eq
  change x.2 = y.2 at hs
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst eq)
  change x.1 = y.1 + k*(2*Real.pi) at hk
  have kn : k ≠ 0 := by
    rintro rfl
    exact ne (Prod.ext (by simpa using hk) hs)
  rw [show x.1-y.1 = k*(2*Real.pi) by linarith,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have hk' : 1 ≤ |(k:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |k| by have h := abs_pos.mpr kn; omega)
  calc
    2*Real.pi = 1*(2*Real.pi) := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hk' (by positivity)

/-- The shortest nonzero deck contact of an embedded arc gives a circle
whose longitude cannot have a continuous real argument. -/
theorem essential_circle_of_arc (p : C(I,ℝ × ℝ)) (pi : Injective p)
    (ends : longitudeCover (p 0) = longitudeCover (p 1)) :
    ∃ γ : C(Circle,AngularAnnulus), Injective γ ∧ range γ ⊆ longitudeCover '' range p ∧
      ¬ ∃ l : C(Circle,ℝ), ∀ a, Circle.exp (l a) = (γ a).1 := by
  let pairs := {z : I × I | z.1 ≤ z.2 ∧ longitudeCover (p z.1) = longitudeCover (p z.2) ∧
    2*Real.pi ≤ |(p z.1).1-(p z.2).1|}
  have closed : IsClosed pairs := (isClosed_le continuous_fst continuous_snd).inter
    ((isClosed_eq (longitudeCover.continuous.comp (p.continuous.comp continuous_fst))
      (longitudeCover.continuous.comp (p.continuous.comp continuous_snd))).inter
        (isClosed_le continuous_const ((p.continuous.fst.comp continuous_fst).sub
          (p.continuous.fst.comp continuous_snd)).abs))
  have pair01 : (0,1) ∈ pairs := ⟨zero_le_one,ends,full_turn ends (pi.ne zero_ne_one)⟩
  let len (z : I × I) := (z.2:ℝ)-(z.1:ℝ)
  have lc : Continuous len := (continuous_subtype_val.comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst)
  obtain ⟨z,hz,least⟩ := closed.isCompact.exists_isMinOn ⟨_,pair01⟩ lc.continuousOn
  have lt : z.1 < z.2 := hz.1.lt_of_ne fun h => by
    have k := hz.2.2
    rw [h,sub_self,abs_zero] at k
    linarith [Real.pi_pos]
  let q := Set.Icc.convexComb z.1 z.2
  have qc : Continuous q := Set.Icc.continuous_convexComb ..
  have qm : StrictMono q := by
    intro a b hab
    have hh : 0 < (z.2:ℝ)-(z.1:ℝ) := sub_pos.mpr lt
    have ab : 0 < (b:ℝ)-(a:ℝ) := sub_pos.mpr hab
    change (1-(a:ℝ))*z.1+a*z.2 < (1-(b:ℝ))*z.1+b*z.2
    nlinarith [mul_pos hh ab]
  have q0 : q 0 = z.1 := Set.Icc.convexComb_zero ..
  have q1 : q 1 = z.2 := Set.Icc.convexComb_one ..
  let walk : Path (longitudeCover (p z.1)) (longitudeCover (p z.1)) := {
    toFun := fun t => longitudeCover (p (q t))
    continuous_toFun := longitudeCover.continuous.comp (p.continuous.comp qc)
    source' := congrArg (fun t => longitudeCover (p t)) q0
    target' := (congrArg (fun t => longitudeCover (p t)) q1).trans hz.2.1.symm }
  have cross {a b : I} (hab : a < b) (eq : walk a = walk b) : a = 0 ∧ b = 1 := by
    have hh : (q a,q b) ∈ pairs := ⟨(qm hab).le,eq,full_turn eq (pi.ne (qm hab).ne)⟩
    have h := least hh
    change (z.2:ℝ)-(z.1:ℝ) ≤ (q b:ℝ)-(q a:ℝ) at h
    have h₀ : (z.1:ℝ) ≤ q a := Set.Icc.le_convexComb lt.le a
    have h₁ : (q b:ℝ) ≤ z.2 := Set.Icc.convexComb_le lt.le b
    exact ⟨qm.injective ((Subtype.ext (by linarith : (q a:ℝ) = z.1)).trans q0.symm),
      qm.injective ((Subtype.ext (by linarith : (q b:ℝ) = z.2)).trans q1.symm)⟩
  have phaseEnds : phaseCircle (0 : I) = phaseCircle (1 : I) := by
    apply phaseCircle_eq.mpr
    exact ⟨-1,by norm_num⟩
  refine ⟨onCircle walk,?_,?_,?_⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := phaseCircle_surjective x
    obtain ⟨b,rfl⟩ := phaseCircle_surjective y
    rw [onCircle_apply,onCircle_apply] at h
    rcases lt_trichotomy a b with hab|rfl|hba
    · obtain ⟨rfl,rfl⟩ := cross hab h
      exact phaseEnds
    · rfl
    · obtain ⟨rfl,rfl⟩ := cross hba h.symm
      exact phaseEnds.symm
  · rintro y ⟨a,rfl⟩
    obtain ⟨t,rfl⟩ := phaseCircle_surjective a
    exact ⟨p (q t),mem_range_self _,(onCircle_apply walk t).symm⟩
  · rintro ⟨l,hl⟩
    let a (t : I) := (p (q t)).1
    let b (t : I) := l (phaseCircle t)
    have aa : Continuous a := p.continuous.fst.comp qc
    have bb : Continuous b := l.continuous.comp (phaseCircle_continuous.comp continuous_subtype_val)
    have same (t : I) : Circle.exp (a t) = Circle.exp (b t) := by
      exact (congrArg Prod.fst (onCircle_apply walk t)).symm.trans (hl _).symm
    obtain ⟨k,hk⟩ := lift_sub_eq_const (S := univ) isPreconnected_univ aa.continuousOn bb.continuousOn
      (fun t _ => same t)
    have eb : b 0 = b 1 := congrArg l phaseEnds
    have ea : a 0 = a 1 := by linarith [hk 0 (mem_univ _),hk 1 (mem_univ _)]
    change (p (q 0)).1 = (p (q 1)).1 at ea
    rw [q0,q1] at ea
    have bound := hz.2.2
    rw [ea,sub_self,abs_zero] at bound
    linarith [Real.pi_pos]

end Submission.Obl.Piccirillo__matchProductTubesLocally
