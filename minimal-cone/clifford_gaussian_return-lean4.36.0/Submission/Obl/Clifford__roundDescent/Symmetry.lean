import Submission.Obl.Clifford__roundDescent.Field
import Submission.Lib.CliffordGraph.Geometry

/-! Signed covariance of the tube and of the extended profile on the physical cone. -/
noncomputable section
open Set Filter
open CliffordGaussianReturn hiding disk
open Submission.Lib.CliffordGauge Submission.Lib.CliffordProfile Submission.Lib.CliffordRound
open Submission.Lib.CliffordReturn
open Submission.Lib.CliffordStationary (Symm flip flip_apply mirror reflect_apply pair_reflect)
open Submission.Obl.Clifford__interiorJetBounds.Frame (section_ne den normal coeff dilate)
open scoped Topology ContDiff
namespace Submission.Obl.Clifford__roundDescent

variable {H : Profile} {δ : ℝ} {J : Y → X} {p q : Point} {r a : ℝ} {k : ℕ}

def act (S : Symm) (q : Point) : Point := (S.L q.1,q.2)

theorem act_act (S : Symm) (q : Point) : act S (act S q) = q := by simp [act,S.inv]

theorem act_section (S : Symm) (hq : q ∈ unitSection) : act S q ∈ unitSection :=
  ⟨hq.1, (congrArg (· + q.2) (S.iso q.1 q.1)).trans hq.2⟩

theorem normal_act (hH : Admissible H) (S : Symm) (hq : q ∈ unitSection) :
    normal H (act S q) = S.sign • S.L (normal H q) := by
  have hv : Variation H := ⟨hH.smooth,hH.homog,hH.blocks,hH.odd⟩
  have hg : gx H (act S q) = S.sign • S.L (gx H q) := by
    simpa only [Submission.Lib.CliffordStationary.move_apply,one_smul,one_pow,one_mul,act]
      using Submission.Lib.CliffordGraph.gx_closed hv S one_pos hq.1 (section_ne hq)
  have hd : den (act S q) = den q := by simp [den,act,S.iso,Submission.Obl.Clifford__interiorJetBounds.Frame.tau]
  have hc : coeff H (act S q) = S.sign * coeff H q := by
    rw [coeff,coeff,hg,hd,dot_right]
    simp only [act,S.iso]
    ring
  rw [normal,normal,hg,hc,map_sub,map_smul,smul_sub,smul_smul]
  rfl

theorem tube_act (hH : Admissible H) (S : Symm) (hq : q ∈ unitSection) (r : ℝ) :
    tube H (act S q) (S.sign * r) = act S (tube H q r) := by
  have hd : den (act S q) = den q := by simp [den,act,S.iso,Submission.Obl.Clifford__interiorJetBounds.Frame.tau]
  have hn : dot (normal H (act S q)) (normal H (act S q)) = dot (normal H q) (normal H q) := by
    rw [normal_act hH S hq,dot_left,dot_right,S.iso,← mul_assoc,S.sq,one_mul]
  have hs : S.sign^2 = 1 := by rw [sq,S.sq]
  refine Prod.ext ?_ rfl
  change (Real.sqrt (1 + (den (act S q))⁻¹ * (S.sign*r)^2 *
      dot (normal H (act S q)) (normal H (act S q))))⁻¹ •
      (S.L q.1 + (S.sign*r) • normal H (act S q)) =
    S.L ((Real.sqrt (1 + (den q)⁻¹ * r^2 * dot (normal H q) (normal H q)))⁻¹ •
      (q.1 + r • normal H q))
  rw [hd,hn,mul_pow,hs,one_mul,normal_act hH S hq,smul_smul,
    show S.sign*r*S.sign = r by rw [mul_right_comm,S.sq,one_mul],map_smul,map_add,map_smul]

/-- Compatibility of the disk trace with one involution of the ambient space. -/
def Compatible (J : Y → X) (f : Y → ℝ) (S : Symm) :=
  ∀ y ∈ disk, ∃ z ∈ disk, base J z = act S (base J y) ∧ f z = S.sign * f y

theorem block_reflection {x y : X} (h : sameBlocks x y) :
    ∃ S : Symm, S.L x = y ∧ S.sign = 1 ∧ ∀ w, sameBlocks (S.L w) w := by
  obtain ⟨a,b,hab,e,f⟩ := pair_reflect _ _ _ _ h.1
  obtain ⟨c,d,hcd,g,i⟩ := pair_reflect _ _ _ _ h.2.1
  refine ⟨mirror a b c d hab hcd,?_,rfl,fun w => ?_⟩
  · change Submission.Lib.CliffordStationary.reflect a b c d x = y
    rw [reflect_apply,e,f,g,i,h.2.2]
    funext j
    fin_cases j <;> rfl
  · simp [mirror,reflect_apply,sameBlocks]
    constructor
    · linear_combination (w 0^2 + w 1^2)*hab
    · linear_combination (w 2^2 + w 3^2)*hcd

theorem compat_block (hH : Admissible H) (T : TubeChart H δ J)
    (hk : 2 ≤ k) (D : DiskData k) (i : Ball k)
    {S : Symm} (hs : S.sign = 1) (hb : ∀ w, sameBlocks (S.L w) w) :
    Compatible J (D.f i) S := by
  intro y hy
  have hq := T.bij.mapsTo hy
  have hz : H (act S (base J y)) = 0 :=
    (hH.blocks _ _ _ hq.1.1 (hb _)).trans hq.2
  obtain ⟨z,hz',he⟩ := T.bij.surjOn (show act S (base J y) ∈ {q ∈ unitSection | H q = 0}
    from ⟨act_section S hq.1,hz⟩)
  refine ⟨z,hz',he,?_⟩
  rw [hs,one_mul]
  apply D.blocks hk i hz' hy
  apply (T.blocks z hz' y hy).mp
  rw [show J z = S.L (J y) from congrArg Prod.fst he]
  exact hb _

theorem compat_flip (T : TubeChart H δ J) (hk : 2 ≤ k) (D : DiskData k) (i : Ball k) :
    Compatible J (D.f i) flip := by
  intro y hy
  refine ⟨exchange y,exchange_mem hy,?_,?_⟩
  · exact Prod.ext ((T.swap_eq y hy).trans (flip_apply _).symm) (by
      change 1 - dot (exchange y) (exchange y) = 1 - dot y y
      rw [exchange_sq])
  · exact (D.exch hk i hy).trans (neg_one_mul _).symm

namespace Patch

variable (P : Patch H δ J) {f : Y → ℝ} {S : Symm}

theorem act_nonzero (hH : Admissible H) (T : TubeChart H δ J) (hc : Compatible J f S)
    (hs : 0 ≤ p.2) (hp : P.field f p ≠ 0) :
    P.field f (act S p) = S.sign * P.field f p := by
  obtain ⟨y,hy,r,hr,a,ha,rfl⟩ := P.supported hs hp
  obtain ⟨z,hz,he,hf⟩ := hc y hy
  have h : act S (frame H J (y,r,a)) = frame H J (z,S.sign*r,a) := by
    have ht : tube H (base J z) (S.sign*r) = act S (tube H (base J y) r) := by
      rw [he,tube_act hH S (T.bij.mapsTo hy).1]
    simp [frame,ht,act,map_smul]
  have hsq : S.sign ^ 2 = 1 := by rw [sq,S.sq]
  have hr' : |S.sign*r| < δ := by
    rwa [abs_mul,show |S.sign| = 1 by nlinarith [sq_abs S.sign, abs_nonneg S.sign],one_mul]
  have hd : fade δ (S.sign*r) = fade δ r := by
    rw [fade,fade,mul_div_assoc,mul_pow,hsq,one_mul]
  rw [h,P.frame_eq T _ hz hr' ha,P.frame_eq T _ hy hr ha,hd,hf]
  ring

theorem equivariant (hH : Admissible H) (T : TubeChart H δ J) (hc : Compatible J f S)
    (hs : 0 ≤ p.2) : P.field f (act S p) = S.sign * P.field f p := by
  by_cases hp : P.field f p = 0
  · rw [hp,mul_zero]
    by_contra hn
    have h := P.act_nonzero hH T hc (p := act S p) hs hn
    rw [act_act,hp] at h
    exact hn ((mul_eq_zero.mp h.symm).resolve_left (by
      intro hz
      have hh := S.sq
      rw [hz,zero_mul] at hh
      exact zero_ne_one hh))
  exact P.act_nonzero hH T hc hs hp

theorem variation (hH : Admissible H) (T : TubeChart H δ J)
    (hk : 2 ≤ k) (D : DiskData k) (i : Ball k) : Variation (P.field (D.f i)) := by
  refine ⟨P.smooth_field (D.sm i),fun x s _ a ha => P.homog _ ha (x,s),?_,?_⟩
  · intro x y s hs h
    obtain ⟨S,he,hsg,hb⟩ := block_reflection h
    have e := P.equivariant hH T (compat_block hH T hk D i hsg hb) (p := (x,s)) hs
    simpa only [act,hsg,he,one_mul] using e.symm
  · intro x s hs
    have e := P.equivariant hH T (compat_flip T hk D i) (p := (x,s)) hs
    simpa only [act,Submission.Lib.CliffordStationary.flip,flip_apply,neg_one_mul] using e

end Patch
end Submission.Obl.Clifford__roundDescent
