import Submission.Obl.Clifford__stripDrivenStep.Operator

/-! Orthogonal changes of representatives and exchange of the two blocks. -/
open Set Filter CliffordGaussianReturn
open scoped Topology ContDiff
open Submission.Lib.CliffordRound Submission.Lib.CliffordProfile
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripDrive (Solves)
open Submission.Lib.CliffordAngular.Angular (coordinates)
open Submission.Lib.CliffordAngular.BlockGraph (bX normX)
open Submission.Lib.CliffordStationary (Symm flip_apply)
open Submission.Lib.CliffordJets (radius)
open Submission.Obl.Clifford__roundOperator (Geo Mirror Compatible mirrors act act_x act_z joint)
open Submission.Obl.Clifford__roundCompactness (exchange_shell)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripDrivenStep
variable {k : ℕ} {A f V : Shape} {P Q : Pt k} {a t e w : ℝ} {u : Fn k}
  {F : Triple → ℝ} {S : Symm} {R : Mirror (Fin k)} {y z : W k}

theorem signed_value (hS : Compatible S) {g : Triple → ℝ}
    (hg : ∀ x, g (mir x) = -g x) (x : X) :
    g (invs (S.L x)) = S.sign * g (invs x) := by
  rcases hS with ⟨hs,h⟩ | rfl
  · have h' : invs (S.L x) = invs x :=
      Prod.ext (S.iso _ _) (Prod.ext (h x).2.2.symm (congrArg₂ (· - ·) (h x).1.symm (h x).2.1.symm))
    rw [h',hs,one_mul]
  · let s := Submission.Lib.CliffordStationary.flip
    have h' : invs (s.L x) = mir (invs x) := by
      refine Prod.ext (s.iso _ _) ?_
      change ((Submission.Lib.CliffordStationary.flipMap x) 4,bX (Submission.Lib.CliffordStationary.flipMap x)) =
        (-x 4,-bX x)
      rw [flip_apply]
      simp [bX,swap,neg_sub]
    rw [h',hg,show s.sign = -1 by rfl,neg_one_mul]

theorem law_move (hS : Compatible S) (hF : ContDiff ℝ ∞ F) (ho : ∀ x, F (mir x) = -F x)
    (hf : ∀ r t, f (r,-t) = -f (r,t)) (hy : Nonzero y) (he : act S R y = z) :
    law k f t F z = S.sign * law k f t F y := by
  have hr (x : W k) : rad (act S R x) = rad x := by
    change Real.sqrt (dot (S.L (partX x)) (S.L (partX x)) +
      scale k * dot (R.L (partZ x)) (R.L (partZ x))) = _
    rw [S.iso,R.iso]
    rfl
  have heq : ∀ᶠ x in 𝓝 y, lifted k F ((1:ℝ) • (joint S R).L x) = 1*S.sign * lifted k F x := by
    filter_upwards with x
    rw [one_smul,one_mul]
    change rad (act S R x) * F (invs ((rad (act S R x))⁻¹ • partX (act S R x))) =
      S.sign * (rad x * F (invs (unitX x)))
    rw [hr,act_x,← map_smul,signed_value hS ho,mul_left_comm]
    rfl
  have h₀ : Nonzero (act S R y) := by
    unfold Nonzero
    rw [act_x,act_z,S.iso,R.iso]
    exact hy
  have hd (x : W k) (hx : Nonzero x) : ContDiffAt ℝ ∞ (lifted k F) x :=
    (rad_sm hx).mul (hF.contDiffAt.comp x (idx_sm hx))
  have hd' : ContDiffAt ℝ ∞ (lifted k F) ((1:ℝ) • (joint S R).L y) := by
    rw [one_smul]; exact hd _ h₀
  have hc := (joint S R).curv_move zero_lt_one S.sq (hd _ hy) hd' heq
  have hg := (joint S R).grad_move zero_lt_one ((hd _ hy).differentiableAt (by simp))
    (hd'.differentiableAt (by simp)) heq
  rw [one_smul,div_one] at hc
  rw [one_smul] at hg
  have h₁ : f (coordinates (partX z)) = S.sign * f (coordinates (partX y)) := by
    rw [← he,act_x]
    exact signed_value (g := fun x => f (basePt x)) hS (fun x => hf _ _) (partX y)
  rw [law,h₁,← he,law]
  change curvature (lifted k F) ((joint S R).L y) - _ * cube (grad (lifted k F) ((joint S R).L y)) = _
  rw [hc,hg,cube,dot_left,dot_right,(joint S R).iso,← mul_assoc S.sign,S.sq,one_mul,cube]
  ring

theorem law_same (hF : ContDiff ℝ ∞ F) (ho : ∀ x, F (mir x) = -F x)
    (hf : ∀ r t, f (r,-t) = -f (r,t)) (hy : Nonzero y)
    (hx : invs (partX y) = invs (partX z))
    (hz : dot (partZ y) (partZ y) = dot (partZ z) (partZ z)) :
    law k f t F y = law k f t F z := by
  have hs := congrArg sides hx
  rw [sides_invs,sides_invs,Prod.mk.injEq] at hs
  have hb : sameBlocks (partX y) (partX z) :=
    ⟨hs.1,hs.2,congrArg (fun x => x.2.1) hx⟩
  obtain ⟨S,hS,h₀,h₁⟩ := mirrors hb
  obtain ⟨R,h₂⟩ := Mirror.between hz
  have he : act S R y = z := by
    ext (i|i)
    · exact congrFun h₁ i
    · exact congrFun h₂ i
  rw [law_move hS hF ho hf hy he,h₀,one_mul]

theorem sect_move (h : Center A) (P : Pt k) (w : ℝ) :
    act Submission.Lib.CliffordStationary.flip (Mirror.refl _) (sect A P w) =
    sect A (exch P) (-w) := by
  have h₁ : A (rev (coord P)) = A (coord P) := h.amp.2 _ _
  have hb : bend A (rev (coord P)) (-w) = -bend A (coord P) w := by
    unfold bend
    rw [h₁]
    simp [rev]
    ring
  have ht : T A (rev (coord P)) = -T A (coord P) := by
    unfold T
    rw [h₁]
    simp [rev]
  have hn : scaleH (-w) = scaleH w := by simp [scaleH]
  have hs (d) : shrink d (-w) = shrink d w := by simp [shrink,hn]
  have ha : axScale k (-w) = axScale k w := by simp [axScale,hn]
  ext (i|i)
  · change Submission.Lib.CliffordStationary.flipMap (partX (sect A P w)) i =
      partX (sect A (exch P) (-w)) i
    rw [flip_apply]
    simp only [sect,coord_exch,hb,ht,hs,neg_neg,hn]
    fin_cases i <;> simp [partX,swap,foot,exch,exchange]
    ring
  · change (axScale k w • axial P) i = (axScale k (-w) • axial P) i
    rw [ha]

namespace Tube
variable (C : Tube A)

theorem signed (h : Center A) (he : Width C e) (hk : 2 ≤ k)
    (hf : ∀ r t, f (r,-t) = -f (r,t)) (hu : UnitBall u) (ha : |a| < 1) (r : ℝ) :
    Signed (applyOp (C.op k e f t) r (a • u)) := by
  obtain ⟨V,hV,hr⟩ := Trace.single hk hu.1 hu.2.1
  have hF := C.level_sm (e*a) hV.1
  have ho := C.level_odd (e*a) hV.2
  have hs := Geo.sign_smul hu.2.1 a
  have hb (p : Pt k) (hp : p ∈ shell k) :=
    (he.ok _ (coord_mem hp) _ (he.bound (Geo.small_smul hu ha hp))).1
  constructor
  · intro p hp q hq h₁ h₂
    rw [C.eval h he hk hp hu.1 hr (Geo.small_smul hu ha hp),
      C.eval h he hk hq hu.1 hr (Geo.small_smul hu ha hq)]
    apply law_same hF ho hf (at_sect hk hp (hb p hp)).1
    · have hc : coord p = coord q :=
        Prod.ext (congrArg₂ (· + ·) h₁.1 h₁.2.1) (congrArg₂ (· - ·) h₁.1 h₁.2.1)
      rw [sect_frame (hb p hp),sect_frame (hb q hq),hc,hs.1 _ hp _ hq h₁ h₂]
    · rw [hs.1 _ hp _ hq h₁ h₂]
      generalize -e * (a • u) q = w
      change dot (axScale k w • axial p) (axScale k w • axial p) =
        dot (axScale k w • axial q) (axScale k w • axial q)
      rw [dot_left,dot_right,dot_left,dot_right,h₂]
  · intro p hp
    have hp' : exch p ∈ shell k := exchange_shell p hp
    change applyOp _ _ _ (exch p) = _
    rw [C.eval h he hk hp' hu.1 hr (Geo.small_smul hu ha hp'),
      C.eval h he hk hp hu.1 hr (Geo.small_smul hu ha hp),
      show (a • u) (exch p) = -(a • u) p from hs.2 p hp,mul_neg]
    rw [law_move (.inr rfl) hF ho hf (at_sect hk hp (hb p hp)).1 (sect_move h _ _),
      show Submission.Lib.CliffordStationary.flip.sign = -1 from rfl,neg_one_mul]

theorem regular (h : Center A) (he : Width C e) (hk : 2 ≤ k) (hf : ContDiff ℝ ∞ f)
    (ho : ∀ r t, f (r,-t) = -f (r,t)) (hs : Solves k f t A) : Regular (C.op k e f t) := by
  have hc := C.chart h he hk
  refine ⟨fun _ hp => (hc.coeffs hp).mono fun _ hz => hz.1,
    fun _ hp => force_sm hc hf hp,fun _ hp => hc.positive hp,
    fun _ hp => C.zero h he hk hp hs,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (continuousAt_id.abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < 1 by simp)))] with a ha
  exact fun b _ u hu => C.signed h he hk ho hu ha _

end Tube
end Submission.Obl.Clifford__stripDrivenStep
