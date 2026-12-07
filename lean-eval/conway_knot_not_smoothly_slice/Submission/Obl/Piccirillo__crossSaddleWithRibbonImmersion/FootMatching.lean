-- Adapted from o046/x0235, commit e16d62d, Submission/Obl/Piccirillo__braidRibbonSurface/FootMatching.lean.
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.FootMotion
import Submission.Lib.MarkedSuperlevels

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open LeanEval.KnotTheory Set Filter Function Topology
open Submission.Lib.RibbonSurface Submission.Lib.MarkedSuperlevels
open scoped ContDiff Topology Manifold

/-- Retract onto the marked regular level near a foot. The derivative fixes
every tangent vector of that level and the retraction fixes all its marks. -/
private theorem level_retraction {h : Plane → ℝ} (smooth : ContDiff ℝ ∞ h)
    {p : Plane} (reg : fderiv ℝ h p ≠ 0) {M : Set Plane}
    (level : ∀ x ∈ M, h x = h p) (whole : ∀ᶠ x in 𝓝 p, h x = h p → x ∈ M) :
    ∃ π : Plane → Plane, ContDiff ℝ ∞ π ∧ EqOn π id M ∧ π p = p ∧
      (∀ᶠ x in 𝓝 p, π x ∈ M) ∧ ∀ v, fderiv ℝ h p v = 0 → fderiv ℝ π p v = v := by
  obtain ⟨P,sP,start,_,shift⟩ := compact_height_shift smooth (isCompact_singleton (x := p))
    (by simpa using reg)
  let k (x : Plane) := h p - h x
  let π (x : Plane) := P (k x,x)
  have sk : ContDiff ℝ ∞ k := contDiff_const.sub smooth
  have sπ : ContDiff ℝ ∞ π := sP.comp (sk.prodMk contDiff_id)
  have pp : π p = p := by simp [π,k,start]
  have kp : k p = 0 := sub_self _
  have levelπ : ∀ᶠ x in 𝓝 p, h (π x) = h p := by
    have near := (sk.continuous.prodMk continuous_id).continuousAt (x := p)
    have sh := shift p rfl
    rw [← kp] at sh
    filter_upwards [near.eventually sh] with x hx
    change h (P (k x,x)) = h p
    change h (P (k x,x)) = h x + k x at hx
    rw [hx]
    dsimp [k]
    abel
  refine ⟨π,sπ,fun x hx => by simp [π,k,level x hx,start], pp, ?_, ?_⟩
  · have near := sπ.continuous.continuousAt (x := p)
    have whole' : ∀ᶠ x in 𝓝 (π p), h x = h p → x ∈ M := by rwa [pp]
    exact ((near.eventually whole').and levelπ).mono fun x hx => hx.1 hx.2
  · intro v hv
    have dp := ((sP.differentiable (by decide) (k p,p)).hasFDerivAt.comp (f := fun x => (k x,x)) p
      (((hasFDerivAt_const (h p) p).sub (smooth.differentiable (by decide) p).hasFDerivAt).prodMk
        (hasFDerivAt_id p))).fderiv
    have dk : fderiv ℝ π p v = fderiv ℝ P (0,p) (0,v) := by
      rw [show fderiv ℝ π p = _ from dp]
      simp [hv,kp]
    have d0 := ((sP.differentiable (by decide) (0,p)).hasFDerivAt.comp p
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) p)).fderiv
    have eq : (P ∘ fun x => ((0:ℝ),x)) = id := funext start
    rw [eq, fderiv_id] at d0
    exact dk.trans (congrArg (fun A : Plane →L[ℝ] Plane => A v) d0.symm)

private theorem sheet_to_normal {M : Set Plane} (cM : IsCompact M) {p : Plane} (hp : p ∈ M)
    {π : Plane → Plane} {A : Plane → R3} (sA : ContDiff ℝ ∞ A) (jA : InjOn A M)
    (rA : Injective (fderiv ℝ A p)) {n : R3} (normal : n ∉ LinearMap.range (fderiv ℝ A p).toLinearMap)
    {k : Plane → ℝ} (sk : ContDiff ℝ ∞ k) (zero : ∀ x ∈ M, k x = 0)
    (sπ : ContDiff ℝ ∞ π) (fixπ : EqOn π id M)
    (tangent : ∀ v, fderiv ℝ k p v = 0 → fderiv ℝ π p v = v)
    {O : Set R3} (oO : IsOpen O) (room : A p ∈ O) :
    ∃ e : R3 ≃ₘ[ℝ] R3, EqOn e id (A '' M ∪ Oᶜ) ∧
      e ∘ A =ᶠ[𝓝 p] fun x => A (π x) + k x • n := by
  let F (t : ℝ) (x : Plane) := (1-t) • A x + t • (A (π x) + k x • n)
  have sm : ContDiff ℝ ∞ (uncurry F) := ((contDiff_const.sub contDiff_fst).smul
    (sA.comp contDiff_snd)).add (contDiff_fst.smul
      (((sA.comp sπ).comp contDiff_snd).add ((sk.comp contDiff_snd).smul contDiff_const)))
  have init : F 0 = A := by funext x; simp [F]
  have ends : F 1 = fun x => A (π x) + k x • n := by funext x; simp [F]
  rw [← ends, ← init]
  apply foot_motion cM hp sm (init ▸ jA) _ _ oO (init ▸ room)
  · intro t _ x hx
    simp [F,fixπ hx, zero x hx, sub_smul]
  · intro t ht
    let L := fderiv ℝ A p
    let D := fderiv ℝ π p
    let h := fderiv ℝ k p
    have der (w : Plane) : fderiv ℝ (F t) p w =
        (1-t) • L w + t • (L (D w) + h w • n) := by
      have df := (sA.differentiable (by decide) p).hasFDerivAt
      have dg := (sA.differentiable (by decide) (π p)).hasFDerivAt.comp p
        (sπ.differentiable (by decide) p).hasFDerivAt
      have d := ((df.const_smul (1-t)).add ((dg.add
        ((sk.differentiable (by decide) p).hasFDerivAt.smul_const n)).const_smul t)).fderiv
      rw [show fderiv ℝ (F t) p = _ from d]
      simp [L,D,h,fixπ hp]
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    change fderiv ℝ (F t) p w = 0 at hw
    rw [der] at hw
    by_cases tz : t = 0
    · simp only [tz, sub_zero, one_smul, zero_smul, add_zero] at hw
      exact rA (hw.trans (L.map_zero).symm)
    have inRange : (t * h w) • n ∈ LinearMap.range L.toLinearMap := by
      refine ⟨-((1-t) • w + t • D w), ?_⟩
      change L (-((1-t) • w + t • D w)) = (t * h w) • n
      rw [map_neg,map_add,map_smul,map_smul,← smul_smul]
      rw [smul_add,← add_assoc] at hw
      exact neg_eq_of_add_eq_zero_right hw
    have hz : h w = 0 := by
      by_contra ne
      exact normal (((LinearMap.range L.toLinearMap).smul_mem_iff (mul_ne_zero tz ne)).mp inRange)
    rw [tangent w hz,hz,zero_smul,add_zero,← add_smul,sub_add_cancel,one_smul] at hw
    exact rA (hw.trans (L.map_zero).symm)

/-- Two immersed oriented sheet germs at a regular marked level can be
matched in their given parameters by a spatial diffeomorphism. It fixes the
entire marked level and is supported within any prescribed open room about
the foot. -/
theorem match_foot_germs {M : Set Plane} (compact : IsCompact M) {p : Plane} (hp : p ∈ M)
    {f g : Plane → R3} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (jf : InjOn f M) (agree : EqOn f g M)
    (df : Injective (fderiv ℝ f p)) (dg : Injective (fderiv ℝ g p))
    {h : Plane → ℝ} (sh : ContDiff ℝ ∞ h) (regular : fderiv ℝ h p ≠ 0)
    (level : ∀ x ∈ M, h x = h p) (whole : ∀ᶠ x in 𝓝 p, h x = h p → x ∈ M)
    {O : Set R3} (oO : IsOpen O) (room : f p ∈ O) :
    ∃ e : R3 ≃ₘ[ℝ] R3, EqOn e id (f '' M ∪ Oᶜ) ∧ e ∘ f =ᶠ[𝓝 p] g := by
  obtain ⟨π,sπ,fixπ,_,into,tang⟩ := level_retraction sh regular level whole
  let k (x : Plane) := h x - h p
  have sk : ContDiff ℝ ∞ k := sh.sub contDiff_const
  have dk : fderiv ℝ k p = fderiv ℝ h p := ((sh.differentiable (by decide) p).hasFDerivAt.sub_const _).fderiv
  have zero : ∀ x ∈ M, k x = 0 := fun x hx => sub_eq_zero.mpr (level x hx)
  have tang : ∀ w, fderiv ℝ k p w = 0 → fderiv ℝ π p w = w := dk ▸ tang
  let ranges (b : Bool) : Submodule ℝ R3 := LinearMap.range ((if b then fderiv ℝ f p else fderiv ℝ g p).toLinearMap)
  have proper (b) : ranges b ≠ ⊤ := by
    intro ht
    have d := LinearMap.finrank_le_finrank_of_surjective (LinearMap.range_eq_top.mp ht)
    simp [Plane,Module.finrank_prod] at d
  obtain ⟨n,good⟩ := Submodule.exists_forall_notMem_of_forall_ne_top ranges proper
  obtain ⟨e,ef,fe⟩ := sheet_to_normal compact hp sf jf df (good true) sk zero sπ fixπ tang oO room
  have jg : InjOn g M := jf.congr agree
  obtain ⟨d,ed,gd⟩ := sheet_to_normal compact hp sg jg dg (good false) sk zero sπ fixπ tang oO (agree hp ▸ room)
  rw [← agree.image_eq] at ed
  refine ⟨e.trans d.symm,fun y hy => (congrArg d.symm (ef hy)).trans (d.symm_apply_eq.mpr (ed hy).symm),?_⟩
  filter_upwards [fe,gd,into] with x hx hy hm
  apply d.symm_apply_eq.mpr
  exact hx.trans ((congrArg (· + k x • n) (agree hm)).trans hy.symm)

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
