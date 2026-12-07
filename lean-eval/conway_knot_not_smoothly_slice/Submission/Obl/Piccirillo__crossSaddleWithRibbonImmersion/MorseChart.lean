-- Adapted from o046/x0230, commit db86b9a, Submission/Obl/Piccirillo__braidRibbonSurface/MorseChart.lean.
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.Quadratic
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.Diagonalize

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface Function Filter Set
open scoped ContDiff Topology

private theorem split_axes (e : Plane ≃L[ℝ] Plane) (z : Plane) :
    e z = z.1 • e (1,0) + z.2 • e (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

private theorem schur_ne_zero (M : Hessian) (sym : ∀ x y, M x y = M y x)
    (reg : Injective M) (e : Plane ≃L[ℝ] Plane)
    (ha : M (e (1,0)) (e (1,0)) ≠ 0) :
    let v := e (1,0)
    let w := e (0,1)
    M w w - (M v w)^2 / M v v ≠ 0 := by
  let v := e (1,0)
  let w := e (0,1)
  let a := M v v
  let b := M v w
  let c := M w w
  change c - b^2 / a ≠ 0
  intro he
  have det : c * a - b^2 = 0 := by field_simp [show a ≠ 0 from ha] at he; simpa using he
  let u := a • w - b • v
  have huv : M u v = 0 := by
    dsimp only [u]
    simp only [map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul, sym w v]
    exact sub_eq_zero.mpr (mul_comm a b)
  have huw : M u w = 0 := by
    dsimp only [u]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    change a*c - b*b = 0
    linarith only [det]
  have h0 : M u = M 0 := by
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [split_axes e x]
    simp only [map_zero, zero_apply, map_add, map_smul]
    change x.1 • M u v + x.2 • M u w = x.1 • (0:ℝ) + x.2 • (0:ℝ)
    rw [huv, huw]
  have hn := congrArg (fun z => (e.symm z).2) (reg h0)
  simp [u,w,v] at hn
  exact ha hn

/-- Plane Morse lemma with a specified negative direction. The two possible
local movies are exactly a descending disk birth and a saddle. -/
theorem morse_chart_germ {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h) {a : Plane}
    (hz : fderiv ℝ h a = 0) (hreg : Injective (fderiv ℝ (fderiv ℝ h) a))
    (hn : ∃ v : Plane, fderiv ℝ (fderiv ℝ h) a v v < 0) :
    ∃ (φ : Plane → Plane) (s : ℝ), (s = 1 ∨ s = -1) ∧ φ a = 0 ∧
      (∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ φ x) ∧ Bijective (fderiv ℝ φ a) ∧
      ∀ᶠ x in 𝓝 a, h x = h a - (φ x).1^2 + s*(φ x).2^2 := by
  obtain ⟨v, hv⟩ := hn
  have vn : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨e, he⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (show ((1,0) : Plane) ≠ 0 by simp) vn
  let w := e (0,1)
  let M (z : Plane) := quadraticPart h a (e z)
  let A (z : Plane) := M z v v
  let B (z : Plane) := (M z v w + M z w v)/2
  let C (z : Plane) := M z w w
  have sm : ContDiff ℝ ∞ M := (quadraticPart_smooth hs a).comp e.contDiff
  have pair (v w : Plane) : ContDiff ℝ ∞ (fun z => M z v w) :=
    (sm.clm_apply contDiff_const).clm_apply contDiff_const
  have sA := (pair v v).contDiffAt (x := 0)
  have sB : ContDiffAt ℝ ∞ B 0 := (((pair v w).add (pair w v)).div_const _).contDiffAt
  have sC := (pair w w).contDiffAt (x := 0)
  have M0 : M 0 = (1/2 : ℝ) • fderiv ℝ (fderiv ℝ h) a := by
    simp only [M, map_zero, quadraticPart_zero]
  have neg : A 0 < 0 := by
    dsimp only [A]
    rw [M0]
    change (1/2:ℝ) * fderiv ℝ (fderiv ℝ h) a v v < 0
    linarith
  have sym (u v : Plane) : M 0 u v = M 0 v u := by
    rw [M0]
    simp only [smul_apply, hs.contDiffAt.isSymmSndFDerivAt (x := a) (by simp) u v]
  have reg : Injective (M 0) := by
    rw [M0]
    exact (smul_right_injective (Plane →L[ℝ] ℝ) (by norm_num : (1/2 : ℝ) ≠ 0)).comp hreg
  have ns : C 0 - (B 0)^2 / A 0 ≠ 0 := by
    have h := schur_ne_zero (M 0) sym reg e (by rw [he]; exact neg.ne)
    change M 0 w w - (M 0 (e (1,0)) w)^2 / M 0 (e (1,0)) (e (1,0)) ≠ 0 at h
    dsimp only [A,B,C]
    rw [sym w v, add_self_div_two]
    simpa only [he] using h
  obtain ⟨ψ, s, sign, ψ0, sψ, dψ, nearψ, eqψ⟩ := diagonalize_near_zero_germ (A := A) (B := B) (C := C)
    sA sB sC neg ns
  let g (x : Plane) := e.symm (x-a)
  have g0 : g a = 0 := by simp [g]
  have dg : HasFDerivAt g (e.symm : Plane →L[ℝ] Plane) a := by
    simpa [g, comp_def] using! e.symm.hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a)
  have sg : ContDiff ℝ ∞ g := e.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hg : Tendsto g (𝓝 a) (𝓝 0) := g0 ▸ sg.continuous.continuousAt
  have sψ' : ContDiffAt ℝ ∞ ψ (g a) := g0 ▸ sψ
  refine ⟨ψ ∘ g, s, sign, by simp [g0,ψ0], ?_, ?_, ?_⟩
  · filter_upwards [hg.eventually nearψ] with x hx
    exact (hx (pair v v).contDiffAt (((pair v w).add (pair w v)).div_const _).contDiffAt
      (pair w w).contDiffAt).comp x sg.contDiffAt
  · rw [fderiv_comp _ (sψ'.differentiableAt (by decide)) dg.differentiableAt, g0, dg.fderiv]
    exact dψ.comp e.symm.bijective
  filter_upwards [hg.eventually eqψ] with x hx
  let z := g x
  have ez : e z = x-a := e.apply_symm_apply _
  have split : e z = z.1 • v + z.2 • w := by simpa [he,w] using split_axes e z
  have hval := quadraticPart_eval hs a (e z)
  rw [hz, zero_apply, sub_zero, ez, add_sub_cancel] at hval
  rw [← ez] at hval
  change h x - h a = M z (e z) (e z) at hval
  rw [split] at hval
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul] at hval
  change A z * z.1^2 + 2*B z*z.1*z.2 + C z * z.2^2 = -(ψ z).1^2 + s*(ψ z).2^2 at hx
  change h x = h a - (ψ z).1^2 + s*(ψ z).2^2
  dsimp only [A,B,C] at hx
  linarith only [hval, hx]

theorem morse_chart {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h) {a : Plane}
    (hz : fderiv ℝ h a = 0) (hreg : Injective (fderiv ℝ (fderiv ℝ h) a))
    (hn : ∃ v : Plane, fderiv ℝ (fderiv ℝ h) a v v < 0) :
    ∃ (φ : Plane → Plane) (s : ℝ), (s = 1 ∨ s = -1) ∧ φ a = 0 ∧
      ContDiffAt ℝ ∞ φ a ∧ Bijective (fderiv ℝ φ a) ∧
      ∀ᶠ x in 𝓝 a, h x = h a - (φ x).1^2 + s*(φ x).2^2 := by
  obtain ⟨φ,s,sign,zero,smooth,regular,form⟩ := morse_chart_germ hs hz hreg hn
  exact ⟨φ,s,sign,zero,smooth.self_of_nhds,regular,form⟩

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
