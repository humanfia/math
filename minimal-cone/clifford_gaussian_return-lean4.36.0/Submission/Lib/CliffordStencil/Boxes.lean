import Submission.Lib.CliffordStencil.Mesh

/-! # Constant trial boxes from additive tolerances -/

open Set Filter
open CliffordGaussianReturn hiding disk
open Submission.Lib.CliffordProfile Submission.Lib.CliffordPolynomial
open Submission.Lib.CliffordJets Submission.Lib.CliffordCollocation
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

namespace Submission.Lib.CliffordStencil

variable {δ C K : ℝ} {b : Estimates} {N n : ℕ} {P : ℕ → X → ℝ}

/-- Use only the rows certified to be off the level. -/
theorem constant_box (hP : Control b N n P)
    (hp : ∀ k, N ≤ k → k ≤ n → Pin δ n (P k))
    (S : Finset X) (hs : ∀ u ∈ S, dot u u < 1)
    (hg : ∀ k, N ≤ k → k ≤ n → ∀ y ∈ disk, ∃ u ∈ S, ‖u - y‖ ≤ error n ∧
      0 < |P k u| ∧ good δ C 0 (scale k) (P k) u) :
    HasBox δ C b N n := by
  classical
  let J := (↥(Finset.Icc N n)) × ↥S
  let I := {j : J // 0 < |P j.1 j.2| ∧ good δ C 0 (scale j.1) (P j.1) j.2}
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let k (i : Fin m) := (e i).val.1.val
  let u (i : Fin m) := (e i).val.2.val
  let c (i : Fin m) := equation (scale (k i)) (lift (P (k i))) (embed (u i)) / P (k i) (u i)
  have hi (i : Fin m) : 0 < |P (k i) (u i)| ∧
      good δ C 0 (scale (k i)) (P (k i)) (u i) := (e i).property
  let V : ℕ → Fin m → X → ℝ := 0
  have ht (z : Cube m) : trial P V z = P := by
    funext j x
    delta trial
    simp [V]
  refine ⟨m,m,P,V,k,u,c,LinearMap.id, Function.injective_id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hk := Finset.mem_Icc.mp (e i).val.1.property
    refine ⟨hk.1,hk.2,hs _ (e i).val.2.property, ?_⟩
    rw [show c i = _ from rfl, abs_div, div_le_iff₀ (hi i).1]
    simpa only [add_zero] using (hi i).2.2.2
  · intro a ha ha' y hy
    obtain ⟨x,hx,hxy,hx',hgood⟩ := hg a ha ha' y hy
    let j : I := ⟨(⟨a,Finset.mem_Icc.mpr ⟨ha,ha'⟩⟩,⟨x,hx⟩),hx',hgood⟩
    refine ⟨e.symm j, ?_⟩
    simp only [k, u, Equiv.apply_symm_apply]
    exact ⟨rfl,hxy⟩
  · intro z; rw [ht]; exact hP
  · intro z; rw [ht]; exact hp
  · intro z i
    rw [ht]
    have he : 0 ≤ error n := by delta error; positivity
    have h := (hi i).2
    exact ⟨h.1.trans (by gcongr), h.2.1.trans (by gcongr)⟩
  · intro z i
    rw [ht]
    have hd : defects k u c P i = 0 := sub_eq_zero.mpr
      (div_mul_cancel₀ _ (abs_pos.mp (hi i).1)).symm
    change (_ → defects k u c P i ≤ 0) ∧ (_ → 0 ≤ defects k u c P i)
    exact ⟨fun _ => hd.le, fun _ => hd.ge⟩

/-- The only nonlinear inequalities on the sections are checked at
prescribed interior points. They allow an additive error K/(n+1). -/
def Tests (δ C K : ℝ) (b : Estimates) (N n : ℕ) (S : Finset X) : Prop :=
  ∃ P : ℕ → X → ℝ, Control b N n P ∧ ∀ k, N ≤ k → k ≤ n →
    Pin δ n (P k) ∧ ∀ u ∈ S, good δ C (K * error n) (scale k) (P k) u

theorem absorb {r d l : ℝ} {f : X → ℝ} {u : X} (hd : 0 < d) (hk : 0 ≤ K)
    (h : d*r < |f u|) (hg : good δ C (K*r) l f u) :
    good δ (C + K/d) 0 l f u := by
  have he : C * |f u| + K*r ≤ (C + K/d) * |f u| + 0 := by
    rw [add_mul, add_zero, div_mul_eq_mul_div, add_le_add_iff_left, le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left h.le hk]
  exact ⟨hg.1.trans (by gcongr), hg.2.1.trans (by gcongr), hg.2.2.trans he⟩

theorem of_tests (hδ : 0 < δ) (hc : 0 ≤ C) (hk : 0 ≤ K) (b : Estimates) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, K * error n ≤ δ/2 →
      ∃ S : Finset X, (∀ x ∈ S, dot x x < 1) ∧
        ∀ N : ℕ, Tests δ C K b N n S → HasBox δ L b N n := by
  obtain ⟨d,hd,hm⟩ := linear_mesh (K := K) hδ hc (b.full 2)
  refine ⟨C + K/d, by positivity, fun n hn => ?_⟩
  have he : 0 < error n := by delta error; positivity
  have he' : error n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  obtain ⟨S,hS,h⟩ := hm (error n) he he' hn
  refine ⟨S,hS,fun N ⟨P,hP,hg⟩ => constant_box hP (fun k h₁ h₂ =>
    (hg k h₁ h₂).1) S hS ?_⟩
  intro k h₁ h₂ y hy
  obtain ⟨_,hs⟩ := hP.signed k h₁ h₂
  have hx := (hg k h₁ h₂).2
  obtain ⟨u,hu,hu',hv⟩ := h _ _ (signed_smooth hs)
    (hP.low k h₁ h₂ 2 (by decide)) hx y hy
  exact ⟨u,hu,hu',(mul_pos hd he).trans hv,absorb hd hk hv (hx u hu)⟩

theorem restrict_tests {S : Finset X} {N' : ℕ} (hle : N ≤ N')
    (ht : Tests δ C K b N n S) : Tests δ C K b N' n S := by
  obtain ⟨P,h,g⟩ := ht
  refine ⟨P,⟨?_,?_,?_,h.diagonal,?_,?_⟩,?_⟩
  · exact fun k hk => h.signed k (hle.trans hk)
  · exact fun k hk => h.low k (hle.trans hk)
  · exact fun k hk => h.high k (hle.trans hk)
  · exact fun k hk => h.inside k (hle.trans hk)
  · exact fun k hk => h.close k (hle.trans hk)
  · exact fun k hk => g k (hle.trans hk)

/-- A sufficient criterion for the simultaneous collocation boxes. All
tolerances may have the same order as the prescribed mesh size. -/
theorem boxes (hδ : 0 < δ) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (ht : ∀ᶠ n in atTop, ∀ S : Finset X, (∀ x ∈ S, dot x x < 1) → Tests δ C K b N n S) :
    ∃ (N' : ℕ) (δ' L : ℝ) (b' : Estimates), 2 ≤ N' ∧ 0 < δ' ∧ 0 ≤ L ∧
      ∀ n ≥ N', HasBox δ' L b' N' n := by
  obtain ⟨L,hL,hm⟩ := of_tests hδ hc hk b
  have he : Tendsto error atTop (𝓝 0) := by
    delta error
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have he' : ∀ᶠ n in atTop, K * error n < δ/2 :=
    (he.const_mul K).eventually (gt_mem_nhds (by rw [mul_zero]; exact half_pos hδ))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (ht.and he')
  let M := max 2 (max N J)
  refine ⟨M,δ,L,b,le_max_left _ _,hδ,hL,fun n hn => ?_⟩
  obtain ⟨ht',he''⟩ := hJ n ((le_max_right N J).trans ((le_max_right 2 _).trans hn))
  obtain ⟨S,hS,h⟩ := hm n he''.le
  exact h M (restrict_tests ((le_max_left _ _).trans (le_max_right _ _)) (ht' S hS))

end Submission.Lib.CliffordStencil
