import Submission.Obl.SphereFlow__PIC__null_second_variation.Basic

/-!
# Second-order expansions with continuous remainder

`Exp2 φ c0 c1 c2` says `φ s = c0 + c1 s + c2 s² + s³ ρ s` for a continuous `ρ`. The class of such
functions is closed under sums and products, which gives the second-order expansion of the
isotropic expression along a curve of frames. A nonnegative function vanishing at `0` has a
nonnegative second coefficient.
-/

namespace Submission.Obl.SphereFlow__PIC__null_second_variation

open Finset Filter Topology

variable {n : ℕ}

/-- Second-order expansion at `0` with a continuous remainder. -/
def Exp2 (φ : ℝ → ℝ) (c0 c1 c2 : ℝ) : Prop :=
  ∃ ρ : ℝ → ℝ, Continuous ρ ∧ ∀ s, φ s = c0 + c1 * s + c2 * s ^ 2 + s ^ 3 * ρ s

namespace Exp2

lemma congr {φ ψ : ℝ → ℝ} {a b c a' b' c' : ℝ} (h : Exp2 φ a b c) (hφ : ∀ s, φ s = ψ s)
    (ha : a = a') (hb : b = b') (hc : c = c') : Exp2 ψ a' b' c' := by
  obtain ⟨ρ, hρc, hρ⟩ := h
  exact ⟨ρ, hρc, fun s => by rw [← hφ, hρ, ha, hb, hc]⟩

lemma const (c : ℝ) : Exp2 (fun _ => c) c 0 0 :=
  ⟨fun _ => 0, continuous_const, fun s => by ring⟩

lemma add {φ ψ : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (hφ : Exp2 φ a0 a1 a2) (hψ : Exp2 ψ b0 b1 b2) :
    Exp2 (fun s => φ s + ψ s) (a0 + b0) (a1 + b1) (a2 + b2) := by
  obtain ⟨ρ, hρc, hρ⟩ := hφ
  obtain ⟨σ, hσc, hσ⟩ := hψ
  exact ⟨fun s => ρ s + σ s, hρc.add hσc, fun s => by simp only [hρ, hσ]; ring⟩

lemma sub {φ ψ : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (hφ : Exp2 φ a0 a1 a2) (hψ : Exp2 ψ b0 b1 b2) :
    Exp2 (fun s => φ s - ψ s) (a0 - b0) (a1 - b1) (a2 - b2) := by
  obtain ⟨ρ, hρc, hρ⟩ := hφ
  obtain ⟨σ, hσc, hσ⟩ := hψ
  exact ⟨fun s => ρ s - σ s, hρc.sub hσc, fun s => by simp only [hρ, hσ]; ring⟩

lemma const_mul {φ : ℝ → ℝ} {a0 a1 a2 : ℝ} (c : ℝ) (hφ : Exp2 φ a0 a1 a2) :
    Exp2 (fun s => c * φ s) (c * a0) (c * a1) (c * a2) := by
  obtain ⟨ρ, hρc, hρ⟩ := hφ
  exact ⟨fun s => c * ρ s, continuous_const.mul hρc, fun s => by simp only [hρ]; ring⟩

lemma mul {φ ψ : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (hφ : Exp2 φ a0 a1 a2) (hψ : Exp2 ψ b0 b1 b2) :
    Exp2 (fun s => φ s * ψ s) (a0 * b0) (a1 * b0 + a0 * b1) (a2 * b0 + a1 * b1 + a0 * b2) := by
  obtain ⟨ρ, hρc, hρ⟩ := hφ
  obtain ⟨σ, hσc, hσ⟩ := hψ
  refine ⟨fun s => a2 * b1 + a1 * b2 + a2 * b2 * s + ρ s * (b0 + b1 * s + b2 * s ^ 2) +
    σ s * (a0 + a1 * s + a2 * s ^ 2) + s ^ 3 * ρ s * σ s, by fun_prop, fun s => ?_⟩
  simp only [hρ, hσ]; ring

lemma sum {ι : Type*} [Fintype ι] {φ : ι → ℝ → ℝ} {a b c : ι → ℝ}
    (h : ∀ i, Exp2 (φ i) (a i) (b i) (c i)) :
    Exp2 (fun s => ∑ i, φ i s) (∑ i, a i) (∑ i, b i) (∑ i, c i) := by
  choose ρ hρc hρ using h
  refine ⟨fun s => ∑ i, ρ i s, continuous_finsetSum _ fun i _ => hρc i, fun s => ?_⟩
  simp only [hρ, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

/-- A nonnegative function with vanishing constant term has a nonnegative second coefficient. -/
lemma nonneg_c2 {φ : ℝ → ℝ} {c1 c2 : ℝ} (h : Exp2 φ 0 c1 c2) (hφ : ∀ s, 0 ≤ φ s) :
    0 ≤ c2 := by
  obtain ⟨ρ, hρc, hρ⟩ := h
  have key : ∀ s, 0 < s → 0 ≤ 2 * c2 + s * (ρ s - ρ (-s)) := by
    intro s hs
    have h1 := hφ s
    have h2 := hφ (-s)
    rw [hρ] at h1 h2
    have hs2 : 0 < s ^ 2 := by positivity
    have : 0 ≤ s ^ 2 * (2 * c2 + s * (ρ s - ρ (-s))) := by nlinarith
    by_contra hneg
    nlinarith [mul_neg_of_pos_of_neg hs2 (lt_of_not_ge hneg)]
  have hcont : Continuous fun s : ℝ => 2 * c2 + s * (ρ s - ρ (-s)) := by fun_prop
  have tend : Tendsto (fun s : ℝ => 2 * c2 + s * (ρ s - ρ (-s))) (𝓝[>] 0) (𝓝 (2 * c2)) := by
    have := hcont.tendsto 0
    simp only [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto tend (eventually_nhdsWithin_of_forall fun s hs => key s hs)
  linarith

end Exp2

/-- Merge four nested sums and compare termwise. -/
lemma sum4_congr {f g : Fin n → Fin n → Fin n → Fin n → ℝ} (h : ∀ i j k l, f i j k l = g i j k l) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, g i j k l :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => h i j k l

/-- Second-order expansion of a four-tensor evaluated along four curves of vectors. -/
lemma Exp2.Rm_rule (R : Fin n → Fin n → Fin n → Fin n → ℝ) {X1 X2 X3 X4 : ℝ → Fin n → ℝ}
    {a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin n → ℝ}
    (h1 : ∀ i, Exp2 (fun s => X1 s i) (a1 i) (b1 i) (c1 i))
    (h2 : ∀ i, Exp2 (fun s => X2 s i) (a2 i) (b2 i) (c2 i))
    (h3 : ∀ i, Exp2 (fun s => X3 s i) (a3 i) (b3 i) (c3 i))
    (h4 : ∀ i, Exp2 (fun s => X4 s i) (a4 i) (b4 i) (c4 i)) :
    Exp2 (fun s => Rm R (X1 s) (X2 s) (X3 s) (X4 s)) (Rm R a1 a2 a3 a4)
      (D1t R a1 a2 a3 a4 b1 b2 b3 b4) (D1t R a1 a2 a3 a4 c1 c2 c3 c4 + Q2t R a1 a2 a3 a4 b1 b2 b3 b4) := by
  have H := Exp2.sum fun i => Exp2.sum fun j => Exp2.sum fun k => Exp2.sum fun l =>
    ((((Exp2.const (R i j k l)).mul (h1 i)).mul (h2 j)).mul (h3 k)).mul (h4 l)
  refine H.congr (fun s => rfl) ?_ ?_ ?_
  · exact sum4_congr fun i j k l => by ring
  · simp only [D1t, Rm, ← Finset.sum_add_distrib]
    exact sum4_congr fun i j k l => by ring
  · simp only [D1t, Q2t, Rm, ← Finset.sum_add_distrib]
    exact sum4_congr fun i j k l => by ring

/-- Second-order expansion of the isotropic expression along a curve of four-frames. -/
lemma Exp2.isoF_rule (R : Fin n → Fin n → Fin n → Fin n → ℝ) {X : ℝ → Fin 4 → Fin n → ℝ}
    {x y z : Fin 4 → Fin n → ℝ} (h : ∀ a i, Exp2 (fun s => X s a i) (x a i) (y a i) (z a i)) :
    Exp2 (fun s => isoF R (X s)) (isoF R x) (Df R x y) (Df R x z + Q2 R x y) := by
  have h0202 := Exp2.Rm_rule R (h 0) (h 2) (h 0) (h 2)
  have h0303 := Exp2.Rm_rule R (h 0) (h 3) (h 0) (h 3)
  have h1212 := Exp2.Rm_rule R (h 1) (h 2) (h 1) (h 2)
  have h1313 := Exp2.Rm_rule R (h 1) (h 3) (h 1) (h 3)
  have h0123 := Exp2.Rm_rule R (h 0) (h 1) (h 2) (h 3)
  refine ((((h0202.add h0303).add h1212).add h1313).sub (h0123.const_mul 2)).congr
    (fun s => rfl) rfl ?_ ?_
  · simp only [Df]
  · simp only [Df, Q2]; ring

end Submission.Obl.SphereFlow__PIC__null_second_variation
