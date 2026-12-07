import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__pic2_sectional_nonneg
import Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds
import Submission.Obl.SphereFlow__PIC2__kulkarni_nomizu_sectional
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.bw_cone_pinching`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__bw_cone_pinching`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__bw_cone_pinching/`
belong to this obligation.
-/

theorem Submission.SphereFlow.PIC2.bw_cone_pinching : ∀ n : ℕ, 4 ≤ n → (fun (alg : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (round : (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (ric : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ)) => (fun (scal : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ) => (fun (pic : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (pinched : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (b : ℝ → ℝ) => (fun (a : ℝ → ℝ) => (fun (p : ℝ → ℝ) => (fun (deform : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (cones : ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) => ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, B ≤ s → ∀ R ∈ cones s, pinched δ R) (fun s => {R | ∃ S, pic S ∧ (∀ v : Fin n → ℝ, p s * scal S / (n : ℝ) * (∑ i, v i * v i) ≤ ∑ i, ∑ j, ric S i j * v i * v j) ∧ R = deform s S})) (fun s R i j k l => R i j k l + b s * (ric R i k * (if j = l then 1 else 0) - ric R i l * (if j = k then 1 else 0) - ric R j k * (if i = l then 1 else 0) + ric R j l * (if i = k then 1 else 0)) + (2 * (a s - b s) * scal R / (n : ℝ)) * round i j k l)) (fun s => if s ≤ (1 : ℝ) / 2 then 1 - 1 / (1 + ((n : ℝ) - 2) * s ^ 2) else 1 - 4 / ((n : ℝ) - 2 + 8 * s))) (fun s => if s ≤ (1 : ℝ) / 2 then (2 * s + ((n : ℝ) - 2) * s ^ 2) / (2 * (1 + ((n : ℝ) - 2) * s ^ 2)) else s)) (fun s => if s ≤ (1 : ℝ) / 2 then s else 1 / 2)) (fun ε R => ∀ u v w z : Fin n → ℝ, ∑ i, u i * u i = 1 → ∑ i, v i * v i = 1 → ∑ i, u i * v i = 0 → ∑ i, w i * w i = 1 → ∑ i, z i * z i = 1 → ∑ i, w i * z i = 0 → ε * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * w i * z j * w k * z l) ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * u i * v j * u k * v l))) (fun R => alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) (fun R => ∑ i, ∑ j, R i j i j)) (fun R i j => ∑ k, R i k j k)) (fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) (fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) := by
  intro n hn δ hδ0 hδ1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < 1 - δ := sub_pos.mpr hδ1
  let B : ℝ := 1 + (n : ℝ) / (1 - δ)
  have hB : 1 < B := by
    dsimp [B]
    linarith [div_pos hn0 hd]
  refine ⟨B, by linarith, ?_⟩
  intro s hs R hR
  rcases hR with ⟨S, hS, _, rfl⟩
  have hhalf : ¬s ≤ (1 : ℝ) / 2 := by linarith
  have hsec := Submission.SphereFlow.PIC2.pic2_sectional_nonneg n hn S hS.2
  obtain ⟨hT, hK, hQ⟩ :=
    Submission.SphereFlow.PIC2.nonneg_sectional_trace_bounds n (by omega) S hS.1 hsec
  intro u v w z hu hv huv hw hz hwz
  have huv0 := hsec u v hu hv huv
  have hwz1 := hK w z hw hz hwz
  obtain ⟨hu0, hu1⟩ := hQ u hu
  obtain ⟨hv0, hv1⟩ := hQ v hv
  obtain ⟨hw0, hw1⟩ := hQ w hw
  obtain ⟨hz0, hz1⟩ := hQ z hz
  simp only [ite_eq_right hhalf]
  rw [Submission.SphereFlow.PIC2.kulkarni_nomizu_sectional n S
    (fun i j => ∑ k, S i k j k)
    (2 * (s - 1 / 2) * (∑ i, ∑ j, S i j i j) / (n : ℝ)) (1 / 2)
    w z hw hz hwz]
  rw [Submission.SphereFlow.PIC2.kulkarni_nomizu_sectional n S
    (fun i j => ∑ k, S i k j k)
    (2 * (s - 1 / 2) * (∑ i, ∑ j, S i j i j) / (n : ℝ)) (1 / 2)
    u v hu hv huv]
  let T : ℝ := ∑ i, ∑ j, S i j i j
  let c : ℝ := (2 * s - 1) / (n : ℝ)
  have hc : 2 ≤ (1 - δ) * c := by
    have hs' : (n : ℝ) / (1 - δ) ≤ s - 1 := by
      dsimp [B] at hs
      linarith
    have hnd : (n : ℝ) ≤ (s - 1) * (1 - δ) := (div_le_iff₀ hd).mp hs'
    change 2 ≤ (1 - δ) * ((2 * s - 1) / (n : ℝ))
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hn0).mpr
    nlinarith
  have hcδ : δ * (c + 2) ≤ c := by nlinarith
  have hTc : δ * ((c + 2) * T) ≤ c * T := by
    nlinarith [mul_le_mul_of_nonneg_right hcδ hT]
  have ha : 2 * (s - 1 / 2) * T / (n : ℝ) = c * T := by
    dsimp [c]
    ring
  change δ * ((∑ i, ∑ j, ∑ k, ∑ l, S i j k l * w i * z j * w k * z l) +
      1 / 2 * ((∑ i, ∑ j, (∑ k, S i k j k) * w i * w j) +
      (∑ i, ∑ j, (∑ k, S i k j k) * z i * z j)) +
      2 * (s - 1 / 2) * T / (n : ℝ)) ≤
    (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * u i * v j * u k * v l) +
      1 / 2 * ((∑ i, ∑ j, (∑ k, S i k j k) * u i * u j) +
      (∑ i, ∑ j, (∑ k, S i k j k) * v i * v j)) +
      2 * (s - 1 / 2) * T / (n : ℝ)
  rw [ha]
  dsimp only [T] at hTc ⊢
  nlinarith [mul_nonneg (le_of_lt hδ0) (sub_nonneg.mpr hwz1),
    mul_nonneg (le_of_lt hδ0) (sub_nonneg.mpr hw1),
    mul_nonneg (le_of_lt hδ0) (sub_nonneg.mpr hz1)]
