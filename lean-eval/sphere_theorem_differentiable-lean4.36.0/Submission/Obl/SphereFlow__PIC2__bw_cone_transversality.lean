import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
import Submission.Obl.SphereFlow__PIC2__pic2_invariance_tangency
import Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain
import Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain
import Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler

set_option linter.unusedVariables false

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_transversality

noncomputable abbrev alg (n : ℕ) : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop :=
  fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0

noncomputable abbrev round (n : ℕ) : (Fin n → Fin n → Fin n → Fin n → ℝ) :=
  fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0)

noncomputable abbrev ric (n : ℕ) : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) :=
  fun R i j => ∑ k, R i k j k

noncomputable abbrev scal (n : ℕ) : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ :=
  fun R => ∑ i, ∑ j, R i j i j

noncomputable abbrev Q (n : ℕ) : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ) :=
  fun R i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)

noncomputable abbrev frame (n : ℕ) : (Fin 4 → Fin n → ℝ) → Prop :=
  fun e => ∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0

noncomputable abbrev test (n : ℕ) : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin 4 → Fin n → ℝ) → ℝ → ℝ → ℝ :=
  fun R e a b => (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l)

noncomputable abbrev pic (n : ℕ) : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop :=
  let alg := alg n
  let frame := frame n
  let test := test n
  fun R => alg R ∧ ∀ e : (Fin 4 → Fin n → ℝ), frame e → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ test R e a b

noncomputable abbrev inv (n : ℕ) : Set (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop :=
  let Q := Q n
  fun F => ∀ (R : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ)) (T : ℝ), R 0 ∈ F → (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (Q (R t)) (Set.Icc 0 T) t) → ∀ t ∈ Set.Icc 0 T, R t ∈ F

noncomputable abbrev b (n : ℕ) : ℝ → ℝ :=
  fun s => if s ≤ (1 : ℝ) / 2 then s else 1 / 2

noncomputable abbrev a (n : ℕ) : ℝ → ℝ :=
  fun s => if s ≤ (1 : ℝ) / 2 then (2 * s + ((n : ℝ) - 2) * s ^ 2) / (2 * (1 + ((n : ℝ) - 2) * s ^ 2)) else s

noncomputable abbrev p (n : ℕ) : ℝ → ℝ :=
  fun s => if s ≤ (1 : ℝ) / 2 then 1 - 1 / (1 + ((n : ℝ) - 2) * s ^ 2) else 1 - 4 / ((n : ℝ) - 2 + 8 * s)

noncomputable abbrev kn (n : ℕ) : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ) :=
  let ric := ric n
  fun R i j k l => ric R i k * (if j = l then 1 else 0) - ric R i l * (if j = k then 1 else 0) - ric R j k * (if i = l then 1 else 0) + ric R j l * (if i = k then 1 else 0)

noncomputable abbrev deform (n : ℕ) : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ) :=
  let round := round n
  let scal := scal n
  let b := b n
  let a := a n
  let kn := kn n
  fun s R i j k l => R i j k l + b s * kn R i j k l + (2 * (a s - b s) * scal R / (n : ℝ)) * round i j k l

noncomputable abbrev undo (n : ℕ) : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ) :=
  let round := round n
  let scal := scal n
  let b := b n
  let a := a n
  let kn := kn n
  fun s R i j k l => R i j k l - (b s / (1 + ((n : ℝ) - 2) * b s)) * kn R i j k l + (2 * (b s / (1 + ((n : ℝ) - 2) * b s) - a s / (1 + 2 * ((n : ℝ) - 1) * a s)) * scal R / (n : ℝ)) * round i j k l

noncomputable abbrev X (n : ℕ) : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ) :=
  let Q := Q n
  let deform := deform n
  let undo := undo n
  fun s R => undo s (Q (deform s R))

noncomputable abbrev gap (n : ℕ) : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
  let ric := ric n
  let scal := scal n
  let p := p n
  fun s R v => (∑ i, ∑ j, ric R i j * v i * v j) - p s * scal R / (n : ℝ) * (∑ i, v i * v i)

noncomputable abbrev pinch (n : ℕ) : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop :=
  let ric := ric n
  let scal := scal n
  let p := p n
  fun s R => ∀ v : (Fin n → ℝ), p s * scal R / (n : ℝ) * (∑ i, v i * v i) ≤ ∑ i, ∑ j, ric R i j * v i * v j

noncomputable abbrev cones (n : ℕ) : ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ) :=
  let pic := pic n
  let deform := deform n
  let pinch := pinch n
  fun s => {R | ∃ S, pic S ∧ pinch s S ∧ R = deform s S}

noncomputable abbrev linearFacts (n : ℕ) : Prop :=
  let alg := alg n
  let Q := Q n
  let deform := deform n
  let undo := undo n
  (∀ s : ℝ, 0 < s → ∀ R : (Fin n → Fin n → Fin n → Fin n → ℝ), alg R → alg (deform s R) ∧ alg (undo s R) ∧ undo s (deform s R) = R ∧ deform s (undo s R) = R) ∧ (∀ R : (Fin n → Fin n → Fin n → Fin n → ℝ), alg R → alg (Q R)) ∧ ContinuousOn (fun z : ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ) => deform z.1 z.2) (Set.prod (Set.Ioi 0) Set.univ) ∧ ContinuousOn (fun z : ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ) => undo z.1 z.2) (Set.prod (Set.Ioi 0) Set.univ)

noncomputable abbrev tangency (n : ℕ) : Prop :=
  let Q := Q n
  let frame := frame n
  let test := test n
  let pic := pic n
  ∀ R : (Fin n → Fin n → Fin n → Fin n → ℝ), pic R → ∀ e : (Fin 4 → Fin n → ℝ), frame e → ∀ x y : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → y ∈ Set.Icc (-1 : ℝ) 1 → test R e x y = 0 → 0 ≤ test (Q R) e x y

noncomputable abbrev defectGain (n : ℕ) : Prop :=
  let Q := Q n
  let frame := frame n
  let test := test n
  let pic := pic n
  let X := X n
  let pinch := pinch n
  ∀ s : ℝ, 0 < s → ∀ R : (Fin n → Fin n → Fin n → Fin n → ℝ), pic R → pinch s R → R ≠ 0 → ∀ e : (Fin 4 → Fin n → ℝ), frame e → ∀ x y : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → y ∈ Set.Icc (-1 : ℝ) 1 → test (Q R) e x y < test (X s R) e x y

noncomputable abbrev ricciGain (n : ℕ) : Prop :=
  let pic := pic n
  let X := X n
  let gap := gap n
  let pinch := pinch n
  ∀ s : ℝ, 0 < s → ∀ R : (Fin n → Fin n → Fin n → Fin n → ℝ), pic R → pinch s R → R ≠ 0 → ∀ v : (Fin n → ℝ), (∑ i, v i * v i) = 1 → gap s R v = 0 → 0 < gap s (X s R) v

noncomputable abbrev activePIC (n : ℕ) : Prop :=
  let frame := frame n
  let test := test n
  let pic := pic n
  let X := X n
  let pinch := pinch n
  ∀ s : ℝ, 0 < s → ∀ R : (Fin n → Fin n → Fin n → Fin n → ℝ), pic R → pinch s R → R ≠ 0 → ∀ e : (Fin 4 → Fin n → ℝ), frame e → ∀ x y : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → y ∈ Set.Icc (-1 : ℝ) 1 → test R e x y = 0 → 0 < test (X s R) e x y

noncomputable abbrev euler (n : ℕ) : Prop :=
  let alg := alg n
  let Q := Q n
  let cones := cones n
  ∀ α β : ℝ, 0 < α → α ≤ β → ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ s ∈ Set.Icc α β, ∀ R ∈ cones s, ‖R‖ = 1 → ∀ t ∈ Set.Ioc 0 τ, ∀ S : (Fin n → Fin n → Fin n → Fin n → ℝ), alg S → ‖S - (R + t • Q R)‖ ≤ c * t → S ∈ cones s

end Submission.Obl.SphereFlow__PIC2__bw_cone_transversality

open Submission.Obl.SphereFlow__PIC2__bw_cone_transversality in
theorem Submission.SphereFlow.PIC2.bw_cone_transversality : ∀ n : ℕ, 4 ≤ n → (fun (alg : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (round : (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (ric : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ)) => (fun (scal : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ) => (fun (Q : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (pic : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (inv : Set (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (euler : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop) => (fun (b : ℝ → ℝ) => (fun (a : ℝ → ℝ) => (fun (p : ℝ → ℝ) => (fun (deform : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (cones : ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) => inv {R | pic R} → euler cones) (fun s => {R | ∃ S, pic S ∧ (∀ v : Fin n → ℝ, p s * scal S / (n : ℝ) * (∑ i, v i * v i) ≤ ∑ i, ∑ j, ric S i j * v i * v j) ∧ R = deform s S})) (fun s R i j k l => R i j k l + b s * (ric R i k * (if j = l then 1 else 0) - ric R i l * (if j = k then 1 else 0) - ric R j k * (if i = l then 1 else 0) + ric R j l * (if i = k then 1 else 0)) + (2 * (a s - b s) * scal R / (n : ℝ)) * round i j k l)) (fun s => if s ≤ (1 : ℝ) / 2 then 1 - 1 / (1 + ((n : ℝ) - 2) * s ^ 2) else 1 - 4 / ((n : ℝ) - 2 + 8 * s))) (fun s => if s ≤ (1 : ℝ) / 2 then (2 * s + ((n : ℝ) - 2) * s ^ 2) / (2 * (1 + ((n : ℝ) - 2) * s ^ 2)) else s)) (fun s => if s ≤ (1 : ℝ) / 2 then s else 1 / 2)) (fun C => ∀ α β : ℝ, 0 < α → α ≤ β → ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ s ∈ Set.Icc α β, ∀ R ∈ C s, ‖R‖ = 1 → ∀ t ∈ Set.Ioc 0 τ, ∀ S, alg S → ‖S - (R + t • Q R)‖ ≤ c * t → S ∈ C s)) (fun F => ∀ (R : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ)) (T : ℝ), R 0 ∈ F → (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (Q (R t)) (Set.Icc 0 T) t) → ∀ t ∈ Set.Icc 0 T, R t ∈ F)) (fun R => alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) (fun R i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q))) (fun R => ∑ i, ∑ j, R i j i j)) (fun R i j => ∑ k, R i k j k)) (fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) (fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)  := by
  intro n hn hInv
  have hLinear : linearFacts n :=
    Submission.SphereFlow.PIC2.bw_deformation_inverse n hn
  have hTangent : tangency n :=
    Submission.SphereFlow.PIC2.pic2_invariance_tangency n hn hInv
  have hDefect : defectGain n :=
    Submission.SphereFlow.PIC2.bw_pic2_defect_gain n hn
  have hRicci : ricciGain n :=
    Submission.SphereFlow.PIC2.bw_ricci_boundary_gain n hn
  have hActive : activePIC n := by
    intro s hs R hR hPin hNe e he x y hx hy hZero
    exact lt_of_le_of_lt (hTangent R hR e he x y hx hy hZero)
      (hDefect s hs R hR hPin hNe e he x y hx hy)
  exact Submission.SphereFlow.PIC2.bw_active_constraints_euler n hn
    hLinear hActive hRicci
