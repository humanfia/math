import Submission.Obl.br3_rw_folded_pencil_angle_preparation.AngularPreparation

theorem Submission.br3_rw_folded_pencil_angle_preparation : match EuclideanSpace ℝ (Fin 2) with | E => ((fun τ : ℝ → E → ℕ => (fun w : ℝ → ℕ → ℝ => (fun U : ℝ → ℝ → ℝ → Finset E → Prop => (fun L : ℝ → ℝ → ℝ → Finset E → Prop => (fun AP : ℝ → ℝ → ℝ → Finset E → Finset E → Prop => ∀ s ε : ℝ, 0 < s → s ≤ 1 → 0 < ε → ∃ η₀ D : ℝ, 0 < η₀ ∧ 0 < D ∧ ∀ η r : ℝ, 0 < η → η < η₀ → 0 < r → r < D → r < 1 → ∀ (x : E) (T : Finset E), T.Nonempty → |x 0| ≤ 1 → (∀ l ∈ T, |l 0| ≤ 1 ∧ |l 1| ≤ 1) → (∀ l ∈ T, ∀ l' ∈ T, l ≠ l' → r*r ≤ dist l l') → U (r*r) η s T → L (r*r) η s T → (∀ l ∈ T, |x 1-l 0*x 0-l 1| ≤ r*r) → ∃ V : Finset E, AP s ε r T V) (fun s ε r T V => (match (fun l : E => w (r*r) (τ (r*r) l)) with | a => V ⊆ T ∧ (99/100 : ℝ)*T.card ≤ (V.card : ℝ) ∧ (∀ z R : ℝ, r ≤ R → R ≤ 1 → ((V.filter (fun l => |a l-z| ≤ R)).card : ℝ) ≤ (r*r)^(-ε)*R^s*V.card) ∧ (∀ (i : ℤ) (z R : ℝ), r*r ≤ R → R ≤ r → ((V.filter (fun l => ⌊a l/r⌋=i ∧ |a l-z| ≤ R)).card : ℝ) ≤ (r*r)^(-ε)*(R/r)^s*(V.filter (fun l => ⌊a l/r⌋=i)).card)))) (fun δ η d P => ∀ x ∈ P, ∀ R : ℝ, δ ≤ R → R ≤ 1 → δ^η*R^d*P.card ≤ ((P.filter (fun y => dist y x ≤ R)).card : ℝ))) (fun δ η d P => ∀ (z : E) (R : ℝ), δ ≤ R → R ≤ 1 → ((P.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ δ^(-η)*R^d*P.card)) (fun δ k => δ*k)) (fun δ l => (⌊|l 0|/δ⌋ : ℤ).toNat)) := by
  dsimp only
  intro s ε hs hs1 hε
  obtain ⟨η₀, D, hη₀, hD, H⟩ :=
    Submission.Obl.br3_rw_folded_pencil_angle_preparation.folded_pencil_preparation_uniform
      s ε hs hs1 hε
  refine ⟨η₀, D, hη₀, hD, ?_⟩
  intro η r hη hηη hr hrD hr1 x T hT hx hbox hsep HU HL hinc
  exact H η r hη hηη hr hrD hr1 x T hx HU HL hinc
