import Mathlib
import ChallengeDeps
import Submission.Obl.br3_rw_prepared_incidence_chart_assembly.Assemble
set_option linter.unusedVariables false

/-!
# `Submission.br3_rw_prepared_incidence_chart_assembly`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_rw_prepared_incidence_chart_assembly`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_rw_prepared_incidence_chart_assembly/`
belong to this obligation.
-/

open Submission.Obl.br3_rw_prepared_incidence_chart_assembly in
theorem Submission.br3_rw_prepared_incidence_chart_assembly : match EuclideanSpace ℝ (Fin 2) with | E => ((fun v : ℝ → E → E => (fun τ : ℝ → E → ℕ => (fun w : ℝ → ℕ → ℝ => (fun U : ℝ → ℝ → ℝ → Finset E → Prop => (fun C : ℝ → ℝ → ℝ → ℝ → Finset E → ℕ → (E → Finset E) → Prop => (fun PP : ℝ → ℝ → ℝ → ℝ → Finset E → Finset E → Prop => (fun AP : ℝ → ℝ → ℝ → Finset E → Finset E → Prop => (fun LP : ℝ → ℝ → ℝ → Finset E → ℕ → (E → Finset E) → (E → Finset E) → Prop => (fun K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Finset E → (E → ℝ) → Finset ℕ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → Finset E) → Prop => (fun N : ℝ → ℝ → ℝ → ℝ → Finset E → (E → ℝ) → Finset ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Prop => ∀ s d a b g h θ : ℝ, 0 < s → s ≤ 1 → 0 < d → d ≤ 2 → 0 < a → a < 1 → 0 < b → b ≤ 1 → 0 ≤ g → g ≤ s → 0 < h → 0 < θ → ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ η ξ r : ℝ, 0 < η → η < ε → 0 < ξ → ξ < ε → 0 < r → r < D → r < 1 → ∀ (P : Finset E) (m : ℕ) (T V W : E → Finset E), C (r*r) η s d P m T → ((P.biUnion T).card : ℝ) < (r*r)^(-(a+ξ))*m → (((P.biUnion T).image (fun l => ⌊l 0/(r*r)⌋)).card : ℝ) ≤ (r*r)^(-s-ξ) → (∀ σ : ℝ, (σ=1 ∨ σ=-1) → ∃ Q : Finset E, PP d ε r σ P Q) → (∀ x ∈ P, AP s ε r (T x) (V x)) → LP b ε r P m T W → ∃ (X : Finset E) (μ : E → ℝ) (B : Finset ℕ) (w ω : ℕ → ℝ) (F : ℕ → Finset E), K a b g h θ r X μ B w ω F ∧ N s d θ r X μ B w ω) (fun s d θ r X μ B w ω => (∀ (z : E) (R : ℝ), r ≤ R → R ≤ 1 → ∑ x ∈ X.filter (fun x => dist x z ≤ R), μ x ≤ (r*r)^(-θ)*R^d) ∧ (∀ (i : Fin 2 → ℤ) (z : E) (R : ℝ), r*r ≤ R → R ≤ r → ∑ x ∈ X.filter (fun x => (fun j => ⌊x j/r⌋)=i ∧ dist x z ≤ R), μ x ≤ (r*r)^(-θ)*(R/r)^d*(∑ x ∈ X.filter (fun x => (fun j => ⌊x j/r⌋)=i), μ x)) ∧ (∀ z R : ℝ, r ≤ R → R ≤ 1 → ∑ k ∈ B.filter (fun k => |w k-z| ≤ R), ω k ≤ (r*r)^(-θ)*R^s))) (fun a b g h θ r X μ B w ω F => (∀ x ∈ X, 0 ≤ μ x ∧ x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1) ∧ (∑ x ∈ X, μ x)=1 ∧ (∀ k ∈ B, 0 ≤ ω k ∧ w k ∈ Set.Icc 0 1 ∧ F k ⊆ X) ∧ (∑ k ∈ B, ω k)=1 ∧ (r*r)^θ ≤ ∑ k ∈ B, ω k*(∑ x ∈ F k, μ x) ∧ (∀ k ∈ B, 0 < ω k → (((F k).image (fun x => ⌊(x 1-w k*x 0)/(r*r)⌋)).card : ℝ) ≤ (r*r)^(-a-θ)) ∧ (∀ k ∈ B, 0 < ω k → ∀ (i : ℤ) (z R : ℝ), r ≤ R → R ≤ 1 → ∑ x ∈ (F k).filter (fun x => ⌊(x 1-w k*x 0)/r⌋=i ∧ |x 0-z| ≤ R), μ x ≤ (r*r)^(-h)*R^b*(∑ x ∈ (F k).filter (fun x => ⌊(x 1-w k*x 0)/r⌋=i), μ x)) ∧ (∀ (i : ℤ) (z R : ℝ), r*r ≤ R → R ≤ r → ∑ k ∈ B.filter (fun k => ⌊w k/r⌋=i ∧ |w k-z| ≤ R), ω k ≤ (r*r)^(-h)*(R/r)^g*(∑ k ∈ B.filter (fun k => ⌊w k/r⌋=i), ω k)))) (fun b ε r P m T W => (∀ x ∈ P, W x ⊆ T x) ∧ (1/2 : ℝ)*(P.card : ℝ)*m ≤ ∑ x ∈ P, ((W x).card : ℝ) ∧ (∀ l ∈ P.biUnion W, ∀ z R : ℝ, r ≤ R → R ≤ 1 → ((P.filter (fun x => l ∈ W x ∧ |x 0-z| ≤ R)).card : ℝ) ≤ (r*r)^(-ε)*R^b*(P.filter (fun x => l ∈ W x)).card))) (fun s ε r T V => (match (fun l : E => w (r*r) (τ (r*r) l)) with | a => V ⊆ T ∧ (99/100 : ℝ)*T.card ≤ (V.card : ℝ) ∧ (∀ z R : ℝ, r ≤ R → R ≤ 1 → ((V.filter (fun l => |a l-z| ≤ R)).card : ℝ) ≤ (r*r)^(-ε)*R^s*V.card) ∧ (∀ (i : ℤ) (z R : ℝ), r*r ≤ R → R ≤ r → ((V.filter (fun l => ⌊a l/r⌋=i ∧ |a l-z| ≤ R)).card : ℝ) ≤ (r*r)^(-ε)*(R/r)^s*(V.filter (fun l => ⌊a l/r⌋=i)).card)))) (fun d ε r σ P Q => Q ⊆ P ∧ (99/100 : ℝ)*P.card ≤ (Q.card : ℝ) ∧ (∀ (z : E) (R : ℝ), r ≤ R → R ≤ 1 → ((Q.filter (fun x => dist (v σ x) z ≤ R)).card : ℝ) ≤ (r*r)^(-ε)*R^d*Q.card) ∧ (∀ (i : Fin 2 → ℤ) (z : E) (R : ℝ), r*r ≤ R → R ≤ r → ((Q.filter (fun x => (fun j => ⌊(v σ x) j/r⌋)=i ∧ dist (v σ x) z ≤ R)).card : ℝ) ≤ (r*r)^(-ε)*(R/r)^d*(Q.filter (fun x => (fun j => ⌊(v σ x) j/r⌋)=i)).card))) (fun δ η s d P m T => P.Nonempty ∧ (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧ (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y) ∧ U δ η d P ∧ 0 < m ∧ (∀ x ∈ P, (T x).card=m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → δ ≤ dist l l') ∧ U δ η s (T x) ∧ (∀ l ∈ T x, |x 1-l 0*x 0-l 1| ≤ δ)))) (fun δ η d P => ∀ (z : E) (R : ℝ), δ ≤ R → R ≤ 1 → ((P.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ δ^(-η)*R^d*P.card)) (fun δ k => δ*k)) (fun δ l => (⌊|l 0|/δ⌋ : ℤ).toNat)) (fun σ x => WithLp.toLp 2 ![(σ*x 0+1)/2, (x 1+1)/2])) := by
  classical
  dsimp only
  intro s d a b g h θ hs hs1 hd hd2 ha ha1 hb hb1 hg hgs hh hθ
  obtain ⟨ε, D, hε, hD, hεθ, hεh, hbudget⟩ := scale_budgets hh hθ
  refine ⟨ε, D, hε, hD, ?_⟩
  intro η ξ r hη hηε hξ hξε hr hrD hr1 P m T V W hC hcount htag hP hV hW
  change Source (r * r) η s d P m T at hC
  change (∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∃ Q, Points d ε r σ P Q) at hP
  change (∀ x ∈ P, Angles s ε r (T x) (V x)) at hV
  change Lines b ε r P m T W at hW
  obtain ⟨hbad, hprod, hcoef⟩ := hbudget η ξ r hηε hξε hr hrD hr1
  obtain ⟨t⟩ := exists_retained hr hr1 P m T V W hC hcount hP hV hW hbad
  change ∃ (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ)
    (w ω : ℕ → ℝ) (F : ℕ → Finset Plane),
      Chart a b g h θ r X μ B w ω F ∧ NC s d θ r X μ B w ω
  exact chart_of_retained hr hr1 hε hb.le hb1 hgs hεθ hεh P m T V W hC htag hV hW t hprod hcoef
