import Mathlib
import ChallengeDeps
import Submission.Obl.br3_characteristic_plane_affine_decomposition
import Submission.Obl.br3_critical_aspect_plane_certificate
import Submission.Obl.br3_obstacle_plane_certificate_exclusion
set_option linter.unusedVariables false

/-!
# `Submission.br3_positive_least_critical_aspect_exclusion`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_positive_least_critical_aspect_exclusion`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_positive_least_critical_aspect_exclusion/`
belong to this obligation.
-/

theorem Submission.br3_positive_least_critical_aspect_exclusion : (∀ n:ℕ,2 ≤ n → ∀ c:Fin n → ℝ,StrictMono c → ∀ E:Finset (Fin n × Fin n),(∀ e ∈ E,e.1 < e.2) → ∀ d:Fin (n+1) → ℝ,(∀ j,0 ≤ d j) → ∀ (K:NNReal) (f:(Fin (n+1) → ℝ) → ℝ),LipschitzWith K f → ∀ (C:Set (Fin (n+1) → ℝ)),C = ({z | ∀ j k:Fin n,(j,k) ∈ E → z k.castSucc - z j.castSucc ≤ (c k - c j)*z (Fin.last n)}) → ∀ (Dm:Set (Fin (n+1) → ℝ)),Dm = ({z | z ∈ C ∧ z (Fin.last n) ∈ Set.Ioo (0:ℝ) 1}) → ∀ (W:Set (ℝ × ℝ)),W = ({q | q.2 ∈ Set.Ioo (0:ℝ) 1}) → ∀ (P:(ℝ × ℝ) → Fin (n+1) → ℝ),P = (fun q => Fin.snoc (fun j => q.1+c j*q.2) q.2) → (∀ (z:Fin (n+1) → ℝ) (j:Fin (n+1)) (t:ℝ),z ∈ Dm → 0 ≤ t → z+t • Pi.single j 1 ∈ Dm → 0 ≤ f (z+t • Pi.single j 1) - f z ∧ f (z+t • Pi.single j 1) - f z ≤ d j*t) → (∀ (z:Fin (n+1) → ℝ) (j k:Fin (n+1)) (t s:ℝ),j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ Dm → z+t • Pi.single j 1 ∈ Dm → z+s • Pi.single k 1 ∈ Dm → z+t • Pi.single j 1+s • Pi.single k 1 ∈ Dm → f (z+t • Pi.single j 1+s • Pi.single k 1) - f (z+t • Pi.single j 1) - f (z+s • Pi.single k 1)+f z ≤ 0) → ∃ (a:Fin n → (ℝ × ℝ) → ℝ) (D:(ℝ × ℝ) → ℝ) (ν:Fin n → Fin n → MeasureTheory.Measure (ℝ × ℝ)) (σ:Fin n → MeasureTheory.Measure (ℝ × ℝ)) (h:ℕ → ℝ),(∀ j,Measurable (a j)) ∧ Measurable D ∧ (∀ j q,0 ≤ a j q ∧ a j q ≤ d j.castSucc) ∧ (∀ q,0 ≤ D q ∧ D q ≤ d (Fin.last n)) ∧ (∀ j k,ν j k = ν k j) ∧ (∀ j,ν j j = 0) ∧ (∀ j k (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → ν j k Q < ⊤) ∧ (∀ j (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → σ j Q < ⊤) ∧ (∀ φ:(ℝ × ℝ) → ℝ,ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W → (∫ q,f (P q)*(fderiv ℝ φ q) (1,0)) = -(∫ q,(∑ j,a j q)*φ q) ∧ (∫ q,f (P q)*(fderiv ℝ φ q) (0,1)) = -(∫ q,((∑ j,c j*a j q)+D q)*φ q) ∧ (∀ j,(∫ q,a j q*(fderiv ℝ φ q) (-c j,1)) = (∫ q,φ q ∂σ j)+∑ k,(c k - c j)*(∫ q,φ q ∂ν j k)) ∧ (∫ q,D q*(fderiv ℝ φ q) (1,0)) = ∑ j,∫ q,φ q ∂σ j) ∧ (∀ l,0 < h l) ∧ Filter.Tendsto h Filter.atTop (nhds (0:ℝ)) ∧ (∀ᵐ q ∂MeasureTheory.volume.restrict W,∀ R ε:ℝ,0 < R → 0 < ε → ∀ᶠ l in Filter.atTop,∀ ξ:Fin (n+1) → ℝ,ξ ∈ C → ‖ξ‖ ≤ R → |(f (P q+h l • ξ) - f (P q)) / h l - ((∑ j,a j q*ξ j.castSucc)+D q*ξ (Fin.last n))| ≤ ε)) → (∀ d s α:ℝ,0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < α → ∃ η ρ₁:ℝ,0 < η ∧ 0 < ρ₁ ∧ ∀ ρ:ℝ,0 < ρ → ρ < ρ₁ → ∀ (X:Finset (EuclideanSpace ℝ (Fin 2))) (μ:EuclideanSpace ℝ (Fin 2) → ℝ) (B:Finset ℕ) (ν a:ℕ → ℝ) (G:Finset (EuclideanSpace ℝ (Fin 2) × ℕ)) (M:ℕ),(∀ x ∈ X,0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1) → ∑ x ∈ X,μ x = 1 → (∀ b ∈ B,0 ≤ ν b ∧ |a b| ≤ 1) → ∑ b ∈ B,ν b = 1 → (∀ (z:EuclideanSpace ℝ (Fin 2)) (r:ℝ),ρ ≤ r → r ≤ 1 → ∑ x ∈ X.filter (fun x => dist x z ≤ r),μ x ≤ ρ^(-η)*r^d) → (∀ t r:ℝ,ρ ≤ r → r ≤ 1 → ∑ b ∈ B.filter (fun b => |a b - t| ≤ r),ν b ≤ ρ^(-η)*r^s) → ρ^η ≤ ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B),μ p.1*ν p.2 → (∀ b ∈ B,∃ S:Finset ℝ,S.card ≤ M ∧ ∀ x ∈ X,(x,b) ∈ G → ∃ c ∈ S,|x 1 - a b*x 0 - c| ≤ ρ) → ρ^(-(min 1 (min d ((d+s) / 2)))+α) ≤ (M:ℝ)) → ∀ γ:ℝ,0 < γ → γ < 1 → ∀ U:ℝ → ℝ → Prop,(∀ β E:ℝ,U β E ↔ ∀ κ:ℝ,0 < κ → ∃ ρ₀:ℝ,0 < ρ₀ ∧ ∀ ρ:ℝ,0 < ρ → ρ < min ρ₀ 1 → ∀ a:ℝ,0 ≤ a → a ≤ E → ∀ n m:ℕ,∀ (p:Fin n → Fin m → ℝ) (μ:Fin n → ℝ) (ν:Fin m → ℝ) (V A₀:Fin n → ℂ) (c:Fin m → ℝ) (r z w:Fin m → ℂ) (h:ℝ),(∀ i j,0 ≤ p i j) → (∑ i,∑ j,p i j) = 1 → (∀ i,μ i = ∑ j,p i j) → (∀ j,ν j = ∑ i,p i j) → (∀ i,‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j,c j ∈ Set.Icc (0:ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k,c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j,0 < p i j → |((V i - z j)*r j).re| ≤ 1 ∧ |((V i - z j)*r j).im| ≤ ρ^a ∧ |((A₀ i+c j • V i - w j)*r j).re| ≤ ρ ∧ |((A₀ i+c j • V i - w j)*r j).im| ≤ ρ^(a+1)) → (∀ B A:ℝ,∀ R Z W:ℂ,0 ≤ B → B ≤ A → A ≤ 1+a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z)*R).re| ≤ ρ^B ∧ |((V i - Z)*R).im| ≤ ρ^A ∧ |((A₀ i - W)*R).re| ≤ ρ^B ∧ |((A₀ i - W)*R).im| ≤ ρ^A),μ i ≤ ρ^((1+γ)*B+(1 - γ)*A - h)) → (1 - γ)*a - (∑ i,∑ j,p i j*(Real.log (p i j / (μ i*ν j))+2*Real.log ((∑ k,if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h+β+κ) → ∀ β:ℝ,γ < β → β ≤ 2 → (∀ E:ℝ,0 ≤ E → U β E) → ∀ m:ℝ,0 < m → (∀ δ:ℝ,0 < δ → ¬ U (β - δ) m) → (∀ E:ℝ,0 ≤ E → E < m → ∃ δ:ℝ,0 < δ ∧ U (β - δ) E) → False := by
  intro _hplane hproj γ hγ hγ1 U hU β hβ hβ2 hbase m hm hcritical hbelow
  let L : ℝ := 1 + m
  let c : Fin 4 → ℝ := ![0, 1, m, L]
  let W : Set (ℝ × ℝ) := {q | q.2 ∈ Set.Ioo (0 : ℝ) 1}
  obtain ⟨K, a, D, Φ, b, S, hcertificate⟩ :=
    Submission.br3_critical_aspect_plane_certificate hproj γ hγ hγ1 U hU
      β hβ hβ2 hbase m hm hcritical hbelow L c W rfl rfl rfl
  exact Submission.br3_obstacle_plane_certificate_exclusion γ β m hγ hγ1 hβ hm
    L c W rfl rfl rfl K a D Φ b S hcertificate
