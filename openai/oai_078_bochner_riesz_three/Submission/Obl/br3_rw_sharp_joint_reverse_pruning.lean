import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Joint
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridInterface
import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.br3_rw_sharp_joint_reverse_pruning`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_rw_sharp_joint_reverse_pruning/`
belong to this obligation.
-/

theorem Submission.br3_rw_sharp_joint_reverse_pruning : (fun (E : Type) [MetricSpace E] [DecidableEq E] (u : E → Fin 2 → ℝ) => (fun C : ℝ → ℝ → ℝ → ℝ → Finset E → ℕ → (E → Finset E) → Prop => (fun R : ℝ → ℝ → ℝ → Prop => ∀ s d t : ℝ, 0 < s → s < 1 → s < t → t < d → d < 2 → t < 1 → R s d t → ∀ ε : ℝ, 0 < ε → ∃ ψ η : ℝ, 0 < ψ ∧ 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ n : ℕ, 1/(2:ℝ)^(N*n) ≤ ρ/4 → ρ/4 < 1/(2:ℝ)^(N*(n-1)) → ∀ q : ℕ → E → Fin 2 → ℤ, (∀ (k : ℕ) (x : E) (i : Fin 2), q k x i=⌊(2:ℝ)^(N*k)*u x i⌋) → ∀ (P : Finset E) (m : ℕ) (T : E → Finset E), C ρ η s d P m T → (P.card : ℝ) ≤ ρ^(-d-η) → (m : ℝ) ≤ ρ^(-s-η) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, (P.filter (fun z => q k z=q k x)).card=(P.filter (fun z => q k z=q k y)).card) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y, ((T x).filter (fun z => q k z=q k l)).card=((T y).filter (fun z => q k z=q k l')).card) → (∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤ ρ^(-ψ)*((2:ℝ)^(N*k))^d) → ∃ G : E → Finset E, (∀ x ∈ P, G x ⊆ T x) ∧ ((P.card : ℝ)*m)/2 ≤ (P.sum fun x => ((G x).card : ℝ)) ∧ (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → (P.sum fun x => (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤ ρ^(-ε)*r^(s+t)*P.card*m) ∧ (∀ k : ℕ, k ≤ n → ∀ x₀ ∈ P, ∀ b : Fin 2 → ℤ, (((T x₀).image (q k)).card : ℝ)*(P.sum fun x => (((G x).filter (fun l => q k l=b)).card : ℝ)) ≤ ρ^(-ε)*((2:ℝ)^(N*k))^(-t)*P.card*m) ∧ (∀ (b : Fin 2 → ℤ) (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => (∃ l ∈ G x, q n l=b) ∧ dist x z ≤ r)).card : ℝ) ≤ ρ^(-ε)*r^(d-t)*ρ^t*P.card)) (fun s d b : ℝ => ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ (P : Finset E) (m : ℕ) (T : E → Finset E), C ρ η s d P m T → c*ρ^(-b+α)*m ≤ ((P.biUnion T).card : ℝ))) (fun ρ η s d P m T => P.Nonempty ∧ (∀ x ∈ P, |u x 0| ≤ 1 ∧ |u x 1| ≤ 1) ∧ (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧ (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^d*P.card) ∧ 0 < m ∧ (∀ x ∈ P, (T x).card=m ∧ (∀ l ∈ T x, |u l 0| ≤ 1 ∧ |u l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^s*(T x).card) ∧ (∀ l ∈ T x, |u x 1-u l 0*u x 0-u l 1| ≤ ρ)))) (EuclideanSpace ℝ (Fin 2)) (fun x i => x i) := by
  classical
  intro s d t hs hs1 hst htd hd2 ht1 hR eps heps
  change Submission.Obl.br3_rw_sharp_joint_reverse_pruning.RWBound s d t at hR
  obtain ⟨ψ, η, hψ, hη, hprune⟩ :=
    Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.joint_pruning
      hs.le hs1.le (by linarith) hd2.le (by linarith) (by linarith) heps hR
  refine ⟨ψ, η, hψ, hη, ?_⟩
  intro N hN
  obtain ⟨D, hD, hDprop⟩ := hprune N hN
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P m T hcfg hPcap hmcap hregP hregT hpop
  change Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Cfg ρ η s d P m T at hcfg
  have hregP' : ∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => Submission.Obl.br3_rw_sharp_joint_reverse_pruning.grid
        (Submission.Obl.br3_rw_multiscale_of_expansion.mesh N k) z =
        Submission.Obl.br3_rw_sharp_joint_reverse_pruning.grid
          (Submission.Obl.br3_rw_multiscale_of_expansion.mesh N k) x)).card =
      (P.filter (fun z => Submission.Obl.br3_rw_sharp_joint_reverse_pruning.grid
        (Submission.Obl.br3_rw_multiscale_of_expansion.mesh N k) z =
        Submission.Obl.br3_rw_sharp_joint_reverse_pruning.grid
          (Submission.Obl.br3_rw_multiscale_of_expansion.mesh N k) y)).card := by
    simpa only [Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.grid_mesh_eq_iff_q N q hq] using hregP
  have hregT' := hregT
  simp only [← Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.grid_mesh_eq_iff_q N q hq] at hregT'
  have hpop' : ∀ k : ℕ, k ≤ n →
      ((P.image (Submission.Obl.br3_rw_sharp_joint_reverse_pruning.grid
        (Submission.Obl.br3_rw_multiscale_of_expansion.mesh N k))).card : ℝ) ≤
      ρ ^ (-ψ) * (Submission.Obl.br3_rw_multiscale_of_expansion.mesh N k) ^ (-d) := by
    intro k hk
    simpa only [Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.grid_mesh_image_card N q hq,
      Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.mesh_rpow_eq, neg_neg] using hpop k hk
  obtain ⟨G, hGT, hmass, hball, hcell, hreverse⟩ :=
    hDprop ρ hρ hρD hρ1 n hscale hprev P m T hcfg hPcap hmcap hregP' hregT' hpop'
  refine ⟨G, hGT, hmass, hball, ?_, ?_⟩
  · intro k hk x₀ hx₀ b
    simpa only [Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.grid_mesh_image_card N q hq,
      Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.grid_mesh_eq_q_label N q hq,
      Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.mesh_rpow_eq] using
      hcell k hk x₀ hx₀ ((piFinTwoEquiv (fun _ => ℤ)) b)
  · intro b z r hr hr1
    simpa only [Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.grid_mesh_eq_q_label N q hq] using
      hreverse ((piFinTwoEquiv (fun _ => ℤ)) b) z r hr hr1
