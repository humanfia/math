import Submission.P2M.Context_e87cdfa433c74960b3e902f4c5987b3c
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Theorems.Thm_Geometry_Equichordal_sequential_directLimit_holomorphic_shift
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_compact_subset_lifts
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
import Mathlib.Topology.Maps.Proper.Basic
                                                                   
                                                                                 
                                                                         
                                                                    
                                         

open Geometry.Equichordal Set Topology Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_5ae0d8d469dc46a485942e5db8f7793a.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ, ℂ) ω (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (hfa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f 0 1 (Nat.le_succ 0)))
    [T2Space (DirectLimit X f)] [ChartedSpace ℂ (DirectLimit X f)]
    [IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f)]
    (hinc : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)))
    (p : ∀ n, X n → BoundaryAnchoredHistory D n)
    (P : DirectLimit X f → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hP : IsProperMap P)
    (hformula : ∀ n (x : X n), P ⟦⟨n, x⟩⟧ = ⟦⟨n, p n x⟩⟧)
    (d : ∀ n, X (n + 1) → X n)
    (hd : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (d n))
    (hdf : ∀ n y, (d n ⁻¹' {y}).Finite)
    (hsquare : ∀ n x,
      d (n + 1) (f (n + 1) (n + 2) (Nat.le_succ (n + 1)) x) =
        f n (n + 1) (Nat.le_succ n) (d n x))
    (hdrop : ∀ n x, p n (d n x) = anchoredHistoryDrop n (p (n + 1) x)) :
    ∃ σ : DirectLimit X f → DirectLimit X f,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ ∧ IsProperMap σ ∧
      (∀ y, (σ ⁻¹' {y}).Finite) ∧
      (∀ n (x : X (n + 1)), σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧) ∧
      P ∘ σ = T.shift ∘ P ∧
      (∀ x, T.parameter (P (σ x)) = (D.B.μ : ℂ) * T.parameter (P x)) ∧
      (∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
        (T.phase (P x)) (T.phase (P (σ x)))) ∧
      (Injective σ ↔ ∀ n, Injective (d n)) ∧
      ((∀ n, Surjective (d n)) → Surjective σ) ∧
      (∀ τ : DirectLimit X f → DirectLimit X f,
        (∀ n (x : X (n + 1)), τ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧) → τ = σ) := by
  let s : X 0 → X 0 := d 0 ∘ f 0 1 (Nat.le_succ 0)
  have hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s := (hd 0).comp hfa
  obtain ⟨σ, ⟨hσa, _, hσ, hinj, hsurj⟩, _⟩ :=
    sequential_directLimit_holomorphic_shift X f hf hinc s hs d hd
      (fun _ => rfl) hsquare
  let a : ∀ n, X n → DirectLimit X f := fun n x => ⟦⟨n, x⟩⟧
  have ha := directLimit_open_embeddings X f hf
  have hdel (n : ℕ) (x : X (n + 1)) : σ (a (n + 1) x) = a n (d n x) := hσ n x
  have htrans (n : ℕ) (x : X n) :
      a (n + 1) (f n (n + 1) (Nat.le_succ n) x) = a n x :=
    DirectLimit.mk_apply _ _ _ _
  have hrepr : ∀ x : DirectLimit X f, ∃ n, ∃ z : X (n + 1), x = a (n + 1) z := by
    intro x
    obtain ⟨n, z, rfl⟩ := DirectLimit.exists_eq_mk f x
    exact ⟨n, f n (n + 1) (Nat.le_succ n) z, (DirectLimit.mk_apply _ _ _ _).symm⟩
  have hsemiconj : P ∘ σ = T.shift ∘ P := by
    funext x
    obtain ⟨n, x, rfl⟩ := hrepr x
    change P (σ ⟦⟨n + 1, x⟩⟧) = T.shift (P ⟦⟨n + 1, x⟩⟧)
    rw [hσ, hformula, hformula, T.shift_formula, hdrop]
  have hσproper : IsProperMap σ :=
    isProperMap_of_comp_of_t2 hσa.continuous hP.continuous
      (hsemiconj.symm ▸ T.shift_proper.comp hP)
  have hσfinite : ∀ y, (σ ⁻¹' {y}).Finite := by
    intro y
    obtain ⟨n, L, _, he⟩ := directLimit_compact_subset_lifts X f hf
      (σ ⁻¹' {y}) (hσproper.isCompact_preimage isCompact_singleton)
    rcases (σ ⁻¹' {y}).eq_empty_or_nonempty with hempty | hne
    · rw [hempty]
      exact finite_empty
    · obtain ⟨z₀, hz₀⟩ := hne
      obtain ⟨w₀, _, hw₀⟩ := he.symm ▸ hz₀
      let v₀ := f n (n + 1) (Nat.le_succ n) w₀
      have hy : a n (d n v₀) = y := by
        rw [← hdel]
        change σ (a (n + 1) (f n (n + 1) (Nat.le_succ n) w₀)) = y
        rw [htrans]
        exact (congrArg σ hw₀).trans hz₀
      apply ((hdf n (d n v₀)).image (a (n + 1))).subset
      intro z hz
      obtain ⟨w, _, hw⟩ := he.symm ▸ hz
      refine ⟨f n (n + 1) (Nat.le_succ n) w, ?_, ?_⟩
      · apply (ha n).injective
        change a n (d n (f n (n + 1) (Nat.le_succ n) w)) = a n (d n v₀)
        rw [← hdel, htrans]
        exact (congrArg σ hw).trans ((show σ z = y from hz).trans hy.symm)
      · exact (DirectLimit.mk_apply _ _ _ _).trans hw
  refine ⟨σ, hσa, hσproper, hσfinite, hσ, hsemiconj, ?_, ?_, hinj, hsurj, ?_⟩
  · intro x
    change T.parameter ((P ∘ σ) x) = _
    rw [hsemiconj]
    exact T.parameter_shift (P x)
  · intro x
    change CartesianProjectiveRelation _ _ (T.phase ((P ∘ σ) x))
    rw [hsemiconj]
    exact T.phase_relation (P x)
  · intro τ hτ
    funext x
    obtain ⟨n, x, rfl⟩ := hrepr x
    exact (hτ n x).trans (hσ n x).symm

