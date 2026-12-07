import Submission.P2M.Context_9985930331d2444aa7b9ca1f321896dd
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_map_proper
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_hausdorff_secondCountable
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_complex_manifold
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_holomorphic_lift
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_compact_subset_lifts
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_holomorphic_iff_local_lifts
import Mathlib.Geometry.Manifold.Algebra.Monoid
                                                                   
                                                               
                                                                              
                                                                     
                                                                     
                                                                         
                                                                    
                                                                                      
                                               

open Geometry.Equichordal Set Topology Function Filter
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_408470c74c424c2aa58fc0d7d2317a1c.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    [∀ n, T2Space (X n)] [∀ n, SecondCountableTopology (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ, ℂ) ω (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (hfa : ∀ i j h, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f i j h))
    (p : ∀ n, X n → BoundaryAnchoredHistory D n)
    (hp : ∀ n, IsProperMap (p n))
    (hpf : ∀ n y, (p n ⁻¹' {y}).Finite)
    (hprange : ∀ n, Surjective
      (fun x : X n => anchoredHistoryParameter (p n x)))
    (hcomm : ∀ n x,
      T.transition n (n + 1) (Nat.le_succ n) (p n x) =
        p (n + 1) (f n (n + 1) (Nat.le_succ n) x))
    (hpull : ∀ n (y : BoundaryAnchoredHistory D n) (x : X (n + 1)),
      p (n + 1) x = T.transition n (n + 1) (Nat.le_succ n) y →
      ∃ z : X n, p n z = y ∧ f n (n + 1) (Nat.le_succ n) z = x)
    (hparameter : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : X n => (anchoredHistoryParameter (p n x)).val))
    (hphase : ∀ n, HasLocalHolomorphicProjectiveLifts 2
      (fun x : X n => anchoredHistoryPhase (p n x) 0))
    (hnon : ∀ n (x : X n), ¬ ∀ᶠ y in 𝓝 x,
      anchoredHistoryPhase (p n y) 0 = anchoredHistoryPhase (p n x) 0) :
    ∃ C : ChartedSpace ℂ (DirectLimit X f), letI := C;
      IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f) ∧
      T2Space (DirectLimit X f) ∧ SecondCountableTopology (DirectLimit X f) ∧
      (∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f))) ∧
      ∃ P : DirectLimit X f → DirectLimit (BoundaryAnchoredHistory D) T.transition,
        IsProperMap P ∧ (Surjective P ↔ ∀ n, Surjective (p n)) ∧
        (∀ y, (P ⁻¹' {y}).Finite) ∧
        (∀ n (x : X n), P ⟦⟨n, x⟩⟧ = ⟦⟨n, p n x⟩⟧) ∧
        (∀ n (S : Set (BoundaryAnchoredHistory D n)),
          P ⁻¹' ((fun y : BoundaryAnchoredHistory D n =>
            (⟦⟨n, y⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) '' S) =
          (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)) '' (p n ⁻¹' S)) ∧
        (∀ n (y : BoundaryAnchoredHistory D n),
          (P ⁻¹' {(⟦⟨n, y⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)}).ncard =
            (p n ⁻¹' {y}).ncard) ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ P) ∧
        Surjective (T.parameter ∘ P) ∧
        HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ P) ∧
        (∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P y) = T.phase (P x)) ∧
        (∀ K : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition), IsCompact K →
          ∃ n, ∃ L : Set (X n), IsCompact L ∧
            (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)) '' L = P ⁻¹' K) ∧
        (∀ Q : DirectLimit X f → DirectLimit (BoundaryAnchoredHistory D) T.transition,
          (∀ n (x : X n), Q ⟦⟨n, x⟩⟧ = ⟦⟨n, p n x⟩⟧) → Q = P) := by
  have hcommall : ∀ i j h x,
      T.transition i j h (p i x) = p j (f i j h x) := by
    intro i j h x
    induction j, h using Nat.le_induction with
    | base => simp only [DirectedSystem.map_self']
    | succ j h ih =>
        rw [← DirectedSystem.map_map' T.transition h (Nat.le_succ j),
          ← DirectedSystem.map_map' f h (Nat.le_succ j), ih, hcomm]
  have hpullall : ∀ i j h (y : BoundaryAnchoredHistory D i) (x : X j),
      p j x = T.transition i j h y →
      ∃ z : X i, p i z = y ∧ f i j h z = x := by
    intro i j h y
    induction j, h using Nat.le_induction with
    | base =>
        intro x hx
        rw [DirectedSystem.map_self'] at hx
        exact ⟨x, hx, DirectedSystem.map_self' f x⟩
    | succ j h ih =>
        intro x hx
        rw [← DirectedSystem.map_map' T.transition h (Nat.le_succ j)] at hx
        obtain ⟨w, hw, hwx⟩ := hpull j (T.transition i j h y) x hx
        obtain ⟨z, hz, hzw⟩ := ih w hw
        refine ⟨z, hz, ?_⟩
        rw [← DirectedSystem.map_map' f h (Nat.le_succ j), hzw, hwx]
  let P := DirectLimit.map f T.transition p hcommall
  have hformula (n : ℕ) (x : X n) : P ⟦⟨n, x⟩⟧ = ⟦⟨n, p n x⟩⟧ := rfl
  obtain ⟨hproper, _, hsurj, hfinite, hpre, hcard⟩ :=
    directLimit_map_proper X (BoundaryAnchoredHistory D) f T.transition hf
      p hp hcommall hpullall
  have hPf : ∀ y, (P ⁻¹' {y}).Finite := hfinite.mpr hpf
  obtain ⟨hT2, hcount⟩ := directLimit_hausdorff_secondCountable X f hf
  obtain ⟨C, hman, hinc⟩ := directLimit_complex_manifold X f hf hfa
  let := C
  let := hman
  have ha := directLimit_open_embeddings X f hf
  let a : ∀ n, X n → DirectLimit X f := fun n x => ⟦⟨n, x⟩⟧
  let u : ∀ n, X n → ℂ := fun n x =>
    ((D.B.μ : ℂ) ^ n)⁻¹ * (anchoredHistoryParameter (p n x)).val
  have hPu (n : ℕ) (x : X n) : T.parameter (P (a n x)) = u n x :=
    T.parameter_formula n (p n x)
  have hu (n : ℕ) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u n) :=
    contMDiff_const.mul (hparameter n)
  have hucompat : ∀ i j h x, u i x = u j (f i j h x) := by
    intro i j h x
    rw [← hPu, ← hPu]
    exact congrArg (fun z => T.parameter (P z)) (DirectLimit.mk_apply i j x h).symm
  obtain ⟨U, ⟨hU, hUeq⟩, _⟩ := directLimit_holomorphic_lift X f hf hinc u hu hucompat
  have hUident : U = T.parameter ∘ P := by
    funext x
    obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk f x
    exact (hUeq n x).trans (hPu n x).symm
  have hUa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ P) := hUident ▸ hU
  have hUs : Surjective (T.parameter ∘ P) := by
    intro z
    obtain ⟨w, hw⟩ := T.parameter_surjective z
    obtain ⟨n, y, rfl⟩ := DirectLimit.exists_eq_mk T.transition w
    obtain ⟨x, hx⟩ := hprange n (anchoredHistoryParameter y)
    refine ⟨a n x, ?_⟩
    change T.parameter (P (a n x)) = z
    rw [hPu]
    exact (congrArg (fun t : Metric.ball (0 : ℂ) D.r =>
      ((D.B.μ : ℂ) ^ n)⁻¹ * t.val) hx).trans ((T.parameter_formula n y).symm.trans hw)
  obtain ⟨CPchart, hCPman, hCPchar⟩ := complexProjective_holomorphic_iff_local_lifts 2
  let := CPchart
  let := hCPman
  let v : ∀ n, X n → CP2 := fun n x => anchoredHistoryPhase (p n x) 0
  have hPv (n : ℕ) (x : X n) : T.phase (P (a n x)) = v n x :=
    T.phase_formula n (p n x)
  have hv (n : ℕ) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω (v n) :=
    (hCPchar (v n)).mpr (hphase n)
  have hvcompat : ∀ i j h x, v i x = v j (f i j h x) := by
    intro i j h x
    rw [← hPv, ← hPv]
    exact congrArg (fun z => T.phase (P z)) (DirectLimit.mk_apply i j x h).symm
  obtain ⟨V, ⟨hV, hVeq⟩, _⟩ := directLimit_holomorphic_lift X f hf hinc v hv hvcompat
  have hVident : V = T.phase ∘ P := by
    funext x
    obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk f x
    exact (hVeq n x).trans (hPv n x).symm
  have hVa : HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ P) :=
    (hCPchar (T.phase ∘ P)).mp (hVident ▸ hV)
  refine ⟨C, hman, hT2, hcount, hinc, P, hproper, hsurj, hPf, hformula, hpre, hcard,
    hUa, hUs, hVa, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk f x
    intro heq
    apply hnon n x
    have hlocal := ((ha n).continuous.tendsto x).eventually heq
    filter_upwards [hlocal] with y hy
    exact (hPv n y).symm.trans (hy.trans (hPv n x))
  · intro K hK
    exact directLimit_compact_subset_lifts X f hf (P ⁻¹' K)
      (hproper.isCompact_preimage hK)
  · intro Q hQ
    funext x
    obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk f x
    exact (hQ n x).trans (hformula n x).symm

