import Submission.P2M.Context_40ddd9c1e26e412eaa70d7ed273aac0a
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_open_precompact_history_append
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_precompact_stage_exhaustion
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_hausdorff_secondCountable
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
import Submission.Theorems.Thm_Geometry_Equichordal_sequential_directLimit_continuous_shift
import Submission.Theorems.Thm_Geometry_Equichordal_sequential_directLimit_proper_shift
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_append_laws
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_proper_projections
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
                                                                     
                                                                                       
                                                                                
                                                                              
                                                                    
                                                                                
                                                                            
                                                                                
                                                                                       
                                                                            

open Geometry.Equichordal Metric Set Topology

theorem _root_.P2M_Sol_b6252ba38589489f85fe4d7a3596d884.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    ∃ h : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
        (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z)),
    ∃ f : ∀ i j, i ≤ j → C(BoundaryAnchoredHistory D i, BoundaryAnchoredHistory D j),
    ∃ ds : DirectedSystem (BoundaryAnchoredHistory D) (f · · ·),
      (∀ i j hij x, f i j hij x = Nat.leRecOn hij
        (fun {n} => anchoredHistoryAppend (boundaryHistoryScale D) h n) x) ∧
      (letI := ds;
        T2Space (DirectLimit (BoundaryAnchoredHistory D) f) ∧
        SecondCountableTopology (DirectLimit (BoundaryAnchoredHistory D) f) ∧
        LocallyCompactSpace (DirectLimit (BoundaryAnchoredHistory D) f) ∧
        (∀ n, IsOpenEmbedding (fun x : BoundaryAnchoredHistory D n =>
          (⟦⟨n, x⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) f))) ∧
        (∀ n, IsCompact (closure (range (fun x : BoundaryAnchoredHistory D n =>
          (⟦⟨n, x⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) f))))) ∧
        (∃ K : CompactExhaustion (DirectLimit (BoundaryAnchoredHistory D) f),
          ∀ n, ∃ i, ∃ L : Set (BoundaryAnchoredHistory D i), IsCompact L ∧
            (fun x : BoundaryAnchoredHistory D i =>
              (⟦⟨i, x⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) f)) '' L = K n) ∧
        ∃ σ : DirectLimit (BoundaryAnchoredHistory D) f →
            DirectLimit (BoundaryAnchoredHistory D) f,
          IsProperMap σ ∧ Function.Surjective σ ∧
          (∀ n (x : BoundaryAnchoredHistory D (n + 1)),
            σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, anchoredHistoryDrop n x⟩⟧) ∧
          (∀ n (x : BoundaryAnchoredHistory D n),
            (σ ⁻¹' {(⟦⟨n, x⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) f)}).ncard =
              (anchoredHistoryDrop n ⁻¹' {x}).ncard)) := by
  obtain ⟨hφ, h, ho, hc⟩ := boundaryFanData_open_precompact_history_append cfg D
  let X := BoundaryAnchoredHistory D
  let φ := boundaryHistoryAnchor D
  let s := boundaryHistoryScale D
  let b : ℂ := cfg.b
  let step : ∀ n, X n → X (n + 1) := anchoredHistoryAppend s h
  have hstep (n : ℕ) : IsOpenEmbedding (step n) := ho n
  let g (i j : ℕ) (hij : i ≤ j) : X i → X j := Nat.leRecOn hij (fun {n} => step n)
  have hgo : ∀ i j hij, IsOpenEmbedding (g i j hij) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base =>
        rw [show g i i le_rfl = id from funext fun x => Nat.leRecOn_self x]
        exact IsOpenEmbedding.id
    | succ j hij ih =>
        simpa only [g, Nat.leRecOn_succ hij, Function.comp_def] using (hstep j).comp ih
  let f : ∀ i j, i ≤ j → C(X i, X j) := fun i j hij =>
    ⟨g i j hij, (hgo i j hij).continuous⟩
  let ds : DirectedSystem X (f · · ·) := {
    map_self := fun {_} x => Nat.leRecOn_self x
    map_map := fun {_ _ _} hij hjk x => (Nat.leRecOn_trans hij hjk x).symm }
  refine ⟨h, f, ds, fun _ _ _ _ => rfl, ?_⟩
  letI := ds
  letI : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  letI : SecondCountableTopology CP2 := (complexProjective_compact_hausdorff 2).2.2.1
  have hfo : ∀ i j hij, IsOpenEmbedding (f i j hij) := hgo
  have hfstep (n : ℕ) : (f n (n + 1) (Nat.le_succ n) : X n → X (n + 1)) = step n := by
    funext x
    exact Nat.leRecOn_succ' x
  obtain ⟨hT2, hcount⟩ := directLimit_hausdorff_secondCountable X f hfo
  have hcompact (n : ℕ) : IsCompact (closure (range (f n (n + 1) (Nat.le_succ n)))) := by
    rw [hfstep]
    exact hc n
  obtain ⟨hlc, hpre, hK⟩ := directLimit_precompact_stage_exhaustion X f hfo hcompact
  refine ⟨hT2, hcount, hlc, directLimit_open_embeddings X f hfo, hpre, hK, ?_⟩
  let d : ∀ n, X (n + 1) → X n := anchoredHistoryDrop
  have hd (n : ℕ) : IsProperMap (d n) :=
    (anchored_projective_history_proper_projections b φ hφ n).2.2.1
  have hdsurj (n : ℕ) : Function.Surjective (d n) :=
    (anchored_projective_history_proper_projections b φ hφ n).2.2.2
  let s0 : X 0 → X 0 := d 0 ∘ step 0
  have hs0 : Continuous s0 := (hd 0).continuous.comp (ho 0).continuous
  have hlaws := anchored_projective_history_append_laws b φ s h
  have hsquare (n : ℕ) (x : X (n + 1)) :
      d (n + 1) (f (n + 1) (n + 2) (Nat.le_succ (n + 1)) x) =
        f n (n + 1) (Nat.le_succ n) (d n x) := by
    rw [hfstep, hfstep]
    exact hlaws.2.2.1 n x
  obtain ⟨σ, hσ, _⟩ := sequential_directLimit_continuous_shift X f hfo s0 hs0 d
    (fun n => (hd n).continuous) (fun x => by rw [hfstep]; rfl) hsquare
  have hpull : ∀ n (x : X n) (y : X (n + 2)),
      d (n + 1) y = f n (n + 1) (by omega) x →
        ∃ z : X (n + 1), d n z = x ∧ f (n + 1) (n + 2) (by omega) z = y := by
    intro n x y hy
    rw [hfstep] at hy
    obtain ⟨z, hdz, hz⟩ := hlaws.2.2.2.1 n x y hy
    exact ⟨z, hdz, by rw [hfstep]; exact hz⟩
  have H := sequential_directLimit_proper_shift X f hfo d hpull σ hσ.1 hσ.2.2.1 hd
  exact ⟨σ, H.1, hσ.2.2.2.2 hdsurj, hσ.2.2.1, H.2.2⟩

