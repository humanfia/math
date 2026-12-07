import Submission.P2M.Context_8b537b92cb634582a499cc0f38dd9d65
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Fin.Tuple.Basic
                                                        
                                                
                                     
                                         
                                   

open Topology Set Filter
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_4df694c4b43e4e94995ff31ea6b11190.solution {B Y F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [TopologicalSpace B] [T2Space B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ω B]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace G Y] [IsManifold 𝓘(ℂ, G) ω Y]
    (n : ℕ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E),
      ∃ (A : Type) (_ : TopologicalSpace A) (_ : T2Space A)
        (_ : ChartedSpace E A) (_ : IsManifold 𝓘(ℂ, E) ω A),
        ∃ e : (B × (Fin n → Y)) ≃ₜ A,
          ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
            (f : X → B × (Fin n → Y)),
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (e ∘ f) ↔
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, F) ω (fun x => (f x).1) ∧
                ∀ i : Fin n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, G) ω (fun x => (f x).2 i) := by
  induction n with
  | zero =>
    let e : (B × (Fin 0 → Y)) ≃ₜ B :=
      { toFun := Prod.fst
        invFun := fun b => (b, Fin.elim0)
        left_inv := by intro x; ext i; rfl; exact Fin.elim0 i
        right_inv := fun _ => rfl
        continuous_toFun := continuous_fst
        continuous_invFun := continuous_id.prodMk (continuous_pi fun i => Fin.elim0 i) }
    refine ⟨F, inferInstance, inferInstance, inferInstance,
      B, inferInstance, inferInstance, inferInstance, inferInstance, e, ?_⟩
    intro X _ _ f
    exact ⟨fun h => ⟨h, fun i => Fin.elim0 i⟩, fun h => h.1⟩
  | succ n ih =>
    obtain ⟨E, hE, hEℂ, hEc, A, hA, hA2, hAC, hAM, e, he⟩ := ih
    letI := hE
    letI := hEℂ
    letI := hEc
    letI := hA
    letI := hA2
    letI := hAC
    letI := hAM
    letI : ChartedSpace (E × G) (A × Y) := prodChartedSpace E A G Y
    letI : IsManifold 𝓘(ℂ, E × G) ω (A × Y) := by
      simpa only [modelWithCornersSelf_prod] using
        (IsManifold.prod (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, G)) (n := ω) A Y)
    let d : (B × (Fin (n + 1) → Y)) ≃ₜ (A × Y) :=
      { toFun := fun x => (e (x.1, Fin.init x.2), x.2 (Fin.last n))
        invFun := fun x => ((e.symm x.1).1, Fin.snoc (e.symm x.1).2 x.2)
        left_inv := by intro x; simp only [e.symm_apply_apply, Fin.snoc_init_self]
        right_inv := by
          intro x
          simp only [Fin.init_snoc, Fin.snoc_last, Prod.mk.eta, e.apply_symm_apply]
        continuous_toFun :=
          (e.continuous.comp (continuous_fst.prodMk
            (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd))).prodMk
              ((continuous_apply (Fin.last n)).comp continuous_snd)
        continuous_invFun := by
          apply Continuous.prodMk ((e.symm.continuous.comp continuous_fst).fst)
          apply continuous_pi
          intro i
          induction i using Fin.lastCases with
          | last => simpa using (continuous_snd : Continuous (Prod.snd : A × Y → Y))
          | cast i =>
            simpa only [Fin.snoc_castSucc, Function.comp_def] using ((continuous_apply i).comp
              (e.symm.continuous.comp continuous_fst).snd) }
    refine ⟨E × G, inferInstance, inferInstance, inferInstance,
      A × Y, inferInstance, inferInstance, inferInstance, inferInstance, d, ?_⟩
    intro X _ _ f
    rw [modelWithCornersSelf_prod, contMDiff_prod_iff]
    change (ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω
      (e ∘ fun x => ((f x).1, Fin.init (f x).2)) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, G) ω (fun x => (f x).2 (Fin.last n))) ↔ _
    rw [he]
    constructor
    · rintro ⟨⟨hf, hg⟩, hl⟩
      refine ⟨hf, ?_⟩
      intro i
      induction i using Fin.lastCases with
      | last => exact hl
      | cast i => exact hg i
    · rintro ⟨hf, hg⟩
      exact ⟨⟨hf, fun i => hg i.castSucc⟩, hg (Fin.last n)⟩

