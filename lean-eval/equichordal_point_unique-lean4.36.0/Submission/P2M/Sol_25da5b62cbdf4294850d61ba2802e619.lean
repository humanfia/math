import Submission.P2M.Context_82cc182463334db7b4f4c0a6d15d8a0a
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_power_pullback_proper_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_vector_projectivization_extension
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_regular_homogeneous_roots
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_holomorphic_iff_local_lifts
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_incidence_compact
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Tactic.FinCases
                                                                                        
                                                                                      
                                                                                       
                                                                                      
                                                                            
                                                                               
                                       
                                                        
                              

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_25da5b62cbdf4294850d61ba2802e619.solution {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (b : ℂ) (P : M → Fin 3 → ℂ) (s : M → CP2)
    (hP : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω P)
    (hs : Continuous s)
    (hsource : ∀ a (h : P a ≠ 0), s a = projectivizeVector 2 (P a) h)
    (hZ : ∀ a, ¬ ∀ᶠ w in 𝓝 a, P w 2 = 0)
    (hD : ∀ a, ¬ ∀ᶠ w in 𝓝 a,
      (P w 0 - b * P w 2) ^ 2 + P w 1 ^ 2 =
        (P a 0 - b * P a 2) ^ 2 + P a 1 ^ 2) :
    let T : Set (M × CP2) := closure {v : M × CP2 |
      P v.1 2 ≠ 0 ∧ (P v.1 0 - b * P v.1 2) ^ 2 + P v.1 1 ^ 2 ≠ 0 ∧
        CartesianProjectiveRelation b (s v.1) v.2}
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ c : ChartedSpace ℂ X, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧
        ∃ C : ChartedSpace (Fin 2 → ℂ) CP2, letI := C;
          IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω CP2 ∧
          ∃ (q : X → M) (p : X → CP2) (V : X → Fin 3 → ℂ) (r : X → ℂ),
            IsProperMap q ∧ Function.Surjective q ∧ IsOpenMap q ∧
            (∀ a : M, (q ⁻¹' {a}).Finite) ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω (s ∘ q) ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω p ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω V ∧
            (∀ x, ¬ ∀ᶠ y in 𝓝 x, V y 2 = 0) ∧
            (∀ x (h : V x ≠ 0), p x = projectivizeVector 2 (V x) h) ∧
            IsProperMap (fun x => (q x, p x)) ∧
            range (fun x => (q x, p x)) = T ∧
            (∀ v : M × CP2, {x | (q x, p x) = v}.Finite) ∧
            (∀ x, CartesianProjectiveRelation b (s (q x)) (p x)) ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r ∧
            (∀ x, r x ^ 2 = (P (q x) 0 - b * P (q x) 2) ^ 2 + P (q x) 1 ^ 2) ∧
            (∀ x, V x = ![-P (q x) 0 * r x + P (q x) 2 * (P (q x) 0 - b * P (q x) 2),
              P (q x) 1 * (P (q x) 2 - r x), r x * P (q x) 2]) ∧
            (∀ x, V x 2 ≠ 0 ↔ P (q x) 2 ≠ 0 ∧
              (P (q x) 0 - b * P (q x) 2) ^ 2 + P (q x) 1 ^ 2 ≠ 0) := by
  classical
  dsimp only
  let D : M → ℂ := fun a => (P a 0 - b * P a 2) ^ 2 + P a 1 ^ 2
  have hDa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω D := by
    have hF : ContDiff ℂ ω (fun v : Fin 3 → ℂ => (v 0 - b * v 2) ^ 2 + v 1 ^ 2) := by
      fun_prop
    exact hF.contMDiff.comp hP
  obtain ⟨X, t, hT2, hSC, c, hM, q, r, hqa, hra, hbasep, hbases, hqo, hbasef,
    hr, hroots, _, _, _, _⟩ := holomorphic_power_pullback_proper_normalization D hDa hD 2 (by decide)
  letI := t
  letI := c
  letI := hM
  letI := hT2
  letI : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  have hnonzero (g : M → ℂ) (hg : ∀ a, ¬ ∀ᶠ w in 𝓝 a, g w = 0) :
      ∀ x : X, ¬ ∀ᶠ y in 𝓝 x, g (q y) = 0 := by
    intro x hh
    apply hg (q x)
    rw [← hqo.map_nhds_eq (hqa x).continuousAt]
    exact hh
  have hDn : ∀ a, ¬ ∀ᶠ w in 𝓝 a, D w = 0 := by
    intro a hh
    apply hD a
    change ∀ᶠ w in 𝓝 a, D w = D a
    simpa only [hh.self_of_nhds] using hh
  have hzd : Dense {x : X | P (q x) 2 ≠ 0} := by
    intro x
    apply mem_closure_iff_frequently.mpr
    simpa only [Filter.Frequently, mem_ofPred_eq, not_not] using hnonzero _ hZ x
  have hdd : Dense {x : X | D (q x) ≠ 0} := by
    intro x
    apply mem_closure_iff_frequently.mpr
    simpa only [Filter.Frequently, mem_ofPred_eq, not_not] using hnonzero D hDn x
  let R : Set X := {x | P (q x) 2 ≠ 0 ∧ D (q x) ≠ 0}
  have hRd : Dense R := hzd.inter_of_isOpen_right hdd
    (isOpen_ne.preimage (hDa.continuous.comp hqa.continuous))
  let Q : X → Fin 3 → ℂ := P ∘ q
  have hQa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω Q := hP.comp hqa
  let F : (Fin 3 → ℂ) × ℂ → Fin 3 → ℂ := fun z =>
    ![-z.1 0 * z.2 + z.1 2 * (z.1 0 - b * z.1 2),
      z.1 1 * (z.1 2 - z.2), z.2 * z.1 2]
  have hFa : ContDiff ℂ ω F := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [F] <;> fun_prop
  let W : X → Fin 3 → ℂ := fun x => F (Q x, r x)
  have hWa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω W :=
    hFa.contMDiff.comp (hQa.prodMk_space hra)
  have hW2 (x : X) (hx : x ∈ R) : W x 2 ≠ 0 := by
    have hr0 : r x ≠ 0 := by
      intro hh
      apply hx.2
      rw [← hr, hh]
      simp
    exact mul_ne_zero hr0 hx.1
  have hW0 (x : X) (hx : x ∈ R) : W x ≠ 0 := by
    intro hh
    exact hW2 x hx (congrFun hh 2)
  have hW2n : ∀ x : X, ¬ ∀ᶠ y in 𝓝 x, W y 2 = 0 := by
    intro x hh
    obtain ⟨y, hy, hy0⟩ := hRd.inter_nhds_nonempty hh
    exact hW2 y hy hy0
  have hWn : ∀ x : X, ¬ ∀ᶠ y in 𝓝 x, W y = 0 := by
    intro x hh
    exact hW2n x (hh.mono fun y hy => congrFun hy 2)
  obtain ⟨_, _, p, hpc, hpl, hpe, _⟩ := holomorphic_vector_projectivization_extension 2 W hWa hWn
  have hQn : ∀ x : X, ¬ ∀ᶠ y in 𝓝 x, Q y = 0 := by
    intro x hh
    exact hnonzero _ hZ x (hh.mono fun y hy => congrFun hy 2)
  obtain ⟨_, _, sX, hsXc, hsl, hse, _⟩ :=
    holomorphic_vector_projectivization_extension 2 Q hQa hQn
  have hP0 (a : M) (ha : P a 2 ≠ 0) : P a ≠ 0 := fun h => ha (congrFun h 2)
  have hsX : sX = s ∘ q := by
    have he : R ⊆ {x | sX x = s (q x)} := by
      intro x hx
      exact (hse x (hP0 (q x) hx.1)).trans (hsource (q x) (hP0 (q x) hx.1)).symm
    have hcl := closure_minimal he (isClosed_eq hsXc.continuous (hs.comp hqa.continuous))
    exact funext (fun x => hcl (hRd x))
  obtain ⟨C, hC, hiff⟩ := complexProjective_holomorphic_iff_local_lifts 2
  letI := C
  have hpa := (hiff p).mpr hpl
  have hsa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω (s ∘ q) := by
    simpa only [hsX] using (hiff sX).mpr hsl
  let G : X → M × CP2 := fun x => (q x, p x)
  have hGc : Continuous G := hbasep.continuous.prodMk hpa.continuous
  have hGp : IsProperMap G := isProperMap_of_comp_of_t2 hGc continuous_fst hbasep
  let B : Set (M × CP2) := {v | P v.1 2 ≠ 0 ∧ D v.1 ≠ 0 ∧
    CartesianProjectiveRelation b (s v.1) v.2}
  have hGreg (x : X) (hx : x ∈ R) : CartesianProjectiveRelation b (s (q x)) (p x) := by
    obtain ⟨hv, hrel⟩ := (cartesian_projective_regular_homogeneous_roots b (Q x)
      (hP0 (q x) hx.1) hx.1 hx.2).1 (r x) (hr x)
    rw [hpe x (hW0 x hx), hsource (q x) (hP0 (q x) hx.1)]
    exact hrel
  have himage : G '' R = B := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.1, hx.2, hGreg x hx⟩
    · intro hv
      have hrel := hv.2.2
      rw [hsource v.1 (hP0 v.1 hv.1)] at hrel
      obtain ⟨r₀, hr₀, hv₀, htarget⟩ :=
        (cartesian_projective_regular_homogeneous_roots b (P v.1)
          (hP0 v.1 hv.1) hv.1 hv.2.1).2 v.2 |>.mp hrel
      obtain ⟨x, hqx, hrx⟩ := hroots v.1 r₀ hr₀
      have hxR : x ∈ R := by
        change P (q x) 2 ≠ 0 ∧ D (q x) ≠ 0
        simpa only [hqx] using And.intro hv.1 hv.2.1
      refine ⟨x, hxR, Prod.ext hqx ?_⟩
      change p x = v.2
      rw [hpe x (hW0 x hxR)]
      simpa only [W, F, Q, Function.comp_apply, hqx, hrx] using htarget.symm
  have hrange : range G = closure B := by
    calc
      range G = G '' closure R := by rw [hRd.closure_eq, image_univ]
      _ = closure (G '' R) := (hGp.isClosedMap.closure_image_eq_of_continuous hGc R).symm
      _ = closure B := congrArg closure himage
  have hclosed : IsClosed {x : X | CartesianProjectiveRelation b (s (q x)) (p x)} :=
    (cartesian_projective_incidence_compact b).2.1.preimage
      (hsa.continuous.prodMk hpa.continuous)
  have hall : ∀ x, CartesianProjectiveRelation b (s (q x)) (p x) := by
    have hh := closure_minimal
      (show R ⊆ {x : X | CartesianProjectiveRelation b (s (q x)) (p x)} from hGreg) hclosed
    intro x
    exact hh (hRd x)
  refine ⟨X, t, hT2, hSC, c, hM, C, hC, q, p, W, r, hbasep, hbases, hqo, hbasef,
    hqa, hsa, hpa, hWa, hW2n, hpe, hGp, hrange, ?_, hall, hra, hr, fun _ => rfl, ?_⟩
  · intro v
    apply (hbasef v.1).subset
    intro x hx
    exact congrArg Prod.fst hx
  · intro x
    constructor
    · intro hx
      change r x * P (q x) 2 ≠ 0 at hx
      refine ⟨(mul_ne_zero_iff.mp hx).2, ?_⟩
      change D (q x) ≠ 0
      rw [← hr]
      exact pow_ne_zero _ (mul_ne_zero_iff.mp hx).1
    · exact hW2 x

