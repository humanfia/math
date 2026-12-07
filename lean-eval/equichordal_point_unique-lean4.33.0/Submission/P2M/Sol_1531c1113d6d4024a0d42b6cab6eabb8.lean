import Submission.P2M.Context_b67d40a3ceca41e6904464f6debef9fa
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_scalar_fiber_product_proper_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_isProperMap_pullback
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_isOpenMap_and_discrete_fibers
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.OpenMapping
                                                                                              
                                                             
                                                                                      
                                          
                                           

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_1531c1113d6d4024a0d42b6cab6eabb8.solution {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (f : M → ℂ) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (d : ℕ) (hd : 0 < d) :
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ c : ChartedSpace ℂ X, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ (q : X → M) (r : X → ℂ),
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r ∧
          IsProperMap q ∧ Function.Surjective q ∧ IsOpenMap q ∧
          (∀ a : M, (q ⁻¹' {a}).Finite) ∧
          (∀ x, r x ^ d = f (q x)) ∧
          (∀ a z, z ^ d = f a → ∃ x, q x = a ∧ r x = z) ∧
          IsProperMap (fun x => (q x, r x)) ∧
          (∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn (fun x => (q x, r x)) W) ∧
          Function.Injective (pointedImageGerm (fun x => (q x, r x))) ∧
          ∀ (F : ℂ → M × ℂ) (a : ℂ),
            ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω F a →
            (F a).2 ^ d = f (F a).1 →
            (¬ ∀ᶠ z in 𝓝 a, F z = F a) →
            (∀ᶠ z in 𝓝 a, (F z).2 ^ d = f (F z).1) →
            ∃! x, pointedImageGerm (fun x => (q x, r x)) x = pointedImageGerm F a := by
  classical
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => z ^ d) univ :=
    fun _ _ => analyticAt_id.pow d
  have hgn (y : ℂ) : ¬ ∀ᶠ z in 𝓝 y, z ^ d = y ^ d := by
    intro he
    have hall := hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (mem_univ y) he
    have h0 := hall (mem_univ (0 : ℂ))
    have h1 := hall (mem_univ (1 : ℂ))
    simp only [zero_pow (Nat.ne_of_gt hd), one_pow] at h0 h1
    exact zero_ne_one (h0.trans h1.symm)
  obtain ⟨X, t, hT2, hSC, c, hM, π, hπ, hrange, hlocal, hsep, hfinite, hproperπ,
    hproper₀, hlift⟩ := holomorphic_scalar_fiber_product_proper_normalization f (fun z : ℂ => z ^ d) hf
      (contMDiff_iff_contDiff.mpr (contDiff_id.pow d)) hfn hgn
  letI := t
  letI := c
  letI := hM
  let S : Set (M × ℂ) := {p | f p.1 = p.2 ^ d}
  have hπmem (x : X) : π x ∈ S := by
    change π x ∈ {p : M × ℂ | f p.1 = p.2 ^ d}
    rw [← hrange]
    exact mem_range_self x
  let ν : X → S := fun x => ⟨π x, hπmem x⟩
  have hνproper : IsProperMap ν := hproper₀ hπmem
  have hνsurj : Function.Surjective ν := by
    intro p
    have hp : p.val ∈ range π := by rw [hrange]; exact p.property
    obtain ⟨x, hx⟩ := hp
    exact ⟨x, Subtype.ext hx⟩
  have hsquare : IsProperMap (fun z : ℂ => z ^ d) := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
      (Polynomial.X ^ d : Polynomial ℂ).isProperMap_eval (by simpa using hd)
  have hbase : IsProperMap (fun p : S => p.val.1) :=
    isProperMap_pullback (fun z : ℂ => z ^ d) f hsquare hf.continuous
  have hbaseSurj : Function.Surjective (fun p : S => p.val.1) := by
    intro a
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (f a) hd
    exact ⟨⟨(a, z), hz.symm⟩, rfl⟩
  have hrootFinite (a : M) : {z : ℂ | z ^ d = f a}.Finite := by
    have hp := (Polynomial.X ^ d : Polynomial ℂ).tendstoCofinite_of_natDegree_ne_zero
      (by simpa using (Nat.ne_of_gt hd))
    apply ((Filter.tendstoCofinite_iff_finite_preimage_singleton _).mp hp (f a)).subset
    intro z hz
    simpa only [mem_preimage, mem_singleton_iff, mem_ofPred_eq,
      Polynomial.eval_pow, Polynomial.eval_X] using hz
  have hqfinite (a : M) : {x : X | (π x).1 = a}.Finite := by
    let B : Set (M × ℂ) := (fun z : ℂ => (a, z)) '' {z | z ^ d = f a}
    have hB : B.Finite := (hrootFinite a).image _
    have hpre := hB.preimage' (fun p _ => hfinite p)
    apply hpre.subset
    intro x hx
    exact ⟨(π x).2, (hπmem x).symm.trans (congrArg f hx), Prod.ext hx.symm rfl⟩
  have hqn (x : X) : ¬ ∀ᶠ y in 𝓝 x, (π y).1 = (π x).1 := by
    intro hh
    let e := extChartAt 𝓘(ℂ, ℂ) x
    have he : e '' {y : X | (π y).1 = (π x).1} ∈ 𝓝 (e x) := by
      rw [← map_extChartAt_nhds_of_boundaryless (I := 𝓘(ℂ, ℂ)) x]
      exact Filter.image_mem_map hh
    exact (infinite_of_mem_nhds (e x) he) ((hqfinite (π x).1).image e)
  have hqo := (mdifferentiable_isOpenMap_and_discrete_fibers (fun x => (π x).1)
    (hπ.fst.mdifferentiable (by simp)) hqn).1
  refine ⟨X, t, hT2, hSC, c, hM, (fun x => (π x).1), (fun x => (π x).2),
    hπ.fst, hπ.snd, hbase.comp hνproper, hbaseSurj.comp hνsurj, hqo, hqfinite,
    (fun x => (hπmem x).symm), ?_, hproperπ, hlocal, hsep, ?_⟩
  · intro a z hz
    obtain ⟨x, hx⟩ := hνsurj ⟨(a, z), hz.symm⟩
    have hxp := congrArg Subtype.val hx
    exact ⟨x, congrArg Prod.fst hxp, congrArg Prod.snd hxp⟩
  · intro F a hF hFa hFn hFrel
    exact hlift F a hF hFa.symm hFn (hFrel.mono fun _ h => h.symm)

