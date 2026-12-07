import Submission.P2M.Context_6385f61ce85e4ffdaba420618ad4cea8
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_compatible_fiber_product_countable_branch_cover
import Submission.Theorems.Thm_Geometry_Equichordal_imageGermQuotient_holomorphic_manifold
                                                                                                    
                                                                               

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

private theorem nonconstant_of_injective_open {E : Type*}
    (ν : ℂ → E) (O : Set ℂ) (hO : IsOpen O) (hinj : InjOn ν O)
    (z : ℂ) (hz : z ∈ O) : ¬ ∀ᶠ w in 𝓝 z, ν w = ν z := by
  intro h
  have he : ∀ᶠ w in 𝓝 z, w = z := by
    filter_upwards [h, hO.mem_nhds hz] with w hw hwO
    exact hinj hwO hz hw
  obtain ⟨w, hw, hwne⟩ :=
    ((he.filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ w in 𝓝[≠] z, w ≠ z from
      self_mem_nhdsWithin)).exists
  exact hwne hw

theorem _root_.P2M_Sol_5a6876d5f74f4239b5124ccbe4207208.solution {M N : Type} {E : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : M → E) (g : N → E)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y) :
    let S : Set (M × N) := {p | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ c : ChartedSpace ℂ X, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ π : X → M × N,
          ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π ∧ range π = S ∧
          (∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn π W) ∧
          Function.Injective (pointedImageGerm π) ∧
          (∀ p : M × N, (π ⁻¹' {p}).Finite) ∧
          ∀ (q : ℂ → M × N) (a : ℂ), ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω q a → q a ∈ S →
            (¬ ∀ᶠ z in 𝓝 a, q z = q a) →
            (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
            ∃! x : X, pointedImageGerm π x = pointedImageGerm q a := by
  classical
  dsimp only
  let S : Set (M × N) := {p | f p.1 = g p.2 ∧
    Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
  obtain ⟨I, hI, O, ν, hν, hcover, hrep⟩ :=
    holomorphic_compatible_fiber_product_countable_branch_cover f g hf hg hfn hgn
  let : Countable I := hI
  letI : ChartedSpace (ℂ × ℂ) (M × N) := prodChartedSpace ℂ M ℂ N
  letI : IsManifold 𝓘(ℂ, ℂ × ℂ) ω (M × N) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod M N
  have hνhol (i : I) : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω (ν i) (O i) := by
    simpa only [modelWithCornersSelf_prod] using (hν i).2.2.1
  obtain ⟨hT2, hsecond, _hcharts, _hcont, hlocal, hrange, hgerm, A, _hAsrc, _hAval,
    _htrans, c, _hatlas, hman, hπ⟩ :=
    imageGermQuotient_holomorphic_manifold O ν (fun i => (hν i).1)
      (fun i => (hν i).2.1) hνhol (fun i => (hν i).2.2.2)
  let X := ImageGermQuotient O ν
  let π : X → M × N := imageGermProjection O ν
  have hπ' : letI := c; ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π := by
    simpa only [modelWithCornersSelf_prod] using hπ
  have hπrange : range π = S := hrange.trans hcover
  have hsep : Function.Injective (pointedImageGerm π) := by
    intro x y hxy
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        apply Quotient.sound
        exact (hgerm x.1 x.2).symm.trans (hxy.trans (hgerm y.1 y.2))
  have hνS (i : I) (z : ℂ) (hz : z ∈ O i) : ν i z ∈ S := by
    rw [show S = ⋃ i, ν i '' O i from hcover.symm]
    exact mem_iUnion.mpr ⟨i, z, hz, rfl⟩
  have hfinite (p : M × N) : (π ⁻¹' {p}).Finite := by
    by_cases hp : p ∈ S
    · obtain ⟨W, _hWo, hpW, J, hJ, hJrep⟩ := hrep p hp
      let H : I → Set X := fun i => (π ⁻¹' {p}) ∩ range (imageGermChart O ν i)
      have hH (i : I) : (H i).Finite := by
        apply Set.Subsingleton.finite
        rintro x ⟨hx, z, rfl⟩ y ⟨hy, w, rfl⟩
        change ν i z.val = p at hx
        change ν i w.val = p at hy
        exact congrArg (imageGermChart O ν i)
          (Subtype.ext ((hν i).2.2.2 z.property w.property (hx.trans hy.symm)))
      apply (hJ.biUnion fun i _ => hH i).subset
      intro x hx
      induction x using Quotient.inductionOn with
      | h r =>
        have hx' : ν r.1 r.2.val = p := hx
        have hrel : ∀ᶠ z in 𝓝 r.2.val, f (ν r.1 z).1 = g (ν r.1 z).2 := by
          filter_upwards [(hν r.1).1.mem_nhds r.2.property] with z hz
          exact (hνS r.1 z hz).1
        obtain ⟨i, hi, z, hz, he⟩ := hJrep (ν r.1) r.2.val
          ((hν r.1).2.2.1.contMDiffAt ((hν r.1).1.mem_nhds r.2.property)) (by rw [hx']; exact ⟨hp, hpW⟩)
          (nonconstant_of_injective_open _ _ (hν r.1).1 (hν r.1).2.2.2 _ r.2.property) hrel
        have hxj : (Quotient.mk (imageGermSetoid O ν) r : X) =
            imageGermChart O ν i ⟨z, hz⟩ := Quotient.sound he
        exact mem_iUnion₂.mpr ⟨i, hi, hx, ⟨⟨z, hz⟩, hxj.symm⟩⟩
    · have he : π ⁻¹' {p} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        apply hp
        rw [← hπrange]
        exact ⟨x, hx⟩
      rw [he]
      exact finite_empty
  refine ⟨X, inferInstance, hT2, hsecond, c, hman, π, hπ',
    hπrange, hlocal, hsep, hfinite, ?_⟩
  intro q a hq hqa hqn hrel
  obtain ⟨W, _hWo, haW, J, _hJ, hJrep⟩ := hrep (q a) hqa
  obtain ⟨i, _hi, z, hz, he⟩ := hJrep q a hq ⟨hqa, haW⟩ hqn hrel
  refine ⟨imageGermChart O ν i ⟨z, hz⟩, (hgerm i ⟨z, hz⟩).trans he.symm, ?_⟩
  intro x hx
  apply hsep
  exact hx.trans (he.trans (hgerm i ⟨z, hz⟩).symm)

