import Submission.Obl.Weinstein__translatedSecantFiberCount.GraphCharts

/-! # Regular velocities in graph coordinates -/

open Set Filter Function Module
open scoped Manifold Topology ContDiff

namespace Submission.Obl.Weinstein__translatedSecantFiberCount

variable {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness of the vector obtained by applying a Euclidean-valued differential. -/
private theorem contMDiff_velocity {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {f : X → K} (hf : ContMDiff I 𝓘(ℝ, K) ∞ f) :
    ContMDiff I.tangent 𝓘(ℝ, K) ∞
      (fun p : TangentBundle I X => mfderiv I 𝓘(ℝ, K) f p.1 p.2) :=
  (contMDiff_snd_tangentBundle_modelSpace K 𝓘(ℝ, K)).comp
    (hf.contMDiff_tangentMap (by simp))

omit [IsManifold I ∞ X] in
/-- The chain rule expressed entirely in model velocities. -/
theorem velocity_factorization {f : X → F} {h : X → E} {g : E → F} {x : X}
    (he : f =ᶠ[𝓝 x] g ∘ h) (hg : DifferentiableAt ℝ g (h x))
    (hh : MDifferentiableAt I 𝓘(ℝ, E) h x) (u : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, F) f x u = fderiv ℝ g (h x) (mfderiv I 𝓘(ℝ, E) h x u) := by
  rw [he.mfderiv_eq, mfderiv_comp x hg.mdifferentiableAt hh, mfderiv_eq_fderiv]
  rfl

/-- A factorization of an immersion through coordinates transfers velocity regularity
to the Euclidean map evaluating the coordinate differential. -/
theorem surjective_graph_velocity {f : X → F} {h : X → E} {g : E → F}
    (hh : ContMDiff I 𝓘(ℝ, E) ∞ h) (p : TangentBundle I X)
    (he : f =ᶠ[𝓝 p.1] g ∘ h) (hg : ContDiffAt ℝ ∞ g (h p.1))
    (hreg : Surjective (mfderiv I.tangent 𝓘(ℝ, F)
      (fun q : TangentBundle I X => mfderiv I 𝓘(ℝ, F) f q.1 q.2) p)) :
    Surjective (fderiv ℝ (fun z : E × E => fderiv ℝ g z.1 z.2)
      (h p.1, mfderiv I 𝓘(ℝ, E) h p.1 p.2)) := by
  let R (q : TangentBundle I X) : E × E := (h q.1, mfderiv I 𝓘(ℝ, E) h q.1 q.2)
  let W (z : E × E) := fderiv ℝ g z.1 z.2
  have hproj : ContMDiff I.tangent I ∞ (fun q : TangentBundle I X => q.1) :=
    Bundle.contMDiff_proj (TangentSpace I : X → Type _)
  have hR : ContMDiff I.tangent 𝓘(ℝ, E × E) ∞ R :=
    (hh.comp hproj).prodMk_space (contMDiff_velocity hh)
  have hW : ContDiffAt ℝ 1 W (R p) :=
    (((hg.fderiv_right (m := 1) (by simp)).comp (R p) contDiffAt_fst).clm_apply contDiffAt_snd)
  have he' : (fun q : TangentBundle I X => mfderiv I 𝓘(ℝ, F) f q.1 q.2) =ᶠ[𝓝 p] W ∘ R := by
    have hge : ∀ᶠ z in 𝓝 (h p.1), DifferentiableAt ℝ g z :=
      ((hg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
        (fun z hz => hz.differentiableAt (by simp))
    filter_upwards [hproj.continuous.continuousAt he.eventually_nhds,
      (hh.comp hproj).continuous.continuousAt hge] with q hq hq'
    exact velocity_factorization hq hq' ((hh _).mdifferentiableAt (by simp)) q.2
  rw [he'.mfderiv_eq, mfderiv_comp p (hW.contMDiffAt.mdifferentiableAt (by simp))
    ((hR p).mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at hreg
  intro w
  obtain ⟨u, hu⟩ := hreg w
  exact ⟨mfderiv I.tangent 𝓘(ℝ, E × E) R p u, hu⟩

section Graph

variable {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {x : X} {P : F →L[ℝ] E}
  (δ : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (P ∘ f) x)

omit [IsManifold I ∞ X] in
private theorem graph_mem_source {y : X} (hy : y ∈ δ.localInverse.target) :
    (P ∘ f) y ∈ δ.localInverse.source := by
  rw [δ.choose_spec.2 hy]
  exact δ.choose.map_source hy

omit [IsManifold I ∞ X] in
private theorem graph_factorization {y : X} (hy : y ∈ δ.localInverse.target) :
    f =ᶠ[𝓝 y] (f ∘ δ.localInverse) ∘ (P ∘ f) := by
  filter_upwards [δ.localInverse.open_target.mem_nhds hy] with z hz
  exact congrArg f (δ.localInverse_left_inv hz).symm

include hf

omit [IsManifold I ∞ X] in
private theorem projection_derivative (y : X) (u : TangentSpace I y) :
    mfderiv I 𝓘(ℝ, E) (P ∘ f) y u = P (mfderiv I 𝓘(ℝ, F) f y u) := by
  rw [mfderiv_comp y P.differentiableAt.mdifferentiableAt ((hf y).mdifferentiableAt (by simp)),
    P.mfderiv_eq]
  rfl

omit [IsManifold I ∞ X] in
/-- In graph coordinates the only possible tangent direction mapping to v is P v. -/
theorem graph_velocity_criterion {y : X} (hy : y ∈ δ.localInverse.target) (v : F) :
    (∃ u : TangentSpace I y, mfderiv I 𝓘(ℝ, F) f y u = v) ↔
      fderiv ℝ (f ∘ δ.localInverse) ((P ∘ f) y) (P v) = v := by
  let h := P ∘ f
  let g := f ∘ δ.localInverse
  have hs := graph_mem_source δ hy
  have hd := δ.localInverse.mdifferentiableAt (by simp) hs
  have hgd := ((hf _).mdifferentiableAt (by simp)).comp (h y) hd
  constructor
  · rintro ⟨u, hu⟩
    have hv := velocity_factorization (graph_factorization δ hy) hgd.differentiableAt
      (((P.contMDiff.comp hf) y).mdifferentiableAt (by simp)) u
    rw [projection_derivative hf, hu] at hv
    exact hv.symm
  · intro hv
    have hcomp := mfderiv_comp (h y) ((hf _).mdifferentiableAt (by simp)) hd
    rw [mfderiv_eq_fderiv] at hcomp
    have hcomp' := DFunLike.congr_fun hcomp (P v)
    change fderiv ℝ g (h y) (P v) = mfderiv I 𝓘(ℝ, F) f (δ.localInverse (h y))
      (mfderiv 𝓘(ℝ, E) I δ.localInverse (h y) (P v)) at hcomp'
    have hy' := δ.localInverse_left_inv hy
    refine ⟨mfderiv 𝓘(ℝ, E) I δ.localInverse (h y) (P v), ?_⟩
    exact (DFunLike.congr_fun (mfderiv_congr_point (I := I) (I' := 𝓘(ℝ, F))
      (f := f) hy'.symm) _).trans (hcomp'.symm.trans hv)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Equal dimensions turn regularity of a manifold velocity into invertibility of the
differential of its Euclidean graph velocity. -/
theorem invertible_graph_velocity (hdim : finrank ℝ (E × E) = finrank ℝ F)
    (u : TangentSpace I x) (v : F) (hu : mfderiv I 𝓘(ℝ, F) f x u = v)
    (hreg : Surjective (mfderiv I.tangent 𝓘(ℝ, F)
      (fun q : TangentBundle I X => mfderiv I 𝓘(ℝ, F) f q.1 q.2) ⟨x, u⟩)) :
    (fderiv ℝ (fun z : E × E => fderiv ℝ (f ∘ δ.localInverse) z.1 z.2)
      ((P ∘ f) x, P v)).IsInvertible := by
  have hsurj := surjective_graph_velocity (P.contMDiff.comp hf) ⟨x, u⟩
    (graph_factorization δ δ.localInverse_mem_target)
    ((hf.comp_contMDiffOn δ.contMDiffOn_localInverse).contDiffOn.contDiffAt
      (δ.localInverse.open_source.mem_nhds δ.localInverse_mem_source)) hreg
  dsimp only at hsurj
  rw [projection_derivative hf, hu] at hsurj
  exact ⟨(LinearEquiv.ofBijective _ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    hdim).mpr hsurj, hsurj⟩).toContinuousLinearEquiv, rfl⟩

end Graph

/-- For a compact immersion in twice its dimension, a regular velocity
occurs over only finitely many base points. -/
theorem finite_regular_velocity [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [CompactSpace X] (hdim : finrank ℝ (E × E) = finrank ℝ F)
    {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, F) f x)) (v : F)
    (hreg : ∀ p : TangentBundle I X, mfderiv I 𝓘(ℝ, F) f p.1 p.2 = v →
      Surjective (mfderiv I.tangent 𝓘(ℝ, F)
        (fun q : TangentBundle I X => mfderiv I 𝓘(ℝ, F) f q.1 q.2) p)) :
    {x : X | ∃ u : TangentSpace I x, mfderiv I 𝓘(ℝ, F) f x u = v}.Finite := by
  let D := {x : X | ∃ u : TangentSpace I x, mfderiv I 𝓘(ℝ, F) f x u = v}
  suffices IsClosed D ∧ IsDiscrete D from this.1.isCompact.finite this.2
  apply isClosed_and_discrete_iff.mpr
  intro x
  rw [disjoint_principal_right]
  change ∀ᶠ y in 𝓝[≠] x, y ∉ D
  rw [eventually_nhdsWithin_iff]
  obtain ⟨P, δ⟩ := exists_graph_projection hf (hi x)
  let h := P ∘ f
  let g := f ∘ δ.localInverse
  let W (z : E × E) := fderiv ℝ g z.1 z.2
  let s (y : X) := (h y, P v)
  have hs : Continuous s := (P.continuous.comp hf.continuous).prodMk continuous_const
  have hg : ContDiffAt ℝ ∞ g (h x) := (hf.comp_contMDiffOn δ.contMDiffOn_localInverse).contDiffOn.contDiffAt
    (δ.localInverse.open_source.mem_nhds δ.localInverse_mem_source)
  have hw : ContDiffAt ℝ 1 W (s x) :=
    (((hg.fderiv_right (m := 1) (by simp)).comp (s x) contDiffAt_fst).clm_apply contDiffAt_snd)
  have crit (y : X) (hy : y ∈ δ.localInverse.target) : y ∈ D ↔ W (s y) = v :=
    graph_velocity_criterion hf δ hy v
  have hxt := δ.localInverse_mem_target
  have hU := δ.localInverse.open_target.mem_nhds hxt
  by_cases hx : x ∈ D
  · obtain ⟨u, hu⟩ := hx
    obtain ⟨A, hA⟩ := invertible_graph_velocity hf δ hdim u v hu (hreg ⟨x,u⟩ hu)
    let : CompleteSpace (E × E) := FiniteDimensional.completeSpace ℝ _
    have hder : HasFDerivAt W A.toContinuousLinearMap (s x) := by
      rw [hA]
      exact (hw.differentiableAt (by simp)).hasFDerivAt
    let L := hw.toOpenPartialHomeomorph W hder (by simp)
    have hsx : s x ∈ L.source := hw.mem_toOpenPartialHomeomorph_source hder (by simp)
    filter_upwards [hU, hs.continuousAt (L.open_source.mem_nhds hsx)] with y hyt hys hne hdy
    apply hne
    have hxy : s y = s x := L.injOn hys hsx
      (((crit y hyt).mp hdy).trans ((crit x hxt).mp ⟨u, hu⟩).symm)
    have hab := congrArg Prod.fst hxy
    exact (δ.localInverse_left_inv hyt).symm.trans
      ((congrArg δ.localInverse hab).trans (δ.localInverse_left_inv hxt))
  · have hn : W (s x) ∈ ({v} : Set F)ᶜ := fun eq => hx ((crit x hxt).mpr eq)
    filter_upwards [hU, (hw.continuousAt.comp hs.continuousAt)
      (isClosed_singleton.isOpen_compl.mem_nhds hn)] with y hyt hny _ hdy
    exact hny ((crit y hyt).mp hdy)

end Submission.Obl.Weinstein__translatedSecantFiberCount
