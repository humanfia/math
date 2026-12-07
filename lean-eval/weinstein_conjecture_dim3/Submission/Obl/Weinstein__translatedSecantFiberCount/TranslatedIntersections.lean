import Submission.Obl.Weinstein__translatedSecantFiberCount.ShortSecant
import Submission.Obl.Weinstein__translatedSecantFiberCount.VelocityChart

/-! # Local intersection branches of a small translate of an immersion -/

open Set Filter Function Module
open scoped Manifold Topology ContDiff

namespace Submission.Obl.Weinstein__translatedSecantFiberCount

variable {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

def surfaceDifference (f : X → F) (q : X × X) : F := f q.1 - f q.2

private def endpoints (e : E → X) (t : ℝ) (w : E × E) : X × X := (e (w.1 + t • w.2), e w.1)

omit [IsManifold I ∞ X] in
/-- The first coordinate of a translated intersection in graph coordinates is fixed
by its second coordinate and the projected translation. -/
private theorem scaled_parameters [CompleteSpace F] {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {x : X} {P : F →L[ℝ] E} (δ : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (P ∘ f) x)
    {B : Set E} (hBo : IsOpen B) (hBc : Convex ℝ B) (hs : B ⊆ δ.localInverse.source)
    (hx : (P ∘ f) x ∈ B) (v : F) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), x, x), z.1 ≠ 0 → surfaceDifference f z.2 = z.1 • v →
      shortSecant (f ∘ δ.localInverse) (z.1, (P ∘ f) z.2.2, P v) = v ∧
      endpoints δ.localInverse z.1 ((P ∘ f) z.2.2, P v) = z.2 := by
  let h := P ∘ f
  have hh : Continuous h := P.continuous.comp hf.continuous
  have hgr := (hf.comp_contMDiffOn δ.contMDiffOn_localInverse).contDiffOn.mono hs
  have hU := δ.localInverse.open_target.mem_nhds δ.localInverse_mem_target
  have hB : h ⁻¹' B ∈ 𝓝 x := hh.continuousAt (hBo.mem_nhds hx)
  have h₁ : ContinuousAt (fun z : ℝ × (X × X) => z.2.1) (0, x, x) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have h₂ : ContinuousAt (fun z : ℝ × (X × X) => z.2.2) (0, x, x) :=
    (continuous_snd.comp continuous_snd).continuousAt
  filter_upwards [h₁ hU, h₂ hU, h₁ hB, h₂ hB] with z hy₁ hy₂ hb₁ hb₂ ht he
  have hdiff : h z.2.1 - h z.2.2 = z.1 • P v := by
    simpa [surfaceDifference, h] using congrArg P he
  have hadd : h z.2.2 + z.1 • P v = h z.2.1 := by rw [← hdiff]; abel
  have hends : h z.2.2 + z.1 • P v ∈ B := hadd ▸ hb₁
  have he₁ : δ.localInverse (h z.2.1) = z.2.1 := δ.localInverse_left_inv hy₁
  have he₂ : δ.localInverse (h z.2.2) = z.2.2 := δ.localInverse_left_inv hy₂
  refine ⟨?_, ?_⟩
  · have hshort := smul_shortSecant hBo hBc hgr (h z.2.2) (P v) z.1 hb₂ hends
    rw [hadd, comp_apply, comp_apply, he₁, he₂] at hshort
    exact smul_right_injective _ ht (hshort.trans he)
  · change (δ.localInverse (h z.2.2 + z.1 • P v), δ.localInverse (h z.2.2)) = z.2
    rw [hadd, he₁, he₂]

omit [IsManifold I ∞ X] in
private theorem regular_of_scaled_difference {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : X → F} {k : Z → F} {T : Z → X} {w : Z} {t : ℝ} (ht : t ≠ 0)
    (hG : MDifferentiableAt I 𝓘(ℝ, F) G (T w)) (hT : MDifferentiableAt 𝓘(ℝ, Z) I T w)
    (hk : DifferentiableAt ℝ k w) (hs : Surjective (fderiv ℝ k w))
    (he : G ∘ T =ᶠ[𝓝 w] fun z => t • k z) : Surjective (mfderiv I 𝓘(ℝ, F) G (T w)) := by
  have hs' : Surjective (fderiv ℝ (G ∘ T) w) := by
    rw [he.fderiv_eq]
    change Surjective (fderiv ℝ (t • k) w)
    rw [(hk.hasFDerivAt.const_smul t).fderiv]
    intro a
    obtain ⟨u, hu⟩ := hs (t⁻¹ • a)
    exact ⟨u, by simp [hu, ht]⟩
  have hM : Surjective (mfderiv 𝓘(ℝ, Z) 𝓘(ℝ, F) (G ∘ T) w) := by
    rwa [mfderiv_eq_fderiv]
  rw [mfderiv_comp w hG hT] at hM
  intro a
  obtain ⟨u, hu⟩ := hM a
  exact ⟨_, hu⟩

omit [IsManifold I ∞ X] in
private theorem regular_endpoints [CompleteSpace F] {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {x : X} {P : F →L[ℝ] E} (δ : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (P ∘ f) x)
    {B : Set E} (hBo : IsOpen B) (hBc : Convex ℝ B) (hs : B ⊆ δ.localInverse.source)
    {t : ℝ} (ht : t ≠ 0) {w : E × E} (ha : w.1 ∈ B) (hc : w.1 + t • w.2 ∈ B)
    (hreg : (fderiv ℝ (fun z => shortSecant (f ∘ δ.localInverse) (t, z)) w).IsInvertible) :
    Surjective (mfderiv (I.prod I) 𝓘(ℝ, F) (surfaceDifference f) (endpoints δ.localInverse t w)) := by
  let g := f ∘ δ.localInverse
  let A (z : E × E) := z.1 + t • z.2
  have hA : ContDiff ℝ ∞ A := by dsimp [A]; fun_prop
  let S := {z : E × E | z.1 ∈ B ∧ A z ∈ B}
  have hS : S ∈ 𝓝 w := ((hBo.preimage continuous_fst).inter
    (hBo.preimage hA.continuous)).mem_nhds ⟨ha, hc⟩
  have hT : MDifferentiableAt 𝓘(ℝ, E × E) (I.prod I) (endpoints δ.localInverse t) w :=
    ((δ.localInverse.mdifferentiableAt (by simp) (hs hc)).comp w
      ((hA.differentiable (by simp) w).mdifferentiableAt)).prodMk
    ((δ.localInverse.mdifferentiableAt (by simp) (hs ha)).comp w differentiableAt_fst.mdifferentiableAt)
  have hG : ContMDiff (I.prod I) 𝓘(ℝ, F) ∞ (surfaceDifference f) :=
    (hf.comp contMDiff_fst).sub (hf.comp contMDiff_snd)
  have hg := (hf.comp_contMDiffOn δ.contMDiffOn_localInverse).contDiffOn.mono hs
  have hk : ContDiffWithinAt ℝ ∞ (fun z => shortSecant g (t, z)) S w :=
    (contDiffOn_shortSecant hBo hBc hg).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => hz) w ⟨ha, hc⟩
  apply regular_of_scaled_difference (t := t) ht ((hG _).mdifferentiableAt (by simp)) hT
    ((hk.contDiffAt hS).differentiableAt (by simp)) hreg.bijective.2
  filter_upwards [hS] with z hz
  exact (smul_shortSecant hBo hBc hg z.1 z.2 t hz.1 hz.2).symm

/-- A unique branch of a translated fiber through a limiting point, with all its
nonzero-scale points regular. -/
def RegularTranslateBranch (I : ModelWithCorners ℝ E H) (G : X → F) (v : F) (q : X) : Prop :=
  ∃ b : ℝ → X, b 0 = q ∧ ContinuousAt b 0 ∧ (∀ᶠ t in 𝓝 0, G (b t) = t • v) ∧
    ∀ᶠ z in 𝓝 ((0 : ℝ), q), z.1 ≠ 0 → G z.2 = z.1 • v →
      z.2 = b z.1 ∧ Surjective (mfderiv I 𝓘(ℝ, F) G z.2)

/-- Near a point where v occurs as a regular velocity, one branch of the translated
intersection collapses to the diagonal. -/
theorem diagonal_translate_branch [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    (hdim : finrank ℝ (E × E) = finrank ℝ F) {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {x : X} (hi : Injective (mfderiv I 𝓘(ℝ, F) f x)) (v : F) (u : TangentSpace I x)
    (hu : mfderiv I 𝓘(ℝ, F) f x u = v)
    (hreg : Surjective (mfderiv I.tangent 𝓘(ℝ, F)
      (fun q : TangentBundle I X => mfderiv I 𝓘(ℝ, F) f q.1 q.2) ⟨x, u⟩)) :
    RegularTranslateBranch (I.prod I) (surfaceDifference f) v (x, x) := by
  let := FiniteDimensional.completeSpace ℝ E
  let := FiniteDimensional.completeSpace ℝ F
  obtain ⟨P, δ⟩ := exists_graph_projection hf hi
  let h := P ∘ f
  let g := f ∘ δ.localInverse
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (δ.localInverse.open_source.mem_nhds δ.localInverse_mem_source)
  let B := Metric.ball (h x) r
  have hx : h x ∈ B := Metric.mem_ball_self hr
  have hs := invertible_graph_velocity hf δ hdim u v hu hreg
  have hc := (graph_velocity_criterion hf δ δ.localInverse_mem_target v).mp ⟨u, hu⟩
  let p : E × E := (h x, P v)
  have hg : ContDiffOn ℝ ∞ g B :=
    (hf.comp_contMDiffOn δ.contMDiffOn_localInverse).contDiffOn.mono hB
  obtain ⟨β, hβ₀, hβd, hβval, hβuniq, hβreg⟩ :=
    shortSecant_branch Metric.isOpen_ball (convex_ball _ _) hg p hx hs
  change fderiv ℝ g p.1 p.2 = v at hc
  rw [hc] at hβval hβuniq
  let b (t : ℝ) := endpoints δ.localInverse t (β t)
  have he₀ : δ.localInverse (h x) = x := δ.localInverse_left_inv δ.localInverse_mem_target
  have hbase : Tendsto (fun t => (β t).1) (𝓝 0) (𝓝 (h x)) := by
    simpa only [hβ₀, p] using hβd.continuousAt.fst.tendsto
  have hend : Tendsto (fun t => (β t).1 + t • (β t).2) (𝓝 0) (𝓝 (h x)) := by
    have ht : ContinuousAt (fun t : ℝ => (β t).1 + t • (β t).2) 0 :=
      hβd.continuousAt.fst.add (continuousAt_id.smul hβd.continuousAt.snd)
    simpa only [hβ₀, p, zero_smul, add_zero] using ht.tendsto
  have hb₀ : b 0 = (x, x) := by simp [b, endpoints, hβ₀, p, he₀]
  have hb : ContinuousAt b 0 := by
    change Tendsto b (𝓝 0) (𝓝 (b 0))
    rw [hb₀, ← he₀]
    exact (δ.continuousAt_localInverse.tendsto.comp hend).prodMk_nhds
      (δ.continuousAt_localInverse.tendsto.comp hbase)
  have hbpar : Tendsto (fun t => (t, β t)) (𝓝 0) (𝓝 ((0 : ℝ), p)) := by
    simpa only [id_eq, hβ₀] using (continuousAt_id.prodMk hβd.continuousAt).tendsto
  have hbranch : ∀ᶠ t in 𝓝 0, surfaceDifference f (b t) = t • v ∧
      (t ≠ 0 → Surjective (mfderiv (I.prod I) 𝓘(ℝ, F) (surfaceDifference f) (b t))) := by
    filter_upwards [hend (Metric.isOpen_ball.mem_nhds hx), hbase (Metric.isOpen_ball.mem_nhds hx),
      hβval, hbpar hβreg] with t h₁ h₂ htval htr
    have hid := smul_shortSecant Metric.isOpen_ball (convex_ball _ _) hg (β t).1 (β t).2 t h₂ h₁
    rw [htval] at hid
    exact ⟨hid.symm, fun ht => regular_endpoints hf δ Metric.isOpen_ball (convex_ball _ _)
      hB ht h₂ h₁ htr⟩
  refine ⟨b, hb₀, hb, hbranch.mono (fun _ ht => ht.1), ?_⟩
  let par (z : ℝ × (X × X)) : ℝ × (E × E) := (z.1, h z.2.2, P v)
  have hh : Continuous h := P.continuous.comp hf.continuous
  have hpar : Continuous par := continuous_fst.prodMk
    ((hh.comp (continuous_snd.comp continuous_snd)).prodMk continuous_const)
  have hpar₀ : Tendsto par (𝓝 ((0 : ℝ), x, x)) (𝓝 ((0 : ℝ), p)) := hpar.continuousAt
  have hfst : Tendsto Prod.fst (𝓝 ((0 : ℝ), x, x)) (𝓝 0) := continuousAt_fst
  filter_upwards [scaled_parameters hf δ Metric.isOpen_ball (convex_ball _ _) hB hx v,
    hpar₀ hβuniq, hfst hbranch] with z hz huniq hbr ht hsol
  obtain ⟨hval, he⟩ := hz ht hsol
  have heq := (huniq.mp hval)
  have hze : b z.1 = z.2 := by
    change endpoints δ.localInverse z.1 (β z.1) = z.2
    rw [heq]
    exact he
  exact ⟨hze.symm, hze ▸ hbr.2 ht⟩

/-- Where v is absent from the tangent image, no nearby intersection of a nonzero
small translate approaches the diagonal. -/
theorem diagonal_translate_absent [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {x : X}
    (hi : Injective (mfderiv I 𝓘(ℝ, F) f x)) (v : F)
    (hne : ¬ ∃ u : TangentSpace I x, mfderiv I 𝓘(ℝ, F) f x u = v) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), x, x), z.1 ≠ 0 → surfaceDifference f z.2 ≠ z.1 • v := by
  let := FiniteDimensional.completeSpace ℝ F
  obtain ⟨P, δ⟩ := exists_graph_projection hf hi
  let h := P ∘ f
  let g := f ∘ δ.localInverse
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (δ.localInverse.open_source.mem_nhds δ.localInverse_mem_source)
  let B := Metric.ball (h x) r
  have hx : h x ∈ B := Metric.mem_ball_self hr
  have ho : IsOpen B := Metric.isOpen_ball
  let p : E × E := (h x, P v)
  have h₀ : shortSecant g (0, p) ≠ v := by
    rw [shortSecant_zero]
    exact fun hv => hne ((graph_velocity_criterion hf δ δ.localInverse_mem_target v).mpr hv)
  let par (z : ℝ × (X × X)) : ℝ × (E × E) := (z.1, h z.2.2, P v)
  have hh : Continuous h := P.continuous.comp hf.continuous
  have hp : Continuous par := continuous_fst.prodMk
    ((hh.comp (continuous_snd.comp continuous_snd)).prodMk continuous_const)
  have hg := (hf.comp_contMDiffOn δ.contMDiffOn_localInverse).contDiffOn.mono hB
  have hS : IsOpen {z : ℝ × (E × E) | z.2.1 ∈ B ∧ z.2.1 + z.1 • z.2.2 ∈ B} :=
    (ho.preimage (continuous_fst.comp continuous_snd)).inter
    (ho.preimage ((continuous_fst.comp continuous_snd).add
      (continuous_fst.smul (continuous_snd.comp continuous_snd))))
  have hsc : ContinuousAt (shortSecant g) ((0 : ℝ), p) :=
    (contDiffOn_shortSecant ho (convex_ball _ _) hg).continuousOn.continuousAt
      (hS.mem_nhds ⟨hx, by simpa using hx⟩)
  have hpar : Tendsto par (𝓝 ((0 : ℝ), x, x)) (𝓝 ((0 : ℝ), p)) := hp.continuousAt
  have hn : ∀ᶠ z in 𝓝 ((0 : ℝ), x, x), shortSecant g (par z) ≠ v :=
    (hsc.tendsto.comp hpar) (isClosed_singleton.isOpen_compl.mem_nhds h₀)
  filter_upwards [scaled_parameters hf δ ho (convex_ball _ _) hB hx v, hn] with z hz hzn ht he
  exact hzn (hz ht he).1

/-- At a regular zero of an equal-dimensional map, translation follows its local inverse. -/
theorem regular_zero_translate_branch [FiniteDimensional ℝ E] [I.Boundaryless]
    {G : X → F} (hG : ContMDiff I 𝓘(ℝ, F) ∞ G) {q : X} (hq : G q = 0)
    (hd : Bijective (mfderiv I 𝓘(ℝ, F) G q)) (v : F) :
    RegularTranslateBranch I G v q := by
  let δ := localDiffeomorphAt_of_bijective hG hd
  let b (t : ℝ) := δ.localInverse (t • v)
  have hb₀ : b 0 = q := by simpa [b, hq] using δ.localInverse_left_inv δ.localInverse_mem_target
  have ht₀ : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (G q)) := by
    have ht : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    simpa [hq] using ht.tendsto 0
  have hb : ContinuousAt b 0 := by
    change Tendsto b _ (𝓝 (b 0))
    rw [hb₀, ← δ.localInverse_left_inv δ.localInverse_mem_target]
    exact δ.continuousAt_localInverse.tendsto.comp ht₀
  have hev : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ δ.localInverse.source :=
    ht₀ (δ.localInverse.open_source.mem_nhds δ.localInverse_mem_source)
  refine ⟨b, hb₀, hb, hev.mono (fun _ ht => δ.localInverse_right_inv ht), ?_⟩
  have h₂ : Tendsto Prod.snd (𝓝 ((0 : ℝ), q)) (𝓝 q) := continuousAt_snd
  filter_upwards [h₂ (δ.localInverse.open_target.mem_nhds δ.localInverse_mem_target)]
    with z hz _ hsol
  have hloc : IsLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ G z.2 := ⟨δ.choose, hz, δ.choose_spec.2⟩
  exact ⟨(δ.localInverse_left_inv hz).symm.trans (congrArg δ.localInverse hsol),
    (hloc.isInvertible_mfderiv (by simp)).bijective.2⟩

end Submission.Obl.Weinstein__translatedSecantFiberCount
