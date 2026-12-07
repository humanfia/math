import Submission.Obl.SphereFlow__Ricci__glue_classical_restart.MetricPasting

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Ricci__glue_classical_restart

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The finite-lifetime classical-flow predicate, with its geometric clauses grouped. -/
def Flow (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop :=
  Smooth g (Ico 0 T) ∧ ∀ t ∈ Ico 0 T, Geometry (g t) (c t) (R t) ∧
    ∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v)
      (-2 * ricInt (R t) x v v) (Ico 0 T) t

lemma Smooth.inner_contDiffOn
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)} {J : Set ℝ}
    (hg : Smooth g J) (x : M) (v w : TangentSpace I x) :
    ContDiffOn ℝ ∞ (fun s => (g s).inner x v w) J := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  let A := e.continuousLinearEquivAt ℝ x hx
  let u := A v
  let z := A w
  have hu : frameMap I x x u = v := by
    change e.symmL ℝ x (A v) = v
    rw [← e.symm_continuousLinearEquivAt_eq hx]
    exact A.symm_apply_apply v
  have hz : frameMap I x x z = w := by
    change e.symmL ℝ x (A w) = w
    rw [← e.symm_continuousLinearEquivAt_eq hx]
    exact A.symm_apply_apply w
  have hxc : x ∈ (extChartAt I x).source := by simpa using mem_chart_source H x
  have hs := (coordMetric_contDiffOn g J hg x u z).comp
    (contDiffOn_id.prodMk (contDiffOn_const (c := extChartAt I x x)))
    (fun s hs => ⟨hs, (extChartAt I x).map_source hxc⟩)
  apply hs.congr
  intro s hs
  change (g s).inner x v w = coordMetric1 (g s) x (extChartAt I x x) u z
  unfold coordMetric1
  rw [(extChartAt I x).left_inv hxc, hu, hz]

lemma Smooth.translate
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)} {J K : Set ℝ}
    (hg : Smooth g J) (T : ℝ) (hmap : ∀ s ∈ K, s - T ∈ J) :
    Smooth (fun s => g (s - T)) K := by
  have hφ : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      ((modelWithCornersSelf ℝ ℝ).prod I) ∞ (fun p : ℝ × M => (p.1 - T, p.2))
      (K ×ˢ univ) :=
    (contMDiffOn_fst.sub contMDiffOn_const).prodMk contMDiffOn_snd
  exact hg.comp hφ (fun p hp => ⟨hmap p.1 hp.1, trivial⟩)

lemma Flow.evolves_congr
    {g h : ℝ → RiemannianMetric (TangentSpace I : M → Type _)} {T : ℝ}
    {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hf : Flow T g c R) (heq : ∀ t ∈ Ico 0 T, h t = g t) :
    Evolves h (Ioo 0 T) := by
  intro t ht
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  refine ⟨c t, R t, ?_, ?_⟩
  · rw [heq t ht']
    exact (hf.2 t ht').1
  · intro x v
    apply ((hf.2 t ht').2 x v).hasDerivAt (Ico_mem_nhds ht.1 ht.2) |>.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [heq s ⟨hs.1.le, hs.2⟩]

lemma Flow.translated_evolves
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)} {τ : ℝ}
    {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hf : Flow τ g c R) (T U : ℝ) (hU : U - T < τ) :
    Evolves (fun s => g (s - T)) (Ioo T U) := by
  intro t ht
  have ht0 : 0 < t - T := sub_pos.mpr ht.1
  have htτ : t - T < τ := lt_trans (sub_lt_sub_right ht.2 T) hU
  have hd := hf.2 (t - T) ⟨ht0.le, htτ⟩
  refine ⟨c (t - T), R (t - T), hd.1, ?_⟩
  intro x v
  have he := (hd.2 x v).hasDerivAt (Ico_mem_nhds ht0 htτ)
  simpa only [Function.comp_def, id_eq, one_smul] using
    he.scomp t ((hasDerivAt_id t).sub_const T)

set_option maxHeartbeats 20000000 in
/-- Assembly of the smooth metric and the pointwise connection/curvature data. -/
lemma extend_flow {T : ℝ} (hT : 0 < T)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hf : Flow T g c R)
    (h : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (heq : ∀ t ∈ Ico 0 T, h t = g t) (hh : Smooth h (Icc 0 T))
    {τ : ℝ} (hτ : 0 < τ)
    (gp : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (cp : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (Rp : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hp0 : gp 0 = h T) (hfp : Flow τ gp cp Rp) :
    ∃ U : ℝ, T < U ∧ ∃ g' c' R', Flow U g' c' R' ∧ ∀ t ∈ Ico 0 T, g' t = g t := by
  classical
  let U := T + τ / 2
  have hTU : T < U := by dsimp [U]; linarith
  have hUT : U - T < τ := by dsimp [U]; linarith
  let k := fun s => gp (s - T)
  have hk : Smooth k (Icc T U) := hfp.1.translate T (fun s hs => by
    exact ⟨sub_nonneg.mpr hs.1, lt_of_le_of_lt (sub_le_sub_right hs.2 T) hUT⟩)
  have he : h T = k T := by simpa [k] using hp0.symm
  let g' := joinMetric T h k
  let c' := fun t => if t < T then c t else cp (t - T)
  let R' := fun t => if t < T then R t else Rp (t - T)
  have hsm : Smooth g' (Icc 0 U) :=
    smooth_joinMetric hT hTU h k hh hk (hf.evolves_congr heq)
      (hfp.translated_evolves T U hUT) he
  have hleft : ∀ t ∈ Ico 0 T, g' t = g t := by
    intro t ht
    simp only [g', joinMetric, ite_eq_left ht.2.le, heq t ht]
  have hright : ∀ t ∈ Ico T U, g' t = k t := by
    intro t ht
    by_cases hle : t ≤ T
    · have htT : t = T := le_antisymm hle ht.1
      subst t
      simpa only [g', joinMetric, le_refl, ↓reduceIte] using he
    · simp only [g', joinMetric, ite_eq_right hle]
  refine ⟨U, hTU, g', c', R', ⟨?_, ?_⟩, hleft⟩
  · exact hsm.mono (prod_mono Ico_subset_Icc_self Subset.rfl)
  · intro t ht
    have hdiff (x : M) (v : TangentSpace I x) :
        HasDerivWithinAt (fun s => (g' s).inner x v v)
          (derivWithin (fun s => (g' s).inner x v v) (Ico 0 U) t) (Ico 0 U) t :=
      (((hsm.inner_contDiffOn x v v).mono Ico_subset_Icc_self).differentiableOn
        (by simp) t ht).hasDerivWithinAt
    by_cases hlt : t < T
    · have htold : t ∈ Ico 0 T := ⟨ht.1, hlt⟩
      have hold := hf.2 t htold
      refine ⟨?_, ?_⟩
      · simpa only [c', R', ite_eq_left hlt, hleft t htold] using hold.1
      · intro x v
        have hder := (hold.2 x v).congr (f₁ := fun s => (g' s).inner x v v)
          (fun s hs => by rw [hleft s hs])
          (by rw [hleft t htold])
        have hsub : Ico 0 T ⊆ Ico 0 U := Ico_subset_Ico_right hTU.le
        have hv := (uniqueDiffOn_Ico (0 : ℝ) T t htold).eq_deriv _
          ((hdiff x v).mono hsub) hder
        simpa only [c', R', ite_eq_left hlt, hv] using hdiff x v
    · have htnew : t ∈ Ico T U := ⟨le_of_not_gt hlt, ht.2⟩
      have htp : t - T ∈ Ico 0 τ :=
        ⟨sub_nonneg.mpr htnew.1, lt_trans (sub_lt_sub_right ht.2 T) hUT⟩
      have hnew := hfp.2 (t - T) htp
      refine ⟨?_, ?_⟩
      · simpa only [c', R', ite_eq_right hlt, hright t htnew, k] using hnew.1
      · intro x v
        have hmap : MapsTo (fun s : ℝ => s - T) (Ico T U) (Ico 0 τ) := by
          intro s hs
          exact ⟨sub_nonneg.mpr hs.1, lt_trans (sub_lt_sub_right hs.2 T) hUT⟩
        have hder : HasDerivWithinAt (fun s => (k s).inner x v v)
            (-2 * ricInt (Rp (t - T)) x v v) (Ico T U) t := by
          simpa only [Function.comp_def, id_eq, one_smul] using (hnew.2 x v).scomp t
            ((hasDerivAt_id t).sub_const T).hasDerivWithinAt hmap
        have hder' := hder.congr (f₁ := fun s => (g' s).inner x v v)
          (fun s hs => by rw [hright s hs])
          (by rw [hright t htnew])
        have hsub : Ico T U ⊆ Ico 0 U := Ico_subset_Ico_left hT.le
        have hv := (uniqueDiffOn_Ico T U t htnew).eq_deriv _
          ((hdiff x v).mono hsub) hder'
        simpa only [c', R', ite_eq_right hlt, hv] using hdiff x v

end Submission.Obl.SphereFlow__Ricci__glue_classical_restart
