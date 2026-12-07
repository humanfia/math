import Submission.Obl.SphereFlow__Ricci__glue_classical_restart.Pasting
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Glue

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Ricci__glue_classical_restart

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LocAlg

section Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : Set ℝ} {V : Set E} {N : ℕ}

lemma resU_fderiv (hV : IsOpen V) (v : E) (f : E → ℝ) :
    resU V (fun y => fderiv ℝ f y v) = dU V v (resU V f) := by
  have h := resU_pd hV (subset_univ V) v f
  unfold Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.pd at h
  simpa only [fderivWithin_univ] using h

lemma ricci_slab_slice (hJ : UniqueDiffOn ℝ J) (hV : IsOpen V) (b : Fin N → E)
    {G : Fin N → Fin N → ℝ × E → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) (J ×ˢ V))
    (hdet : ∀ p ∈ J ×ˢ V, (Matrix.of fun i j => G i j p).det ≠ 0)
    {t : ℝ} (ht : t ∈ J) (i j : Fin N) :
    evalSlice ht (ricci (fun k => D (hJ.prod hV.uniqueDiffOn) (0, b k))
      (gLoc hG) (PLoc hG hdet) i j) =
    resU V (ricci (fun k f y => fderiv ℝ f y (b k))
      (fun i j y => G i j (t, y)) (invMat fun i j y => G i j (t, y)) i j) := by
  rw [ricci_map (evalSlice ht) _ (fun k => dU V (b k))
    (fun k f => evalSlice_space hJ hV ht (b k) f)]
  rw [ricci_map (resU V) _ (fun k => dU V (b k)) (fun k f => resU_fderiv hV (b k) f)]
  rfl

lemma D_gLoc_time (hJ : UniqueDiffOn ℝ J) (hV : IsOpen V)
    {G : Fin N → Fin N → ℝ × E → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) (J ×ˢ V))
    {t : ℝ} (ht : t ∈ J) {y : E} (hy : y ∈ V) (i j : Fin N) :
    HasDerivWithinAt (fun s => G i j (s, y))
      ((D (hJ.prod hV.uniqueDiffOn) ((1 : ℝ), (0 : E)) (gLoc hG i j)).val
        ⟨(t, y), ht, hy⟩) J t := by
  have hf := ((hG i j).differentiableOn (by simp) (t, y) ⟨ht, hy⟩).hasFDerivWithinAt
  have hi : HasDerivWithinAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : E)) J t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt
  have h := hf.comp_hasDerivWithinAt t (f := fun s : ℝ => (s, y)) hi
    (fun s hs => (show (s, y) ∈ J ×ˢ V from ⟨hs, hy⟩))
  change HasDerivWithinAt (fun s => G i j (s, y))
    (fderivWithin ℝ (extU (J ×ˢ V) (resU (J ×ˢ V) (G i j))) (J ×ˢ V) (t, y) (1, 0)) J t
  rw [fderivWithin_congr' (extU_resU (U := J ×ˢ V) (G i j)) (show (t, y) ∈ J ×ˢ V from ⟨ht, hy⟩)]
  exact h

lemma smoothAlg_eq_of_interior {a b : ℝ} (hab : a < b)
    (f g : smoothAlg (Icc a b ×ˢ V))
    (h : ∀ (t : ℝ) (ht : t ∈ Ioo a b) (y : E) (hy : y ∈ V),
      f.val ⟨(t, y), ⟨ht.1.le, ht.2.le⟩, hy⟩ =
      g.val ⟨(t, y), ⟨ht.1.le, ht.2.le⟩, hy⟩) : f = g := by
  apply Subtype.ext
  funext p
  let ff : ℝ → ℝ := fun t => extU (Icc a b ×ˢ V) f (t, p.1.2)
  let gg : ℝ → ℝ := fun t => extU (Icc a b ×ˢ V) g (t, p.1.2)
  have hfc : ContinuousOn ff (Icc a b) :=
    f.2.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, p.2.2⟩)
  have hgc : ContinuousOn gg (Icc a b) :=
    g.2.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, p.2.2⟩)
  have heq : EqOn ff gg (Ioo a b) := by
    intro t ht
    simpa [ff, gg, extU, ht.1.le, ht.2.le, p.2.2] using h t ht p.1.2 p.2.2
  have hcl : Icc a b ⊆ closure (Ioo a b) := by rw [closure_Ioo hab.ne]
  have h1 := heq.of_subset_closure hfc hgc Ioo_subset_Icc_self hcl p.2.1
  simpa only [ff, gg, Prod.mk.eta, extU_coe] using h1

end Scalar

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Smoothness of a metric family on a time slab. -/
def Smooth (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (J : Set ℝ) : Prop :=
  ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
    (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
    (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2 ((g p.1).inner p.2))
    (J ×ˢ univ)

/-- The pointwise geometric data in the classical-flow predicate. -/
def Geometry (g : RiemannianMetric (TangentSpace I : M → Type _))
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop :=
  c.ContMDiffCovariantDerivative ∞ ∧ c.torsion = 0 ∧
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) c ∧
    ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, R x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv c X Y Z x

/-- Classical evolution at interior times of a slab. -/
def Evolves (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∃ c R, Geometry (g t) c R ∧ ∀ x (v : TangentSpace I x),
    HasDerivAt (fun s => (g s).inner x v v) (-2 * ricInt R x v v) t

lemma mixed_evolution {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {t : ℝ} {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (h : ∀ x (v : TangentSpace I x),
      HasDerivAt (fun s => (g s).inner x v v) (-2 * ricInt R x v v) t)
    (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun s => (g s).inner x v w) (-(ricInt R x v w + ricInt R x w v)) t := by
  change E at v w
  have hpol : (fun s => (g s).inner x v w) = fun s => (1 / 2 : ℝ) *
      ((g s).inner x (v + w) (v + w) - (g s).inner x v v - (g s).inner x w w) := by
    funext s
    let B : E →L[ℝ] E →L[ℝ] ℝ := (g s).inner x
    change B v w = (1 / 2 : ℝ) * (B (v + w) (v + w) - B v v - B w w)
    simp only [map_add, add_apply]
    have hsym : B w v = B v w := (g s).symm x w v
    rw [hsym]
    ring
  rw [hpol]
  convert (((h x (v + w)).sub (h x v)).sub (h x w)).const_mul (1 / 2 : ℝ) using 1
  simp only [TangentSpace] at *
  rw [ricInt_add_left, ricInt_add_right, ricInt_add_right]
  ring

lemma ricci_frame_static {N : ℕ} (b : Module.Basis (Fin N) ℝ E)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hgeom : Geometry g c R)
    (x₀ q : M) (hq : q ∈ (chartAt H x₀).source) (j k : Fin N) :
    ricInt R q (frameMap I x₀ q (b j)) (frameMap I x₀ q (b k)) =
      ricci (fun l f y => fderiv ℝ f y (b l))
        (fun i j y => coordMetric1 g x₀ y (b i) (b j))
        (invMat fun i j y => coordMetric1 g x₀ y (b i) (b j)) j k (extChartAt I x₀ q) := by
  let e := frameBasis (I := I) b x₀ q hq
  let B := bil (E := E) (g.inner q)
  have hgram : (Matrix.of fun i j => B (e i) (e j)) =
      Matrix.of (fun i j => coordMetric1 g x₀ (extChartAt I x₀ q) (b i) (b j)) := by
    ext i j
    exact (gco_eq_frame b (fun _ => g) x₀ 0 hq i j).symm
  have hdet : (Matrix.of fun i j => B (e i) (e j)).det ≠ 0 :=
    (gram_posDef e B (fun v w => g.symm q v w) (fun v hv => g.pos q v hv)).det_pos.ne'
  have ht := trace_eq_sum_gram e B (fun v w => g.symm q v w) hdet
    (((R q).flip (e j)).flip (e k))
  change ricInt R q (e j) (e k) = _ at ht
  rw [← frameBasis_apply b x₀ q hq j, ← frameBasis_apply b x₀ q hq k]
  rw [ht]
  simp only [ricci, Finset.sum_apply, Pi.mul_apply, invMat]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro l hl
  rw [hgram]
  congr 1
  change (g.inner q) (R q (e i) (e j) (e k)) (e l) = _
  simp only [e, frameBasis_apply]
  exact coord_riemLow g hg c hgeom.1 hgeom.2.1 hgeom.2.2.1 R hgeom.2.2.2
      b x₀ q hq i j k l

lemma coeff_ricci {N : ℕ} (b : Module.Basis (Fin N) ℝ E)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hg : Smooth g J) (x₀ : M)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (gco b g x₀ i j) (J ×ˢ (extChartAt I x₀).target))
    (hdet : ∀ p ∈ J ×ˢ (extChartAt I x₀).target,
      (Matrix.of fun i j => gco b g x₀ i j p).det ≠ 0)
    {t : ℝ} (ht : t ∈ J) {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hgeom : Geometry (g t) c R) (i j : Fin N) :
    (ricci (fun k => D (hJ.prod (isOpen_target x₀).uniqueDiffOn) (0, b k))
      (gLoc hG) (PLoc hG hdet) i j).val ⟨(t, y), ht, hy⟩ =
    ricInt R ((extChartAt I x₀).symm y)
      (frameMap I x₀ ((extChartAt I x₀).symm y) (b i))
      (frameMap I x₀ ((extChartAt I x₀).symm y) (b j)) := by
  have hs := ricci_slab_slice hJ (isOpen_target x₀) b hG hdet ht i j
  have hv := congrFun hs ⟨y, hy⟩
  have hr := ricci_frame_static b (g t) (slice_contMDiff g J hg ht) c R hgeom x₀
    ((extChartAt I x₀).symm y) (mem_source_of_mem_target hy) i j
  rw [(extChartAt I x₀).right_inv hy] at hr
  exact hv.trans hr.symm

/-- The coordinate Ricci equation holds on the entire closed slab, by continuity
of its two sides and the classical equation at interior times. -/
lemma coeff_evolution {N : ℕ} (b : Module.Basis (Fin N) ℝ E)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    {a z : ℝ} (haz : a < z) (hg : Smooth g (Icc a z)) (hev : Evolves g (Ioo a z))
    (x₀ : M)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (gco b g x₀ i j) (Icc a z ×ˢ (extChartAt I x₀).target))
    (hdet : ∀ p ∈ Icc a z ×ˢ (extChartAt I x₀).target,
      (Matrix.of fun i j => gco b g x₀ i j p).det ≠ 0) (i j : Fin N) :
    D ((uniqueDiffOn_Icc haz).prod (isOpen_target x₀).uniqueDiffOn) ((1 : ℝ), (0 : E))
      (gLoc hG i j) =
    -(ricci (fun k => D ((uniqueDiffOn_Icc haz).prod (isOpen_target x₀).uniqueDiffOn) (0, b k))
        (gLoc hG) (PLoc hG hdet) i j +
      ricci (fun k => D ((uniqueDiffOn_Icc haz).prod (isOpen_target x₀).uniqueDiffOn) (0, b k))
        (gLoc hG) (PLoc hG hdet) j i) := by
  apply smoothAlg_eq_of_interior haz
  intro t ht y hy
  obtain ⟨c, R, hgeom, htflow⟩ := hev t ht
  have hd := (D_gLoc_time (uniqueDiffOn_Icc haz) (isOpen_target x₀) hG
    ⟨ht.1.le, ht.2.le⟩ hy i j).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have he := mixed_evolution htflow ((extChartAt I x₀).symm y)
    (frameMap I x₀ ((extChartAt I x₀).symm y) (b i))
    (frameMap I x₀ ((extChartAt I x₀).symm y) (b j))
  have huniq := hd.unique he
  simp only [Subalgebra.coe_neg, Subalgebra.coe_add, Pi.neg_apply, Pi.add_apply]
  rw [coeff_ricci b g (uniqueDiffOn_Icc haz) hg x₀ hG hdet ⟨ht.1.le, ht.2.le⟩ hy c R hgeom i j,
    coeff_ricci b g (uniqueDiffOn_Icc haz) hg x₀ hG hdet ⟨ht.1.le, ht.2.le⟩ hy c R hgeom j i]
  exact huniq

end Geometry

end Submission.Obl.SphereFlow__Ricci__glue_classical_restart
