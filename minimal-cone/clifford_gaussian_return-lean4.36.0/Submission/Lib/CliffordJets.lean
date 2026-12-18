import Submission.Lib.CliffordPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Convergence of jets at varying points

Convergence in each order through a fixed finite one passes through
composition and products, and decreases in order under differentiation.
The points may move on a closed set, as in the normalization of a profile
up to and including the face at infinity.
-/

open Filter Set
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordJets

variable {ι E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth germs with convergence of values and derivatives through order n. -/
structure JetTendsto (n : ℕ) (l : Filter ι) (f : ι → E → F) (g : E → F)
    (p : ι → E) (x : E) : Prop where
  smooth : ∀ᶠ i in l, ContDiffAt ℝ ∞ (f i) (p i)
  limit : ContDiffAt ℝ ∞ g x
  jet : ∀ j : ℕ, j ≤ n → Tendsto (fun i => iteratedFDeriv ℝ j (f i) (p i))
    l (𝓝 (iteratedFDeriv ℝ j g x))

namespace JetTendsto

variable {n m : ℕ} {l : Filter ι} {f : ι → E → F} {g : E → F} {p : ι → E} {x : E}

theorem of_uniform {s : Set E} (hf : ∀ᶠ i in l, ContDiffAt ℝ ∞ (f i) (p i))
    (hg : ContDiffAt ℝ ∞ g x)
    (hu : ∀ j : ℕ, j ≤ n → TendstoUniformlyOn (fun i => iteratedFDeriv ℝ j (f i))
      (iteratedFDeriv ℝ j g) l s) (hp : Tendsto p l (𝓝[s] x)) :
    JetTendsto n l f g p x :=
  ⟨hf, hg, fun j hj => (hu j hj).tendsto_comp
    (hg.continuousAt_iteratedFDeriv (by simp)).continuousWithinAt hp⟩

theorem mono (h : JetTendsto n l f g p x) (hm : m ≤ n) : JetTendsto m l f g p x :=
  ⟨h.smooth, h.limit, fun j hj => h.jet j (hj.trans hm)⟩

theorem reindex {κ : Type*} {k : Filter κ} {φ : κ → ι}
    (h : JetTendsto n l f g p x) (hφ : Tendsto φ k l) :
    JetTendsto n k (f ∘ φ) g (p ∘ φ) x :=
  ⟨hφ.eventually h.smooth, h.limit, fun j hj => (h.jet j hj).comp hφ⟩

theorem value (h : JetTendsto n l f g p x) :
    Tendsto (fun i => f i (p i)) l (𝓝 (g x)) := by
  have ht := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp
    (h.jet 0 (Nat.zero_le _))
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using ht

theorem fixed (hp : Tendsto p l (𝓝 x)) (hg : ContDiffAt ℝ ∞ g x)
    (hgs : ∀ᶠ i in l, ContDiffAt ℝ ∞ g (p i)) :
    JetTendsto n l (fun _ => g) g p x :=
  ⟨hgs, hg, fun j _ => (hg.continuousAt_iteratedFDeriv (by simp)).tendsto.comp hp⟩

theorem differentiate (h : JetTendsto (n+1) l f g p x) :
    JetTendsto n l (fun i => fderiv ℝ (f i)) (fderiv ℝ g) p x := by
  refine ⟨h.smooth.mono fun _ hi => hi.fderiv_right (by simp),
    h.limit.fderiv_right (by simp), ?_⟩
  intro j hj
  have ht := ((continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.tendsto _).comp
    (h.jet (j+1) (Nat.succ_le_succ hj))
  simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using ht

/-- Pass the limits through the finite ordered-partition sum in the chain rule. -/
theorem comp {u : ι → F → G} {v : F → G}
    (hu : JetTendsto n l u v (fun i => f i (p i)) (g x)) (hf : JetTendsto n l f g p x) :
    JetTendsto n l (fun i => u i ∘ f i) (v ∘ g) p x := by
  refine ⟨(hu.smooth.and hf.smooth).mono fun _ hi => hi.1.comp _ hi.2,
    hu.limit.comp x hf.limit, ?_⟩
  intro j hj
  have hj' : (j : WithTop ℕ∞) ≤ ∞ := by simp
  rw [iteratedFDeriv_comp hu.limit hf.limit hj']
  apply Tendsto.congr' (f₁ := fun i =>
    (ftaylorSeries ℝ (u i) (f i (p i))).taylorComp (ftaylorSeries ℝ (f i) (p i)) j)
  · filter_upwards [hu.smooth, hf.smooth] with i hi hi'
    exact (iteratedFDeriv_comp hi hi' hj').symm
  apply tendsto_finsetSum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  have ht : Tendsto (fun i => fun a => iteratedFDeriv ℝ (c.partSize a) (f i) (p i))
      l (𝓝 fun a => iteratedFDeriv ℝ (c.partSize a) g x) :=
    tendsto_pi_nhds.mpr fun a => hf.jet _ ((c.partSize_le a).trans hj)
  exact (B.continuous_uncurry_of_multilinear.tendsto _).comp
    ((hu.jet c.length (c.length_le.trans hj)).prodMk_nhds ht)

theorem prodMk {u : ι → E → G} {v : E → G}
    (h : JetTendsto n l f g p x) (hu : JetTendsto n l u v p x) :
    JetTendsto n l (fun i y => (f i y, u i y)) (fun y => (g y, v y)) p x := by
  refine ⟨(h.smooth.and hu.smooth).mono fun _ hi => hi.1.prodMk hi.2,
    h.limit.prodMk hu.limit, ?_⟩
  intro j hj
  have hj' : (j : WithTop ℕ∞) ≤ ∞ := by simp
  rw [iteratedFDeriv_prodMk h.limit hu.limit hj']
  have ht := ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => E) F G).continuous.tendsto _).comp
    ((h.jet j hj).prodMk_nhds (hu.jet j hj))
  refine ht.congr' ?_
  filter_upwards [h.smooth, hu.smooth] with i hi hu'
  exact (iteratedFDeriv_prodMk hi hu' hj').symm

theorem postcomp (h : JetTendsto n l f g p x) {v : F → G} (hv : ContDiff ℝ ∞ v) :
    JetTendsto n l (fun i => v ∘ f i) (v ∘ g) p x :=
  comp (fixed h.value hv.contDiffAt (Eventually.of_forall fun _ => hv.contDiffAt)) h

theorem direction (h : JetTendsto (n+1) l f g p x) (w : E) :
    JetTendsto n l (fun i y => fderiv ℝ (f i) y w) (fun y => fderiv ℝ g y w) p x :=
  h.differentiate.postcomp (ContinuousLinearMap.apply ℝ F w).contDiff

theorem mul {u v : ι → E → ℝ} {r s : E → ℝ}
    (hu : JetTendsto n l u r p x) (hv : JetTendsto n l v s p x) :
    JetTendsto n l (fun i y => u i y * v i y) (fun y => r y * s y) p x :=
  (hu.prodMk hv).postcomp (v := fun q : ℝ × ℝ => q.1 * q.2) (by fun_prop)

end JetTendsto

open CliffordGaussianReturn Submission.Lib.CliffordProfile
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordPolynomial

section Section
variable {m : ℕ} {P : X → ℝ}

theorem signed_smooth (h : SignedPoly m P) : ContDiff ℝ ∞ P := by
  obtain ⟨p, _, hp⟩ := h.1
  rw [funext hp]
  clear *- p
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add _ _ ha hb => simp only [MvPolynomial.eval_add]; exact ha.add hb
  | mul_X _ j ha =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact ha.mul (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) j)

def radius (q : Point) := Real.sqrt (dot q.1 q.1 + q.2)

def normalize (q : Point) : X := (radius q)⁻¹ • q.1

theorem radius_embed (y : X) : radius (embed y) = 1 := by
  change Real.sqrt (dot y y + (1 - dot y y)) = 1
  rw [add_sub_cancel, Real.sqrt_one]

theorem normalize_embed (y : X) : normalize (embed y) = y := by
  rw [normalize, radius_embed, inv_one, one_smul]
  rfl

theorem lift_embed (P : X → ℝ) (y : X) : lift P (embed y) = P y := by
  change radius (embed y) * P (normalize (embed y)) = P y
  rw [radius_embed, normalize_embed, one_mul]

theorem cont_embed : Continuous embed := by delta embed dot; fun_prop

theorem radius_smooth {q : Point} (hq : 0 < dot q.1 q.1 + q.2) :
    ContDiffAt ℝ ∞ radius q :=
  (show ContDiffAt ℝ ∞ (fun z : Point => dot z.1 z.1 + z.2) q by delta dot; fun_prop).sqrt
    hq.ne'

theorem normalize_smooth {q : Point} (hq : 0 < dot q.1 q.1 + q.2) :
    ContDiffAt ℝ ∞ normalize q :=
  ((radius_smooth hq).inv (Real.sqrt_pos.mpr hq).ne').smul contDiffAt_fst

theorem pos_embed (y : X) : 0 < dot (embed y).1 (embed y).1 + (embed y).2 := by
  change 0 < dot y y + (1 - dot y y)
  rw [add_sub_cancel]
  exact zero_lt_one

theorem lift_near (h : ContDiff ℝ ∞ P) (y : X) :
    ∀ᶠ q in 𝓝 (embed y), ContDiffAt ℝ ∞ (lift P) q := by
  have hc : Continuous (fun z : Point => dot z.1 z.1 + z.2) := by delta dot; fun_prop
  filter_upwards [(hc.tendsto _).eventually (lt_mem_nhds (pos_embed y))] with q hq
  exact (radius_smooth hq).mul (h.contDiffAt.comp q (normalize_smooth hq))

/-- Convergence along a sequence on the ball passes to the weighted lifts
at the corresponding section points, including points at the rim. -/
theorem lift_jets {l : Filter ι} {A : ι → X → ℝ} {y : X} {z : ι → X}
    (hz : Tendsto z l (𝓝 y)) (h : JetTendsto m l A P z y) :
    JetTendsto m l (fun i => lift (A i)) (lift P) (fun i => embed (z i)) (embed y) := by
  have he := (cont_embed.tendsto y).comp hz
  have hn : JetTendsto m l (fun _ => normalize) normalize (fun i => embed (z i)) (embed y) :=
    JetTendsto.fixed he (normalize_smooth (pos_embed _))
      (Eventually.of_forall fun _ => normalize_smooth (pos_embed _))
  have hr : JetTendsto m l (fun _ => radius) radius (fun i => embed (z i)) (embed y) :=
    JetTendsto.fixed he (radius_smooth (pos_embed _))
      (Eventually.of_forall fun _ => radius_smooth (pos_embed _))
  have ht : JetTendsto m l A P (fun i => normalize (embed (z i))) (normalize (embed y)) := by
    simpa only [normalize_embed] using h
  exact hr.mul (ht.comp hn)

end Section

section Operator
variable {l : Filter ι} {H V W : ι → Profile} {A B C : Profile} {p : ι → Point} {x : Point}

theorem tendsto_gx (h : JetTendsto 2 l H A p x) :
    Tendsto (fun i => gx (H i) (p i)) l (𝓝 (gx A x)) :=
  tendsto_pi_nhds.mpr fun j => (h.direction (space j)).value

theorem tendsto_dot {u v : ι → X} {a b : X} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun i => dot (u i) (v i)) l (𝓝 (dot a b)) := by
  delta dot
  exact tendsto_finsetSum _ fun j _ =>
    (tendsto_pi_nhds.mp hu j).mul (tendsto_pi_nhds.mp hv j)

theorem tendsto_trilinear (h : JetTendsto 2 l H A p x)
    (v : JetTendsto 2 l V B p x) (w : JetTendsto 2 l W C p x) :
    Tendsto (fun i => trilinear (H i) (V i) (W i) (p i)) l (𝓝 (trilinear A B C x)) := by
  have ha := tendsto_gx h
  have hb := tendsto_gx v
  have hd (j k : Idx) : Tendsto (fun i => dxx (W i) (p i) j k) l (𝓝 (dxx C x j k)) :=
    ((w.direction (space k)).direction (space j)).value
  delta trilinear contraction
  exact (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
    (tendsto_pi_nhds.mp ha j).mul (((tendsto_pi_nhds.mp hb j).mul (hd k k)).sub
      ((tendsto_pi_nhds.mp hb k).mul (hd k j)))).add
    ((tendsto_const_nhds.mul (tendsto_dot ha hb)).mul (w.direction timeDir).value)

theorem tendsto_equation (h : JetTendsto 2 l H A p x) :
    Tendsto (fun i => equation 0 (H i) (p i)) l (𝓝 (equation 0 A x)) := by
  rw [equation_eq h.limit]
  exact (tendsto_trilinear h h h).congr' (h.smooth.mono fun _ hi => (equation_eq hi).symm)

theorem tendsto_linear (h : JetTendsto 2 l H A p x) (v : JetTendsto 2 l V B p x) :
    Tendsto (fun i => linear (H i) (V i) (p i)) l (𝓝 (linear A B x)) :=
  ((tendsto_trilinear v h h).add (tendsto_trilinear h v h)).add (tendsto_trilinear h h v)

theorem tendsto_R (h : JetTendsto 3 l H A p x)
    (hh : ∀ᶠ i in l, ∀ᶠ q in 𝓝 (p i), ContDiffAt ℝ ∞ (H i) q)
    (ha : ∀ᶠ q in 𝓝 x, ContDiffAt ℝ ∞ A q) :
    Tendsto (fun i => R (H i) (p i)) l (𝓝 (R A x)) := by
  have h' := h.mono (show 2 ≤ 3 by decide)
  have hu : Tendsto (fun i => gx (equation 0 (H i)) (p i)) l (𝓝 (gx (equation 0 A) x)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun i => dir (space j) (equation 0 (H i)) (p i)) l
      (𝓝 (dir (space j) (equation 0 A) x))
    rw [dir_equation ha]
    exact (tendsto_linear h' (h.direction (space j))).congr'
      (hh.mono fun _ hi => (dir_equation hi _).symm)
  have he (D : Profile) (q : Point) : R D q = dot (gx D q) (gx (equation 0 D) q) :=
    fderiv_dot _ _ _
  simp only [he]
  exact tendsto_dot (tendsto_gx h') hu

/-- Convergence of the moving-level linearization uses three derivatives
of the profile and two of the variation. Smoothness near the points is
needed for the spatial derivative of the nonlinear operator. -/
theorem tendsto_jacobi (h : JetTendsto 3 l H A p x) (v : JetTendsto 2 l V B p x)
    (hh : ∀ᶠ i in l, ∀ᶠ q in 𝓝 (p i), ContDiffAt ℝ ∞ (H i) q)
    (ha : ∀ᶠ q in 𝓝 x, ContDiffAt ℝ ∞ A q) :
    Tendsto (fun i => jacobi (H i) (V i) (p i)) l (𝓝 (jacobi A B x)) := by
  have h' := h.mono (show 2 ≤ 3 by decide)
  have hg := tendsto_gx h'
  exact ((tendsto_dot hg hg).mul (tendsto_linear h' v)).sub
    (v.value.mul (tendsto_R h hh ha))

end Operator

end Submission.Lib.CliffordJets
