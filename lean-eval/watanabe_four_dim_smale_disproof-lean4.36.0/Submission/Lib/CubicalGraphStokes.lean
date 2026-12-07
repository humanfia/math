-- Adapted from: here:o011
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Submission.Lib.DiskGraphCalculus
import Submission.Lib.ClutchingCylinder

/-!
# The boundary formula on a cubical configuration chart

The coordinate Stokes formula only requires continuity of the extended form on
the closed box and closedness on its interior. Thus it also applies when the
edge projections themselves are only defined on the interior, provided their
product extends continuously to every face.
-/

namespace Submission.Lib.CubicalGraphStokes

open Set Filter MeasureTheory
open Submission.Lib.TetrahedronIntegral
open scoped ContDiff

noncomputable section

abbrev Coord (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

def coordinateFrame (i : Fin n) : Coord n := Pi.single i 1

/-- Integral of an n-form on a coordinate face, with the remaining
coordinates in increasing order. The boundary sign is applied by Stokes. -/
def faceIntegral (a b : Coord (n+1)) (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ)
    (i : Fin (n+1)) (c : ℝ) : ℝ :=
  ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    A (i.insertNth c y) (i.removeNth coordinateFrame)

/-- The signed sum of the face integrals of a closed form vanishes. -/
theorem box_stokes_closed (a b : Coord (n+1)) (hab : a ≤ b)
    (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ)
    (hcont : ContinuousOn A (Icc a b))
    (hclosed : ∀ x ∈ Set.pi univ (fun i ↦ Ioo (a i) (b i)),
      DifferentiableAt ℝ A x ∧ extDeriv A x = 0) :
    ∑ i : Fin (n+1), (-1 : ℝ) ^ i.val * (faceIntegral a b A i (b i) - faceIntegral a b A i (a i)) =
      0 := by
  classical
  let O := Set.pi univ (fun i ↦ Ioo (a i) (b i))
  let coeff (i : Fin (n+1)) (x : Coord (n+1)) := A x (i.removeNth coordinateFrame)
  let sign (i : Fin (n+1)) := (-1 : ℝ) ^ i.val
  let flux (i : Fin (n+1)) (x : Coord (n+1)) := sign i * coeff i x
  let D (i : Fin (n+1)) (x : Coord (n+1)) : Coord (n+1) →L[ℝ] ℝ :=
    if x ∈ O then sign i • fderiv ℝ (coeff i) x else 0
  have hdiv (x : Coord (n+1)) : (∑ i, D i x (coordinateFrame i)) = 0 := by
    by_cases hx : x ∈ O
    · have h := extDeriv_apply (hclosed x hx).1 coordinateFrame
      rw [(hclosed x hx).2] at h
      simpa [D, hx, sign, coeff, zsmul_eq_mul] using h.symm
    · simp [D, hx]
  have hc (i) : ContinuousOn (flux i) (Icc a b) :=
    continuousOn_const.mul ((ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).continuous.comp_continuousOn hcont)
  have hd (x : Coord (n+1)) (hx : x ∈ O) (i : Fin (n+1)) : HasFDerivAt (flux i) (D i x) x := by
    have hcoeff : DifferentiableAt ℝ (coeff i) x :=
      (ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).differentiableAt.comp x (hclosed x hx).1
    simpa only [D, ite_eq_left hx] using hcoeff.hasFDerivAt.const_mul (sign i)
  have hi : IntegrableOn (fun x ↦ ∑ i, D i x (coordinateFrame i)) (Icc a b) := by
    simp_rw [hdiv]
    exact integrableOn_zero
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab flux D ∅ countable_empty hc
    (fun x hx i ↦ hd x hx.1 i) hi
  change (∫ x in Icc a b, ∑ i, D i x (coordinateFrame i)) = _ at h
  simpa only [hdiv, integral_zero, flux, integral_const_mul, ← mul_sub, faceIntegral, coeff, sign]
    using h.symm

open Submission.Lib Submission.Lib.ClutchingCylinder Submission.Lib.DiskGraphCalculus

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}

private theorem smoothAt_pull {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {A : ThreeForm Y} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hA : ContDiffAt ℝ ∞ A (f x)) :
    ContDiffAt ℝ ∞ (pull f A) x := by
  have h := ContinuousAlternatingMap.analyticOnNhd_compContinuousLinearMapCLM
    (𝕜 := ℝ) (ι := Fin 3) (G := ℝ) (Set.univ : Set (X →L[ℝ] Y))
  exact (h.contDiff.contDiffAt.comp x (hf.fderiv_right (by simp))).clm_apply (hA.comp x hf)

theorem smoothAt_cylinderPair (w : Extension H u v) {z : ℝ × PairChart}
    (ht : z.1 ∈ Icc 0 1) (hb : z.2.1 ∈ square) (hsep : z.2.2.1 ≠ z.2.2.2) :
    ContDiffAt ℝ ∞ (pairForm w.form) z := by
  let d (y : ℝ × PairChart) := y.2.2.2 - y.2.2.1
  let F (y : ℝ × PairChart) : ℝ × PolarChart :=
    (y.1, y.2.1, y.2.2.1, ‖d y‖, NormedSpace.normalize (d y))
  have hn : d z ≠ 0 := sub_ne_zero.mpr hsep.symm
  have hd : ContDiffAt ℝ ∞ d z := by unfold d; fun_prop
  have hr := (contDiffAt_norm (n := ∞) ℝ hn).comp z hd
  have hdirec : ContDiffAt ℝ ∞ (fun y ↦ NormedSpace.normalize (d y)) z :=
    (hr.inv (norm_ne_zero_iff.mpr hn)).smul hd
  have hF : ContDiffAt ℝ ∞ F z := by
    unfold F
    exact contDiffAt_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk
      ((by fun_prop : ContDiffAt ℝ ∞ (fun y : ℝ × PairChart ↦ y.2.2.1) z).prodMk (hr.prodMk hdirec)))
  exact smoothAt_pull hF (w.smooth _ ht _ hb (norm_nonneg _) (NormedSpace.norm_normalize_eq_one_iff.mpr hn))

/-- The six pulled-back edge forms of a cylinder, ordered as in the scalar
density and with slots numbered from zero to seventeen. -/
def cylinderGraphForm (A : ThreeForm (ℝ × PolarChart)) (f : Fin 6 → P → ℝ × PairChart)
    (x : P) : P [⋀^Fin 18]→L[ℝ] ℝ :=
  numberedEdgeWedge finProdFinEquiv (fun i ↦ pull (f i) (pairForm A) x)

private theorem differentiableAt_numberedWedge {k m : ℕ} (e : Fin k × Fin 3 ≃ Fin m)
    (A : Fin k → ThreeForm P) {x : P} (hA : ∀ i, DifferentiableAt ℝ (A i) x) :
    DifferentiableAt ℝ (fun y ↦ numberedEdgeWedge e (A · y)) x :=
  (reindexSlots (P := P) e).differentiableAt.comp x
    (((contDiff_edgeWedge (r := ∞)).differentiable (by simp) _).comp x (differentiableAt_pi.mpr hA))

/-- Closedness in a chart whose six edges evaluate on admissible pairs,
including all three parameter directions. -/
theorem cylinderGraphForm_closed (w : Extension H u v) (f : Fin 6 → P → ℝ × PairChart)
    {x : P} (hf : ∀ i, ContDiffAt ℝ ∞ (f i) x)
    (hpair : ∀ i, (f i x).1 ∈ Icc 0 1 ∧ (f i x).2.1 ∈ square ∧
      (f i x).2.2.1 ≠ (f i x).2.2.2) :
    DifferentiableAt ℝ (cylinderGraphForm w.form f) x ∧ extDeriv (cylinderGraphForm w.form f) x = 0 := by
  let A (i : Fin 6) := pull (f i) (pairForm w.form)
  have hs (i : Fin 6) := smoothAt_cylinderPair w (hpair i).1 (hpair i).2.1 (hpair i).2.2
  have hA (i : Fin 6) : DifferentiableAt ℝ (A i) x :=
    (smoothAt_pull (hf i) (hs i)).differentiableAt (by simp)
  constructor
  · exact differentiableAt_numberedWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)
      (fun i ↦ pull (f i) (pairForm w.form)) hA
  · apply extDeriv_numberedEdgeWedge (n := 17) finProdFinEquiv A hA
    intro i
    change extDeriv (fun y ↦ (pairForm w.form (f i y)).compContinuousLinearMap (fderiv ℝ (f i) y)) x = 0
    rw [extDeriv_pullback ((hs i).differentiableAt (by simp)) (hf i) (by simp),
      w.closed _ (hpair i).1 (hpair i).2.1 (hpair i).2.2]
    ext
    rfl

private theorem pull_chain {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y} {g : Y → Z} {x : X}
    (A : ThreeForm Z) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    pull (g ∘ f) A x = pull f (pull g A) x := by
  delta pull
  rw [fderiv_comp x hg hf]
  rfl

private theorem numberedWedge_eval {k m : ℕ} (e : Fin k × Fin 3 ≃ Fin m)
    (a : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin m → P) :
    numberedEdgeWedge e a v = DiskGraphForms.edgeWedge a (fun i ↦ v (e i)) := rfl

private theorem numberedWedge_congr_apply {k m : ℕ} (e : Fin k × Fin 3 ≃ Fin m)
    (a b : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin m → P) (w : Fin k × Fin 3 → P)
    (he : ∀ i, a i = b i) (hw : ∀ i, v (e i) = w i) :
    numberedEdgeWedge e a v = DiskGraphForms.edgeWedge b w := by
  rw [numberedWedge_eval, funext he, funext hw]

/-- Restricting the cylinder at an end gives the original scalar density
with its specified coordinate basis and wedge normalization. -/
theorem cylinder_end_density {A : ThreeForm (ℝ × PolarChart)} {b : ℝ} {B : ThreeForm PolarChart}
    (ht : EndTrace A b B) {z : Total} (hz : z ∈ configurations) :
    cylinderGraphForm A (fun i y ↦ (b, edgeProjection i y)) z (EuclideanSpace.basisFun (Fin 18) ℝ) =
      density B z := by
  have he (i : Fin 6) : pull (fun y ↦ (b, edgeProjection i y)) (pairForm A) z =
      pull (edgeProjection i) (interior B) z := by
    have hi : DifferentiableAt ℝ (edgeProjection i) z := by
      suffices h : ContDiff ℝ ∞ (edgeProjection i) from h.differentiable (by simp) z
      delta edgeProjection vertex parameter
      fun_prop
    have hn : (edgeProjection i z).2.1 ≠ (edgeProjection i z).2.2 := by
      apply hz.2.ne
      fin_cases i <;> decide
    change pull (Prod.mk b ∘ edgeProjection i) (pairForm A) z = _
    rw [pull_chain _ hi (differentiableAt_const _ |>.prodMk differentiableAt_id)]
    exact congrArg (fun w => w.compContinuousLinearMap (fderiv ℝ (edgeProjection i) z))
      (ht _ hz.1 hn)
  delta cylinderGraphForm density
  apply numberedWedge_congr_apply
  · exact he
  · intro i
    rfl

private theorem numberedWedge_rank_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {k m : ℕ} (e : Fin k × Fin 3 ≃ Fin m) (h : Module.finrank ℝ Y < m)
    (a : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (β : Fin k → Y [⋀^Fin 3]→L[ℝ] ℝ)
    (L : P →L[ℝ] Y) (ha : ∀ i, a i = (β i).compContinuousLinearMap L) :
    numberedEdgeWedge e a = 0 := by
  have hcard : Module.finrank ℝ Y < Fintype.card (Fin k × Fin 3) := by
    simpa [Fintype.card_congr e] using h
  have hzero : DiskGraphForms.edgeWedge β = 0 := by
    ext w
    exact (DiskGraphForms.edgeWedge β).toAlternatingMap.map_linearDependent w
      (fun hlin ↦ hcard.not_ge hlin.fintype_card_le_finrank)
  rw [numberedEdgeWedge, funext ha, DiskGraphForms.edgeWedge_pullback, hzero]
  exact (reindexSlots e).map_zero

/-- On each of the four parameter sides, all edge forms factor through the
same four transformed vertices. Their eighteen-form vanishes for dimensional
reasons, including on the transition side. -/
theorem cylinder_side_zero {A : ThreeForm (ℝ × PolarChart)} {side : ℝ → Base} {g : ℝ × ℝ × E → E}
    (ht : ClutchingCylinder.SideTrace A side g) (hs : ContDiff ℝ ∞ side) (hg : ContDiff ℝ ∞ g)
    (a b : Fin 6 → Fin 4) {r t : P → ℝ} {vtx : Fin 4 → P → E} {x : P}
    (hr : DifferentiableAt ℝ r x) (ht' : DifferentiableAt ℝ t x)
    (hv : ∀ j, DifferentiableAt ℝ (vtx j) x) (hparam : r x ∈ Icc 0 1 ∧ t x ∈ Icc 0 1)
    (hsep : ∀ i, vtx (a i) x ≠ vtx (b i) x) :
    cylinderGraphForm A (fun i y ↦ (r y, side (t y), vtx (a i) y, vtx (b i) y)) x = 0 := by
  let pts (y : P) (j : Fin 4) := g (r y, t y, vtx j y)
  let L (i : Fin 6) : (Fin 4 → E) →L[ℝ] E :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ E) (b i) -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ E) (a i)
  let β (i : Fin 6) := (DiskAngular.normalizedAngular (L i (pts x))).compContinuousLinearMap (L i)
  have hpts : DifferentiableAt ℝ pts x := differentiableAt_pi.mpr fun j ↦
    (hg.differentiable (by simp) _).comp x (hr.prodMk (ht'.prodMk (hv j)))
  apply numberedWedge_rank_zero (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)
    (Y := Fin 4 → E) (by norm_num [Module.finrank_pi_fintype, E, FixedDisk.V]) _ β (fderiv ℝ pts x)
  intro i
  let src (y : P) := (r y, t y, vtx (a i) y, vtx (b i) y)
  let ins (y : ℝ × ℝ × E × E) := (y.1, side y.2.1, y.2.2)
  let diff (y : ℝ × ℝ × E × E) := g (y.1, y.2.1, y.2.2.2) - g (y.1, y.2.1, y.2.2.1)
  have hsrc : DifferentiableAt ℝ src x := hr.prodMk (ht'.prodMk ((hv _).prodMk (hv _)))
  have hside := hs.differentiable (by simp)
  have hg' := hg.differentiable (by simp)
  have hins : DifferentiableAt ℝ ins (src x) := by unfold ins; fun_prop
  have hd : DifferentiableAt ℝ diff (src x) := by unfold diff; fun_prop
  have hface : pull ins (pairForm A) (src x) = pull diff DiskAngular.normalizedAngular (src x) :=
    ht _ hparam.1 hparam.2 (hsep i)
  change pull (ins ∘ src) (pairForm A) x = _
  rw [pull_chain _ hsrc hins]
  calc
    _ = pull src (pull diff DiskAngular.normalizedAngular) x :=
      congrArg (fun w => w.compContinuousLinearMap (fderiv ℝ src x)) hface
    _ = pull (diff ∘ src) DiskAngular.normalizedAngular x := (pull_chain _ hsrc hd).symm
    _ = _ := by
      rw [show diff ∘ src = L i ∘ pts from rfl]
      delta pull
      rw [fderiv_comp x (L i).differentiableAt hpts, (L i).fderiv]
      rfl

/-- Stokes for a continuous extension of the graph form to a closed
nineteen-dimensional box. The configuration maps are only required to be
smooth and collision-free on its open interior. -/
theorem cylinderBox_stokes (w : Extension H u v) (a b : Coord 19) (hab : a ≤ b)
    (A : Coord 19 → Coord 19 [⋀^Fin 18]→L[ℝ] ℝ) (f : Fin 6 → Coord 19 → ℝ × PairChart)
    (hA : ContinuousOn A (Icc a b))
    (htrace : EqOn A (cylinderGraphForm w.form f) (Set.pi univ (fun i ↦ Ioo (a i) (b i))))
    (hf : ∀ x ∈ Set.pi univ (fun i ↦ Ioo (a i) (b i)), ∀ i, ContDiffAt ℝ ∞ (f i) x)
    (hpair : ∀ x ∈ Set.pi univ (fun i ↦ Ioo (a i) (b i)), ∀ i,
      (f i x).1 ∈ Icc 0 1 ∧ (f i x).2.1 ∈ square ∧ (f i x).2.2.1 ≠ (f i x).2.2.2) :
    ∑ i : Fin 19, (-1 : ℝ) ^ i.val * (faceIntegral a b A i (b i) - faceIntegral a b A i (a i)) =
      0 := by
  apply box_stokes_closed a b hab A hA
  intro x hx
  have ho : IsOpen (Set.pi univ (fun i ↦ Ioo (a i) (b i))) := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
  have he := htrace.eventuallyEq_of_mem (ho.mem_nhds hx)
  have hh := cylinderGraphForm_closed w f (hf x hx) (hpair x hx)
  exact ⟨hh.1.congr_of_eventuallyEq he, he.extDeriv_eq.trans hh.2⟩

end

end Submission.Lib.CubicalGraphStokes
