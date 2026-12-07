import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Ring

/-!
# The differential-ring identities for smooth functions at an interior point

Germs at `p₀` of functions smooth near `p₀` form a commutative `ℝ`-algebra on which the
partial derivatives are commuting derivations. The abstract identities of `Ring.lean` therefore
hold for the concrete curvature formulas built from partial derivatives `pd s v` at any point
`p₀` interior to `s`.

## Implementation

Instead of germs we use the open neighbourhood `U = interior s` of `p₀` directly: the
`ℝ`-algebra `U → ℝ` of functions on `U` has the subalgebra `LocAlg.smoothAlg U` of functions that
are smooth on `U` (through their extension by zero), and partial derivatives (`LocAlg.dU`) are
commuting derivations of it (`LocAlg.dDer`). Restriction to `U` (`LocAlg.resU`) is an algebra
homomorphism intertwining `pd s v` with `LocAlg.dU U v`, and all the curvature formulas are natural
with respect to such homomorphisms (`LocAlg.ricci_map`, ...).
-/

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

namespace LocAlg

/-! ### Naturality of the curvature formulas -/

section Naturality

variable {R R' : Type*} [CommRing R] [Algebra ℝ R] [CommRing R'] [Algebra ℝ R'] {n : ℕ}

theorem chrisK_map (φ : R →ₐ[ℝ] R') (d : Fin n → R → R) (d' : Fin n → R' → R')
    (hφ : ∀ k x, φ (d k x) = d' k (φ x)) (g : Fin n → Fin n → R) (i j k : Fin n) :
    φ (chrisK d g i j k) = chrisK d' (fun a b => φ (g a b)) i j k := by
  simp only [chrisK, map_smul, map_add, map_sub, hφ]

theorem christ_map (φ : R →ₐ[ℝ] R') (d : Fin n → R → R) (d' : Fin n → R' → R')
    (hφ : ∀ k x, φ (d k x) = d' k (φ x)) (g P : Fin n → Fin n → R) (k i j : Fin n) :
    φ (christ d g P k i j) =
      christ d' (fun a b => φ (g a b)) (fun a b => φ (P a b)) k i j := by
  simp only [christ, map_sum, map_mul, chrisK_map φ d d' hφ]

theorem riemLow_map (φ : R →ₐ[ℝ] R') (d : Fin n → R → R) (d' : Fin n → R' → R')
    (hφ : ∀ k x, φ (d k x) = d' k (φ x)) (g P : Fin n → Fin n → R) (i j k l : Fin n) :
    φ (riemLow d g P i j k l) =
      riemLow d' (fun a b => φ (g a b)) (fun a b => φ (P a b)) i j k l := by
  simp only [riemLow, map_sum, map_mul, map_add, map_sub, hφ, chrisK_map φ d d' hφ]

theorem ricci_map (φ : R →ₐ[ℝ] R') (d : Fin n → R → R) (d' : Fin n → R' → R')
    (hφ : ∀ k x, φ (d k x) = d' k (φ x)) (g P : Fin n → Fin n → R) (j k : Fin n) :
    φ (ricci d g P j k) = ricci d' (fun a b => φ (g a b)) (fun a b => φ (P a b)) j k := by
  simp only [ricci, map_sum, map_mul, riemLow_map φ d d' hφ]

theorem scal_map (φ : R →ₐ[ℝ] R') (d : Fin n → R → R) (d' : Fin n → R' → R')
    (hφ : ∀ k x, φ (d k x) = d' k (φ x)) (g P : Fin n → Fin n → R) :
    φ (scal d g P) = scal d' (fun a b => φ (g a b)) (fun a b => φ (P a b)) := by
  simp only [scal, map_sum, map_mul, ricci_map φ d d' hφ]

theorem lap_map (φ : R →ₐ[ℝ] R') (d : Fin n → R → R) (d' : Fin n → R' → R')
    (hφ : ∀ k x, φ (d k x) = d' k (φ x)) (g P : Fin n → Fin n → R) (f : R) :
    φ (lap d g P f) = lap d' (fun a b => φ (g a b)) (fun a b => φ (P a b)) (φ f) := by
  simp only [lap, map_sum, map_mul, map_sub, hφ, christ_map φ d d' hφ]

theorem ricSq_map (φ : R →ₐ[ℝ] R') (d : Fin n → R → R) (d' : Fin n → R' → R')
    (hφ : ∀ k x, φ (d k x) = d' k (φ x)) (g P : Fin n → Fin n → R) :
    φ (ricSq d g P) = ricSq d' (fun a b => φ (g a b)) (fun a b => φ (P a b)) := by
  simp only [ricSq, map_sum, map_mul, ricci_map φ d d' hφ]

end Naturality

/-! ### Functions on a set: extension by zero and restriction -/

section Restriction

variable {X : Type*}

open Classical in
/-- Extension by zero of a function on `U`. -/
noncomputable def extU (U : Set X) (h : U → ℝ) : X → ℝ :=
  fun q => if hq : q ∈ U then h ⟨q, hq⟩ else 0

theorem extU_coe {U : Set X} (h : U → ℝ) (q : U) : extU U h q = h q := by
  simp [extU]

theorem extU_mul (U : Set X) (h₁ h₂ : U → ℝ) : extU U (h₁ * h₂) = extU U h₁ * extU U h₂ := by
  funext q; by_cases hq : q ∈ U <;> simp [extU, hq]

theorem extU_add (U : Set X) (h₁ h₂ : U → ℝ) : extU U (h₁ + h₂) = extU U h₁ + extU U h₂ := by
  funext q; by_cases hq : q ∈ U <;> simp [extU, hq]

theorem extU_smul (U : Set X) (c : ℝ) (h : U → ℝ) : extU U (c • h) = c • extU U h := by
  funext q; by_cases hq : q ∈ U <;> simp [extU, hq]

/-- Restriction of functions to `U`, as an algebra homomorphism. -/
def resU (U : Set X) : (X → ℝ) →ₐ[ℝ] (U → ℝ) where
  toFun f q := f q
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem resU_apply (U : Set X) (f : X → ℝ) (q : U) : resU U f q = f q := rfl

theorem extU_resU {U : Set X} (f : X → ℝ) : EqOn (extU U (resU U f)) f U := fun q hq => by
  simp [extU, hq, resU_apply]

end Restriction

/-! ### Partial derivatives as commuting derivations of smooth functions on an open set -/

section Calculus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Partial derivative of a function on `U` (through its extension by zero). -/
noncomputable def dU (U : Set X) (v : X) (h : U → ℝ) : U → ℝ :=
  fun q => fderiv ℝ (extU U h) q v

theorem dU_apply (U : Set X) (v : X) (h : U → ℝ) (q : U) :
    dU U v h q = fderiv ℝ (extU U h) q v := rfl

/-- Functions on `U` whose extension by zero is smooth on `U`. -/
def smoothAlg (U : Set X) : Subalgebra ℝ (U → ℝ) where
  carrier := {h | ContDiffOn ℝ ∞ (extU U h) U}
  mul_mem' {a b} ha hb := by
    rw [mem_ofPred_eq, extU_mul] at *
    exact ha.mul hb
  add_mem' {a b} ha hb := by
    rw [mem_ofPred_eq, extU_add] at *
    exact ha.add hb
  algebraMap_mem' r := by
    show ContDiffOn ℝ ∞ (extU U (algebraMap ℝ (U → ℝ) r)) U
    exact (contDiffOn_const (c := r)).congr (fun q hq => by simp [extU, hq])

theorem mem_smoothAlg {U : Set X} {h : U → ℝ} :
    h ∈ smoothAlg U ↔ ContDiffOn ℝ ∞ (extU U h) U := Iff.rfl

theorem eq_of_val_eq {U : Set X} {x y : smoothAlg U}
    (h : (smoothAlg U).val x = (smoothAlg U).val y) : x = y :=
  Subtype.val_injective h

theorem smooth_differentiableAt {U : Set X} (hU : IsOpen U) {h : U → ℝ} (hh : h ∈ smoothAlg U)
    {q : X} (hq : q ∈ U) : DifferentiableAt ℝ (extU U h) q :=
  ((mem_smoothAlg.1 hh).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)

theorem dU_mem {U : Set X} (hU : IsOpen U) (v : X) {h : U → ℝ} (hh : h ∈ smoothAlg U) :
    dU U v h ∈ smoothAlg U := by
  have h1 : ContDiffOn ℝ ∞ (fun q => fderiv ℝ (extU U h) q v) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 (mem_smoothAlg.1 hh)).2.clm_apply
      contDiffOn_const
  exact h1.congr (fun q hq => by simp [extU, hq, dU])

theorem dU_add {U : Set X} (hU : IsOpen U) (v : X) {a b : U → ℝ} (ha : a ∈ smoothAlg U)
    (hb : b ∈ smoothAlg U) : dU U v (a + b) = dU U v a + dU U v b := by
  funext q
  simp only [dU_apply, extU_add, Pi.add_apply]
  rw [fderiv_add (smooth_differentiableAt hU ha q.2) (smooth_differentiableAt hU hb q.2)]
  rfl

theorem dU_smul {U : Set X} (hU : IsOpen U) (v : X) (c : ℝ) {a : U → ℝ}
    (ha : a ∈ smoothAlg U) : dU U v (c • a) = c • dU U v a := by
  funext q
  simp only [dU_apply, extU_smul, Pi.smul_apply]
  rw [fderiv_const_smul (smooth_differentiableAt hU ha q.2)]
  rfl

theorem dU_mul {U : Set X} (hU : IsOpen U) (v : X) {a b : U → ℝ} (ha : a ∈ smoothAlg U)
    (hb : b ∈ smoothAlg U) : dU U v (a * b) = a * dU U v b + b * dU U v a := by
  funext q
  simp only [dU_apply, extU_mul, Pi.add_apply, Pi.mul_apply]
  rw [fderiv_mul (smooth_differentiableAt hU ha q.2) (smooth_differentiableAt hU hb q.2)]
  simp [extU_coe]

/-- Partial derivatives of smooth functions commute (symmetry of second derivatives). -/
theorem dU_comm {U : Set X} (hU : IsOpen U) (v w : X) {a : U → ℝ} (ha : a ∈ smoothAlg U) :
    dU U v (dU U w a) = dU U w (dU U v a) := by
  funext q
  have hq : (q : X) ∈ U := q.2
  have key : ∀ u, extU U (dU U u a) =ᶠ[𝓝 (q : X)] fun y => fderiv ℝ (extU U a) y u := by
    intro u
    filter_upwards [hU.mem_nhds hq] with y hy
    simp [extU, hy, dU]
  rw [dU_apply, dU_apply, (key w).fderiv_eq, (key v).fderiv_eq]
  have hF : ContDiffAt ℝ ∞ (extU U a) q := (mem_smoothAlg.1 ha).contDiffAt (hU.mem_nhds hq)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (extU U a)) q :=
    (hF.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  rw [fderiv_clm_apply (u := fun _ => w) hdiff (differentiableAt_const _),
    fderiv_clm_apply (u := fun _ => v) hdiff (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hF.isSymmSndFDerivAt (by simp) v w

/-- The partial derivative in direction `v`, as a derivation of `smoothAlg U`. -/
noncomputable def dDer {U : Set X} (hU : IsOpen U) (v : X) :
    Derivation ℝ (smoothAlg U) (smoothAlg U) :=
  Derivation.mk'
    { toFun := fun h => ⟨dU U v h, dU_mem hU v h.2⟩
      map_add' := fun a b => Subtype.ext (dU_add hU v a.2 b.2)
      map_smul' := fun c a => Subtype.ext (dU_smul hU v c a.2) }
    (fun a b => Subtype.ext (dU_mul hU v a.2 b.2))

theorem val_dDer {U : Set X} (hU : IsOpen U) (v : X) (h : smoothAlg U) :
    (smoothAlg U).val (dDer hU v h) = dU U v ((smoothAlg U).val h) := rfl

theorem dDer_comm {U : Set X} (hU : IsOpen U) (v w : X) (h : smoothAlg U) :
    dDer hU v (dDer hU w h) = dDer hU w (dDer hU v h) :=
  Subtype.ext (dU_comm hU v w h.2)

/-- On an open `U ⊆ s`, restriction intertwines `pd s v` with `dU U v`. -/
theorem resU_pd {U : Set X} (hU : IsOpen U) {s : Set X} (hUs : U ⊆ s) (v : X) (f : X → ℝ) :
    resU U (pd s v f) = dU U v (resU U f) := by
  funext q
  have hq : (q : X) ∈ U := q.2
  rw [resU_apply, pd, dU_apply,
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hU.mem_nhds hq) hUs),
    ((extU_resU f).eventuallyEq_of_mem (hU.mem_nhds hq)).fderiv_eq]

theorem resU_mem_of_contDiffOn {U : Set X} {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    resU U f ∈ smoothAlg U :=
  hf.congr (fun _ hq => extU_resU f hq)

end Calculus

/-! ### The inverse matrix -/

section Matrix

variable {X : Type*} {n : ℕ}

theorem contDiffOn_det [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    {M : X → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ a c, ContDiffOn ℝ ∞ (fun q => M q a c) U) :
    ContDiffOn ℝ ∞ (fun q => (M q).det) U := by
  simp only [Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ => ?_
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hM _ _)

theorem invMat_contDiffOn_of [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    {g : Fin n → Fin n → X → ℝ} (hg : ∀ a c, ContDiffOn ℝ ∞ (g a c) U)
    (hdet : ∀ q ∈ U, (Matrix.of fun a c => g a c q).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ ∞ (invMat g i j) U := by
  have h1 : ContDiffOn ℝ ∞ (fun q => (Matrix.of fun a c => g a c q).det) U :=
    contDiffOn_det (fun a c => by simpa using hg a c)
  have h2 : ContDiffOn ℝ ∞ (fun q => (Matrix.of fun a c => g a c q).adjugate i j) U := by
    simp only [Matrix.adjugate_apply]
    refine contDiffOn_det (fun a c => ?_)
    by_cases h : a = j
    · simp only [h, Matrix.updateRow_apply, ↓reduceIte]
      exact contDiffOn_const
    · simpa [h, Matrix.updateRow_apply] using hg a c
  have h3 : invMat g i j = fun q => ((Matrix.of fun a c => g a c q).det)⁻¹ *
      (Matrix.of fun a c => g a c q).adjugate i j := by
    funext q
    simp [invMat, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h3]
  exact (h1.inv hdet).mul h2

theorem sum_mul_invMat {g : Fin n → Fin n → X → ℝ} {q : X}
    (hq : (Matrix.of fun a c => g a c q).det ≠ 0) (i k : Fin n) :
    ∑ j, g i j q * invMat g j k q = if i = k then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mul_nonsing_inv (Matrix.of fun a c => g a c q)
    (isUnit_iff_ne_zero.2 hq)) i) k
  simpa [Matrix.mul_apply, Matrix.one_apply, invMat] using this

theorem sum_invMat_mul {g : Fin n → Fin n → X → ℝ} {q : X}
    (hq : (Matrix.of fun a c => g a c q).det ≠ 0) (i k : Fin n) :
    ∑ j, invMat g i j q * g j k q = if i = k then 1 else 0 := by
  have := congrFun (congrFun (Matrix.nonsing_inv_mul (Matrix.of fun a c => g a c q)
    (isUnit_iff_ne_zero.2 hq)) i) k
  simpa [Matrix.mul_apply, Matrix.one_apply, invMat] using this

theorem invMat_symm {g : Fin n → Fin n → X → ℝ} {q : X}
    (hsymm : ∀ a c, g a c q = g c a q) (i j : Fin n) :
    invMat g i j q = invMat g j i q := by
  have hT : Matrix.transpose (Matrix.of fun a c => g a c q) = Matrix.of fun a c => g a c q := by
    ext a c; simp [hsymm]
  have := congrFun (congrFun (Matrix.transpose_nonsing_inv (Matrix.of fun a c => g a c q)) j) i
  rw [hT] at this
  simpa [invMat] using this

end Matrix

/-! ### The metric and its inverse as elements of `smoothAlg U` -/

section Local

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} {U : Set X}
  {g : Fin n → Fin n → X → ℝ}

/-- The metric coefficients as elements of `smoothAlg U`. -/
def gLoc (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U) (i j : Fin n) : smoothAlg U :=
  ⟨resU U (g i j), resU_mem_of_contDiffOn (hg i j)⟩

/-- The coefficients of the inverse metric as elements of `smoothAlg U`. -/
noncomputable def PLoc (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U)
    (hdet : ∀ p ∈ U, (Matrix.of fun a c => g a c p).det ≠ 0) (i j : Fin n) : smoothAlg U :=
  ⟨resU U (invMat g i j), resU_mem_of_contDiffOn (invMat_contDiffOn_of hg hdet i j)⟩

theorem val_gLoc (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U) (i j : Fin n) :
    (smoothAlg U).val (gLoc hg i j) = resU U (g i j) := rfl

theorem gLoc_symm (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U)
    (hsymm : ∀ i j, ∀ p ∈ U, g i j p = g j i p) (i j : Fin n) :
    gLoc hg i j = gLoc hg j i :=
  Subtype.ext (funext fun q => hsymm i j q q.2)

theorem PLoc_symm (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U)
    (hdet : ∀ p ∈ U, (Matrix.of fun a c => g a c p).det ≠ 0)
    (hsymm : ∀ i j, ∀ p ∈ U, g i j p = g j i p) (i j : Fin n) :
    PLoc hg hdet i j = PLoc hg hdet j i :=
  Subtype.ext (funext fun q => invMat_symm (fun a c => hsymm a c q q.2) i j)

theorem gLoc_mul_PLoc (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U)
    (hdet : ∀ p ∈ U, (Matrix.of fun a c => g a c p).det ≠ 0) (i k : Fin n) :
    ∑ j, gLoc hg i j * PLoc hg hdet j k = if i = k then 1 else 0 := by
  apply Subtype.ext
  funext q
  have := sum_mul_invMat (hdet q q.2) i k
  by_cases hik : i = k <;> simpa [hik, gLoc, PLoc, resU_apply, Finset.sum_apply] using this

theorem PLoc_mul_gLoc (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U)
    (hdet : ∀ p ∈ U, (Matrix.of fun a c => g a c p).det ≠ 0) (i k : Fin n) :
    ∑ j, PLoc hg hdet i j * gLoc hg j k = if i = k then 1 else 0 := by
  apply Subtype.ext
  funext q
  have := sum_invMat_mul (hdet q q.2) i k
  by_cases hik : i = k <;> simpa [hik, gLoc, PLoc, resU_apply, Finset.sum_apply] using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V s : Set (ℝ × E)}
  {G : Fin n → Fin n → ℝ × E → ℝ}

theorem val_ricci_loc (hV : IsOpen V) (hVs : V ⊆ s) (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) V)
    (hdet : ∀ p ∈ V, (Matrix.of fun a c => G a c p).det ≠ 0) (b : Fin n → E) (i j : Fin n) :
    (smoothAlg V).val
        (ricci (fun k => ⇑(dDer hV ((0 : ℝ), b k))) (gLoc hG) (PLoc hG hdet) i j) =
      resU V (ricci (fun k => pd s ((0 : ℝ), b k)) G (invMat G) i j) := by
  rw [ricci_map _ _ (fun k => dU V ((0 : ℝ), b k)) (fun _ _ => val_dDer hV _ _),
    ricci_map _ _ (fun k => dU V ((0 : ℝ), b k)) (fun _ x => resU_pd hV hVs _ x)]
  rfl

theorem val_scal_loc (hV : IsOpen V) (hVs : V ⊆ s) (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) V)
    (hdet : ∀ p ∈ V, (Matrix.of fun a c => G a c p).det ≠ 0) (b : Fin n → E) :
    (smoothAlg V).val (scal (fun k => ⇑(dDer hV ((0 : ℝ), b k))) (gLoc hG) (PLoc hG hdet)) =
      resU V (scal (fun k => pd s ((0 : ℝ), b k)) G (invMat G)) := by
  rw [scal_map _ _ (fun k => dU V ((0 : ℝ), b k)) (fun _ _ => val_dDer hV _ _),
    scal_map _ _ (fun k => dU V ((0 : ℝ), b k)) (fun _ x => resU_pd hV hVs _ x)]
  rfl

theorem val_lap_scal_loc (hV : IsOpen V) (hVs : V ⊆ s)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) V)
    (hdet : ∀ p ∈ V, (Matrix.of fun a c => G a c p).det ≠ 0) (b : Fin n → E) :
    (smoothAlg V).val (lap (fun k => ⇑(dDer hV ((0 : ℝ), b k))) (gLoc hG) (PLoc hG hdet)
        (scal (fun k => ⇑(dDer hV ((0 : ℝ), b k))) (gLoc hG) (PLoc hG hdet))) =
      resU V (lap (fun k => pd s ((0 : ℝ), b k)) G (invMat G)
        (scal (fun k => pd s ((0 : ℝ), b k)) G (invMat G))) := by
  rw [lap_map _ _ (fun k => dU V ((0 : ℝ), b k)) (fun _ _ => val_dDer hV _ _),
    val_scal_loc hV hVs hG hdet b,
    lap_map _ _ (fun k => dU V ((0 : ℝ), b k)) (fun _ x => resU_pd hV hVs _ x)]
  rfl

theorem val_ricSq_loc (hV : IsOpen V) (hVs : V ⊆ s) (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) V)
    (hdet : ∀ p ∈ V, (Matrix.of fun a c => G a c p).det ≠ 0) (b : Fin n → E) :
    (smoothAlg V).val (ricSq (fun k => ⇑(dDer hV ((0 : ℝ), b k))) (gLoc hG) (PLoc hG hdet)) =
      resU V (ricSq (fun k => pd s ((0 : ℝ), b k)) G (invMat G)) := by
  rw [ricSq_map _ _ (fun k => dU V ((0 : ℝ), b k)) (fun _ _ => val_dDer hV _ _),
    ricSq_map _ _ (fun k => dU V ((0 : ℝ), b k)) (fun _ x => resU_pd hV hVs _ x)]
  rfl

end Local

end LocAlg

open LocAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem ricci_symm_at (s : Set (ℝ × E)) (p₀ : ℝ × E) (hs : s ∈ 𝓝 p₀) (b : Fin n → E)
    (g : Fin n → Fin n → ℝ × E → ℝ)
    (hgs : ∀ i j, ContDiffOn ℝ ∞ (g i j) s)
    (hsymm : ∀ i j, ∀ p ∈ s, g i j p = g j i p)
    (hdet : ∀ p ∈ s, (Matrix.of fun a c => g a c p).det ≠ 0) (j k : Fin n) :
    ricci (fun k => pd s ((0 : ℝ), b k)) g (invMat g) j k p₀ =
      ricci (fun k => pd s ((0 : ℝ), b k)) g (invMat g) k j p₀ := by
  have hU : IsOpen (interior s) := isOpen_interior
  have hUs : interior s ⊆ s := interior_subset
  have hp₀ : p₀ ∈ interior s := mem_interior_iff_mem_nhds.2 hs
  have hgU : ∀ i j, ContDiffOn ℝ ∞ (g i j) (interior s) := fun i j => (hgs i j).mono hUs
  have hdetU : ∀ p ∈ interior s, (Matrix.of fun a c => g a c p).det ≠ 0 :=
    fun p hp => hdet p (hUs hp)
  have hsymmU : ∀ i j, ∀ p ∈ interior s, g i j p = g j i p := fun i j p hp => hsymm i j p (hUs hp)
  have h := congrArg (smoothAlg (interior s)).val
    (ricci_symm_abstract (fun k => dDer hU ((0 : ℝ), b k)) (fun _ _ f => dDer_comm hU _ _ f)
      (gLoc hgU) (PLoc hgU hdetU) (gLoc_symm hgU hsymmU) (PLoc_symm hgU hdetU hsymmU)
      (gLoc_mul_PLoc hgU hdetU) (PLoc_mul_gLoc hgU hdetU) j k)
  rw [val_ricci_loc hU hUs, val_ricci_loc hU hUs] at h
  exact congrFun h ⟨p₀, hp₀⟩

theorem scal_evolution_at (s : Set (ℝ × E)) (p₀ : ℝ × E) (hs : s ∈ 𝓝 p₀) (b : Fin n → E)
    (g : Fin n → Fin n → ℝ × E → ℝ)
    (hgs : ∀ i j, ContDiffOn ℝ ∞ (g i j) s)
    (hsymm : ∀ i j, ∀ p ∈ s, g i j p = g j i p)
    (hdet : ∀ p ∈ s, (Matrix.of fun a c => g a c p).det ≠ 0)
    (hflow : ∀ p ∈ s, ∀ i j, pd s ((1 : ℝ), (0 : E)) (g i j) p =
      -(ricci (fun k => pd s ((0 : ℝ), b k)) g (invMat g) i j p
        + ricci (fun k => pd s ((0 : ℝ), b k)) g (invMat g) j i p)) :
    pd s ((1 : ℝ), (0 : E)) (scal (fun k => pd s ((0 : ℝ), b k)) g (invMat g)) p₀ =
      lap (fun k => pd s ((0 : ℝ), b k)) g (invMat g)
          (scal (fun k => pd s ((0 : ℝ), b k)) g (invMat g)) p₀
        + 2 * ricSq (fun k => pd s ((0 : ℝ), b k)) g (invMat g) p₀ := by
  have hU : IsOpen (interior s) := isOpen_interior
  have hUs : interior s ⊆ s := interior_subset
  have hp₀ : p₀ ∈ interior s := mem_interior_iff_mem_nhds.2 hs
  have hgU : ∀ i j, ContDiffOn ℝ ∞ (g i j) (interior s) := fun i j => (hgs i j).mono hUs
  have hdetU : ∀ p ∈ interior s, (Matrix.of fun a c => g a c p).det ≠ 0 :=
    fun p hp => hdet p (hUs hp)
  have hsymmU : ∀ i j, ∀ p ∈ interior s, g i j p = g j i p := fun i j p hp => hsymm i j p (hUs hp)
  have hflowA : ∀ i j, dDer hU ((1 : ℝ), (0 : E)) (gLoc hgU i j) =
      -(ricci (fun k => ⇑(dDer hU ((0 : ℝ), b k))) (gLoc hgU) (PLoc hgU hdetU) i j
        + ricci (fun k => ⇑(dDer hU ((0 : ℝ), b k))) (gLoc hgU) (PLoc hgU hdetU) j i) := by
    intro i j
    apply eq_of_val_eq
    rw [map_neg, map_add, val_ricci_loc hU hUs, val_ricci_loc hU hUs, val_dDer, val_gLoc,
      ← resU_pd hU hUs]
    funext q
    simpa [resU_apply] using hflow q (hUs q.2) i j
  have h := congrArg (smoothAlg (interior s)).val
    (scal_evolution_abstract (fun k => dDer hU ((0 : ℝ), b k)) (dDer hU ((1 : ℝ), (0 : E)))
      (fun _ _ f => dDer_comm hU _ _ f) (fun _ f => dDer_comm hU _ _ f)
      (gLoc hgU) (PLoc hgU hdetU) (gLoc_symm hgU hsymmU) (PLoc_symm hgU hdetU hsymmU)
      (gLoc_mul_PLoc hgU hdetU) (PLoc_mul_gLoc hgU hdetU) hflowA)
  rw [val_dDer, val_scal_loc hU hUs, map_add, map_mul, map_ofNat, val_lap_scal_loc hU hUs,
    val_ricSq_loc hU hUs, ← resU_pd hU hUs] at h
  have h' := congrFun h ⟨p₀, hp₀⟩
  simpa [resU_apply] using h'

end Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
