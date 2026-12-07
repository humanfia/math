import Mathlib
import Submission.Obl.hs304_odd_sphere_telescope_groups.SphereDegree
import Submission.Obl.hs304_odd_sphere_telescope_groups.LoopMaps
import Submission.Obl.hs304_odd_sphere_telescope_groups.LinearSphereDegree

/-!
# Killing finite homotopy groups of odd spheres by even-degree maps

For `S = S^(l+2)`:

* the degree of loops is an injective homomorphism `π_(l+2)(S, y) → ℤ` (Hopf);
* based self-maps of equal degree act equally on every `π_m(S, x₀)`;
* for odd `l` the map `μ(x, y) = ρ_x (ρ_{x₀} y)` (`ρ_v` the reflection in `v^⊥`) has
  `μ(x₀, ·) = id` and `μ(·, x₀)` of degree `2`, hence a based map of degree `2q`
  acts on `π_m(S, x₀)` by `α ↦ h_*(α)^q`, and kills every element whose order divides `q`.
-/

namespace Submission.Obl.hs304_odd_sphere_telescope_groups

open scoped unitInterval Topology RealInnerProductSpace
open Submission.Lib.HS304LocalInterfaces
open Submission.Seed.HSPort.hs_newman
open Submission.Obl.hs304_sphere_telescope_lower_connectivity

noncomputable section

variable {l : ℕ}

/-! ### The degree homomorphism on `π_(l+2)` -/

/-- The degree of a homotopy class of spherical loops. -/
def loopDegree (e : HomologyCoordinate (Sphere (l + 2)) (l + 2)) {y : Sphere (l + 2)} :
    HomotopyGroup.Pi (l + 2) (Sphere (l + 2)) y → ℤ :=
  Quotient.lift (fun p => homologicalDegree e e (genLoopSphereMap (by omega) p))
    (fun _ _ h => homologicalDegree_homotopic e e (genLoopSphereMap_homotopic _ h))

@[simp]
theorem loopDegree_mk (e : HomologyCoordinate (Sphere (l + 2)) (l + 2)) {y : Sphere (l + 2)}
    (p : GenLoop (Fin (l + 2)) (Sphere (l + 2)) y) :
    loopDegree e (loopClass p) = homologicalDegree e e (genLoopSphereMap (by omega) p) := rfl

theorem genLoopSphereMap_const {X : Type} [TopologicalSpace X] {n : ℕ} (hn : 0 < n) {x : X} :
    genLoopSphereMap hn (GenLoop.const : GenLoop (Fin n) X x) = ContinuousMap.const _ x := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, rfl⟩ := cubeSphereQuotient_surjective hn z
  exact ContinuousMap.congr_fun (genLoopSphereMap_comp hn GenLoop.const) t

theorem loopDegree_one (e : HomologyCoordinate (Sphere (l + 2)) (l + 2)) {y : Sphere (l + 2)} :
    loopDegree e (1 : HomotopyGroup.Pi (l + 2) (Sphere (l + 2)) y) = 0 := by
  change homologicalDegree e e (genLoopSphereMap (by omega) GenLoop.const) = 0
  rw [genLoopSphereMap_const]
  exact homologicalDegree_const e e (by omega) y

theorem loopDegree_mul (e : HomologyCoordinate (Sphere (l + 2)) (l + 2)) {y : Sphere (l + 2)}
    (a b : HomotopyGroup.Pi (l + 2) (Sphere (l + 2)) y) :
    loopDegree e (a * b) = loopDegree e a + loopDegree e b := by
  induction a using Quotient.inductionOn with
  | h p =>
    induction b using Quotient.inductionOn with
    | h q =>
      have hm : loopClass p * loopClass q = loopClass (GenLoop.transAt 0 q p) :=
        HomotopyGroup.mul_spec
      change loopDegree e (loopClass p * loopClass q) = loopDegree e (loopClass p) +
        loopDegree e (loopClass q)
      rw [hm, loopDegree_mk, loopDegree_mk, loopDegree_mk, degree_transAt e 0 p q,
        homologicalDegree_homotopic e e
          (genLoopSphereMap_homotopic _ (homotopic_transAt_const_right 0 q)),
        homologicalDegree_homotopic e e
          (genLoopSphereMap_homotopic _ (homotopic_transAt_const_left 0 p)), add_comm]

/-- The degree as a homomorphism. -/
def loopDegreeHom (e : HomologyCoordinate (Sphere (l + 2)) (l + 2)) (y : Sphere (l + 2)) :
    HomotopyGroup.Pi (l + 2) (Sphere (l + 2)) y →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (loopDegree e a)
  map_one' := by rw [loopDegree_one]; rfl
  map_mul' a b := by rw [loopDegree_mul]; rfl

theorem loopDegree_injective (e : HomologyCoordinate (Sphere (l + 2)) (l + 2))
    (y : Sphere (l + 2)) :
    Function.Injective (loopDegree e (y := y)) := by
  have hker : ∀ a, loopDegreeHom e y a = 1 → a = 1 := by
    intro a ha
    induction a using Quotient.inductionOn with
    | h p =>
      exact sphereLoop_eq_one_of_degree_zero e p (Multiplicative.ofAdd.injective ha)
  have hinj := (injective_iff_map_eq_one (loopDegreeHom e y)).mpr hker
  intro a b hab
  exact hinj (congrArg Multiplicative.ofAdd hab)

/-! ### Based maps through the standard loop -/

theorem genLoopSphereMap_basedLoop {y : Sphere (l + 2)} (g : C(Sphere (l + 2), Sphere (l + 2)))
    (hg : g (cubeSpherePoint (l + 2)) = y) :
    genLoopSphereMap (X := Sphere (l + 2)) (by omega)
      (basedLoop g hg (sphereQuotientLoop (l + 2))) = g := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, rfl⟩ := cubeSphereQuotient_surjective (by omega : 0 < l + 2) z
  exact ContinuousMap.congr_fun (genLoopSphereMap_comp (by omega : 0 < l + 2)
    (basedLoop g hg (sphereQuotientLoop (l + 2)))) t

theorem loopDegree_basedLoop (e : HomologyCoordinate (Sphere (l + 2)) (l + 2))
    {y : Sphere (l + 2)} (g : C(Sphere (l + 2), Sphere (l + 2)))
    (hg : g (cubeSpherePoint (l + 2)) = y) :
    loopDegree e (loopClass (basedLoop g hg (sphereQuotientLoop (l + 2)))) =
      homologicalDegree e e g := by
  rw [loopDegree_mk, genLoopSphereMap_basedLoop]

/-- Homotopic loops have sphere maps homotopic relative to the base point. -/
theorem genLoopSphereMap_homotopyRel {X : Type} [TopologicalSpace X] {n : ℕ} (hn : 0 < n)
    {x : X} {p q : GenLoop (Fin n) X x} (h : GenLoop.Homotopic p q) :
    Nonempty ((genLoopSphereMap hn p).HomotopyRel (genLoopSphereMap hn q)
      {cubeSpherePoint n}) := by
  obtain ⟨H⟩ := h
  have hQ := cubeSphereQuotient_isQuotientMap hn
  let s : Sphere n → (Fin n → I) := Function.surjInv hQ.surjective
  have hs : ∀ z, cubeSphereQuotient n (s z) = z := Function.surjInv_eq hQ.surjective
  let G : I × Sphere n → X := fun w => H (w.1, s w.2)
  have hG : ∀ (t : I) (u : Fin n → I), G (t, cubeSphereQuotient n u) = H (t, u) := by
    intro t u
    change H (t, s (cubeSphereQuotient n u)) = H (t, u)
    rcases (cubeSphereQuotient_eq_iff n _ _).mp (hs (cubeSphereQuotient n u)) with h | ⟨h1, h2⟩
    · rw [h]
    · rw [H.eq_fst t h1, H.eq_fst t h2]
      exact (p.property _ h1).trans (p.property _ h2).symm
  have hGc : Continuous G := by
    apply hQ.continuous_lift_prod_right
    have : (fun w : I × (Fin n → I) => G (w.1, cubeSphereQuotient n w.2)) =
        fun w => H (w.1, w.2) := by
      funext w
      exact hG w.1 w.2
    rw [this]
    exact H.continuous
  have hzero : (0 : Fin n → I) ∈ Cube.boundary (Fin n) := ⟨⟨0, hn⟩, Or.inl rfl⟩
  refine ⟨{
    toFun := G
    continuous_toFun := hGc
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro z
    obtain ⟨u, rfl⟩ := hQ.surjective z
    rw [hG, H.apply_zero]
    exact (ContinuousMap.congr_fun (genLoopSphereMap_comp hn p) u).symm
  · intro z
    obtain ⟨u, rfl⟩ := hQ.surjective z
    rw [hG, H.apply_one]
    exact (ContinuousMap.congr_fun (genLoopSphereMap_comp hn q) u).symm
  · intro t z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rw [← cubeSphereQuotient_boundary n 0 hzero]
    change G (t, cubeSphereQuotient n 0) = genLoopSphereMap hn p (cubeSphereQuotient n 0)
    rw [hG, H.eq_fst t hzero]
    exact (ContinuousMap.congr_fun (genLoopSphereMap_comp hn p) 0).symm

/-- **Based Hopf theorem**: based self-maps of equal degree act equally on loops. -/
theorem basedLoop_homotopic_of_degree_eq (e : HomologyCoordinate (Sphere (l + 2)) (l + 2))
    {y : Sphere (l + 2)} {g g' : C(Sphere (l + 2), Sphere (l + 2))}
    (hg : g (cubeSpherePoint (l + 2)) = y) (hg' : g' (cubeSpherePoint (l + 2)) = y)
    (hdeg : homologicalDegree e e g = homologicalDegree e e g') {N : Type*}
    (α : GenLoop N (Sphere (l + 2)) (cubeSpherePoint (l + 2))) :
    GenLoop.Homotopic (basedLoop g hg α) (basedLoop g' hg' α) := by
  have h1 : loopClass (basedLoop g hg (sphereQuotientLoop (l + 2))) =
      loopClass (basedLoop g' hg' (sphereQuotientLoop (l + 2))) := by
    apply loopDegree_injective e y
    rw [loopDegree_basedLoop, loopDegree_basedLoop, hdeg]
  have h2 := Quotient.exact h1
  obtain ⟨H⟩ := genLoopSphereMap_homotopyRel (by omega : 0 < l + 2) h2
  rw [genLoopSphereMap_basedLoop, genLoopSphereMap_basedLoop] at H
  exact basedLoop_homotopic_of_homotopyRel hg hg' H α

/-! ### Reflections and the multiplication of type `(2, 1)` -/

section Reflect

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The reflection `w ↦ w - 2⟪v, w⟫ v` in the hyperplane orthogonal to a unit vector `v`. -/
def reflectVec (v w : V) : V := w - (2 * (inner ℝ v w)) • v

theorem norm_reflectVec {v : V} (hv : ‖v‖ = 1) (w : V) : ‖reflectVec v w‖ = ‖w‖ := by
  have h : ‖reflectVec v w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [reflectVec, norm_sub_sq_real, norm_smul, inner_smul_right, hv, real_inner_comm,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem reflectVec_reflectVec {v : V} (hv : ‖v‖ = 1) (w : V) :
    reflectVec v (reflectVec v w) = w := by
  have hvv : (inner ℝ v v) = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  simp only [reflectVec, inner_sub_right, inner_smul_right, hvv]
  module

theorem reflectVec_self {v : V} (hv : ‖v‖ = 1) : reflectVec v v = -v := by
  have hvv : (inner ℝ v v) = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  simp only [reflectVec, hvv]
  module

end Reflect

/-- The ambient Euclidean space of `S^(l+2)`. -/
abbrev Ambient (l : ℕ) := EuclideanSpace ℝ (Fin (l + 2 + 1))

theorem sphere_norm (z : Sphere (l + 2)) : ‖(z : Ambient l)‖ = 1 := norm_eq_of_mem_sphere z

/-- `μ(x, y) = ρ_x (ρ_{x₀} y)`. -/
def sphereMu (x₀ : Sphere (l + 2)) : C(Sphere (l + 2) × Sphere (l + 2), Sphere (l + 2)) :=
  ⟨fun p => ⟨reflectVec (p.1 : Ambient l) (reflectVec (x₀ : Ambient l) p.2), by
      rw [mem_sphere_zero_iff_norm, norm_reflectVec (sphere_norm p.1),
        norm_reflectVec (sphere_norm x₀), sphere_norm]⟩, by
    apply Continuous.subtype_mk
    unfold reflectVec
    fun_prop⟩

/-- `μ'(x, y) = 2⟪x, y⟫ x - y`. -/
def sphereMu' : C(Sphere (l + 2) × Sphere (l + 2), Sphere (l + 2)) :=
  ⟨fun p => ⟨(2 * (inner ℝ (p.1 : Ambient l) (p.2 : Ambient l))) • (p.1 : Ambient l) - p.2, by
      rw [mem_sphere_zero_iff_norm]
      have : (2 * (inner ℝ (p.1 : Ambient l) (p.2 : Ambient l))) • (p.1 : Ambient l) - p.2 =
          -reflectVec (p.1 : Ambient l) p.2 := by
        unfold reflectVec
        abel
      rw [this, norm_neg, norm_reflectVec (sphere_norm p.1), sphere_norm]⟩, by
    apply Continuous.subtype_mk
    fun_prop⟩

/-- The map `h = μ(·, x₀)`. -/
def sphereH (x₀ : Sphere (l + 2)) : C(Sphere (l + 2), Sphere (l + 2)) :=
  (sphereMu x₀).comp ⟨fun x => (x, x₀), by fun_prop⟩

/-- The half-turn about `x₀`. -/
def halfTurn (x₀ : Sphere (l + 2)) : C(Sphere (l + 2), Sphere (l + 2)) :=
  linearSphereMap (n := l + 1) (Submodule.reflection (ℝ ∙ (x₀ : Ambient l)))

theorem sphereMu_base_left (x₀ y : Sphere (l + 2)) : sphereMu x₀ (x₀, y) = y := by
  apply Subtype.ext
  exact reflectVec_reflectVec (sphere_norm x₀) _

theorem sphereMu_base (x₀ : Sphere (l + 2)) : sphereMu x₀ (x₀, x₀) = x₀ :=
  sphereMu_base_left x₀ x₀

theorem sphereH_base (x₀ : Sphere (l + 2)) : sphereH x₀ x₀ = x₀ := sphereMu_base x₀

theorem sphereMu'_diag (x : Sphere (l + 2)) : sphereMu' (x, x) = x := by
  apply Subtype.ext
  change (2 * (inner ℝ (x : Ambient l) (x : Ambient l))) • (x : Ambient l) - x = x
  rw [real_inner_self_eq_norm_sq, sphere_norm]
  module

theorem sphereMu'_right_base (x₀ x : Sphere (l + 2)) : sphereMu' (x, x₀) = sphereH x₀ x := by
  apply Subtype.ext
  change (2 * (inner ℝ (x : Ambient l) (x₀ : Ambient l))) • (x : Ambient l) - x₀ =
    reflectVec (x : Ambient l) (reflectVec (x₀ : Ambient l) x₀)
  rw [reflectVec_self (sphere_norm x₀), reflectVec, inner_neg_right]
  module

theorem sphereMu'_left_base (x₀ y : Sphere (l + 2)) : sphereMu' (x₀, y) = halfTurn x₀ y := by
  apply Subtype.ext
  change (2 * (inner ℝ (x₀ : Ambient l) (y : Ambient l))) • (x₀ : Ambient l) - y =
    Submodule.reflection (ℝ ∙ (x₀ : Ambient l)) y
  rw [Submodule.reflection_apply, Submodule.starProjection_singleton, sphere_norm]
  simp only [one_pow, RCLike.ofReal_real_eq_id, id_eq, div_one]
  module

theorem halfTurn_base (x₀ : Sphere (l + 2)) : halfTurn x₀ x₀ = x₀ := by
  rw [← sphereMu'_left_base, sphereMu'_diag]

/-- The half-turn has degree `-1` on an odd-dimensional sphere. -/
theorem degree_halfTurn (hl : Odd l) (e : HomologyCoordinate (Sphere (l + 2)) (l + 2))
    (x₀ : Sphere (l + 2)) : homologicalDegree e e (halfTurn x₀) = -1 := by
  have hfin : Module.finrank ℝ (ℝ ∙ (x₀ : Ambient l))ᗮ = l + 2 := by
    have : Fact (Module.finrank ℝ (Ambient l) = (l + 2) + 1) := ⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton
      (ne_zero_of_mem_unit_sphere x₀)
  have hdet : LinearMap.det (Submodule.reflection (ℝ ∙ (x₀ : Ambient l))).toLinearMap = -1 := by
    rw [Submodule.det_reflection, hfin]
    exact Odd.neg_one_pow (by simpa [Nat.odd_add] using hl)
  unfold homologicalDegree halfTurn
  rw [linearSphereMap_homology (n := l + 1) _ (l + 1)]
  change e ((SignType.sign (LinearMap.det
    (Submodule.reflection (ℝ ∙ (x₀ : Ambient l))).toLinearMap) : ℤ) • e.symm 1) = -1
  rw [hdet, map_zsmul, LinearEquiv.apply_symm_apply]
  simp

/-! ### The degree of `h` and the action of even-degree maps -/

/-- The base point of the standard loops. -/
abbrev basePt (l : ℕ) : Sphere (l + 2) := cubeSpherePoint (l + 2)

theorem loopDegree_sphereQuotientLoop (e : HomologyCoordinate (Sphere (l + 2)) (l + 2)) :
    loopDegree e (loopClass (sphereQuotientLoop (l + 2))) = 1 := by
  rw [loopDegree_mk, genLoopSphereMap_sphereQuotientLoop]
  exact homologicalDegree_id e

/-- `h = μ(·, x₀)` has degree `2` on an odd-dimensional sphere. -/
theorem degree_sphereH (hl : Odd l) (e : HomologyCoordinate (Sphere (l + 2)) (l + 2)) :
    homologicalDegree e e (sphereH (basePt l)) = 2 := by
  set x₀ := basePt l
  have hν : (sphereMu' (l := l)) (x₀, x₀) = x₀ := sphereMu'_diag x₀
  have key := class_pairLoop (l + 1) (sphereMu' (l := l)) hν (sphereQuotientLoop (l + 2))
    (sphereQuotientLoop (l + 2))
  have hL : basedLoop (sphereMu' (l := l)) hν
      (pairLoop (sphereQuotientLoop (l + 2)) (sphereQuotientLoop (l + 2))) =
        sphereQuotientLoop (l + 2) := by
    apply Subtype.ext
    ext1 t
    exact sphereMu'_diag _
  have h1 : (sphereMu' (l := l)).comp ⟨fun a => (a, x₀), by fun_prop⟩ = sphereH x₀ :=
    ContinuousMap.ext fun x => sphereMu'_right_base x₀ x
  have h2 : (sphereMu' (l := l)).comp ⟨fun b => (x₀, b), by fun_prop⟩ = halfTurn x₀ :=
    ContinuousMap.ext fun y => sphereMu'_left_base x₀ y
  have hdeg := congrArg (loopDegree e) key
  rw [loopDegree_mul, hL, loopDegree_sphereQuotientLoop, loopDegree_basedLoop,
    loopDegree_basedLoop, h1, h2, degree_halfTurn hl] at hdeg
  linarith

/-- Based self-maps of every degree exist. -/
theorem exists_based_of_degree (e : HomologyCoordinate (Sphere (l + 2)) (l + 2)) (d : ℕ) :
    ∃ g : C(Sphere (l + 2), Sphere (l + 2)), g (basePt l) = basePt l ∧
      homologicalDegree e e g = d := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep
    ((loopClass (sphereQuotientLoop (l + 2))) ^ d : HomotopyGroup.Pi (l + 2) (Sphere (l + 2))
      (basePt l))
  refine ⟨genLoopSphereMap (by omega) p, genLoopSphereMap_point _ p, ?_⟩
  have h := congrArg (loopDegreeHom e (basePt l)) hp
  rw [map_pow] at h
  change Multiplicative.ofAdd (loopDegree e (loopClass p)) =
    (Multiplicative.ofAdd (loopDegree e (loopClass (sphereQuotientLoop (l + 2))))) ^ d at h
  rw [loopDegree_sphereQuotientLoop, ← ofAdd_nsmul, nsmul_one] at h
  exact Multiplicative.ofAdd.injective h

/-- A based map of degree `2q` acts on `π_(m+1)(S, x₀)` by `α ↦ h_*(α)^q`. -/
theorem class_basedLoop_even (hl : Odd l) (e : HomologyCoordinate (Sphere (l + 2)) (l + 2))
    (m : ℕ) (α : GenLoop (Fin (m + 1)) (Sphere (l + 2)) (basePt l)) :
    ∀ (q : ℕ) (g : C(Sphere (l + 2), Sphere (l + 2))) (hg : g (basePt l) = basePt l),
      homologicalDegree e e g = 2 * q →
      loopClass (basedLoop g hg α) = loopClass (basedLoop (sphereH (basePt l))
        (sphereH_base (basePt l)) α) ^ q := by
  intro q
  induction q with
  | zero =>
    intro g hg hdeg
    have hc : homologicalDegree e e g =
        homologicalDegree e e (ContinuousMap.const (Sphere (l + 2)) (basePt l)) := by
      rw [hdeg, homologicalDegree_const e e (by omega)]
      simp
    have hh := basedLoop_homotopic_of_degree_eq e hg rfl hc α
    rw [pow_zero]
    refine (Quotient.sound hh).trans ?_
    have : basedLoop (ContinuousMap.const (Sphere (l + 2)) (basePt l)) rfl α =
        GenLoop.const := by
      apply Subtype.ext
      ext1 t
      rfl
    exact (congrArg loopClass this).trans HomotopyGroup.one_def.symm
  | succ q ih =>
    intro g hg hdeg
    obtain ⟨g', hg', hdeg'⟩ := exists_based_of_degree e (2 * q)
    let M : C(Sphere (l + 2), Sphere (l + 2)) :=
      (sphereMu (basePt l)).comp ((ContinuousMap.id _).prodMk g')
    have hM : M (basePt l) = (basePt l) := by
      change sphereMu (basePt l) ((basePt l), g' (basePt l)) = (basePt l)
      rw [hg', sphereMu_base]
    have hν := sphereMu_base (basePt l)
    have hpair : ∀ {k : ℕ} (β : GenLoop (Fin (k + 1)) (Sphere (l + 2)) (basePt l)),
        loopClass (basedLoop M hM β) =
          loopClass (basedLoop (sphereH (basePt l)) (sphereH_base (basePt l)) β) *
            loopClass (basedLoop g' hg' β) := by
      intro k β
      have key := class_pairLoop k (sphereMu (basePt l)) hν β (basedLoop g' hg' β)
      have e1 : basedLoop (sphereMu (basePt l)) hν (pairLoop β (basedLoop g' hg' β)) =
          basedLoop M hM β := by
        apply Subtype.ext
        ext1 t
        rfl
      have e2 : basedLoop ((sphereMu (basePt l)).comp ⟨fun b => ((basePt l), b), by fun_prop⟩) hν
          (basedLoop g' hg' β) = basedLoop g' hg' β := by
        apply Subtype.ext
        ext1 t
        exact sphereMu_base_left (basePt l) _
      rw [e1, e2] at key
      exact key
    have hdegM : homologicalDegree e e M = 2 * (q + 1 : ℕ) := by
      have h3 := congrArg (loopDegree e) (hpair (sphereQuotientLoop (l + 2)))
      rw [loopDegree_mul, loopDegree_basedLoop, loopDegree_basedLoop, loopDegree_basedLoop,
        degree_sphereH hl, hdeg'] at h3
      rw [h3]
      push_cast
      ring
    have hh := basedLoop_homotopic_of_degree_eq e hg hM (hdeg.trans hdegM.symm) α
    rw [show loopClass (basedLoop g hg α) = loopClass (basedLoop M hM α) from Quotient.sound hh,
      hpair α, ih g' hg' hdeg', pow_succ']

/-- **Killing**: a based map of degree `2Nq` kills every class whose order divides `N`. -/
theorem class_basedLoop_eq_one (hl : Odd l) (e : HomologyCoordinate (Sphere (l + 2)) (l + 2))
    (m : ℕ) (α : GenLoop (Fin (m + 1)) (Sphere (l + 2)) (basePt l)) (N : ℕ)
    (hα : loopClass α ^ N = 1) (q : ℕ) (g : C(Sphere (l + 2), Sphere (l + 2)))
    (hg : g (basePt l) = basePt l) (hdeg : homologicalDegree e e g = 2 * (N * q : ℕ)) :
    loopClass (basedLoop g hg α) = 1 := by
  rw [class_basedLoop_even hl e m α (N * q) g hg hdeg, pow_mul]
  have : loopClass (basedLoop (sphereH (basePt l)) (sphereH_base (basePt l)) α) ^ N = 1 := by
    change (basedHom m (sphereH (basePt l)) (sphereH_base (basePt l)) (loopClass α)) ^ N = 1
    rw [← map_pow, hα, map_one]
  rw [this, one_pow]

end

end Submission.Obl.hs304_odd_sphere_telescope_groups
