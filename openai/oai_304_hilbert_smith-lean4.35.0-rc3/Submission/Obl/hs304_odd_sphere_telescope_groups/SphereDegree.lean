import Mathlib
import Submission.Lib.HS304LocalInterfaces
import Submission.Seed.HSPort.hs_newman.DegreeAdditivity
import Submission.Obl.hs304_sphere_telescope_lower_connectivity.SphereGroups
import Submission.Obl.hs304_odd_sphere_telescope_groups.HurewiczInverse

/-!
# Degree of spherical loops and Hopf's theorem

For a loop `p : I^n → S^n` (boundary to a point) its degree is the integral degree of
the induced map `S^n → S^n` through the cube quotient of `o043`. The degree is a
homotopy invariant, and a loop of degree zero is trivial in `π_n` (from the
general-dimension Hurewicz injectivity in `HurewiczInverse`).
-/

namespace Submission.Obl.hs304_odd_sphere_telescope_groups

open scoped unitInterval Topology
open Submission.Lib.HS304LocalInterfaces
open Submission.Seed.HSPort.hs_newman
open Submission.Obl.hs304_sphere_telescope_lower_connectivity
open Mathoverflow1973

noncomputable section

/-! ### Coordinates on rank-one homology -/

/-- On a space whose homology is a copy of `ℤ`, a self-map acts by its degree. -/
theorem homologyMap_eq_degree_smul {X : Type} [TopologicalSpace X] {n : ℕ}
    (e : HomologyCoordinate X n) (g : C(X, X))
    (a : SingularMayerVietoris.SingularHomology X n) :
    SingularMayerVietoris.singularHomologyMap g n a = homologicalDegree e e g • a := by
  apply e.injective
  rw [coordinate_homologyMap e e g a, map_zsmul, smul_eq_mul]

/-- The degree of a self-map does not depend on the chosen homology coordinate. -/
theorem homologicalDegree_coordinate_indep {X : Type} [TopologicalSpace X] {n : ℕ}
    (e e' : HomologyCoordinate X n) (g : C(X, X)) :
    homologicalDegree e' e' g = homologicalDegree e e g := by
  rw [homologicalDegree, homologyMap_eq_degree_smul e g, map_zsmul, LinearEquiv.apply_symm_apply,
    smul_eq_mul, mul_one]

/-! ### Loops in spheres and their degrees -/

variable {l : ℕ}

/-- The standard spherical loop: the cube quotient itself. -/
def sphereQuotientLoop (n : ℕ) : GenLoop (Fin n) (Sphere n) (cubeSpherePoint n) :=
  ⟨cubeSphereQuotient n, fun z hz => cubeSphereQuotient_boundary n z hz⟩

theorem genLoopSphereMap_sphereQuotientLoop (n : ℕ) (hn : 0 < n) :
    genLoopSphereMap hn (sphereQuotientLoop n) = ContinuousMap.id (Sphere n) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, rfl⟩ := cubeSphereQuotient_surjective hn z
  exact ContinuousMap.congr_fun (genLoopSphereMap_comp hn (sphereQuotientLoop n)) t

/-- A loop in a sphere is the image of the standard loop under its sphere map. -/
theorem genLoop_eq_mapLoop {X : Type} [TopologicalSpace X] {n : ℕ} (hn : 0 < n) {x : X}
    (p : GenLoop (Fin n) X x) :
    (HurewiczInverse.mapLoop (genLoopSphereMap hn p) (sphereQuotientLoop n)).val = p.val :=
  genLoopSphereMap_comp hn p

/-- Transport of a loop class along an equality of base points. -/
theorem homotopyGroup_eq_one_of_val_eq {X : Type} [TopologicalSpace X] {N : Type}
    [DecidableEq N] [Nonempty N] {x y : X} (h : x = y) (p : GenLoop N X x) (q : GenLoop N X y)
    (hpq : p.val = q.val) (hp : (⟦p⟧ : HomotopyGroup N X x) = (1 : HomotopyGroup N X x)) :
    (⟦q⟧ : HomotopyGroup N X y) = (1 : HomotopyGroup N X y) := by
  subst h
  have : p = q := Subtype.ext hpq
  subst this
  exact hp

/-- **Hopf's theorem** (injectivity): a spherical loop of degree zero is trivial. -/
theorem sphereLoop_eq_one_of_degree_zero {y : Sphere (l + 2)}
    (e : HomologyCoordinate (Sphere (l + 2)) (l + 2))
    (p : GenLoop (Fin (l + 2)) (Sphere (l + 2)) y)
    (hdeg : homologicalDegree e e (genLoopSphereMap (by omega) p) = 0) :
    (⟦p⟧ : HomotopyGroup.Pi (l + 2) (Sphere (l + 2)) y) =
      (1 : HomotopyGroup.Pi (l + 2) (Sphere (l + 2)) y) := by
  have hn : 0 < l + 2 := by omega
  set g := genLoopSphereMap hn p with hg_def
  have hg : SingularMayerVietoris.singularHomologyMap g (l + 2) = 0 := by
    apply LinearMap.ext
    intro a
    rw [homologyMap_eq_degree_smul e g a, hdeg, zero_smul, LinearMap.zero_apply]
  have : SimplyConnectedSpace (Sphere (l + 2)) := sphereSimplyConnectedSpace l
  have hπ : ∀ i, 1 ≤ i → i ≤ l + 1 →
      Subsingleton (HomotopyGroup.Pi i (Sphere (l + 2)) (g (cubeSpherePoint (l + 2)))) :=
    fun i _ hi => sphere_lower_pi_subsingleton (by omega) _
  have key := HurewiczInverse.mapLoop_trivial_of_homology_zero g (sphereQuotientLoop (l + 2))
    hπ hg
  exact homotopyGroup_eq_one_of_val_eq (genLoopSphereMap_point hn p) _ p
    (genLoop_eq_mapLoop hn p) key

/-- Homotopic loops have homotopic sphere maps. -/
theorem genLoopSphereMap_homotopic {X : Type} [TopologicalSpace X] {n : ℕ} (hn : 0 < n) {x : X}
    {p q : GenLoop (Fin n) X x} (h : GenLoop.Homotopic p q) :
    (genLoopSphereMap hn p).Homotopic (genLoopSphereMap hn q) := by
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
  refine ⟨{ toFun := G, continuous_toFun := hGc, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro z
    obtain ⟨u, rfl⟩ := hQ.surjective z
    rw [hG, H.apply_zero]
    exact (ContinuousMap.congr_fun (genLoopSphereMap_comp hn p) u).symm
  · intro z
    obtain ⟨u, rfl⟩ := hQ.surjective z
    rw [hG, H.apply_one]
    exact (ContinuousMap.congr_fun (genLoopSphereMap_comp hn q) u).symm

/-! ### Isometries of spheres -/

/-- A linear isometry of Euclidean space restricts to a homeomorphism of the unit sphere. -/
def sphereIsometryHomeomorph {d : ℕ}
    (L : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    Sphere d ≃ₜ Sphere d where
  toFun z := ⟨L z, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact norm_eq_of_mem_sphere z⟩
  invFun z := ⟨L.symm z, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact norm_eq_of_mem_sphere z⟩
  left_inv z := Subtype.ext (L.symm_apply_apply z)
  right_inv z := Subtype.ext (L.apply_symm_apply z)
  continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem sphereIsometryHomeomorph_apply {d : ℕ}
    (L : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (z : Sphere d) :
    ((sphereIsometryHomeomorph L z : Sphere d) : EuclideanSpace ℝ (Fin (d + 1))) = L z :=
  rfl

/-- A reflection of the sphere moving `u` to `v`. -/
def sphereSwap {d : ℕ} (u v : Sphere d) : Sphere d ≃ₜ Sphere d :=
  sphereIsometryHomeomorph
    (Submodule.reflection (ℝ ∙ ((u : EuclideanSpace ℝ (Fin (d + 1))) - v))ᗮ)

theorem sphereSwap_apply_left {d : ℕ} (u v : Sphere d) : sphereSwap u v u = v := by
  apply Subtype.ext
  change Submodule.reflection (ℝ ∙ ((u : EuclideanSpace ℝ (Fin (d + 1))) - v))ᗮ u = v
  exact Submodule.reflection_sub ((norm_eq_of_mem_sphere u).trans (norm_eq_of_mem_sphere v).symm)

/-! ### Degree additivity for concatenated spherical loops -/

/-- The compactified Euclidean model of `S^(l+2)` sending a chosen point to infinity. -/
def sphereAtInfinity (y : Sphere (l + 2)) :
    Sphere (l + 2) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin (l + 2))) :=
  (sphereSwap y (onePointSphereHomeomorph (l + 1) OnePoint.infty)).trans
    (onePointSphereHomeomorph (l + 1)).symm

theorem sphereAtInfinity_apply_self (y : Sphere (l + 2)) :
    sphereAtInfinity y y = OnePoint.infty := by
  rw [sphereAtInfinity, Homeomorph.trans_apply, sphereSwap_apply_left,
    Homeomorph.symm_apply_apply]

/-- The open half of the cube interior on one side of `t i = 1/2`. -/
def cubeHalf (n : ℕ) (i : Fin n) (left : Bool) : Set (Fin n → I) :=
  {t | (∀ j, 0 < (t j : ℝ) ∧ (t j : ℝ) < 1) ∧
    (if left then (t i : ℝ) < 1 / 2 else 1 / 2 < (t i : ℝ))}

theorem cubeHalf_not_boundary {n : ℕ} {i : Fin n} {left : Bool} {t : Fin n → I}
    (ht : t ∈ cubeHalf n i left) : t ∉ Cube.boundary (Fin n) := by
  rintro ⟨j, hj | hj⟩
  · have := (ht.1 j).1
    rw [hj] at this
    simp at this
  · have := (ht.1 j).2
    rw [hj] at this
    simp at this

theorem isOpen_cubeHalf (n : ℕ) (i : Fin n) (left : Bool) : IsOpen (cubeHalf n i left) := by
  have hc : ∀ j, Continuous fun t : Fin n → I => (t j : ℝ) :=
    fun j => continuous_subtype_val.comp (continuous_apply j)
  have h1 : IsOpen {t : Fin n → I | ∀ j, 0 < (t j : ℝ) ∧ (t j : ℝ) < 1} := by
    have : {t : Fin n → I | ∀ j, 0 < (t j : ℝ) ∧ (t j : ℝ) < 1} =
        ⋂ j, ({t : Fin n → I | 0 < (t j : ℝ)} ∩ {t : Fin n → I | (t j : ℝ) < 1}) := by
      ext t
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun j =>
      (isOpen_lt continuous_const (hc j)).inter (isOpen_lt (hc j) continuous_const)
  cases left
  · exact h1.inter (isOpen_lt continuous_const (hc _))
  · exact h1.inter (isOpen_lt (hc _) continuous_const)

theorem cubeSphereQuotient_preimage_image_cubeHalf (n : ℕ) (i : Fin n) (left : Bool) :
    cubeSphereQuotient n ⁻¹' (cubeSphereQuotient n '' cubeHalf n i left) = cubeHalf n i left := by
  ext t
  constructor
  · rintro ⟨v, hv, hvt⟩
    rcases (cubeSphereQuotient_eq_iff n v t).mp hvt with rfl | ⟨hb, _⟩
    · exact hv
    · exact absurd hb (cubeHalf_not_boundary hv)
  · intro ht
    exact ⟨t, ht, rfl⟩

theorem isOpen_image_cubeHalf {n : ℕ} (hn : 0 < n) (i : Fin n) (left : Bool) :
    IsOpen (cubeSphereQuotient n '' cubeHalf n i left) := by
  rw [← (cubeSphereQuotient_isQuotientMap hn).isOpen_preimage,
    cubeSphereQuotient_preimage_image_cubeHalf]
  exact isOpen_cubeHalf n i left

theorem disjoint_image_cubeHalf (n : ℕ) (i : Fin n) :
    Disjoint (cubeSphereQuotient n '' cubeHalf n i true)
      (cubeSphereQuotient n '' cubeHalf n i false) := by
  rw [Set.disjoint_left]
  rintro z ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
  rcases (cubeSphereQuotient_eq_iff n w v).mp hwv with rfl | ⟨hb, _⟩
  · have h1 := hv.2
    have h2 := hw.2
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
    linarith
  · exact cubeHalf_not_boundary hw hb

/-- The explicit formula for concatenation. -/
theorem transAt_apply {X : Type} [TopologicalSpace X] {N : Type} [DecidableEq N] {x : X}
    (i : N) (f g : GenLoop N X x) (t : N → I) :
    GenLoop.transAt i f g t =
      if (t i : ℝ) ≤ 1 / 2 then f (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i)))
      else g (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i - 1))) := by
  simp only [GenLoop.transAt, GenLoop.coe_copy]

theorem transAt_apply_of_le {X : Type} [TopologicalSpace X] {N : Type} [DecidableEq N] {x : X}
    (i : N) (f g g' : GenLoop N X x) (t : N → I) (ht : (t i : ℝ) ≤ 1 / 2) :
    GenLoop.transAt i f g t = GenLoop.transAt i f g' t := by
  rw [transAt_apply, transAt_apply, if_pos ht, if_pos ht]

theorem transAt_apply_of_lt {X : Type} [TopologicalSpace X] {N : Type} [DecidableEq N] {x : X}
    (i : N) (f f' g : GenLoop N X x) (t : N → I) (ht : 1 / 2 < (t i : ℝ)) :
    GenLoop.transAt i f g t = GenLoop.transAt i f' g t := by
  rw [transAt_apply, transAt_apply, if_neg (not_le.mpr ht), if_neg (not_le.mpr ht)]

theorem transAt_apply_half {X : Type} [TopologicalSpace X] {N : Type} [DecidableEq N] {x : X}
    (i : N) (f g : GenLoop N X x) (t : N → I) (ht : (t i : ℝ) = 1 / 2) :
    GenLoop.transAt i f g t = x := by
  rw [transAt_apply, if_pos ht.le]
  apply f.property
  refine ⟨i, Or.inr ?_⟩
  rw [Function.update_self]
  have h2 : (2 : ℝ) * (t i : ℝ) = 1 := by rw [ht]; norm_num
  rw [h2, Set.projIcc_right]
  rfl

theorem transAt_const_right {X : Type} [TopologicalSpace X] {N : Type} [DecidableEq N] {x : X}
    (i : N) (f : GenLoop N X x) (t : N → I) (ht : 1 / 2 < (t i : ℝ)) :
    GenLoop.transAt i f GenLoop.const t = x := by
  rw [transAt_apply, if_neg (not_le.mpr ht)]
  rfl

theorem transAt_const_left {X : Type} [TopologicalSpace X] {N : Type} [DecidableEq N] {x : X}
    (i : N) (g : GenLoop N X x) (t : N → I) (ht : (t i : ℝ) ≤ 1 / 2) :
    GenLoop.transAt i GenLoop.const g t = x := by
  rw [transAt_apply, if_pos ht]
  rfl

theorem interior_of_not_boundary {n : ℕ} {t : Fin n → I} (ht : t ∉ Cube.boundary (Fin n)) :
    ∀ j, 0 < (t j : ℝ) ∧ (t j : ℝ) < 1 := by
  intro j
  have h0 : t j ≠ 0 := fun h => ht ⟨j, Or.inl h⟩
  have h1 : t j ≠ 1 := fun h => ht ⟨j, Or.inr h⟩
  refine ⟨lt_of_le_of_ne (t j).2.1 ?_, lt_of_le_of_ne (t j).2.2 ?_⟩
  · intro h
    exact h0 (Subtype.ext h.symm)
  · intro h
    exact h1 (Subtype.ext h)

/-- **Additivity** of the degree of spherical loops under concatenation. -/
theorem degree_transAt {y : Sphere (l + 2)} (e : HomologyCoordinate (Sphere (l + 2)) (l + 2))
    (i : Fin (l + 2)) (p q : GenLoop (Fin (l + 2)) (Sphere (l + 2)) y) :
    homologicalDegree e e (genLoopSphereMap (by omega) (GenLoop.transAt i q p)) =
      homologicalDegree e e (genLoopSphereMap (by omega) (GenLoop.transAt i q GenLoop.const)) +
        homologicalDegree e e (genLoopSphereMap (by omega) (GenLoop.transAt i GenLoop.const p)) := by
  have hn : 0 < l + 2 := by omega
  have hQ := cubeSphereQuotient_isQuotientMap hn
  let Θ := sphereAtInfinity y
  let ΘC : C(Sphere (l + 2), OnePoint (EuclideanSpace ℝ (Fin (l + 2)))) := Θ
  have hΘy : ΘC y = OnePoint.infty := sphereAtInfinity_apply_self y
  have hΘ0 : ∀ z, ΘC z = ((0 : EuclideanSpace ℝ (Fin (l + 2))) : OnePoint _) → z ≠ y := by
    intro z hz hzy
    rw [hzy, hΘy] at hz
    exact OnePoint.infty_ne_coe _ hz
  set F := genLoopSphereMap hn (GenLoop.transAt i q p) with hF_def
  set G0 := genLoopSphereMap hn (GenLoop.transAt i q GenLoop.const) with hG0_def
  set G1 := genLoopSphereMap hn (GenLoop.transAt i GenLoop.const p) with hG1_def
  have hF : ∀ t, F (cubeSphereQuotient (l + 2) t) = GenLoop.transAt i q p t :=
    fun t => ContinuousMap.congr_fun (genLoopSphereMap_comp hn (GenLoop.transAt i q p)) t
  have hG0 : ∀ t, G0 (cubeSphereQuotient (l + 2) t) = GenLoop.transAt i q GenLoop.const t :=
    fun t => ContinuousMap.congr_fun (genLoopSphereMap_comp hn (GenLoop.transAt i q GenLoop.const)) t
  have hG1 : ∀ t, G1 (cubeSphereQuotient (l + 2) t) = GenLoop.transAt i GenLoop.const p t :=
    fun t => ContinuousMap.congr_fun (genLoopSphereMap_comp hn (GenLoop.transAt i GenLoop.const p)) t
  let U : Fin 2 → Set (Sphere (l + 2)) :=
    ![cubeSphereQuotient (l + 2) '' cubeHalf (l + 2) i true,
      cubeSphereQuotient (l + 2) '' cubeHalf (l + 2) i false]
  let g : Fin 2 → C(Sphere (l + 2), OnePoint (EuclideanSpace ℝ (Fin (l + 2)))) :=
    ![ΘC.comp G0, ΘC.comp G1]
  have hU : ∀ k, IsOpen (U k) := by
    intro k
    fin_cases k
    · exact isOpen_image_cubeHalf hn i true
    · exact isOpen_image_cubeHalf hn i false
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact disjoint_image_cubeHalf (l + 2) i
    · exact (disjoint_image_cubeHalf (l + 2) i).symm
    · exact absurd rfl hab
  have hcover : ∀ z, (ΘC.comp F) z = ((0 : EuclideanSpace ℝ (Fin (l + 2))) : OnePoint _) →
      ∃ k, z ∈ U k := by
    intro z hz
    obtain ⟨t, rfl⟩ := hQ.surjective z
    have hne := hΘ0 _ hz
    change F (cubeSphereQuotient (l + 2) t) ≠ y at hne
    rw [hF] at hne
    have htb : t ∉ Cube.boundary (Fin (l + 2)) := fun hb => hne (GenLoop.boundary _ t hb)
    have hint := interior_of_not_boundary htb
    rcases lt_trichotomy (t i : ℝ) (1 / 2) with hlt | heq | hgt
    · exact ⟨0, t, ⟨hint, by simpa using hlt⟩, rfl⟩
    · exact absurd (transAt_apply_half i q p t heq) hne
    · exact ⟨1, t, ⟨hint, by simpa using hgt⟩, rfl⟩
  have heq : ∀ k z, z ∈ U k → g k z = (ΘC.comp F) z := by
    intro k z hz
    fin_cases k
    · obtain ⟨v, hv, rfl⟩ := hz
      have hvi : (v i : ℝ) ≤ 1 / 2 := by
        have := hv.2
        simp only [if_true] at this
        exact this.le
      change ΘC (G0 _) = ΘC (F _)
      rw [hG0, hF, transAt_apply_of_le i q GenLoop.const p v hvi]
    · obtain ⟨v, hv, rfl⟩ := hz
      have hvi : 1 / 2 < (v i : ℝ) := by
        have := hv.2
        simpa using this
      change ΘC (G1 _) = ΘC (F _)
      rw [hG1, hF, transAt_apply_of_lt i GenLoop.const q p v hvi]
  have hoff : ∀ k z, z ∉ U k → g k z = OnePoint.infty := by
    intro k z hz
    obtain ⟨t, rfl⟩ := hQ.surjective z
    fin_cases k
    · change ΘC (G0 _) = _
      rw [hG0, ← hΘy]
      congr 1
      by_cases htb : t ∈ Cube.boundary (Fin (l + 2))
      · exact GenLoop.boundary _ t htb
      · have hint := interior_of_not_boundary htb
        rcases lt_trichotomy (t i : ℝ) (1 / 2) with hlt | heq' | hgt
        · exact absurd ⟨t, ⟨hint, by simpa using hlt⟩, rfl⟩ hz
        · exact transAt_apply_half i q _ t heq'
        · exact transAt_const_right i q t hgt
    · change ΘC (G1 _) = _
      rw [hG1, ← hΘy]
      congr 1
      by_cases htb : t ∈ Cube.boundary (Fin (l + 2))
      · exact GenLoop.boundary _ t htb
      · have hint := interior_of_not_boundary htb
        rcases le_or_gt (t i : ℝ) (1 / 2) with hle | hgt
        · exact transAt_const_left i p t hle
        · exact absurd ⟨t, ⟨hint, by simpa using hgt⟩, rfl⟩ hz
  have key := homologicalDegree_sum_of_disjoint_open_supports (ΘC.comp F) g U hU hd hcover heq
    hoff (l + 1) e (euclideanHomologyCoordinate (l + 1))
  rw [Fin.sum_univ_two] at key
  change homologicalDegree e (euclideanHomologyCoordinate (l + 1)) (ΘC.comp F) =
    homologicalDegree e (euclideanHomologyCoordinate (l + 1)) (ΘC.comp G0) +
      homologicalDegree e (euclideanHomologyCoordinate (l + 1)) (ΘC.comp G1) at key
  rw [homologicalDegree_comp e e (euclideanHomologyCoordinate (l + 1)),
    homologicalDegree_comp e e (euclideanHomologyCoordinate (l + 1)),
    homologicalDegree_comp e e (euclideanHomologyCoordinate (l + 1)), ← mul_add] at key
  have hu := isUnit_homologicalDegree_homeomorph e (euclideanHomologyCoordinate (l + 1)) Θ
  exact hu.mul_left_cancel key

end

end Submission.Obl.hs304_odd_sphere_telescope_groups
