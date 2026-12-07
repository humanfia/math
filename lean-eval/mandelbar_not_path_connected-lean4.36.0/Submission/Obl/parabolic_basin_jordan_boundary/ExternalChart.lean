import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_basin_antiquadratic_cover.Exhaustion
import Submission.Obl.parabolic_basin_jordan_boundary.Unbranched

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

/-!
# The external chart of the filled Julia set

For the antiholomorphic quadratic map `f = Tantibar c` with `0` in the interior of the filled
Julia set `K`, we construct the inverse Böttcher map `Ψ` of the basin of infinity.

Inverting the plane, the basin of infinity becomes the domain
`V = {0} ∪ {v | v⁻¹ ∉ K}` (`extInvSet (filledJulia c)ᶜ`), on which `f` becomes the
antiholomorphic map `Q v = conj v ^ 2 / (1 + c conj v ^ 2)`, i.e. a Möbius map composed with
`v ↦ conj v ^ 2`.  The domain `V` is simply connected: it is exhausted by the inverted escape
regions, each obtained from the previous one by a quadratic pullback of a Möbius image
(`quadratic_preimage_chart`).  The quadratic chart of `V` relative to its Möbius pullback gives
two Riemann maps of `V` fixing `0`, which differ by a rotation (Schwarz lemma).  Normalizing the
rotation by a cube root gives a Riemann map `a` of `V` with `a (Q v) = conj (a v) ^ 2`, and
`Ψ ζ = (a.symm (ζ⁻¹ / ν))⁻¹`.
-/

namespace Submission.Obl.parabolic_basin_jordan_boundary

/-- The inversion of a set, with the origin added. -/
def extInvSet (O : Set ℂ) : Set ℂ := {v | v = 0 ∨ v⁻¹ ∈ O}

/-- The pullback of a set under the Möbius map `u ↦ u / (1 + c u)`. -/
def extMobPull (c : ℂ) (X : Set ℂ) : Set ℂ := {u | 1 + c * u ≠ 0 ∧ u / (1 + c * u) ∈ X}

/-- The points escaping beyond the escape radius after `n` steps. -/
def extEscape (c : ℂ) (n : ℕ) : Set ℂ := {w | ‖c‖ + 2 < ‖(Tantibar c)^[n] w‖}

lemma ext_tantibar_zero_apply (v : ℂ) : Tantibar 0 v = conj v ^ 2 := by
  simp [Tantibar]

lemma ext_tantibar_inv_eq (c : ℂ) {v : ℂ} (hv : v ≠ 0) :
    Tantibar c v⁻¹ = (1 + c * conj v ^ 2) / conj v ^ 2 := by
  have hv' : conj v ≠ 0 := (map_ne_zero _).mpr hv
  simp only [Tantibar, map_inv₀]
  field_simp

lemma isOpen_extInvSet {O : Set ℂ} {R : ℝ} (hO : IsOpen O) (hR : 0 < R)
    (hout : ∀ w : ℂ, R < ‖w‖ → w ∈ O) : IsOpen (extInvSet O) := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  by_cases hv0 : v = 0
  · subst hv0
    apply mem_of_superset (ball_mem_nhds (0 : ℂ) (inv_pos.mpr hR))
    intro w hw
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    · right
      apply hout
      have h1 : ‖w‖ < R⁻¹ := mem_ball_zero_iff.mp hw
      have h2 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      rw [norm_inv]
      exact (lt_inv_comm₀ hR h2).mpr h1
  · have hv' : v⁻¹ ∈ O := hv.resolve_left hv0
    have hmem : (fun w : ℂ => w⁻¹) ⁻¹' O ∈ 𝓝 v :=
      (continuousAt_inv₀ hv0).preimage_mem_nhds (hO.mem_nhds hv')
    exact mem_of_superset hmem (fun w hw => Or.inr hw)

lemma zero_mem_extInvSet (O : Set ℂ) : (0 : ℂ) ∈ extInvSet O := Or.inl rfl

lemma extInvSet_mono {O O' : Set ℂ} (h : O ⊆ O') : extInvSet O ⊆ extInvSet O' :=
  fun _ hv => hv.imp id (fun h' => h h')

lemma preimage_extMobPull_extInvSet (c : ℂ) {O : Set ℂ} (hO0 : (0 : ℂ) ∉ O) :
    (Tantibar 0) ⁻¹' extMobPull c (extInvSet O) = extInvSet ((Tantibar c) ⁻¹' O) := by
  ext v
  simp only [mem_preimage, ext_tantibar_zero_apply, extMobPull, extInvSet, mem_ofPred_eq]
  by_cases hv : v = 0
  · subst hv
    simp
  · have hcv : conj v ^ 2 ≠ 0 := pow_ne_zero 2 ((map_ne_zero _).mpr hv)
    by_cases h1 : 1 + c * conj v ^ 2 = 0
    · have hf : Tantibar c v⁻¹ = 0 := by rw [ext_tantibar_inv_eq c hv, h1, zero_div]
      simp only [h1, hv, hf, hO0, ne_eq, not_true_eq_false, false_and, or_self]
    · have hq : conj v ^ 2 / (1 + c * conj v ^ 2) ≠ 0 := div_ne_zero hcv h1
      have hinv : (conj v ^ 2 / (1 + c * conj v ^ 2))⁻¹ = Tantibar c v⁻¹ := by
        rw [inv_div, ext_tantibar_inv_eq c hv]
      simp only [ne_eq, h1, not_false_eq_true, true_and, hq, false_or, hv, hinv]

lemma extMobPull_eq_image (c : ℂ) {X : Set ℂ} (hX : ∀ y ∈ X, 1 - c * y ≠ 0) :
    extMobPull c X = (fun y => y / (1 - c * y)) '' X := by
  ext u
  constructor
  · rintro ⟨h1, hX'⟩
    refine ⟨u / (1 + c * u), hX', ?_⟩
    have h2 : 1 - c * (u / (1 + c * u)) = 1 / (1 + c * u) := by
      field_simp
      ring
    have h1' : 1 + u * c ≠ 0 := by rwa [mul_comm u c]
    simp only
    rw [h2]
    field_simp
  · rintro ⟨y, hy, rfl⟩
    have h1 := hX y hy
    have h2 : 1 + c * (y / (1 - c * y)) = 1 / (1 - c * y) := by
      field_simp
      ring
    refine ⟨by rw [h2]; exact one_div_ne_zero h1, ?_⟩
    have h1' : 1 - y * c ≠ 0 := by rwa [mul_comm y c]
    rw [h2]
    convert hy using 1
    field_simp

lemma extMobPull_open_simplyConnected (c : ℂ) {X : Set ℂ} (hXo : IsOpen X)
    (hXs : IsSimplyConnected X) (hX : ∀ y ∈ X, 1 - c * y ≠ 0) :
    IsOpen (extMobPull c X) ∧ IsSimplyConnected (extMobPull c X) := by
  have hd : DifferentiableOn ℂ (fun y : ℂ => y / (1 - c * y)) X := by
    intro y hy
    have h1 := hX y hy
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := exact h1))
  have hi : InjOn (fun y : ℂ => y / (1 - c * y)) X := by
    intro y hy y' hy' h
    have h1 := hX y hy
    have h2 := hX y' hy'
    simp only at h
    rw [div_eq_div_iff h1 h2] at h
    linear_combination h
  obtain ⟨e, hes, het, -, -, -⟩ :=
    characteristic_basin_antiquadratic_cover.analytic_chart_of_injOn hXo hd hi
  rw [extMobPull_eq_image c hX, ← het]
  exact ⟨e.open_target,
    characteristic_basin_antiquadratic_cover.simplyConnected_target_of_chart e (hes ▸ hXs)⟩

lemma extInvSet_one_sub_ne {c : ℂ} {O : Set ℂ} (hcO : c ∉ O) :
    ∀ y ∈ extInvSet O, 1 - c * y ≠ 0 := by
  rintro y hy h
  rcases hy with h0 | h0
  · rw [h0] at h
    simp at h
  · have hc : c ≠ 0 := by
      rintro rfl
      simp at h
    have hy' : y = c⁻¹ := by
      field_simp
      linear_combination -h
    rw [hy', inv_inv] at h0
    exact hcO h0

lemma isSimplyConnected_extInvSet_preimage {c : ℂ} (hc : c ≠ 0) {O : Set ℂ} {R : ℝ}
    (hO : IsOpen O) (hR : 0 < R) (hout : ∀ w : ℂ, R < ‖w‖ → w ∈ O)
    (hO0 : (0 : ℂ) ∉ O) (hcO : c ∉ O) (hsc : IsSimplyConnected (extInvSet O)) :
    IsSimplyConnected (extInvSet ((Tantibar c) ⁻¹' O)) := by
  obtain ⟨hWo, hWs⟩ := extMobPull_open_simplyConnected c (isOpen_extInvSet hO hR hout) hsc
    (extInvSet_one_sub_ne hcO)
  have hW0 : (0 : ℂ) ∈ extMobPull c (extInvSet O) := by
    simp [extMobPull, extInvSet]
  have hWne : extMobPull c (extInvSet O) ≠ univ := by
    intro h
    have hm : (-c⁻¹ : ℂ) ∈ extMobPull c (extInvSet O) := h ▸ mem_univ _
    apply hm.1
    field_simp
    ring
  obtain ⟨a, b, has, hat, -⟩ :=
    characteristic_basin_antiquadratic_cover.quadratic_preimage_chart hWo hWs hWne hW0
  rw [← preimage_extMobPull_extInvSet c hO0, ← has]
  exact characteristic_basin_antiquadratic_cover.simplyConnected_of_disc_chart a hat

lemma isOpen_extEscape (c : ℂ) (n : ℕ) : IsOpen (extEscape c n) :=
  isOpen_lt continuous_const (continuous_norm.comp ((continuous_tantibar c).iterate n))

lemma outer_mem_extEscape (c : ℂ) (n : ℕ) {w : ℂ} (hw : ‖c‖ + 2 < ‖w‖) :
    w ∈ extEscape c n := by
  have h := parabolic_characteristic_component_properties.linear_escape hw.le n
  change ‖c‖ + 2 < ‖(Tantibar c)^[n] w‖
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma extEscape_succ (c : ℂ) (n : ℕ) :
    extEscape c (n + 1) = (Tantibar c) ⁻¹' extEscape c n := by
  ext w
  simp only [extEscape, mem_ofPred_eq, mem_preimage, Function.iterate_succ_apply]

lemma extEscape_mono (c : ℂ) : Monotone (extEscape c) := by
  apply monotone_nat_of_le_succ
  intro n w hw
  have hcur : ‖c‖ + 2 ≤ ‖(Tantibar c)^[n] w‖ := le_of_lt hw
  have h := parabolic_characteristic_component_properties.escape_step hcur
  change ‖c‖ + 2 < ‖(Tantibar c)^[n + 1] w‖
  rw [Function.iterate_succ_apply']
  linarith

lemma extEscape_subset_compl (c : ℂ) (n : ℕ) : extEscape c n ⊆ (filledJulia c)ᶜ := by
  intro w hw hK
  have h := norm_le_of_mem_filledJulia (iterate_mem_filledJulia hK n)
  exact absurd hw (not_lt.mpr h)

lemma compl_filledJulia_subset_iUnion (c : ℂ) :
    (filledJulia c)ᶜ ⊆ ⋃ n, extEscape c n := by
  intro w hw
  by_contra h
  simp only [mem_iUnion, extEscape, mem_ofPred_eq, not_exists, not_lt] at h
  exact hw ⟨‖c‖ + 2, h⟩

lemma extInvSet_extEscape_zero (c : ℂ) :
    extInvSet (extEscape c 0) = ball (0 : ℂ) (‖c‖ + 2)⁻¹ := by
  have hR : (0 : ℝ) < ‖c‖ + 2 := by positivity
  ext v
  simp only [extInvSet, extEscape, Function.iterate_zero, id_eq, mem_ofPred_eq,
    mem_ball_zero_iff, norm_inv]
  by_cases hv : v = 0
  · subst hv
    simp only [true_or, norm_zero, true_iff]
    positivity
  · have h2 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    simp only [hv, false_or]
    exact lt_inv_comm₀ hR h2

lemma isSimplyConnected_ball_ext {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (ball (0 : ℂ) r) := by
  have : ContractibleSpace (ball (0 : ℂ) r) :=
    (convex_ball (0 : ℂ) r).contractibleSpace ⟨0, mem_ball_self hr⟩
  exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) r))

lemma isSimplyConnected_extStage {c z : ℂ} (hc : c ≠ 0) (hcK : c ∈ filledJulia c)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) (n : ℕ) :
    IsSimplyConnected (extInvSet (extEscape c n)) := by
  induction n with
  | zero =>
      rw [extInvSet_extEscape_zero]
      exact isSimplyConnected_ball_ext (by positivity)
  | succ n ih =>
      rw [extEscape_succ]
      refine isSimplyConnected_extInvSet_preimage hc (isOpen_extEscape c n)
        (by positivity : (0 : ℝ) < ‖c‖ + 2) (fun w hw => outer_mem_extEscape c n hw) ?_ ?_ ih
      · intro h
        have h1 : ‖c‖ + 2 < ‖(Tantibar c)^[n] 0‖ := h
        have h2 := norm_critical_orbit_le_two ht n
        linarith [norm_nonneg c]
      · exact fun h => extEscape_subset_compl c n h hcK

lemma isSimplyConnected_extBasin {c z : ℂ} (hc : c ≠ 0) (hcK : c ∈ filledJulia c)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    IsSimplyConnected (extInvSet (filledJulia c)ᶜ) := by
  have hmono : Monotone (fun n => extInvSet (extEscape c n)) :=
    fun m n h => extInvSet_mono (extEscape_mono c h)
  have hsub : ∀ n, extInvSet (extEscape c n) ⊆ extInvSet (filledJulia c)ᶜ :=
    fun n => extInvSet_mono (extEscape_subset_compl c n)
  have hcover : extInvSet (filledJulia c)ᶜ ⊆ ⋃ n, extInvSet (extEscape c n) := by
    intro v hv
    rcases hv with h0 | h0
    · exact mem_iUnion.mpr ⟨0, Or.inl h0⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp (compl_filledJulia_subset_iUnion c h0)
      exact mem_iUnion.mpr ⟨n, Or.inr hn⟩
  have hR : (0 : ℝ) < ‖c‖ + 2 := by positivity
  have hpc : IsPathConnected (extInvSet (filledJulia c)ᶜ) := by
    rw [isPathConnected_iff]
    refine ⟨⟨0, zero_mem_extInvSet _⟩, fun x hx y hy => ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hcover hy)
    have hs := (isSimplyConnected_extStage hc hcK ht (max n m)).isPathConnected
    exact (hs.joinedIn x (hmono (le_max_left n m) hn) y (hmono (le_max_right n m) hm)).mono
      (hsub _)
  exact characteristic_basin_antiquadratic_cover.simplyConnected_of_open_exhaustion hpc
    (fun n => isOpen_extInvSet (isOpen_extEscape c n) hR (fun w hw => outer_mem_extEscape c n hw))
    hmono (isSimplyConnected_extStage hc hcK ht) hsub hcover

lemma ext_mob_left {c y : ℂ} (h : 1 - c * y ≠ 0) :
    y / (1 - c * y) / (1 + c * (y / (1 - c * y))) = y := by
  have h2 : 1 + c * (y / (1 - c * y)) = 1 / (1 - c * y) := by
    field_simp
    ring
  have h1' : 1 - y * c ≠ 0 := by rwa [mul_comm y c]
  rw [h2]
  field_simp

lemma ext_mob_right {c u : ℂ} (h : 1 + c * u ≠ 0) :
    u / (1 + c * u) / (1 - c * (u / (1 + c * u))) = u := by
  have h2 : 1 - c * (u / (1 + c * u)) = 1 / (1 + c * u) := by
    field_simp
    ring
  have h1' : 1 + u * c ≠ 0 := by rwa [mul_comm u c]
  rw [h2]
  field_simp

/-- A holomorphic self-map of the unit disc fixing `0`, with a holomorphic left inverse of the
same kind, is a rotation. -/
lemma ext_rotation_of_disc_maps {φ χ : ℂ → ℂ}
    (hφd : DifferentiableOn ℂ φ (ball 0 1)) (hφm : MapsTo φ (ball 0 1) (ball 0 1))
    (hφ0 : φ 0 = 0)
    (hχd : DifferentiableOn ℂ χ (ball 0 1)) (hχm : MapsTo χ (ball 0 1) (ball 0 1))
    (hχ0 : χ 0 = 0)
    (hinv : ∀ u ∈ ball (0 : ℂ) 1, χ (φ u) = u) :
    ∃ lam : ℂ, ‖lam‖ = 1 ∧ ∀ u ∈ ball (0 : ℂ) 1, φ u = lam * u := by
  have hφm0 : MapsTo φ (ball 0 1) (closedBall 0 1) := hφm.mono_right ball_subset_closedBall
  have hφm' : MapsTo φ (ball 0 1) (closedBall (φ 0) 1) := by
    rw [hφ0]
    exact hφm0
  have hχm0 : MapsTo χ (ball 0 1) (closedBall 0 1) := hχm.mono_right ball_subset_closedBall
  have hnorm : ∀ u ∈ ball (0 : ℂ) 1, ‖φ u‖ = ‖u‖ := by
    intro u hu
    have hu' : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    have h1 : ‖φ u‖ ≤ ‖u‖ := Complex.norm_le_norm_of_mapsTo_ball hφd hφm0 hφ0 hu'
    have hφu : ‖φ u‖ < 1 := mem_ball_zero_iff.mp (hφm hu)
    have h2 : ‖χ (φ u)‖ ≤ ‖φ u‖ := Complex.norm_le_norm_of_mapsTo_ball hχd hχm0 hχ0 hφu
    rw [hinv u hu] at h2
    exact le_antisymm h1 h2
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hd : ‖dslope φ 0 (1 / 2)‖ = 1 / 1 := by
    rw [dslope_of_ne _ (by norm_num : (1 / 2 : ℂ) ≠ 0), slope_def_module, hφ0, sub_zero,
      sub_zero, norm_smul, norm_inv, hnorm _ hhalf]
    have h : ‖(1 / 2 : ℂ)‖ ≠ 0 := by norm_num
    field_simp
  obtain ⟨C, hC, hEq⟩ :=
    Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hφd hφm' ⟨1 / 2, hhalf, hd⟩
  refine ⟨C, by simpa using hC, fun u hu => ?_⟩
  rw [hEq hu]
  simp only [hφ0, sub_zero, zero_add, smul_eq_mul, mul_comm]

/-- The Riemann map of a domain invariant under the antiholomorphic map
`v ↦ conj v ^ 2 / (1 + c conj v ^ 2)` conjugates it to `ζ ↦ conj ζ ^ 2` up to a rotation. -/
lemma ext_exists_rotated_chart {c : ℂ} (hc : c ≠ 0) {V : Set ℂ} (hVo : IsOpen V)
    (hVsc : IsSimplyConnected V) (hV0 : (0 : ℂ) ∈ V) (hVc : ∀ y ∈ V, 1 - c * y ≠ 0)
    (hpre : (Tantibar 0) ⁻¹' extMobPull c V = V) :
    ∃ (a : OpenPartialHomeomorph ℂ ℂ) (lam : ℂ), a.source = V ∧ a.target = ball (0 : ℂ) 1 ∧
      a 0 = 0 ∧ ‖lam‖ = 1 ∧
      ∀ v ∈ V, lam * a (conj v ^ 2 / (1 + c * conj v ^ 2)) = conj (a v) ^ 2 := by
  obtain ⟨hWo, hWs⟩ := extMobPull_open_simplyConnected c hVo hVsc hVc
  have hW0 : (0 : ℂ) ∈ extMobPull c V := by
    simp [extMobPull, hV0]
  have hWne : extMobPull c V ≠ univ := by
    intro h
    have hm : (-c⁻¹ : ℂ) ∈ extMobPull c V := h ▸ mem_univ _
    apply hm.1
    field_simp
    ring
  obtain ⟨a, b, has, hat, haa, hai, hbs, hbt, hba, hbi, hb0, hab⟩ :=
    characteristic_basin_antiquadratic_cover.quadratic_preimage_chart hWo hWs hWne hW0
  rw [hpre] at has
  have ha0 : a 0 = 0 := by
    have h := hab 0
    rw [ext_tantibar_zero_apply, map_zero, zero_pow two_ne_zero, hb0] at h
    have h' : conj (a 0) = 0 := (pow_eq_zero_iff two_ne_zero).mp h.symm
    simpa using h'
  have hNW : ∀ y ∈ V, y / (1 - c * y) ∈ extMobPull c V := by
    intro y hy
    rw [extMobPull_eq_image c hVc]
    exact mem_image_of_mem _ hy
  have hMV : ∀ u ∈ extMobPull c V, u / (1 + c * u) ∈ V := fun u hu => hu.2
  have hNd : DifferentiableOn ℂ (fun y : ℂ => y / (1 - c * y)) V := by
    intro y hy
    have h1 := hVc y hy
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := exact h1))
  have hMd : DifferentiableOn ℂ (fun u : ℂ => u / (1 + c * u)) (extMobPull c V) := by
    intro u hu
    have h1 := hu.1
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := exact h1))
  have had : DifferentiableOn ℂ (fun w => a w) V := has ▸ haa.differentiableOn
  have haid : DifferentiableOn ℂ (fun w => a.symm w) (ball 0 1) := hat ▸ hai.differentiableOn
  have hbd : DifferentiableOn ℂ (fun w => b w) (extMobPull c V) := hbs ▸ hba.differentiableOn
  have hbid : DifferentiableOn ℂ (fun w => b.symm w) (ball 0 1) := hbt ▸ hbi.differentiableOn
  have haim : MapsTo (fun w => a.symm w) (ball 0 1) V := by
    intro u hu
    rw [← has]
    exact a.map_target (hat ▸ hu)
  have ham : MapsTo (fun w => a w) V (ball 0 1) := by
    intro u hu
    rw [← hat]
    exact a.map_source (has ▸ hu)
  have hbim : MapsTo (fun w => b.symm w) (ball 0 1) (extMobPull c V) := by
    intro u hu
    rw [← hbs]
    exact b.map_target (hbt ▸ hu)
  have hbm : MapsTo (fun w => b w) (extMobPull c V) (ball 0 1) := by
    intro u hu
    rw [← hbt]
    exact b.map_source (hbs ▸ hu)
  have hai0 : a.symm 0 = 0 := by
    have h := a.left_inv (has ▸ hV0 : (0 : ℂ) ∈ a.source)
    rwa [ha0] at h
  have hbi0 : b.symm 0 = 0 := by
    have h := b.left_inv (hbs ▸ hW0 : (0 : ℂ) ∈ b.source)
    rwa [hb0] at h
  let φ : ℂ → ℂ := fun u => b (a.symm u / (1 - c * a.symm u))
  let χ : ℂ → ℂ := fun u => a (b.symm u / (1 + c * b.symm u))
  have hφd : DifferentiableOn ℂ φ (ball 0 1) :=
    hbd.comp (hNd.comp haid haim) (fun u hu => hNW _ (haim hu))
  have hχd : DifferentiableOn ℂ χ (ball 0 1) :=
    had.comp (hMd.comp hbid hbim) (fun u hu => hMV _ (hbim hu))
  have hφm : MapsTo φ (ball 0 1) (ball 0 1) := fun u hu => hbm (hNW _ (haim hu))
  have hχm : MapsTo χ (ball 0 1) (ball 0 1) := fun u hu => ham (hMV _ (hbim hu))
  have hφ0 : φ 0 = 0 := by
    simp only [φ, hai0, mul_zero, sub_zero, div_one, hb0]
  have hχ0 : χ 0 = 0 := by
    simp only [χ, hbi0, mul_zero, add_zero, div_one, ha0]
  have hinv : ∀ u ∈ ball (0 : ℂ) 1, χ (φ u) = u := by
    intro u hu
    have hy := haim hu
    have hN := hNW _ hy
    simp only [φ, χ]
    rw [b.left_inv (hbs ▸ hN), ext_mob_left (hVc _ hy), a.right_inv (hat ▸ hu)]
  obtain ⟨lam, hlam, hrot⟩ := ext_rotation_of_disc_maps hφd hφm hφ0 hχd hχm hχ0 hinv
  refine ⟨a, lam, has, hat, ha0, hlam, fun v hv => ?_⟩
  have hTv : conj v ^ 2 ∈ extMobPull c V := by
    have h : v ∈ (Tantibar 0) ⁻¹' extMobPull c V := hpre.symm ▸ hv
    rwa [mem_preimage, ext_tantibar_zero_apply] at h
  have hQV := hMV _ hTv
  have hrv := hrot _ (ham hQV)
  simp only [φ] at hrv
  rw [a.left_inv (has ▸ hQV), ext_mob_right hTv.1] at hrv
  rw [← hrv]
  have h := hab v
  rwa [ext_tantibar_zero_apply] at h

set_option linter.unusedVariables false in
/-- The inverse Böttcher map of the basin of infinity: a continuous parametrization of the
complement of the filled Julia set by the outside of the unit disc, conjugating
`ζ ↦ conj ζ ^ 2` to `Tantibar c`, and proper in the sense of the two distance estimates. -/
theorem exists_external_chart {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∃ Ψ : ℂ → ℂ,
      ContinuousOn Ψ {ζ : ℂ | 1 < ‖ζ‖} ∧
      Set.MapsTo Ψ {ζ : ℂ | 1 < ‖ζ‖} (filledJulia c)ᶜ ∧
      Set.SurjOn Ψ {ζ : ℂ | 1 < ‖ζ‖} (filledJulia c)ᶜ ∧
      (∀ ζ : ℂ, 1 < ‖ζ‖ → Tantibar c (Ψ ζ) = Ψ ((starRingEnd ℂ ζ) ^ 2)) ∧
      (∀ ε > (0:ℝ), ∃ τ > (0:ℝ), ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ →
          Metric.infDist (Ψ ζ) (filledJulia c) < ε) ∧
      (∀ τ > (0:ℝ), ∃ ε > (0:ℝ), ∀ ζ : ℂ, 1 + τ ≤ ‖ζ‖ →
          ε ≤ Metric.infDist (Ψ ζ) (filledJulia c)) := by
  -- basic facts about the critical orbit and the filled Julia set
  have hc0 : c ≠ 0 := by
    intro hc
    have h1 : (fun n : ℕ => (Tantibar c)^[n] 0) 1 = (fun n : ℕ => (Tantibar c)^[n] 0) 0 := by
      simp [Tantibar, hc]
    exact absurd (hinj h1) (by norm_num)
  have h0K : (0 : ℂ) ∈ filledJulia c := ⟨2, norm_critical_orbit_le_two ht⟩
  have hcK : c ∈ filledJulia c := by
    have h := iterate_mem_filledJulia h0K 1
    simpa [Tantibar] using h
  have h0int : (0 : ℂ) ∈ interior (filledJulia c) := by
    have hcint := criticalTail_subset_interior_filledJulia hinj hfix hd hd2 ht ⟨0, rfl⟩
    apply (iterate_mem_interior_filledJulia_iff c 0 1).mp
    simpa [Tantibar] using hcint
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0int
  have hρK' : ball (0 : ℂ) ρ ⊆ filledJulia c := hρK.trans interior_subset
  have hR : (0 : ℝ) < ‖c‖ + 2 := by positivity
  have hKR : ∀ w ∈ filledJulia c, ‖w‖ ≤ ‖c‖ + 2 := fun w hw => norm_le_of_mem_filledJulia hw
  have hKc : IsClosed (filledJulia c) := isClosed_filledJulia c
  have hKne : (filledJulia c).Nonempty := ⟨0, h0K⟩
  -- the inverted basin of infinity
  have hVo : IsOpen (extInvSet (filledJulia c)ᶜ) :=
    isOpen_extInvSet hKc.isOpen_compl hR (fun w hw hwK => absurd (hKR w hwK) (not_le.mpr hw))
  have hVsc : IsSimplyConnected (extInvSet (filledJulia c)ᶜ) :=
    isSimplyConnected_extBasin hc0 hcK ht
  have hV0 : (0 : ℂ) ∈ extInvSet (filledJulia c)ᶜ := zero_mem_extInvSet _
  have hVc : ∀ y ∈ extInvSet (filledJulia c)ᶜ, 1 - c * y ≠ 0 :=
    extInvSet_one_sub_ne (fun h => h hcK)
  have hpre : (Tantibar 0) ⁻¹' extMobPull c (extInvSet (filledJulia c)ᶜ) =
      extInvSet (filledJulia c)ᶜ := by
    rw [preimage_extMobPull_extInvSet c (fun h : (0 : ℂ) ∈ (filledJulia c)ᶜ => h h0K)]
    congr 1
    ext w
    simp only [mem_preimage, mem_compl_iff]
    exact not_congr (by simpa using iterate_mem_filledJulia_iff c w 1)
  obtain ⟨a, lam, has, hat, ha0, hlam, hconj⟩ :=
    ext_exists_rotated_chart hc0 hVo hVsc hV0 hVc hpre
  obtain ⟨ν, hν3⟩ := IsAlgClosed.exists_pow_nat_eq lam (by norm_num : 0 < 3)
  have hν : ‖ν‖ = 1 := by
    have h := congrArg norm hν3
    rw [norm_pow, hlam] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ν) (by norm_num)).mp h
  have hν0 : ν ≠ 0 := by
    intro h
    rw [h, norm_zero] at hν
    exact zero_ne_one hν
  -- pointwise facts
  have hζ0 : ∀ ζ : ℂ, 1 < ‖ζ‖ → ζ ≠ 0 := by
    rintro ζ hζ rfl
    rw [norm_zero] at hζ
    linarith
  have hnormu : ∀ ζ : ℂ, ‖ν⁻¹ * ζ⁻¹‖ = ‖ζ‖⁻¹ := by
    intro ζ
    rw [norm_mul, norm_inv, norm_inv, hν, inv_one, one_mul]
  have hu : ∀ ζ : ℂ, 1 < ‖ζ‖ → ν⁻¹ * ζ⁻¹ ∈ a.target ∧ ν⁻¹ * ζ⁻¹ ≠ 0 := by
    intro ζ hζ
    refine ⟨?_, mul_ne_zero (inv_ne_zero hν0) (inv_ne_zero (hζ0 ζ hζ))⟩
    rw [hat, mem_ball_zero_iff, hnormu]
    exact inv_lt_one_of_one_lt₀ hζ
  have hv : ∀ u ∈ a.target, u ≠ 0 →
      a.symm u ∈ extInvSet (filledJulia c)ᶜ ∧ a.symm u ≠ 0 := by
    intro u hu hu0
    refine ⟨has ▸ a.map_target hu, ?_⟩
    intro h
    apply hu0
    rw [← a.right_inv hu, h, ha0]
  have hvK : ∀ v ∈ extInvSet (filledJulia c)ᶜ, v ≠ 0 → v⁻¹ ∉ filledJulia c :=
    fun v hv hv0 => hv.resolve_left hv0
  -- uniform estimates near the origin of the inverted plane
  set r₀ : ℝ := (‖c‖ + 2 + 1)⁻¹ with hr₀def
  have hr₀ : 0 < r₀ := by positivity
  have hsmall : ∀ v : ℂ, v ≠ 0 → ‖v‖ ≤ r₀ → ‖c‖ + 2 + 1 ≤ ‖v⁻¹‖ := by
    intro v hv0 hv
    rw [norm_inv]
    have h2 : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    calc ‖c‖ + 2 + 1 = r₀⁻¹ := (inv_inv _).symm
      _ ≤ ‖v‖⁻¹ := inv_anti₀ h2 hv
  have hballV : closedBall (0 : ℂ) r₀ ⊆ extInvSet (filledJulia c)ᶜ := by
    intro v hv
    by_cases hv0 : v = 0
    · exact Or.inl hv0
    · right
      intro hK
      have h1 := hKR _ hK
      have h2 := hsmall v hv0 (mem_closedBall_zero_iff.mp hv)
      linarith
  have hFc : ContinuousOn (fun v : ℂ => infDist v⁻¹ (filledJulia c)) {v : ℂ | r₀ ≤ ‖v‖} := by
    intro v hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      have h : r₀ ≤ ‖(0 : ℂ)‖ := hv
      rw [norm_zero] at h
      linarith
    exact ((continuous_infDist_pt _).continuousAt.comp (continuousAt_inv₀ hv0)).continuousWithinAt
  refine ⟨fun ζ => (a.symm (ν⁻¹ * ζ⁻¹))⁻¹, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity
    intro ζ hζ
    obtain ⟨hut, hu0⟩ := hu ζ hζ
    obtain ⟨-, hv0⟩ := hv _ hut hu0
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun ζ : ℂ => ν⁻¹ * ζ⁻¹) ζ :=
      continuousAt_const.mul (continuousAt_inv₀ (hζ0 ζ hζ))
    have h2 : ContinuousAt a.symm (ν⁻¹ * ζ⁻¹) := a.continuousAt_symm hut
    have h3 : ContinuousAt (fun v : ℂ => v⁻¹) (a.symm (ν⁻¹ * ζ⁻¹)) := continuousAt_inv₀ hv0
    have h4 : ContinuousAt (fun ζ : ℂ => a.symm (ν⁻¹ * ζ⁻¹)) ζ :=
      ContinuousAt.comp (f := fun ζ : ℂ => ν⁻¹ * ζ⁻¹) h2 h1
    exact ContinuousAt.comp (f := fun ζ : ℂ => a.symm (ν⁻¹ * ζ⁻¹)) h3 h4
  · -- maps into the complement
    intro ζ hζ
    obtain ⟨hut, hu0⟩ := hu ζ hζ
    obtain ⟨hvV, hv0⟩ := hv _ hut hu0
    exact hvK _ hvV hv0
  · -- onto the complement
    intro w hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hw h0K
    have hvV : w⁻¹ ∈ extInvSet (filledJulia c)ᶜ := Or.inr (by rwa [inv_inv])
    have hvs : w⁻¹ ∈ a.source := has ▸ hvV
    have hu0 : a w⁻¹ ≠ 0 := by
      intro h
      have h' := a.injOn hvs (has ▸ hV0) (h.trans ha0.symm)
      exact inv_ne_zero hw0 h'
    have hut : a w⁻¹ ∈ ball (0 : ℂ) 1 := hat ▸ a.map_source hvs
    refine ⟨(ν * a w⁻¹)⁻¹, ?_, ?_⟩
    · change 1 < ‖(ν * a w⁻¹)⁻¹‖
      rw [norm_inv, norm_mul, hν, one_mul]
      exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hu0, mem_ball_zero_iff.mp hut⟩
    · change (a.symm (ν⁻¹ * ((ν * a w⁻¹)⁻¹)⁻¹))⁻¹ = w
      rw [inv_inv, ← mul_assoc, inv_mul_cancel₀ hν0, one_mul, a.left_inv hvs, inv_inv]
  · -- the conjugacy
    intro ζ hζ
    obtain ⟨hut, hu0⟩ := hu ζ hζ
    obtain ⟨hvV, hv0⟩ := hv _ hut hu0
    have hav : a (a.symm (ν⁻¹ * ζ⁻¹)) = ν⁻¹ * ζ⁻¹ := a.right_inv hut
    set v := a.symm (ν⁻¹ * ζ⁻¹) with hvdef
    have hfv : Tantibar c v⁻¹ ∉ filledJulia c := by
      intro h
      apply hvK v hvV hv0
      exact (iterate_mem_filledJulia_iff c v⁻¹ 1).mp (by simpa using h)
    have hf0 : Tantibar c v⁻¹ ≠ 0 := by
      intro h
      rw [h] at hfv
      exact hfv h0K
    have h1 : 1 + c * conj v ^ 2 ≠ 0 := by
      intro h
      apply hf0
      rw [ext_tantibar_inv_eq c hv0, h, zero_div]
    have hQ : conj v ^ 2 / (1 + c * conj v ^ 2) = (Tantibar c v⁻¹)⁻¹ := by
      rw [ext_tantibar_inv_eq c hv0, inv_div]
    have hQV : (Tantibar c v⁻¹)⁻¹ ∈ extInvSet (filledJulia c)ᶜ := Or.inr (by rwa [inv_inv])
    have hrel := hconj v hvV
    rw [hQ, hav] at hrel
    have hconjν : conj ν = ν⁻¹ := (Complex.inv_eq_conj hν).symm
    have hcu : conj (ν⁻¹ * ζ⁻¹) = ν * (conj ζ)⁻¹ := by
      simp only [map_mul, map_inv₀, hconjν, inv_inv]
    rw [hcu, ← hν3] at hrel
    have hζc : conj ζ ≠ 0 := (map_ne_zero _).mpr (hζ0 ζ hζ)
    have hkey : a (Tantibar c v⁻¹)⁻¹ = ν⁻¹ * ((conj ζ) ^ 2)⁻¹ := by
      have h3 : a (Tantibar c v⁻¹)⁻¹ = (ν ^ 3)⁻¹ * (ν * (conj ζ)⁻¹) ^ 2 := by
        rw [← hrel, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hν0), one_mul]
      rw [h3]
      field_simp
    change Tantibar c v⁻¹ = (a.symm (ν⁻¹ * ((starRingEnd ℂ ζ) ^ 2)⁻¹))⁻¹
    rw [← hkey, a.left_inv (has ▸ hQV), inv_inv]
  · -- points close to the unit circle are mapped close to the filled Julia set
    intro ε hε
    let N : Set ℂ := closedBall (0 : ℂ) r₀ ∪
      ({v : ℂ | r₀ ≤ ‖v‖} ∩ (fun v : ℂ => infDist v⁻¹ (filledJulia c)) ⁻¹' Ici ε)
    have hNV : N ⊆ extInvSet (filledJulia c)ᶜ := by
      rintro v (hv | ⟨-, hv2⟩)
      · exact hballV hv
      · right
        intro hK
        have h0 : infDist v⁻¹ (filledJulia c) = 0 := infDist_zero_of_mem hK
        have h2 : ε ≤ infDist v⁻¹ (filledJulia c) := hv2
        linarith
    have hNc : IsCompact N := by
      apply Metric.isCompact_of_isClosed_isBounded
      · exact isClosed_closedBall.union (hFc.preimage_isClosed_of_isClosed
          (isClosed_le continuous_const continuous_norm) isClosed_Ici)
      · apply (isBounded_closedBall (x := (0 : ℂ)) (r := max r₀ ρ⁻¹)).subset
        rintro v (hv | ⟨-, hv2⟩)
        · exact closedBall_subset_closedBall (le_max_left _ _) hv
        · rw [mem_closedBall_zero_iff]
          by_contra hlt'
          have hlt := not_le.mp hlt'
          have hv0 : v ≠ 0 := by
            rintro rfl
            rw [norm_zero] at hlt
            have := le_max_left r₀ ρ⁻¹
            linarith
          have hin : v⁻¹ ∈ ball (0 : ℂ) ρ := by
            rw [mem_ball_zero_iff, norm_inv]
            exact (inv_lt_comm₀ (norm_pos_iff.mpr hv0) hρ).mpr
              (lt_of_le_of_lt (le_max_right _ _) hlt)
          have h0 : infDist v⁻¹ (filledJulia c) = 0 := infDist_zero_of_mem (hρK' hin)
          have h2 : ε ≤ infDist v⁻¹ (filledJulia c) := hv2
          linarith
    have haN : ContinuousOn (fun v => 1 - ‖a v‖) N :=
      continuousOn_const.sub (continuous_norm.comp_continuousOn
        (a.continuousOn.mono (has ▸ hNV)))
    obtain ⟨δ, hδ, hδN⟩ := hNc.exists_forall_le' haN (a := 0) (by
      intro v hv
      have h : a v ∈ ball (0 : ℂ) 1 := hat ▸ a.map_source (has ▸ hNV hv)
      rw [mem_ball_zero_iff] at h
      change 0 < 1 - ‖a v‖
      linarith)
    set s : ℝ := 1 - min δ (1 / 2) with hsdef
    have hs0 : 0 < s := by
      have := min_le_right δ (1 / 2)
      linarith
    have hs1 : s < 1 := by
      have := lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    refine ⟨s⁻¹ - 1, by linarith [one_lt_inv_iff₀.mpr ⟨hs0, hs1⟩], fun ζ hζ1 hζ2 => ?_⟩
    obtain ⟨hut, hu0⟩ := hu ζ hζ1
    have hav : a (a.symm (ν⁻¹ * ζ⁻¹)) = ν⁻¹ * ζ⁻¹ := a.right_inv hut
    have hgt : s < ‖a (a.symm (ν⁻¹ * ζ⁻¹))‖ := by
      rw [hav, hnormu]
      have h : ‖ζ‖ < s⁻¹ := by linarith
      exact (lt_inv_comm₀ hs0 (by linarith)).mpr h
    have hnotN : a.symm (ν⁻¹ * ζ⁻¹) ∉ N := by
      intro hN
      have h1 := hδN _ hN
      have h2 : min δ (1 / 2) ≤ δ := min_le_left _ _
      change δ ≤ 1 - ‖a (a.symm (ν⁻¹ * ζ⁻¹))‖ at h1
      linarith
    simp only [N, mem_union, mem_closedBall_zero_iff, mem_inter_iff, mem_ofPred_eq,
      mem_preimage, mem_Ici, not_or, not_and, not_le] at hnotN
    exact hnotN.2 hnotN.1.le
  · -- points away from the unit circle stay away from the filled Julia set
    intro τ hτ
    set s : ℝ := (1 + τ)⁻¹ with hsdef
    have hs1 : s < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hCsub : closedBall (0 : ℂ) s ⊆ a.target := by
      rw [hat]
      exact closedBall_subset_ball hs1
    have hCc : IsCompact (a.symm '' closedBall (0 : ℂ) s) :=
      (isCompact_closedBall _ _).image_of_continuousOn (a.continuousOn_symm.mono hCsub)
    have hCV : a.symm '' closedBall (0 : ℂ) s ⊆ extInvSet (filledJulia c)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      exact has ▸ a.map_target (hCsub hu)
    have hC'c : IsCompact (a.symm '' closedBall (0 : ℂ) s ∩ {v : ℂ | r₀ ≤ ‖v‖}) :=
      hCc.inter_right (isClosed_le continuous_const continuous_norm)
    have hFpos : ∀ v ∈ a.symm '' closedBall (0 : ℂ) s ∩ {v : ℂ | r₀ ≤ ‖v‖},
        0 < infDist v⁻¹ (filledJulia c) := by
      rintro v ⟨hvC, hvr⟩
      have hv0 : v ≠ 0 := by
        rintro rfl
        have h : r₀ ≤ ‖(0 : ℂ)‖ := hvr
        rw [norm_zero] at h
        linarith
      exact (hKc.notMem_iff_infDist_pos hKne).mp (hvK v (hCV hvC) hv0)
    obtain ⟨ε₁, hε₁, hε₁C⟩ := hC'c.exists_forall_le' (hFc.mono inter_subset_right) hFpos
    refine ⟨min ε₁ 1, lt_min hε₁ one_pos, fun ζ hζ => ?_⟩
    have hζ1 : 1 < ‖ζ‖ := by linarith
    obtain ⟨hut, hu0⟩ := hu ζ hζ1
    obtain ⟨-, hv0⟩ := hv _ hut hu0
    have hvC : a.symm (ν⁻¹ * ζ⁻¹) ∈ a.symm '' closedBall (0 : ℂ) s := by
      refine ⟨_, ?_, rfl⟩
      rw [mem_closedBall_zero_iff, hnormu]
      exact inv_anti₀ (by linarith) hζ
    by_cases hr : r₀ ≤ ‖a.symm (ν⁻¹ * ζ⁻¹)‖
    · exact (min_le_left _ _).trans (hε₁C _ ⟨hvC, hr⟩)
    · have hbig := hsmall _ hv0 (not_le.mp hr).le
      refine (min_le_right _ _).trans ?_
      change 1 ≤ infDist (a.symm (ν⁻¹ * ζ⁻¹))⁻¹ (filledJulia c)
      rw [le_infDist hKne]
      intro y hy
      have h1 := hKR y hy
      rw [dist_eq_norm]
      have h2 := norm_sub_norm_le (a.symm (ν⁻¹ * ζ⁻¹))⁻¹ y
      linarith

end Submission.Obl.parabolic_basin_jordan_boundary
