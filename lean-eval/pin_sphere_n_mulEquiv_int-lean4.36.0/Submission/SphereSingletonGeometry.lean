import Submission.SphereRegularFinite

open scoped unitInterval

noncomputable section

namespace Submission.SphereSingletonGeometry

open Set
open Submission.SphereRegularApprox

variable {m : ℕ}

theorem root_not_mem_boundary
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (t : Fin (m + 1) → I)
    (ht : p t = -(SphereGenerator.canonicalBasepoint m)) :
    t ∉ Cube.boundary (Fin (m + 1)) := by
  intro hboundary
  have hsouth := p.property t hboundary
  exact canonicalBasepoint_ne_neg m (hsouth.symm.trans ht)

theorem root_coordinate_strict
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (t : Fin (m + 1) → I)
    (ht : p t = -(SphereGenerator.canonicalBasepoint m))
    (i : Fin (m + 1)) :
    0 < (t i : ℝ) ∧ (t i : ℝ) < 1 :=
  cube_coordinate_strict_of_not_mem_boundary t
    (root_not_mem_boundary p t ht) i

theorem exists_unique_root_of_card_eq_one
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (hfinite :
      {t | p t =
        -(SphereGenerator.canonicalBasepoint m)}.Finite)
    (hcard : hfinite.toFinset.card = 1) :
    ∃ t, p t = -(SphereGenerator.canonicalBasepoint m) ∧
      ∀ u, p u = -(SphereGenerator.canonicalBasepoint m) → u = t := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard
  refine ⟨t, ?_, ?_⟩
  · have : t ∈ hfinite.toFinset := by simp [ht]
    simpa using this
  · intro u hu
    have humem : u ∈ hfinite.toFinset := by simpa
    rw [ht] at humem
    simpa using humem

/-- The product metric on the cube is bounded by the Euclidean norm after
including the cube in `Domain`. -/
theorem dist_le_norm_cubeDomain_sub
    (s t : Fin (m + 1) → I) :
    dist s t ≤ ‖cubeDomain m s - cubeDomain m t‖ := by
  apply (dist_pi_le_iff (norm_nonneg _)).2
  intro i
  change
    dist (s i : ℝ) (t i : ℝ) ≤
      ‖cubeDomain m s - cubeDomain m t‖
  calc
    dist (s i : ℝ) (t i : ℝ) =
        ‖(cubeDomain m s - cubeDomain m t) i‖ := by
      simp [cubeDomain, SmoothSphereApprox.cubeCoe, Real.dist_eq]
    _ ≤ ‖cubeDomain m s - cubeDomain m t‖ :=
      PiLp.norm_apply_le _ _

def marginFactor (t : Fin (m + 1) → I)
    (i : Fin (m + 1)) : ℝ :=
  (t i : ℝ) * (1 - (t i : ℝ))

def marginProduct (t : Fin (m + 1) → I) : ℝ :=
  ∏ i, marginFactor t i

theorem marginFactor_pos
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (t : Fin (m + 1) → I)
    (ht : p t = -(SphereGenerator.canonicalBasepoint m))
    (i : Fin (m + 1)) :
    0 < marginFactor t i := by
  exact mul_pos (root_coordinate_strict p t ht i).1
    (sub_pos.mpr (root_coordinate_strict p t ht i).2)

theorem marginFactor_le_one
    (t : Fin (m + 1) → I) (i : Fin (m + 1)) :
    marginFactor t i ≤ 1 := by
  have ht0 := (t i).property.1
  have ht1 := (t i).property.2
  dsimp only [marginFactor]
  nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]

theorem marginProduct_pos
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (t : Fin (m + 1) → I)
    (ht : p t = -(SphereGenerator.canonicalBasepoint m)) :
    0 < marginProduct t := by
  apply Finset.prod_pos
  intro i hi
  exact marginFactor_pos p t ht i

theorem marginProduct_le_left
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (t : Fin (m + 1) → I)
    (ht : p t = -(SphereGenerator.canonicalBasepoint m))
    (i : Fin (m + 1)) :
    marginProduct t ≤ (t i : ℝ) := by
  have hi : i ∈ (Finset.univ : Finset (Fin (m + 1))) :=
    Finset.mem_univ i
  have hrest1 :
      (∏ j ∈ (Finset.univ.erase i),
        marginFactor t j) ≤ 1 :=
    Finset.prod_le_one₀
      (fun j hj => (marginFactor_pos p t ht j).le)
      (fun j hj => marginFactor_le_one t j)
  rw [marginProduct, ← Finset.mul_prod_erase Finset.univ
    (marginFactor t) hi]
  calc
    marginFactor t i *
          ∏ j ∈ Finset.univ.erase i, marginFactor t j ≤
        marginFactor t i * 1 :=
      mul_le_mul_of_nonneg_left hrest1
        (marginFactor_pos p t ht i).le
    _ ≤ (t i : ℝ) := by
      dsimp only [marginFactor]
      nlinarith [(t i).property.1, (t i).property.2]

theorem marginProduct_le_right
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (t : Fin (m + 1) → I)
    (ht : p t = -(SphereGenerator.canonicalBasepoint m))
    (i : Fin (m + 1)) :
    marginProduct t ≤ 1 - (t i : ℝ) := by
  have hi : i ∈ (Finset.univ : Finset (Fin (m + 1))) :=
    Finset.mem_univ i
  have hrest1 :
      (∏ j ∈ (Finset.univ.erase i),
        marginFactor t j) ≤ 1 :=
    Finset.prod_le_one₀
      (fun j hj => (marginFactor_pos p t ht j).le)
      (fun j hj => marginFactor_le_one t j)
  rw [marginProduct, ← Finset.mul_prod_erase Finset.univ
    (marginFactor t) hi]
  calc
    marginFactor t i *
          ∏ j ∈ Finset.univ.erase i, marginFactor t j ≤
        marginFactor t i * 1 :=
      mul_le_mul_of_nonneg_left hrest1
        (marginFactor_pos p t ht i).le
    _ ≤ 1 - (t i : ℝ) := by
      dsimp only [marginFactor]
      nlinarith [(t i).property.1, (t i).property.2]

/-- Around an interior root one can choose a valid local-bubble datum with
arbitrarily small positive scale. -/
theorem exists_localDatum_scale_lt
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (t : Fin (m + 1) → I)
    (ht : p t = -(SphereGenerator.canonicalBasepoint m))
    {r : ℝ} (hr : 0 < r) :
    ∃ d : SphereBubble.LocalDatum m,
      d.center = t ∧ d.scale < r := by
  let scale : ℝ := min (marginProduct t) (r / 2)
  have hscale : 0 < scale :=
    lt_min (marginProduct_pos p t ht) (half_pos hr)
  let d : SphereBubble.LocalDatum m := {
    center := t
    scale := scale
    scale_pos := hscale
    scale_le_left := fun i =>
      (min_le_left _ _).trans
        (marginProduct_le_left p t ht i)
    scale_le_right := fun i =>
      (min_le_left _ _).trans
        (marginProduct_le_right p t ht i)
  }
  refine ⟨d, rfl, ?_⟩
  exact (min_le_right _ _).trans_lt (half_lt_self hr)

/-- A radial cutoff equal to one on the local support ball and zero outside
the ball of twice the local scale. -/
def cutoff (d : SphereBubble.LocalDatum m)
    (t : Fin (m + 1) → I) : ℝ :=
  1 -
    (projIcc 0 1 zero_le_one
      ((‖cubeDomain m t - cubeDomain m d.center‖ - d.scale) /
        d.scale) : ℝ)

theorem cutoff_nonneg (d : SphereBubble.LocalDatum m)
    (t : Fin (m + 1) → I) :
    0 ≤ cutoff d t := by
  exact sub_nonneg.mpr
    (projIcc 0 1 zero_le_one
      ((‖cubeDomain m t - cubeDomain m d.center‖ - d.scale) /
        d.scale)).property.2

theorem cutoff_le_one (d : SphereBubble.LocalDatum m)
    (t : Fin (m + 1) → I) :
    cutoff d t ≤ 1 := by
  exact sub_le_self _
    (projIcc 0 1 zero_le_one
      ((‖cubeDomain m t - cubeDomain m d.center‖ - d.scale) /
        d.scale)).property.1

theorem continuous_cutoff (d : SphereBubble.LocalDatum m) :
    Continuous (cutoff d) := by
  unfold cutoff
  fun_prop

theorem cutoff_eq_one_of_norm_le
    (d : SphereBubble.LocalDatum m)
    (t : Fin (m + 1) → I)
    (ht :
      ‖cubeDomain m t - cubeDomain m d.center‖ ≤ d.scale) :
    cutoff d t = 1 := by
  unfold cutoff
  rw [projIcc_of_le_left]
  · norm_num
  · exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) d.scale_pos.le

theorem cutoff_eq_zero_of_two_scale_le_norm
    (d : SphereBubble.LocalDatum m)
    (t : Fin (m + 1) → I)
    (ht :
      2 * d.scale ≤
        ‖cubeDomain m t - cubeDomain m d.center‖) :
    cutoff d t = 0 := by
  unfold cutoff
  rw [projIcc_of_right_le]
  · norm_num
  · apply (le_div_iff₀ d.scale_pos).2
    linarith

theorem norm_sub_eq_scale_mul_norm_localCoordinates
    (d : SphereBubble.LocalDatum m)
    (t : Fin (m + 1) → I) :
    ‖cubeDomain m t - cubeDomain m d.center‖ =
      d.scale * ‖SphereBubble.localCoordinates d t‖ := by
  rw [SphereBubble.localCoordinates, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr d.scale_pos)]
  field_simp [ne_of_gt d.scale_pos]

/-- On the compact upper-hemisphere portion outside a ball around the unique
antipode root, the horizontal coordinate has a positive lower bound. -/
theorem exists_pos_horizontal_lower_bound_off_ball
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (t : Fin (m + 1) → I)
    (_ht : p t = -(SphereGenerator.canonicalBasepoint m))
    (hunique :
      ∀ u, p u = -(SphereGenerator.canonicalBasepoint m) → u = t)
    {r : ℝ} (hr : 0 < r) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ u, r ≤ ‖cubeDomain m u - cubeDomain m t‖ →
        0 ≤ vertical m (p u) →
          μ ≤ ‖horizontal m (p u : Target m)‖ := by
  let K : Set (Fin (m + 1) → I) :=
    {u | r ≤ ‖cubeDomain m u - cubeDomain m t‖ ∧
      0 ≤ vertical m (p u)}
  have hnorm :
      Continuous
        (fun u : Fin (m + 1) → I =>
          ‖cubeDomain m u - cubeDomain m t‖) := by
    fun_prop
  have hvertical :
      Continuous
        (fun u : Fin (m + 1) → I =>
          vertical m (p u)) := by
    fun_prop
  have hKcompact : IsCompact K := by
    apply IsClosed.isCompact
    exact
      (isClosed_le continuous_const hnorm).inter
        (isClosed_le continuous_const hvertical)
  by_cases hK : K.Nonempty
  · have hhorizontal :
        Continuous
          (fun u : Fin (m + 1) → I =>
            ‖horizontal m (p u : Target m)‖) := by
      fun_prop
    obtain ⟨u₀, hu₀, hmin⟩ :=
      hKcompact.exists_isMinOn hK hhorizontal.continuousOn
    let μ : ℝ := ‖horizontal m (p u₀ : Target m)‖
    have hμ : 0 < μ := by
      apply lt_of_le_of_ne (norm_nonneg _) ?_
      intro hzero
      have hhorizontalZero :
          horizontal m (p u₀ : Target m) = 0 :=
        norm_eq_zero.mp hzero.symm
      have hdecomp :=
        norm_sq_horizontal_add_vertical m (p u₀ : Target m)
      rw [SphereGenerator.sphere_norm_eq_one m (p u₀),
        hhorizontalZero, norm_zero] at hdecomp
      have hverticalNonneg : 0 ≤ vertical m (p u₀) := hu₀.2
      have hverticalOne : vertical m (p u₀) = 1 := by
        nlinarith
      have hroot :
          p u₀ = -(SphereGenerator.canonicalBasepoint m) :=
        SphereCap.eq_antipode_of_vertical_eq_one
          (p u₀) hverticalOne
      have hut : u₀ = t := hunique u₀ hroot
      have hfar := hu₀.1
      rw [hut, sub_self, norm_zero] at hfar
      linarith
    refine ⟨μ, hμ, ?_⟩
    intro u hfar hupper
    exact hmin ⟨hfar, hupper⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro u hfar hupper
    exfalso
    exact hK ⟨u, hfar, hupper⟩

end Submission.SphereSingletonGeometry
