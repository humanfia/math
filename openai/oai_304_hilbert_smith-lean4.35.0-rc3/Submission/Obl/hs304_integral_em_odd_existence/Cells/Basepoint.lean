import Mathlib
import Submission.Obl.hs304_sphere_telescope_lower_connectivity

/-!
# Changing the base point of a homotopy group

Triviality of `HomotopyGroup.Pi d Y y` only depends on the path component of `y`
(`pi_subsingleton_of_joined`, `pi_subsingleton_of_pathConnected`).

For `d = 0` this holds because `π₀` is the set of path components. For `d ≥ 1` we first prove
the homotopy extension property of the pair `(I^N, ∂I^N)` in the special case needed here
(`exists_cube_path_extension`): a map `γ : I^N → Y` sending `∂I^N` to `y` and a path `p` from
`y` give a homotopy `F : I × I^N → Y` starting at `γ` which at time `t` sends `∂I^N` to `p t`.
It is `γ` and `p` composed with the radial projection of `I^N × I` from the point `(c, 2)`
(`c` the centre of the cube, in sup-norm coordinates) onto `I^N × {0} ∪ ∂I^N × I`.

Such a homotopy descends to a free homotopy between the boundary-collapse sphere maps
(`sphereMap_homotopic_of_cube_homotopy`). Applied to a generalized loop `γ` at `y` and a path
from `y` to `y₀`, the sphere map of `γ` is freely homotopic to the sphere map of the generalized
loop `F (1, ·)` at `y₀`, which is nullhomotopic. The lemma
`genLoop_homotopic_const_of_sphereMap_nullhomotopic` of the accepted obligation o043 then makes
`γ` homotopic to the constant generalized loop relative to the boundary.
-/

namespace Submission.Obl.hs304_integral_em_odd_existence

open scoped unitInterval Topology Topology.Homotopy
open Submission.Lib.HS304LocalInterfaces
open Submission.Obl.hs304_sphere_telescope_lower_connectivity

noncomputable section

section CubeExtension

variable {N : Type*}

/-- The coordinatewise projection of `N → ℝ` onto the cube `I^N`. -/
def cubeClamp : C(N → ℝ, N → I) :=
  ⟨fun v i => Set.projIcc 0 1 zero_le_one (v i),
    continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)⟩

theorem coe_cubeClamp_apply {v : N → ℝ} {i : N} (h0 : 0 ≤ v i) (h1 : v i ≤ 1) :
    (cubeClamp v i : ℝ) = v i := by
  change ((Set.projIcc (0 : ℝ) 1 zero_le_one (v i) : Set.Icc (0 : ℝ) 1) : ℝ) = v i
  rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]

/-- The rescaling about the centre of the cube used on the bottom part of the radial
projection: the ray from `(c, 2)` through `(s, t)` meets `I^N × {0}` at
`(cubeRadialBottom t s, 0)`. -/
def cubeRadialBottom (t : ℝ) (s : N → I) : N → ℝ :=
  fun i => 1 / 2 + 2 / (2 - t) * ((s i : ℝ) - 1 / 2)

variable [Fintype N]

/-- The sup-distance of a point of the cube `I^N` from the centre of the cube. -/
def cubeSupDist (s : N → I) : ℝ :=
  ‖fun i => (s i : ℝ) - 1 / 2‖

theorem continuous_cubeSupDist : Continuous (cubeSupDist (N := N)) := by
  unfold cubeSupDist
  fun_prop

theorem abs_coe_sub_half_le (u : I) : |(u : ℝ) - 1 / 2| ≤ 1 / 2 := by
  rw [abs_le]
  constructor <;> linarith [u.2.1, u.2.2]

theorem abs_sub_half_le_cubeSupDist (s : N → I) (i : N) :
    |(s i : ℝ) - 1 / 2| ≤ cubeSupDist s := by
  have h := norm_le_pi_norm (fun i => (s i : ℝ) - 1 / 2) i
  rwa [Real.norm_eq_abs] at h

theorem cubeSupDist_le (s : N → I) : cubeSupDist s ≤ 1 / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact abs_coe_sub_half_le (s i)

theorem cubeSupDist_of_mem_boundary {s : N → I} (hs : s ∈ Cube.boundary N) :
    cubeSupDist s = 1 / 2 := by
  obtain ⟨i, hi⟩ := hs
  refine le_antisymm (cubeSupDist_le s) (le_trans ?_ (abs_sub_half_le_cubeSupDist s i))
  rcases hi with hi | hi <;> rw [hi] <;> norm_num

theorem mem_boundary_of_cubeSupDist {s : N → I} (hs : cubeSupDist s = 1 / 2) :
    s ∈ Cube.boundary N := by
  by_contra hb
  have hlt : cubeSupDist s < 1 / 2 := by
    refine (pi_norm_lt_iff (by norm_num)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_lt]
    have h0 : (s i : ℝ) ≠ 0 := fun h => hb ⟨i, Or.inl (Subtype.ext h)⟩
    have h1 : (s i : ℝ) ≠ 1 := fun h => hb ⟨i, Or.inr (Subtype.ext h)⟩
    have h0' : (0 : ℝ) < s i := lt_of_le_of_ne (s i).2.1 (Ne.symm h0)
    have h1' : (s i : ℝ) < 1 := lt_of_le_of_ne (s i).2.2 h1
    constructor <;> linarith
  linarith

theorem cubeRadialBottom_mem {t : ℝ} (ht : t ≤ 1) {s : N → I}
    (h : 4 * cubeSupDist s ≤ 2 - t) (i : N) :
    0 ≤ cubeRadialBottom t s i ∧ cubeRadialBottom t s i ≤ 1 := by
  have hpos : 0 < 2 - t := by linarith
  have hi := abs_sub_half_le_cubeSupDist s i
  have hle : |2 / (2 - t) * ((s i : ℝ) - 1 / 2)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (div_pos two_pos hpos)]
    calc 2 / (2 - t) * |(s i : ℝ) - 1 / 2| ≤ 2 / (2 - t) * cubeSupDist s := by gcongr
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
        linarith
  rw [abs_le] at hle
  unfold cubeRadialBottom
  constructor <;> linarith [hle.1, hle.2]

theorem cubeSupDist_cubeClamp_radialBottom {t : ℝ} (ht : t ≤ 1) {s : N → I}
    (h : 4 * cubeSupDist s ≤ 2 - t) :
    cubeSupDist (cubeClamp (cubeRadialBottom t s)) = 2 / (2 - t) * cubeSupDist s := by
  have hpos : 0 < 2 - t := by linarith
  have hfun : (fun i => ((cubeClamp (cubeRadialBottom t s) i : ℝ) - 1 / 2)) =
      (2 / (2 - t)) • (fun i => (s i : ℝ) - 1 / 2) := by
    funext i
    rw [coe_cubeClamp_apply (cubeRadialBottom_mem ht h i).1 (cubeRadialBottom_mem ht h i).2]
    simp only [cubeRadialBottom, Pi.smul_apply, smul_eq_mul]
    ring
  unfold cubeSupDist
  rw [hfun, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hpos)]

variable {Y : Type*} [TopologicalSpace Y] {y y₀ : Y}

/-- The extension of `γ` along the path `p`: `γ` and `p` composed with the radial projection of
`I × I^N` from the point `(2, c)` onto `{0} × I^N ∪ I × ∂I^N`. -/
def cubeRadialExt (γ : C(N → I, Y)) (p : Path y y₀) (q : I × (N → I)) : Y :=
  if 4 * cubeSupDist q.2 ≤ 2 - (q.1 : ℝ) then γ (cubeClamp (cubeRadialBottom q.1 q.2))
  else p.extend (2 - (2 - (q.1 : ℝ)) / (2 * cubeSupDist q.2))

theorem continuous_cubeRadialExt (γ : C(N → I, Y)) (p : Path y y₀)
    (hγ : ∀ s ∈ Cube.boundary N, γ s = y) : Continuous (cubeRadialExt γ p) := by
  have hd : Continuous fun q : I × (N → I) => cubeSupDist q.2 :=
    continuous_cubeSupDist.comp continuous_snd
  have ht : Continuous fun q : I × (N → I) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  unfold cubeRadialExt
  refine continuous_if_le (continuous_const.mul hd) (continuous_const.sub ht) ?_ ?_ ?_
  · refine Continuous.continuousOn (γ.continuous.comp (cubeClamp.continuous.comp
      (continuous_pi fun i => ?_)))
    refine continuous_const.add ((continuous_const.div (continuous_const.sub ht) fun q => ?_).mul
      ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub
        continuous_const))
    show (2 : ℝ) - (q.1 : ℝ) ≠ 0
    exact ne_of_gt (by linarith [q.1.2.2])
  · refine p.continuous_extend.comp_continuousOn (continuousOn_const.sub
      ((continuous_const.sub ht).continuousOn.div (continuous_const.mul hd).continuousOn ?_))
    intro q hq
    simp only [Set.mem_ofPred_eq] at hq
    have hq1 := q.1.2.2
    have hpos : 0 < cubeSupDist q.2 := by linarith
    exact mul_ne_zero two_ne_zero hpos.ne'
  · rintro ⟨t, s⟩ hq
    simp only at hq ⊢
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hpos : 0 < 2 - (t : ℝ) := by linarith
    have hd0 : 0 < cubeSupDist s := by linarith
    have hb : cubeClamp (cubeRadialBottom t s) ∈ Cube.boundary N := by
      apply mem_boundary_of_cubeSupDist
      rw [cubeSupDist_cubeClamp_radialBottom ht1 hq.le, div_mul_eq_mul_div,
        div_eq_iff hpos.ne']
      linarith
    have hq' : (2 - (t : ℝ)) / (2 * cubeSupDist s) = 2 := by
      rw [div_eq_iff (mul_ne_zero two_ne_zero hd0.ne')]
      linarith
    rw [hγ _ hb, hq', sub_self, Path.extend_zero]

theorem cubeRadialExt_zero (γ : C(N → I, Y)) (p : Path y y₀) (s : N → I) :
    cubeRadialExt γ p (0, s) = γ s := by
  have hd := cubeSupDist_le s
  have h0 : ((0 : I) : ℝ) ≤ 1 := by simp
  have hle : 4 * cubeSupDist s ≤ 2 - ((0 : I) : ℝ) := by
    simp only [Set.Icc.coe_zero, sub_zero]
    linarith
  simp only [cubeRadialExt]
  rw [ite_eq_left hle]
  congr 1
  funext i
  apply Subtype.ext
  rw [coe_cubeClamp_apply (cubeRadialBottom_mem h0 hle i).1 (cubeRadialBottom_mem h0 hle i).2]
  simp only [cubeRadialBottom, Set.Icc.coe_zero, sub_zero]
  ring

theorem cubeRadialExt_boundary (γ : C(N → I, Y)) (p : Path y y₀)
    (hγ : ∀ s ∈ Cube.boundary N, γ s = y) (t : I) {s : N → I} (hs : s ∈ Cube.boundary N) :
    cubeRadialExt γ p (t, s) = p t := by
  by_cases ht : t = 0
  · subst ht
    rw [cubeRadialExt_zero, hγ s hs, p.source]
  · have ht' : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (fun h => ht (Subtype.ext h.symm))
    have hd := cubeSupDist_of_mem_boundary hs
    have hnot : ¬ (4 * cubeSupDist s ≤ 2 - (t : ℝ)) := by
      rw [hd]
      linarith
    simp only [cubeRadialExt]
    rw [ite_eq_right hnot, hd, show (2 : ℝ) - (2 - t) / (2 * (1 / 2)) = t by ring]
    exact p.extend_extends' t

/-- Homotopy extension for the pair `(I^N, ∂I^N)`, for homotopies that are constant on the
boundary at each time: a map `γ` sending `∂I^N` to `y` extends, along any path `p` from `y`, to a
homotopy `F` with `F (0, ·) = γ` which at time `t` sends `∂I^N` to `p t`. -/
theorem exists_cube_path_extension (γ : C(N → I, Y)) (p : Path y y₀)
    (hγ : ∀ s ∈ Cube.boundary N, γ s = y) :
    ∃ F : C(I × (N → I), Y), (∀ s, F (0, s) = γ s) ∧
      ∀ t : I, ∀ s ∈ Cube.boundary N, F (t, s) = p t :=
  ⟨⟨cubeRadialExt γ p, continuous_cubeRadialExt γ p hγ⟩, cubeRadialExt_zero γ p,
    fun t _ hs => cubeRadialExt_boundary γ p hγ t hs⟩

end CubeExtension

section SphereDescent

variable {Y : Type*} [TopologicalSpace Y]

/-- A homotopy of maps from the cube that is constant on the boundary at each time descends to a
free homotopy between the corresponding maps from the boundary-collapse sphere. -/
theorem sphereMap_homotopic_of_cube_homotopy {m : ℕ} (hm : 0 < m)
    (H : C(I × (Fin m → I), Y))
    (hb : ∀ (t : I) (s s' : Fin m → I), s ∈ Cube.boundary (Fin m) →
      s' ∈ Cube.boundary (Fin m) → H (t, s) = H (t, s'))
    (f₀ f₁ : C(Sphere m, Y)) (h₀ : ∀ s, f₀ (cubeSphereQuotient m s) = H (0, s))
    (h₁ : ∀ s, f₁ (cubeSphereQuotient m s) = H (1, s)) :
    f₀.Homotopic f₁ := by
  let Q : C(I × (Fin m → I), I × Sphere m) :=
    (ContinuousMap.id I).prodMap (cubeSphereQuotient m)
  have hQs : Function.Surjective Q := by
    rintro ⟨t, z⟩
    obtain ⟨s, rfl⟩ := cubeSphereQuotient_surjective hm z
    exact ⟨(t, s), rfl⟩
  have hQ : Topology.IsQuotientMap Q := .of_surjective_continuous hQs Q.continuous
  have hfib : Function.FactorsThrough H Q := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ hab
    have ht : t = t' := congrArg Prod.fst hab
    have hs : cubeSphereQuotient m s = cubeSphereQuotient m s' := congrArg Prod.snd hab
    subst ht
    rcases (cubeSphereQuotient_eq_iff m s s').mp hs with rfl | ⟨hs₁, hs₂⟩
    · rfl
    · exact hb t s s' hs₁ hs₂
  have hK : ∀ a, hQ.lift H hfib (Q a) = H a := fun a =>
    ContinuousMap.congr_fun (hQ.lift_comp H hfib) a
  refine ⟨{ toContinuousMap := hQ.lift H hfib, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro z
    obtain ⟨s, rfl⟩ := cubeSphereQuotient_surjective hm z
    exact (hK (0, s)).trans (h₀ s).symm
  · intro z
    obtain ⟨s, rfl⟩ := cubeSphereQuotient_surjective hm z
    exact (hK (1, s)).trans (h₁ s).symm

end SphereDescent

/-- A generalized loop at `y` is homotopic to the constant one relative to the boundary, when
the homotopy group at a point `y₀` joined to `y` is trivial (dimension at least one). -/
theorem genLoop_homotopic_const_of_joined {Y : Type*} [TopologicalSpace Y] {m : ℕ} {y₀ y : Y}
    (hj : Joined y₀ y) (h : Subsingleton (HomotopyGroup.Pi (m + 1) Y y₀))
    (γ : GenLoop (Fin (m + 1)) Y y) : GenLoop.Homotopic γ GenLoop.const := by
  have hm : 0 < m + 1 := Nat.succ_pos m
  obtain ⟨F, hF₀, hFb⟩ := exists_cube_path_extension γ.1 hj.somePath.symm γ.2
  let γ' : GenLoop (Fin (m + 1)) Y y₀ :=
    ⟨⟨fun s => F (1, s), by fun_prop⟩, fun s hs => by
      change F (1, s) = y₀
      rw [hFb 1 s hs]
      exact hj.somePath.symm.target⟩
  have hγ' : GenLoop.Homotopic γ' GenLoop.const :=
    Quotient.exact (@Subsingleton.elim (HomotopyGroup.Pi (m + 1) Y y₀) h ⟦γ'⟧ ⟦GenLoop.const⟧)
  obtain ⟨G⟩ := hγ'
  apply genLoop_homotopic_const_of_sphereMap_nullhomotopic hm
  refine ⟨y₀, ContinuousMap.Homotopic.trans (g := genLoopSphereMap hm γ') ?_ ?_⟩
  · refine sphereMap_homotopic_of_cube_homotopy hm F ?_ _ _ ?_ ?_
    · intro t s s' hs hs'
      rw [hFb t s hs, hFb t s' hs']
    · intro s
      rw [hF₀ s]
      exact ContinuousMap.congr_fun (genLoopSphereMap_comp hm γ) s
    · intro s
      exact ContinuousMap.congr_fun (genLoopSphereMap_comp hm γ') s
  · refine sphereMap_homotopic_of_cube_homotopy hm G.toHomotopy.toContinuousMap ?_ _ _ ?_ ?_
    · intro t s s' hs hs'
      change G (t, s) = G (t, s')
      rw [G.eq_fst t hs, G.eq_fst t hs', γ'.2 s hs, γ'.2 s' hs']
    · intro s
      change _ = G (0, s)
      rw [G.apply_zero]
      exact ContinuousMap.congr_fun (genLoopSphereMap_comp hm γ') s
    · intro s
      change _ = G (1, s)
      rw [G.apply_one]
      rfl

/-- Triviality of a homotopy group only depends on the path component of the base point. -/
theorem pi_subsingleton_of_joined {Y : Type} [TopologicalSpace Y] {d : ℕ} {y₀ y : Y}
    (hj : Joined y₀ y) (h : Subsingleton (HomotopyGroup.Pi d Y y₀)) :
    Subsingleton (HomotopyGroup.Pi d Y y) := by
  rcases d with _ | m
  · have : Subsingleton (ZerothHomotopy Y) :=
      (HomotopyGroup.pi0EquivZerothHomotopy (x := y₀)).symm.subsingleton
    exact (HomotopyGroup.pi0EquivZerothHomotopy (x := y)).subsingleton
  · refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        exact Quotient.sound ((genLoop_homotopic_const_of_joined hj h a).trans
          (genLoop_homotopic_const_of_joined hj h b).symm)

/-- In a path-connected space, triviality of a homotopy group does not depend on the base
point. -/
theorem pi_subsingleton_of_pathConnected {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
    {d : ℕ} (y₀ : Y) (h : Subsingleton (HomotopyGroup.Pi d Y y₀)) (y : Y) :
    Subsingleton (HomotopyGroup.Pi d Y y) :=
  pi_subsingleton_of_joined (PathConnectedSpace.joined y₀ y) h

end

end Submission.Obl.hs304_integral_em_odd_existence
