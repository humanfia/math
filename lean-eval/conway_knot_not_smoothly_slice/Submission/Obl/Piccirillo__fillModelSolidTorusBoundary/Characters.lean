import Mathlib

noncomputable section
namespace Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

open Set Function

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.character, obligation o023, Submission/Obl/hs_torus_prime_periodic/Characters.lean:35-38, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
/-- A character of the two-torus, written in its two integral coordinates. -/
def character (a b : ℤ) : C(Circle × Circle, Circle) where
  toFun z := z.1 ^ a * z.2 ^ b
  continuous_toFun := by fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.linearMap, obligation o023, Submission/Obl/hs_torus_prime_periodic/Linear.lean:17-19, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic
/-- The torus endomorphism with the indicated two rows of integer exponents. -/
def linearMap (a b c d : ℤ) : C(Circle × Circle, Circle × Circle) :=
  (character a b).prodMk (character c d)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.IsLinear, obligation o023, Submission/Obl/hs_torus_prime_periodic/Linear.lean:21-23, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic
/-- Being represented by an integral linear map. -/
def IsLinear (f : C(Circle × Circle, Circle × Circle)) : Prop :=
  ∃ a b c d : ℤ, f = linearMap a b c d

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.torusExp, obligation o023, Submission/Obl/hs_torus_prime_periodic/Characters.lean:19-20, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
/-- The standard covering of the two-torus. -/
def torusExp : C(ℝ × ℝ, Circle × Circle) := Circle.exp.prodMap Circle.exp

@[local simp] theorem character_apply (a b : ℤ) (z : Circle × Circle) :
    character a b z = z.1 ^ a * z.2 ^ b := rfl

@[local simp] theorem torusExp_apply (x : ℝ × ℝ) :
    torusExp x = (Circle.exp x.1, Circle.exp x.2) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.character_exp, obligation o023, Submission/Obl/hs_torus_prime_periodic/Characters.lean:43-45, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
theorem character_exp (a b : ℤ) (x : ℝ × ℝ) :
    character a b (torusExp x) = Circle.exp ((a : ℝ) * x.1 + (b : ℝ) * x.2) := by
  simp [Circle.exp_add]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.exists_plane_lift, obligation o023, Submission/Obl/hs_torus_prime_periodic/Characters.lean:47-53, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
/-- Every circle-valued map on the torus lifts after pullback to the plane. -/
theorem exists_plane_lift (f : C(Circle × Circle, Circle)) :
    ∃ F : C(ℝ × ℝ, ℝ), ∀ x, Circle.exp (F x) = f (torusExp x) := by
  obtain ⟨r, hr⟩ := Circle.exp_surjective (f (torusExp (0, 0)))
  obtain ⟨F, hF, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp torusExp) (0, 0) r hr
  exact ⟨F, fun x => congr_fun hF.2 x⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.torusExp_surjective, obligation o023, Submission/Obl/hs_torus_prime_periodic/Characters.lean:25-29, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
theorem torusExp_surjective : Surjective torusExp := by
  rintro ⟨z, w⟩
  obtain ⟨x, hx⟩ := Circle.exp_surjective z
  obtain ⟨y, hy⟩ := Circle.exp_surjective w
  exact ⟨(x, y), Prod.ext hx hy⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.torusExp_quotient, obligation o023, Submission/Obl/hs_torus_prime_periodic/Characters.lean:31-33, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
theorem torusExp_quotient : Topology.IsQuotientMap torusExp :=
  (Circle.isCoveringMap_exp.isOpenMap.prodMap Circle.isCoveringMap_exp.isOpenMap).isQuotientMap
    torusExp.continuous torusExp_surjective

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.periodic_descends, obligation o023, Submission/Obl/hs_torus_prime_periodic/Characters.lean:55-77, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
/-- A real function periodic in both variables descends continuously to the torus. -/
theorem periodic_descends (R : C(ℝ × ℝ, ℝ))
    (h₁ : ∀ y, Periodic (fun x => R (x, y)) (2 * Real.pi))
    (h₂ : ∀ x, Periodic (fun y => R (x, y)) (2 * Real.pi)) :
    ∃ g : C(Circle × Circle, ℝ), ∀ x, g (torusExp x) = R x := by
  have hfiber : ∀ x y, torusExp x = torusExp y → R x = R y := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (congr_arg Prod.fst h)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (congr_arg Prod.snd h)
    change x₁ = y₁ + m * (2 * Real.pi) at hm
    change x₂ = y₂ + n * (2 * Real.pi) at hn
    rw [hm, hn]
    exact ((h₁ (y₂ + n * (2 * Real.pi))).int_mul m y₁).trans
      ((h₂ y₁).int_mul n y₂)
  let s : Circle × Circle → ℝ × ℝ := fun z =>
    (Complex.arg (z.1 : ℂ), Complex.arg (z.2 : ℂ))
  have hs : ∀ z, torusExp (s z) = z := by intro z; simp [s]
  have hR : (fun z => R (s z)) ∘ torusExp = R := by
    funext x
    exact hfiber _ _ (hs (torusExp x))
  refine ⟨⟨fun z => R (s z), torusExp_quotient.continuous_iff.mpr ?_⟩, ?_⟩
  · rw [hR]; exact R.continuous
  · exact congr_fun hR

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (in that tree's lib):
--   Submission.Seed.HilbertSmith.lift_sub_eq_const, its seed library, Submission/Seed/HilbertSmith/CircleLift.lean:20-42, lib 73afa41051ce.
--   where it stands there: namespace Submission.Seed.HilbertSmith | open Set
/-- Two continuous real lifts through `Circle.exp` of the same circle-valued function on a
preconnected set differ by one fixed integer multiple of `2π`. -/
theorem lift_sub_eq_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {g₁ g₂ : X → ℝ} (h₁ : ContinuousOn g₁ S) (h₂ : ContinuousOn g₂ S)
    (h : ∀ x ∈ S, Circle.exp (g₁ x) = Circle.exp (g₂ x)) :
    ∃ n : ℤ, ∀ x ∈ S, g₁ x - g₂ x = n * (2 * Real.pi) := by
  rcases S.eq_empty_or_nonempty with hS0 | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => by simp [hS0] at hx⟩
  have hT : IsDiscrete ((AddSubgroup.zmultiples (2 * Real.pi) : AddSubgroup ℝ) : Set ℝ) := by
    rw [isDiscrete_iff_discreteTopology]
    exact inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * Real.pi)))
  have hmaps : MapsTo (fun x => g₁ x - g₂ x) S
      ((AddSubgroup.zmultiples (2 * Real.pi) : AddSubgroup ℝ) : Set ℝ) := by
    intro x hx
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h x hx)
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨m, ?_⟩
    rw [zsmul_eq_mul]
    linarith
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h x₀ hx₀)
  refine ⟨m, fun x hx => ?_⟩
  have hconst : g₁ x - g₂ x = g₁ x₀ - g₂ x₀ :=
    hS.constant_of_mapsTo hT (h₁.sub h₂) hmaps hx hx₀
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.exists_character_log, obligation o023, Submission/Obl/hs_torus_prime_periodic/Characters.lean:79-124, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
/-- A circle-valued map differs from a character by the exponential of a continuous real map. -/
theorem exists_character_log (f : C(Circle × Circle, Circle)) :
    ∃ (a b : ℤ) (g : C(Circle × Circle, ℝ)),
      ∀ z, f z = character a b z * Circle.exp (g z) := by
  obtain ⟨F, hF⟩ := exists_plane_lift f
  have hfirst : ∀ x : ℝ × ℝ,
      Circle.exp (F (x.1 + 2 * Real.pi, x.2)) = Circle.exp (F x) := by
    intro x
    rw [hF, hF]
    simp
  have hsecond : ∀ x : ℝ × ℝ,
      Circle.exp (F (x.1, x.2 + 2 * Real.pi)) = Circle.exp (F x) := by
    intro x
    rw [hF, hF]
    simp
  obtain ⟨a, ha⟩ := lift_sub_eq_const
    (S := univ) isPreconnected_univ
    (F.continuous.comp (by fun_prop)).continuousOn F.continuous.continuousOn
    (fun x _ => hfirst x)
  obtain ⟨b, hb⟩ := lift_sub_eq_const
    (S := univ) isPreconnected_univ
    (F.continuous.comp (by fun_prop)).continuousOn F.continuous.continuousOn
    (fun x _ => hsecond x)
  let R : C(ℝ × ℝ, ℝ) :=
    ⟨fun x => F x - (a : ℝ) * x.1 - (b : ℝ) * x.2, by fun_prop⟩
  have h₁ : ∀ y, Periodic (fun x => R (x, y)) (2 * Real.pi) := by
    intro y x
    have hx := ha (x, y) (mem_univ _)
    change F (x + 2 * Real.pi, y) - a * (x + 2 * Real.pi) - b * y =
      F (x, y) - a * x - b * y
    dsimp at hx
    nlinarith
  have h₂ : ∀ x, Periodic (fun y => R (x, y)) (2 * Real.pi) := by
    intro x y
    have hx := hb (x, y) (mem_univ _)
    change F (x, y + 2 * Real.pi) - a * x - b * (y + 2 * Real.pi) =
      F (x, y) - a * x - b * y
    dsimp at hx
    nlinarith
  obtain ⟨g, hg⟩ := periodic_descends R h₁ h₂
  refine ⟨a, b, g, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := torusExp_surjective z
  rw [hg, character_exp, ← Circle.exp_add, ← hF]
  congr 1
  dsimp [R]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.homotopic_of_log, obligation o023, Submission/Obl/hs_torus_prime_periodic/Characters.lean:126-135, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
/-- Multiplication by a continuous exponential does not change a homotopy class. -/
theorem homotopic_of_log {X : Type*} [TopologicalSpace X] (f h : C(X, Circle))
    (g : C(X, ℝ)) (hg : ∀ z, f z = h z * Circle.exp (g z)) :
    ContinuousMap.Homotopic h f := by
  refine ⟨{ toFun := fun tx => h tx.2 * Circle.exp ((tx.1 : ℝ) * g tx.2)
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x; simp
  · intro x; simpa using (hg x).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.exists_character_homotopic, obligation o023, Submission/Obl/hs_torus_prime_periodic/Characters.lean:137-141, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
/-- Every circle-valued map on the two-torus is freely homotopic to a character. -/
theorem exists_character_homotopic (f : C(Circle × Circle, Circle)) :
    ∃ a b : ℤ, ContinuousMap.Homotopic (character a b) f := by
  obtain ⟨a, b, g, hg⟩ := exists_character_log f
  exact ⟨a, b, homotopic_of_log f (character a b) g hg⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.exists_linear_homotopic, obligation o023, Submission/Obl/hs_torus_prime_periodic/Linear.lean:44-50, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic
/-- Every continuous torus self-map is freely homotopic to a linear map. -/
theorem exists_linear_homotopic (f : C(Circle × Circle, Circle × Circle)) :
    ∃ L : C(Circle × Circle, Circle × Circle), IsLinear L ∧
      ContinuousMap.Homotopic L f := by
  obtain ⟨a, b, h₁⟩ := exists_character_homotopic (ContinuousMap.fst.comp f)
  obtain ⟨c, d, h₂⟩ := exists_character_homotopic (ContinuousMap.snd.comp f)
  exact ⟨linearMap a b c d, ⟨a, b, c, d, rfl⟩, h₁.prodMk h₂⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.zpow_log_eq_zero, obligation o023, Submission/Obl/hs_torus_prime_periodic/Rigidity.lean:32-49, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
/-- A power map of the circle has a continuous logarithm only when its exponent is zero. -/
theorem zpow_log_eq_zero (a : ℤ) (g : C(Circle, ℝ))
    (hg : ∀ z, Circle.exp (g z) = z ^ a) : a = 0 := by
  obtain ⟨n, hn⟩ := lift_sub_eq_const
    (S := univ) isPreconnected_univ
    (g.continuous.comp Circle.exp.continuous).continuousOn
    (by fun_prop : Continuous (fun t : ℝ => (a : ℝ) * t)).continuousOn
    (fun t _ => by simp [hg])
  have h0 := hn 0 (mem_univ _)
  have hp := hn (2 * Real.pi) (mem_univ _)
  change g (Circle.exp 0) - (a : ℝ) * 0 = n * (2 * Real.pi) at h0
  change g (Circle.exp (2 * Real.pi)) - (a : ℝ) * (2 * Real.pi) =
    n * (2 * Real.pi) at hp
  simp only [Circle.exp_zero, mul_zero, sub_zero] at h0
  simp only [Circle.exp_two_pi] at hp
  have hm : (a : ℝ) * (2 * Real.pi) = 0 := by linarith
  have ha : (a : ℝ) = 0 := (mul_eq_zero.mp hm).resolve_right (by positivity)
  exact_mod_cast ha

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.character_log_eq_zero, obligation o023, Submission/Obl/hs_torus_prime_periodic/Rigidity.lean:51-62, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
/-- A torus character with a continuous logarithm is trivial. -/
theorem character_log_eq_zero (a b : ℤ) (g : C(Circle × Circle, ℝ))
    (hg : ∀ z, Circle.exp (g z) = character a b z) : a = 0 ∧ b = 0 := by
  constructor
  · apply zpow_log_eq_zero a
      ⟨fun z => g (z, 1), g.continuous.comp (continuous_id.prodMk continuous_const)⟩
    intro z
    simpa using hg (z, 1)
  · apply zpow_log_eq_zero b
      ⟨fun z => g (1, z), g.continuous.comp (continuous_const.prodMk continuous_id)⟩
    intro z
    simpa using hg (1, z)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.exists_log_of_nullhomotopic, obligation o023, Submission/Obl/hs_torus_prime_periodic/Rigidity.lean:18-30, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
/-- A null-homotopic circle-valued map has a continuous logarithm. -/
theorem exists_log_of_nullhomotopic {X : Type*} [TopologicalSpace X]
    (f : C(X, Circle)) (hf : ContinuousMap.Homotopic (.const X 1) f) :
    ∃ g : C(X, ℝ), ∀ x, Circle.exp (g x) = f x := by
  obtain ⟨H⟩ := hf
  have hzero : ∀ x, H.toContinuousMap (0, x) = Circle.exp ((ContinuousMap.const X 0) x) := by
    intro x
    simp
  let G := Circle.isCoveringMap_exp.liftHomotopy H.toContinuousMap (.const X 0) hzero
  refine ⟨⟨fun x => G (1, x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => ?_⟩
  exact (congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts
    H.toContinuousMap (.const X 0) hzero) (1, x)).trans (H.apply_one x)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.character_homotopic_injective, obligation o023, Submission/Obl/hs_torus_prime_periodic/Rigidity.lean:64-80, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic | open Set Function
/-- Freely homotopic torus characters have the same integer exponents. -/
theorem character_homotopic_injective {a b c d : ℤ}
    (h : ContinuousMap.Homotopic (character a b) (character c d)) : a = c ∧ b = d := by
  obtain ⟨H⟩ := h
  have hquot : ContinuousMap.Homotopic (.const (Circle × Circle) 1)
      (character (c - a) (d - b)) := by
    refine ⟨{ toFun := fun tx => H tx / character a b tx.2
              continuous_toFun := by fun_prop
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro x
      simp
    · intro x
      simp [zpow_sub, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  obtain ⟨g, hg⟩ := exists_log_of_nullhomotopic _ hquot
  obtain ⟨ha, hb⟩ := character_log_eq_zero _ _ g hg
  exact ⟨(sub_eq_zero.mp ha).symm, (sub_eq_zero.mp hb).symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_torus_prime_periodic.linearMap_comp, obligation o023, Submission/Obl/hs_torus_prime_periodic/Linear.lean:25-32, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_torus_prime_periodic
theorem linearMap_comp (a b c d e j k l : ℤ) :
    (linearMap a b c d).comp (linearMap e j k l) =
      linearMap (e * a + k * b) (j * a + l * b)
        (e * c + k * d) (j * c + l * d) := by
  apply ContinuousMap.ext
  intro z
  apply Prod.ext <;>
    simp [linearMap, mul_zpow, zpow_add, ← zpow_mul, mul_comm, mul_left_comm, mul_assoc]

/-- Forget the meridian while retaining the longitude. -/
def baseOnly : C(Circle × Circle, Circle × Circle) :=
  ContinuousMap.fst.prodMk (.const _ 1)

/-- If the longitude of a torus map factors through its longitude up to homotopy,
the meridional coefficient in its first row vanishes. -/
theorem first_row_zero {f : C(Circle × Circle, Circle × Circle)}
    {a b c d : ℤ} (hf : (linearMap a b c d).Homotopic f)
    (h : (ContinuousMap.fst.comp f).Homotopic ((ContinuousMap.fst.comp f).comp baseOnly)) :
    b = 0 := by
  have h₁ : (character a b).Homotopic (ContinuousMap.fst.comp f) :=
    (ContinuousMap.Homotopic.refl ContinuousMap.fst).comp hf
  have h₂ := (h₁.trans h).trans (h₁.symm.comp (.refl baseOnly))
  have heq : (character a b).comp baseOnly = character a 0 := by
    ext1 z
    simp [baseOnly]
  rw [heq] at h₂
  exact (character_homotopic_injective h₂).2

/-- The two triangular rows of an extendable torus homeomorphism. -/
theorem triangular_homotopic (f : (Circle × Circle) ≃ₜ (Circle × Circle))
    (h : (ContinuousMap.fst.comp (f : C(Circle × Circle, Circle × Circle))).Homotopic
      ((ContinuousMap.fst.comp (f : C(Circle × Circle, Circle × Circle))).comp baseOnly)) :
    ∃ (e d : ℤˣ) (k : ℤ), (linearMap e 0 k d).Homotopic (f : C(Circle × Circle, Circle × Circle)) := by
  obtain ⟨_, ⟨a,b,c,d,rfl⟩, hf⟩ := exists_linear_homotopic (f : C(Circle × Circle, Circle × Circle))
  obtain rfl := first_row_zero hf h
  obtain ⟨_, ⟨e,j,k,l,rfl⟩, hi⟩ := exists_linear_homotopic (f.symm : C(Circle × Circle, Circle × Circle))
  have hcomp := hf.comp hi
  have hcancel : (f : C(Circle × Circle, Circle × Circle)).comp (f.symm : C(Circle × Circle, Circle × Circle)) = ContinuousMap.id _ :=
    ContinuousMap.ext f.apply_symm_apply
  rw [hcancel, linearMap_comp] at hcomp
  have h₁ := (ContinuousMap.Homotopic.refl ContinuousMap.fst).comp hcomp
  have h₂ := (ContinuousMap.Homotopic.refl ContinuousMap.snd).comp hcomp
  have he₁ : (ContinuousMap.fst : C(Circle × Circle, Circle)).comp (.id _) = character 1 0 := by
    ext1 z
    simp
  have he₂ : (ContinuousMap.snd : C(Circle × Circle, Circle)).comp (.id _) = character 0 1 := by
    ext1 z
    simp
  rw [he₁] at h₁
  rw [he₂] at h₂
  obtain ⟨ha, hj⟩ := character_homotopic_injective h₁
  obtain ⟨_, hd⟩ := character_homotopic_injective h₂
  simp only [mul_zero, add_zero] at ha hj
  have hane : a ≠ 0 := by intro hh; simp [hh] at ha
  have hj0 := (mul_eq_zero.mp hj).resolve_right hane
  rw [hj0, zero_mul, zero_add] at hd
  exact ⟨Units.mkOfMulEqOne a e (mul_comm e a ▸ ha),
    Units.mkOfMulEqOne d l (mul_comm l d ▸ hd), c, hf⟩

end Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
