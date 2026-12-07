import Submission.Obl.hs304_sphere_telescope_lower_connectivity.Connectivity

/-!
# Finite-stage maps of the concrete telescope
-/

namespace Submission.Obl.hs304_sphere_telescope_lower_connectivity

open scoped unitInterval Topology

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- Descend a continuous map through the endpoint identifications. -/
def telescopeLift (f : ℕ → C(X, X)) {Y : Type v} [TopologicalSpace Y]
    (g : C(ℕ × (I × X), Y))
    (hg : ∀ (k : ℕ) (x : X), g (k, 1, x) = g (k + 1, 0, f k x)) : C(Telescope f, Y) := by
  let hrel : ∀ p q, telescopeRel f p q → g p = g q := by
    rintro p q ⟨k, x, rfl, rfl⟩
    exact hg k x
  exact ⟨Quot.lift g hrel, continuous_quot_lift hrel g.continuous⟩

@[simp]
theorem telescopeLift_mk (f : ℕ → C(X, X)) {Y : Type v} [TopologicalSpace Y]
    (g : C(ℕ × (I × X), Y)) (hg) (p : ℕ × (I × X)) :
    telescopeLift f g hg (Quot.mk _ p) = g p := rfl

/-- Cylinder number plus the interval coordinate descends to a continuous height. -/
def telescopeHeight (f : ℕ → C(X, X)) : C(Telescope f, ℝ) :=
  telescopeLift f ⟨fun p => (p.1 : ℝ) + (p.2.1 : ℝ), by fun_prop⟩ (by
    intro k x
    simp)

@[simp]
theorem telescopeHeight_mk (f : ℕ → C(X, X)) (k : ℕ) (s : I) (x : X) :
    telescopeHeight f (Quot.mk _ (k, s, x)) = (k : ℝ) + (s : ℝ) := rfl

/-- Compact sources have uniformly bounded telescope height. -/
theorem compact_height_bound (f : ℕ → C(X, X)) {K : Type v}
    [TopologicalSpace K] [CompactSpace K] (g : C(K, Telescope f)) :
    ∃ a : ℕ, ∀ x, telescopeHeight f (g x) < (a : ℝ) := by
  obtain ⟨M, hM⟩ := (isCompact_range ((telescopeHeight f).continuous.comp g.continuous)).bddAbove
  obtain ⟨a, ha⟩ := exists_nat_gt M
  exact ⟨a, fun x => lt_of_le_of_lt (hM (Set.mem_range_self x)) ha⟩

/-- The composite of the bonding maps from stage `i` to stage `a`. -/
def forwardComposite (f : ℕ → C(X, X)) (i : ℕ) : ℕ → C(X, X)
  | 0 => ContinuousMap.id X
  | a + 1 => if i ≤ a then (f a).comp (forwardComposite f i a) else ContinuousMap.id X

theorem forwardComposite_self (f : ℕ → C(X, X)) (a : ℕ) :
    forwardComposite f a a = ContinuousMap.id X := by
  cases a with
  | zero => rfl
  | succ a => simp [forwardComposite]

theorem forwardComposite_step (f : ℕ → C(X, X)) {i a : ℕ} (hia : i ≤ a) :
    forwardComposite f i (a + 1) = (f a).comp (forwardComposite f i a) := by
  simp [forwardComposite, hia]

theorem forwardComposite_glue (f : ℕ → C(X, X)) {i a : ℕ} (hia : i < a) :
    forwardComposite f i a = (forwardComposite f (i + 1) a).comp (f i) := by
  induction a generalizing i with
  | zero => omega
  | succ a ih =>
    by_cases hi : i = a
    · subst i
      simp [forwardComposite_step f le_rfl, forwardComposite_self]
    · have hia' : i < a := by omega
      rw [forwardComposite_step f (by omega), forwardComposite_step f (by omega),
        ih hia', ContinuousMap.comp_assoc]

/-- Collapse all cylinders strictly before `a` to the start of the `a`th cylinder. -/
def telescopeCollapseAux (f : ℕ → C(X, X)) (a : ℕ) :
    C(ℕ × (I × X), Telescope f) where
  toFun p := if p.1 < a then
    cylinderInclusion f a (0, forwardComposite f p.1 a p.2.2)
    else cylinderInclusion f p.1 p.2
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    dsimp
    split_ifs
    · fun_prop
    · exact (cylinderInclusion f i).continuous

theorem telescopeCollapseAux_glue (f : ℕ → C(X, X)) (a i : ℕ) (x : X) :
    telescopeCollapseAux f a (i, 1, x) = telescopeCollapseAux f a (i + 1, 0, f i x) := by
  by_cases hi₁ : i + 1 < a
  · have hi : i < a := by omega
    simp only [telescopeCollapseAux, ContinuousMap.coe_mk, ite_eq_left hi, ite_eq_left hi₁,
      forwardComposite_glue f hi, ContinuousMap.comp_apply]
  · by_cases hi : i < a
    · have ha : a = i + 1 := by omega
      subst a
      simp [telescopeCollapseAux, forwardComposite_step f le_rfl, forwardComposite_self]
    · simp only [telescopeCollapseAux, ContinuousMap.coe_mk, ite_eq_right hi, ite_eq_right hi₁]
      exact cylinderInclusion_glue f i x

def telescopeCollapse (f : ℕ → C(X, X)) (a : ℕ) : C(Telescope f, Telescope f) :=
  telescopeLift f (telescopeCollapseAux f a) (telescopeCollapseAux_glue f a)

@[simp]
theorem telescopeCollapse_mk (f : ℕ → C(X, X)) (a i : ℕ) (s : I) (x : X) :
    telescopeCollapse f a (Quot.mk _ (i, s, x)) =
      if i < a then cylinderInclusion f a (0, forwardComposite f i a x)
      else cylinderInclusion f i (s, x) := rfl

theorem telescopeCollapse_zero (f : ℕ → C(X, X)) :
    telescopeCollapse f 0 = ContinuousMap.id (Telescope f) := by
  ext t
  induction t using Quot.inductionOn with
  | h p =>
    rcases p with ⟨i, s, x⟩
    simp [cylinderInclusion]

/-- One homotopy step pushes cylinder `a` to its top endpoint, carrying all
previously collapsed cylinders along with it. -/
def collapseCylinderFormula (f : ℕ → C(X, X)) (a : ℕ)
    (p : ℕ × (I × X)) (s : I) : Telescope f :=
  if p.1 < a then cylinderInclusion f a (s, forwardComposite f p.1 a p.2.2)
  else if p.1 = a then cylinderInclusion f a (Set.Icc.convexComb p.2.1 1 s, p.2.2)
  else cylinderInclusion f p.1 p.2

def collapseCylinderUncurried (f : ℕ → C(X, X)) (a : ℕ) :
    C((ℕ × (I × X)) × I, Telescope f) where
  toFun p := collapseCylinderFormula f a p.1 p.2
  continuous_toFun := by
    have hc : Continuous (fun p : ℕ × ((I × X) × I) =>
        collapseCylinderFormula f a (p.1, p.2.1) p.2.2) := by
      apply continuous_prod_of_discrete_left.mpr
      intro i
      dsimp [collapseCylinderFormula]
      split_ifs <;> fun_prop
    exact hc.comp (by fun_prop :
      Continuous (fun p : (ℕ × (I × X)) × I => (p.1.1, (p.1.2, p.2))))

def collapseCylinderRaw (f : ℕ → C(X, X)) (a : ℕ) :
    C(ℕ × (I × X), C(I, Telescope f)) :=
  (collapseCylinderUncurried f a).curry

theorem collapseCylinderRaw_glue (f : ℕ → C(X, X)) (a i : ℕ) (x : X) :
    collapseCylinderRaw f a (i, 1, x) = collapseCylinderRaw f a (i + 1, 0, f i x) := by
  ext s
  change collapseCylinderFormula f a (i, 1, x) s =
    collapseCylinderFormula f a (i + 1, 0, f i x) s
  by_cases hi₁ : i + 1 < a
  · have hi : i < a := by omega
    simp only [collapseCylinderFormula, ite_eq_left hi, ite_eq_left hi₁,
      forwardComposite_glue f hi, ContinuousMap.comp_apply]
  · by_cases hi : i < a
    · have ha : a = i + 1 := by omega
      subst a
      simp [collapseCylinderFormula, forwardComposite_step f le_rfl, forwardComposite_self]
    · by_cases hieq : i = a
      · subst i
        simpa [collapseCylinderFormula] using cylinderInclusion_glue f a x
      · simpa [collapseCylinderFormula, hi, hi₁, hieq, show i + 1 ≠ a by omega] using
          cylinderInclusion_glue f i x

theorem collapseCylinderFormula_zero (f : ℕ → C(X, X)) (a : ℕ) (p : ℕ × (I × X)) :
    collapseCylinderFormula f a p 0 = telescopeCollapseAux f a p := by
  rcases p with ⟨i, t, x⟩
  by_cases hi : i < a
  · simp [collapseCylinderFormula, telescopeCollapseAux, hi]
  · by_cases hieq : i = a
    · subst i
      simp [collapseCylinderFormula, telescopeCollapseAux]
    · simp [collapseCylinderFormula, telescopeCollapseAux, hi, hieq]

theorem collapseCylinderFormula_one (f : ℕ → C(X, X)) (a : ℕ) (p : ℕ × (I × X)) :
    collapseCylinderFormula f a p 1 = telescopeCollapseAux f (a + 1) p := by
  rcases p with ⟨i, t, x⟩
  by_cases hi : i < a
  · simp only [collapseCylinderFormula, telescopeCollapseAux, ContinuousMap.coe_mk,
      ite_eq_left hi, ite_eq_left (show i < a + 1 by omega),
      forwardComposite_step f (show i ≤ a by omega), ContinuousMap.comp_apply]
    exact cylinderInclusion_glue f a _
  · by_cases hieq : i = a
    · subst i
      simpa [collapseCylinderFormula, telescopeCollapseAux,
        forwardComposite_step f le_rfl, forwardComposite_self] using cylinderInclusion_glue f a x
    · simp [collapseCylinderFormula, telescopeCollapseAux, hi, hieq,
        show ¬i ≤ a by omega]

def collapseCylinderCurried (f : ℕ → C(X, X)) (a : ℕ) :
    C(Telescope f, C(I, Telescope f)) :=
  telescopeLift f (collapseCylinderRaw f a) (collapseCylinderRaw_glue f a)

def collapseCylinderHomotopy (f : ℕ → C(X, X)) (a : ℕ) :
    (telescopeCollapse f a).Homotopy (telescopeCollapse f (a + 1)) where
  toContinuousMap := (collapseCylinderCurried f a).uncurry.comp ContinuousMap.prodSwap
  map_zero_left t := by
    induction t using Quot.inductionOn with
    | h p => exact collapseCylinderFormula_zero f a p
  map_one_left t := by
    induction t using Quot.inductionOn with
    | h p => exact collapseCylinderFormula_one f a p

theorem telescopeCollapse_homotopic (f : ℕ → C(X, X)) (a : ℕ) :
    (ContinuousMap.id (Telescope f)).Homotopic (telescopeCollapse f a) := by
  induction a with
  | zero => simpa only [telescopeCollapse_zero] using
      (ContinuousMap.Homotopic.refl (ContinuousMap.id (Telescope f)))
  | succ a ih => exact ih.trans ⟨collapseCylinderHomotopy f a⟩

end Submission.Obl.hs304_sphere_telescope_lower_connectivity
