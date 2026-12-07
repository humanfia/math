-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Schauder/Holder/Space.lean, DifferentialGeometry/Analysis/Schauder/Holder/NormedSpace.lean, DifferentialGeometry/Analysis/Schauder/Holder/Bilinear.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Schauder.Holder.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Submission.DG.Analysis.Schauder.Holder.Localization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Schauder/Holder/Space.lean ======
section


noncomputable section


open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis.Schauder

section GaugeAlgebra

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
  [NormedSpace Real F]

omit [MetricSpace X] in
theorem eSupNormOn_smul (s : Set X) (f : X → F) (c : Real) :
    eSupNormOn s (c • f) = (‖c‖₊ : ENNReal) * eSupNormOn s f := by
  unfold eSupNormOn
  simp_rw [Pi.smul_apply, norm_smul, ENNReal.ofReal_mul (norm_nonneg c),
    ofReal_norm, enorm_eq_nnnorm]
  rw [ENNReal.mul_iSup]

theorem eHolderSeminormOn_smul
    (alpha : NNReal) (s : Set X) (f : X → F) (c : Real) :
    eHolderSeminormOn alpha s (c • f) =
      (‖c‖₊ : ENNReal) * eHolderSeminormOn alpha s f := by
  unfold eHolderSeminormOn
  change eHolderNorm alpha (c • s.domRestrict f) = _
  exact eHolderNorm_smul c

end GaugeAlgebra

section BoundedHolder

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]

def eHolderGauge (alpha : NNReal) (f : X → F) : ENNReal :=
  eSupNormOn Set.univ f + eHolderNorm alpha f

theorem eHolderGauge_add_le (alpha : NNReal) (f g : X → F) :
    eHolderGauge alpha (f + g) ≤
      eHolderGauge alpha f + eHolderGauge alpha g := by
  unfold eHolderGauge
  exact (add_le_add (eSupNormOn_add_le Set.univ f g)
    eHolderNorm_add_le).trans_eq (by
      simp only [add_assoc, add_left_comm])

theorem eHolderGauge_smul [NormedSpace Real F]
    (alpha : NNReal) (f : X → F) (c : Real) :
    eHolderGauge alpha (c • f) =
      (‖c‖₊ : ENNReal) * eHolderGauge alpha f := by
  unfold eHolderGauge
  rw [eSupNormOn_smul, eHolderNorm_smul, mul_add]

@[simp]
theorem eHolderGauge_zero (alpha : NNReal) :
    eHolderGauge alpha (0 : X → F) = 0 := by
  simp [eHolderGauge, eSupNormOn]

def IsBoundedHolder (alpha : NNReal) (f : X → F) : Prop :=
  eHolderGauge alpha f ≠ ⊤

namespace IsBoundedHolder

theorem memHolder {alpha : NNReal} {f : X → F}
    (hf : IsBoundedHolder alpha f) :
    MemHolder alpha f := by
  rw [← eHolderNorm_lt_top]
  exact lt_of_le_of_lt (le_add_left le_rfl)
    (lt_top_iff_ne_top.mpr hf)

theorem zero (alpha : NNReal) :
    IsBoundedHolder alpha (0 : X → F) := by
  simp [IsBoundedHolder]

theorem add {alpha : NNReal} {f g : X → F}
    (hf : IsBoundedHolder alpha f) (hg : IsBoundedHolder alpha g) :
    IsBoundedHolder alpha (f + g) := by
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩)
    (eHolderGauge_add_le alpha f g)

variable [NormedSpace Real F]

theorem smul {alpha : NNReal} {f : X → F}
    (hf : IsBoundedHolder alpha f) (c : Real) :
    IsBoundedHolder alpha (c • f) := by
  rw [IsBoundedHolder, eHolderGauge_smul]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hf

theorem neg {alpha : NNReal} {f : X → F}
    (hf : IsBoundedHolder alpha f) :
    IsBoundedHolder alpha (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

theorem sub {alpha : NNReal} {f g : X → F}
    (hf : IsBoundedHolder alpha f) (hg : IsBoundedHolder alpha g) :
    IsBoundedHolder alpha (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end IsBoundedHolder

variable [NormedSpace Real F]

def boundedHolderSubmodule (alpha : NNReal) : Submodule Real (X → F) where
  carrier := {f | IsBoundedHolder alpha f}
  zero_mem' := IsBoundedHolder.zero alpha
  add_mem' := IsBoundedHolder.add
  smul_mem' := fun c _ hf ↦ hf.smul c

@[simp]
theorem mem_boundedHolderSubmodule {alpha : NNReal} {f : X → F} :
    f ∈ boundedHolderSubmodule alpha ↔ IsBoundedHolder alpha f :=
  Iff.rfl

end BoundedHolder

section Elliptic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

theorem eContDiffHolderGaugeOn_smul
    (k : Nat) (alpha : NNReal) (s : Set V) (f : V → F) (c : Real)
    (hf : ∀ x ∈ s, ContDiffAt Real k f x) :
    eContDiffHolderGaugeOn k alpha s (c • f) =
      (‖c‖₊ : ENNReal) * eContDiffHolderGaugeOn k alpha s f := by
  have hjet : ∀ j ≤ k, Set.EqOn
      (iteratedFDeriv Real j (c • f))
      (c • iteratedFDeriv Real j f) s := by
    intro j hj x hx
    exact iteratedFDeriv_const_smul_apply
      ((hf x hx).of_le (by exact_mod_cast hj))
  unfold eContDiffHolderGaugeOn
  calc
    (∑ j ∈ Finset.range (k + 1),
        eSupNormOn s (iteratedFDeriv Real j (c • f))) +
        eHolderSeminormOn alpha s (iteratedFDeriv Real k (c • f)) =
      (∑ j ∈ Finset.range (k + 1),
        eSupNormOn s (c • iteratedFDeriv Real j f)) +
        eHolderSeminormOn alpha s (c • iteratedFDeriv Real k f) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        exact eSupNormOn_congr
          (hjet j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      · exact eHolderSeminormOn_congr (hjet k le_rfl) alpha
    _ = (‖c‖₊ : ENNReal) *
        ((∑ j ∈ Finset.range (k + 1),
          eSupNormOn s (iteratedFDeriv Real j f)) +
          eHolderSeminormOn alpha s (iteratedFDeriv Real k f)) := by
      simp_rw [eSupNormOn_smul, eHolderSeminormOn_smul]
      rw [← Finset.mul_sum, ← mul_add]

@[simp]
theorem eContDiffHolderGaugeOn_zero
    (k : Nat) (alpha : NNReal) (s : Set V) :
    eContDiffHolderGaugeOn k alpha s (0 : V → F) = 0 := by
  have h := eContDiffHolderGaugeOn_smul k alpha s (0 : V → F) 0
    (fun _ _ ↦ contDiffAt_const)
  simpa using h

namespace IsContDiffHolderOn

theorem zero (k : Nat) (alpha : NNReal) (s : Set V) :
    IsContDiffHolderOn k alpha s (0 : V → F) := by
  constructor
  · intro x _
    exact contDiffAt_const
  · have hjet :
        s.domRestrict (iteratedFDeriv Real k (0 : V → F)) = 0 := by
      funext x
      rw [iteratedFDeriv_zero]
      rfl
    rw [hjet]
    exact memHolder_zero

theorem add {k : Nat} {alpha : NNReal} {s : Set V} {f g : V → F}
    (hf : IsContDiffHolderOn k alpha s f)
    (hg : IsContDiffHolderOn k alpha s g) :
    IsContDiffHolderOn k alpha s (f + g) := by
  constructor
  · intro x hx
    exact (hf.1 x hx).add (hg.1 x hx)
  · have hjet :
        s.domRestrict (iteratedFDeriv Real k (f + g)) =
          s.domRestrict (iteratedFDeriv Real k f) +
            s.domRestrict (iteratedFDeriv Real k g) := by
      funext x
      exact iteratedFDeriv_add_apply (hf.1 x x.2) (hg.1 x x.2)
    rw [hjet]
    exact hf.2.add hg.2

theorem smul {k : Nat} {alpha : NNReal} {s : Set V} {f : V → F}
    (hf : IsContDiffHolderOn k alpha s f) (c : Real) :
    IsContDiffHolderOn k alpha s (c • f) := by
  constructor
  · intro x hx
    change ContDiffAt Real k (fun y => c • f y) x
    exact (hf.1 x hx).const_smul c
  · have hjet :
        s.domRestrict (iteratedFDeriv Real k (c • f)) =
          c • s.domRestrict (iteratedFDeriv Real k f) := by
      funext x
      exact iteratedFDeriv_const_smul_apply (hf.1 x x.2)
    rw [hjet]
    exact hf.2.smul

theorem neg {k : Nat} {alpha : NNReal} {s : Set V} {f : V → F}
    (hf : IsContDiffHolderOn k alpha s f) :
    IsContDiffHolderOn k alpha s (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

theorem sub {k : Nat} {alpha : NNReal} {s : Set V} {f g : V → F}
    (hf : IsContDiffHolderOn k alpha s f)
    (hg : IsContDiffHolderOn k alpha s g) :
    IsContDiffHolderOn k alpha s (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end IsContDiffHolderOn

def contDiffHolderOnSubmodule (k : Nat) (alpha : NNReal) (s : Set V) :
    Submodule Real (V → F) where
  carrier := {f | IsContDiffHolderOn k alpha s f}
  zero_mem' := IsContDiffHolderOn.zero k alpha s
  add_mem' := IsContDiffHolderOn.add
  smul_mem' := fun c _ hf ↦ hf.smul c

@[simp]
theorem mem_contDiffHolderOnSubmodule {k : Nat} {alpha : NNReal}
    {s : Set V} {f : V → F} :
    f ∈ contDiffHolderOnSubmodule k alpha s ↔
      IsContDiffHolderOn k alpha s f :=
  Iff.rfl

def IsBoundedContDiffHolderOn (k : Nat) (alpha : NNReal)
    (s : Set V) (f : V → F) : Prop :=
  IsContDiffHolderOn k alpha s f ∧
    eContDiffHolderGaugeOn k alpha s f ≠ ⊤

namespace IsBoundedContDiffHolderOn

theorem zero (k : Nat) (alpha : NNReal) (s : Set V) :
    IsBoundedContDiffHolderOn k alpha s (0 : V → F) := by
  exact ⟨IsContDiffHolderOn.zero k alpha s, by simp⟩

theorem add {k : Nat} {alpha : NNReal} {s : Set V} {f g : V → F}
    (hf : IsBoundedContDiffHolderOn k alpha s f)
    (hg : IsBoundedContDiffHolderOn k alpha s g) :
    IsBoundedContDiffHolderOn k alpha s (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.2, hg.2⟩)
    (eContDiffHolderGaugeOn_add_le k alpha s f g hf.1.1 hg.1.1)

theorem smul {k : Nat} {alpha : NNReal} {s : Set V} {f : V → F}
    (hf : IsBoundedContDiffHolderOn k alpha s f) (c : Real) :
    IsBoundedContDiffHolderOn k alpha s (c • f) := by
  refine ⟨hf.1.smul c, ?_⟩
  rw [eContDiffHolderGaugeOn_smul k alpha s f c hf.1.1]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hf.2

theorem neg {k : Nat} {alpha : NNReal} {s : Set V} {f : V → F}
    (hf : IsBoundedContDiffHolderOn k alpha s f) :
    IsBoundedContDiffHolderOn k alpha s (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

theorem sub {k : Nat} {alpha : NNReal} {s : Set V} {f g : V → F}
    (hf : IsBoundedContDiffHolderOn k alpha s f)
    (hg : IsBoundedContDiffHolderOn k alpha s g) :
    IsBoundedContDiffHolderOn k alpha s (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end IsBoundedContDiffHolderOn

def boundedContDiffHolderOnSubmodule
    (k : Nat) (alpha : NNReal) (s : Set V) : Submodule Real (V → F) where
  carrier := {f | IsBoundedContDiffHolderOn k alpha s f}
  zero_mem' := IsBoundedContDiffHolderOn.zero k alpha s
  add_mem' := IsBoundedContDiffHolderOn.add
  smul_mem' := fun c _ hf ↦ hf.smul c

@[simp]
theorem mem_boundedContDiffHolderOnSubmodule
    {k : Nat} {alpha : NNReal} {s : Set V} {f : V → F} :
    f ∈ boundedContDiffHolderOnSubmodule k alpha s ↔
      IsBoundedContDiffHolderOn k alpha s f :=
  Iff.rfl

end Elliptic

section Parabolic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

theorem parabolicSpatialJet_const_smul
    (j : Nat) (u : Real → V → F) (p : ParabolicPoint V) (c : Real)
    (hu : ContDiffAt Real j (u p.time) p.space) :
    parabolicSpatialJet j (c • u) p = c • parabolicSpatialJet j u p := by
  unfold parabolicSpatialJet
  exact iteratedFDeriv_const_smul_apply hu

omit [NormedAddCommGroup V] [NormedSpace Real V] in
theorem parabolicTimeDerivative_const_smul
    (u : Real → V → F) (p : ParabolicPoint V) (c : Real)
    (hu : DifferentiableAt Real (fun t ↦ u t p.space) p.time) :
    parabolicTimeDerivative (c • u) p =
      c • parabolicTimeDerivative u p := by
  unfold parabolicTimeDerivative
  change (fderiv Real (c • fun t ↦ u t p.space) p.time) 1 = _
  rw [fderiv_const_smul hu c]
  exact smul_apply _ _ _

theorem eParabolicC2HolderGaugeOn_smul
    (alpha : NNReal) (Q : Set (ParabolicPoint V))
    (u : Real → V → F) (c : Real) (hu : IsParabolicC2On Q u) :
    eParabolicC2HolderGaugeOn alpha Q (c • u) =
      (‖c‖₊ : ENNReal) * eParabolicC2HolderGaugeOn alpha Q u := by
  have hspatial : ∀ j ≤ 2, Set.EqOn
      (parabolicSpatialJet j (c • u))
      (c • parabolicSpatialJet j u) Q := by
    intro j hj p hp
    exact parabolicSpatialJet_const_smul j u p c
      ((hu.1 p hp).of_le (by exact_mod_cast hj))
  have htime : Set.EqOn
      (parabolicTimeDerivative (c • u))
      (c • parabolicTimeDerivative u) Q := by
    intro p hp
    exact parabolicTimeDerivative_const_smul u p c (hu.2 p hp)
  have hsum :
      (∑ j ∈ Finset.range 3,
        eSupNormOn Q (parabolicSpatialJet j (c • u))) =
      ∑ j ∈ Finset.range 3,
        eSupNormOn Q (c • parabolicSpatialJet j u) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact eSupNormOn_congr
      (hspatial j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hsupTime :
      eSupNormOn Q (parabolicTimeDerivative (c • u)) =
        eSupNormOn Q (c • parabolicTimeDerivative u) :=
    eSupNormOn_congr htime
  have hholderSpatial :
      eHolderSeminormOn alpha Q (parabolicSpatialJet 2 (c • u)) =
        eHolderSeminormOn alpha Q (c • parabolicSpatialJet 2 u) :=
    eHolderSeminormOn_congr (hspatial 2 le_rfl) alpha
  have hholderTime :
      eHolderSeminormOn alpha Q (parabolicTimeDerivative (c • u)) =
        eHolderSeminormOn alpha Q (c • parabolicTimeDerivative u) :=
    eHolderSeminormOn_congr htime alpha
  unfold eParabolicC2HolderGaugeOn
  calc
    (∑ j ∈ Finset.range 3,
        eSupNormOn Q (parabolicSpatialJet j (c • u))) +
        eSupNormOn Q (parabolicTimeDerivative (c • u)) +
        eHolderSeminormOn alpha Q (parabolicSpatialJet 2 (c • u)) +
        eHolderSeminormOn alpha Q (parabolicTimeDerivative (c • u)) =
      (∑ j ∈ Finset.range 3,
        eSupNormOn Q (c • parabolicSpatialJet j u)) +
        eSupNormOn Q (c • parabolicTimeDerivative u) +
        eHolderSeminormOn alpha Q (c • parabolicSpatialJet 2 u) +
        eHolderSeminormOn alpha Q (c • parabolicTimeDerivative u) := by
      rw [hsum, hsupTime, hholderSpatial, hholderTime]
    _ = (‖c‖₊ : ENNReal) *
        ((∑ j ∈ Finset.range 3,
          eSupNormOn Q (parabolicSpatialJet j u)) +
          eSupNormOn Q (parabolicTimeDerivative u) +
          eHolderSeminormOn alpha Q (parabolicSpatialJet 2 u) +
          eHolderSeminormOn alpha Q (parabolicTimeDerivative u)) := by
      simp_rw [eSupNormOn_smul, eHolderSeminormOn_smul]
      rw [← Finset.mul_sum]
      ring

@[simp]
theorem eParabolicC2HolderGaugeOn_zero
    (alpha : NNReal) (Q : Set (ParabolicPoint V)) :
    eParabolicC2HolderGaugeOn alpha Q (0 : Real → V → F) = 0 := by
  have hreg : IsParabolicC2On Q (0 : Real → V → F) := by
    constructor
    · intro p _
      exact contDiffAt_const
    · intro p _
      exact differentiableAt_const _
  have h := eParabolicC2HolderGaugeOn_smul alpha Q
    (0 : Real → V → F) 0 hreg
  simpa using h

namespace IsParabolicC2On

theorem zero (Q : Set (ParabolicPoint V)) :
    IsParabolicC2On Q (0 : Real → V → F) := by
  constructor
  · intro p _
    exact contDiffAt_const
  · intro p _
    exact differentiableAt_const _

theorem add {Q : Set (ParabolicPoint V)} {u v : Real → V → F}
    (hu : IsParabolicC2On Q u) (hv : IsParabolicC2On Q v) :
    IsParabolicC2On Q (u + v) := by
  constructor
  · intro p hp
    exact (hu.1 p hp).add (hv.1 p hp)
  · intro p hp
    exact (hu.2 p hp).add (hv.2 p hp)

theorem smul {Q : Set (ParabolicPoint V)} {u : Real → V → F}
    (hu : IsParabolicC2On Q u) (c : Real) :
    IsParabolicC2On Q (c • u) := by
  constructor
  · intro p hp
    change ContDiffAt Real 2 (fun y => c • u p.time y) p.space
    exact (hu.1 p hp).const_smul c
  · intro p hp
    change DifferentiableAt Real (fun t => c • u t p.space) p.time
    exact (hu.2 p hp).const_smul c

theorem neg {Q : Set (ParabolicPoint V)} {u : Real → V → F}
    (hu : IsParabolicC2On Q u) :
    IsParabolicC2On Q (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1)

theorem sub {Q : Set (ParabolicPoint V)} {u v : Real → V → F}
    (hu : IsParabolicC2On Q u) (hv : IsParabolicC2On Q v) :
    IsParabolicC2On Q (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

end IsParabolicC2On

namespace IsParabolicC2HolderOn

theorem zero (alpha : NNReal) (Q : Set (ParabolicPoint V)) :
    IsParabolicC2HolderOn alpha Q (0 : Real → V → F) := by
  refine ⟨IsParabolicC2On.zero Q, ?_, ?_⟩
  · have hjet :
        Q.domRestrict (parabolicSpatialJet 2 (0 : Real → V → F)) = 0 := by
      funext p
      unfold parabolicSpatialJet
      change iteratedFDeriv Real 2 (0 : V → F) p.1.space = 0
      rw [iteratedFDeriv_zero]
      rfl
    rw [hjet]
    exact memHolder_zero
  · have htime :
        Q.domRestrict (parabolicTimeDerivative (0 : Real → V → F)) = 0 := by
      funext p
      unfold parabolicTimeDerivative
      change (fderiv Real (0 : Real → F) p.1.time) 1 = 0
      rw [fderiv_zero]
      rfl
    rw [htime]
    exact memHolder_zero

theorem add {alpha : NNReal} {Q : Set (ParabolicPoint V)}
    {u v : Real → V → F}
    (hu : IsParabolicC2HolderOn alpha Q u)
    (hv : IsParabolicC2HolderOn alpha Q v) :
    IsParabolicC2HolderOn alpha Q (u + v) := by
  refine ⟨hu.1.add hv.1, ?_, ?_⟩
  · have hjet :
        Q.domRestrict (parabolicSpatialJet 2 (u + v)) =
          Q.domRestrict (parabolicSpatialJet 2 u) +
            Q.domRestrict (parabolicSpatialJet 2 v) := by
      funext p
      exact parabolicSpatialJet_add 2 u v p (hu.1.1 p p.2) (hv.1.1 p p.2)
    rw [hjet]
    exact hu.2.1.add hv.2.1
  · have htime :
        Q.domRestrict (parabolicTimeDerivative (u + v)) =
          Q.domRestrict (parabolicTimeDerivative u) +
            Q.domRestrict (parabolicTimeDerivative v) := by
      funext p
      exact parabolicTimeDerivative_add u v p (hu.1.2 p p.2) (hv.1.2 p p.2)
    rw [htime]
    exact hu.2.2.add hv.2.2

theorem smul {alpha : NNReal} {Q : Set (ParabolicPoint V)}
    {u : Real → V → F}
    (hu : IsParabolicC2HolderOn alpha Q u) (c : Real) :
    IsParabolicC2HolderOn alpha Q (c • u) := by
  refine ⟨hu.1.smul c, ?_, ?_⟩
  · have hjet :
        Q.domRestrict (parabolicSpatialJet 2 (c • u)) =
          c • Q.domRestrict (parabolicSpatialJet 2 u) := by
      funext p
      exact parabolicSpatialJet_const_smul 2 u p c (hu.1.1 p p.2)
    rw [hjet]
    exact hu.2.1.smul
  · have htime :
        Q.domRestrict (parabolicTimeDerivative (c • u)) =
          c • Q.domRestrict (parabolicTimeDerivative u) := by
      funext p
      exact parabolicTimeDerivative_const_smul u p c (hu.1.2 p p.2)
    rw [htime]
    exact hu.2.2.smul

theorem neg {alpha : NNReal} {Q : Set (ParabolicPoint V)}
    {u : Real → V → F}
    (hu : IsParabolicC2HolderOn alpha Q u) :
    IsParabolicC2HolderOn alpha Q (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1)

theorem sub {alpha : NNReal} {Q : Set (ParabolicPoint V)}
    {u v : Real → V → F}
    (hu : IsParabolicC2HolderOn alpha Q u)
    (hv : IsParabolicC2HolderOn alpha Q v) :
    IsParabolicC2HolderOn alpha Q (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

end IsParabolicC2HolderOn

def parabolicC2HolderOnSubmodule (alpha : NNReal)
    (Q : Set (ParabolicPoint V)) : Submodule Real (Real → V → F) where
  carrier := {u | IsParabolicC2HolderOn alpha Q u}
  zero_mem' := IsParabolicC2HolderOn.zero alpha Q
  add_mem' := IsParabolicC2HolderOn.add
  smul_mem' := fun c _ hu ↦ hu.smul c

@[simp]
theorem mem_parabolicC2HolderOnSubmodule {alpha : NNReal}
    {Q : Set (ParabolicPoint V)} {u : Real → V → F} :
    u ∈ parabolicC2HolderOnSubmodule alpha Q ↔
      IsParabolicC2HolderOn alpha Q u :=
  Iff.rfl

def IsBoundedParabolicC2HolderOn (alpha : NNReal)
    (Q : Set (ParabolicPoint V)) (u : Real → V → F) : Prop :=
  IsParabolicC2HolderOn alpha Q u ∧
    eParabolicC2HolderGaugeOn alpha Q u ≠ ⊤

namespace IsBoundedParabolicC2HolderOn

theorem of_isParabolicC2On_of_gauge_ne_top
    {alpha : NNReal} {Q : Set (ParabolicPoint V)}
    {u : Real → V → F}
    (hu : IsParabolicC2On Q u)
    (hfinite : eParabolicC2HolderGaugeOn alpha Q u ≠ ⊤) :
    IsBoundedParabolicC2HolderOn alpha Q u := by
  have hspatialFinite : eHolderSeminormOn alpha Q
      (parabolicSpatialJet 2 u) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite
      (parabolicSpatialHolderSeminorm_le alpha Q u)
  have htimeFinite : eHolderSeminormOn alpha Q
      (parabolicTimeDerivative u) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite
      (parabolicTimeHolderSeminorm_le alpha Q u)
  have hspatial : MemHolder alpha
      (Q.domRestrict (parabolicSpatialJet 2 u)) := by
    rw [← eHolderNorm_lt_top]
    exact lt_top_iff_ne_top.mpr hspatialFinite
  have htime : MemHolder alpha
      (Q.domRestrict (parabolicTimeDerivative u)) := by
    rw [← eHolderNorm_lt_top]
    exact lt_top_iff_ne_top.mpr htimeFinite
  exact ⟨⟨hu, hspatial, htime⟩, hfinite⟩

theorem mono
    {alpha : NNReal} {Q R : Set (ParabolicPoint V)} (hQR : Q ⊆ R)
    {u : Real → V → F}
    (hu : IsBoundedParabolicC2HolderOn alpha R u) :
    IsBoundedParabolicC2HolderOn alpha Q u := by
  have huQ : IsParabolicC2On Q u :=
    ⟨fun p hp ↦ hu.1.1.1 p (hQR hp),
      fun p hp ↦ hu.1.1.2 p (hQR hp)⟩
  have hfinite : eParabolicC2HolderGaugeOn alpha Q u ≠ ⊤ :=
    ne_top_of_le_ne_top hu.2
      (eParabolicC2HolderGaugeOn_mono hQR alpha u)
  exact of_isParabolicC2On_of_gauge_ne_top huQ hfinite

theorem zero (alpha : NNReal) (Q : Set (ParabolicPoint V)) :
    IsBoundedParabolicC2HolderOn alpha Q (0 : Real → V → F) := by
  exact ⟨IsParabolicC2HolderOn.zero alpha Q, by simp⟩

theorem add {alpha : NNReal} {Q : Set (ParabolicPoint V)}
    {u v : Real → V → F}
    (hu : IsBoundedParabolicC2HolderOn alpha Q u)
    (hv : IsBoundedParabolicC2HolderOn alpha Q v) :
    IsBoundedParabolicC2HolderOn alpha Q (u + v) := by
  refine ⟨hu.1.add hv.1, ?_⟩
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu.2, hv.2⟩)
    (eParabolicC2HolderGaugeOn_add_le alpha Q u v hu.1.1 hv.1.1)

theorem smul {alpha : NNReal} {Q : Set (ParabolicPoint V)}
    {u : Real → V → F}
    (hu : IsBoundedParabolicC2HolderOn alpha Q u) (c : Real) :
    IsBoundedParabolicC2HolderOn alpha Q (c • u) := by
  refine ⟨hu.1.smul c, ?_⟩
  rw [eParabolicC2HolderGaugeOn_smul alpha Q u c hu.1.1]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hu.2

theorem neg {alpha : NNReal} {Q : Set (ParabolicPoint V)}
    {u : Real → V → F}
    (hu : IsBoundedParabolicC2HolderOn alpha Q u) :
    IsBoundedParabolicC2HolderOn alpha Q (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1)

theorem sub {alpha : NNReal} {Q : Set (ParabolicPoint V)}
    {u v : Real → V → F}
    (hu : IsBoundedParabolicC2HolderOn alpha Q u)
    (hv : IsBoundedParabolicC2HolderOn alpha Q v) :
    IsBoundedParabolicC2HolderOn alpha Q (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

end IsBoundedParabolicC2HolderOn

def boundedParabolicC2HolderOnSubmodule (alpha : NNReal)
    (Q : Set (ParabolicPoint V)) : Submodule Real (Real → V → F) where
  carrier := {u | IsBoundedParabolicC2HolderOn alpha Q u}
  zero_mem' := IsBoundedParabolicC2HolderOn.zero alpha Q
  add_mem' := IsBoundedParabolicC2HolderOn.add
  smul_mem' := fun c _ hu ↦ hu.smul c

@[simp]
theorem mem_boundedParabolicC2HolderOnSubmodule
    {alpha : NNReal} {Q : Set (ParabolicPoint V)}
    {u : Real → V → F} :
    u ∈ boundedParabolicC2HolderOnSubmodule alpha Q ↔
      IsBoundedParabolicC2HolderOn alpha Q u :=
  Iff.rfl

end Parabolic

end DifferentialGeometry.Analysis.Schauder
end
end
-- ====== end DifferentialGeometry/Analysis/Schauder/Holder/Space.lean ======

-- ====== begin DifferentialGeometry/Analysis/Schauder/Holder/NormedSpace.lean ======
section


noncomputable section

open Set
open scoped BigOperators NNReal

namespace DifferentialGeometry.Analysis.Schauder

section BoundedHolder

variable {X F : Type*} [MetricSpace X]
  [NormedAddCommGroup F] [NormedSpace Real F]

def BoundedHolderSpace (alpha : NNReal) : Type _ :=
  ↑(boundedHolderSubmodule (X := X) (F := F) alpha)

instance (alpha : NNReal) :
    AddCommGroup (BoundedHolderSpace (X := X) (F := F) alpha) :=
  inferInstanceAs (AddCommGroup
    ↑(boundedHolderSubmodule (X := X) (F := F) alpha))

instance (alpha : NNReal) :
    Module Real (BoundedHolderSpace (X := X) (F := F) alpha) :=
  inferInstanceAs (Module Real
    ↑(boundedHolderSubmodule (X := X) (F := F) alpha))

def boundedHolderSpaceFun {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) : X → F :=
  f.1

instance {alpha : NNReal} :
    CoeFun (BoundedHolderSpace (X := X) (F := F) alpha)
      (fun _ ↦ X → F) where
  coe := boundedHolderSpaceFun

@[simp]
theorem boundedHolderSpace_zero_apply {alpha : NNReal} (x : X) :
    (0 : BoundedHolderSpace (X := X) (F := F) alpha) x = 0 :=
  rfl

@[simp]
theorem boundedHolderSpace_add_apply {alpha : NNReal}
    (f g : BoundedHolderSpace (X := X) (F := F) alpha) (x : X) :
    (f + g) x = f x + g x :=
  rfl

@[simp]
theorem boundedHolderSpace_neg_apply {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) (x : X) :
    (-f) x = -f x :=
  rfl

@[simp]
theorem boundedHolderSpace_sub_apply {alpha : NNReal}
    (f g : BoundedHolderSpace (X := X) (F := F) alpha) (x : X) :
    (f - g) x = f x - g x :=
  rfl

@[simp]
theorem boundedHolderSpace_sum_apply {ι : Type*} {alpha : NNReal}
    (s : Finset ι)
    (f : ι → BoundedHolderSpace (X := X) (F := F) alpha) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem boundedHolderSpace_isBoundedHolder {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) :
    IsBoundedHolder alpha f :=
  f.2

@[ext]
theorem boundedHolderSpace_ext {alpha : NNReal}
    {f g : BoundedHolderSpace (X := X) (F := F) alpha}
    (h : ∀ x, f x = g x) : f = g := by
  apply Subtype.ext
  funext x
  exact h x

instance (alpha : NNReal) :
    Norm (BoundedHolderSpace (X := X) (F := F) alpha) where
  norm f := (eHolderGauge alpha f).toReal

theorem boundedHolderSpace_normedSpaceCore (alpha : NNReal) :
    NormedSpace.Core Real
      (BoundedHolderSpace (X := X) (F := F) alpha) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c f := by
    change (eHolderGauge alpha (c • boundedHolderSpaceFun f)).toReal =
      ‖c‖ * (eHolderGauge alpha (boundedHolderSpaceFun f)).toReal
    rw [eHolderGauge_smul, ENNReal.toReal_mul]
    rfl
  norm_triangle f g := by
    change (eHolderGauge alpha
      (boundedHolderSpaceFun f + boundedHolderSpaceFun g)).toReal ≤
        (eHolderGauge alpha (boundedHolderSpaceFun f)).toReal +
          (eHolderGauge alpha (boundedHolderSpaceFun g)).toReal
    have hle := eHolderGauge_add_le alpha
      (boundedHolderSpaceFun f) (boundedHolderSpaceFun g)
    have hfinite : eHolderGauge alpha (boundedHolderSpaceFun f) +
        eHolderGauge alpha (boundedHolderSpaceFun g) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨f.2, g.2⟩
    have hreal := ENNReal.toReal_mono hfinite hle
    exact hreal.trans_eq (ENNReal.toReal_add f.2 g.2)
  norm_eq_zero_iff f := by
    constructor
    · intro hnorm
      have hgauge : eHolderGauge alpha (boundedHolderSpaceFun f) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hnorm |>.resolve_right f.2
      apply Subtype.ext
      funext x
      apply norm_eq_zero.mp
      have hx := norm_le_eSupNormOn Set.univ
        (boundedHolderSpaceFun f) x (Set.mem_univ x)
      have hsup : eSupNormOn Set.univ (boundedHolderSpaceFun f) ≤
          eHolderGauge alpha (boundedHolderSpaceFun f) := by
        unfold eHolderGauge
        exact le_add_right le_rfl
      have hzero : ENNReal.ofReal ‖boundedHolderSpaceFun f x‖ = 0 := by
        exact nonpos_iff_eq_zero.mp (by simpa only [hgauge] using hx.trans hsup)
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hzero) (norm_nonneg _)
    · intro hf
      rw [hf]
      change (eHolderGauge alpha (0 : X → F)).toReal = 0
      simp

instance (alpha : NNReal) :
    NormedAddCommGroup
      (BoundedHolderSpace (X := X) (F := F) alpha) :=
  NormedAddCommGroup.ofCore
    (boundedHolderSpace_normedSpaceCore (X := X) (F := F) alpha)

instance (alpha : NNReal) :
    NormedSpace Real
      (BoundedHolderSpace (X := X) (F := F) alpha) :=
  NormedSpace.ofCore
    (boundedHolderSpace_normedSpaceCore (X := X) (F := F) alpha)

theorem norm_boundedHolderSpace_eq {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) :
    ‖f‖ = (eHolderGauge alpha (boundedHolderSpaceFun f)).toReal :=
  rfl

theorem eHolderGauge_eq_ofReal_norm {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) :
    eHolderGauge alpha (boundedHolderSpaceFun f) = ENNReal.ofReal ‖f‖ := by
  rw [norm_boundedHolderSpace_eq]
  exact (ENNReal.ofReal_toReal f.2).symm

theorem norm_boundedHolderSpace_apply_le {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) (x : X) :
    ‖f x‖ ≤ ‖f‖ := by
  have hx := norm_le_eSupNormOn Set.univ
    (boundedHolderSpaceFun f) x (Set.mem_univ x)
  have hsup : eSupNormOn Set.univ (boundedHolderSpaceFun f) ≤
      eHolderGauge alpha (boundedHolderSpaceFun f) := by
    unfold eHolderGauge
    exact le_add_right le_rfl
  have hreal := ENNReal.toReal_mono f.2 (hx.trans hsup)
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  change ‖boundedHolderSpaceFun f x‖ ≤
    (eHolderGauge alpha (boundedHolderSpaceFun f)).toReal at hreal
  rw [norm_boundedHolderSpace_eq]
  exact hreal

theorem boundedHolderSpace_holderWith {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) :
    HolderWith ‖f‖₊ alpha (boundedHolderSpaceFun f) := by
  have hle : (nnHolderNorm alpha (boundedHolderSpaceFun f) : ENNReal) ≤
      (‖f‖₊ : ENNReal) := by
    calc
      (nnHolderNorm alpha (boundedHolderSpaceFun f) : ENNReal) ≤
          eHolderNorm alpha (boundedHolderSpaceFun f) :=
        coe_nnHolderNorm_le_eHolderNorm
      _ ≤ eHolderGauge alpha (boundedHolderSpaceFun f) := by
        unfold eHolderGauge
        exact le_add_left le_rfl
      _ = (‖f‖₊ : ENNReal) := by
        rw [eHolderGauge_eq_ofReal_norm]
        simp only [ofReal_norm, enorm_eq_nnnorm]
  exact f.2.memHolder.holderWith.mono (ENNReal.coe_le_coe.mp hle)

def boundedHolderSpaceHolderConst {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) : NNReal :=
  nnHolderNorm alpha (boundedHolderSpaceFun f)

theorem boundedHolderSpace_holderWith_holderConst {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) :
    HolderWith (boundedHolderSpaceHolderConst f) alpha
      (boundedHolderSpaceFun f) :=
  f.2.memHolder.holderWith

def boundedHolderSpaceOscillationAt {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) (x0 : X) : NNReal :=
  (eSupNormOn Set.univ fun x ↦ f x0 - f x).toNNReal

private theorem eSupNormOn_sub_at_ne_top {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) (x0 : X) :
    eSupNormOn Set.univ (fun x ↦ f x0 - f x) ≠ ⊤ := by
  have hle : eSupNormOn Set.univ (fun x ↦ f x0 - f x) ≤
      ((2 * ‖f‖₊ : NNReal) : ENNReal) := by
    rw [eSupNormOn_le]
    intro x _hx
    rw [ENNReal.ofReal_le_coe]
    calc
      ‖f x0 - f x‖ ≤ ‖f x0‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ :=
        add_le_add (norm_boundedHolderSpace_apply_le f x0)
          (norm_boundedHolderSpace_apply_le f x)
      _ = ((2 * ‖f‖₊ : NNReal) : Real) := by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm]
        ring
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle

theorem norm_sub_le_boundedHolderSpaceOscillationAt {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) (x0 x : X) :
    ‖f x0 - f x‖ ≤ boundedHolderSpaceOscillationAt f x0 := by
  rw [← ENNReal.ofReal_le_coe]
  calc
    ENNReal.ofReal ‖f x0 - f x‖ ≤
        eSupNormOn Set.univ (fun y ↦ f x0 - f y) :=
      norm_le_eSupNormOn Set.univ (fun y ↦ f x0 - f y) x
        (Set.mem_univ x)
    _ = (boundedHolderSpaceOscillationAt f x0 : ENNReal) := by
      exact (ENNReal.coe_toNNReal (eSupNormOn_sub_at_ne_top f x0)).symm

end BoundedHolder

section ParabolicHolder

variable {V F : Type*} [MetricSpace V]
  [NormedAddCommGroup F] [NormedSpace Real F]

abbrev ParabolicHolderSpace (alpha : NNReal) : Type _ :=
  BoundedHolderSpace (X := ParabolicPoint V) (F := F) alpha

end ParabolicHolder

section Elliptic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

def ContDiffHolderSpace (k : Nat) (alpha : NNReal) : Type _ :=
  ↑(boundedContDiffHolderOnSubmodule (V := V) (F := F)
    k alpha Set.univ)

instance (k : Nat) (alpha : NNReal) :
    AddCommGroup (ContDiffHolderSpace (V := V) (F := F) k alpha) :=
  inferInstanceAs (AddCommGroup
    ↑(boundedContDiffHolderOnSubmodule (V := V) (F := F)
      k alpha Set.univ))

instance (k : Nat) (alpha : NNReal) :
    Module Real (ContDiffHolderSpace (V := V) (F := F) k alpha) :=
  inferInstanceAs (Module Real
    ↑(boundedContDiffHolderOnSubmodule (V := V) (F := F)
      k alpha Set.univ))

def contDiffHolderSpaceFun {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) : V → F :=
  f.1

instance {k : Nat} {alpha : NNReal} :
    CoeFun (ContDiffHolderSpace (V := V) (F := F) k alpha)
      (fun _ ↦ V → F) where
  coe := contDiffHolderSpaceFun

@[simp]
theorem contDiffHolderSpace_zero_apply {k : Nat} {alpha : NNReal} (x : V) :
    (0 : ContDiffHolderSpace (V := V) (F := F) k alpha) x = 0 :=
  rfl

@[simp]
theorem contDiffHolderSpace_add_apply {k : Nat} {alpha : NNReal}
    (f g : ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    (f + g) x = f x + g x :=
  rfl

@[simp]
theorem contDiffHolderSpace_neg_apply {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    (-f) x = -f x :=
  rfl

@[simp]
theorem contDiffHolderSpace_sub_apply {k : Nat} {alpha : NNReal}
    (f g : ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    (f - g) x = f x - g x :=
  rfl

@[simp]
theorem contDiffHolderSpace_sum_apply {ι : Type*} {k : Nat} {alpha : NNReal}
    (s : Finset ι)
    (f : ι → ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem contDiffHolderSpace_isBoundedContDiffHolderOn
    {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) :
    IsBoundedContDiffHolderOn k alpha Set.univ f :=
  f.2

@[ext]
theorem contDiffHolderSpace_ext {k : Nat} {alpha : NNReal}
    {f g : ContDiffHolderSpace (V := V) (F := F) k alpha}
    (h : ∀ x, f x = g x) : f = g := by
  apply Subtype.ext
  funext x
  exact h x

instance (k : Nat) (alpha : NNReal) :
    Norm (ContDiffHolderSpace (V := V) (F := F) k alpha) where
  norm f := (eContDiffHolderGaugeOn k alpha Set.univ f).toReal

theorem contDiffHolderSpace_normedSpaceCore (k : Nat) (alpha : NNReal) :
    NormedSpace.Core Real
      (ContDiffHolderSpace (V := V) (F := F) k alpha) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c f := by
    change (eContDiffHolderGaugeOn k alpha Set.univ
      (c • contDiffHolderSpaceFun f)).toReal =
        ‖c‖ * (eContDiffHolderGaugeOn k alpha Set.univ
          (contDiffHolderSpaceFun f)).toReal
    rw [eContDiffHolderGaugeOn_smul k alpha Set.univ
      (contDiffHolderSpaceFun f) c f.2.1.1, ENNReal.toReal_mul]
    rfl
  norm_triangle f g := by
    change (eContDiffHolderGaugeOn k alpha Set.univ
      (contDiffHolderSpaceFun f + contDiffHolderSpaceFun g)).toReal ≤
        (eContDiffHolderGaugeOn k alpha Set.univ
          (contDiffHolderSpaceFun f)).toReal +
        (eContDiffHolderGaugeOn k alpha Set.univ
          (contDiffHolderSpaceFun g)).toReal
    have hle := eContDiffHolderGaugeOn_add_le k alpha Set.univ
      (contDiffHolderSpaceFun f) (contDiffHolderSpaceFun g)
      f.2.1.1 g.2.1.1
    have hfinite :
        eContDiffHolderGaugeOn k alpha Set.univ (contDiffHolderSpaceFun f) +
          eContDiffHolderGaugeOn k alpha Set.univ (contDiffHolderSpaceFun g) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨f.2.2, g.2.2⟩
    have hreal := ENNReal.toReal_mono hfinite hle
    exact hreal.trans_eq (ENNReal.toReal_add f.2.2 g.2.2)
  norm_eq_zero_iff f := by
    constructor
    · intro hnorm
      have hgauge :
          eContDiffHolderGaugeOn k alpha Set.univ
            (contDiffHolderSpaceFun f) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hnorm |>.resolve_right f.2.2
      apply Subtype.ext
      funext x
      apply norm_eq_zero.mp
      have hx := spatialJet_le_eContDiffHolderGaugeOn k alpha Set.univ
        (contDiffHolderSpaceFun f) (j := 0) (Nat.zero_le k) x (Set.mem_univ x)
      rw [hgauge] at hx
      have hzero :
          ‖iteratedFDeriv Real 0 (contDiffHolderSpaceFun f) x‖ = 0 := by
        apply le_antisymm
        · exact ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hx)
        · exact norm_nonneg _
      change ‖contDiffHolderSpaceFun f x‖ = 0
      simpa only [norm_iteratedFDeriv_zero] using hzero
    · intro hf
      rw [hf]
      change (eContDiffHolderGaugeOn k alpha Set.univ (0 : V → F)).toReal = 0
      simp

instance (k : Nat) (alpha : NNReal) :
    NormedAddCommGroup
      (ContDiffHolderSpace (V := V) (F := F) k alpha) :=
  NormedAddCommGroup.ofCore
    (contDiffHolderSpace_normedSpaceCore (V := V) (F := F) k alpha)

instance (k : Nat) (alpha : NNReal) :
    NormedSpace Real
      (ContDiffHolderSpace (V := V) (F := F) k alpha) :=
  NormedSpace.ofCore
    (contDiffHolderSpace_normedSpaceCore (V := V) (F := F) k alpha)

theorem norm_contDiffHolderSpace_eq {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) :
    ‖f‖ = (eContDiffHolderGaugeOn k alpha Set.univ
      (contDiffHolderSpaceFun f)).toReal :=
  rfl

theorem eContDiffHolderGaugeOn_eq_ofReal_norm {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) :
    eContDiffHolderGaugeOn k alpha Set.univ (contDiffHolderSpaceFun f) =
      ENNReal.ofReal ‖f‖ := by
  rw [norm_contDiffHolderSpace_eq]
  exact (ENNReal.ofReal_toReal f.2.2).symm

theorem contDiffHolderSpace_iteratedFDeriv_norm_le
    {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha)
    {j : Nat} (hj : j ≤ k) (x : V) :
    ‖iteratedFDeriv Real j (contDiffHolderSpaceFun f) x‖ ≤ ‖f‖ := by
  have hle := spatialJet_le_eContDiffHolderGaugeOn k alpha Set.univ
    (contDiffHolderSpaceFun f) (j := j) hj x (Set.mem_univ x)
  have hreal := ENNReal.toReal_mono f.2.2 hle
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  change ‖iteratedFDeriv Real j (contDiffHolderSpaceFun f) x‖ ≤
    (eContDiffHolderGaugeOn k alpha Set.univ (contDiffHolderSpaceFun f)).toReal at hreal
  rw [norm_contDiffHolderSpace_eq]
  exact hreal

theorem norm_contDiffHolderSpace_apply_le {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    ‖f x‖ ≤ ‖f‖ := by
  simpa only [norm_iteratedFDeriv_zero] using
    contDiffHolderSpace_iteratedFDeriv_norm_le f (Nat.zero_le k) x

end Elliptic

section Parabolic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

def ParabolicC2HolderSpace (alpha : NNReal) : Type _ :=
  ↑(boundedParabolicC2HolderOnSubmodule (V := V) (F := F)
    alpha Set.univ)

instance (alpha : NNReal) :
    AddCommGroup (ParabolicC2HolderSpace (V := V) (F := F) alpha) :=
  inferInstanceAs (AddCommGroup
    ↑(boundedParabolicC2HolderOnSubmodule (V := V) (F := F)
      alpha Set.univ))

instance (alpha : NNReal) :
    Module Real (ParabolicC2HolderSpace (V := V) (F := F) alpha) :=
  inferInstanceAs (Module Real
    ↑(boundedParabolicC2HolderOnSubmodule (V := V) (F := F)
      alpha Set.univ))

def parabolicC2HolderSpaceFun {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha) :
    Real → V → F :=
  u.1

instance {alpha : NNReal} :
    CoeFun (ParabolicC2HolderSpace (V := V) (F := F) alpha)
      (fun _ ↦ Real → V → F) where
  coe := parabolicC2HolderSpaceFun

@[simp]
theorem parabolicC2HolderSpace_zero_apply {alpha : NNReal}
    (t : Real) (x : V) :
    (0 : ParabolicC2HolderSpace (V := V) (F := F) alpha) t x = 0 :=
  rfl

@[simp]
theorem parabolicC2HolderSpace_add_apply {alpha : NNReal}
    (u v : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (t : Real) (x : V) :
    (u + v) t x = u t x + v t x :=
  rfl

@[simp]
theorem parabolicC2HolderSpace_neg_apply {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (t : Real) (x : V) :
    (-u) t x = -u t x :=
  rfl

@[simp]
theorem parabolicC2HolderSpace_sub_apply {alpha : NNReal}
    (u v : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (t : Real) (x : V) :
    (u - v) t x = u t x - v t x :=
  rfl

@[simp]
theorem parabolicC2HolderSpace_sum_apply
    {ι : Type*} {alpha : NNReal} (s : Finset ι)
    (u : ι → ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (t : Real) (x : V) :
    (∑ i ∈ s, u i) t x = ∑ i ∈ s, u i t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem parabolicC2HolderSpace_isBoundedParabolicC2HolderOn
    {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha) :
    IsBoundedParabolicC2HolderOn alpha Set.univ u :=
  u.2

@[ext]
theorem parabolicC2HolderSpace_ext {alpha : NNReal}
    {u v : ParabolicC2HolderSpace (V := V) (F := F) alpha}
    (h : ∀ t x, u t x = v t x) : u = v := by
  apply Subtype.ext
  funext t x
  exact h t x

instance (alpha : NNReal) :
    Norm (ParabolicC2HolderSpace (V := V) (F := F) alpha) where
  norm u := (eParabolicC2HolderGaugeOn alpha Set.univ u).toReal

theorem parabolicC2HolderSpace_normedSpaceCore (alpha : NNReal) :
    NormedSpace.Core Real
      (ParabolicC2HolderSpace (V := V) (F := F) alpha) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c u := by
    change (eParabolicC2HolderGaugeOn alpha Set.univ
      (c • parabolicC2HolderSpaceFun u)).toReal =
        ‖c‖ * (eParabolicC2HolderGaugeOn alpha Set.univ
          (parabolicC2HolderSpaceFun u)).toReal
    rw [eParabolicC2HolderGaugeOn_smul alpha Set.univ
      (parabolicC2HolderSpaceFun u) c u.2.1.1, ENNReal.toReal_mul]
    rfl
  norm_triangle u v := by
    change (eParabolicC2HolderGaugeOn alpha Set.univ
      (parabolicC2HolderSpaceFun u + parabolicC2HolderSpaceFun v)).toReal ≤
        (eParabolicC2HolderGaugeOn alpha Set.univ
          (parabolicC2HolderSpaceFun u)).toReal +
        (eParabolicC2HolderGaugeOn alpha Set.univ
          (parabolicC2HolderSpaceFun v)).toReal
    have hle := eParabolicC2HolderGaugeOn_add_le alpha Set.univ
      (parabolicC2HolderSpaceFun u) (parabolicC2HolderSpaceFun v)
      u.2.1.1 v.2.1.1
    have hfinite :
        eParabolicC2HolderGaugeOn alpha Set.univ (parabolicC2HolderSpaceFun u) +
          eParabolicC2HolderGaugeOn alpha Set.univ
            (parabolicC2HolderSpaceFun v) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨u.2.2, v.2.2⟩
    have hreal := ENNReal.toReal_mono hfinite hle
    exact hreal.trans_eq (ENNReal.toReal_add u.2.2 v.2.2)
  norm_eq_zero_iff u := by
    constructor
    · intro hnorm
      have hgauge :
          eParabolicC2HolderGaugeOn alpha Set.univ
            (parabolicC2HolderSpaceFun u) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hnorm |>.resolve_right u.2.2
      apply Subtype.ext
      funext t x
      apply norm_eq_zero.mp
      have hjet := parabolicSpatialJet_le alpha Set.univ
        (parabolicC2HolderSpaceFun u) (j := 0) (by omega)
        (parabolicPoint t x) (Set.mem_univ _)
      rw [hgauge] at hjet
      have hzero :
          ‖parabolicSpatialJet 0 (parabolicC2HolderSpaceFun u)
            (parabolicPoint t x)‖ = 0 := by
        apply le_antisymm
        · exact ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hjet)
        · exact norm_nonneg _
      change ‖parabolicC2HolderSpaceFun u t x‖ = 0
      simpa only [parabolicSpatialJet, parabolicPoint_time,
        parabolicPoint_space, norm_iteratedFDeriv_zero] using hzero
    · intro hu
      rw [hu]
      change (eParabolicC2HolderGaugeOn alpha Set.univ
        (0 : Real → V → F)).toReal = 0
      simp

instance (alpha : NNReal) :
    NormedAddCommGroup
      (ParabolicC2HolderSpace (V := V) (F := F) alpha) :=
  NormedAddCommGroup.ofCore
    (parabolicC2HolderSpace_normedSpaceCore (V := V) (F := F) alpha)

instance (alpha : NNReal) :
    NormedSpace Real
      (ParabolicC2HolderSpace (V := V) (F := F) alpha) :=
  NormedSpace.ofCore
    (parabolicC2HolderSpace_normedSpaceCore (V := V) (F := F) alpha)

theorem norm_parabolicC2HolderSpace_eq {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha) :
    ‖u‖ = (eParabolicC2HolderGaugeOn alpha Set.univ
      (parabolicC2HolderSpaceFun u)).toReal :=
  rfl

theorem eParabolicC2HolderGaugeOn_eq_ofReal_norm {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha) :
    eParabolicC2HolderGaugeOn alpha Set.univ
      (parabolicC2HolderSpaceFun u) = ENNReal.ofReal ‖u‖ := by
  rw [norm_parabolicC2HolderSpace_eq]
  exact (ENNReal.ofReal_toReal u.2.2).symm

theorem parabolicC2HolderSpace_spatialJet_norm_le {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    {j : Nat} (hj : j ≤ 2) (p : ParabolicPoint V) :
    ‖parabolicSpatialJet j (parabolicC2HolderSpaceFun u) p‖ ≤ ‖u‖ := by
  have hle := parabolicSpatialJet_le alpha Set.univ
    (parabolicC2HolderSpaceFun u) (j := j) (by omega) p (Set.mem_univ _)
  have hreal := ENNReal.toReal_mono u.2.2 hle
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  change ‖parabolicSpatialJet j (parabolicC2HolderSpaceFun u) p‖ ≤
    (eParabolicC2HolderGaugeOn alpha Set.univ (parabolicC2HolderSpaceFun u)).toReal at hreal
  rw [norm_parabolicC2HolderSpace_eq]
  exact hreal

theorem parabolicC2HolderSpace_timeDerivative_norm_le {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (p : ParabolicPoint V) :
    ‖parabolicTimeDerivative (parabolicC2HolderSpaceFun u) p‖ ≤ ‖u‖ := by
  have hle := parabolicTimeDerivative_le alpha Set.univ
    (parabolicC2HolderSpaceFun u) p (Set.mem_univ _)
  have hreal := ENNReal.toReal_mono u.2.2 hle
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  change ‖parabolicTimeDerivative (parabolicC2HolderSpaceFun u) p‖ ≤
    (eParabolicC2HolderGaugeOn alpha Set.univ (parabolicC2HolderSpaceFun u)).toReal at hreal
  rw [norm_parabolicC2HolderSpace_eq]
  exact hreal

theorem norm_parabolicC2HolderSpace_apply_le {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (t : Real) (x : V) :
    ‖u t x‖ ≤ ‖u‖ := by
  simpa only [parabolicSpatialJet, parabolicPoint_time,
    parabolicPoint_space, norm_iteratedFDeriv_zero] using
      parabolicC2HolderSpace_spatialJet_norm_le u (j := 0) (by omega)
        (parabolicPoint t x)

end Parabolic

end DifferentialGeometry.Analysis.Schauder
end
end
-- ====== end DifferentialGeometry/Analysis/Schauder/Holder/NormedSpace.lean ======

-- ====== begin DifferentialGeometry/Analysis/Schauder/Holder/Bilinear.lean ======
section


noncomputable section


open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Schauder

variable {X A B C : Type*} [MetricSpace X]
  [NormedAddCommGroup A] [NormedSpace Real A]
  [NormedAddCommGroup B] [NormedSpace Real B]
  [NormedAddCommGroup C] [NormedSpace Real C]

theorem holderWith_bilinear_of_norm_le
    {alpha Kf Kg Mf Mg : NNReal}
    (L : A →L[Real] B →L[Real] C)
    (hL : ∀ a b, ‖L a b‖ ≤ ‖a‖ * ‖b‖)
    {f : X → A} {g : X → B}
    (hf : HolderWith Kf alpha f) (hg : HolderWith Kg alpha g)
    (hfnorm : ∀ x, ‖f x‖ ≤ Mf) (hgnorm : ∀ x, ‖g x‖ ≤ Mg) :
    HolderWith (Mf * Kg + Mg * Kf) alpha (fun x ↦ L (f x) (g x)) := by
  intro x y
  rw [edist_dist, edist_dist]
  have hfirst :
      ‖L (f x) (g x - g y)‖ ≤
        (Mf : Real) * ((Kg : Real) * dist x y ^ (alpha : Real)) := by
    calc
      ‖L (f x) (g x - g y)‖ ≤
          ‖f x‖ * ‖g x - g y‖ := hL _ _
      _ ≤ (Mf : Real) *
          ((Kg : Real) * dist x y ^ (alpha : Real)) := by
        gcongr
        · exact hfnorm x
        · simpa only [dist_eq_norm] using hg.dist_le x y
      _ = (Mf : Real) *
          ((Kg : Real) * dist x y ^ (alpha : Real)) := by ring
  have hsecond :
      ‖L (f x - f y) (g y)‖ ≤
        ((Kf : Real) * dist x y ^ (alpha : Real)) * (Mg : Real) := by
    calc
      ‖L (f x - f y) (g y)‖ ≤
          ‖f x - f y‖ * ‖g y‖ := hL _ _
      _ ≤ ((Kf : Real) * dist x y ^ (alpha : Real)) *
          (Mg : Real) := by
        gcongr
        · simpa only [dist_eq_norm] using hf.dist_le x y
        · exact hgnorm y
      _ = ((Kf : Real) * dist x y ^ (alpha : Real)) * (Mg : Real) := by ring
  have hreal : dist (L (f x) (g x)) (L (f y) (g y)) ≤
      ((Mf * Kg + Mg * Kf : NNReal) : Real) *
        dist x y ^ (alpha : Real) := by
    rw [dist_eq_norm]
    calc
      ‖L (f x) (g x) - L (f y) (g y)‖ =
          ‖L (f x) (g x - g y) + L (f x - f y) (g y)‖ := by
        congr 1
        simp only [map_sub, sub_apply]
        abel
      _ ≤ ‖L (f x) (g x - g y)‖ +
          ‖L (f x - f y) (g y)‖ := norm_add_le _ _
      _ ≤ (Mf : Real) * ((Kg : Real) * dist x y ^ (alpha : Real)) +
          ((Kf : Real) * dist x y ^ (alpha : Real)) * (Mg : Real) :=
        add_le_add hfirst hsecond
      _ = ((Mf * Kg + Mg * Kf : NNReal) : Real) *
          dist x y ^ (alpha : Real) := by
        push_cast
        ring
  calc
    ENNReal.ofReal (dist (L (f x) (g x)) (L (f y) (g y))) ≤
        ENNReal.ofReal (((Mf * Kg + Mg * Kf : NNReal) : Real) *
          dist x y ^ (alpha : Real)) := ENNReal.ofReal_le_ofReal hreal
    _ = ((Mf * Kg + Mg * Kf : NNReal) : ENNReal) *
        ENNReal.ofReal (dist x y ^ (alpha : Real)) := by
      rw [ENNReal.ofReal_mul (by positivity :
        (0 : Real) ≤ ((Mf * Kg + Mg * Kf : NNReal) : Real))]
      congr 1
      exact ENNReal.ofReal_coe_nnreal
    _ = ((Mf * Kg + Mg * Kf : NNReal) : ENNReal) *
        ENNReal.ofReal (dist x y) ^ (alpha : Real) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (dist_nonneg) alpha.coe_nonneg]

theorem holderWith_bilinear_of_restrict_of_support
    {s : Set X} {alpha Kf Kg Mf Mg : NNReal}
    (L : A →L[Real] B →L[Real] C)
    (hL : ∀ a b, ‖L a b‖ ≤ ‖a‖ * ‖b‖)
    {f : X → A} {g : X → B}
    (hf : HolderWith Kf alpha (s.domRestrict f))
    (hg : HolderWith Kg alpha g)
    (hfnorm : ∀ x ∈ s, ‖f x‖ ≤ Mf)
    (hgnorm : ∀ x, ‖g x‖ ≤ Mg)
    (hgsupport : ∀ x, x ∉ s → g x = 0) :
    HolderWith (Mf * Kg + Mg * Kf) alpha (fun x ↦ L (f x) (g x)) := by
  have hlocal : HolderWith (Mf * Kg + Mg * Kf) alpha
      (s.domRestrict fun x ↦ L (f x) (g x)) := by
    have hgrestrict : HolderWith Kg alpha (s.domRestrict g) :=
      (hg.holderOnWith s).holderWith
    exact holderWith_bilinear_of_norm_le L hL hf hgrestrict
      (fun x ↦ hfnorm x x.2) (fun x ↦ hgnorm x)
  intro x y
  rw [edist_dist, edist_dist]
  have hreal : dist (L (f x) (g x)) (L (f y) (g y)) ≤
      ((Mf * Kg + Mg * Kf : NNReal) : Real) *
        dist x y ^ (alpha : Real) := by
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ s
      · simpa only [Set.domRestrict_apply, Subtype.dist_eq] using
          hlocal.dist_le (⟨x, hx⟩ : s) (⟨y, hy⟩ : s)
      · rw [hgsupport y hy, map_zero, dist_zero_right]
        calc
          ‖L (f x) (g x)‖ ≤ ‖f x‖ * ‖g x‖ := hL _ _
          _ ≤ (Mf : Real) * ((Kg : Real) *
                dist x y ^ (alpha : Real)) := by
            gcongr
            · exact hfnorm x hx
            · simpa only [dist_eq_norm, hgsupport y hy, sub_zero] using
                hg.dist_le x y
          _ ≤ ((Mf * Kg + Mg * Kf : NNReal) : Real) *
                dist x y ^ (alpha : Real) := by
            push_cast
            have hpow : 0 ≤ dist x y ^ (alpha : Real) :=
              Real.rpow_nonneg (dist_nonneg) _
            calc
              (Mf : Real) * ((Kg : Real) * dist x y ^ (alpha : Real)) =
                  ((Mf : Real) * Kg) * dist x y ^ (alpha : Real) := by ring
              _ ≤ ((Mf : Real) * Kg + (Mg : Real) * Kf) *
                    dist x y ^ (alpha : Real) :=
                mul_le_mul_of_nonneg_right
                  (le_add_of_nonneg_right
                    (mul_nonneg Mg.coe_nonneg Kf.coe_nonneg)) hpow
    · by_cases hy : y ∈ s
      · rw [hgsupport x hx, map_zero, dist_zero_left]
        calc
          ‖L (f y) (g y)‖ ≤ ‖f y‖ * ‖g y‖ := hL _ _
          _ ≤ (Mf : Real) * ((Kg : Real) *
                dist x y ^ (alpha : Real)) := by
            gcongr
            · exact hfnorm y hy
            · have hgyx := hg.dist_le y x
              simpa only [dist_eq_norm, hgsupport x hx, sub_zero, dist_comm] using hgyx
          _ ≤ ((Mf * Kg + Mg * Kf : NNReal) : Real) *
                dist x y ^ (alpha : Real) := by
            push_cast
            have hpow : 0 ≤ dist x y ^ (alpha : Real) :=
              Real.rpow_nonneg (dist_nonneg) _
            calc
              (Mf : Real) * ((Kg : Real) * dist x y ^ (alpha : Real)) =
                  ((Mf : Real) * Kg) * dist x y ^ (alpha : Real) := by ring
              _ ≤ ((Mf : Real) * Kg + (Mg : Real) * Kf) *
                    dist x y ^ (alpha : Real) :=
                mul_le_mul_of_nonneg_right
                  (le_add_of_nonneg_right
                    (mul_nonneg Mg.coe_nonneg Kf.coe_nonneg)) hpow
      · rw [hgsupport x hx, hgsupport y hy]
        simp only [map_zero, dist_self]
        positivity
  calc
    ENNReal.ofReal (dist (L (f x) (g x)) (L (f y) (g y))) ≤
        ENNReal.ofReal (((Mf * Kg + Mg * Kf : NNReal) : Real) *
          dist x y ^ (alpha : Real)) := ENNReal.ofReal_le_ofReal hreal
    _ = ((Mf * Kg + Mg * Kf : NNReal) : ENNReal) *
        ENNReal.ofReal (dist x y ^ (alpha : Real)) := by
      rw [ENNReal.ofReal_mul (by positivity :
        (0 : Real) ≤ ((Mf * Kg + Mg * Kf : NNReal) : Real))]
      congr 1
      exact ENNReal.ofReal_coe_nnreal
    _ = ((Mf * Kg + Mg * Kf : NNReal) : ENNReal) *
        ENNReal.ofReal (dist x y) ^ (alpha : Real) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (dist_nonneg) alpha.coe_nonneg]

theorem holderWith_bilinear_of_eq_zero_outside
    {Q U : Set X} {alpha Kf Kg Mf Mg : NNReal}
    (L : A →L[Real] B →L[Real] C)
    (hL : ∀ a b, ‖L a b‖ ≤ ‖a‖ * ‖b‖)
    (f : X → A) (g : X → B)
    (hf : HolderWith Kf alpha (Q.domRestrict f))
    (hg : HolderWith Kg alpha ((Q ∩ U).domRestrict g))
    (hfNorm : ∀ x, x ∈ Q → x ∈ U → ‖f x‖ ≤ Mf)
    (hgNorm : ∀ x, x ∈ Q → x ∈ U → ‖g x‖ ≤ Mg)
    (hfZero : ∀ x, x ∈ Q → x ∉ U → f x = 0) :
    HolderWith (Mf * Kg + Mg * Kf) alpha
      (Q.domRestrict (fun x ↦ L (f x) (g x))) := by
  let s : Set Q := {x | x.1 ∈ U}
  have hg' : HolderWith Kg alpha
      (s.domRestrict (fun x : Q ↦ g x.1)) := by
    intro x y
    simpa only [s, Set.mem_ofPred_eq, Set.domRestrict_apply, Subtype.edist_eq] using
      hg (⟨x.1.1, ⟨x.1.2, x.2⟩⟩ : (Q ∩ U : Set X))
        (⟨y.1.1, ⟨y.1.2, y.2⟩⟩ : (Q ∩ U : Set X))
  have hf' : HolderWith Kf alpha (fun x : Q ↦ f x.1) := by
    intro x y
    simpa only [Set.domRestrict_apply] using hf x y
  have hgNorm' : ∀ x ∈ s, ‖g x.1‖ ≤ Mg := by
    intro x hx
    exact hgNorm x.1 x.2 hx
  have hfNorm' : ∀ x : Q, ‖f x.1‖ ≤ Mf := by
    intro x
    by_cases hx : x.1 ∈ U
    · exact hfNorm x.1 x.2 hx
    · rw [hfZero x.1 x.2 hx, norm_zero]
      exact Mf.coe_nonneg
  have hfSupport' : ∀ x : Q, x ∉ s → f x.1 = 0 := by
    intro x hx
    exact hfZero x.1 x.2 (by simpa only [s, Set.mem_ofPred_eq] using hx)
  have hresult := holderWith_bilinear_of_restrict_of_support
    L.flip (fun b a ↦ by
      simpa only [ContinuousLinearMap.flip_apply, mul_comm] using hL a b)
    hg' hf' hgNorm' hfNorm' hfSupport'
  intro x y
  simpa only [Set.domRestrict_apply, ContinuousLinearMap.flip_apply, add_comm] using hresult x y

theorem holderWith_smul_of_restrict_of_support
    {s : Set X} {alpha Kf Kg Mf Mg : NNReal}
    {f : X → Real} {g : X → C}
    (hf : HolderWith Kf alpha (s.domRestrict f))
    (hg : HolderWith Kg alpha g)
    (hfnorm : ∀ x ∈ s, ‖f x‖ ≤ Mf)
    (hgnorm : ∀ x, ‖g x‖ ≤ Mg)
    (hgsupport : ∀ x, x ∉ s → g x = 0) :
    HolderWith (Mf * Kg + Mg * Kf) alpha (f • g) := by
  have h := holderWith_bilinear_of_restrict_of_support
    (ContinuousLinearMap.lsmul Real Real : Real →L[Real] C →L[Real] C)
    (fun c v ↦ by rw [ContinuousLinearMap.lsmul_apply, norm_smul,
      Real.norm_eq_abs]) hf hg hfnorm hgnorm hgsupport
  change HolderWith (Mf * Kg + Mg * Kf) alpha (fun x ↦ f x • g x)
  exact h

theorem holderWith_bilinear_of_opNorm_le_one
    {alpha Kf Kg Mf Mg : NNReal}
    (L : A →L[Real] B →L[Real] C) (hL : ‖L‖ ≤ 1)
    {f : X → A} {g : X → B}
    (hf : HolderWith Kf alpha f) (hg : HolderWith Kg alpha g)
    (hfnorm : ∀ x, ‖f x‖ ≤ Mf) (hgnorm : ∀ x, ‖g x‖ ≤ Mg) :
    HolderWith (Mf * Kg + Mg * Kf) alpha (fun x ↦ L (f x) (g x)) := by
  apply holderWith_bilinear_of_norm_le L
  · intro a b
    have hLa : ‖L‖ * ‖a‖ ≤ ‖a‖ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hL (norm_nonneg a)
    exact (L.le_opNorm₂ a b).trans
      (mul_le_mul_of_nonneg_right hLa (norm_nonneg b))
  · exact hf
  · exact hg
  · exact hfnorm
  · exact hgnorm

theorem holderWith_bilinear_of_opNorm_le_one_of_eq_zero_outside
    {Q U : Set X} {alpha Kf Kg Mf Mg : NNReal}
    (L : A →L[Real] B →L[Real] C) (hL : ‖L‖ ≤ 1)
    (f : X → A) (g : X → B)
    (hf : HolderWith Kf alpha (Q.domRestrict f))
    (hg : HolderWith Kg alpha ((Q ∩ U).domRestrict g))
    (hfNorm : ∀ x, x ∈ Q → x ∈ U → ‖f x‖ ≤ Mf)
    (hgNorm : ∀ x, x ∈ Q → x ∈ U → ‖g x‖ ≤ Mg)
    (hfZero : ∀ x, x ∈ Q → x ∉ U → f x = 0) :
    HolderWith (Mf * Kg + Mg * Kf) alpha
      (Q.domRestrict (fun x ↦ L (f x) (g x))) := by
  apply holderWith_bilinear_of_eq_zero_outside L
  · intro a b
    have hLa : ‖L‖ * ‖a‖ ≤ ‖a‖ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hL (norm_nonneg a)
    exact (L.le_opNorm₂ a b).trans
      (mul_le_mul_of_nonneg_right hLa (norm_nonneg b))
  · exact hf
  · exact hg
  · exact hfNorm
  · exact hgNorm
  · exact hfZero

section BoundedHolderSpace

variable {X F : Type*} [MetricSpace X]
  [NormedAddCommGroup F] [NormedSpace Real F]

private theorem eHolderGauge_boundedHolderSpace_smul_le
    {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := Real) alpha)
    (g : BoundedHolderSpace (X := X) (F := F) alpha) :
    eHolderGauge alpha (boundedHolderSpaceFun f • boundedHolderSpaceFun g) ≤
      ((3 * ‖f‖₊ * ‖g‖₊ : NNReal) : ENNReal) := by
  have hsup : eSupNormOn Set.univ
      (boundedHolderSpaceFun f • boundedHolderSpaceFun g) ≤
      ((‖f‖₊ * ‖g‖₊ : NNReal) : ENNReal) := by
    rw [eSupNormOn_le]
    intro x _hx
    rw [ENNReal.ofReal_le_coe]
    change ‖f x • g x‖ ≤ _
    rw [norm_smul]
    calc
      ‖f x‖ * ‖g x‖ ≤ ‖f‖ * ‖g‖ :=
        mul_le_mul (norm_boundedHolderSpace_apply_le f x)
          (norm_boundedHolderSpace_apply_le g x)
          (norm_nonneg _) (norm_nonneg _)
      _ = ((‖f‖₊ * ‖g‖₊ : NNReal) : Real) := by simp
  have hholder := holderWith_smul_of_norm_le
    (boundedHolderSpace_holderWith f)
    (boundedHolderSpace_holderWith g)
    (norm_boundedHolderSpace_apply_le f)
    (norm_boundedHolderSpace_apply_le g)
  unfold eHolderGauge
  calc
    eSupNormOn Set.univ
        (boundedHolderSpaceFun f • boundedHolderSpaceFun g) +
        eHolderNorm alpha
          (boundedHolderSpaceFun f • boundedHolderSpaceFun g) ≤
      (‖f‖₊ * ‖g‖₊ : NNReal) +
        (‖f‖₊ * ‖g‖₊ + ‖g‖₊ * ‖f‖₊ : NNReal) :=
      add_le_add hsup hholder.eHolderNorm_le
    _ = ((3 * ‖f‖₊ * ‖g‖₊ : NNReal) : ENNReal) := by
      push_cast
      ring

private def boundedHolderSpaceSmuLinearMap
    (alpha : NNReal) :
    BoundedHolderSpace (X := X) (F := Real) alpha →ₗ[Real]
      BoundedHolderSpace (X := X) (F := F) alpha →ₗ[Real]
        BoundedHolderSpace (X := X) (F := F) alpha :=
  LinearMap.mk₂ Real
    (fun f g ↦ ⟨boundedHolderSpaceFun f • boundedHolderSpaceFun g,
      ne_top_of_le_ne_top ENNReal.coe_ne_top
        (eHolderGauge_boundedHolderSpace_smul_le f g)⟩)
    (fun f₁ f₂ g ↦ by
      apply boundedHolderSpace_ext
      intro x
      exact add_smul (f₁ x) (f₂ x) (g x))
    (fun c f g ↦ by
      apply boundedHolderSpace_ext
      intro x
      exact mul_smul c (f x) (g x))
    (fun f g₁ g₂ ↦ by
      apply boundedHolderSpace_ext
      intro x
      exact smul_add (f x) (g₁ x) (g₂ x))
    (fun c f g ↦ by
      apply boundedHolderSpace_ext
      intro x
      change f x • (c • g x) = c • (f x • g x)
      rw [smul_smul, smul_smul, mul_comm])

private theorem norm_boundedHolderSpaceSmuLinearMap_le
    {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := Real) alpha)
    (g : BoundedHolderSpace (X := X) (F := F) alpha) :
    ‖boundedHolderSpaceSmuLinearMap alpha f g‖ ≤
      3 * ‖f‖ * ‖g‖ := by
  rw [norm_boundedHolderSpace_eq]
  have hreal := ENNReal.toReal_mono ENNReal.coe_ne_top
    (eHolderGauge_boundedHolderSpace_smul_le f g)
  change (eHolderGauge alpha (boundedHolderSpaceFun f • boundedHolderSpaceFun g)).toReal ≤
    3 * (eHolderGauge alpha (boundedHolderSpaceFun f)).toReal *
      (eHolderGauge alpha (boundedHolderSpaceFun g)).toReal
  calc
    (eHolderGauge alpha (boundedHolderSpaceFun f • boundedHolderSpaceFun g)).toReal ≤
        ((3 * ‖f‖₊ * ‖g‖₊ : NNReal) : Real) := by
      simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.coe_toReal] using hreal
    _ = 3 * (eHolderGauge alpha (boundedHolderSpaceFun f)).toReal *
        (eHolderGauge alpha (boundedHolderSpaceFun g)).toReal := by
      push_cast
      rw [norm_boundedHolderSpace_eq, norm_boundedHolderSpace_eq]

def boundedHolderSpaceSmu (alpha : NNReal) :
    BoundedHolderSpace (X := X) (F := Real) alpha →L[Real]
      BoundedHolderSpace (X := X) (F := F) alpha →L[Real]
        BoundedHolderSpace (X := X) (F := F) alpha :=
  LinearMap.mkContinuous₂ (boundedHolderSpaceSmuLinearMap alpha) 3
    norm_boundedHolderSpaceSmuLinearMap_le

@[simp]
theorem boundedHolderSpaceSmu_apply
    (alpha : NNReal)
    (f : BoundedHolderSpace (X := X) (F := Real) alpha)
    (g : BoundedHolderSpace (X := X) (F := F) alpha) (x : X) :
    boundedHolderSpaceSmu alpha f g x = f x • g x :=
  rfl

theorem norm_boundedHolderSpaceSmu_le (alpha : NNReal) :
    ‖boundedHolderSpaceSmu (X := X) (F := F) alpha‖ ≤ 3 :=
  LinearMap.mkContinuous₂_norm_le _ (by norm_num)
    norm_boundedHolderSpaceSmuLinearMap_le

end BoundedHolderSpace

end DifferentialGeometry.Analysis.Schauder

end
end
-- ====== end DifferentialGeometry/Analysis/Schauder/Holder/Bilinear.lean ======
